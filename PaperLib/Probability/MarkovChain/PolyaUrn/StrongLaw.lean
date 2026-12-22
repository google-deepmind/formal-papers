module

public import PaperLib.Probability.MarkovChain.PolyaUrn.Basic
public import PaperLib.Probability.MarkovChain.PolyaUrn.Lyapunov

import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund
import Mathlib.Analysis.PSeries
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-!
# Strong Law of Large Numbers for Balanced Multicolor Pólya Urns

Combining the zero-sum hyperplane operator calculus
(`PaperLib.Probability.MarkovChain.PolyaUrn.Basic`) and Hurwitz Lyapunov theory
(`PaperLib.Probability.MarkovChain.PolyaUrn.Lyapunov`) with the Robbins–Siegmund
almost-supermartingale convergence theorem establishes the Athreya–Karlin strong law of large
numbers for arbitrary balanced multicolor Pólya urn processes—including degenerate schemes in
which some coordinates of the principal eigenvector `v₁` vanish—together with a sharpness witness
showing that the spectral gap `z.re < θ` on `zeroSumSubmodule ι` cannot be dropped.

## Main declarations

* `ProbabilityTheory.norm_zeroSumProj_le`, `ProbabilityTheory.opNorm_zeroSumRestrictCLM_le`:
  contraction of the orthogonal zero-sum projection and `ℓ¹` entrywise operator norm bound for
  `zeroSumRestrictCLM`.
* `ProbabilityTheory.IsBalancedPolyaUrnProcess.tendsto_urnCenteredState_div_totalWeight_ae`,
  `ProbabilityTheory.IsBalancedPolyaUrnProcess.tendsto_inv_smul_ae`,
  `ProbabilityTheory.IsBalancedPolyaUrnProcess.tendsto_div_sum_ae`,
  `ProbabilityTheory.BalancedPolyaUrn.tendsto_inv_smul_ae`: almost-sure Athreya–Karlin strong
  law of large numbers whenever every complex eigenvalue `z` of `A_W` satisfies `z.re < θ`.
* `ProbabilityTheory.exists_balancedPolyaUrn_spectral_gap_sharpness`: sharpness witness on the
  diagonal Pólya–Eggenberger urn `I₂` (`θ = 1`), where `z = 1` is a root of `χ_{A_W}` and
  trajectories starting from distinct initial compositions preserve distinct asymptotic
  expectations.

## References

* Kiran R. Bhutani, Ravi Kalpathy, Hosam Mahmoud, *Degrees in random $m$-ary hooking networks*,
  arXiv:2308.03857 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset MeasureTheory Polynomial ProbabilityTheory
open scoped ENNReal Matrix NNReal RealInnerProductSpace TensorProduct Topology

namespace ProbabilityTheory

/-! ### 1. Zero-Sum Submodule Operator Bounds and Spectral-Shift Helpers -/

section Helpers

private lemma toLp_eq_sum_single {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℝ) :
    WithLp.toLp 2 x = ∑ r : ι, x r • EuclideanSpace.single r (1 : ℝ) := by
  ext r
  change x r = (EuclideanSpace.proj r) (∑ s : ι, x s • EuclideanSpace.single s (1 : ℝ))
  rw [map_sum]
  simp [PiLp.single_apply]

private lemma integrable_finset_sum_fun {Ω α : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset α) {f : α → Ω → ℝ} (hf : ∀ a ∈ s, Integrable (f a) P) :
    Integrable (fun ω ↦ ∑ a ∈ s, f a ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma condExp_finset_sum_fun {Ω α : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    (s : Finset α) {f : α → Ω → ℝ} (n : ℕ) (hf : ∀ a ∈ s, Integrable (f a) P) :
    P[fun ω ↦ ∑ a ∈ s, f a ω | ℱ n] =ᵐ[P] fun ω ↦ ∑ a ∈ s, P[f a | ℱ n] ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    change P[(0 : Ω → ℝ) | ℱ n] =ᵐ[P] (0 : Ω → ℝ)
    exact EventuallyEq.of_eq condExp_zero
  | insert a s ha ih =>
    have ha_int : Integrable (f a) P := hf a (Finset.mem_insert_self a s)
    have hs_int : Integrable (fun ω ↦ ∑ b ∈ s, f b ω) P :=
      integrable_finset_sum_fun s fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    have hadd := condExp_add ha_int hs_int (ℱ n)
    have hih := ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    filter_upwards [hadd, hih] with ω h1 h2
    simp only [Finset.sum_insert ha]
    change P[f a + fun ω' ↦ ∑ b ∈ s, f b ω' | ℱ n] ω = _
    rw [h1, Pi.add_apply, h2]

/-- Orthogonal projection onto `zeroSumSubmodule ι` is a contraction in Euclidean norm. -/
theorem norm_zeroSumProj_le {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ‖zeroSumProj ι x‖ ≤ ‖x‖ := by
  by_cases h0 : ‖zeroSumProj ι x‖ = 0
  · rw [h0]; exact norm_nonneg _
  · have hpos : 0 < ‖zeroSumProj ι x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hsq : ‖zeroSumProj ι x‖ * ‖zeroSumProj ι x‖ ≤ ‖x‖ * ‖zeroSumProj ι x‖ := by
      calc ‖zeroSumProj ι x‖ * ‖zeroSumProj ι x‖
          = ⟪zeroSumProj ι x, zeroSumProj ι x⟫ := (real_inner_self_eq_norm_mul_norm _).symm
        _ = ⟪x, (zeroSumProj ι x : EuclideanSpace ℝ ι)⟫ := inner_zeroSumProj_left _ _
        _ ≤ ‖x‖ * ‖(zeroSumProj ι x : EuclideanSpace ℝ ι)‖ := real_inner_le_norm _ _
        _ = ‖x‖ * ‖zeroSumProj ι x‖ := rfl
    exact le_of_mul_le_mul_right hsq hpos

/-- Entrywise `ℓ¹` operator-norm bound for `zeroSumRestrictCLM Q` on `zeroSumSubmodule ι`. -/
theorem opNorm_zeroSumRestrictCLM_le {ι : Type*} [Fintype ι] (Q : Matrix ι ι ℝ) :
    ‖zeroSumRestrictCLM Q‖ ≤ ∑ r : ι, ∑ s : ι, |Q r s| := by
  classical
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  rw [zeroSumRestrictCLM_apply]
  refine (norm_zeroSumProj_le _).trans ?_
  have hnorm_vec : ‖WithLp.toLp 2 (Q *ᵥ (w : EuclideanSpace ℝ ι).ofLp)‖ ≤
      ∑ r : ι, |(Q *ᵥ (w : EuclideanSpace ℝ ι).ofLp) r| := by
    rw [toLp_eq_sum_single (Q *ᵥ (w : EuclideanSpace ℝ ι).ofLp)]
    refine (norm_sum_le _ _).trans_eq ?_
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [norm_smul, Real.norm_eq_abs, EuclideanSpace.orthonormal_single.norm_eq_one r, mul_one]
  refine hnorm_vec.trans ?_
  calc ∑ r : ι, |(Q *ᵥ (w : EuclideanSpace ℝ ι).ofLp) r|
      ≤ ∑ r : ι, (∑ s : ι, |Q r s|) * ‖w‖ := by
        refine Finset.sum_le_sum fun r _ ↦ ?_
        simp only [Matrix.mulVec, dotProduct]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ s : ι, |Q r s * (w : EuclideanSpace ℝ ι) s|
            ≤ ∑ s : ι, |Q r s| * ‖w‖ := by
              refine Finset.sum_le_sum fun s _ ↦ ?_
              rw [abs_mul]
              have hs_le : |(w : EuclideanSpace ℝ ι) s| ≤ ‖w‖ :=
                (Real.norm_eq_abs _).symm.trans_le
                  (PiLp.norm_apply_le (w : EuclideanSpace ℝ ι) s)
              exact mul_le_mul_of_nonneg_left hs_le (abs_nonneg _)
          _ = (∑ s : ι, |Q r s|) * ‖w‖ := (Finset.sum_mul _ _ _).symm
    _ = (∑ r : ι, ∑ s : ι, |Q r s|) * ‖w‖ := (Finset.sum_mul _ _ _).symm

private lemma summable_one_div_sq_shift {T₀ θ : ℝ} (hT₀ : 0 < T₀) (hθ : 0 < θ) :
    Summable (fun n : ℕ ↦ 1 / urnTotalWeight T₀ θ (n + 1) ^ 2) := by
  let c₀ : ℝ := min T₀ θ
  have hc₀ : 0 < c₀ := lt_min hT₀ hθ
  have hdom : Summable (fun n : ℕ ↦ (1 / c₀ ^ 2) * (1 / ((n : ℝ) + 1) ^ 2)) := by
    have hbase : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 2) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
    exact hbase.mul_left _
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hdom
  have hT_ge : c₀ * ((n : ℝ) + 1) ≤ urnTotalWeight T₀ θ (n + 1) := by
    rw [urnTotalWeight_def, Nat.cast_add, Nat.cast_one]
    have h1 : c₀ ≤ T₀ := min_le_left _ _
    have h2 : c₀ ≤ θ := min_le_right _ _
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  calc 1 / urnTotalWeight T₀ θ (n + 1) ^ 2
      ≤ 1 / (c₀ * ((n : ℝ) + 1)) ^ 2 :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hT_ge 2)
    _ = (1 / c₀ ^ 2) * (1 / ((n : ℝ) + 1) ^ 2) := by
        rw [mul_pow, one_div, one_div, one_div, mul_inv]

private lemma not_summable_inv_urnTotalWeight {T₀ θ : ℝ} (hT₀ : 0 < T₀) (hθ : 0 < θ) :
    ¬ Summable (fun n : ℕ ↦ 1 / urnTotalWeight T₀ θ (n + 1)) := by
  intro hsum
  let M : ℝ := T₀ + θ
  have hM : 0 < M := by positivity
  have hharm : Summable (fun n : ℕ ↦ (M : ℝ)⁻¹ * (1 / ((n : ℝ) + 1))) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hsum
    have hT_le : urnTotalWeight T₀ θ (n + 1) ≤ M * ((n : ℝ) + 1) := by
      rw [urnTotalWeight_def, Nat.cast_add, Nat.cast_one]
      dsimp [M]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    calc (M : ℝ)⁻¹ * (1 / ((n : ℝ) + 1))
        = (M * ((n : ℝ) + 1))⁻¹ := by rw [one_div, mul_inv, mul_comm]
      _ = 1 / (M * ((n : ℝ) + 1)) := (one_div _).symm
      _ ≤ 1 / urnTotalWeight T₀ θ (n + 1) :=
          one_div_le_one_div_of_le (urnTotalWeight_pos hT₀ hθ (n + 1)) hT_le
  have hinv : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) := by
    simpa [hM.ne'] using hharm.mul_left M
  have hnat : Summable (fun n : ℕ ↦ (n : ℝ)⁻¹) := by
    rw [← summable_nat_add_iff 1]
    simpa [Nat.cast_add, Nat.cast_one, one_div] using hinv
  exact Real.not_summable_natCast_inv hnat

private lemma zeroSumCLM_sub_id_roots {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (A_W : W →L[ℝ] W) {θ : ℝ} (hθ : 0 < θ)
    (hroots : ∀ z : ℂ, aeval z A_W.toLinearMap.charpoly = 0 → z.re < θ) :
    let B₁ : W →L[ℝ] W := (1 / θ) • A_W - ContinuousLinearMap.id ℝ W
    ∀ z : ℂ, aeval z B₁.toLinearMap.charpoly = 0 → z.re < 0 := by
  intro B₁ z hz
  have hrootB : ((B₁.toLinearMap.baseChange ℂ).charpoly).IsRoot z := by
    rw [LinearMap.charpoly_baseChange, Polynomial.IsRoot.def, Polynomial.eval_map,
      ← Polynomial.aeval_def]
    exact hz
  have heigB : Module.End.HasEigenvalue (B₁.toLinearMap.baseChange ℂ) z :=
    (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr hrootB
  rcases heigB.exists_hasEigenvector with ⟨v, hv_eig, hv_ne⟩
  have hA_eig : Module.End.HasEigenvalue (A_W.toLinearMap.baseChange ℂ) ((θ : ℂ) * (z + 1)) := by
    refine Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr ?_, hv_ne⟩
    have hv_eq : (B₁.toLinearMap.baseChange ℂ) v = z • v :=
      Module.End.mem_eigenspace_iff.mp hv_eig
    have hB_eq : B₁.toLinearMap = (1 / θ) • A_W.toLinearMap - LinearMap.id := by
      ext x
      simp [B₁]
    have hbc : B₁.toLinearMap.baseChange ℂ =
        ((1 / θ : ℝ) • LinearMap.baseChange ℂ A_W.toLinearMap - LinearMap.id) := by
      rw [hB_eq, LinearMap.baseChange_sub, LinearMap.baseChange_smul, LinearMap.baseChange_id]
    rw [hbc, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply] at hv_eq
    have hv' : ((1 / θ : ℝ) : ℂ) • (A_W.toLinearMap.baseChange ℂ) v - v = z • v := by
      simpa only [← Complex.coe_algebraMap, algebraMap_smul] using hv_eq
    have hlin : ((1 / θ : ℝ) : ℂ) • (A_W.toLinearMap.baseChange ℂ) v = (z + 1) • v := by
      have h1 : ((1 / θ : ℝ) : ℂ) • (A_W.toLinearMap.baseChange ℂ) v = z • v + v :=
        sub_eq_iff_eq_add.mp hv'
      simpa only [add_smul, one_smul] using h1
    have hmul := congrArg (fun x : ℂ ⊗[ℝ] W ↦ (θ : ℂ) • x) hlin
    have hθ_ne : (θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ.ne'
    have hinv : (θ : ℂ) * ((1 / θ : ℝ) : ℂ) = 1 := by
      push_cast
      exact mul_one_div_cancel hθ_ne
    simpa only [smul_smul, hinv, one_smul] using hmul
  have hrootA : aeval ((θ : ℂ) * (z + 1)) A_W.toLinearMap.charpoly = 0 := by
    have hr := (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mp hA_eig
    rwa [LinearMap.charpoly_baseChange, Polynomial.IsRoot.def, Polynomial.eval_map,
      ← Polynomial.aeval_def] at hr
  have hlt := hroots _ hrootA
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.one_re,
    zero_mul, sub_zero] at hlt
  nlinarith

private lemma integrable_inner_of_memLp {W Ω : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [MeasurableSpace Ω] {P : Measure Ω} {f g : Ω → W}
    (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    Integrable (fun ω ↦ ⟪f ω, g ω⟫) P := by
  refine (hf.norm.integrable_mul hg.norm).mono'
    ((continuous_fst.inner continuous_snd).comp_aestronglyMeasurable
      (hf.aestronglyMeasurable.prodMk hg.aestronglyMeasurable)) ?_
  exact Eventually.of_forall fun ω ↦ by
    simpa only [Real.norm_eq_abs, Pi.mul_apply] using abs_real_inner_le_norm (f ω) (g ω)

end Helpers

/-! ### 2. Athreya–Karlin Strong Law of Large Numbers -/

namespace IsBalancedPolyaUrnProcess

section SLLN

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
variable {A : Matrix ι ι ℝ} {θ : ℝ} {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
variable {P : Measure Ω} {X : ℕ → Ω → (ι → ℝ)} {ξ : ℕ → Ω → ι}

private lemma norm_urnCenteredState_le_ae (h : IsBalancedPolyaUrnProcess A θ ℱ P X ξ)
    {x₀ : ι → ℝ} (hx₀ : ∀ᵐ ω ∂P, X 0 ω = x₀) (v₁ : ι → ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ ω ∂P,
      ‖urnCenteredState v₁ (∑ c : ι, x₀ c) θ X n ω‖ ≤ C := by
  let T₀ : ℝ := ∑ c : ι, x₀ c
  let Tn : ℝ := urnTotalWeight T₀ θ n
  let C : ℝ := (Fintype.card ι : ℝ) * (|Tn| + |Tn| * ∑ j : ι, |v₁ j|)
  refine ⟨C, by positivity, ?_⟩
  filter_upwards [h.coord_bounds_ae hx₀ n] with ω hbdd
  have hdec : urnCenteredState v₁ T₀ θ X n ω =
      ∑ j : ι, (X n ω j - Tn * v₁ j) • EuclideanSpace.single j (1 : ℝ) := by
    have hraw : urnCenteredState v₁ T₀ θ X n ω =
        WithLp.toLp 2 (fun j ↦ X n ω j - Tn * v₁ j) := by
      ext j
      simp [urnCenteredState_apply, Tn]
    rw [hraw, toLp_eq_sum_single]
  have hnorm_sum : ‖urnCenteredState v₁ T₀ θ X n ω‖ ≤ ∑ j : ι, |X n ω j - Tn * v₁ j| := by
    rw [hdec]
    refine (norm_sum_le _ _).trans_eq ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [norm_smul, Real.norm_eq_abs, EuclideanSpace.orthonormal_single.norm_eq_one j, mul_one]
  refine hnorm_sum.trans ?_
  calc ∑ j : ι, |X n ω j - Tn * v₁ j|
      ≤ ∑ j : ι, (|Tn| + |Tn| * ∑ l : ι, |v₁ l|) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rcases hbdd j with ⟨hlo, hhi⟩
        have hX_abs : |X n ω j| ≤ |Tn| := abs_le.mpr ⟨by linarith [le_abs_self Tn],
          hhi.trans (le_abs_self Tn)⟩
        have hv_le : |v₁ j| ≤ ∑ l : ι, |v₁ l| :=
          Finset.single_le_sum (f := fun l : ι ↦ |v₁ l|) (fun _ _ ↦ abs_nonneg _)
            (Finset.mem_univ j)
        calc |X n ω j - Tn * v₁ j| ≤ |X n ω j| + |Tn * v₁ j| := abs_sub _ _
          _ = |X n ω j| + |Tn| * |v₁ j| := by rw [abs_mul]
          _ ≤ |Tn| + |Tn| * ∑ l : ι, |v₁ l| :=
              add_le_add hX_abs (mul_le_mul_of_nonneg_left hv_le (abs_nonneg _))
    _ = C := by simp [C, Finset.sum_const, nsmul_eq_mul]; ring

/-- **Athreya–Karlin Strong Law of Large Numbers (centered form)**: for any balanced multicolor
Pólya urn process with initial weight `T₀ = ∑ c, x₀ c > 0`, principal eigenvector `v₁` (`∑ v₁ = 1`,
`Aᵀ v₁ = θ v₁`), and spectral gap `z.re < θ` on `zeroSumSubmodule ι`, `T_n⁻¹ (X_n - T_n v₁) → 0`
`P`-almost surely. -/
theorem tendsto_urnCenteredState_div_totalWeight_ae (h : IsBalancedPolyaUrnProcess A θ ℱ P X ξ)
    [IsFiniteMeasure P] {x₀ v₁ : ι → ℝ} (hx₀_pos : 0 < ∑ c : ι, x₀ c)
    (hx₀ : ∀ᵐ ω ∂P, X 0 ω = x₀) (hv₁_sum : ∑ j : ι, v₁ j = 1) (hv₁_eig : Aᵀ *ᵥ v₁ = θ • v₁)
    (hroots : ∀ z : ℂ,
      aeval z (urnZeroSumCLM A θ h.row_sum).toLinearMap.charpoly = 0 → z.re < θ) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦
        (urnTotalWeight (∑ c : ι, x₀ c) θ n)⁻¹ •
          urnCenteredState v₁ (∑ c : ι, x₀ c) θ X n ω) atTop (𝓝 0) := by
  let T₀ : ℝ := ∑ c : ι, x₀ c
  have hT₀ : 0 < T₀ := hx₀_pos
  have hθ : 0 < θ := h.balance_pos
  let A_W : zeroSumSubmodule ι →L[ℝ] zeroSumSubmodule ι := urnZeroSumCLM A θ h.row_sum
  let B₁ : zeroSumSubmodule ι →L[ℝ] zeroSumSubmodule ι :=
    (1 / θ) • A_W - ContinuousLinearMap.id ℝ (zeroSumSubmodule ι)
  have hB₁_roots : ∀ z : ℂ, aeval z B₁.toLinearMap.charpoly = 0 → z.re < 0 :=
    zeroSumCLM_sub_id_roots A_W hθ hroots
  obtain ⟨⟨c₁, C₁, hc₁, hc₁C₁, hcoerc⟩, hlyap_op, hlyap_u⟩ :=
    hurwitzLyapunovCLM_bounds_and_lyapunov B₁ hB₁_roots
  let P_lyap : zeroSumSubmodule ι →L[ℝ] zeroSumSubmodule ι := hurwitzLyapunovCLM B₁
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le hc₁ hc₁C₁
  have hadj : P_lyap.adjoint = P_lyap := hurwitzLyapunovCLM_adjoint B₁ hB₁_roots
  let u : ℕ → Ω → zeroSumSubmodule ι := fun n ω ↦
    zeroSumProj ι (urnCenteredState v₁ T₀ θ X n ω)
  let η_tilde : ℕ → Ω → zeroSumSubmodule ι := fun n ω ↦
    zeroSumProj ι (urnMartingaleDiff A T₀ θ X ξ n ω)
  let C_η : ℝ := 2 * ∑ c : ι, ‖WithLp.toLp 2 (A c)‖
  have hC_η_nn : 0 ≤ C_η := by
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  let M : ℝ := C₁ * ‖B₁‖ ^ 2 / c₁
  have hM_nn : 0 ≤ M := by positivity
  let V : ℕ → Ω → ℝ := fun n ω ↦ ⟪u n ω, P_lyap (u n ω)⟫ / urnTotalWeight T₀ θ n ^ 2
  let β : ℕ → Ω → ℝ := fun n _ ↦ M * θ ^ 2 / urnTotalWeight T₀ θ (n + 1) ^ 2
  let D : ℕ → Ω → ℝ := fun n ω ↦
    (θ / urnTotalWeight T₀ θ (n + 1)) * (‖u n ω‖ ^ 2 / urnTotalWeight T₀ θ n ^ 2)
  let ξ_rs : ℕ → Ω → ℝ := fun n _ ↦ C₁ * C_η ^ 2 / urnTotalWeight T₀ θ (n + 1) ^ 2
  have hu_sm : ∀ n, StronglyMeasurable[ℱ n] (u n) := fun n ↦
    (zeroSumProj ι).continuous.comp_stronglyMeasurable
      (h.stronglyMeasurable_urnCenteredState v₁ T₀ n)
  have hu_memLp : ∀ n, MemLp (u n) 2 P := fun n ↦ by
    obtain ⟨Cu, _, hCu_ae⟩ := norm_urnCenteredState_le_ae h hx₀ v₁ n
    refine MemLp.of_bound ((hu_sm n).mono (ℱ.le n)).aestronglyMeasurable Cu ?_
    filter_upwards [hCu_ae] with ω hω
    exact (norm_zeroSumProj_le _).trans hω
  have hV_adp : StronglyAdapted ℱ V := fun n ↦ by
    have hpair : StronglyMeasurable[ℱ n] (fun ω ↦ (u n ω, P_lyap (u n ω))) :=
      (hu_sm n).prodMk (P_lyap.continuous.comp_stronglyMeasurable (hu_sm n))
    have hinner : StronglyMeasurable[ℱ n] (fun ω ↦ ⟪u n ω, P_lyap (u n ω)⟫) :=
      (continuous_fst.inner continuous_snd).comp_stronglyMeasurable hpair
    exact (continuous_id.div_const (urnTotalWeight T₀ θ n ^ 2)).comp_stronglyMeasurable hinner
  have hβ_adp : StronglyAdapted ℱ β := fun _ ↦ stronglyMeasurable_const
  have hξ_adp : StronglyAdapted ℱ ξ_rs := fun _ ↦ stronglyMeasurable_const
  have hD_adp : StronglyAdapted ℱ D := fun n ↦ by
    have hnorm : StronglyMeasurable[ℱ n] (fun ω ↦ ‖u n ω‖ ^ 2) :=
      (hu_sm n).norm.pow 2
    exact (continuous_id.div_const (urnTotalWeight T₀ θ n ^ 2) |>.const_mul
      (θ / urnTotalWeight T₀ θ (n + 1))).comp_stronglyMeasurable hnorm
  have hV_int : ∀ n, Integrable (V n) P := fun n ↦ by
    have hbd : ∃ Cv, ∀ᵐ ω ∂P, ‖V n ω‖ ≤ Cv := by
      obtain ⟨Cu, _, hCu_ae⟩ := norm_urnCenteredState_le_ae h hx₀ v₁ n
      refine ⟨C₁ * Cu ^ 2 / urnTotalWeight T₀ θ n ^ 2, ?_⟩
      filter_upwards [hCu_ae] with ω hω
      have hV_nn : 0 ≤ V n ω :=
        div_nonneg (le_trans (by positivity) (hcoerc (u n ω)).1) (sq_nonneg _)
      rw [Real.norm_eq_abs, abs_of_nonneg hV_nn]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
      calc ⟪u n ω, P_lyap (u n ω)⟫ ≤ C₁ * ‖u n ω‖ ^ 2 := (hcoerc (u n ω)).2
        _ ≤ C₁ * Cu ^ 2 :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _) ((norm_zeroSumProj_le _).trans hω) 2)
              hC₁_pos.le
    rcases hbd with ⟨Cv, hCv⟩
    exact MemLp.integrable one_le_two
      (MemLp.of_bound ((hV_adp n).mono (ℱ.le n)).aestronglyMeasurable Cv hCv)
  have hV_cond :
      ∀ n, P[V (n + 1) | ℱ n] ≤ᵐ[P] fun ω ↦ (1 + β n ω) * V n ω - D n ω + ξ_rs n ω := by
    intro n
    have hTn_pos : 0 < urnTotalWeight T₀ θ n := urnTotalWeight_pos hT₀ hθ n
    have hTn1_pos : 0 < urnTotalWeight T₀ θ (n + 1) := urnTotalWeight_pos hT₀ hθ (n + 1)
    let w : Ω → zeroSumSubmodule ι := fun ω ↦
      (ContinuousLinearMap.id ℝ (zeroSumSubmodule ι) +
        (1 / urnTotalWeight T₀ θ n) • A_W) (u n ω)
    let f1 : Ω → ℝ := fun ω ↦ ⟪w ω, P_lyap (w ω)⟫ / urnTotalWeight T₀ θ (n + 1) ^ 2
    let f2 : Ω → ℝ := fun ω ↦
      2 * ⟪P_lyap (w ω), η_tilde n ω⟫ / urnTotalWeight T₀ θ (n + 1) ^ 2
    let f3 : Ω → ℝ := fun ω ↦
      ⟪η_tilde n ω, P_lyap (η_tilde n ω)⟫ / urnTotalWeight T₀ θ (n + 1) ^ 2
    have hw_sm : StronglyMeasurable[ℱ n] w :=
      ((ContinuousLinearMap.id ℝ (zeroSumSubmodule ι) +
        (1 / urnTotalWeight T₀ θ n) • A_W).continuous).comp_stronglyMeasurable (hu_sm n)
    have hf1_sm : StronglyMeasurable[ℱ n] f1 := by
      have hp := hw_sm.prodMk (P_lyap.continuous.comp_stronglyMeasurable hw_sm)
      exact (continuous_id.div_const (urnTotalWeight T₀ θ (n + 1) ^ 2)).comp_stronglyMeasurable
        ((continuous_fst.inner continuous_snd).comp_stronglyMeasurable hp)
    have hw_memLp : MemLp w 2 P :=
      ((ContinuousLinearMap.id ℝ (zeroSumSubmodule ι) +
        (1 / urnTotalWeight T₀ θ n) • A_W)).comp_memLp' (hu_memLp n)
    have hη_memLp : MemLp (urnMartingaleDiff A T₀ θ X ξ n) 2 P :=
      h.memLp_urnMartingaleDiff hx₀_pos hx₀ n 2
    have hηt_memLp : MemLp (η_tilde n) 2 P := (zeroSumProj ι).comp_memLp' hη_memLp
    have hf1_int : Integrable f1 P :=
      (integrable_inner_of_memLp hw_memLp (P_lyap.comp_memLp' hw_memLp)).div_const _
    have hf2_int : Integrable f2 P :=
      ((integrable_inner_of_memLp (P_lyap.comp_memLp' hw_memLp) hηt_memLp).const_mul 2).div_const _
    have hf3_int : Integrable f3 P :=
      (integrable_inner_of_memLp hηt_memLp (P_lyap.comp_memLp' hηt_memLp)).div_const _
    have hf2_cond : P[f2 | ℱ n] =ᵐ[P] 0 := by
      let g : ι → Ω → ℝ := fun j ω ↦
        (2 / urnTotalWeight T₀ θ (n + 1) ^ 2) * (P_lyap (w ω) : EuclideanSpace ℝ ι) j
      have hf2_sum : f2 = fun ω ↦ ∑ j : ι, g j ω * urnMartingaleDiff A T₀ θ X ξ n ω j := by
        ext ω
        change 2 * ⟪P_lyap (w ω), zeroSumProj ι (urnMartingaleDiff A T₀ θ X ξ n ω)⟫ /
            urnTotalWeight T₀ θ (n + 1) ^ 2 =
          ∑ j : ι, g j ω * urnMartingaleDiff A T₀ θ X ξ n ω j
        rw [inner_zeroSumProj_right, EuclideanSpace.inner_eq_star_dotProduct]
        simp only [star_trivial, dotProduct, Finset.mul_sum]
        rw [div_eq_mul_inv, mul_comm _ (urnTotalWeight T₀ θ (n + 1) ^ 2)⁻¹, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by dsimp [g]; ring
      have hg_sm : ∀ j, StronglyMeasurable[ℱ n] (g j) := fun j ↦ by
        let proj : zeroSumSubmodule ι →L[ℝ] ℝ :=
          (EuclideanSpace.proj j).comp (zeroSumSubmodule ι).subtypeL
        exact (proj.continuous.comp_stronglyMeasurable
          (P_lyap.continuous.comp_stronglyMeasurable hw_sm)).const_mul _
      have hg_memLp : ∀ j, MemLp (g j) 2 P := fun j ↦ by
        let proj : zeroSumSubmodule ι →L[ℝ] ℝ :=
          (EuclideanSpace.proj j).comp (zeroSumSubmodule ι).subtypeL
        exact (proj.comp_memLp' (P_lyap.comp_memLp' hw_memLp)).const_mul _
      have hηj_memLp : ∀ j, MemLp (fun ω ↦ urnMartingaleDiff A T₀ θ X ξ n ω j) 2 P := fun j ↦ by
        let clm : EuclideanSpace ℝ ι →L[ℝ] ℝ := EuclideanSpace.proj j
        exact clm.comp_memLp' hη_memLp
      have hterm_int : ∀ j ∈ (Finset.univ : Finset ι),
          Integrable (fun ω ↦ g j ω * urnMartingaleDiff A T₀ θ X ξ n ω j) P := fun j _ ↦
        (hg_memLp j).integrable_mul (hηj_memLp j)
      have hlin := condExp_finset_sum_fun (ℱ := ℱ) (P := P) Finset.univ n hterm_int
      have hcoord : ∀ j : ι,
          P[fun ω ↦ g j ω * urnMartingaleDiff A T₀ θ X ξ n ω j | ℱ n] =ᵐ[P] 0 := fun j ↦ by
        have hmul := condExp_mul_of_stronglyMeasurable_left (hg_sm j)
          (hterm_int j (Finset.mem_univ j))
          (memLp_one_iff_integrable.mp ((hηj_memLp j).mono_exponent one_le_two))
        have hproj_cond :
            P[fun ω ↦ urnMartingaleDiff A T₀ θ X ξ n ω j | ℱ n] =ᵐ[P] 0 := by
          let clm : EuclideanSpace ℝ ι →L[ℝ] ℝ := EuclideanSpace.proj j
          have hc := clm.comp_condExp_comm (m := ℱ n)
            (memLp_one_iff_integrable.mp (hη_memLp.mono_exponent one_le_two))
          filter_upwards [hc.symm, h.condExp_urnMartingaleDiff_ae_eq_zero hx₀_pos hx₀ n] with
            ω h1 h2
          change (P[⇑clm ∘ urnMartingaleDiff A T₀ θ X ξ n | ℱ n] ω) = 0
          rw [h1]
          change clm (P[urnMartingaleDiff A T₀ θ X ξ n | ℱ n] ω) = 0
          rw [h2, Pi.zero_apply, map_zero]
        filter_upwards [hmul, hproj_cond] with ω h1 h2
        change (P[g j * fun ω' ↦ urnMartingaleDiff A T₀ θ X ξ n ω' j | ℱ n]) ω = 0
        rw [h1, Pi.mul_apply, h2, Pi.zero_apply, mul_zero]
      rw [hf2_sum]
      filter_upwards [hlin, eventually_all.mpr hcoord] with ω h1 h2
      rw [h1]
      exact Finset.sum_eq_zero fun j _ ↦ h2 j
    have hf3_le_ae : f3 ≤ᵐ[P] ξ_rs n := by
      filter_upwards [h.norm_urnMartingaleDiff_le_ae hx₀_pos hx₀ n] with ω hη_le
      dsimp [f3, ξ_rs]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
      calc ⟪η_tilde n ω, P_lyap (η_tilde n ω)⟫ ≤ C₁ * ‖η_tilde n ω‖ ^ 2 := (hcoerc _).2
        _ ≤ C₁ * C_η ^ 2 := by
            refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) hC₁_pos.le
            exact (norm_zeroSumProj_le _).trans hη_le
    have hV_succ_eq : V (n + 1) =ᵐ[P] f1 + f2 + f3 := by
      filter_upwards [h.urnCenteredState_succ_ae_eq hT₀ hv₁_eig n,
        h.urnCenteredState_mem_zeroSumSubmodule_ae hx₀ hv₁_sum n] with ω hsucc hu_mem
      have hu_coe : (u n ω : EuclideanSpace ℝ ι) = urnCenteredState v₁ T₀ θ X n ω :=
        congrArg Subtype.val (zeroSumProj_coe ⟨urnCenteredState v₁ T₀ θ X n ω, hu_mem⟩)
      have hu_succ : u (n + 1) ω = w ω + η_tilde n ω := by
        have hproj := congrArg (zeroSumProj ι) hsucc
        have hA_eq : zeroSumProj ι ((1 / urnTotalWeight T₀ θ n) •
            WithLp.toLp 2 (Aᵀ *ᵥ (urnCenteredState v₁ T₀ θ X n ω).ofLp)) =
            (1 / urnTotalWeight T₀ θ n) • A_W (u n ω) := by
          rw [map_smul]
          congr 1
          have hmem : WithLp.toLp 2 (Aᵀ *ᵥ (urnCenteredState v₁ T₀ θ X n ω).ofLp) =
              ((A_W (u n ω) : zeroSumSubmodule ι) : EuclideanSpace ℝ ι) := by
            ext j
            simp [A_W, coe_urnZeroSumCLM_apply, hu_coe]
          rw [hmem, zeroSumProj_coe]
        change u (n + 1) ω = _
        dsimp [u]
        rw [hproj, map_add, map_add]
        have hu_self : zeroSumProj ι (urnCenteredState v₁ T₀ θ X n ω) = u n ω := rfl
        rw [hu_self, hA_eq]
        rfl
      have hinner_exp : ⟪w ω + η_tilde n ω, P_lyap (w ω + η_tilde n ω)⟫ =
          ⟪w ω, P_lyap (w ω)⟫ + 2 * ⟪P_lyap (w ω), η_tilde n ω⟫ +
            ⟪η_tilde n ω, P_lyap (η_tilde n ω)⟫ := by
        rw [map_add, inner_add_left, inner_add_right, inner_add_right]
        have hcross : ⟪η_tilde n ω, P_lyap (w ω)⟫ = ⟪P_lyap (w ω), η_tilde n ω⟫ :=
          real_inner_comm _ _
        have hsymm : ⟪w ω, P_lyap (η_tilde n ω)⟫ = ⟪P_lyap (w ω), η_tilde n ω⟫ := by
          rw [← ContinuousLinearMap.adjoint_inner_left, hadj]
        linarith
      change ⟪u (n + 1) ω, P_lyap (u (n + 1) ω)⟫ / urnTotalWeight T₀ θ (n + 1) ^ 2 =
        ⟪w ω, P_lyap (w ω)⟫ / urnTotalWeight T₀ θ (n + 1) ^ 2 +
          2 * ⟪P_lyap (w ω), η_tilde n ω⟫ / urnTotalWeight T₀ θ (n + 1) ^ 2 +
          ⟪η_tilde n ω, P_lyap (η_tilde n ω)⟫ / urnTotalWeight T₀ θ (n + 1) ^ 2
      rw [hu_succ, hinner_exp]
      ring
    have hV_cond_eq : P[V (n + 1) | ℱ n] =ᵐ[P] P[f1 | ℱ n] + P[f2 | ℱ n] + P[f3 | ℱ n] := by
      have hc := condExp_congr_ae hV_succ_eq (m := ℱ n)
      have ha1 := condExp_add (hf1_int.add hf2_int) hf3_int (ℱ n)
      have ha2 := condExp_add hf1_int hf2_int (ℱ n)
      filter_upwards [hc, ha1, ha2] with ω h1 h2 h3
      rw [h1]
      rw [h2, Pi.add_apply, h3]
      rfl
    have hf1_self : P[f1 | ℱ n] = f1 := condExp_of_stronglyMeasurable (ℱ.le n) hf1_sm hf1_int
    have hf3_cond : P[f3 | ℱ n] ≤ᵐ[P] ξ_rs n := by
      have hm : P[f3 | ℱ n] ≤ᵐ[P] P[ξ_rs n | ℱ n] :=
        condExp_mono hf3_int (integrable_const _) hf3_le_ae
      have hcon : P[ξ_rs n | ℱ n] = ξ_rs n :=
        condExp_const (ℱ.le n) (C₁ * C_η ^ 2 / urnTotalWeight T₀ θ (n + 1) ^ 2)
      filter_upwards [hm] with ω hω
      exact hω.trans_eq (congrFun hcon ω)
    have hf1_bound : ∀ ω, f1 ω ≤ (1 + β n ω) * V n ω - D n ω := fun ω ↦ by
      let s : ℝ := θ / urnTotalWeight T₀ θ n
      have hTn1_eq : urnTotalWeight T₀ θ (n + 1) = urnTotalWeight T₀ θ n * (1 + s) := by
        rw [urnTotalWeight_succ]
        dsimp [s]
        field_simp [hTn_pos.ne']
      have hs1_pos : 0 < 1 + s := by dsimp [s]; positivity
      have hw_split : w ω = (1 + s) • u n ω + s • B₁ (u n ω) := by
        have hA_eq :
            (1 / urnTotalWeight T₀ θ n) • A_W = s • (B₁ + ContinuousLinearMap.id ℝ _) := by
          ext x
          simp only [B₁, s, smul_apply, sub_add_cancel, smul_smul]
          field_simp [hθ.ne', hTn_pos.ne']
        change (ContinuousLinearMap.id ℝ (zeroSumSubmodule ι) +
          (1 / urnTotalWeight T₀ θ n) • A_W) (u n ω) = _
        rw [hA_eq]
        simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply]
        module
      have hinner_w : ⟪w ω, P_lyap (w ω)⟫ =
          (1 + s) ^ 2 * ⟪u n ω, P_lyap (u n ω)⟫ -
            s * (1 + s) * ‖u n ω‖ ^ 2 +
            s ^ 2 * ⟪B₁ (u n ω), P_lyap (B₁ (u n ω))⟫ := by
        rw [hw_split, map_add, map_smul, map_smul, inner_add_left, inner_add_right,
          inner_add_right, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
          real_inner_smul_right, real_inner_smul_right]
        have hcross : ⟪u n ω, P_lyap (B₁ (u n ω))⟫ = ⟪P_lyap (u n ω), B₁ (u n ω)⟫ := by
          rw [← ContinuousLinearMap.adjoint_inner_left, hadj]
        have hcross2 : ⟪B₁ (u n ω), P_lyap (u n ω)⟫ = ⟪P_lyap (u n ω), B₁ (u n ω)⟫ :=
          real_inner_comm _ _
        have h2' : 2 * ⟪P_lyap (u n ω), B₁ (u n ω)⟫ = -‖u n ω‖ ^ 2 := hlyap_u (u n ω)
        rw [hcross, hcross2]
        linear_combination (s * (1 + s)) * h2'
      have hB_bound : ⟪B₁ (u n ω), P_lyap (B₁ (u n ω))⟫ ≤ M * ⟪u n ω, P_lyap (u n ω)⟫ := by
        calc ⟪B₁ (u n ω), P_lyap (B₁ (u n ω))⟫
            ≤ C₁ * ‖B₁ (u n ω)‖ ^ 2 := (hcoerc _).2
          _ ≤ C₁ * (‖B₁‖ * ‖u n ω‖) ^ 2 :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (norm_nonneg _) (B₁.le_opNorm _) 2) hC₁_pos.le
          _ = M * (c₁ * ‖u n ω‖ ^ 2) := by dsimp [M]; field_simp [hc₁.ne']
          _ ≤ M * ⟪u n ω, P_lyap (u n ω)⟫ :=
              mul_le_mul_of_nonneg_left (hcoerc (u n ω)).1 hM_nn
      have hs_sq_le := mul_le_mul_of_nonneg_left hB_bound (sq_nonneg s)
      have hdiv_bound : f1 ω ≤
          ((1 + s) ^ 2 / urnTotalWeight T₀ θ (n + 1) ^ 2) * ⟪u n ω, P_lyap (u n ω)⟫ -
            (s * (1 + s) / urnTotalWeight T₀ θ (n + 1) ^ 2) * ‖u n ω‖ ^ 2 +
            (M * s ^ 2 / urnTotalWeight T₀ θ (n + 1) ^ 2) * ⟪u n ω, P_lyap (u n ω)⟫ := by
        change ⟪w ω, P_lyap (w ω)⟫ / urnTotalWeight T₀ θ (n + 1) ^ 2 ≤ _
        rw [hinner_w]
        have h1 : (1 + s) ^ 2 * ⟪u n ω, P_lyap (u n ω)⟫ - s * (1 + s) * ‖u n ω‖ ^ 2 +
              s ^ 2 * ⟪B₁ (u n ω), P_lyap (B₁ (u n ω))⟫ ≤
            (1 + s) ^ 2 * ⟪u n ω, P_lyap (u n ω)⟫ - s * (1 + s) * ‖u n ω‖ ^ 2 +
              M * s ^ 2 * ⟪u n ω, P_lyap (u n ω)⟫ := by linarith
        refine (div_le_div_of_nonneg_right h1 (sq_nonneg _)).trans_eq ?_
        ring
      have hterm1 : ((1 + s) ^ 2 / urnTotalWeight T₀ θ (n + 1) ^ 2) * ⟪u n ω, P_lyap (u n ω)⟫ =
          V n ω := by
        dsimp [V]
        rw [hTn1_eq]
        field_simp [hTn_pos.ne', hs1_pos.ne']
      have hterm2 : (s * (1 + s) / urnTotalWeight T₀ θ (n + 1) ^ 2) * ‖u n ω‖ ^ 2 = D n ω := by
        dsimp [D]
        rw [hTn1_eq]
        dsimp [s]
        field_simp [hTn_pos.ne', hs1_pos.ne']
      have hterm3 : (M * s ^ 2 / urnTotalWeight T₀ θ (n + 1) ^ 2) * ⟪u n ω, P_lyap (u n ω)⟫ =
          β n ω * V n ω := by
        dsimp [β, V, s]
        field_simp [hTn_pos.ne', hTn1_pos.ne']
      rw [hterm1, hterm2, hterm3] at hdiv_bound
      linarith
    filter_upwards [hV_cond_eq, hf2_cond, hf3_cond] with ω hcond h2 h3
    simp only [Pi.add_apply] at hcond
    rw [hcond, hf1_self, h2, Pi.zero_apply, add_zero]
    exact add_le_add (hf1_bound ω) h3
  have hrs : IsAlmostSupermartingale V β D ξ_rs ℱ P :=
    isAlmostSupermartingale_iff.mpr
      ⟨hV_adp, hβ_adp, hD_adp, hξ_adp, hV_int,
        fun n ↦ Eventually.of_forall fun ω ↦
          div_nonneg (le_trans (mul_nonneg hc₁.le (sq_nonneg _)) (hcoerc (u n ω)).1) (sq_nonneg _),
        fun n ↦ Eventually.of_forall fun _ ↦
          div_nonneg (mul_nonneg hM_nn (sq_nonneg _)) (sq_nonneg _),
        fun n ↦ Eventually.of_forall fun ω ↦
          mul_nonneg (div_nonneg hθ.le (urnTotalWeight_pos hT₀ hθ (n + 1)).le)
            (div_nonneg (sq_nonneg _) (sq_nonneg _)),
        fun n ↦ Eventually.of_forall fun _ ↦
          div_nonneg (mul_nonneg hC₁_pos.le (sq_nonneg _)) (sq_nonneg _),
        hV_cond⟩
  have hβ_int : ∀ n, Integrable (β n) P := fun _ ↦ integrable_const _
  have hξ_int : ∀ n, Integrable (ξ_rs n) P := fun _ ↦ integrable_const _
  have hβ_sum : Summable (fun n ↦ ∫ ω, β n ω ∂P) := by
    have hconst : (fun n ↦ ∫ ω, β n ω ∂P) =
        fun n ↦ (P.real Set.univ * (M * θ ^ 2)) * (1 / urnTotalWeight T₀ θ (n + 1) ^ 2) := by
      ext n
      simp only [β, integral_const, smul_eq_mul]
      ring
    rw [hconst]
    exact (summable_one_div_sq_shift hT₀ hθ).mul_left _
  have hξ_sum : Summable (fun n ↦ ∫ ω, ξ_rs n ω ∂P) := by
    have hconst : (fun n ↦ ∫ ω, ξ_rs n ω ∂P) =
        fun n ↦ (P.real Set.univ * (C₁ * C_η ^ 2)) * (1 / urnTotalWeight T₀ θ (n + 1) ^ 2) := by
      ext n
      simp only [ξ_rs, integral_const, smul_eq_mul]
      ring
    rw [hconst]
    exact (summable_one_div_sq_shift hT₀ hθ).mul_left _
  obtain ⟨_, _, hD_sum, hV_lim⟩ :=
    hrs.ae_summable_and_exists_tendsto_of_summable_integral hβ_int hξ_int hβ_sum hξ_sum
  have hall_mem : ∀ᵐ ω ∂P, ∀ n : ℕ,
      urnCenteredState v₁ T₀ θ X n ω ∈ zeroSumSubmodule ι :=
    ae_all_iff.mpr fun n ↦ h.urnCenteredState_mem_zeroSumSubmodule_ae hx₀ hv₁_sum n
  filter_upwards [hD_sum, hV_lim, hall_mem] with ω hD_s ⟨v, hv_nn, hv_tend⟩ hmem
  have hv_zero : v = 0 := by
    by_contra hv_ne
    have hv_pos : 0 < v := lt_of_le_of_ne hv_nn (Ne.symm hv_ne)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hv_tend.eventually (Ici_mem_nhds (half_lt_self hv_pos)))
    have hc_pos : 0 < θ * (v / 2) / C₁ := div_pos (mul_pos hθ (half_pos hv_pos)) hC₁_pos
    have hD_shift : Summable (fun m : ℕ ↦ D (m + N) ω) := (summable_nat_add_iff N).mpr hD_s
    have hinv_shift : Summable (fun m : ℕ ↦
        (θ * (v / 2) / C₁) * (1 / urnTotalWeight T₀ θ (m + N + 1))) := by
      refine Summable.of_nonneg_of_le
        (fun m ↦ mul_nonneg hc_pos.le (one_div_nonneg.mpr (urnTotalWeight_pos hT₀ hθ _).le))
        (fun m ↦ ?_) hD_shift
      have hV_le : V (m + N) ω ≤ C₁ * (‖u (m + N) ω‖ ^ 2 / urnTotalWeight T₀ θ (m + N) ^ 2) := by
        dsimp only [V]
        rw [mul_div_assoc']
        exact div_le_div_of_nonneg_right (hcoerc (u (m + N) ω)).2 (sq_nonneg _)
      have hTn1_pos : 0 < urnTotalWeight T₀ θ (m + N + 1) := urnTotalWeight_pos hT₀ hθ _
      have h1 : (θ * (v / 2) / C₁) * (1 / urnTotalWeight T₀ θ (m + N + 1)) ≤
          (θ / urnTotalWeight T₀ θ (m + N + 1)) * (V (m + N) ω / C₁) := by
        have hstep1 : v / 2 ≤ V (m + N) ω := hN (m + N) (Nat.le_add_left N m)
        have hstep2 := mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right hstep1 hC₁_pos.le)
          (div_nonneg hθ.le hTn1_pos.le)
        refine le_of_eq_of_le ?_ hstep2
        ring
      have h2 : (θ / urnTotalWeight T₀ θ (m + N + 1)) * (V (m + N) ω / C₁) ≤ D (m + N) ω := by
        dsimp only [D]
        refine mul_le_mul_of_nonneg_left ((div_le_iff₀ hC₁_pos).mpr ?_)
          (div_nonneg hθ.le hTn1_pos.le)
        exact hV_le.trans_eq (mul_comm _ _)
      exact h1.trans h2
    have hinv_sum :
        Summable (fun n : ℕ ↦ (θ * (v / 2) / C₁) * (1 / urnTotalWeight T₀ θ (n + 1))) := by
      rw [← summable_nat_add_iff N]
      simpa only [add_right_comm _ 1 N] using hinv_shift
    have hinv : Summable (fun n : ℕ ↦ 1 / urnTotalWeight T₀ θ (n + 1)) := by
      have hmul := hinv_sum.mul_left (θ * (v / 2) / C₁)⁻¹
      refine hmul.congr fun n ↦ ?_
      rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]
    exact not_summable_inv_urnTotalWeight hT₀ hθ hinv
  rw [hv_zero] at hv_tend
  have hnorm_sq : Tendsto (fun n : ℕ ↦ ‖u n ω‖ ^ 2 / urnTotalWeight T₀ θ n ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)) (fun n ↦ ?_)
      (zero_div c₁ ▸ hv_tend.div_const c₁)
    dsimp only [V]
    rw [le_div_iff₀ hc₁, div_mul_eq_mul_div, mul_comm _ c₁]
    exact div_le_div_of_nonneg_right (hcoerc (u n ω)).1 (sq_nonneg _)
  have hnorm_div : Tendsto (fun n : ℕ ↦ ‖(urnTotalWeight T₀ θ n)⁻¹ • u n ω‖) atTop (𝓝 0) := by
    have heq : (fun n : ℕ ↦ ‖(urnTotalWeight T₀ θ n)⁻¹ • u n ω‖ ^ 2) =
        fun n : ℕ ↦ ‖u n ω‖ ^ 2 / urnTotalWeight T₀ θ n ^ 2 := by
      ext n
      have hTn_pos := urnTotalWeight_pos hT₀ hθ n
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hTn_pos.le), mul_pow, inv_pow]
      ring
    have hsq_lim : Tendsto (fun n : ℕ ↦ ‖(urnTotalWeight T₀ θ n)⁻¹ • u n ω‖ ^ 2) atTop (𝓝 0) := by
      rwa [heq]
    have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt (‖(urnTotalWeight T₀ θ n)⁻¹ • u n ω‖ ^ 2))
        atTop (𝓝 (Real.sqrt 0)) := Real.continuous_sqrt.continuousAt.tendsto.comp hsq_lim
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun n ↦ Real.sqrt_sq (norm_nonneg _)
  have hsmul_lim : Tendsto (fun n : ℕ ↦ (urnTotalWeight T₀ θ n)⁻¹ • u n ω) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_div
  have hcoe_lim : Tendsto (fun n : ℕ ↦
      ((urnTotalWeight T₀ θ n)⁻¹ • (u n ω : EuclideanSpace ℝ ι))) atTop (𝓝 0) := by
    have hsub : Tendsto (fun n : ℕ ↦
        (zeroSumSubmodule ι).subtypeL ((urnTotalWeight T₀ θ n)⁻¹ • u n ω)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, map_zero] using
        ((zeroSumSubmodule ι).subtypeL).continuous.continuousAt.tendsto.comp hsmul_lim
    exact hsub.congr fun _ ↦ Submodule.coe_smul_of_tower _ _
  refine hcoe_lim.congr fun n ↦ ?_
  have hcoe : (u n ω : EuclideanSpace ℝ ι) = urnCenteredState v₁ T₀ θ X n ω :=
    congrArg Subtype.val (zeroSumProj_coe ⟨urnCenteredState v₁ T₀ θ X n ω, hmem n⟩)
  rw [hcoe]

/-- **Athreya–Karlin Strong Law of Large Numbers (`n⁻¹ X_n → θ v₁`)**: for any balanced multicolor
Pólya urn process with `Aᵀ v₁ = θ v₁`, `∑ v₁ = 1`, and zero-sum spectral bound `z.re < θ`,
`n⁻¹ • X n ω → θ • v₁` `P`-almost surely. -/
theorem tendsto_inv_smul_ae (h : IsBalancedPolyaUrnProcess A θ ℱ P X ξ) [IsFiniteMeasure P]
    {v₁ : ι → ℝ} (hv₁_sum : ∑ j : ι, v₁ j = 1) (hv₁_eig : Aᵀ *ᵥ v₁ = θ • v₁)
    (hroots : ∀ z : ℂ,
      aeval z (urnZeroSumCLM A θ h.row_sum).toLinearMap.charpoly = 0 → z.re < θ) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • X n ω) atTop (𝓝 (θ • v₁)) := by
  obtain ⟨x₀, _, hx₀_pos, hx₀⟩ := h.init_exists
  let T₀ : ℝ := ∑ c : ι, x₀ c
  have hT₀ : 0 < T₀ := hx₀_pos
  have hθ : 0 < θ := h.balance_pos
  have hT_div : Tendsto (fun n : ℕ ↦ urnTotalWeight T₀ θ n / (n : ℝ)) atTop (𝓝 θ) := by
    have heq : ∀ᶠ n : ℕ in atTop, T₀ * (n : ℝ)⁻¹ + θ = urnTotalWeight T₀ θ n / (n : ℝ) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [urnTotalWeight_def]
      field_simp [hn0]
    refine Tendsto.congr' heq ?_
    simpa using (tendsto_natCast_atTop_atTop.inv_tendsto_atTop.const_mul T₀).add_const θ
  filter_upwards [h.tendsto_urnCenteredState_div_totalWeight_ae hx₀_pos hx₀ hv₁_sum hv₁_eig hroots]
    with ω hω
  rw [tendsto_pi_nhds]
  intro j
  let proj : EuclideanSpace ℝ ι →L[ℝ] ℝ := EuclideanSpace.proj j
  have hcoord : Tendsto (fun n : ℕ ↦ (X n ω j - urnTotalWeight T₀ θ n * v₁ j) /
      urnTotalWeight T₀ θ n) atTop (𝓝 0) := by
    have hp := proj.continuous.continuousAt.tendsto.comp hω
    refine hp.congr fun n ↦ ?_
    change ((urnTotalWeight T₀ θ n)⁻¹ • urnCenteredState v₁ T₀ θ X n ω) j = _
    rw [PiLp.smul_apply, smul_eq_mul, urnCenteredState_apply, div_eq_inv_mul]
  have hratio : Tendsto (fun n : ℕ ↦ X n ω j / urnTotalWeight T₀ θ n) atTop (𝓝 (v₁ j)) := by
    have heq : ∀ n : ℕ, (X n ω j - urnTotalWeight T₀ θ n * v₁ j) / urnTotalWeight T₀ θ n + v₁ j =
        X n ω j / urnTotalWeight T₀ θ n := fun n ↦ by
      have hTn := (urnTotalWeight_pos hT₀ hθ n).ne'
      field_simp [hTn]
      ring
    simpa [heq] using hcoord.add_const (v₁ j)
  have hprod : Tendsto (fun n : ℕ ↦ (urnTotalWeight T₀ θ n / (n : ℝ)) *
      (X n ω j / urnTotalWeight T₀ θ n)) atTop (𝓝 (θ * v₁ j)) := hT_div.mul hratio
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  have hTn := (urnTotalWeight_pos hT₀ hθ n).ne'
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp [hTn]

/-- **Athreya–Karlin Strong Law of Large Numbers (proportion vector `X_n / ∑ X_n → v₁`)**. -/
theorem tendsto_div_sum_ae (h : IsBalancedPolyaUrnProcess A θ ℱ P X ξ) [IsFiniteMeasure P]
    {v₁ : ι → ℝ} (hv₁_sum : ∑ j : ι, v₁ j = 1) (hv₁_eig : Aᵀ *ᵥ v₁ = θ • v₁)
    (hroots : ∀ z : ℂ,
      aeval z (urnZeroSumCLM A θ h.row_sum).toLinearMap.charpoly = 0 → z.re < θ) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ fun j : ι ↦ X n ω j / ∑ l : ι, X n ω l) atTop (𝓝 v₁) := by
  obtain ⟨x₀, _, hx₀_pos, hx₀⟩ := h.init_exists
  let T₀ : ℝ := ∑ c : ι, x₀ c
  have hT₀ : 0 < T₀ := hx₀_pos
  have hθ : 0 < θ := h.balance_pos
  have hall_tot : ∀ᵐ ω ∂P, ∀ n : ℕ, ∑ l : ι, X n ω l = urnTotalWeight T₀ θ n :=
    ae_all_iff.mpr fun n ↦ h.totalWeight_ae_eq hx₀ n
  filter_upwards [hall_tot,
    h.tendsto_urnCenteredState_div_totalWeight_ae hx₀_pos hx₀ hv₁_sum hv₁_eig hroots] with
    ω htot hω
  rw [tendsto_pi_nhds]
  intro j
  let proj : EuclideanSpace ℝ ι →L[ℝ] ℝ := EuclideanSpace.proj j
  have hcoord : Tendsto (fun n : ℕ ↦ (X n ω j - urnTotalWeight T₀ θ n * v₁ j) /
      urnTotalWeight T₀ θ n) atTop (𝓝 0) := by
    have hp := proj.continuous.continuousAt.tendsto.comp hω
    refine hp.congr fun n ↦ ?_
    change ((urnTotalWeight T₀ θ n)⁻¹ • urnCenteredState v₁ T₀ θ X n ω) j = _
    rw [PiLp.smul_apply, smul_eq_mul, urnCenteredState_apply, div_eq_inv_mul]
  have hratio : Tendsto (fun n : ℕ ↦ X n ω j / urnTotalWeight T₀ θ n) atTop (𝓝 (v₁ j)) := by
    have heq : ∀ n : ℕ, (X n ω j - urnTotalWeight T₀ θ n * v₁ j) / urnTotalWeight T₀ θ n + v₁ j =
        X n ω j / urnTotalWeight T₀ θ n := fun n ↦ by
      have hTn := (urnTotalWeight_pos hT₀ hθ n).ne'
      field_simp [hTn]
      ring
    simpa [heq] using hcoord.add_const (v₁ j)
  simpa [htot] using hratio

end SLLN

end IsBalancedPolyaUrnProcess

namespace BalancedPolyaUrn

/-- **Athreya–Karlin SLLN for canonical `BalancedPolyaUrn` trajectory measures**: under the
spectral gap `z.re < U.θ` on `zeroSumSubmodule ι`, `n⁻¹ • urnTrajectoryState U n ω → U.θ • v₁`
almost surely under `multicolorPolyaUrnMeasure U`. -/
theorem tendsto_inv_smul_ae {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] (U : BalancedPolyaUrn ι)
    {v₁ : ι → ℝ} (hv₁_sum : ∑ j : ι, v₁ j = 1) (hv₁_eig : U.replacementMatrixᵀ *ᵥ v₁ = U.θ • v₁)
    (hroots : ∀ z : ℂ,
      aeval z
        (urnZeroSumCLM U.replacementMatrix U.θ U.replacementMatrix_row_sum).toLinearMap.charpoly =
          0 →
        z.re < U.θ) :
    ∀ᵐ ω ∂multicolorPolyaUrnMeasure U,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • urnTrajectoryState U n ω) atTop (𝓝 (U.θ • v₁)) := by
  classical
  exact (isBalancedPolyaUrnProcess_multicolorPolyaUrnMeasure U).tendsto_inv_smul_ae
    hv₁_sum hv₁_eig hroots

end BalancedPolyaUrn

/-! ### 3. Spectral-Gap Sharpness Witness -/

section Sharpness

private noncomputable def polyaIdentityUrn (q₀ : Fin 2 → ℕ)
    (hq₀ : 0 < ∑ j : Fin 2, (q₀ j : ℝ)) : BalancedPolyaUrn (Fin 2) where
  w := fun _ ↦ 1
  AInt := 1
  q₀ := q₀
  θ := 1
  weight_pos := fun _ ↦ by norm_num
  diag_ge := fun c ↦ by fin_cases c <;> norm_num
  offDiag_nonneg := fun c j hne ↦ by fin_cases c <;> fin_cases j <;> simp_all
  row_sum := fun c ↦ by
    fin_cases c <;> simp [Matrix.one_apply]
  balance_pos := by norm_num
  init_pos := by simpa using hq₀

private lemma identityUrn_expectation_ratio (q₀ : Fin 2 → ℕ)
    (hq₀ : 0 < ∑ j : Fin 2, (q₀ j : ℝ)) :
    let U := polyaIdentityUrn q₀ hq₀
    ∀ (n : ℕ) (j : Fin 2),
      (∫ ω, urnTrajectoryState U n ω j ∂multicolorPolyaUrnMeasure U) /
          urnTotalWeight (∑ c, U.initComposition c) U.θ n =
        U.initComposition j / ∑ c, U.initComposition c := by
  intro U n j
  let P := multicolorPolyaUrnMeasure U
  let ℱ := Filtration.piLE (X := fun _ : ℕ ↦ Fin 2)
  have hproc := isBalancedPolyaUrnProcess_multicolorPolyaUrnMeasure U
  let T₀ : ℝ := ∑ c, U.initComposition c
  have hT₀ : 0 < T₀ := by simpa only [T₀, BalancedPolyaUrn.initComposition_apply] using U.init_pos
  have hθ_eq : U.θ = 1 := rfl
  have htot_eq : ∀ (k : ℕ) (ω : ℕ → Fin 2),
      ∑ l : Fin 2, urnTrajectoryState U k ω l = urnTotalWeight T₀ 1 k := by
    intro k ω
    induction k with
    | zero => simp [T₀, urnTotalWeight_zero, urnTrajectoryState_zero]
    | succ k ihk =>
      simp only [urnTrajectoryState_succ, Finset.sum_add_distrib, urnTotalWeight_succ]
      rw [ihk]
      congr 1
      simp only [BalancedPolyaUrn.replacementMatrix_apply]
      exact U.row_sum (ω (k + 1))
  induction n with
  | zero =>
    have heq : (fun ω ↦ urnTrajectoryState U 0 ω j) = fun _ ↦ U.initComposition j := by
      ext ω; rw [urnTrajectoryState_zero]
    rw [heq, integral_const, probReal_univ, smul_eq_mul, one_mul, hθ_eq, urnTotalWeight_zero]
  | succ n ih =>
    have hTn_pos := urnTotalWeight_pos hT₀ U.balance_pos n
    have hTn1_pos := urnTotalWeight_pos hT₀ U.balance_pos (n + 1)
    have hstep : ∀ ω : ℕ → Fin 2,
        urnTrajectoryState U (n + 1) ω j =
          urnTrajectoryState U n ω j +
            (if urnTrajectoryDraw n ω = j then (1 : ℝ) else 0) := fun ω ↦ by
      rw [urnTrajectoryState_succ, urnTrajectoryDraw_apply,
        BalancedPolyaUrn.replacementMatrix_apply]
      have hA : (U.AInt (ω (n + 1)) j : ℝ) = if ω (n + 1) = j then 1 else 0 := by
        dsimp [U, polyaIdentityUrn]
        simp [Matrix.one_apply]
      have hw : U.w j = 1 := rfl
      rw [hA, hw]
      split_ifs <;> norm_num
    have hX_int : Integrable (fun ω ↦ urnTrajectoryState U n ω j) P :=
      hproc.integrable_coord n j
    have hind_int : Integrable (fun ω ↦ if urnTrajectoryDraw n ω = j then (1 : ℝ) else 0) P := by
      have hm : Measurable (fun ω ↦ if urnTrajectoryDraw n ω = j then (1 : ℝ) else 0) :=
        hproc.measurable_comp_xi_ambient n (fun y ↦ if y = j then (1 : ℝ) else 0)
      exact MemLp.integrable one_le_two
        (MemLp.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ by
          split_ifs <;> norm_num))
    have hind_eq : ∫ ω, (if urnTrajectoryDraw n ω = j then (1 : ℝ) else 0) ∂P =
        (∫ ω, urnTrajectoryState U n ω j ∂P) / urnTotalWeight T₀ 1 n := by
      rw [← integral_condExp (ℱ.le n)]
      have hcond := hproc.condProb_ξ n j
      have hcond_rw : P[fun ω ↦ if urnTrajectoryDraw n ω = j then (1 : ℝ) else 0 | ℱ n] =ᵐ[P]
          fun ω ↦ urnTrajectoryState U n ω j / urnTotalWeight T₀ 1 n := by
        filter_upwards [hcond] with ω hω
        rw [hω, htot_eq n ω]
      rw [integral_congr_ae hcond_rw, integral_div]
    have hstep_int : ∫ ω, urnTrajectoryState U (n + 1) ω j ∂P =
        (urnTotalWeight T₀ 1 (n + 1) / urnTotalWeight T₀ 1 n) *
          ∫ ω, urnTrajectoryState U n ω j ∂P := by
      have hfn : (fun ω ↦ urnTrajectoryState U (n + 1) ω j) =
          fun ω ↦ urnTrajectoryState U n ω j +
            (if urnTrajectoryDraw n ω = j then (1 : ℝ) else 0) := funext hstep
      rw [hfn, integral_add hX_int hind_int, hind_eq, urnTotalWeight_succ]
      change _ = _
      rw [hθ_eq] at hTn_pos
      field_simp [hTn_pos.ne']
    rw [hθ_eq, hstep_int]
    rw [hθ_eq] at ih hTn_pos hTn1_pos
    calc ((urnTotalWeight T₀ 1 (n + 1) / urnTotalWeight T₀ 1 n) *
            ∫ ω, urnTrajectoryState U n ω j ∂P) / urnTotalWeight T₀ 1 (n + 1)
        = (∫ ω, urnTrajectoryState U n ω j ∂P) / urnTotalWeight T₀ 1 n := by
          field_simp [hTn_pos.ne', hTn1_pos.ne']
      _ = U.initComposition j / T₀ := ih

/-- **Spectral-gap sharpness witness**: for the diagonal Pólya–Eggenberger urn `I₂` (`θ = 1`),
`z = 1` is a root of `χ_{A_W}` violating `z.re < θ`, and trajectories from `(1, 1)` and `(3, 1)`
preserve distinct asymptotic expectations `(1/2, 1/2)` and `(3/4, 1/4)`, so no universal
almost-sure eigenvector limit independent of the initial composition can hold. -/
theorem exists_balancedPolyaUrn_spectral_gap_sharpness :
    ∃ (U₁ U₂ : BalancedPolyaUrn (Fin 2)),
      U₁.AInt = 1 ∧ U₂.AInt = 1 ∧ U₁.w = (fun _ ↦ 1) ∧ U₂.w = (fun _ ↦ 1) ∧
      U₁.θ = 1 ∧ U₂.θ = 1 ∧ U₁.q₀ = ![1, 1] ∧ U₂.q₀ = ![3, 1] ∧
      aeval (1 : ℂ) (urnZeroSumCLM U₁.replacementMatrix U₁.θ
        (isBalancedPolyaUrnProcess_multicolorPolyaUrnMeasure U₁).row_sum).toLinearMap.charpoly =
          0 ∧
      (∀ (n : ℕ) (j : Fin 2),
        (∫ ω, urnTrajectoryState U₁ n ω j ∂multicolorPolyaUrnMeasure U₁) /
          urnTotalWeight (∑ c, U₁.initComposition c) U₁.θ n =
          U₁.initComposition j / ∑ c, U₁.initComposition c) ∧
      (∀ (n : ℕ) (j : Fin 2),
        (∫ ω, urnTrajectoryState U₂ n ω j ∂multicolorPolyaUrnMeasure U₂) /
          urnTotalWeight (∑ c, U₂.initComposition c) U₂.θ n =
          U₂.initComposition j / ∑ c, U₂.initComposition c) ∧
      (∀ j : Fin 2,
        U₁.initComposition j / ∑ c, U₁.initComposition c = (![1 / 2, 1 / 2] : Fin 2 → ℝ) j ∧
        U₂.initComposition j / ∑ c, U₂.initComposition c = (![3 / 4, 1 / 4] : Fin 2 → ℝ) j) ∧
      ¬ ∃ v₁ : Fin 2 → ℝ,
        (∀ᵐ ω ∂multicolorPolyaUrnMeasure U₁,
          Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • urnTrajectoryState U₁ n ω) atTop (𝓝 v₁)) ∧
        (∀ᵐ ω ∂multicolorPolyaUrnMeasure U₂,
          Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • urnTrajectoryState U₂ n ω) atTop (𝓝 v₁)) := by
  have hq1 : 0 < ∑ j : Fin 2, ((![1, 1] : Fin 2 → ℕ) j : ℝ) := by norm_num [Fin.sum_univ_two]
  have hq2 : 0 < ∑ j : Fin 2, ((![3, 1] : Fin 2 → ℕ) j : ℝ) := by norm_num [Fin.sum_univ_two]
  let U₁ := polyaIdentityUrn ![1, 1] hq1
  let U₂ := polyaIdentityUrn ![3, 1] hq2
  have hAW_id : urnZeroSumCLM U₁.replacementMatrix U₁.θ
      (isBalancedPolyaUrnProcess_multicolorPolyaUrnMeasure U₁).row_sum =
      ContinuousLinearMap.id ℝ (zeroSumSubmodule (Fin 2)) := by
    ext w j
    rw [coe_urnZeroSumCLM_apply]
    have h1 : ∀ c : Fin 2, (U₁.replacementMatrixᵀ *ᵥ (w : EuclideanSpace ℝ (Fin 2)).ofLp) c =
        (w : EuclideanSpace ℝ (Fin 2)) c := fun c ↦ by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, U₁, polyaIdentityUrn,
        BalancedPolyaUrn.replacementMatrix_apply, Matrix.one_apply]
      fin_cases c <;> simp
    exact h1 j
  have hroot1 :
      aeval (1 : ℂ) (urnZeroSumCLM U₁.replacementMatrix U₁.θ
        (isBalancedPolyaUrnProcess_multicolorPolyaUrnMeasure U₁).row_sum).toLinearMap.charpoly =
          0 := by
    rw [hAW_id]
    let w₀ : zeroSumSubmodule (Fin 2) :=
      ⟨WithLp.toLp 2 ![1, -1], by simp [mem_zeroSumSubmodule_iff, Fin.sum_univ_two]⟩
    have hw₀_ne : w₀ ≠ 0 := by
      intro h0
      have := congrArg (fun x : zeroSumSubmodule (Fin 2) ↦ (x : EuclideanSpace ℝ (Fin 2)) 0) h0
      norm_num [w₀] at this
    have heig : Module.End.HasEigenvalue
        (ContinuousLinearMap.id ℝ (zeroSumSubmodule (Fin 2))).toLinearMap 1 :=
      Module.End.hasEigenvalue_of_hasEigenvector ⟨by simp, hw₀_ne⟩
    have hr : ((ContinuousLinearMap.id ℝ (zeroSumSubmodule (Fin 2))).toLinearMap.charpoly).IsRoot
        (1 : ℝ) := (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mp heig
    have hmap := hr.map (algebraMap ℝ ℂ)
    simpa only [Polynomial.IsRoot.def, Polynomial.eval_map, map_one, ← Polynomial.aeval_def] using
      hmap
  have hmean₁ := identityUrn_expectation_ratio ![1, 1] hq1
  have hmean₂ := identityUrn_expectation_ratio ![3, 1] hq2
  have hinit : ∀ j : Fin 2,
      U₁.initComposition j / ∑ c, U₁.initComposition c = (![1 / 2, 1 / 2] : Fin 2 → ℝ) j ∧
      U₂.initComposition j / ∑ c, U₂.initComposition c = (![3 / 4, 1 / 4] : Fin 2 → ℝ) j := by
    intro j
    fin_cases j <;> simp [U₁, U₂, polyaIdentityUrn, BalancedPolyaUrn.initComposition_apply,
      Fin.sum_univ_two] <;> norm_num
  have hno : ¬ ∃ v₁ : Fin 2 → ℝ,
      (∀ᵐ ω ∂multicolorPolyaUrnMeasure U₁,
        Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • urnTrajectoryState U₁ n ω) atTop (𝓝 v₁)) ∧
      (∀ᵐ ω ∂multicolorPolyaUrnMeasure U₂,
        Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • urnTrajectoryState U₂ n ω) atTop (𝓝 v₁)) := by
    rintro ⟨v₁, hv1, hv2⟩
    have hlim_mean : ∀ (q₀ : Fin 2 → ℕ) (hq₀ : 0 < ∑ j : Fin 2, (q₀ j : ℝ)),
        let U := polyaIdentityUrn q₀ hq₀
        (∀ᵐ ω ∂multicolorPolyaUrnMeasure U,
          Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • urnTrajectoryState U n ω) atTop (𝓝 v₁)) →
        U.initComposition 0 / ∑ c, U.initComposition c = v₁ 0 := by
      intro q₀ hq₀ U hU_lim
      let P := multicolorPolyaUrnMeasure U
      let T₀ : ℝ := ∑ c, U.initComposition c
      have hT₀ : 0 < T₀ := by
        simpa only [T₀, BalancedPolyaUrn.initComposition_apply] using U.init_pos
      have hproc := isBalancedPolyaUrnProcess_multicolorPolyaUrnMeasure U
      let f : ℕ → (ℕ → Fin 2) → ℝ := fun n ω ↦
        urnTrajectoryState U n ω 0 / urnTotalWeight T₀ U.θ n
      have hf_meas : ∀ n, AEStronglyMeasurable (f n) P := fun n ↦
        ((hproc.measurable_coord_ambient n 0).div_const _).aestronglyMeasurable
      have hf_bd : ∀ n, ∀ᵐ ω ∂P, ‖f n ω‖ ≤ 1 := fun n ↦ by
        filter_upwards [hproc.coord_bounds_ae
          (Eventually.of_forall fun ω ↦ urnTrajectoryState_zero U ω) n] with ω hω
        rcases hω 0 with ⟨hlo, hhi⟩
        have hTn := urnTotalWeight_pos hT₀ U.balance_pos n
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hlo hTn.le)]
        exact (div_le_one hTn).mpr hhi
      have hf_ae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ f n ω) atTop (𝓝 (v₁ 0)) := by
        filter_upwards [hU_lim] with ω hω
        have h0 := (tendsto_pi_nhds.mp hω) 0
        have hratio : Tendsto (fun n : ℕ ↦ (n : ℝ) / urnTotalWeight T₀ U.θ n) atTop (𝓝 1) := by
          have heq : ∀ᶠ n : ℕ in atTop,
              (T₀ * (n : ℝ)⁻¹ + 1)⁻¹ = (n : ℝ) / urnTotalWeight T₀ U.θ n := by
            filter_upwards [eventually_ge_atTop 1] with n hn
            have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            rw [urnTotalWeight_def]
            change (T₀ * (n : ℝ)⁻¹ + 1)⁻¹ = (n : ℝ) / (T₀ + (n : ℝ) * 1)
            field_simp [hn0]
          refine Tendsto.congr' heq ?_
          have hden : Tendsto (fun n : ℕ ↦ T₀ * (n : ℝ)⁻¹ + 1) atTop (𝓝 (0 + 1)) := by
            simpa using (tendsto_natCast_atTop_atTop.inv_tendsto_atTop.const_mul T₀).add_const 1
          simpa using hden.inv₀ (by norm_num)
        have hmul := hratio.mul h0
        rw [one_mul] at hmul
        refine hmul.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        simp only [f, Pi.smul_apply, smul_eq_mul]
        field_simp [hn0]
      have hdom := tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) hf_meas
        (integrable_const 1) hf_bd hf_ae
      have hconst : ∀ n : ℕ, ∫ ω, f n ω ∂P = U.initComposition 0 / T₀ := fun n ↦ by
        simp only [f, integral_div]
        exact identityUrn_expectation_ratio q₀ hq₀ n 0
      simp_rw [hconst] at hdom
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul] at hdom
      exact tendsto_nhds_unique tendsto_const_nhds hdom
    have h1 := hlim_mean ![1, 1] hq1 hv1
    have h2 := hlim_mean ![3, 1] hq2 hv2
    change U₁.initComposition 0 / ∑ c, U₁.initComposition c = v₁ 0 at h1
    change U₂.initComposition 0 / ∑ c, U₂.initComposition c = v₁ 0 at h2
    simp only [U₁, U₂, polyaIdentityUrn, BalancedPolyaUrn.initComposition_apply,
      Fin.sum_univ_two] at h1 h2
    norm_num at h1 h2
    linarith
  exact ⟨U₁, U₂, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hroot1, hmean₁, hmean₂, hinit, hno⟩

end Sharpness

end ProbabilityTheory
