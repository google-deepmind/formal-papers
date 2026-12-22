module

public import PaperLib.Probability.MarkovChain.PolyaUrn.Basic
public import PaperLib.Probability.MarkovChain.PolyaUrn.Lyapunov
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import PaperLib.Probability.CentralLimitTheorem.MartingaleArray
import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Probability.MarkovChain.PolyaUrn.StrongLaw
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.PSeries
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-!
# Multivariate Central Limit Theorem for Balanced Multicolor Pólya Urns

Combining the zero-sum hyperplane operator calculus
(`PaperLib.Probability.MarkovChain.PolyaUrn.Basic`), continuous/discrete Hurwitz Lyapunov theory
(`PaperLib.Probability.MarkovChain.PolyaUrn.Lyapunov`), and the Athreya–Karlin strong law
(`PaperLib.Probability.MarkovChain.PolyaUrn.StrongLaw`) with the multivariate martingale
difference array central limit theorem establishes the Smythe–Janson–Mahmoud multivariate Gaussian
central limit theorem for small-index balanced multicolor Pólya urn processes—including degenerate
schemes in which some coordinates of the principal eigenvector `v₁` vanish.

## Main declarations

* `ProbabilityTheory.IsBalancedPolyaUrnProcess.tendstoInDistribution_inv_sqrt_urnCenteredState`,
  `ProbabilityTheory.IsBalancedPolyaUrnProcess.tendstoInDistribution_inv_sqrt_sub_gaussian`,
  `ProbabilityTheory.BalancedPolyaUrn.tendstoInDistribution_inv_sqrt_sub_gaussian`: multivariate
  Gaussian central limit theorem with Mahmoud's asymptotic covariance `urnAsymptoticCov A θ v₁`
  whenever every complex eigenvalue `z` of `A_W` satisfies `z.re < θ / 2`.
* `ProbabilityTheory.exists_balancedPolyaUrn_slln_and_clt_witness`: joint SLLN and CLT non-vacuity
  witness on the two-color Bagchi–Pal urn.

## References

* Kiran R. Bhutani, Ravi Kalpathy, Hosam Mahmoud, *Degrees in random $m$-ary hooking networks*,
  arXiv:2308.03857 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset MeasureTheory Polynomial ProbabilityTheory
open scoped ENNReal Matrix NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

section CLTHelpers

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

private lemma zeroSumLiftMatrix_apply_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : zeroSumSubmodule ι →L[ℝ] zeroSumSubmodule ι) (a b : ι) :
    zeroSumLiftMatrix T a b =
      (T (zeroSumProj ι (WithLp.toLp 2 (Pi.single b (1 : ℝ)))) : EuclideanSpace ℝ ι) a := by
  have hmul : zeroSumLiftMatrix T a b = (zeroSumLiftMatrix T *ᵥ Pi.single b (1 : ℝ)) a := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hmul, zeroSumLiftMatrix_mulVec]

private lemma summable_one_div_add_one_rpow {p : ℝ} (hp : 1 < p) :
    Summable (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-p)) := by
  have h1 : Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ p) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr hp)
  refine h1.congr fun k ↦ ?_
  rw [one_div, Real.rpow_neg (by positivity)]

private lemma sum_range_rpow_neg_le {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1 / 2) (n : ℕ) :
    ∑ k ∈ Finset.range n, ((k : ℝ) + 2) ^ (-(2 * β)) ≤
      (1 - 2 * β)⁻¹ * ((n : ℝ) + 1) ^ (1 - 2 * β) := by
  let γ : ℝ := 1 - 2 * β
  have hγ_pos : 0 < γ := by dsimp [γ]; linarith
  have hstep : ∀ k : ℕ, γ * ((k : ℝ) + 2) ^ (-(2 * β)) ≤
      ((k : ℝ) + 2) ^ γ - ((k : ℝ) + 1) ^ γ := fun k ↦ by
    have hk1 : 0 < (k : ℝ) + 1 := by positivity
    have hk2 : 0 < (k : ℝ) + 2 := by positivity
    let y : ℝ := ((k : ℝ) + 1) / ((k : ℝ) + 2)
    have hy_ge : y ^ γ * (1 : ℝ) ^ (1 - γ) ≤ γ * y + (1 - γ) * 1 :=
      Real.geom_mean_le_arith_mean2_weighted hγ_pos.le (by dsimp [γ]; linarith) (by positivity)
        (by norm_num) (by ring)
    rw [Real.one_rpow, mul_one, mul_one] at hy_ge
    have hmul := mul_le_mul_of_nonneg_left hy_ge (Real.rpow_pos_of_pos hk2 γ).le
    have hlhs : ((k : ℝ) + 2) ^ γ * y ^ γ = ((k : ℝ) + 1) ^ γ := by
      rw [← Real.mul_rpow hk2.le (by positivity)]
      have hy2 : ((k : ℝ) + 2) * y = (k : ℝ) + 1 := by
        dsimp [y]
        field_simp [hk2.ne']
      rw [hy2]
    have hrhs : ((k : ℝ) + 2) ^ γ * (γ * y + (1 - γ)) =
        ((k : ℝ) + 2) ^ γ - γ * ((k : ℝ) + 2) ^ (-(2 * β)) := by
      have hy_sub : γ * y + (1 - γ) = 1 - γ * (1 / ((k : ℝ) + 2)) := by
        dsimp [y]
        field_simp [hk2.ne']
        ring
      rw [hy_sub, mul_sub, mul_one]
      have hpow : ((k : ℝ) + 2) ^ γ * (1 / ((k : ℝ) + 2)) =
          ((k : ℝ) + 2) ^ (-(2 * β)) := by
        rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add hk2]
        congr 1
        dsimp [γ]
        ring
      rw [mul_left_comm, hpow]
    rw [hlhs, hrhs] at hmul
    linarith
  have hsum : γ * ∑ k ∈ Finset.range n, ((k : ℝ) + 2) ^ (-(2 * β)) ≤
      ((n : ℝ) + 1) ^ γ - 1 := by
    calc γ * ∑ k ∈ Finset.range n, ((k : ℝ) + 2) ^ (-(2 * β))
        = ∑ k ∈ Finset.range n, γ * ((k : ℝ) + 2) ^ (-(2 * β)) := Finset.mul_sum _ _ _
      _ ≤ ∑ k ∈ Finset.range n, (((k : ℝ) + 2) ^ γ - ((k : ℝ) + 1) ^ γ) :=
          Finset.sum_le_sum fun k _ ↦ hstep k
      _ = ((n : ℝ) + 1) ^ γ - ((0 : ℝ) + 1) ^ γ := by
          have htel := Finset.sum_range_sub (fun k : ℕ ↦ ((k : ℝ) + 1) ^ γ) n
          have heq : (∑ k ∈ Finset.range n, (((k : ℝ) + 2) ^ γ - ((k : ℝ) + 1) ^ γ)) =
              ∑ k ∈ Finset.range n, ((((k + 1 : ℕ) : ℝ) + 1) ^ γ - ((k : ℝ) + 1) ^ γ) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            push_cast
            ring_nf
          rw [heq, htel]
          simp
      _ = ((n : ℝ) + 1) ^ γ - 1 := by simp
  refine (le_inv_mul_iff₀ hγ_pos).mpr ?_
  linarith

private lemma zeroSumLiftMatrix_abs_entry_le_norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : zeroSumSubmodule ι →L[ℝ] zeroSumSubmodule ι) (a b : ι) :
    |zeroSumLiftMatrix T a b| ≤ ‖T‖ := by
  have he : ‖WithLp.toLp 2 (Pi.single b (1 : ℝ) : ι → ℝ)‖ ≤ 1 := by
    rw [PiLp.norm_eq_of_L2]
    simp [Pi.single_apply]
  have hcomp : |zeroSumLiftMatrix T a b| ≤
      ‖T (zeroSumProj ι (WithLp.toLp 2 (Pi.single b (1 : ℝ) : ι → ℝ)))‖ := by
    rw [zeroSumLiftMatrix_apply_eq]
    exact (Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le _ a)
  refine hcomp.trans ?_
  calc ‖T (zeroSumProj ι (WithLp.toLp 2 (Pi.single b (1 : ℝ) : ι → ℝ)))‖
      ≤ ‖T‖ * ‖zeroSumProj ι (WithLp.toLp 2 (Pi.single b (1 : ℝ) : ι → ℝ))‖ := T.le_opNorm _
    _ ≤ ‖T‖ * ‖WithLp.toLp 2 (Pi.single b (1 : ℝ) : ι → ℝ)‖ :=
        mul_le_mul_of_nonneg_left (norm_zeroSumProj_le _) (norm_nonneg _)
    _ ≤ ‖T‖ * 1 := mul_le_mul_of_nonneg_left he (norm_nonneg _)
    _ = ‖T‖ := mul_one _

private lemma zeroSumLiftMatrix_inner_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : zeroSumSubmodule ι →L[ℝ] zeroSumSubmodule ι) (a b : ι) :
    zeroSumLiftMatrix T a b =
      ⟪zeroSumProj ι (WithLp.toLp 2 (Pi.single a (1 : ℝ) : ι → ℝ)),
        T (zeroSumProj ι (WithLp.toLp 2 (Pi.single b (1 : ℝ) : ι → ℝ)))⟫ := by
  rw [zeroSumLiftMatrix_apply_eq, inner_zeroSumProj_left, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma zeroSumLiftMatrix_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S T : zeroSumSubmodule ι →L[ℝ] zeroSumSubmodule ι) (a b : ι) :
    zeroSumLiftMatrix (S + T) a b = zeroSumLiftMatrix S a b + zeroSumLiftMatrix T a b := by
  simp only [zeroSumLiftMatrix_apply_eq, add_apply, Submodule.coe_add, PiLp.add_apply]

private lemma zeroSumLiftMatrix_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S T : zeroSumSubmodule ι →L[ℝ] zeroSumSubmodule ι) (a b : ι) :
    zeroSumLiftMatrix (S - T) a b = zeroSumLiftMatrix S a b - zeroSumLiftMatrix T a b := by
  simp only [zeroSumLiftMatrix_apply_eq, sub_apply, Submodule.coe_sub, PiLp.sub_apply]

private lemma zeroSumLiftMatrix_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) (S : zeroSumSubmodule ι →L[ℝ] zeroSumSubmodule ι) (a b : ι) :
    zeroSumLiftMatrix (c • S) a b = c * zeroSumLiftMatrix S a b := by
  simp only [zeroSumLiftMatrix_apply_eq, smul_apply, SetLike.val_smul, PiLp.smul_apply,
    smul_eq_mul]

private lemma zeroSumLiftMatrix_sum {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset α) (f : α → zeroSumSubmodule ι →L[ℝ] zeroSumSubmodule ι) (a b : ι) :
    zeroSumLiftMatrix (∑ k ∈ s, f k) a b = ∑ k ∈ s, zeroSumLiftMatrix (f k) a b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, zeroSumLiftMatrix_apply_eq, zero_apply,
      ZeroMemClass.coe_zero, PiLp.zero_apply]
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk, zeroSumLiftMatrix_add, ih]

private lemma tendsto_inv_mul_add_one_rpow_zero {γ : ℝ} (hγ : γ < 1) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ((n : ℝ) + 1) ^ γ) atTop (𝓝 0) := by
  have heq : ∀ᶠ n : ℕ in atTop,
      (n : ℝ)⁻¹ * ((n : ℝ) + 1) ^ γ =
        (n : ℝ) ^ (-(1 - γ)) * (1 + (n : ℝ)⁻¹) ^ γ := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have h1 : (n : ℝ) + 1 = (n : ℝ) * (1 + (n : ℝ)⁻¹) := by field_simp [hn_pos.ne']
    rw [h1, Real.mul_rpow hn_pos.le (by positivity), ← Real.rpow_neg_one]
    have hmul : (n : ℝ) ^ (-1 : ℝ) * (n : ℝ) ^ γ = (n : ℝ) ^ (-(1 - γ)) := by
      rw [← Real.rpow_add hn_pos]
      congr 1
      ring
    rw [← mul_assoc, hmul]
  have hp1 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 - γ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  have hp2 : Tendsto (fun n : ℕ ↦ (1 + (n : ℝ)⁻¹) ^ γ) atTop (𝓝 ((1 + 0 : ℝ) ^ γ)) := by
    refine (ContinuousAt.tendsto (f := fun x : ℝ ↦ x ^ γ) ?_).comp ?_
    · exact Real.continuousAt_rpow_const _ _ (Or.inl (by norm_num))
    · exact (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  simp only [add_zero, Real.one_rpow] at hp2
  exact Tendsto.congr' (heq.mono fun _ h ↦ h.symm) (by simpa using hp1.mul hp2)

private lemma tendsto_inv_sqrt_mul_add_one_rpow_zero {β : ℝ} (hβ : β < 1 / 2) :
    Tendsto (fun n : ℕ ↦ (Real.sqrt n)⁻¹ * ((n : ℝ) + 1) ^ β) atTop (𝓝 0) := by
  have heq : ∀ᶠ n : ℕ in atTop,
      (Real.sqrt n)⁻¹ * ((n : ℝ) + 1) ^ β =
        (n : ℝ) ^ (-(1 / 2 - β)) * (1 + (n : ℝ)⁻¹) ^ β := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have h1 : (n : ℝ) + 1 = (n : ℝ) * (1 + (n : ℝ)⁻¹) := by field_simp [hn_pos.ne']
    have hsqrt : (Real.sqrt (n : ℝ))⁻¹ = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hn_pos.le]
    rw [hsqrt, h1, Real.mul_rpow hn_pos.le (by positivity)]
    have hmul : (n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ β = (n : ℝ) ^ (-(1 / 2 - β)) := by
      rw [← Real.rpow_add hn_pos]
      congr 1
      ring
    rw [← mul_assoc, hmul]
  have hp1 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 - β))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  have hp2 : Tendsto (fun n : ℕ ↦ (1 + (n : ℝ)⁻¹) ^ β) atTop (𝓝 ((1 + 0 : ℝ) ^ β)) := by
    refine (ContinuousAt.tendsto (f := fun x : ℝ ↦ x ^ β) ?_).comp ?_
    · exact Real.continuousAt_rpow_const _ _ (Or.inl (by norm_num))
    · exact (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  simp only [add_zero, Real.one_rpow] at hp2
  exact Tendsto.congr' (heq.mono fun _ h ↦ h.symm) (by simpa using hp1.mul hp2)

private noncomputable def cltStepOp {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A_W : W →L[ℝ] W) (T₀ θ : ℝ) (k : ℕ) : W →L[ℝ] W :=
  ContinuousLinearMap.id ℝ W + (1 / urnTotalWeight T₀ θ k) • A_W

private noncomputable def cltErrorOp {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [CompleteSpace W]
    (A_W Q_W M_W : W →L[ℝ] W) (T₀ θ : ℝ) (k : ℕ) : W →L[ℝ] W :=
  M_W + (k : ℝ) • (cltStepOp A_W T₀ θ k ∘L Q_W ∘L (cltStepOp A_W T₀ θ k).adjoint) -
    ((k : ℝ) + 1) • Q_W

private lemma cltErrorOp_eq {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [CompleteSpace W]
    (A_W Q_W M_W : W →L[ℝ] W) {T₀ θ : ℝ} (hTk_ne : ∀ k : ℕ, urnTotalWeight T₀ θ k ≠ 0)
    (hAQ : A_W ∘L Q_W + Q_W ∘L A_W.adjoint = θ • (Q_W - M_W)) (k : ℕ) :
    cltErrorOp A_W Q_W M_W T₀ θ k =
      (T₀ / urnTotalWeight T₀ θ k) • (M_W - Q_W) +
        ((k : ℝ) / urnTotalWeight T₀ θ k ^ 2) • (A_W ∘L Q_W ∘L A_W.adjoint) := by
  have hL_adj : (cltStepOp A_W T₀ θ k).adjoint =
      ContinuousLinearMap.id ℝ W + (1 / urnTotalWeight T₀ θ k) • A_W.adjoint := by
    simp [cltStepOp, map_add, map_smul, ContinuousLinearMap.adjoint_id]
  have hconj : cltStepOp A_W T₀ θ k ∘L Q_W ∘L (cltStepOp A_W T₀ θ k).adjoint =
      Q_W + (1 / urnTotalWeight T₀ θ k) • (A_W ∘L Q_W + Q_W ∘L A_W.adjoint) +
        (1 / urnTotalWeight T₀ θ k ^ 2) • (A_W ∘L Q_W ∘L A_W.adjoint) := by
    ext x
    have hsq : (1 / urnTotalWeight T₀ θ k) * (1 / urnTotalWeight T₀ θ k) =
        1 / urnTotalWeight T₀ θ k ^ 2 := by ring
    rw [hL_adj, cltStepOp]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, map_add, map_smul, smul_add, smul_smul, hsq]
    module
  have hT : urnTotalWeight T₀ θ k = T₀ + (k : ℝ) * θ := urnTotalWeight_def T₀ θ k
  have hTk : T₀ + (k : ℝ) * θ ≠ 0 := hT ▸ hTk_ne k
  have hM_c : (1 : ℝ) - (k : ℝ) * (1 / urnTotalWeight T₀ θ k * θ) =
      T₀ / urnTotalWeight T₀ θ k := by
    rw [hT]; field_simp [hTk]; ring
  have hQ_c : (k : ℝ) + (k : ℝ) * (1 / urnTotalWeight T₀ θ k * θ) - ((k : ℝ) + 1) =
      -(T₀ / urnTotalWeight T₀ θ k) := by
    rw [hT]; field_simp [hTk]; ring
  have hA_c : (k : ℝ) * (1 / urnTotalWeight T₀ θ k ^ 2) =
      (k : ℝ) / urnTotalWeight T₀ θ k ^ 2 := by ring
  ext x
  rw [cltErrorOp, hconj, hAQ]
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_add, smul_sub,
    smul_smul]
  calc M_W x + ((k : ℝ) • Q_W x + (((k : ℝ) * (1 / urnTotalWeight T₀ θ k * θ)) • Q_W x -
          ((k : ℝ) * (1 / urnTotalWeight T₀ θ k * θ)) • M_W x) +
          ((k : ℝ) * (1 / urnTotalWeight T₀ θ k ^ 2)) • A_W (Q_W (A_W.adjoint x))) -
        ((k : ℝ) + 1) • Q_W x
      = (1 - (k : ℝ) * (1 / urnTotalWeight T₀ θ k * θ)) • M_W x +
          ((k : ℝ) + (k : ℝ) * (1 / urnTotalWeight T₀ θ k * θ) - ((k : ℝ) + 1)) • Q_W x +
          ((k : ℝ) * (1 / urnTotalWeight T₀ θ k ^ 2)) • A_W (Q_W (A_W.adjoint x)) := by
        module
    _ = (T₀ / urnTotalWeight T₀ θ k) • M_W x + (-(T₀ / urnTotalWeight T₀ θ k)) • Q_W x +
          ((k : ℝ) / urnTotalWeight T₀ θ k ^ 2) • A_W (Q_W (A_W.adjoint x)) := by
        rw [hM_c, hQ_c, hA_c]
    _ = (T₀ / urnTotalWeight T₀ θ k) • M_W x - (T₀ / urnTotalWeight T₀ θ k) • Q_W x +
          ((k : ℝ) / urnTotalWeight T₀ θ k ^ 2) • A_W (Q_W (A_W.adjoint x)) := by
        rw [neg_smul, ← sub_eq_add_neg]

private lemma cltTelescoping_cov_diff {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [CompleteSpace W]
    (A_W Q_W M_W : W →L[ℝ] W) (T₀ θ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ)⁻¹ • ∑ k ∈ Finset.range n,
      urnTransitionProduct A_W T₀ θ (k + 1) n ∘L M_W ∘L
        (urnTransitionProduct A_W T₀ θ (k + 1) n).adjoint) - Q_W =
      (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n,
        urnTransitionProduct A_W T₀ θ (k + 1) n ∘L cltErrorOp A_W Q_W M_W T₀ θ k ∘L
          (urnTransitionProduct A_W T₀ θ (k + 1) n).adjoint := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let G : ℕ → (W →L[ℝ] W) := fun k ↦
    (k : ℝ) • (urnTransitionProduct A_W T₀ θ k n ∘L Q_W ∘L
      (urnTransitionProduct A_W T₀ θ k n).adjoint)
  have hstep : ∀ k ∈ Finset.range n,
      urnTransitionProduct A_W T₀ θ (k + 1) n ∘L cltErrorOp A_W Q_W M_W T₀ θ k ∘L
        (urnTransitionProduct A_W T₀ θ (k + 1) n).adjoint =
      urnTransitionProduct A_W T₀ θ (k + 1) n ∘L M_W ∘L
        (urnTransitionProduct A_W T₀ θ (k + 1) n).adjoint + (G k - G (k + 1)) := by
    intro k hk
    have hkn : k < n := Finset.mem_range.mp hk
    have hcompL : urnTransitionProduct A_W T₀ θ (k + 1) n ∘L cltStepOp A_W T₀ θ k =
        urnTransitionProduct A_W T₀ θ k n := by
      have h1 := urnTransitionProduct_comp A_W T₀ θ (k := k) (m := k + 1) (n := n) k.le_succ hkn
      have hstep1 : urnTransitionProduct A_W T₀ θ k (k + 1) = cltStepOp A_W T₀ θ k := by
        rw [urnTransitionProduct_succ_of_le A_W T₀ θ le_rfl, urnTransitionProduct_self,
          ContinuousLinearMap.comp_id]
        rfl
      rwa [hstep1] at h1
    have hcompR : (cltStepOp A_W T₀ θ k).adjoint ∘L
        (urnTransitionProduct A_W T₀ θ (k + 1) n).adjoint =
        (urnTransitionProduct A_W T₀ θ k n).adjoint := by
      rw [← ContinuousLinearMap.adjoint_comp, hcompL]
    ext x
    have hL : ∀ y, urnTransitionProduct A_W T₀ θ (k + 1) n (cltStepOp A_W T₀ θ k y) =
        urnTransitionProduct A_W T₀ θ k n y := fun y ↦
      congrArg (fun T : W →L[ℝ] W ↦ T y) hcompL
    have hR : ∀ y, (cltStepOp A_W T₀ θ k).adjoint
        ((urnTransitionProduct A_W T₀ θ (k + 1) n).adjoint y) =
        (urnTransitionProduct A_W T₀ θ k n).adjoint y := fun y ↦
      congrArg (fun T : W →L[ℝ] W ↦ T y) hcompR
    simp only [cltErrorOp, G, add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      map_add, map_sub, map_smul, hL, hR]
    push_cast
    module
  have htele_sum : ∑ k ∈ Finset.range n,
      urnTransitionProduct A_W T₀ θ (k + 1) n ∘L cltErrorOp A_W Q_W M_W T₀ θ k ∘L
        (urnTransitionProduct A_W T₀ θ (k + 1) n).adjoint =
      (∑ k ∈ Finset.range n,
        urnTransitionProduct A_W T₀ θ (k + 1) n ∘L M_W ∘L
          (urnTransitionProduct A_W T₀ θ (k + 1) n).adjoint) - (n : ℝ) • Q_W := by
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_range_sub' G n]
    have hG0 : G 0 = 0 := by simp [G]
    have hGn : G n = (n : ℝ) • Q_W := by
      simp [G, urnTransitionProduct_self, ContinuousLinearMap.adjoint_id]
    rw [hG0, hGn, zero_sub]
    abel
  rw [htele_sum, smul_sub, smul_smul, inv_mul_cancel₀ hn_ne, one_smul]

private lemma rpow_sq_eq {x β : ℝ} (hx : 0 ≤ x) : (x ^ β) ^ (2 : ℕ) = x ^ (2 * β) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, Nat.cast_ofNat, mul_comm]

private lemma cltDetCovTendsto {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {θ T₀ : ℝ} (hrow : ∀ c, ∑ j, A c j = θ)
    (hT₀ : 0 < T₀) (hθ : 0 < θ)
    {v₁ : ι → ℝ} (hv₁_sum : ∑ j : ι, v₁ j = 1)
    (hroots : ∀ z : ℂ,
      aeval z (urnZeroSumCLM A θ hrow).toLinearMap.charpoly = 0 → z.re < θ / 2)
    {C_Ψ β : ℝ} (hβ₀ : 0 < β) (hβ_lt : β < 1 / 2)
    (hΨ_bound : ∀ {k n : ℕ}, k ≤ n →
      ‖urnTransitionProduct (urnZeroSumCLM A θ hrow) T₀ θ k n‖ ≤
        C_Ψ * (((n : ℝ) + 1) / ((k : ℝ) + 1)) ^ β) :
    Tendsto (fun n : ℕ ↦
      ‖((n : ℝ)⁻¹ • ∑ k ∈ Finset.range n,
        urnTransitionProduct (urnZeroSumCLM A θ hrow) T₀ θ (k + 1) n ∘L
          zeroSumRestrictCLM (urnStepCovMatrix A v₁) ∘L
          (urnTransitionProduct (urnZeroSumCLM A θ hrow) T₀ θ (k + 1) n).adjoint) -
        zeroSumRestrictCLM (urnAsymptoticCov A θ v₁ hrow)‖) atTop (𝓝 0) := by
  let A_W := urnZeroSumCLM A θ hrow
  let Sigma_inf := urnAsymptoticCov A θ v₁ hrow
  let Q_W := zeroSumRestrictCLM Sigma_inf
  let M_W := zeroSumRestrictCLM (urnStepCovMatrix A v₁)
  have hlyap_W : θ • Q_W = A_W ∘L Q_W + Q_W ∘L A_W.adjoint + θ • M_W := by
    have hmat := urnAsymptoticCov_lyapunov A hrow hθ hv₁_sum hroots
    have hbr := (zeroSumRestrictCLM_lyapunov A Sigma_inf θ hrow
      (urnAsymptoticCov_row_sum A θ v₁ hrow)
      (urnAsymptoticCov_col_sum A θ v₁ hrow)).2.2
    have hcon : zeroSumRestrictCLM (θ • Sigma_inf) =
        zeroSumRestrictCLM (Aᵀ * Sigma_inf + Sigma_inf * A + θ • urnStepCovMatrix A v₁) :=
      congrArg _ hmat
    have hsmul : ∀ S : Matrix ι ι ℝ, zeroSumRestrictCLM (θ • S) = θ • zeroSumRestrictCLM S :=
      fun S ↦ by ext x i; simp [zeroSumRestrictCLM_apply, Matrix.smul_mulVec, map_smul]
    have hadd : ∀ S T : Matrix ι ι ℝ,
        zeroSumRestrictCLM (S + T) = zeroSumRestrictCLM S + zeroSumRestrictCLM T :=
      fun S T ↦ by ext x i; simp [zeroSumRestrictCLM_apply, Matrix.add_mulVec, map_add]
    rw [hsmul, hadd, hbr, hsmul] at hcon
    exact hcon
  have hAQ : A_W ∘L Q_W + Q_W ∘L A_W.adjoint = θ • (Q_W - M_W) := by
    ext x j
    have happ := congrArg (fun T : zeroSumSubmodule ι →L[ℝ] zeroSumSubmodule ι ↦
      (T x : EuclideanSpace ℝ ι) j) hlyap_W
    simp only [add_apply, sub_apply, smul_apply, Submodule.coe_add, AddSubgroupClass.coe_sub,
      SetLike.val_smul, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul] at happ ⊢
    linarith
  have hE_eq := cltErrorOp_eq A_W Q_W M_W (fun k ↦ (urnTotalWeight_pos hT₀ hθ k).ne') hAQ
  let C_E : ℝ := (T₀ / min T₀ θ) * ‖M_W - Q_W‖ +
    (1 / (min T₀ θ) ^ 2) * ‖A_W ∘L Q_W ∘L A_W.adjoint‖
  have hC_E_nn : 0 ≤ C_E := by positivity
  have hC_Ψ_nn : 0 ≤ C_Ψ := by
    have h0 := hΨ_bound (k := 0) (n := 0) le_rfl
    simp only [Nat.cast_zero, zero_add, div_one, Real.one_rpow, mul_one] at h0
    exact (norm_nonneg _).trans h0
  have hE_norm : ∀ k : ℕ, ‖cltErrorOp A_W Q_W M_W T₀ θ k‖ ≤ C_E / ((k : ℝ) + 1) := fun k ↦ by
    let c₀ : ℝ := min T₀ θ
    have hc₀ : 0 < c₀ := lt_min hT₀ hθ
    have hTk_ge : c₀ * ((k : ℝ) + 1) ≤ urnTotalWeight T₀ θ k := by
      rw [urnTotalWeight_def]
      have h1 : c₀ ≤ T₀ := min_le_left _ _
      have h2 : c₀ ≤ θ := min_le_right _ _
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hTk_pos := urnTotalWeight_pos hT₀ hθ k
    rw [hE_eq k]
    calc ‖(T₀ / urnTotalWeight T₀ θ k) • (M_W - Q_W) +
            ((k : ℝ) / urnTotalWeight T₀ θ k ^ 2) • (A_W ∘L Q_W ∘L A_W.adjoint)‖
        ≤ ‖(T₀ / urnTotalWeight T₀ θ k) • (M_W - Q_W)‖ +
            ‖((k : ℝ) / urnTotalWeight T₀ θ k ^ 2) • (A_W ∘L Q_W ∘L A_W.adjoint)‖ :=
          norm_add_le _ _
      _ = (T₀ / urnTotalWeight T₀ θ k) * ‖M_W - Q_W‖ +
            ((k : ℝ) / urnTotalWeight T₀ θ k ^ 2) * ‖A_W ∘L Q_W ∘L A_W.adjoint‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
            Real.norm_of_nonneg (by positivity)]
      _ ≤ (T₀ / (c₀ * ((k : ℝ) + 1))) * ‖M_W - Q_W‖ +
            (((k : ℝ) + 1) / (c₀ * ((k : ℝ) + 1)) ^ 2) * ‖A_W ∘L Q_W ∘L A_W.adjoint‖ := by
          refine add_le_add
            (mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_left hT₀.le (by positivity) hTk_ge) (norm_nonneg _))
            (mul_le_mul_of_nonneg_right
              (div_le_div₀ (by positivity) (by linarith) (by positivity)
                (pow_le_pow_left₀ (by positivity) hTk_ge 2))
              (norm_nonneg _))
      _ = C_E / ((k : ℝ) + 1) := by
          have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
          dsimp [C_E, c₀]
          field_simp [hc₀.ne', hk1]
  have hS_sum : Summable (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-(1 + 2 * β))) :=
    summable_one_div_add_one_rpow (by linarith)
  let C_sum : ℝ := ∑' k : ℕ, ((k : ℝ) + 1) ^ (-(1 + 2 * β))
  have hbound : ∀ᶠ n : ℕ in atTop,
      ‖((n : ℝ)⁻¹ • ∑ k ∈ Finset.range n,
        urnTransitionProduct A_W T₀ θ (k + 1) n ∘L M_W ∘L
          (urnTransitionProduct A_W T₀ θ (k + 1) n).adjoint) - Q_W‖ ≤
        (C_Ψ ^ 2 * C_E * C_sum) * ((n : ℝ)⁻¹ * ((n : ℝ) + 1) ^ (2 * β)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [cltTelescoping_cov_diff A_W Q_W M_W T₀ θ hn, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    have hsum_le : ‖∑ k ∈ Finset.range n,
        urnTransitionProduct A_W T₀ θ (k + 1) n ∘L cltErrorOp A_W Q_W M_W T₀ θ k ∘L
          (urnTransitionProduct A_W T₀ θ (k + 1) n).adjoint‖ ≤
        (C_Ψ ^ 2 * C_E * ((n : ℝ) + 1) ^ (2 * β)) * C_sum := by
      calc ‖∑ k ∈ Finset.range n,
            urnTransitionProduct A_W T₀ θ (k + 1) n ∘L cltErrorOp A_W Q_W M_W T₀ θ k ∘L
              (urnTransitionProduct A_W T₀ θ (k + 1) n).adjoint‖
          ≤ ∑ k ∈ Finset.range n,
              ‖urnTransitionProduct A_W T₀ θ (k + 1) n ∘L cltErrorOp A_W Q_W M_W T₀ θ k ∘L
                (urnTransitionProduct A_W T₀ θ (k + 1) n).adjoint‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range n,
              (C_Ψ ^ 2 * C_E * ((n : ℝ) + 1) ^ (2 * β)) *
                ((k : ℝ) + 1) ^ (-(1 + 2 * β)) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hkn : k + 1 ≤ n := Finset.mem_range.mp hk
            have hΨ := hΨ_bound hkn
            have hnorm_adj : ‖(urnTransitionProduct A_W T₀ θ (k + 1) n).adjoint‖ =
                ‖urnTransitionProduct A_W T₀ θ (k + 1) n‖ :=
              ContinuousLinearMap.adjoint.norm_map _
            have hprod_le : ‖urnTransitionProduct A_W T₀ θ (k + 1) n‖ ^ 2 ≤
                C_Ψ ^ 2 * ((n : ℝ) + 1) ^ (2 * β) * ((k : ℝ) + 1) ^ (-(2 * β)) := by
              calc ‖urnTransitionProduct A_W T₀ θ (k + 1) n‖ ^ 2
                  ≤ (C_Ψ * (((n : ℝ) + 1) / (((k + 1 : ℕ) : ℝ) + 1)) ^ β) ^ 2 :=
                    pow_le_pow_left₀ (norm_nonneg _) hΨ 2
                _ ≤ (C_Ψ * (((n : ℝ) + 1) / ((k : ℝ) + 1)) ^ β) ^ 2 := by
                    refine pow_le_pow_left₀ (by positivity)
                      (mul_le_mul_of_nonneg_left ?_ hC_Ψ_nn) 2
                    refine Real.rpow_le_rpow (by positivity) ?_ hβ₀.le
                    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
                    push_cast
                    linarith
                _ = C_Ψ ^ 2 * ((n : ℝ) + 1) ^ (2 * β) * ((k : ℝ) + 1) ^ (-(2 * β)) := by
                    rw [mul_pow, Real.div_rpow (by positivity) (by positivity), div_pow,
                      rpow_sq_eq (by positivity), rpow_sq_eq (by positivity),
                      div_eq_mul_inv, ← Real.rpow_neg (by positivity)]
                    ring
            have hk_rpow : ((k : ℝ) + 1) ^ (-(2 * β)) * (1 / ((k : ℝ) + 1)) =
                ((k : ℝ) + 1) ^ (-(1 + 2 * β)) := by
              rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add (by positivity)]
              congr 1
              ring
            calc ‖urnTransitionProduct A_W T₀ θ (k + 1) n ∘L cltErrorOp A_W Q_W M_W T₀ θ k ∘L
                    (urnTransitionProduct A_W T₀ θ (k + 1) n).adjoint‖
                ≤ ‖urnTransitionProduct A_W T₀ θ (k + 1) n‖ *
                    (‖cltErrorOp A_W Q_W M_W T₀ θ k‖ *
                      ‖(urnTransitionProduct A_W T₀ θ (k + 1) n).adjoint‖) :=
                  (ContinuousLinearMap.opNorm_comp_le _ _).trans
                    (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _)
                      (norm_nonneg _))
              _ = ‖urnTransitionProduct A_W T₀ θ (k + 1) n‖ ^ 2 *
                    ‖cltErrorOp A_W Q_W M_W T₀ θ k‖ := by rw [hnorm_adj]; ring
              _ ≤ (C_Ψ ^ 2 * ((n : ℝ) + 1) ^ (2 * β) * ((k : ℝ) + 1) ^ (-(2 * β))) *
                    (C_E / ((k : ℝ) + 1)) :=
                  mul_le_mul hprod_le (hE_norm k) (norm_nonneg _) (by positivity)
              _ = (C_Ψ ^ 2 * C_E * ((n : ℝ) + 1) ^ (2 * β)) *
                    (((k : ℝ) + 1) ^ (-(2 * β)) * (1 / ((k : ℝ) + 1))) := by ring
              _ = (C_Ψ ^ 2 * C_E * ((n : ℝ) + 1) ^ (2 * β)) *
                    ((k : ℝ) + 1) ^ (-(1 + 2 * β)) := by rw [hk_rpow]
        _ = (C_Ψ ^ 2 * C_E * ((n : ℝ) + 1) ^ (2 * β)) *
              ∑ k ∈ Finset.range n, ((k : ℝ) + 1) ^ (-(1 + 2 * β)) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (C_Ψ ^ 2 * C_E * ((n : ℝ) + 1) ^ (2 * β)) * C_sum := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact hS_sum.sum_le_tsum _ fun _ _ ↦ by positivity
    refine (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq ?_
    ring
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound
    (by
      simpa using (tendsto_inv_mul_add_one_rpow_zero (by linarith : 2 * β < 1)).const_mul
        (C_Ψ ^ 2 * C_E * C_sum))

private lemma cltRandCovRemainderTendsto {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A_W M_W : zeroSumSubmodule ι →L[ℝ] zeroSumSubmodule ι) (T₀ θ : ℝ)
    {C_Ψ β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1 / 2)
    (hΨ_bound : ∀ {k n : ℕ}, k ≤ n →
      ‖urnTransitionProduct A_W T₀ θ k n‖ ≤ C_Ψ * (((n : ℝ) + 1) / ((k : ℝ) + 1)) ^ β)
    (D : ℕ → zeroSumSubmodule ι →L[ℝ] zeroSumSubmodule ι)
    (hD_lim : Tendsto (fun k : ℕ ↦ ‖D k - M_W‖) atTop (𝓝 0))
    {C_M : ℝ} (_hCM_nn : 0 ≤ C_M) (hD_bd : ∀ k : ℕ, ‖D k - M_W‖ ≤ C_M) (a b : ι) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
      zeroSumLiftMatrix
        (urnTransitionProduct A_W T₀ θ (k + 1) n ∘L (D k - M_W) ∘L
          (urnTransitionProduct A_W T₀ θ (k + 1) n).adjoint) a b) atTop (𝓝 0) := by
  have hC_Ψ_nn : 0 ≤ C_Ψ := by
    have h0 := hΨ_bound (k := 0) (n := 0) le_rfl
    simp only [Nat.cast_zero, zero_add, div_one, Real.one_rpow, mul_one] at h0
    exact (norm_nonneg _).trans h0
  refine Metric.tendsto_nhds.mpr fun η hη ↦ ?_
  let γ : ℝ := 1 - 2 * β
  have hγ_pos : 0 < γ := by dsimp [γ]; linarith
  let δ : ℝ := η * γ / (4 * (C_Ψ ^ 2 + 1))
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hD_lim.eventually (Iio_mem_nhds hδ_pos))
  let C_head : ℝ := C_Ψ ^ 2 * C_M * ∑ k ∈ Finset.range K₀, ((k : ℝ) + 2) ^ (-(2 * β))
  have hhead_lim : Tendsto (fun n : ℕ ↦
      C_head * ((n : ℝ)⁻¹ * ((n : ℝ) + 1) ^ (2 * β))) atTop (𝓝 0) := by
    simpa using (tendsto_inv_mul_add_one_rpow_zero (by linarith : 2 * β < 1)).const_mul C_head
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hhead_lim.eventually (Iio_mem_nhds (half_pos hη)))
  rw [eventually_atTop]
  refine ⟨max N₁ (max K₀ 1), fun n hn ↦ ?_⟩
  have hn_pos : 1 ≤ n := le_trans (le_max_right K₀ 1) (le_trans (le_max_right N₁ _) hn)
  have hn_K₀ : K₀ ≤ n := le_trans (le_max_left K₀ 1) (le_trans (le_max_right N₁ _) hn)
  have hn_N₁ : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have habs_sum : |(n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
      zeroSumLiftMatrix
        (urnTransitionProduct A_W T₀ θ (k + 1) n ∘L (D k - M_W) ∘L
          (urnTransitionProduct A_W T₀ θ (k + 1) n).adjoint) a b| ≤
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
        C_Ψ ^ 2 * ((n : ℝ) + 1) ^ (2 * β) * ((k : ℝ) + 2) ^ (-(2 * β)) * ‖D k - M_W‖ := by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
      (inv_nonneg.mpr (Nat.cast_nonneg _))
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hkn : k + 1 ≤ n := Finset.mem_range.mp hk
    have hΨ := hΨ_bound hkn
    have hnorm_adj : ‖(urnTransitionProduct A_W T₀ θ (k + 1) n).adjoint‖ =
        ‖urnTransitionProduct A_W T₀ θ (k + 1) n‖ :=
      ContinuousLinearMap.adjoint.norm_map _
    have hprod_le : ‖urnTransitionProduct A_W T₀ θ (k + 1) n‖ ^ 2 ≤
        C_Ψ ^ 2 * ((n : ℝ) + 1) ^ (2 * β) * ((k : ℝ) + 2) ^ (-(2 * β)) := by
      calc ‖urnTransitionProduct A_W T₀ θ (k + 1) n‖ ^ 2
          ≤ (C_Ψ * (((n : ℝ) + 1) / (((k + 1 : ℕ) : ℝ) + 1)) ^ β) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hΨ 2
        _ = C_Ψ ^ 2 * ((n : ℝ) + 1) ^ (2 * β) * ((k : ℝ) + 2) ^ (-(2 * β)) := by
            have hk2 : (((k + 1 : ℕ) : ℝ) + 1) = (k : ℝ) + 2 := by push_cast; ring
            rw [hk2, mul_pow, Real.div_rpow (by positivity) (by positivity), div_pow,
              rpow_sq_eq (by positivity), rpow_sq_eq (by positivity),
              div_eq_mul_inv, ← Real.rpow_neg (by positivity)]
            ring
    refine (zeroSumLiftMatrix_abs_entry_le_norm _ a b).trans ?_
    calc ‖urnTransitionProduct A_W T₀ θ (k + 1) n ∘L (D k - M_W) ∘L
            (urnTransitionProduct A_W T₀ θ (k + 1) n).adjoint‖
        ≤ ‖urnTransitionProduct A_W T₀ θ (k + 1) n‖ *
            (‖D k - M_W‖ * ‖(urnTransitionProduct A_W T₀ θ (k + 1) n).adjoint‖) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ = ‖urnTransitionProduct A_W T₀ θ (k + 1) n‖ ^ 2 * ‖D k - M_W‖ := by rw [hnorm_adj]; ring
      _ ≤ (C_Ψ ^ 2 * ((n : ℝ) + 1) ^ (2 * β) * ((k : ℝ) + 2) ^ (-(2 * β))) * ‖D k - M_W‖ :=
          mul_le_mul_of_nonneg_right hprod_le (norm_nonneg _)
  have hsplit_sum :
      (∑ k ∈ Finset.range n, C_Ψ ^ 2 * ((n : ℝ) + 1) ^ (2 * β) * ((k : ℝ) + 2) ^ (-(2 * β)) *
        ‖D k - M_W‖) ≤
      C_head * ((n : ℝ) + 1) ^ (2 * β) +
        (C_Ψ ^ 2 * δ * ((n : ℝ) + 1) ^ (2 * β)) *
          ∑ k ∈ Finset.range n, ((k : ℝ) + 2) ^ (-(2 * β)) := by
    rw [← Finset.sum_range_add_sum_Ico _ hn_K₀]
    have h1 : ∑ k ∈ Finset.range K₀, C_Ψ ^ 2 * ((n : ℝ) + 1) ^ (2 * β) *
        ((k : ℝ) + 2) ^ (-(2 * β)) * ‖D k - M_W‖ ≤ C_head * ((n : ℝ) + 1) ^ (2 * β) := by
      calc ∑ k ∈ Finset.range K₀, C_Ψ ^ 2 * ((n : ℝ) + 1) ^ (2 * β) *
            ((k : ℝ) + 2) ^ (-(2 * β)) * ‖D k - M_W‖
          ≤ ∑ k ∈ Finset.range K₀, C_Ψ ^ 2 * ((n : ℝ) + 1) ^ (2 * β) *
              ((k : ℝ) + 2) ^ (-(2 * β)) * C_M :=
            Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hD_bd k) (by positivity)
        _ = C_head * ((n : ℝ) + 1) ^ (2 * β) := by
            dsimp [C_head]
            rw [Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun k _ ↦ by ring
    have h2 : ∑ k ∈ Finset.Ico K₀ n, C_Ψ ^ 2 * ((n : ℝ) + 1) ^ (2 * β) *
        ((k : ℝ) + 2) ^ (-(2 * β)) * ‖D k - M_W‖ ≤
        (C_Ψ ^ 2 * δ * ((n : ℝ) + 1) ^ (2 * β)) *
          ∑ k ∈ Finset.range n, ((k : ℝ) + 2) ^ (-(2 * β)) := by
      calc ∑ k ∈ Finset.Ico K₀ n, C_Ψ ^ 2 * ((n : ℝ) + 1) ^ (2 * β) *
            ((k : ℝ) + 2) ^ (-(2 * β)) * ‖D k - M_W‖
          ≤ ∑ k ∈ Finset.Ico K₀ n, (C_Ψ ^ 2 * δ * ((n : ℝ) + 1) ^ (2 * β)) *
              ((k : ℝ) + 2) ^ (-(2 * β)) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk_ge := (Finset.mem_Ico.mp hk).1
            have hlt : ‖D k - M_W‖ ≤ δ := (hK₀ k hk_ge).le
            have hm := mul_le_mul_of_nonneg_left hlt
              (by positivity : 0 ≤ C_Ψ ^ 2 * ((n : ℝ) + 1) ^ (2 * β) *
                ((k : ℝ) + 2) ^ (-(2 * β)))
            linarith [show C_Ψ ^ 2 * ((n : ℝ) + 1) ^ (2 * β) * ((k : ℝ) + 2) ^ (-(2 * β)) * δ =
              (C_Ψ ^ 2 * δ * ((n : ℝ) + 1) ^ (2 * β)) * ((k : ℝ) + 2) ^ (-(2 * β)) by ring]
        _ = (C_Ψ ^ 2 * δ * ((n : ℝ) + 1) ^ (2 * β)) *
              ∑ k ∈ Finset.Ico K₀ n, ((k : ℝ) + 2) ^ (-(2 * β)) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (C_Ψ ^ 2 * δ * ((n : ℝ) + 1) ^ (2 * β)) *
              ∑ k ∈ Finset.range n, ((k : ℝ) + 2) ^ (-(2 * β)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact Finset.sum_le_sum_of_subset_of_nonneg
              (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2) fun _ _ _ ↦ by positivity
    exact add_le_add h1 h2
  have htail_bd : (n : ℝ)⁻¹ * ((C_Ψ ^ 2 * δ * ((n : ℝ) + 1) ^ (2 * β)) *
      ∑ k ∈ Finset.range n, ((k : ℝ) + 2) ^ (-(2 * β))) < η / 2 := by
    have hrpow := sum_range_rpow_neg_le hβ₀ hβ₁ n
    have hrpow_prod : ((n : ℝ) + 1) ^ (2 * β) * ((n : ℝ) + 1) ^ (1 - 2 * β) = (n : ℝ) + 1 := by
      rw [← Real.rpow_add (by positivity)]; simp
    have hn_ratio : (n : ℝ)⁻¹ * ((n : ℝ) + 1) ≤ 2 := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn_pos
      rw [inv_mul_le_iff₀ (by positivity)]
      linarith
    calc (n : ℝ)⁻¹ * ((C_Ψ ^ 2 * δ * ((n : ℝ) + 1) ^ (2 * β)) *
          ∑ k ∈ Finset.range n, ((k : ℝ) + 2) ^ (-(2 * β)))
        ≤ (n : ℝ)⁻¹ * ((C_Ψ ^ 2 * δ * ((n : ℝ) + 1) ^ (2 * β)) * (γ⁻¹ * ((n : ℝ) + 1) ^ γ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hrpow (by positivity)) (by positivity)
      _ = (C_Ψ ^ 2 * δ * γ⁻¹) * ((n : ℝ)⁻¹ * (((n : ℝ) + 1) ^ (2 * β) *
            ((n : ℝ) + 1) ^ (1 - 2 * β))) := by dsimp [γ]; ring
      _ = (C_Ψ ^ 2 * δ * γ⁻¹) * ((n : ℝ)⁻¹ * ((n : ℝ) + 1)) := by rw [hrpow_prod]
      _ ≤ (C_Ψ ^ 2 * δ * γ⁻¹) * 2 := mul_le_mul_of_nonneg_left hn_ratio (by positivity)
      _ < η / 2 := by
          dsimp [δ]
          have hden : 0 < 4 * (C_Ψ ^ 2 + 1) := by positivity
          have hlt1 : C_Ψ ^ 2 / (C_Ψ ^ 2 + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
          have hsimp : C_Ψ ^ 2 * (η * γ / (4 * (C_Ψ ^ 2 + 1))) * γ⁻¹ * 2 =
              (C_Ψ ^ 2 / (C_Ψ ^ 2 + 1)) * (η / 2) := by
            field_simp [hγ_pos.ne']; ring
          rw [hsimp]
          nlinarith
  have hhead_bd : (n : ℝ)⁻¹ * (C_head * ((n : ℝ) + 1) ^ (2 * β)) < η / 2 := by
    have := hN₁ n hn_N₁
    linarith [show (n : ℝ)⁻¹ * (C_head * ((n : ℝ) + 1) ^ (2 * β)) =
      C_head * ((n : ℝ)⁻¹ * ((n : ℝ) + 1) ^ (2 * β)) by ring]
  rw [Real.dist_eq, sub_zero]
  have hle := habs_sum.trans
    (mul_le_mul_of_nonneg_left hsplit_sum (inv_nonneg.mpr (Nat.cast_nonneg _)))
  rw [mul_add] at hle
  linarith

end CLTHelpers

namespace IsBalancedPolyaUrnProcess

section CLT

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
variable {A : Matrix ι ι ℝ} {θ : ℝ} {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
variable {P : Measure Ω} {X : ℕ → Ω → (ι → ℝ)} {ξ : ℕ → Ω → ι}

private noncomputable def cltXi (A : Matrix ι ι ℝ) (T₀ θ : ℝ) (hrow : ∀ c, ∑ j, A c j = θ)
    (X : ℕ → Ω → (ι → ℝ)) (ξ : ℕ → Ω → ι) (n k : ℕ) (ω : Ω) : EuclideanSpace ℝ ι :=
  if k < n then
    (Real.sqrt n)⁻¹ • (urnTransitionProduct (urnZeroSumCLM A θ hrow) T₀ θ (k + 1) n
      (zeroSumProj ι (urnMartingaleDiff A T₀ θ X ξ k ω)) : EuclideanSpace ℝ ι)
  else 0

private noncomputable def cltLin (A : Matrix ι ι ℝ) (T₀ θ : ℝ) (hrow : ∀ c, ∑ j, A c j = θ)
    (n k : ℕ) : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  (Real.sqrt n)⁻¹ • ((zeroSumSubmodule ι).subtypeL.comp
    ((urnTransitionProduct (urnZeroSumCLM A θ hrow) T₀ θ (k + 1) n).comp (zeroSumProj ι)))

omit [DecidableEq ι] [MeasurableSpace Ω] in
private lemma cltXi_eq (A : Matrix ι ι ℝ) (T₀ θ : ℝ) (hrow : ∀ c, ∑ j, A c j = θ)
    (X : ℕ → Ω → (ι → ℝ)) (ξ : ℕ → Ω → ι) {n k : ℕ} (hkn : k < n) (ω : Ω) :
    cltXi A T₀ θ hrow X ξ n k ω = cltLin A T₀ θ hrow n k (urnMartingaleDiff A T₀ θ X ξ k ω) := by
  simp [cltXi, cltLin, hkn]

private noncomputable def cltMk (A : Matrix ι ι ℝ) (T₀ θ : ℝ) (X : ℕ → Ω → (ι → ℝ))
    (k : ℕ) (ω : Ω) : Matrix ι ι ℝ :=
  let p : ι → ℝ := fun c ↦ X k ω c / urnTotalWeight T₀ θ k
  Aᵀ * (Matrix.diagonal p - Matrix.vecMulVec p p) * A

private lemma cltXi_isMartingaleDiffArray (h : IsBalancedPolyaUrnProcess A θ ℱ P X ξ)
    [IsFiniteMeasure P]
    {x₀ : ι → ℝ} (hx₀_pos : 0 < ∑ c : ι, x₀ c) (hx₀ : ∀ᵐ ω ∂P, X 0 ω = x₀) :
    IsMartingaleDiffArray (cltXi A (∑ c : ι, x₀ c) θ h.row_sum X ξ)
      (fun _ ↦ ℱ) id (fun _ ↦ P) := by
  rw [isMartingaleDiffArray_iff]
  intro n j hj
  let T₀ : ℝ := ∑ c : ι, x₀ c
  have hj_id : j < n := hj
  have hfn : cltXi A T₀ θ h.row_sum X ξ n j =
      fun ω ↦ cltLin A T₀ θ h.row_sum n j (urnMartingaleDiff A T₀ θ X ξ j ω) :=
    funext (cltXi_eq A T₀ θ h.row_sum X ξ hj_id)
  have hη_memLp := h.memLp_urnMartingaleDiff hx₀_pos hx₀ j 2
  have hη_int := memLp_one_iff_integrable.mp (hη_memLp.mono_exponent one_le_two)
  have hsm : StronglyMeasurable[ℱ (j + 1)] (cltXi A T₀ θ h.row_sum X ξ n j) := by
    rw [hfn]
    exact (cltLin A T₀ θ h.row_sum n j).continuous.comp_stronglyMeasurable
      (h.stronglyMeasurable_urnMartingaleDiff T₀ j)
  have hmemLp : MemLp (cltXi A T₀ θ h.row_sum X ξ n j) 2 P := by
    rw [hfn]
    exact (cltLin A T₀ θ h.row_sum n j).comp_memLp' hη_memLp
  have hint : Integrable (cltXi A T₀ θ h.row_sum X ξ n j) P :=
    memLp_one_iff_integrable.mp (hmemLp.mono_exponent one_le_two)
  have hcond : P[cltXi A T₀ θ h.row_sum X ξ n j | ℱ j] =ᵐ[P] 0 := by
    rw [hfn]
    have hcomm := (cltLin A T₀ θ h.row_sum n j).comp_condExp_comm (m := ℱ j) hη_int
    filter_upwards [hcomm.symm, h.condExp_urnMartingaleDiff_ae_eq_zero hx₀_pos hx₀ j] with
      ω h1 h2
    change (P[⇑(cltLin A T₀ θ h.row_sum n j) ∘ urnMartingaleDiff A T₀ θ X ξ j | ℱ j] ω) = 0
    rw [h1, Function.comp_apply, h2, Pi.zero_apply, map_zero]
  exact ⟨hsm, hmemLp, hint, hcond⟩

private lemma cltXi_norm_le_ae (h : IsBalancedPolyaUrnProcess A θ ℱ P X ξ)
    {x₀ : ι → ℝ} (hx₀_pos : 0 < ∑ c : ι, x₀ c) (hx₀ : ∀ᵐ ω ∂P, X 0 ω = x₀)
    {C_Ψ β : ℝ} (hβ_pos : 0 < β)
    (hΨ_bound : ∀ {k n : ℕ}, k ≤ n →
      ‖urnTransitionProduct (urnZeroSumCLM A θ h.row_sum) (∑ c : ι, x₀ c) θ k n‖ ≤
        C_Ψ * (((n : ℝ) + 1) / ((k : ℝ) + 1)) ^ β)
    (n : ℕ) {j : ℕ} (hj : j < id n) :
    ∀ᵐ ω ∂P, ‖cltXi A (∑ c : ι, x₀ c) θ h.row_sum X ξ n j ω‖ ≤
      if n = 0 then 0 else
        (C_Ψ * (2 * ∑ c : ι, ‖WithLp.toLp 2 (A c)‖)) * ((Real.sqrt n)⁻¹ * ((n : ℝ) + 1) ^ β) := by
  let T₀ : ℝ := ∑ c : ι, x₀ c
  let C_η : ℝ := 2 * ∑ c : ι, ‖WithLp.toLp 2 (A c)‖
  have hC_η_nn : 0 ≤ C_η := mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hC_Ψ_nn : 0 ≤ C_Ψ := by
    have h0 := hΨ_bound (k := 0) (n := 0) le_rfl
    simp only [Nat.cast_zero, zero_add, div_one, Real.one_rpow, mul_one] at h0
    exact (norm_nonneg _).trans h0
  have hj_lt : j < n := hj
  have hn_ne : n ≠ 0 := by omega
  filter_upwards [h.norm_urnMartingaleDiff_le_ae hx₀_pos hx₀ j] with ω hη_le
  simp only [cltXi, hj_lt, ↓reduceIte, hn_ne, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  have hΨ := hΨ_bound (k := j + 1) (n := n) hj_lt
  have hηt : ‖zeroSumProj ι (urnMartingaleDiff A T₀ θ X ξ j ω)‖ ≤ C_η :=
    (norm_zeroSumProj_le _).trans hη_le
  have hratio : (((n : ℝ) + 1) / (((j + 1 : ℕ) : ℝ) + 1)) ^ β ≤ ((n : ℝ) + 1) ^ β := by
    refine Real.rpow_le_rpow (by positivity) ?_ hβ_pos.le
    have hden : (1 : ℝ) ≤ (((j + 1 : ℕ) : ℝ) + 1) := by
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) j]
    exact div_le_self (by positivity) hden
  calc (Real.sqrt n)⁻¹ * ‖urnTransitionProduct (urnZeroSumCLM A θ h.row_sum) T₀ θ (j + 1) n
          (zeroSumProj ι (urnMartingaleDiff A T₀ θ X ξ j ω))‖
      ≤ (Real.sqrt n)⁻¹ * (‖urnTransitionProduct (urnZeroSumCLM A θ h.row_sum) T₀ θ (j + 1) n‖ *
          ‖zeroSumProj ι (urnMartingaleDiff A T₀ θ X ξ j ω)‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (by positivity)
    _ ≤ (Real.sqrt n)⁻¹ * ((C_Ψ * (((n : ℝ) + 1) / (((j + 1 : ℕ) : ℝ) + 1)) ^ β) * C_η) := by
        gcongr
    _ ≤ (Real.sqrt n)⁻¹ * ((C_Ψ * ((n : ℝ) + 1) ^ β) * C_η) := by gcongr
    _ = (C_Ψ * C_η) * ((Real.sqrt n)⁻¹ * ((n : ℝ) + 1) ^ β) := by ring

private lemma cltCondExpCovEq (h : IsBalancedPolyaUrnProcess A θ ℱ P X ξ)
    [IsProbabilityMeasure P]
    {x₀ : ι → ℝ} (hx₀_pos : 0 < ∑ c : ι, x₀ c) (hx₀ : ∀ᵐ ω ∂P, X 0 ω = x₀)
    (a b : ι) (n : ℕ) {j : ℕ} (hj : j < n) :
    P[fun ω' ↦ cltXi A (∑ c : ι, x₀ c) θ h.row_sum X ξ n j ω' a *
        cltXi A (∑ c : ι, x₀ c) θ h.row_sum X ξ n j ω' b | ℱ j] =ᵐ[P]
      fun ω ↦ (n : ℝ)⁻¹ * zeroSumLiftMatrix
        (urnTransitionProduct (urnZeroSumCLM A θ h.row_sum) (∑ c : ι, x₀ c) θ (j + 1) n ∘L
          zeroSumRestrictCLM (cltMk A (∑ c : ι, x₀ c) θ X j ω) ∘L
          (urnTransitionProduct (urnZeroSumCLM A θ h.row_sum)
            (∑ c : ι, x₀ c) θ (j + 1) n).adjoint) a b := by
  let T₀ : ℝ := ∑ c : ι, x₀ c
  let Ψ := urnTransitionProduct (urnZeroSumCLM A θ h.row_sum) T₀ θ (j + 1) n
  let e : ι → zeroSumSubmodule ι := fun c ↦ zeroSumProj ι (WithLp.toLp 2 (Pi.single c (1 : ℝ)))
  let wa : zeroSumSubmodule ι := Ψ.adjoint (e a)
  let wb : zeroSumSubmodule ι := Ψ.adjoint (e b)
  have hcoord : ∀ c : ι, ∀ ω : Ω, cltXi A T₀ θ h.row_sum X ξ n j ω c =
      (Real.sqrt n)⁻¹ * ∑ r : ι,
        ((Ψ.adjoint (e c) : zeroSumSubmodule ι) : EuclideanSpace ℝ ι) r *
          urnMartingaleDiff A T₀ θ X ξ j ω r := fun c ω ↦ by
    rw [cltXi_eq A T₀ θ h.row_sum X ξ hj ω]
    change (Real.sqrt n)⁻¹ * (Ψ (zeroSumProj ι (urnMartingaleDiff A T₀ θ X ξ j ω)) :
      EuclideanSpace ℝ ι) c = _
    congr 1
    have hinner : (Ψ (zeroSumProj ι (urnMartingaleDiff A T₀ θ X ξ j ω)) : EuclideanSpace ℝ ι) c =
        ⟪(Ψ (zeroSumProj ι (urnMartingaleDiff A T₀ θ X ξ j ω)) : EuclideanSpace ℝ ι),
          WithLp.toLp 2 (Pi.single c (1 : ℝ) : ι → ℝ)⟫ := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    rw [hinner, real_inner_comm, ← inner_zeroSumProj_left]
    change ⟪e c, Ψ (zeroSumProj ι (urnMartingaleDiff A T₀ θ X ξ j ω))⟫ = _
    rw [← ContinuousLinearMap.adjoint_inner_left, inner_zeroSumProj_right,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, mul_comm]
  have hprod_eq : (fun ω ↦ cltXi A T₀ θ h.row_sum X ξ n j ω a *
        cltXi A T₀ θ h.row_sum X ξ n j ω b) = fun ω ↦
      ∑ p : ι × ι, ((n : ℝ)⁻¹ * ((wa : EuclideanSpace ℝ ι) p.1 *
        (wb : EuclideanSpace ℝ ι) p.2)) *
        (urnMartingaleDiff A T₀ θ X ξ j ω p.1 * urnMartingaleDiff A T₀ θ X ξ j ω p.2) := by
    ext ω
    rw [hcoord a ω, hcoord b ω, Fintype.sum_prod_type]
    have hsqrt_sq : (Real.sqrt n)⁻¹ * (Real.sqrt n)⁻¹ = (n : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    calc ((Real.sqrt n)⁻¹ * ((wa : EuclideanSpace ℝ ι) r * urnMartingaleDiff A T₀ θ X ξ j ω r)) *
          ((Real.sqrt n)⁻¹ * ((wb : EuclideanSpace ℝ ι) s * urnMartingaleDiff A T₀ θ X ξ j ω s))
        = ((Real.sqrt n)⁻¹ * (Real.sqrt n)⁻¹) *
            ((wa : EuclideanSpace ℝ ι) r * (wb : EuclideanSpace ℝ ι) s) *
            (urnMartingaleDiff A T₀ θ X ξ j ω r * urnMartingaleDiff A T₀ θ X ξ j ω s) := by ring
      _ = _ := by rw [hsqrt_sq]
  have hη_mem := h.memLp_urnMartingaleDiff hx₀_pos hx₀ j 2
  have hη_coord : ∀ c : ι, MemLp (fun ω ↦ urnMartingaleDiff A T₀ θ X ξ j ω c) 2 P := fun c ↦
    (EuclideanSpace.proj (𝕜 := ℝ) c).comp_memLp' hη_mem
  have hp_int : ∀ p ∈ (Finset.univ : Finset (ι × ι)), Integrable (fun ω ↦
      ((n : ℝ)⁻¹ * ((wa : EuclideanSpace ℝ ι) p.1 * (wb : EuclideanSpace ℝ ι) p.2)) *
        (urnMartingaleDiff A T₀ θ X ξ j ω p.1 *
          urnMartingaleDiff A T₀ θ X ξ j ω p.2)) P := fun p _ ↦
    ((hη_coord p.1).integrable_mul (hη_coord p.2)).const_mul _
  have hlin := condExp_finset_sum_fun (ℱ := ℱ) (P := P) Finset.univ j hp_int
  have hmul_cond : ∀ p : ι × ι,
      P[fun ω ↦ ((n : ℝ)⁻¹ * ((wa : EuclideanSpace ℝ ι) p.1 *
          (wb : EuclideanSpace ℝ ι) p.2)) *
          (urnMartingaleDiff A T₀ θ X ξ j ω p.1 *
            urnMartingaleDiff A T₀ θ X ξ j ω p.2) | ℱ j] =ᵐ[P]
        fun ω ↦ ((n : ℝ)⁻¹ * ((wa : EuclideanSpace ℝ ι) p.1 *
          (wb : EuclideanSpace ℝ ι) p.2)) * cltMk A T₀ θ X j ω p.1 p.2 := fun p ↦ by
    have hconst := condExp_smul (μ := P)
      ((n : ℝ)⁻¹ * ((wa : EuclideanSpace ℝ ι) p.1 * (wb : EuclideanSpace ℝ ι) p.2))
      (fun ω ↦ urnMartingaleDiff A T₀ θ X ξ j ω p.1 *
        urnMartingaleDiff A T₀ θ X ξ j ω p.2) (ℱ j)
    have hc := h.condExp_urnMartingaleDiff_mul_ae_eq hx₀ j p.1 p.2
    filter_upwards [hconst, hc] with ω h1 h2
    have h2' : P[fun ω' ↦ urnMartingaleDiff A T₀ θ X ξ j ω' p.1 *
        urnMartingaleDiff A T₀ θ X ξ j ω' p.2 | ℱ j] ω = cltMk A T₀ θ X j ω p.1 p.2 := h2
    change P[((n : ℝ)⁻¹ * ((wa : EuclideanSpace ℝ ι) p.1 * (wb : EuclideanSpace ℝ ι) p.2)) •
      (fun ω' ↦ urnMartingaleDiff A T₀ θ X ξ j ω' p.1 *
        urnMartingaleDiff A T₀ θ X ξ j ω' p.2) | ℱ j] ω = _
    rw [h1, Pi.smul_apply, smul_eq_mul, h2']
  rw [hprod_eq]
  filter_upwards [hlin, eventually_all.mpr hmul_cond] with ω h1 h2
  rw [h1]
  calc ∑ p : ι × ι, P[fun ω' ↦ ((n : ℝ)⁻¹ * ((wa : EuclideanSpace ℝ ι) p.1 *
          (wb : EuclideanSpace ℝ ι) p.2)) * (urnMartingaleDiff A T₀ θ X ξ j ω' p.1 *
            urnMartingaleDiff A T₀ θ X ξ j ω' p.2) | ℱ j] ω
      = ∑ p : ι × ι, ((n : ℝ)⁻¹ * ((wa : EuclideanSpace ℝ ι) p.1 *
          (wb : EuclideanSpace ℝ ι) p.2)) * cltMk A T₀ θ X j ω p.1 p.2 :=
        Finset.sum_congr rfl fun p _ ↦ h2 p
    _ = (n : ℝ)⁻¹ * ∑ r : ι, (wa : EuclideanSpace ℝ ι) r * ∑ s : ι, cltMk A T₀ θ X j ω r s *
          (wb : EuclideanSpace ℝ ι) s := by
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ ↦ by ring
    _ = (n : ℝ)⁻¹ * ⟪wa, zeroSumRestrictCLM (cltMk A T₀ θ X j ω) wb⟫ := by
        congr 1
        rw [zeroSumRestrictCLM_apply, inner_zeroSumProj_right,
          EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct, Matrix.mulVec, mul_comm]
    _ = (n : ℝ)⁻¹ * zeroSumLiftMatrix (Ψ ∘L zeroSumRestrictCLM (cltMk A T₀ θ X j ω) ∘L Ψ.adjoint)
          a b := by
        congr 1
        rw [zeroSumLiftMatrix_inner_eq]
        change ⟪Ψ.adjoint (e a), zeroSumRestrictCLM (cltMk A T₀ θ X j ω) (Ψ.adjoint (e b))⟫ =
          ⟪e a, Ψ (zeroSumRestrictCLM (cltMk A T₀ θ X j ω) (Ψ.adjoint (e b)))⟫
        exact ContinuousLinearMap.adjoint_inner_left _ _ _

private lemma cltMkTendstoAE (h : IsBalancedPolyaUrnProcess A θ ℱ P X ξ)
    [IsFiniteMeasure P]
    {x₀ v₁ : ι → ℝ} (hx₀_pos : 0 < ∑ c : ι, x₀ c) (hx₀ : ∀ᵐ ω ∂P, X 0 ω = x₀)
    (hv₁_sum : ∑ j : ι, v₁ j = 1) (hv₁_eig : Aᵀ *ᵥ v₁ = θ • v₁)
    (hroots : ∀ z : ℂ,
      aeval z (urnZeroSumCLM A θ h.row_sum).toLinearMap.charpoly = 0 → z.re < θ / 2) :
    ∀ᵐ ω ∂P,
      Tendsto (fun k : ℕ ↦ ‖zeroSumRestrictCLM (cltMk A (∑ c : ι, x₀ c) θ X k ω) -
        zeroSumRestrictCLM (urnStepCovMatrix A v₁)‖) atTop (𝓝 0) ∧
      (∃ C_M : ℝ, 0 ≤ C_M ∧ ∀ k : ℕ, ‖zeroSumRestrictCLM (cltMk A (∑ c : ι, x₀ c) θ X k ω) -
        zeroSumRestrictCLM (urnStepCovMatrix A v₁)‖ ≤ C_M) := by
  let T₀ : ℝ := ∑ c : ι, x₀ c
  let M_mat : Matrix ι ι ℝ := urnStepCovMatrix A v₁
  let M_W : zeroSumSubmodule ι →L[ℝ] zeroSumSubmodule ι := zeroSumRestrictCLM M_mat
  have hp_ae : ∀ᵐ ω ∂P,
      Tendsto (fun k : ℕ ↦ fun c : ι ↦ X k ω c / urnTotalWeight T₀ θ k) atTop (𝓝 v₁) := by
    have htot : ∀ᵐ ω ∂P, ∀ k : ℕ, ∑ l : ι, X k ω l = urnTotalWeight T₀ θ k :=
      ae_all_iff.mpr fun k ↦ h.totalWeight_ae_eq hx₀ k
    have hlt_θ : ∀ z : ℂ, aeval z (urnZeroSumCLM A θ h.row_sum).toLinearMap.charpoly = 0 →
        z.re < θ :=
      fun z hz ↦ (hroots z hz).trans (half_lt_self h.balance_pos)
    filter_upwards [htot, h.tendsto_div_sum_ae hv₁_sum hv₁_eig hlt_θ] with ω ht hdiv
    simpa [T₀, ht] using hdiv
  have hbd_ae : ∀ᵐ ω ∂P, ∀ k : ℕ, ∀ c : ι,
      0 ≤ X k ω c / urnTotalWeight T₀ θ k ∧ X k ω c / urnTotalWeight T₀ θ k ≤ 1 := by
    filter_upwards [ae_all_iff.mpr fun k ↦ h.coord_bounds_ae hx₀ k] with ω hω k c
    have hTk := urnTotalWeight_pos hx₀_pos h.balance_pos k
    rcases hω k c with ⟨hlo, hhi⟩
    exact ⟨div_nonneg hlo hTk.le, (div_le_one hTk).mpr hhi⟩
  let matEntry : (ι → ℝ) → ι → ι → ℝ := fun p r s ↦
    (Aᵀ * (Matrix.diagonal p - Matrix.vecMulVec p p) * A) r s
  have hmat_cont : ∀ r s : ι, Continuous (fun p : ι → ℝ ↦ matEntry p r s) := fun r s ↦ by
    simp only [matEntry, Matrix.mul_apply, Matrix.sub_apply, Matrix.diagonal_apply,
      Matrix.vecMulVec_apply]
    refine continuous_finsetSum Finset.univ fun c _ ↦
      (continuous_finsetSum Finset.univ fun d _ ↦ ?_).mul continuous_const
    refine continuous_const.mul ((Continuous.if_const (d = c) (continuous_apply d)
      continuous_const).sub ?_)
    exact (continuous_apply d).mul (continuous_apply c)
  let C_mat : ℝ := ∑ r : ι, ∑ s : ι, ∑ d : ι, ∑ c : ι, |A c r| * (1 + 1) * |A d s|
  filter_upwards [hp_ae, hbd_ae] with ω hp hbd
  have hsub_eq : ∀ Q : Matrix ι ι ℝ,
      zeroSumRestrictCLM Q - M_W = zeroSumRestrictCLM (Q - M_mat) := fun Q ↦ by
    ext x j
    simp [M_W, zeroSumRestrictCLM_apply, Matrix.sub_mulVec, map_sub]
  have hlim :
      Tendsto (fun k : ℕ ↦ ‖zeroSumRestrictCLM (cltMk A T₀ θ X k ω) - M_W‖) atTop (𝓝 0) := by
    have hsum_lim : Tendsto (fun k : ℕ ↦ ∑ r : ι, ∑ s : ι, |cltMk A T₀ θ X k ω r s - M_mat r s|)
        atTop (𝓝 0) := by
      have hzero : (0 : ℝ) = ∑ r : ι, ∑ s : ι, |matEntry v₁ r s - M_mat r s| := by
        simp [matEntry, M_mat, urnStepCovMatrix_def]
      rw [hzero]
      refine tendsto_finsetSum _ fun r _ ↦ tendsto_finsetSum _ fun s _ ↦ ?_
      exact ((hmat_cont r s).continuousAt.tendsto.comp hp).sub_const _ |>.abs
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hsum_lim
    rw [hsub_eq]
    exact opNorm_zeroSumRestrictCLM_le _
  refine ⟨hlim, C_mat + ‖M_W‖, by positivity, fun k ↦ ?_⟩
  refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
  refine (opNorm_zeroSumRestrictCLM_le (cltMk A T₀ θ X k ω)).trans ?_
  refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun s _ ↦ ?_
  simp only [cltMk, Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply,
    Matrix.diagonal_apply, Matrix.vecMulVec_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ ↦ ?_)
  rw [abs_mul]
  calc |∑ c : ι, A c r * ((if c = d then X k ω c / urnTotalWeight T₀ θ k else 0) -
          (X k ω c / urnTotalWeight T₀ θ k) * (X k ω d / urnTotalWeight T₀ θ k))| * |A d s|
      ≤ (∑ c : ι, |A c r| * (1 + 1)) * |A d s| := by
        refine mul_le_mul_of_nonneg_right
          ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_))
          (abs_nonneg _)
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rcases hbd k d with ⟨hd0, hd1⟩
        rcases hbd k c with ⟨hc0, hc1⟩
        refine (abs_sub _ _).trans (add_le_add ?_ ?_)
        · split_ifs
          · rw [abs_of_nonneg hc0]; exact hc1
          · norm_num
        · rw [abs_mul, abs_of_nonneg hc0, abs_of_nonneg hd0]
          exact (mul_le_mul_of_nonneg_left hd1 hc0).trans (by linarith)
    _ = ∑ c : ι, |A c r| * (1 + 1) * |A d s| := Finset.sum_mul _ _ _

private lemma cltCovSumSplit
    (A_W M_W Q_W : zeroSumSubmodule ι →L[ℝ] zeroSumSubmodule ι)
    (T₀ θ : ℝ) (D : ℕ → zeroSumSubmodule ι →L[ℝ] zeroSumSubmodule ι) (a b : ι) (n : ℕ) :
    ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, zeroSumLiftMatrix
      (urnTransitionProduct A_W T₀ θ (k + 1) n ∘L D k ∘L
        (urnTransitionProduct A_W T₀ θ (k + 1) n).adjoint) a b) - zeroSumLiftMatrix Q_W a b =
      zeroSumLiftMatrix
        (((n : ℝ)⁻¹ • ∑ k ∈ Finset.range n,
          urnTransitionProduct A_W T₀ θ (k + 1) n ∘L M_W ∘L
            (urnTransitionProduct A_W T₀ θ (k + 1) n).adjoint) - Q_W) a b +
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
        zeroSumLiftMatrix
          (urnTransitionProduct A_W T₀ θ (k + 1) n ∘L (D k - M_W) ∘L
            (urnTransitionProduct A_W T₀ θ (k + 1) n).adjoint) a b := by
  have hsplit_op : ∀ k : ℕ,
      urnTransitionProduct A_W T₀ θ (k + 1) n ∘L D k ∘L
        (urnTransitionProduct A_W T₀ θ (k + 1) n).adjoint =
      urnTransitionProduct A_W T₀ θ (k + 1) n ∘L M_W ∘L
        (urnTransitionProduct A_W T₀ θ (k + 1) n).adjoint +
      urnTransitionProduct A_W T₀ θ (k + 1) n ∘L (D k - M_W) ∘L
        (urnTransitionProduct A_W T₀ θ (k + 1) n).adjoint := fun k ↦ by
    have hdecomp : D k = M_W + (D k - M_W) := (add_sub_cancel _ _).symm
    conv_lhs => rw [hdecomp]
    simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
  rw [zeroSumLiftMatrix_sub, zeroSumLiftMatrix_smul, zeroSumLiftMatrix_sum]
  simp_rw [hsplit_op, zeroSumLiftMatrix_add]
  rw [Finset.sum_add_distrib, mul_add]
  ring

private lemma cltCovPointwise
    (A_W M_W Q_W : zeroSumSubmodule ι →L[ℝ] zeroSumSubmodule ι)
    {Sigma_inf : Matrix ι ι ℝ} (hQ_lift : zeroSumLiftMatrix Q_W = Sigma_inf)
    (T₀ θ : ℝ) {C_Ψ β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1 / 2)
    (hΨ_bound : ∀ {k n : ℕ}, k ≤ n →
      ‖urnTransitionProduct A_W T₀ θ k n‖ ≤ C_Ψ * (((n : ℝ) + 1) / ((k : ℝ) + 1)) ^ β)
    (hdet : Tendsto (fun n : ℕ ↦
      ‖((n : ℝ)⁻¹ • ∑ k ∈ Finset.range n,
        urnTransitionProduct A_W T₀ θ (k + 1) n ∘L M_W ∘L
          (urnTransitionProduct A_W T₀ θ (k + 1) n).adjoint) - Q_W‖) atTop (𝓝 0))
    (D : ℕ → zeroSumSubmodule ι →L[ℝ] zeroSumSubmodule ι)
    (hD_lim : Tendsto (fun k : ℕ ↦ ‖D k - M_W‖) atTop (𝓝 0))
    {C_M : ℝ} (hCM_nn : 0 ≤ C_M) (hD_bd : ∀ k : ℕ, ‖D k - M_W‖ ≤ C_M)
    (f : ℕ → ℕ → ℝ) (a b : ι)
    (hf : ∀ n k : ℕ, k < n → f n k = (n : ℝ)⁻¹ * zeroSumLiftMatrix
      (urnTransitionProduct A_W T₀ θ (k + 1) n ∘L D k ∘L
        (urnTransitionProduct A_W T₀ θ (k + 1) n).adjoint) a b) :
    Tendsto (fun n : ℕ ↦ (∑ j ∈ Finset.range (id n), f n j) - Sigma_inf a b) atTop (𝓝 0) := by
  have hsum_eq : ∀ n : ℕ, (∑ j ∈ Finset.range (id n), f n j) - Sigma_inf a b =
      zeroSumLiftMatrix (((n : ℝ)⁻¹ • ∑ k ∈ Finset.range n,
        urnTransitionProduct A_W T₀ θ (k + 1) n ∘L M_W ∘L
          (urnTransitionProduct A_W T₀ θ (k + 1) n).adjoint) - Q_W) a b +
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, zeroSumLiftMatrix
        (urnTransitionProduct A_W T₀ θ (k + 1) n ∘L (D k - M_W) ∘L
          (urnTransitionProduct A_W T₀ θ (k + 1) n).adjoint) a b := fun n ↦ by
    have hcond_sum : ∑ j ∈ Finset.range (id n), f n j =
        (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, zeroSumLiftMatrix
          (urnTransitionProduct A_W T₀ θ (k + 1) n ∘L D k ∘L
            (urnTransitionProduct A_W T₀ θ (k + 1) n).adjoint) a b := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k hk ↦ hf n k (Finset.mem_range.mp hk)
    rw [hcond_sum, ← hQ_lift]
    exact cltCovSumSplit A_W M_W Q_W T₀ θ D a b n
  have hterm1 : Tendsto (fun n : ℕ ↦ zeroSumLiftMatrix (((n : ℝ)⁻¹ • ∑ k ∈ Finset.range n,
      urnTransitionProduct A_W T₀ θ (k + 1) n ∘L M_W ∘L
        (urnTransitionProduct A_W T₀ θ (k + 1) n).adjoint) - Q_W) a b) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ zeroSumLiftMatrix_abs_entry_le_norm _ a b) hdet
  have hterm2 := cltRandCovRemainderTendsto A_W M_W T₀ θ hβ₀ hβ₁ hΨ_bound D hD_lim hCM_nn hD_bd a b
  exact Tendsto.congr (fun n ↦ (hsum_eq n).symm) (by simpa using hterm1.add hterm2)

private lemma cltCovProb (h : IsBalancedPolyaUrnProcess A θ ℱ P X ξ)
    [IsProbabilityMeasure P]
    {x₀ v₁ : ι → ℝ} (hx₀_pos : 0 < ∑ c : ι, x₀ c) (hx₀ : ∀ᵐ ω ∂P, X 0 ω = x₀)
    (hv₁_sum : ∑ j : ι, v₁ j = 1) (hv₁_eig : Aᵀ *ᵥ v₁ = θ • v₁)
    (hroots : ∀ z : ℂ,
      aeval z (urnZeroSumCLM A θ h.row_sum).toLinearMap.charpoly = 0 → z.re < θ / 2)
    {C_Ψ β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1 / 2)
    (hΨ_bound : ∀ {k n : ℕ}, k ≤ n →
      ‖urnTransitionProduct (urnZeroSumCLM A θ h.row_sum) (∑ c : ι, x₀ c) θ k n‖ ≤
        C_Ψ * (((n : ℝ) + 1) / ((k : ℝ) + 1)) ^ β)
    (a b : ι) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ P.real {ω | ε ≤ |(∑ j ∈ Finset.range (id n),
      (P[fun ω' ↦ cltXi A (∑ c : ι, x₀ c) θ h.row_sum X ξ n j ω' a *
        cltXi A (∑ c : ι, x₀ c) θ h.row_sum X ξ n j ω' b | ℱ j]) ω) -
      urnAsymptoticCov A θ v₁ h.row_sum a b|}) atTop (𝓝 0) := by
  let T₀ : ℝ := ∑ c : ι, x₀ c
  let A_W := urnZeroSumCLM A θ h.row_sum
  let Sigma_inf := urnAsymptoticCov A θ v₁ h.row_sum
  let Q_W := zeroSumRestrictCLM Sigma_inf
  let M_W := zeroSumRestrictCLM (urnStepCovMatrix A v₁)
  have hQ_lift : zeroSumLiftMatrix Q_W = Sigma_inf :=
    zeroSumLiftMatrix_zeroSumRestrictCLM Sigma_inf
      (urnAsymptoticCov_row_sum A θ v₁ h.row_sum)
      (urnAsymptoticCov_col_sum A θ v₁ h.row_sum)
  have hdet_tendsto := cltDetCovTendsto A h.row_sum hx₀_pos h.balance_pos hv₁_sum hroots
    hβ₀ hβ₁ hΨ_bound
  have hall_cond : ∀ᵐ ω ∂P, ∀ n : ℕ, ∀ j : ℕ, j < n →
      (P[fun ω' ↦ cltXi A T₀ θ h.row_sum X ξ n j ω' a *
        cltXi A T₀ θ h.row_sum X ξ n j ω' b | ℱ j]) ω =
        (n : ℝ)⁻¹ * zeroSumLiftMatrix
          (urnTransitionProduct A_W T₀ θ (j + 1) n ∘L
            zeroSumRestrictCLM (cltMk A T₀ θ X j ω) ∘L
            (urnTransitionProduct A_W T₀ θ (j + 1) n).adjoint) a b := by
    have hpair : ∀ n : ℕ, ∀ j : Fin n, ∀ᵐ ω ∂P,
        (P[fun ω' ↦ cltXi A T₀ θ h.row_sum X ξ n j.val ω' a *
          cltXi A T₀ θ h.row_sum X ξ n j.val ω' b | ℱ j.val]) ω =
          (n : ℝ)⁻¹ * zeroSumLiftMatrix
            (urnTransitionProduct A_W T₀ θ (j.val + 1) n ∘L
              zeroSumRestrictCLM (cltMk A T₀ θ X j.val ω) ∘L
              (urnTransitionProduct A_W T₀ θ (j.val + 1) n).adjoint) a b :=
      fun n j ↦ cltCondExpCovEq h hx₀_pos hx₀ a b n j.isLt
    have hN : ∀ n : ℕ, ∀ᵐ ω ∂P, ∀ j : Fin n,
        (P[fun ω' ↦ cltXi A T₀ θ h.row_sum X ξ n j.val ω' a *
          cltXi A T₀ θ h.row_sum X ξ n j.val ω' b | ℱ j.val]) ω =
          (n : ℝ)⁻¹ * zeroSumLiftMatrix
            (urnTransitionProduct A_W T₀ θ (j.val + 1) n ∘L
              zeroSumRestrictCLM (cltMk A T₀ θ X j.val ω) ∘L
              (urnTransitionProduct A_W T₀ θ (j.val + 1) n).adjoint) a b :=
      fun n ↦ eventually_all.mpr (hpair n)
    filter_upwards [ae_all_iff.mpr hN] with ω hω n j hj
    exact hω n ⟨j, hj⟩
  have hMk_ae := cltMkTendstoAE h hx₀_pos hx₀ hv₁_sum hv₁_eig hroots
  have hcov_ae : ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ (∑ j ∈ Finset.range (id n),
        (P[fun ω' ↦ cltXi A T₀ θ h.row_sum X ξ n j ω' a *
          cltXi A T₀ θ h.row_sum X ξ n j ω' b | ℱ j]) ω) - Sigma_inf a b) atTop (𝓝 0) := by
    filter_upwards [hall_cond, hMk_ae] with ω hω ⟨hMk_lim, C_M, hCM_nn, hMk_bd⟩
    exact cltCovPointwise A_W M_W Q_W hQ_lift T₀ θ hβ₀ hβ₁ hΨ_bound hdet_tendsto
      (fun k ↦ zeroSumRestrictCLM (cltMk A T₀ θ X k ω)) hMk_lim hCM_nn hMk_bd
      (fun n j ↦ (P[fun ω' ↦ cltXi A T₀ θ h.row_sum X ξ n j ω' a *
        cltXi A T₀ θ h.row_sum X ξ n j ω' b | ℱ j]) ω)
      a b (hω)
  have hX_meas : ∀ n : ℕ, AEMeasurable (fun ω ↦
      (∑ j ∈ Finset.range (id n), (P[fun ω' ↦ cltXi A T₀ θ h.row_sum X ξ n j ω' a *
        cltXi A T₀ θ h.row_sum X ξ n j ω' b | ℱ j]) ω)) P :=
    fun n ↦ (Finset.measurable_sum _ fun j _ ↦
      ((stronglyMeasurable_condExp (m := ℱ j)).mono (ℱ.le j)).measurable).aemeasurable
  simpa only [Real.dist_eq] using
    tendsto_measureReal_dist_ge_of_tendsto_ae hX_meas
      (hcov_ae.mono fun _ ↦ tendsto_sub_nhds_zero_iff.mp) hε

private lemma cltUnrollDiffTendstoAE (h : IsBalancedPolyaUrnProcess A θ ℱ P X ξ)
    {x₀ v₁ : ι → ℝ} (hx₀_pos : 0 < ∑ c : ι, x₀ c) (hx₀ : ∀ᵐ ω ∂P, X 0 ω = x₀)
    (hv₁_sum : ∑ j : ι, v₁ j = 1) (hv₁_eig : Aᵀ *ᵥ v₁ = θ • v₁)
    {C_Ψ β : ℝ} (hβ_lt : β < 1 / 2)
    (hΨ_bound : ∀ {k n : ℕ}, k ≤ n →
      ‖urnTransitionProduct (urnZeroSumCLM A θ h.row_sum) (∑ c : ι, x₀ c) θ k n‖ ≤
        C_Ψ * (((n : ℝ) + 1) / ((k : ℝ) + 1)) ^ β) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ (Real.sqrt n)⁻¹ • urnCenteredState v₁ (∑ c : ι, x₀ c) θ X n ω -
        ∑ j ∈ Finset.range (id n), cltXi A (∑ c : ι, x₀ c) θ h.row_sum X ξ n j ω) atTop (𝓝 0) := by
  let T₀ : ℝ := ∑ c : ι, x₀ c
  let A_W := urnZeroSumCLM A θ h.row_sum
  let u : ℕ → Ω → zeroSumSubmodule ι := fun n ω ↦
    zeroSumProj ι (urnCenteredState v₁ T₀ θ X n ω)
  let η_tilde : ℕ → Ω → zeroSumSubmodule ι := fun n ω ↦
    zeroSumProj ι (urnMartingaleDiff A T₀ θ X ξ n ω)
  have h_unroll : ∀ᵐ ω ∂P, ∀ n : ℕ,
      u n ω = urnTransitionProduct A_W T₀ θ 0 n (u 0 ω) +
        ∑ k ∈ Finset.range n, urnTransitionProduct A_W T₀ θ (k + 1) n (η_tilde k ω) := by
    have hsucc_all := ae_all_iff.mpr fun n ↦ h.urnCenteredState_succ_ae_eq hx₀_pos hv₁_eig n
    have hmem_all :=
      ae_all_iff.mpr fun n ↦ h.urnCenteredState_mem_zeroSumSubmodule_ae hx₀ hv₁_sum n
    filter_upwards [hsucc_all, hmem_all] with ω hsucc hmem n
    induction n with
    | zero => simp
    | succ n ih =>
      have hu_coe : (u n ω : EuclideanSpace ℝ ι) = urnCenteredState v₁ T₀ θ X n ω :=
        congrArg Subtype.val (zeroSumProj_coe ⟨urnCenteredState v₁ T₀ θ X n ω, hmem n⟩)
      have hA_eq : zeroSumProj ι ((1 / urnTotalWeight T₀ θ n) •
          WithLp.toLp 2 (Aᵀ *ᵥ (urnCenteredState v₁ T₀ θ X n ω).ofLp)) =
          (1 / urnTotalWeight T₀ θ n) • A_W (u n ω) := by
        rw [map_smul]
        congr 1
        have hmemA : WithLp.toLp 2 (Aᵀ *ᵥ (urnCenteredState v₁ T₀ θ X n ω).ofLp) =
            ((A_W (u n ω) : zeroSumSubmodule ι) : EuclideanSpace ℝ ι) := by
          ext j
          simp [A_W, coe_urnZeroSumCLM_apply, hu_coe]
        rw [hmemA, zeroSumProj_coe]
      let L_n : zeroSumSubmodule ι →L[ℝ] zeroSumSubmodule ι :=
        ContinuousLinearMap.id ℝ (zeroSumSubmodule ι) + (1 / urnTotalWeight T₀ θ n) • A_W
      have hstep_u : u (n + 1) ω = L_n (u n ω) + η_tilde n ω := by
        have hp := congrArg (zeroSumProj ι) (hsucc n)
        change zeroSumProj ι (urnCenteredState v₁ T₀ θ X (n + 1) ω) = _
        rw [hp, map_add, map_add, hA_eq]
        rfl
      rw [hstep_u, ih, map_add, map_sum, Finset.sum_range_succ,
        show L_n (urnTransitionProduct A_W T₀ θ 0 n (u 0 ω)) =
          urnTransitionProduct A_W T₀ θ 0 (n + 1) (u 0 ω) from
            (urnTransitionProduct_succ_of_le A_W T₀ θ (Nat.zero_le n)).symm ▸ rfl,
        Finset.sum_congr rfl fun k hk ↦
          show L_n (urnTransitionProduct A_W T₀ θ (k + 1) n (η_tilde k ω)) =
            urnTransitionProduct A_W T₀ θ (k + 1) (n + 1) (η_tilde k ω) from
              (urnTransitionProduct_succ_of_le A_W T₀ θ (Finset.mem_range.mp hk)).symm ▸ rfl,
        urnTransitionProduct_self]
      abel
  have hmem_all :=
    ae_all_iff.mpr fun n ↦ h.urnCenteredState_mem_zeroSumSubmodule_ae hx₀ hv₁_sum n
  filter_upwards [h_unroll, hmem_all] with ω hu hm
  have heq : ∀ n : ℕ, (Real.sqrt n)⁻¹ • urnCenteredState v₁ T₀ θ X n ω -
      ∑ j ∈ Finset.range (id n), cltXi A T₀ θ h.row_sum X ξ n j ω =
      (Real.sqrt n)⁻¹ • (urnTransitionProduct A_W T₀ θ 0 n (u 0 ω) : EuclideanSpace ℝ ι) :=
    fun n ↦ by
      have hcoe : urnCenteredState v₁ T₀ θ X n ω = (u n ω : EuclideanSpace ℝ ι) :=
        (congrArg Subtype.val (zeroSumProj_coe ⟨urnCenteredState v₁ T₀ θ X n ω, hm n⟩)).symm
      have hsum_Ξ : ∑ j ∈ Finset.range (id n), cltXi A T₀ θ h.row_sum X ξ n j ω =
          (Real.sqrt n)⁻¹ • ((∑ k ∈ Finset.range n,
            urnTransitionProduct A_W T₀ θ (k + 1) n (η_tilde k ω) : zeroSumSubmodule ι) :
              EuclideanSpace ℝ ι) := by
        have hite : ∑ j ∈ Finset.range n, cltXi A T₀ θ h.row_sum X ξ n j ω =
            ∑ j ∈ Finset.range n, (Real.sqrt n)⁻¹ •
              (urnTransitionProduct A_W T₀ θ (j + 1) n (η_tilde j ω) : EuclideanSpace ℝ ι) :=
          Finset.sum_congr rfl fun j hj ↦ by
            simp [cltXi, η_tilde, Finset.mem_range.mp hj, A_W]
        change ∑ j ∈ Finset.range n, cltXi A T₀ θ h.row_sum X ξ n j ω = _
        rw [hite, ← Finset.smul_sum]
        congr 1; ext i; simp
      rw [hcoe, hu n, hsum_Ξ, Submodule.coe_add, smul_add, add_sub_cancel_right]
  have hnorm_lim : Tendsto (fun n : ℕ ↦
      ‖(Real.sqrt n)⁻¹ • (urnTransitionProduct A_W T₀ θ 0 n (u 0 ω) :
        EuclideanSpace ℝ ι)‖) atTop (𝓝 0) := by
    have hdom : Tendsto (fun n : ℕ ↦ (C_Ψ * ‖u 0 ω‖) *
        ((Real.sqrt n)⁻¹ * ((n : ℝ) + 1) ^ β)) atTop (𝓝 0) := by
      simpa using (tendsto_inv_sqrt_mul_add_one_rpow_zero hβ_lt).const_mul (C_Ψ * ‖u 0 ω‖)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hdom
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    have hΨ := hΨ_bound (k := 0) (n := n) (Nat.zero_le n)
    simp only [Nat.cast_zero, zero_add, div_one] at hΨ
    calc (Real.sqrt n)⁻¹ * ‖urnTransitionProduct A_W T₀ θ 0 n (u 0 ω)‖
        ≤ (Real.sqrt n)⁻¹ * (‖urnTransitionProduct A_W T₀ θ 0 n‖ * ‖u 0 ω‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (by positivity)
      _ ≤ (Real.sqrt n)⁻¹ * ((C_Ψ * ((n : ℝ) + 1) ^ β) * ‖u 0 ω‖) := by gcongr
      _ = (C_Ψ * ‖u 0 ω‖) * ((Real.sqrt n)⁻¹ * ((n : ℝ) + 1) ^ β) := by ring
  exact Tendsto.congr (fun n ↦ (heq n).symm) (tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_lim)

/-- **Multivariate Gaussian Central Limit Theorem (centered state form)**: for a small-index
balanced multicolor Pólya urn process (`z.re < θ / 2` on `zeroSumSubmodule ι`) with nonnegative
principal eigenvector `v₁` (`∑ v₁ = 1`, `Aᵀ v₁ = θ v₁`),
`n⁻¹/² (X_n - T_n v₁)` converges in distribution to `multivariateGaussian 0 Σ_∞`. -/
theorem tendstoInDistribution_inv_sqrt_urnCenteredState
    (h : IsBalancedPolyaUrnProcess A θ ℱ P X ξ) [IsProbabilityMeasure P]
    {x₀ v₁ : ι → ℝ} (hx₀_pos : 0 < ∑ c : ι, x₀ c) (hx₀ : ∀ᵐ ω ∂P, X 0 ω = x₀)
    (hv₁_nn : ∀ j : ι, 0 ≤ v₁ j) (hv₁_sum : ∑ j : ι, v₁ j = 1) (hv₁_eig : Aᵀ *ᵥ v₁ = θ • v₁)
    (hroots : ∀ z : ℂ,
      aeval z (urnZeroSumCLM A θ h.row_sum).toLinearMap.charpoly = 0 → z.re < θ / 2)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → EuclideanSpace ℝ ι}
    (hZ : HasLaw Z (multivariateGaussian 0 (urnAsymptoticCov A θ v₁ h.row_sum)) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ (Real.sqrt n)⁻¹ • urnCenteredState v₁ (∑ c : ι, x₀ c) θ X n ω)
      atTop Z (fun _ ↦ P) P' := by
  let T₀ : ℝ := ∑ c : ι, x₀ c
  let A_W : zeroSumSubmodule ι →L[ℝ] zeroSumSubmodule ι := urnZeroSumCLM A θ h.row_sum
  let Ξ := cltXi A T₀ θ h.row_sum X ξ
  obtain ⟨C_Ψ, hC_Ψ, β, hβ_pos, hβ_lt, hΨ_bound⟩ :=
    exists_norm_urnTransitionProduct_le A_W hx₀_pos h.balance_pos hroots
  have hΞ_arr : IsMartingaleDiffArray Ξ (fun _ ↦ ℱ) id (fun _ ↦ P) :=
    cltXi_isMartingaleDiffArray h hx₀_pos hx₀
  let C_η : ℝ := 2 * ∑ c : ι, ‖WithLp.toLp 2 (A c)‖
  let M_arr : ℕ → ℝ := fun n ↦
    if n = 0 then 0 else (C_Ψ * C_η) * ((Real.sqrt n)⁻¹ * ((n : ℝ) + 1) ^ β)
  have hM_tendsto : Tendsto M_arr atTop (𝓝 0) := by
    have hfull : Tendsto (fun n : ℕ ↦ (C_Ψ * C_η) * ((Real.sqrt n)⁻¹ * ((n : ℝ) + 1) ^ β))
        atTop (𝓝 0) := by
      simpa using (tendsto_inv_sqrt_mul_add_one_rpow_zero hβ_lt).const_mul (C_Ψ * C_η)
    refine hfull.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hne : n ≠ 0 := by omega
    simp [M_arr, hne]
  have hbdd : ∀ n, ∀ j < id n, ∀ᵐ ω ∂P, ‖Ξ n j ω‖ ≤ M_arr n := fun n j hj ↦
    cltXi_norm_le_ae h hx₀_pos hx₀ hβ_pos hΨ_bound n hj
  have hSigma_psd : (urnAsymptoticCov A θ v₁ h.row_sum).PosSemidef :=
    posSemidef_urnAsymptoticCov A h.row_sum h.balance_pos hv₁_nn hv₁_sum hroots
  have hcov_prob : ∀ (a b : ι) (ε : ℝ), 0 < ε →
      Tendsto (fun n ↦ P.real {ω | ε ≤ |(∑ j ∈ Finset.range (id n),
        (P[fun ω' ↦ Ξ n j ω' a * Ξ n j ω' b | ℱ j]) ω) -
        urnAsymptoticCov A θ v₁ h.row_sum a b|}) atTop (𝓝 0) := fun a b ε hε ↦
    cltCovProb h hx₀_pos hx₀ hv₁_sum hv₁_eig hroots hβ_pos hβ_lt hΨ_bound a b hε
  have hsum_clt : TendstoInDistribution (fun n ω ↦ ∑ j ∈ Finset.range (id n), Ξ n j ω) atTop
      Z (fun _ ↦ P) P' :=
    hΞ_arr.tendstoInDistribution_sum_multivariate hSigma_psd hM_tendsto hbdd hcov_prob hZ
  have hdiff_ae := cltUnrollDiffTendstoAE h hx₀_pos hx₀ hv₁_sum hv₁_eig hβ_lt hΨ_bound
  have hY_meas : ∀ n : ℕ,
      AEMeasurable (fun ω ↦ (Real.sqrt n)⁻¹ • urnCenteredState v₁ T₀ θ X n ω) P := fun n ↦
    (((h.stronglyMeasurable_urnCenteredState v₁ T₀ n).measurable.mono (ℱ.le n) le_rfl).const_smul
      (Real.sqrt n)⁻¹).aemeasurable
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hsum_clt hY_meas fun ε hε ↦ ?_
  have hdiff_meas : ∀ n : ℕ, AEMeasurable (fun ω ↦
      (Real.sqrt n)⁻¹ • urnCenteredState v₁ T₀ θ X n ω -
        ∑ j ∈ Finset.range (id n), Ξ n j ω) P := fun n ↦
    (hY_meas n).sub ((Finset.aemeasurable_fun_sum _ fun j hj ↦
      (hΞ_arr.memLp n (Finset.mem_range.mp hj)).aemeasurable))
  simpa only [dist_eq_norm, sub_zero] using
    tendsto_measureReal_dist_ge_of_tendsto_ae hdiff_meas hdiff_ae hε

/-- **Multivariate Gaussian Central Limit Theorem (`n⁻¹/² (X_n - nθ v₁)`)**: under the same
small-index spectral gap `z.re < θ / 2` on `zeroSumSubmodule ι`, `n⁻¹/² (X_n - n θ v₁)` converges
in distribution to `multivariateGaussian 0 (urnAsymptoticCov A θ v₁ h.row_sum)`. -/
theorem tendstoInDistribution_inv_sqrt_sub_gaussian
    (h : IsBalancedPolyaUrnProcess A θ ℱ P X ξ) [IsProbabilityMeasure P]
    {v₁ : ι → ℝ} (hv₁_nn : ∀ j : ι, 0 ≤ v₁ j) (hv₁_sum : ∑ j : ι, v₁ j = 1)
    (hv₁_eig : Aᵀ *ᵥ v₁ = θ • v₁)
    (hroots : ∀ z : ℂ,
      aeval z (urnZeroSumCLM A θ h.row_sum).toLinearMap.charpoly = 0 → z.re < θ / 2)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → EuclideanSpace ℝ ι}
    (hZ : HasLaw Z (multivariateGaussian 0 (urnAsymptoticCov A θ v₁ h.row_sum)) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ (Real.sqrt n)⁻¹ • WithLp.toLp 2 (fun j : ι ↦ X n ω j - (n : ℝ) * θ * v₁ j))
      atTop Z (fun _ ↦ P) P' := by
  obtain ⟨x₀, _, hx₀_pos, hx₀⟩ := h.init_exists
  let T₀ : ℝ := ∑ c : ι, x₀ c
  have hclt := h.tendstoInDistribution_inv_sqrt_urnCenteredState hx₀_pos hx₀ hv₁_nn hv₁_sum
    hv₁_eig hroots hZ
  let Y : ℕ → Ω → EuclideanSpace ℝ ι := fun n ω ↦
    (Real.sqrt n)⁻¹ • WithLp.toLp 2 (fun j : ι ↦ X n ω j - (n : ℝ) * θ * v₁ j)
  have hY_meas : ∀ n : ℕ, AEMeasurable (Y n) P := fun n ↦ by
    have hm_pi : Measurable (fun ω j ↦ X n ω j - (n : ℝ) * θ * v₁ j) :=
      measurable_pi_iff.mpr fun j ↦ (h.measurable_coord_ambient n j).sub measurable_const
    exact ((WithLp.measurable_toLp 2 (ι → ℝ)).comp hm_pi).const_smul
      (Real.sqrt n)⁻¹ |>.aemeasurable
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hclt hY_meas fun ε hε ↦ ?_
  have hdiff_const : ∀ n ω,
      Y n ω - (Real.sqrt n)⁻¹ • urnCenteredState v₁ T₀ θ X n ω =
        (Real.sqrt n)⁻¹ • WithLp.toLp 2 (fun j : ι ↦ T₀ * v₁ j) := fun n ω ↦ by
    ext j
    simp only [Y, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, urnCenteredState_apply,
      urnTotalWeight_def]
    ring
  have hlim_zero : Tendsto (fun n : ℕ ↦
      (Real.sqrt n)⁻¹ • WithLp.toLp 2 (fun j : ι ↦ T₀ * v₁ j)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop |>.inv_tendsto_atTop
    simpa using hinv.smul_const (WithLp.toLp 2 (fun j : ι ↦ T₀ * v₁ j))
  have hdiff_ae : ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ Y n ω - (Real.sqrt n)⁻¹ • urnCenteredState v₁ T₀ θ X n ω)
        atTop (𝓝 0) :=
    Eventually.of_forall fun ω ↦ by simpa only [hdiff_const] using hlim_zero
  have hdiff_meas : ∀ n : ℕ, AEMeasurable (fun ω ↦
      Y n ω - (Real.sqrt n)⁻¹ • urnCenteredState v₁ T₀ θ X n ω) P := fun n ↦
    (hY_meas n).sub (hclt.forall_aemeasurable n)
  simpa only [dist_eq_norm, sub_zero] using
    tendsto_measureReal_dist_ge_of_tendsto_ae hdiff_meas hdiff_ae hε

end CLT

end IsBalancedPolyaUrnProcess

namespace BalancedPolyaUrn

/-- **Multivariate Gaussian CLT for canonical `BalancedPolyaUrn` trajectory measures**: under
`z.re < U.θ / 2` on `zeroSumSubmodule ι`, `n⁻¹/² (X_n - n U.θ v₁)` converges in distribution to
`multivariateGaussian 0 (urnAsymptoticCov U.replacementMatrix U.θ v₁ U.replacementMatrix_row_sum)`.
-/
theorem tendstoInDistribution_inv_sqrt_sub_gaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] (U : BalancedPolyaUrn ι) {v₁ : ι → ℝ}
    (hv₁_nn : ∀ j : ι, 0 ≤ v₁ j) (hv₁_sum : ∑ j : ι, v₁ j = 1)
    (hv₁_eig : U.replacementMatrixᵀ *ᵥ v₁ = U.θ • v₁)
    (hroots : ∀ z : ℂ,
      aeval z
        (urnZeroSumCLM U.replacementMatrix U.θ U.replacementMatrix_row_sum).toLinearMap.charpoly =
          0 →
        z.re < U.θ / 2)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → EuclideanSpace ℝ ι}
    (hZ : HasLaw Z
      (multivariateGaussian 0
        (urnAsymptoticCov U.replacementMatrix U.θ v₁ U.replacementMatrix_row_sum)) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ (Real.sqrt n)⁻¹ •
        WithLp.toLp 2 (fun j : ι ↦ urnTrajectoryState U n ω j - (n : ℝ) * U.θ * v₁ j))
      atTop Z (fun _ ↦ multicolorPolyaUrnMeasure U) P' := by
  classical
  exact (isBalancedPolyaUrnProcess_multicolorPolyaUrnMeasure
    U).tendstoInDistribution_inv_sqrt_sub_gaussian hv₁_nn hv₁_sum hv₁_eig hroots hZ

end BalancedPolyaUrn

/-! ### 3. Non-Vacuity and Spectral-Gap Sharpness Witnesses -/

section Witnesses

private noncomputable def bagchiPalWitnessUrn : BalancedPolyaUrn (Fin 2) where
  w := fun _ ↦ 1
  AInt := !![1, 1; 2, 0]
  q₀ := ![3, 1]
  θ := 2
  weight_pos := fun _ ↦ by norm_num
  diag_ge := fun c ↦ by fin_cases c <;> norm_num
  offDiag_nonneg := fun c j hne ↦ by fin_cases c <;> fin_cases j <;> simp_all
  row_sum := fun c ↦ by fin_cases c <;> simp; norm_num
  balance_pos := by norm_num
  init_pos := by simp; norm_num

/-- **Non-vacuity witness**: the two-color Bagchi–Pal urn (`AInt = !![1, 1; 2, 0]`, `q₀ = ![3, 1]`,
unit weights, `θ = 2`, `v₁ = ![2/3, 1/3]`) satisfies all hypotheses of both SLLN and CLT with
Mahmoud covariance `Σ_∞ = !![1/9, -1/9; -1/9, 1/9]`. -/
theorem exists_balancedPolyaUrn_slln_and_clt_witness :
    ∃ (U : BalancedPolyaUrn (Fin 2)) (v₁ : Fin 2 → ℝ) (Sigma_inf : Matrix (Fin 2) (Fin 2) ℝ),
      U.AInt = !![1, 1; 2, 0] ∧ U.q₀ = ![3, 1] ∧ U.w = (fun _ ↦ 1) ∧ U.θ = 2 ∧
      v₁ = ![2 / 3, 1 / 3] ∧ Sigma_inf = !![1 / 9, -1 / 9; -1 / 9, 1 / 9] ∧
      Sigma_inf = urnAsymptoticCov U.replacementMatrix U.θ v₁ U.replacementMatrix_row_sum ∧
      (∀ᵐ ω ∂multicolorPolyaUrnMeasure U,
        Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • urnTrajectoryState U n ω) atTop (𝓝 (U.θ • v₁))) ∧
      TendstoInDistribution
        (fun (n : ℕ) ω ↦ (Real.sqrt n)⁻¹ •
          WithLp.toLp 2 (fun j : Fin 2 ↦ urnTrajectoryState U n ω j - (n : ℝ) * U.θ * v₁ j))
        atTop (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        (fun _ ↦ multicolorPolyaUrnMeasure U)
        (multivariateGaussian 0 Sigma_inf) := by
  let U := bagchiPalWitnessUrn
  let v₁ : Fin 2 → ℝ := ![2 / 3, 1 / 3]
  let Sigma_inf : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 9, -1 / 9; -1 / 9, 1 / 9]
  have hv₁_nn : ∀ j : Fin 2, 0 ≤ v₁ j := fun j ↦ by fin_cases j <;> norm_num [v₁]
  have hv₁_sum : ∑ j : Fin 2, v₁ j = 1 := by rw [Fin.sum_univ_two]; norm_num [v₁]
  have hv₁_eig : U.replacementMatrixᵀ *ᵥ v₁ = U.θ • v₁ := by
    ext j; fin_cases j <;> simp [U, bagchiPalWitnessUrn, v₁, Matrix.mulVec, dotProduct] <;> norm_num
  have hAW_neg : urnZeroSumCLM U.replacementMatrix U.θ U.replacementMatrix_row_sum =
      -ContinuousLinearMap.id ℝ (zeroSumSubmodule (Fin 2)) := by
    ext w j
    have hw_sum : (w : EuclideanSpace ℝ (Fin 2)) 0 + (w : EuclideanSpace ℝ (Fin 2)) 1 = 0 := by
      have hw := mem_zeroSumSubmodule_iff.mp w.property; rwa [Fin.sum_univ_two] at hw
    rw [coe_urnZeroSumCLM_apply]
    fin_cases j <;>
      simp [U, bagchiPalWitnessUrn, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> linarith
  have hroots : ∀ z : ℂ,
      aeval z
        (urnZeroSumCLM U.replacementMatrix U.θ U.replacementMatrix_row_sum).toLinearMap.charpoly =
          0 →
        z.re < U.θ / 2 := by
    intro z hz
    rw [hAW_neg] at hz
    have hroot :
        ((-ContinuousLinearMap.id ℝ
          (zeroSumSubmodule (Fin 2))).toLinearMap.baseChange ℂ).charpoly.IsRoot z := by
      rwa [LinearMap.charpoly_baseChange, Polynomial.IsRoot.def, Polynomial.eval_map,
        ← Polynomial.aeval_def]
    have heig := (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr hroot
    rcases heig.exists_hasEigenvector with ⟨v, hv_eig, hv_ne⟩
    have hneg_id : (-ContinuousLinearMap.id ℝ (zeroSumSubmodule (Fin 2))).toLinearMap.baseChange ℂ =
        (-LinearMap.id : Module.End ℂ (TensorProduct ℝ ℂ (zeroSumSubmodule (Fin 2)))) := by
      change (-(LinearMap.id : Module.End ℝ (zeroSumSubmodule (Fin 2)))).baseChange ℂ = _
      rw [LinearMap.baseChange_neg, LinearMap.baseChange_id]
    rw [hneg_id] at hv_eig
    have hv_eq : -v = z • v := by
      simpa only [LinearMap.neg_apply, LinearMap.id_apply] using
        Module.End.mem_eigenspace_iff.mp hv_eig
    have hz_v : (z + 1) • v = 0 := by
      rw [add_smul, one_smul, ← hv_eq, neg_add_cancel]
    rcases smul_eq_zero.mp hz_v with hz1 | hv0
    · rw [eq_neg_of_add_eq_zero_left hz1]; norm_num [U, bagchiPalWitnessUrn]
    · exact absurd hv0 hv_ne
  have hroots_lt : ∀ z : ℂ,
      aeval z
        (urnZeroSumCLM U.replacementMatrix U.θ U.replacementMatrix_row_sum).toLinearMap.charpoly =
          0 →
        z.re < U.θ := fun z hz ↦ (hroots z hz).trans (half_lt_self U.balance_pos)
  have hSigma_row : ∀ i : Fin 2, ∑ j : Fin 2, Sigma_inf i j = 0 := fun i ↦ by
    fin_cases i <;> simp [Sigma_inf] <;> norm_num
  have hSigma_col : ∀ j : Fin 2, ∑ i : Fin 2, Sigma_inf i j = 0 := fun j ↦ by
    fin_cases j <;> simp [Sigma_inf] <;> norm_num
  have hSigma_lyap :
      U.θ • Sigma_inf = U.replacementMatrixᵀ * Sigma_inf + Sigma_inf * U.replacementMatrix +
        U.θ • urnStepCovMatrix U.replacementMatrix v₁ := by
    rw [urnStepCovMatrix_def]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, bagchiPalWitnessUrn, v₁, Sigma_inf, Matrix.mul_apply, Matrix.vecMul, dotProduct,
        Fin.sum_univ_two, BalancedPolyaUrn.replacementMatrix_apply] <;> norm_num
  have hcov_eq :
      Sigma_inf = urnAsymptoticCov U.replacementMatrix U.θ v₁ U.replacementMatrix_row_sum :=
    eq_urnAsymptoticCov_of_lyapunov U.replacementMatrix Sigma_inf U.replacementMatrix_row_sum
      U.balance_pos hv₁_sum hroots hSigma_row hSigma_col hSigma_lyap
  have hId : HasLaw (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (multivariateGaussian 0
        (urnAsymptoticCov U.replacementMatrix U.θ v₁ U.replacementMatrix_row_sum))
      (multivariateGaussian 0 Sigma_inf) := by
    rw [← hcov_eq]
    exact ⟨aemeasurable_id, Measure.map_id⟩
  refine ⟨U, v₁, Sigma_inf, rfl, rfl, rfl, rfl, rfl, rfl, hcov_eq,
    U.tendsto_inv_smul_ae hv₁_sum hv₁_eig hroots_lt,
    U.tendstoInDistribution_inv_sqrt_sub_gaussian hv₁_nn hv₁_sum hv₁_eig hroots hId⟩

end Witnesses

end ProbabilityTheory
