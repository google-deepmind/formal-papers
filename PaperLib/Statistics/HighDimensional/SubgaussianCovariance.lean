module

public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.Probability.EmpiricalProcess.ExpPowerOrlicz
public import PaperLib.Probability.Moments.SecondMomentMatrix
public import PaperLib.Statistics.Whitening.Basic
public import TauCeti.Analysis.Matrix.SampleSecondMoment
public import TauCeti.Probability.Distributions.Gaussian.Transforms

import PaperLib.Probability.GaussianTail.MillsRatio
import PaperLib.Statistics.HighDimensional.SubgaussianMatrixRIP
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Independence.Integration

/-!
# Sub-Gaussian Tail Vectors, Non-Centered Second-Moment Concentration, and Matrix-Inverse Stability

Reusable non-asymptotic sub-Gaussian covariance concentration and deterministic Neumann stability
infrastructure on `EuclideanSpace ℝ (Fin d)` and finite real matrices:

1. **Sub-Gaussian tail vectors**: `ProbabilityTheory.IsSubgaussianTailVec` defined via two-sided
   exponential tail bounds on unit-sphere inner-product projections (without requiring zero mean),
   monotonicity, nonzero scalar scaling, linear-isometry and linear-map pushforwards, and exact
   containment of centered multivariate Gaussian distributions `multivariateGaussian 0 S`.
2. **Orlicz $\psi_2$/$\psi_1$ and moment bridges**: strict-to-weak tail bridging giving
   `eLuxemburgNorm (expPowerYoung 2) ⟨X, u⟩ P ≤ ENNReal.ofReal (√3 * K)`, second-moment
   integrability and layer-cake bound `∫ ⟨X, u⟩^2 ∂P ≤ 2 * K^2`, pairwise inner-product
   integrability, and centered product Orlicz bound
   `eLuxemburgNorm (expPowerYoung 1) ≤ ENNReal.ofReal (6 * K_X * K_Y)`.
3. **Non-centered empirical second-moment concentration**: definitions of `empCrossSecondMoment`,
   `popCrossSecondMoment`, `empSecondMoment` (via `TauCeti.sampleSecondMoment`), and
   `popSecondMoment` (via `ProbabilityTheory.secondMomentMatrix`), Bernstein + $(1/4)$-net
   spectral-norm concentration `subgaussian_crossMoment_tail` (constant `432`),
   `subgaussian_secondMoment_tail` (constant `864`), and whitened covariance concentration
   `subgaussian_secondMoment_whitened_tail` (Vershynin Exercise 4.7.3).
4. **Deterministic matrix-inverse Neumann stability**: invertibility and `2 * spectralNorm Abar⁻¹`
   bound under `spectralNorm Abar⁻¹ * spectralNorm (A - Abar) ≤ 1 / 2`, together with the
   perturbed linear-solve bound `spectralNorm (A⁻¹ * B - Abar⁻¹ * Bbar)`.
5. **Nontrivial witnesses**: positive standard-Gaussian and negative Dirac witnesses on
   `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `ProbabilityTheory.IsSubgaussianTailVec`, `ProbabilityTheory.isSubgaussianTailVec_def`,
  `ProbabilityTheory.isSubgaussianTailVec_iff`, `ProbabilityTheory.IsSubgaussianTailVec.pos`,
  `ProbabilityTheory.IsSubgaussianTailVec.mono`,
  `ProbabilityTheory.IsSubgaussianTailVec.const_smul`,
  `ProbabilityTheory.IsSubgaussianTailVec.comp_linearIsometryEquiv`,
  `ProbabilityTheory.IsSubgaussianTailVec.comp_toEuclideanLin`,
  `ProbabilityTheory.isSubgaussianTailVec_multivariateGaussian_zero`,
  `ProbabilityTheory.isSubgaussianTailVec_multivariateGaussian_zero_of_pos`.
- `ProbabilityTheory.IsSubgaussianTailVec.eLuxemburgNorm_inner_le`,
  `ProbabilityTheory.IsSubgaussianTailVec.integrable_sq_inner`,
  `ProbabilityTheory.IsSubgaussianTailVec.integral_sq_inner_le`,
  `ProbabilityTheory.IsSubgaussianTailVec.integrable_inner_mul_inner`,
  `ProbabilityTheory.IsSubgaussianTailVec.eLuxemburgNorm_centered_inner_mul_le`.
- `ProbabilityTheory.empCrossSecondMoment`, `ProbabilityTheory.popCrossSecondMoment`,
  `ProbabilityTheory.empSecondMoment`, `ProbabilityTheory.popSecondMoment`,
  `ProbabilityTheory.subgaussian_crossMoment_tail`,
  `ProbabilityTheory.subgaussian_secondMoment_tail`,
  `ProbabilityTheory.subgaussian_secondMoment_whitened_tail`.
- `Matrix.isUnit_of_spectralNorm_inv_mul_sub_le_half`,
  `Matrix.spectralNorm_inv_le_two_mul_of_sub_le`,
  `Matrix.spectralNorm_inv_mul_sub_inv_mul_le`.
- `ProbabilityTheory.exists_nontrivial_isSubgaussianTailVec_and_not`.

## References

* Ethan Levien, *EM-based iterations for multiple instance learning on a query-value model*,
  arXiv:2607.17404 (2026) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory Filter Real Set
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Sub-Gaussian Tail Vectors and Gaussian Projections -/

section SubgaussianTailVec

/-- A random vector $X : \Omega \to \mathbb{R}^d$ satisfies the sub-Gaussian tail condition with
parameter $K > 0$ under $P$ (`IsSubgaussianTailVec X K P`) if every unit-sphere projection
$\langle X, u \rangle$ obeys $P^{\mathrm{real}}(|\langle X, u \rangle| > t) \le 2 e^{-(t/K)^2}$
for all $t \ge 0$ (without assuming zero mean). -/
@[expose]
def IsSubgaussianTailVec {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin d)) (K : ℝ) (P : Measure Ω) : Prop :=
  0 < K ∧ ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 → ∀ t : ℝ, 0 ≤ t →
    P.real {ω | t < |⟪X ω, u⟫_ℝ|} ≤ 2 * Real.exp (-((t / K) ^ 2))

/-- Definitional expansion of `ProbabilityTheory.IsSubgaussianTailVec`. -/
lemma isSubgaussianTailVec_def {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin d)) (K : ℝ) (P : Measure Ω) :
    IsSubgaussianTailVec X K P ↔
      0 < K ∧ ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 → ∀ t : ℝ, 0 ≤ t →
        P.real {ω | t < |⟪X ω, u⟫_ℝ|} ≤ 2 * Real.exp (-((t / K) ^ 2)) :=
  Iff.rfl

/-- Equivalence characterization of `ProbabilityTheory.IsSubgaussianTailVec`. -/
@[simp, grind =]
theorem isSubgaussianTailVec_iff {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin d)} {K : ℝ} {P : Measure Ω} :
    IsSubgaussianTailVec X K P ↔
      0 < K ∧ ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 → ∀ t : ℝ, 0 ≤ t →
        P.real {ω | t < |⟪X ω, u⟫_ℝ|} ≤ 2 * Real.exp (-((t / K) ^ 2)) :=
  Iff.rfl

namespace IsSubgaussianTailVec

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
  {X : Ω → EuclideanSpace ℝ (Fin d)} {K K' : ℝ} {P : Measure Ω}

/-- Strict positivity of the sub-Gaussian tail parameter $K > 0$. -/
theorem pos (hX : IsSubgaussianTailVec X K P) : 0 < K := hX.1

/-- Monotonicity of `IsSubgaussianTailVec` in the tail parameter $K \le K'$. -/
theorem mono (hX : IsSubgaussianTailVec X K P) (hKK' : K ≤ K') :
    IsSubgaussianTailVec X K' P := by
  have hK' : 0 < K' := hX.pos.trans_le hKK'
  refine ⟨hK', fun u hu t ht ↦ (hX.2 u hu t ht).trans ?_⟩
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) zero_le_two
  exact pow_le_pow_left₀ (div_nonneg ht hK'.le) (div_le_div_of_nonneg_left ht hX.pos hKK') 2

/-- Scaling a sub-Gaussian tail vector by a nonzero scalar $c \ne 0$ scales its tail parameter to
$|c| K$. -/
theorem const_smul (hX : IsSubgaussianTailVec X K P) {c : ℝ} (hc : c ≠ 0) :
    IsSubgaussianTailVec (fun ω ↦ c • X ω) (|c| * K) P := by
  have hc_pos : 0 < |c| := abs_pos.2 hc
  refine ⟨mul_pos hc_pos hX.pos, fun u hu t ht ↦ ?_⟩
  have hset : {ω | t < |⟪c • X ω, u⟫_ℝ|} = {ω | t / |c| < |⟪X ω, u⟫_ℝ|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, real_inner_smul_left, abs_mul, div_lt_iff₀ hc_pos, mul_comm _ |c|]
  rw [hset, show t / (|c| * K) = (t / |c|) / K by ring]
  exact hX.2 u hu (t / |c|) (div_nonneg ht hc_pos.le)

/-- Composition with a linear isometric equivalence preserves `IsSubgaussianTailVec`. -/
theorem comp_linearIsometryEquiv {d' : ℕ} (hX : IsSubgaussianTailVec X K P)
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d')) :
    IsSubgaussianTailVec (U ∘ X) K P := by
  refine ⟨hX.pos, fun v hv t ht ↦ ?_⟩
  have hset : {ω | t < |⟪(U ∘ X) ω, v⟫_ℝ|} = {ω | t < |⟪X ω, U.symm v⟫_ℝ|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Function.comp_apply]
    rw [← U.inner_map_map (X ω) (U.symm v), U.apply_symm_apply]
  rw [hset]
  exact hX.2 (U.symm v) (by simpa [U.symm.norm_map] using hv) t ht

/-- Pushforward of `IsSubgaussianTailVec` by a linear map `M.toEuclideanLin` multiplies the
sub-Gaussian parameter by any positive upper bound `s` on `Matrix.spectralNorm M`. -/
theorem comp_toEuclideanLin {d' : ℕ} (hX : IsSubgaussianTailVec X K P)
    (M : Matrix (Fin d') (Fin d) ℝ) {s : ℝ} (hs : 0 < s) (hM : Matrix.spectralNorm M ≤ s) :
    IsSubgaussianTailVec (fun ω ↦ M.toEuclideanLin (X ω)) (s * K) P := by
  refine ⟨mul_pos hs hX.pos, fun v hv t ht ↦ ?_⟩
  set w : EuclideanSpace ℝ (Fin d) := Mᵀ.toEuclideanLin v
  have hinner : ∀ ω, ⟪M.toEuclideanLin (X ω), v⟫_ℝ = ⟪X ω, w⟫_ℝ := fun ω ↦ by
    have hconj : Mᵀ = Mᴴ := by ext i j; simp [Matrix.conjTranspose_apply]
    have h : ⟪M.toEuclideanLin (X ω), v⟫_ℝ = ⟪X ω, Mᴴ.toEuclideanLin v⟫_ℝ := by
      rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
    simpa only [w, hconj] using h
  have hw_le : ‖w‖ ≤ s := by
    have h1 := Matrix.norm_toEuclideanLin_le_spectralNorm Mᵀ v
    rw [Matrix.spectralNorm_transpose, hv, mul_one] at h1
    exact h1.trans hM
  by_cases hw0 : ‖w‖ = 0
  · have hwz : w = 0 := norm_eq_zero.1 hw0
    have hnull : {ω | t < |⟪M.toEuclideanLin (X ω), v⟫_ℝ|} = ∅ := by
      ext ω; simp [hinner, hwz, ht]
    rw [hnull, measureReal_empty]
    positivity
  · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0)
    set u : EuclideanSpace ℝ (Fin d) := ‖w‖⁻¹ • w
    have hu : ‖u‖ = 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ hw_pos.ne']
    have hset : {ω | t < |⟪M.toEuclideanLin (X ω), v⟫_ℝ|} = {ω | t / ‖w‖ < |⟪X ω, u⟫_ℝ|} := by
      ext ω
      simp only [Set.mem_ofPred_eq, hinner, u, real_inner_smul_right, abs_mul,
        abs_of_pos (inv_pos.2 hw_pos)]
      rw [div_lt_iff₀ hw_pos, mul_comm _ ‖w‖, ← mul_assoc, mul_inv_cancel₀ hw_pos.ne', one_mul]
    rw [hset]
    refine (hX.2 u hu (t / ‖w‖) (div_nonneg ht hw_pos.le)).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) zero_le_two
    have hdiv : t / (s * K) ≤ t / ‖w‖ / K := by
      rw [div_div]
      exact div_le_div_of_nonneg_left ht (mul_pos hw_pos hX.pos)
        (mul_le_mul_of_nonneg_right hw_le hX.pos.le)
    exact pow_le_pow_left₀ (div_nonneg ht (mul_pos hs hX.pos).le) hdiv 2

end IsSubgaussianTailVec

private lemma gaussianReal_abs_gt_le {v : ℝ≥0} (hv : 0 < v) {t : ℝ} (ht : 0 ≤ t) :
    (gaussianReal 0 v).real {x : ℝ | t < |x|} ≤ 2 * Real.exp (-((t / √(2 * (v : ℝ))) ^ 2)) := by
  have hv0 : v ≠ 0 := hv.ne'
  have hv_pos : (0 : ℝ) < v := hv
  have hset : {x : ℝ | t < |x|} = Set.Ioi t ∪ Set.Iio (-t) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ioi, Set.mem_Iio, lt_abs]
    rw [lt_neg]
  have hneg : (gaussianReal 0 v).real (Set.Iio (-t)) = (gaussianReal 0 v).real (Set.Ioi t) := by
    have hmap := gaussianReal_map_neg (μ := 0) (v := v)
    rw [neg_zero] at hmap
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Ioi t = Set.Iio (-t) := by
      ext x; exact lt_neg
    nth_rw 2 [← hmap]
    simp only [measureReal_def]
    rw [Measure.map_apply (f := fun x : ℝ ↦ -x) measurable_neg measurableSet_Ioi, hpre]
  have hIoi : (gaussianReal 0 v).real (Set.Ioi t) = gaussianQ (t / √(v : ℝ)) := by
    rw [TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 hv0 t, zero_sub, neg_div,
      ← gaussianQ_eq_cdf_neg]
  have hq : gaussianQ (t / √(v : ℝ)) ≤ (1 / 2) * Real.exp (-((t / √(2 * (v : ℝ))) ^ 2)) := by
    refine (gaussianQ_le_half_mul_exp_neg_sq_div_two
      (div_nonneg ht (Real.sqrt_nonneg _))).trans_eq ?_
    congr 2
    rw [div_pow, div_pow, Real.sq_sqrt hv_pos.le, Real.sq_sqrt (by positivity)]
    ring
  calc
    (gaussianReal 0 v).real {x : ℝ | t < |x|}
        ≤ (gaussianReal 0 v).real (Set.Ioi t) + (gaussianReal 0 v).real (Set.Iio (-t)) := by
          rw [hset]; exact measureReal_union_le _ _
    _ = 2 * gaussianQ (t / √(v : ℝ)) := by rw [hneg, hIoi]; ring
    _ ≤ 2 * ((1 / 2) * Real.exp (-((t / √(2 * (v : ℝ))) ^ 2))) := by gcongr
    _ ≤ 2 * Real.exp (-((t / √(2 * (v : ℝ))) ^ 2)) := by
          have := Real.exp_pos (-((t / √(2 * (v : ℝ))) ^ 2))
          linarith

/-- A random vector distributed as `multivariateGaussian 0 S` with `S.PosDef` satisfies
`IsSubgaussianTailVec X (√(2 * max (Matrix.spectralNorm S) 1)) P`. -/
theorem isSubgaussianTailVec_multivariateGaussian_zero {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin d)} {S : Matrix (Fin d) (Fin d) ℝ} {P : Measure Ω}
    (hX : HasLaw X (multivariateGaussian 0 S) P) (hS : S.PosDef) :
    IsSubgaussianTailVec X (√(2 * max (Matrix.spectralNorm S) 1)) P := by
  have hK : 0 < √(2 * max (Matrix.spectralNorm S) 1) := by positivity
  refine ⟨hK, fun u hu t ht ↦ ?_⟩
  set s : ℝ := ⟪u, S.toEuclideanLin u⟫_ℝ
  have hs_nn : 0 ≤ s := by
    have hinner : ⟪u, S.toEuclideanLin u⟫_ℝ = u.ofLp ⬝ᵥ (S *ᵥ u.ofLp) := by
      change ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) S u⟫_ℝ = u.ofLp ⬝ᵥ (S *ᵥ u.ofLp)
      exact Matrix.inner_toEuclideanCLM S u u
    rw [show s = u.ofLp ⬝ᵥ (S *ᵥ u.ofLp) from hinner]
    exact hS.posSemidef.dotProduct_mulVec_nonneg u.ofLp
  have hs_le : s ≤ max (Matrix.spectralNorm S) 1 := by
    have hcs : s ≤ ‖u‖ * ‖S.toEuclideanLin u‖ :=
      (le_abs_self s).trans (abs_real_inner_le_norm u (S.toEuclideanLin u))
    have hop := Matrix.norm_toEuclideanLin_le_spectralNorm S u
    rw [hu, mul_one] at hop
    exact (hcs.trans (by simpa [hu] using hop)).trans (le_max_left _ _)
  have hlaw_u : HasLaw (fun ω ↦ ⟪X ω, u⟫_ℝ) (gaussianReal 0 s.toNNReal) P := by
    have hmap : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) S).map (fun x ↦ ⟪x, u⟫_ℝ) =
        gaussianReal 0 s.toNNReal := by
      have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪x, u⟫_ℝ) = fun x ↦ ⟪u, x⟫_ℝ := by
        ext x; exact real_inner_comm u x
      rw [heq, TauCeti.Probability.map_inner_multivariateGaussian 0 u hS.posSemidef,
        inner_zero_right]
    have hproj : HasLaw (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪x, u⟫_ℝ)
        (gaussianReal 0 s.toNNReal) (multivariateGaussian 0 S) :=
      ⟨(continuous_id.inner continuous_const).measurable.aemeasurable, hmap⟩
    exact hproj.fun_comp hX
  have hmeas : MeasurableSet {x : ℝ | t < |x|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  rw [hlaw_u.measureReal_eq (p := fun x ↦ t < |x|) hmeas]
  rcases eq_or_lt_of_le hs_nn with hs0 | hs_pos
  · have hsnn : s.toNNReal = 0 := by rw [← hs0, Real.toNNReal_zero]
    rw [hsnn, gaussianReal_zero_var, Measure.real, Measure.dirac_apply' _ hmeas]
    simp only [Set.mem_ofPred_eq, abs_zero, not_lt.2 ht, Set.indicator_of_notMem, not_false_eq_true,
      ENNReal.toReal_zero]
    positivity
  · have htail := gaussianReal_abs_gt_le (Real.toNNReal_pos.2 hs_pos) ht
    rw [Real.coe_toNNReal s hs_nn] at htail
    refine htail.trans ?_
    gcongr

/-- When `0 < d`, `S.PosDef` implies `0 < Matrix.spectralNorm S`, giving the sharper Gaussian
parameter `√(2 * Matrix.spectralNorm S)`. -/
theorem isSubgaussianTailVec_multivariateGaussian_zero_of_pos {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} (hd : 0 < d) {X : Ω → EuclideanSpace ℝ (Fin d)} {S : Matrix (Fin d) (Fin d) ℝ}
    {P : Measure Ω} (hX : HasLaw X (multivariateGaussian 0 S) P) (hS : S.PosDef) :
    IsSubgaussianTailVec X (√(2 * Matrix.spectralNorm S)) P := by
  let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have he0_ne : e0.ofLp ≠ 0 := fun h0 ↦ by
    have := congrArg (fun v : Fin d → ℝ ↦ v ⟨0, hd⟩) h0
    simp [e0] at this
  have hpos_quad : 0 < ⟪e0, S.toEuclideanLin e0⟫_ℝ := by
    have hinner : ⟪e0, S.toEuclideanLin e0⟫_ℝ = e0.ofLp ⬝ᵥ (S *ᵥ e0.ofLp) := by
      change ⟪e0, Matrix.toEuclideanCLM (𝕜 := ℝ) S e0⟫_ℝ = e0.ofLp ⬝ᵥ (S *ᵥ e0.ofLp)
      exact Matrix.inner_toEuclideanCLM S e0 e0
    rw [hinner]
    exact hS.dotProduct_mulVec_pos he0_ne
  have hspec_pos : 0 < Matrix.spectralNorm S := by
    have hle : ⟪e0, S.toEuclideanLin e0⟫_ℝ ≤ Matrix.spectralNorm S := by
      have h1 := (le_abs_self _).trans (abs_real_inner_le_norm e0 (S.toEuclideanLin e0))
      have h2 := Matrix.norm_toEuclideanLin_le_spectralNorm S e0
      rw [he0_norm, mul_one] at h2
      exact h1.trans (by simpa [he0_norm] using h2)
    exact hpos_quad.trans_le hle
  refine ⟨by positivity, fun u hu t ht ↦ ?_⟩
  set s : ℝ := ⟪u, S.toEuclideanLin u⟫_ℝ
  have hs_nn : 0 ≤ s := by
    have hinner : ⟪u, S.toEuclideanLin u⟫_ℝ = u.ofLp ⬝ᵥ (S *ᵥ u.ofLp) := by
      change ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) S u⟫_ℝ = u.ofLp ⬝ᵥ (S *ᵥ u.ofLp)
      exact Matrix.inner_toEuclideanCLM S u u
    rw [show s = u.ofLp ⬝ᵥ (S *ᵥ u.ofLp) from hinner]
    exact hS.posSemidef.dotProduct_mulVec_nonneg u.ofLp
  have hs_le : s ≤ Matrix.spectralNorm S := by
    have hcs : s ≤ ‖u‖ * ‖S.toEuclideanLin u‖ :=
      (le_abs_self s).trans (abs_real_inner_le_norm u (S.toEuclideanLin u))
    have hop := Matrix.norm_toEuclideanLin_le_spectralNorm S u
    rw [hu, mul_one] at hop
    exact hcs.trans (by simpa [hu] using hop)
  have hlaw_u : HasLaw (fun ω ↦ ⟪X ω, u⟫_ℝ) (gaussianReal 0 s.toNNReal) P := by
    have hmap : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) S).map (fun x ↦ ⟪x, u⟫_ℝ) =
        gaussianReal 0 s.toNNReal := by
      have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪x, u⟫_ℝ) = fun x ↦ ⟪u, x⟫_ℝ := by
        ext x; exact real_inner_comm u x
      rw [heq, TauCeti.Probability.map_inner_multivariateGaussian 0 u hS.posSemidef,
        inner_zero_right]
    have hproj : HasLaw (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪x, u⟫_ℝ)
        (gaussianReal 0 s.toNNReal) (multivariateGaussian 0 S) :=
      ⟨(continuous_id.inner continuous_const).measurable.aemeasurable, hmap⟩
    exact hproj.fun_comp hX
  have hmeas : MeasurableSet {x : ℝ | t < |x|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  rw [hlaw_u.measureReal_eq (p := fun x ↦ t < |x|) hmeas]
  rcases eq_or_lt_of_le hs_nn with hs0 | hs_pos
  · have hsnn : s.toNNReal = 0 := by rw [← hs0, Real.toNNReal_zero]
    rw [hsnn, gaussianReal_zero_var, Measure.real, Measure.dirac_apply' _ hmeas]
    simp only [Set.mem_ofPred_eq, abs_zero, not_lt.2 ht, Set.indicator_of_notMem, not_false_eq_true,
      ENNReal.toReal_zero]
    positivity
  · have htail := gaussianReal_abs_gt_le (Real.toNNReal_pos.2 hs_pos) ht
    rw [Real.coe_toNNReal s hs_nn] at htail
    refine htail.trans ?_
    gcongr

end SubgaussianTailVec

/-! ### 2. Orlicz $\psi_2$/$\psi_1$ and Moment Bridges (Uncentered) -/

section OrliczMomentBridges

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}

private lemma measure_le_of_strict_tail [IsProbabilityMeasure P] {Z : Ω → ℝ} {K : ℝ} (_hK : 0 < K)
    (hZ : AEStronglyMeasurable Z P)
    (htail : ∀ t : ℝ, 0 ≤ t → P.real {ω | t < |Z ω|} ≤ 2 * Real.exp (-((t / K) ^ 2)))
    {t : ℝ} (ht : 0 ≤ t) :
    P {ω | t ≤ |Z ω|} ≤ ENNReal.ofReal (2 * Real.exp (-((t / K) ^ 2))) := by
  by_cases ht0 : t = 0
  · subst ht0
    have hprob : P {ω | (0 : ℝ) ≤ |Z ω|} = 1 := by
      have : {ω | (0 : ℝ) ≤ |Z ω|} = Set.univ := by ext ω; simp
      rw [this, measure_univ]
    rw [hprob, zero_div, zero_pow two_ne_zero, neg_zero, Real.exp_zero, mul_one,
      ENNReal.ofReal_ofNat]
    exact one_le_two
  · have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    let r : ℕ → ℝ := fun n ↦ 1 - ((n : ℝ) + 2)⁻¹
    have hr_pos : ∀ n : ℕ, 0 < r n := fun n ↦ by
      dsimp only [r]
      have h1 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have h2 : ((n : ℝ) + 2)⁻¹ ≤ 1 / 2 := by
        rw [one_div]
        exact inv_anti₀ (by norm_num) h1
      linarith
    have hr_lt : ∀ n : ℕ, r n < 1 := fun n ↦ by
      dsimp only [r]
      have : 0 < ((n : ℝ) + 2)⁻¹ := inv_pos.2 (by positivity)
      linarith
    have hr_mono : Monotone r := fun m n hmn ↦ by
      dsimp only [r]
      have hle : ((n : ℝ) + 2)⁻¹ ≤ ((m : ℝ) + 2)⁻¹ :=
        inv_anti₀ (by positivity) (by gcongr)
      linarith
    have hr_tend : Tendsto r atTop (𝓝 1) := by
      have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
      have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
      simpa [r] using hsub
    have h_iInter : {ω | t ≤ |Z ω|} = ⋂ n : ℕ, {ω | r n * t < |Z ω|} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      constructor
      · intro hω n
        exact (mul_lt_of_lt_one_left ht_pos (hr_lt n)).trans_le hω
      · intro hω
        have htend : Tendsto (fun n : ℕ ↦ r n * t) atTop (𝓝 t) := by
          simpa using hr_tend.mul_const t
        exact le_of_tendsto htend (Eventually.of_forall fun n ↦ (hω n).le)
    have h_sets_nm : ∀ n : ℕ, NullMeasurableSet {ω | r n * t < |Z ω|} P := fun n ↦
      hZ.norm.aemeasurable.nullMeasurable measurableSet_Ioi
    have h_anti : Antitone (fun n : ℕ ↦ {ω | r n * t < |Z ω|}) := fun m n hmn ω hω ↦
      (mul_le_mul_of_nonneg_right (hr_mono hmn) ht).trans_lt hω
    have h_lim_meas :
        Tendsto (fun n : ℕ ↦ P {ω | r n * t < |Z ω|}) atTop (𝓝 (P {ω | t ≤ |Z ω|})) := by
      rw [h_iInter]
      exact tendsto_measure_iInter_atTop h_sets_nm h_anti ⟨0, measure_ne_top P _⟩
    have h_lim_rhs : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (2 * Real.exp (-((r n * t / K) ^ 2))))
        atTop (𝓝 (ENNReal.ofReal (2 * Real.exp (-((t / K) ^ 2))))) := by
      refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
      have h_inner : Tendsto (fun n : ℕ ↦ -((r n * t / K) ^ 2)) atTop (𝓝 (-((t / K) ^ 2))) := by
        simpa using (((hr_tend.mul_const t).div_const K).pow 2).neg
      exact tendsto_const_nhds.mul (Real.continuous_exp.continuousAt.tendsto.comp h_inner)
    refine le_of_tendsto_of_tendsto h_lim_meas h_lim_rhs (Eventually.of_forall fun n ↦ ?_)
    dsimp only
    have hn := htail (r n * t) (mul_nonneg (hr_pos n).le ht)
    rw [← ENNReal.ofReal_toReal (measure_ne_top P {ω | r n * t < |Z ω|}), ← measureReal_def]
    exact ENNReal.ofReal_le_ofReal hn

/-- Orlicz $\psi_2$-norm bound for every unit-sphere projection of a sub-Gaussian tail vector
(without assuming zero mean): `eLuxemburgNorm (expPowerYoung 2) (fun ω ↦ ⟪X ω, u⟫_ℝ) P ≤
ENNReal.ofReal (√3 * K)`. -/
theorem IsSubgaussianTailVec.eLuxemburgNorm_inner_le [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin d)} {K : ℝ} (hX : IsSubgaussianTailVec X K P)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1)
    (hXu : AEStronglyMeasurable (fun ω ↦ ⟪X ω, u⟫_ℝ) P) :
    MeasureTheory.eLuxemburgNorm (expPowerYoung 2) (fun ω ↦ ⟪X ω, u⟫_ℝ) P ≤
      ENNReal.ofReal (√3 * K) := by
  have htail : ∀ t : ℝ, 0 ≤ t →
      P {ω | t ≤ ‖⟪X ω, u⟫_ℝ‖} ≤ ENNReal.ofReal (2 * Real.exp (-((t / K) ^ 2))) := fun t ht ↦ by
    simpa only [Real.norm_eq_abs] using measure_le_of_strict_tail hX.pos hXu (hX.2 u hu) ht
  simpa only [show (1 : ℝ) + 2 = 3 by norm_num] using
    eLuxemburgNorm_expPowerYoung_two_le_of_tail hXu zero_lt_two hX.pos htail

/-- Second-moment integrability of every unit-sphere projection of a sub-Gaussian tail vector. -/
theorem IsSubgaussianTailVec.integrable_sq_inner [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin d)} {K : ℝ} (hX : IsSubgaussianTailVec X K P)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1)
    (hXu : AEStronglyMeasurable (fun ω ↦ ⟪X ω, u⟫_ℝ) P) :
    Integrable (fun ω ↦ ⟪X ω, u⟫_ℝ ^ 2) P := by
  have hnorm := hX.eLuxemburgNorm_inner_le hu hXu
  have hfin : MeasureTheory.eLuxemburgNorm (expPowerYoung 2) (fun ω ↦ ⟪X ω, u⟫_ℝ) P ≠ ⊤ :=
    (hnorm.trans_lt ENNReal.ofReal_lt_top).ne
  have hmem := (rpow_integral_norm_rpow_le_mul_orliczPsiNorm_two hXu zero_lt_two hfin).1
  rw [show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num] at hmem
  exact (memLp_two_iff_integrable_sq hXu).1 hmem

/-- Second-moment upper bound `∫ ω, ⟪X ω, u⟫_ℝ ^ 2 ∂P ≤ 2 * K ^ 2` via layer-cake integration. -/
theorem IsSubgaussianTailVec.integral_sq_inner_le [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin d)} {K : ℝ} (hX : IsSubgaussianTailVec X K P)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1)
    (hXu : AEStronglyMeasurable (fun ω ↦ ⟪X ω, u⟫_ℝ) P) :
    ∫ ω, ⟪X ω, u⟫_ℝ ^ 2 ∂P ≤ 2 * K ^ 2 := by
  have hK_pos : 0 < K := hX.pos
  have hint := hX.integrable_sq_inner hu hXu
  have hnn : 0 ≤ᵐ[P] fun ω ↦ ⟪X ω, u⟫_ℝ ^ 2 := ae_of_all _ fun _ ↦ sq_nonneg _
  rw [hint.integral_eq_integral_meas_lt hnn]
  have hderiv : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ -(2 * K ^ 2 * Real.exp (-x / K ^ 2)))
      (2 * Real.exp (-t / K ^ 2)) t := fun t ↦ by
    have hK0 : K ≠ 0 := hK_pos.ne'
    have h1 : HasDerivAt (fun x : ℝ ↦ -x / K ^ 2) (-(K ^ 2)⁻¹) t := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id t).neg.div_const (K ^ 2)
    refine ((h1.exp.const_mul (2 * K ^ 2)).neg).congr_deriv ?_
    field_simp [hK0]
  have htend : Tendsto (fun x : ℝ ↦ -(2 * K ^ 2 * Real.exp (-x / K ^ 2))) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun x : ℝ ↦ x / K ^ 2) atTop atTop :=
      tendsto_id.atTop_div_const (sq_pos_of_pos hK_pos)
    have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-(x / K ^ 2))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp hdiv
    simpa only [← neg_div, mul_zero, neg_zero] using (hexp.const_mul (2 * K ^ 2)).neg
  have hint_exp : IntegrableOn (fun t : ℝ ↦ 2 * Real.exp (-t / K ^ 2)) (Set.Ioi 0) := by
    refine integrableOn_Ioi_deriv_of_nonneg ?_ (fun t _ ↦ hderiv t)
      (fun t _ ↦ by positivity) htend
    fun_prop
  have hset_eq : ∀ t : ℝ, 0 < t →
      {ω | t < ⟪X ω, u⟫_ℝ ^ 2} = {ω | √t < |⟪X ω, u⟫_ℝ|} := fun t ht ↦ by
    ext ω
    simp only [Set.mem_ofPred_eq, ← sq_abs ⟪X ω, u⟫_ℝ]
    constructor
    · intro h
      refine lt_of_pow_lt_pow_left₀ 2 (abs_nonneg _) ?_
      simpa [Real.sq_sqrt ht.le] using h
    · intro h
      simpa [Real.sq_sqrt ht.le] using pow_lt_pow_left₀ h (Real.sqrt_nonneg _) two_ne_zero
  have hint_tail : IntegrableOn (fun t : ℝ ↦ P.real {ω | t < ⟪X ω, u⟫_ℝ ^ 2}) (Set.Ioi 0) := by
    have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ P.real {ω | t < ⟪X ω, u⟫_ℝ ^ 2})
        (volume.restrict (Set.Ioi 0)) := by
      refine (Antitone.measurable fun a b hab ↦ measureReal_mono fun _ h ↦ ?_).aestronglyMeasurable
      exact hab.trans_lt h
    refine hint_exp.mono' hmeas ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_)
    have ht_pos : 0 < t := ht
    rw [Real.norm_of_nonneg measureReal_nonneg, hset_eq t ht_pos]
    refine (hX.2 u hu √t (Real.sqrt_nonneg t)).trans_eq ?_
    congr 2
    rw [div_pow, Real.sq_sqrt ht_pos.le]
    ring
  have hmono : ∫ t in Set.Ioi 0, P.real {ω | t < ⟪X ω, u⟫_ℝ ^ 2} ∂volume ≤
      ∫ t in Set.Ioi 0, 2 * Real.exp (-t / K ^ 2) ∂volume := by
    refine setIntegral_mono_on hint_tail hint_exp measurableSet_Ioi fun t ht ↦ ?_
    have ht_pos : 0 < t := ht
    rw [hset_eq t ht_pos]
    refine (hX.2 u hu √t (Real.sqrt_nonneg t)).trans_eq ?_
    congr 2
    rw [div_pow, Real.sq_sqrt ht_pos.le]
    ring
  have hval : ∫ t in Set.Ioi 0, 2 * Real.exp (-t / K ^ 2) ∂volume = 2 * K ^ 2 := by
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ ↦ hderiv t) hint_exp htend
    simpa using h
  exact hmono.trans_eq hval

/-- Pairwise inner-product integrability `Integrable (fun ω ↦ ⟪X ω, u⟫_ℝ * ⟪Y ω, v⟫_ℝ) P` for
any two sub-Gaussian tail vectors (at arbitrary `u, v`, normalizing internally). -/
theorem IsSubgaussianTailVec.integrable_inner_mul_inner [IsProbabilityMeasure P]
    {d₁ d₂ : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d₁)} {Y : Ω → EuclideanSpace ℝ (Fin d₂)}
    {K_X K_Y : ℝ} (hX : IsSubgaussianTailVec X K_X P) (hY : IsSubgaussianTailVec Y K_Y P)
    (u : EuclideanSpace ℝ (Fin d₁)) (v : EuclideanSpace ℝ (Fin d₂))
    (hXu : AEStronglyMeasurable (fun ω ↦ ⟪X ω, u⟫_ℝ) P)
    (hYv : AEStronglyMeasurable (fun ω ↦ ⟪Y ω, v⟫_ℝ) P) :
    Integrable (fun ω ↦ ⟪X ω, u⟫_ℝ * ⟪Y ω, v⟫_ℝ) P := by
  have hmem_X : MemLp (fun ω ↦ ⟪X ω, u⟫_ℝ) 2 P := by
    by_cases hu0 : ‖u‖ = 0
    · have huz : u = 0 := norm_eq_zero.1 hu0
      simp [huz]
    · have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0)
      set u0 : EuclideanSpace ℝ (Fin d₁) := ‖u‖⁻¹ • u
      have hu0_norm : ‖u0‖ = 1 := by simp [u0, norm_smul, inv_mul_cancel₀ hu_pos.ne']
      have hXu0 : AEStronglyMeasurable (fun ω ↦ ⟪X ω, u0⟫_ℝ) P := by
        simpa only [u0, real_inner_smul_right] using hXu.const_mul ‖u‖⁻¹
      have hint0 := hX.integrable_sq_inner hu0_norm hXu0
      have hmem0 : MemLp (fun ω ↦ ⟪X ω, u0⟫_ℝ) 2 P :=
        (memLp_two_iff_integrable_sq hXu0).2 hint0
      simpa only [u0, real_inner_smul_right, smul_eq_mul, ← mul_assoc,
        mul_inv_cancel₀ hu_pos.ne', one_mul] using hmem0.const_mul ‖u‖
  have hmem_Y : MemLp (fun ω ↦ ⟪Y ω, v⟫_ℝ) 2 P := by
    by_cases hv0 : ‖v‖ = 0
    · have hvz : v = 0 := norm_eq_zero.1 hv0
      simp [hvz]
    · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0)
      set v0 : EuclideanSpace ℝ (Fin d₂) := ‖v‖⁻¹ • v
      have hv0_norm : ‖v0‖ = 1 := by simp [v0, norm_smul, inv_mul_cancel₀ hv_pos.ne']
      have hYv0 : AEStronglyMeasurable (fun ω ↦ ⟪Y ω, v0⟫_ℝ) P := by
        simpa only [v0, real_inner_smul_right] using hYv.const_mul ‖v‖⁻¹
      have hint0 := hY.integrable_sq_inner hv0_norm hYv0
      have hmem0 : MemLp (fun ω ↦ ⟪Y ω, v0⟫_ℝ) 2 P :=
        (memLp_two_iff_integrable_sq hYv0).2 hint0
      simpa only [v0, real_inner_smul_right, smul_eq_mul, ← mul_assoc,
        mul_inv_cancel₀ hv_pos.ne', one_mul] using hmem0.const_mul ‖v‖
  exact MemLp.integrable_mul hmem_X hmem_Y

/-- Centered product $\psi_1$-Orlicz norm bound for two (not necessarily zero-mean) sub-Gaussian
tail vectors: `eLuxemburgNorm (expPowerYoung 1) (fun ω ↦ ⟪X ω, u⟫_ℝ * ⟪Y ω, v⟫_ℝ -
∫ ω', ⟪X ω', u⟫_ℝ * ⟪Y ω', v⟫_ℝ ∂P) P ≤ ENNReal.ofReal (6 * K_X * K_Y)` for unit vectors
`‖u‖ = 1` and `‖v‖ = 1`. -/
theorem IsSubgaussianTailVec.eLuxemburgNorm_centered_inner_mul_le [IsProbabilityMeasure P]
    {d₁ d₂ : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d₁)} {Y : Ω → EuclideanSpace ℝ (Fin d₂)}
    {K_X K_Y : ℝ} (hX : IsSubgaussianTailVec X K_X P) (hY : IsSubgaussianTailVec Y K_Y P)
    {u : EuclideanSpace ℝ (Fin d₁)} (hu : ‖u‖ = 1)
    {v : EuclideanSpace ℝ (Fin d₂)} (hv : ‖v‖ = 1)
    (hXu : AEStronglyMeasurable (fun ω ↦ ⟪X ω, u⟫_ℝ) P)
    (hYv : AEStronglyMeasurable (fun ω ↦ ⟪Y ω, v⟫_ℝ) P) :
    MeasureTheory.eLuxemburgNorm (expPowerYoung 1)
        (fun ω ↦ ⟪X ω, u⟫_ℝ * ⟪Y ω, v⟫_ℝ - ∫ ω', ⟪X ω', u⟫_ℝ * ⟪Y ω', v⟫_ℝ ∂P) P ≤
      ENNReal.ofReal (6 * K_X * K_Y) := by
  have hKX_pos : 0 < K_X := hX.pos
  have hKY_pos : 0 < K_Y := hY.pos
  have hX_norm := hX.eLuxemburgNorm_inner_le hu hXu
  have hY_norm := hY.eLuxemburgNorm_inner_le hv hYv
  have hprod_norm : MeasureTheory.eLuxemburgNorm (expPowerYoung 1)
      (fun ω ↦ ⟪X ω, u⟫_ℝ * ⟪Y ω, v⟫_ℝ) P ≤ ENNReal.ofReal (3 * K_X * K_Y) := by
    refine (eLuxemburgNorm_expPowerYoung_one_mul_le hXu hYv).trans ?_
    refine (mul_le_mul' hX_norm hY_norm).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    calc
      √3 * K_X * (√3 * K_Y) = (√3 * √3) * K_X * K_Y := by ring
      _ = 3 * K_X * K_Y := by rw [Real.mul_self_sqrt (by norm_num)]
  have hmean_abs : |∫ ω', ⟪X ω', u⟫_ℝ * ⟪Y ω', v⟫_ℝ ∂P| ≤ 2 * K_X * K_Y := by
    have hint_prod := hX.integrable_inner_mul_inner hY u v hXu hYv
    have hint_sqX := hX.integrable_sq_inner hu hXu
    have hint_sqY := hY.integrable_sq_inner hv hYv
    have hI_sqX := hX.integral_sq_inner_le hu hXu
    have hI_sqY := hY.integral_sq_inner_le hv hYv
    have hpt : ∀ ω, |⟪X ω, u⟫_ℝ * ⟪Y ω, v⟫_ℝ| ≤
        (K_Y / (2 * K_X)) * ⟪X ω, u⟫_ℝ ^ 2 + (K_X / (2 * K_Y)) * ⟪Y ω, v⟫_ℝ ^ 2 := fun ω ↦ by
      rw [abs_mul]
      have h1 : |⟪X ω, u⟫_ℝ| / K_X * (|⟪Y ω, v⟫_ℝ| / K_Y) ≤
          (1 / 2) * (|⟪X ω, u⟫_ℝ| / K_X) ^ 2 + (1 / 2) * (|⟪Y ω, v⟫_ℝ| / K_Y) ^ 2 := by
        nlinarith [sq_nonneg (|⟪X ω, u⟫_ℝ| / K_X - |⟪Y ω, v⟫_ℝ| / K_Y)]
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hKX_pos.le hKY_pos.le)
      have hK_X : K_X ≠ 0 := hKX_pos.ne'
      have hK_Y : K_Y ≠ 0 := hKY_pos.ne'
      calc
        |⟪X ω, u⟫_ℝ| * |⟪Y ω, v⟫_ℝ|
            = K_X * K_Y * (|⟪X ω, u⟫_ℝ| / K_X * (|⟪Y ω, v⟫_ℝ| / K_Y)) := by
                field_simp [hK_X, hK_Y]
        _ ≤ K_X * K_Y * ((1 / 2) * (|⟪X ω, u⟫_ℝ| / K_X) ^ 2 +
              (1 / 2) * (|⟪Y ω, v⟫_ℝ| / K_Y) ^ 2) := h2
        _ = (K_Y / (2 * K_X)) * ⟪X ω, u⟫_ℝ ^ 2 + (K_X / (2 * K_Y)) * ⟪Y ω, v⟫_ℝ ^ 2 := by
              rw [div_pow, div_pow, sq_abs, sq_abs]
              field_simp [hK_X, hK_Y]
    have hnorm_le : |∫ ω', ⟪X ω', u⟫_ℝ * ⟪Y ω', v⟫_ℝ ∂P| ≤
        ∫ ω', |⟪X ω', u⟫_ℝ * ⟪Y ω', v⟫_ℝ| ∂P := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun ω' ↦ ⟪X ω', u⟫_ℝ * ⟪Y ω', v⟫_ℝ)
    have hint_rhs :=
      (hint_sqX.const_mul (K_Y / (2 * K_X))).add (hint_sqY.const_mul (K_X / (2 * K_Y)))
    have hmono := (hnorm_le.trans (integral_mono hint_prod.abs hint_rhs hpt)).trans_eq
      (integral_add (hint_sqX.const_mul _) (hint_sqY.const_mul _))
    rw [integral_const_mul, integral_const_mul] at hmono
    have hK_X : K_X ≠ 0 := hKX_pos.ne'
    have hK_Y : K_Y ≠ 0 := hKY_pos.ne'
    have h_ub : (K_Y / (2 * K_X)) * (2 * K_X ^ 2) + (K_X / (2 * K_Y)) * (2 * K_Y ^ 2) =
        2 * K_X * K_Y := by
      field_simp [hK_X, hK_Y]
      norm_num
    have hbound : (K_Y / (2 * K_X)) * ∫ ω, ⟪X ω, u⟫_ℝ ^ 2 ∂P +
        (K_X / (2 * K_Y)) * ∫ ω, ⟪Y ω, v⟫_ℝ ^ 2 ∂P ≤ 2 * K_X * K_Y := by
      rw [← h_ub]
      exact add_le_add
        (mul_le_mul_of_nonneg_left hI_sqX (div_nonneg hKY_pos.le (by linarith)))
        (mul_le_mul_of_nonneg_left hI_sqY (div_nonneg hKX_pos.le (by linarith)))
    exact hmono.trans hbound
  have hconst_norm : MeasureTheory.eLuxemburgNorm (expPowerYoung 1)
      (fun _ : Ω ↦ -(∫ ω', ⟪X ω', u⟫_ℝ * ⟪Y ω', v⟫_ℝ ∂P)) P ≤ ENNReal.ofReal (3 * K_X * K_Y) := by
    refine (eLuxemburgNorm_expPowerYoung_one_const _).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [abs_neg]
    have hlog2 : (2 / 3 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hdiv_le : |∫ ω', ⟪X ω', u⟫_ℝ * ⟪Y ω', v⟫_ℝ ∂P| / Real.log 2 ≤
        (2 * K_X * K_Y) / (2 / 3 : ℝ) :=
      div_le_div₀ (by positivity) hmean_abs (by norm_num) hlog2
    exact hdiv_le.trans_eq (by ring)
  have hfun_eq : (fun ω ↦ ⟪X ω, u⟫_ℝ * ⟪Y ω, v⟫_ℝ - ∫ ω', ⟪X ω', u⟫_ℝ * ⟪Y ω', v⟫_ℝ ∂P) =
      (fun ω ↦ ⟪X ω, u⟫_ℝ * ⟪Y ω, v⟫_ℝ) +
        (fun _ ↦ -(∫ ω', ⟪X ω', u⟫_ℝ * ⟪Y ω', v⟫_ℝ ∂P)) := by
    ext ω; simp only [Pi.add_apply]; ring
  rw [hfun_eq]
  refine (MeasureTheory.eLuxemburgNorm_add_le (isYoungFunction_expPowerYoung le_rfl)
    (hXu.mul hYv) aestronglyMeasurable_const).trans ?_
  refine (add_le_add hprod_norm hconst_norm).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end OrliczMomentBridges

/-! ### 3. Empirical and Population Second-Moment Concentration -/

section SecondMomentConcentration

/-- Empirical cross second-moment matrix `m⁻¹ • ∑ k, X_k Y_kᵀ`. -/
@[expose]
def empCrossSecondMoment {Ω : Type*} {m d₁ d₂ : ℕ}
    (X : Fin m → Ω → EuclideanSpace ℝ (Fin d₁))
    (Y : Fin m → Ω → EuclideanSpace ℝ (Fin d₂)) (ω : Ω) : Matrix (Fin d₁) (Fin d₂) ℝ :=
  (m : ℝ)⁻¹ • ∑ k : Fin m, Matrix.vecMulVec (X k ω).ofLp (Y k ω).ofLp

/-- Definitional expansion of `ProbabilityTheory.empCrossSecondMoment`. -/
lemma empCrossSecondMoment_def {Ω : Type*} {m d₁ d₂ : ℕ}
    (X : Fin m → Ω → EuclideanSpace ℝ (Fin d₁))
    (Y : Fin m → Ω → EuclideanSpace ℝ (Fin d₂)) (ω : Ω) :
    empCrossSecondMoment X Y ω =
      (m : ℝ)⁻¹ • ∑ k : Fin m, Matrix.vecMulVec (X k ω).ofLp (Y k ω).ofLp :=
  rfl

/-- Entrywise evaluation of `ProbabilityTheory.empCrossSecondMoment`. -/
@[simp, grind =]
theorem empCrossSecondMoment_apply {Ω : Type*} {m d₁ d₂ : ℕ}
    (X : Fin m → Ω → EuclideanSpace ℝ (Fin d₁))
    (Y : Fin m → Ω → EuclideanSpace ℝ (Fin d₂)) (ω : Ω) (i : Fin d₁) (j : Fin d₂) :
    empCrossSecondMoment X Y ω i j = (m : ℝ)⁻¹ * ∑ k : Fin m, (X k ω).ofLp i * (Y k ω).ofLp j := by
  simp [empCrossSecondMoment_def, Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- Population cross second-moment matrix `m⁻¹ • ∑ k, 𝔼[X_k Y_kᵀ]`, factored onto
`ProbabilityTheory.crossSecondMomentMatrix`. -/
@[expose]
def popCrossSecondMoment {Ω : Type*} [MeasurableSpace Ω] {m d₁ d₂ : ℕ}
    (X : Fin m → Ω → EuclideanSpace ℝ (Fin d₁))
    (Y : Fin m → Ω → EuclideanSpace ℝ (Fin d₂)) (P : Measure Ω) : Matrix (Fin d₁) (Fin d₂) ℝ :=
  (m : ℝ)⁻¹ • ∑ k : Fin m, crossSecondMomentMatrix P (X k) (Y k)

/-- Definitional expansion of `ProbabilityTheory.popCrossSecondMoment`. -/
lemma popCrossSecondMoment_def {Ω : Type*} [MeasurableSpace Ω] {m d₁ d₂ : ℕ}
    (X : Fin m → Ω → EuclideanSpace ℝ (Fin d₁))
    (Y : Fin m → Ω → EuclideanSpace ℝ (Fin d₂)) (P : Measure Ω) :
    popCrossSecondMoment X Y P =
      (m : ℝ)⁻¹ • ∑ k : Fin m, Matrix.of fun i j ↦ ∫ ω, (X k ω).ofLp i * (Y k ω).ofLp j ∂P := by
  ext i j
  simp [popCrossSecondMoment, crossSecondMomentMatrix_apply, Matrix.sum_apply]

/-- Entrywise evaluation of `ProbabilityTheory.popCrossSecondMoment`. -/
@[simp, grind =]
theorem popCrossSecondMoment_apply {Ω : Type*} [MeasurableSpace Ω] {m d₁ d₂ : ℕ}
    (X : Fin m → Ω → EuclideanSpace ℝ (Fin d₁))
    (Y : Fin m → Ω → EuclideanSpace ℝ (Fin d₂)) (P : Measure Ω) (i : Fin d₁) (j : Fin d₂) :
    popCrossSecondMoment X Y P i j =
      (m : ℝ)⁻¹ * ∑ k : Fin m, ∫ ω, (X k ω).ofLp i * (Y k ω).ofLp j ∂P := by
  simp [popCrossSecondMoment_def, Matrix.smul_apply, Matrix.sum_apply]

/-- Empirical second-moment matrix `m⁻¹ • ∑ k, X_k X_kᵀ`, factored onto
`TauCeti.sampleSecondMoment`. -/
@[expose]
def empSecondMoment {Ω : Type*} {m d : ℕ}
    (X : Fin m → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
  TauCeti.sampleSecondMoment (fun k ↦ (X k ω).ofLp)

/-- Definitional expansion of `ProbabilityTheory.empSecondMoment`. -/
lemma empSecondMoment_def {Ω : Type*} {m d : ℕ}
    (X : Fin m → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    empSecondMoment X ω = empCrossSecondMoment X X ω := by
  ext i j
  simp [empSecondMoment, empCrossSecondMoment, TauCeti.sampleSecondMoment_apply,
    TauCeti.finiteMean_eq_inv_smul_sum, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- Entrywise evaluation of `ProbabilityTheory.empSecondMoment`. -/
@[simp, grind =]
theorem empSecondMoment_apply {Ω : Type*} {m d : ℕ}
    (X : Fin m → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) (i j : Fin d) :
    empSecondMoment X ω i j = (m : ℝ)⁻¹ * ∑ k : Fin m, (X k ω).ofLp i * (X k ω).ofLp j := by
  rw [empSecondMoment_def]
  exact empCrossSecondMoment_apply X X ω i j

/-- Population second-moment matrix `m⁻¹ • ∑ k, 𝔼[X_k X_kᵀ]`, factored onto
`ProbabilityTheory.secondMomentMatrix`. -/
@[expose]
def popSecondMoment {Ω : Type*} [MeasurableSpace Ω] {m d : ℕ}
    (X : Fin m → Ω → EuclideanSpace ℝ (Fin d)) (P : Measure Ω) : Matrix (Fin d) (Fin d) ℝ :=
  (m : ℝ)⁻¹ • ∑ k : Fin m, secondMomentMatrix P (X k)

/-- Definitional expansion of `ProbabilityTheory.popSecondMoment`. -/
lemma popSecondMoment_def {Ω : Type*} [MeasurableSpace Ω] {m d : ℕ}
    (X : Fin m → Ω → EuclideanSpace ℝ (Fin d)) (P : Measure Ω) :
    popSecondMoment X P = popCrossSecondMoment X X P := by
  simp only [popSecondMoment, popCrossSecondMoment,
    secondMomentMatrix_eq_crossSecondMomentMatrix_self]

/-- Entrywise evaluation of `ProbabilityTheory.popSecondMoment`. -/
@[simp, grind =]
theorem popSecondMoment_apply {Ω : Type*} [MeasurableSpace Ω] {m d : ℕ}
    (X : Fin m → Ω → EuclideanSpace ℝ (Fin d)) (P : Measure Ω) (i j : Fin d) :
    popSecondMoment X P i j = (m : ℝ)⁻¹ * ∑ k : Fin m, ∫ ω, (X k ω).ofLp i * (X k ω).ofLp j ∂P := by
  rw [popSecondMoment_def]
  exact popCrossSecondMoment_apply X X P i j

private lemma log_nine_lt_three_cov : Real.log 9 < 3 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 9)]
  have h3 : (2.71 : ℝ) ^ 3 < Real.exp 3 :=
    (pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9] : (2.71 : ℝ) < Real.exp 1)
      (by norm_num) (by norm_num)).trans_eq (by rw [← exp_natCast_mul]; norm_num)
  linarith [show (9 : ℝ) < (2.71 : ℝ) ^ 3 by norm_num]

private lemma measurable_inner_right_vec {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : Measurable X) (u : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun ω ↦ ⟪X ω, u⟫_ℝ) :=
  (continuous_id.inner continuous_const).measurable.comp hX

private lemma dotProduct_empCrossSecondMoment_mulVec {Ω : Type*} {m d₁ d₂ : ℕ}
    (X : Fin m → Ω → EuclideanSpace ℝ (Fin d₁)) (Y : Fin m → Ω → EuclideanSpace ℝ (Fin d₂))
    (ω : Ω) (u : EuclideanSpace ℝ (Fin d₁)) (v : EuclideanSpace ℝ (Fin d₂)) :
    dotProduct u.ofLp (empCrossSecondMoment X Y ω *ᵥ v.ofLp) =
      (m : ℝ)⁻¹ * ∑ k : Fin m, ⟪X k ω, u⟫_ℝ * ⟪Y k ω, v⟫_ℝ := by
  simp only [dotProduct, Matrix.mulVec, empCrossSecondMoment_apply, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial]
  calc
    ∑ i : Fin d₁, u.ofLp i *
        ∑ j : Fin d₂, ((m : ℝ)⁻¹ * ∑ k : Fin m, (X k ω).ofLp i * (Y k ω).ofLp j) * v.ofLp j
        = ∑ i : Fin d₁, ∑ j : Fin d₂, ∑ k : Fin m,
            (m : ℝ)⁻¹ * ((u.ofLp i * (X k ω).ofLp i) * (v.ofLp j * (Y k ω).ofLp j)) := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
            Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ i : Fin d₁, ∑ k : Fin m, ∑ j : Fin d₂,
          (m : ℝ)⁻¹ * ((u.ofLp i * (X k ω).ofLp i) * (v.ofLp j * (Y k ω).ofLp j)) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = (m : ℝ)⁻¹ * ∑ k : Fin m,
          (∑ i : Fin d₁, u.ofLp i * (X k ω).ofLp i) *
            (∑ j : Fin d₂, v.ofLp j * (Y k ω).ofLp j) := by
          rw [Finset.sum_comm]
          simp only [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm

private lemma dotProduct_popCrossSecondMoment_mulVec {Ω : Type*} [MeasurableSpace Ω] {m d₁ d₂ : ℕ}
    {P : Measure Ω} (X : Fin m → Ω → EuclideanSpace ℝ (Fin d₁))
    (Y : Fin m → Ω → EuclideanSpace ℝ (Fin d₂))
    (hInt : ∀ k i j, Integrable (fun ω ↦ (X k ω).ofLp i * (Y k ω).ofLp j) P)
    (u : EuclideanSpace ℝ (Fin d₁)) (v : EuclideanSpace ℝ (Fin d₂)) :
    dotProduct u.ofLp (popCrossSecondMoment X Y P *ᵥ v.ofLp) =
      (m : ℝ)⁻¹ * ∑ k : Fin m, ∫ ω, ⟪X k ω, u⟫_ℝ * ⟪Y k ω, v⟫_ℝ ∂P := by
  have hinner_eq : ∀ k ω,
      ⟪X k ω, u⟫_ℝ * ⟪Y k ω, v⟫_ℝ =
        ∑ i : Fin d₁, ∑ j : Fin d₂, u.ofLp i * v.ofLp j * ((X k ω).ofLp i * (Y k ω).ofLp j) := by
    intro k ω
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hint_inner : ∀ k i,
      Integrable (fun ω ↦
        ∑ j : Fin d₂, u.ofLp i * v.ofLp j * ((X k ω).ofLp i * (Y k ω).ofLp j)) P :=
    fun k i ↦ integrable_finsetSum Finset.univ fun j _ ↦ (hInt k i j).const_mul _
  have hstep1 : ∀ k, ∫ ω, ⟪X k ω, u⟫_ℝ * ⟪Y k ω, v⟫_ℝ ∂P =
      ∑ i : Fin d₁, ∑ j : Fin d₂,
        u.ofLp i * v.ofLp j * ∫ ω, (X k ω).ofLp i * (Y k ω).ofLp j ∂P := fun k ↦ by
    simp_rw [hinner_eq k]
    rw [integral_finsetSum Finset.univ fun i _ ↦ hint_inner k i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun j _ ↦ (hInt k i j).const_mul _]
    refine Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
  simp only [dotProduct, Matrix.mulVec, popCrossSecondMoment_apply]
  simp_rw [hstep1]
  calc
    ∑ i : Fin d₁, u.ofLp i *
        ∑ j : Fin d₂, ((m : ℝ)⁻¹ * ∑ k : Fin m, ∫ ω, (X k ω).ofLp i * (Y k ω).ofLp j ∂P) *
          v.ofLp j
        = ∑ i : Fin d₁, ∑ j : Fin d₂, ∑ k : Fin m,
            (m : ℝ)⁻¹ * (u.ofLp i * v.ofLp j * ∫ ω, (X k ω).ofLp i * (Y k ω).ofLp j ∂P) := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
            Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ i : Fin d₁, ∑ k : Fin m, ∑ j : Fin d₂,
          (m : ℝ)⁻¹ * (u.ofLp i * v.ofLp j * ∫ ω, (X k ω).ofLp i * (Y k ω).ofLp j ∂P) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = (m : ℝ)⁻¹ * ∑ k : Fin m, ∑ i : Fin d₁, ∑ j : Fin d₂,
          u.ofLp i * v.ofLp j * ∫ ω, (X k ω).ofLp i * (Y k ω).ofLp j ∂P := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]

/-- **Non-centered sub-Gaussian cross second-moment concentration**: for $m \ge 1$, independent
pairs $(X_k, Y_k)$ in $\mathbb{R}^{d_1} \times \mathbb{R}^{d_2}$ satisfying
`IsSubgaussianTailVec (X k) K_X P` and `IsSubgaussianTailVec (Y k) K_Y P` (without assuming zero
mean or identical distribution), for every $\delta > 0$,
$P^{\mathrm{real}}(\|m^{-1} \sum_k X_k Y_k^{\top} - m^{-1} \sum_k \mathbb{E}[X_k Y_k^{\top}]\|_2 >
432 K_X K_Y (\sqrt{(d_1 + d_2 + \delta)/m} + (d_1 + d_2 + \delta)/m)) < 2 e^{-\delta}$. -/
theorem subgaussian_crossMoment_tail {Ω : Type*} [MeasurableSpace Ω] {m d₁ d₂ : ℕ}
    (hm : 1 ≤ m) {δ K_X K_Y : ℝ} (hδ : 0 < δ) {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin m → Ω → EuclideanSpace ℝ (Fin d₁)} {Y : Fin m → Ω → EuclideanSpace ℝ (Fin d₂)}
    (h_indep : iIndepFun (fun k ω ↦ (X k ω, Y k ω)) P)
    (hX_meas : ∀ k, Measurable (X k)) (hY_meas : ∀ k, Measurable (Y k))
    (hX_subg : ∀ k, IsSubgaussianTailVec (X k) K_X P)
    (hY_subg : ∀ k, IsSubgaussianTailVec (Y k) K_Y P) :
    P.real {ω | 432 * K_X * K_Y *
          (Real.sqrt ((d₁ + d₂ + δ) / m) + (d₁ + d₂ + δ) / m) <
        Matrix.spectralNorm (empCrossSecondMoment X Y ω - popCrossSecondMoment X Y P)} <
      2 * Real.exp (-δ) := by
  classical
  have hk0 : Fin m := ⟨0, hm⟩
  have hKX_pos : 0 < K_X := (hX_subg hk0).pos
  have hKY_pos : 0 < K_Y := (hY_subg hk0).pos
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  by_cases hd : d₁ = 0 ∨ d₂ = 0
  · have hzero : ∀ ω, empCrossSecondMoment X Y ω - popCrossSecondMoment X Y P = 0 := fun ω ↦ by
      ext i j
      rcases hd with rfl | rfl
      · exact Fin.elim0 i
      · exact Fin.elim0 j
    have hthresh_pos : 0 < 432 * K_X * K_Y *
        (Real.sqrt ((d₁ + d₂ + δ) / m) + (d₁ + d₂ + δ) / m) := by positivity
    have hnull : {ω | 432 * K_X * K_Y *
          (Real.sqrt ((d₁ + d₂ + δ) / m) + (d₁ + d₂ + δ) / m) <
        Matrix.spectralNorm (empCrossSecondMoment X Y ω - popCrossSecondMoment X Y P)} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, hzero ω, Matrix.spectralNorm_zero, Set.mem_empty_iff_false,
        iff_false, not_lt]
      exact hthresh_pos.le
    rw [hnull, measureReal_empty]
    positivity
  · push Not at hd
    have hD_pos : 1 ≤ d₁ + d₂ := by omega
    have hInt : ∀ k i j, Integrable (fun ω ↦ (X k ω).ofLp i * (Y k ω).ofLp j) P := by
      intro k i j
      let ei : EuclideanSpace ℝ (Fin d₁) := EuclideanSpace.single i 1
      let ej : EuclideanSpace ℝ (Fin d₂) := EuclideanSpace.single j 1
      have hXi : AEStronglyMeasurable (fun ω ↦ ⟪X k ω, ei⟫_ℝ) P :=
        (measurable_inner_right_vec (hX_meas k) ei).aestronglyMeasurable
      have hYj : AEStronglyMeasurable (fun ω ↦ ⟪Y k ω, ej⟫_ℝ) P :=
        (measurable_inner_right_vec (hY_meas k) ej).aestronglyMeasurable
      have hint := (hX_subg k).integrable_inner_mul_inner (hY_subg k) ei ej hXi hYj
      refine hint.congr (ae_of_all _ fun ω ↦ ?_)
      simp [ei, ej, EuclideanSpace.inner_single_right]
    set η : ℝ≥0 := (1 / 4 : ℝ≥0)
    have hη_ne : η ≠ 0 := by norm_num [η]
    have hη_lt : η < (1 / 2 : ℝ≥0) := by norm_num [η]
    obtain ⟨N₁, hN₁_sub, hN₁_cov, hN₁_card⟩ :=
      exists_finset_isCover_sphere_euclideanSpace d₁ hη_ne
    obtain ⟨N₂, hN₂_sub, hN₂_cov, hN₂_card⟩ :=
      exists_finset_isCover_sphere_euclideanSpace d₂ hη_ne
    rw [show (1 + 2 / (η : ℝ)) = 9 by norm_num [η]] at hN₁_card hN₂_card
    set x : ℝ := 3 * (d₁ + d₂ : ℝ) + δ
    have hx_pos : 0 < x := by positivity
    set M : ℝ := 216 * K_X * K_Y * (Real.sqrt ((d₁ + d₂ + δ) / m) + (d₁ + d₂ + δ) / m)
    have hM0 : 0 ≤ M := by positivity
    have hthresh : 12 * (6 * K_X * K_Y) * (Real.sqrt (x / m) + x / m) ≤ M := by
      have hx_le : x ≤ 3 * (d₁ + d₂ + δ) := by dsimp only [x]; linarith
      have hdiv_le : x / (m : ℝ) ≤ 3 * ((d₁ + d₂ + δ) / m) := by
        rw [show 3 * ((d₁ + d₂ + δ) / (m : ℝ)) = (3 * (d₁ + d₂ + δ)) / m by ring]
        exact div_le_div_of_nonneg_right hx_le hm_pos.le
      have hsqrt_le : Real.sqrt (x / m) ≤ 3 * Real.sqrt ((d₁ + d₂ + δ) / m) := by
        have h1 : Real.sqrt (x / m) ≤ Real.sqrt (3 * ((d₁ + d₂ + δ) / m)) :=
          Real.sqrt_le_sqrt hdiv_le
        have h2 : Real.sqrt (3 * ((d₁ + d₂ + δ) / m)) = √3 * Real.sqrt ((d₁ + d₂ + δ) / m) :=
          Real.sqrt_mul (by norm_num) _
        have h3 : √3 ≤ 3 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
          exact Real.sqrt_le_sqrt (by norm_num)
        exact h1.trans (h2 ▸ mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg _))
      have hsum : Real.sqrt (x / m) + x / (m : ℝ) ≤
          3 * (Real.sqrt ((d₁ + d₂ + δ) / m) + (d₁ + d₂ + δ) / m) := by linarith
      exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by dsimp only [M]; ring)
    let W (ω : Ω) : Matrix (Fin d₁) (Fin d₂) ℝ :=
      empCrossSecondMoment X Y ω - popCrossSecondMoment X Y P
    let G : Set Ω := ⋂ p ∈ (N₁ ×ˢ N₂), {ω | |dotProduct p.1.ofLp (W ω *ᵥ p.2.ofLp)| ≤ M}
    have hG_sub : G ⊆ {ω | Matrix.spectralNorm (W ω) ≤
        432 * K_X * K_Y * (Real.sqrt ((d₁ + d₂ + δ) / m) + (d₁ + d₂ + δ) / m)} := fun ω hω ↦ by
      simp only [G, Set.mem_iInter, Set.mem_ofPred_eq] at hω ⊢
      exact (spectralNorm_le_of_isCover_sphere (W ω) hη_lt hM0
        (hN₁_sub.trans Metric.sphere_subset_closedBall) hN₁_cov hN₂_cov
        (fun u hu v hv ↦ hω (u, v) (Finset.mem_product.2 ⟨hu, hv⟩))).trans_eq
        (by dsimp only [η, M]; norm_num; ring)
    have hterm : ∀ p ∈ (N₁ ×ˢ N₂),
        P.real {ω | M < |dotProduct p.1.ofLp (W ω *ᵥ p.2.ofLp)|} ≤ 2 * Real.exp (-x) := by
      intro p hp
      rcases Finset.mem_product.1 hp with ⟨hu, hv⟩
      have hu1 : ‖p.1‖ = 1 := mem_sphere_zero_iff_norm.1 (hN₁_sub hu)
      have hv1 : ‖p.2‖ = 1 := mem_sphere_zero_iff_norm.1 (hN₂_sub hv)
      let Z : Fin m → Ω → ℝ := fun k ω ↦
        ⟪X k ω, p.1⟫_ℝ * ⟪Y k ω, p.2⟫_ℝ - ∫ ω', ⟪X k ω', p.1⟫_ℝ * ⟪Y k ω', p.2⟫_ℝ ∂P
      have hZ_meas : ∀ k, AEStronglyMeasurable (Z k) P := fun k ↦
        (((measurable_inner_right_vec (hX_meas k) p.1).mul
          (measurable_inner_right_vec (hY_meas k) p.2)).sub measurable_const).aestronglyMeasurable
      have hZ_indep : iIndepFun Z P :=
        h_indep.comp (fun k z ↦ ⟪z.1, p.1⟫_ℝ * ⟪z.2, p.2⟫_ℝ -
            ∫ ω', ⟪X k ω', p.1⟫_ℝ * ⟪Y k ω', p.2⟫_ℝ ∂P)
          (fun k ↦ (((continuous_fst.inner continuous_const).mul
            (continuous_snd.inner continuous_const)).sub continuous_const).measurable)
      have hZ_mean : ∀ k, ∫ ω, Z k ω ∂P = 0 := fun k ↦ by
        have hint_k : Integrable (fun ω ↦ ⟪X k ω, p.1⟫_ℝ * ⟪Y k ω, p.2⟫_ℝ) P :=
          (hX_subg k).integrable_inner_mul_inner (hY_subg k) p.1 p.2
            (measurable_inner_right_vec (hX_meas k) p.1).aestronglyMeasurable
            (measurable_inner_right_vec (hY_meas k) p.2).aestronglyMeasurable
        simp only [Z]
        rw [integral_sub hint_k (integrable_const _), integral_const, probReal_univ, smul_eq_mul,
          one_mul, sub_self]
      have hZ_norm : ∀ k, MeasureTheory.eLuxemburgNorm (expPowerYoung 1) (Z k) P ≤
          ENNReal.ofReal (6 * K_X * K_Y) := fun k ↦
        (hX_subg k).eLuxemburgNorm_centered_inner_mul_le (hY_subg k) hu1 hv1
          (measurable_inner_right_vec (hX_meas k) p.1).aestronglyMeasurable
          (measurable_inner_right_vec (hY_meas k) p.2).aestronglyMeasurable
      have hdot_eq : ∀ ω, dotProduct p.1.ofLp (W ω *ᵥ p.2.ofLp) =
          (m : ℝ)⁻¹ * ∑ k : Fin m, Z k ω := fun ω ↦ by
        simp only [W, Matrix.sub_mulVec, dotProduct_sub,
          dotProduct_empCrossSecondMoment_mulVec X Y ω p.1 p.2,
          dotProduct_popCrossSecondMoment_mulVec X Y hInt p.1 p.2, Z]
        rw [← mul_sub, ← Finset.sum_sub_distrib]
      exact (measureReal_mono (s₂ := {ω | 12 * (6 * K_X * K_Y) * (Real.sqrt (x / m) + x / m) <
          |(m : ℝ)⁻¹ * ∑ k : Fin m, Z k ω|}) fun ω hω ↦ by
        simp only [Set.mem_ofPred_eq] at hω ⊢
        rw [← hdot_eq ω]
        exact hthresh.trans_lt hω).trans
        (bernstein_orliczPsi1_tail hm (by positivity) hx_pos hZ_indep hZ_meas hZ_mean hZ_norm)
    have hsub_compl : {ω | 432 * K_X * K_Y *
          (Real.sqrt ((d₁ + d₂ + δ) / m) + (d₁ + d₂ + δ) / m) <
        Matrix.spectralNorm (W ω)} ⊆ Gᶜ := fun ω hω hG ↦ by
      have h1 : 432 * K_X * K_Y * (Real.sqrt ((d₁ + d₂ + δ) / m) + (d₁ + d₂ + δ) / m) <
          Matrix.spectralNorm (W ω) := hω
      have h2 : Matrix.spectralNorm (W ω) ≤
          432 * K_X * K_Y * (Real.sqrt ((d₁ + d₂ + δ) / m) + (d₁ + d₂ + δ) / m) := hG_sub hG
      exact not_le_of_gt h1 h2
    have hGc_eq : Gᶜ = ⋃ p ∈ (N₁ ×ˢ N₂), {ω | M < |dotProduct p.1.ofLp (W ω *ᵥ p.2.ofLp)|} := by
      ext ω; simp [G]
    have hGc_lt : P.real Gᶜ < 2 * Real.exp (-δ) := by
      rw [hGc_eq]
      calc
        P.real (⋃ p ∈ (N₁ ×ˢ N₂), {ω | M < |dotProduct p.1.ofLp (W ω *ᵥ p.2.ofLp)|})
            ≤ ∑ p ∈ (N₁ ×ˢ N₂), P.real {ω | M < |dotProduct p.1.ofLp (W ω *ᵥ p.2.ofLp)|} :=
              measureReal_biUnion_finset_le _ _
        _ ≤ ∑ _p ∈ (N₁ ×ˢ N₂), (2 * Real.exp (-x)) := Finset.sum_le_sum hterm
        _ = ((N₁ ×ˢ N₂).card : ℝ) * (2 * Real.exp (-x)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (9 : ℝ) ^ (d₁ + d₂) * (2 * Real.exp (-x)) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              rw [Finset.card_product, Nat.cast_mul, pow_add]
              exact mul_le_mul hN₁_card hN₂_card (Nat.cast_nonneg _) (by positivity)
        _ = (9 * Real.exp (-3)) ^ (d₁ + d₂) * (2 * Real.exp (-δ)) := by
              rw [mul_pow, ← exp_natCast_mul]
              have h_exp : Real.exp (-x) = Real.exp (-3 * (d₁ + d₂ : ℝ)) * Real.exp (-δ) := by
                rw [← Real.exp_add]; congr 1; dsimp only [x]; ring
              have h_cast : ((d₁ + d₂ : ℕ) : ℝ) * (-3) = -3 * (d₁ + d₂ : ℝ) := by push_cast; ring
              rw [h_exp, h_cast]
              ring
        _ < 1 * (2 * Real.exp (-δ)) := by
              have h9e : 9 * Real.exp (-3) < 1 := by
                have hlt : (9 : ℝ) < Real.exp 3 := (Real.log_lt_iff_lt_exp (by norm_num)).1
                  log_nine_lt_three_cov
                have he_pos : 0 < Real.exp (-3) := Real.exp_pos _
                have hprod : Real.exp 3 * Real.exp (-3) = 1 := by
                  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
                nlinarith
              have hpow : (9 * Real.exp (-3)) ^ (d₁ + d₂) < 1 :=
                pow_lt_one₀ (by positivity) h9e (by omega)
              exact mul_lt_mul_of_pos_right hpow (by positivity)
        _ = 2 * Real.exp (-δ) := one_mul _
    exact (measureReal_mono hsub_compl).trans_lt hGc_lt

/-- **Non-centered sub-Gaussian second-moment concentration**: for $m \ge 1$, independent
$X_k \in \mathbb{R}^d$ satisfying `IsSubgaussianTailVec (X k) K P`, and $\delta > 0$,
$P^{\mathrm{real}}(\|m^{-1}\sum_k X_k X_k^{\top} - m^{-1}\sum_k \mathbb{E}[X_k X_k^{\top}]\|_2 >
864 K^2 (\sqrt{(d + \delta)/m} + (d + \delta)/m)) < 2 e^{-\delta}$. -/
theorem subgaussian_secondMoment_tail {Ω : Type*} [MeasurableSpace Ω] {m d : ℕ}
    (hm : 1 ≤ m) {δ K : ℝ} (hδ : 0 < δ) {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin m → Ω → EuclideanSpace ℝ (Fin d)}
    (h_indep : iIndepFun X P) (hX_meas : ∀ k, Measurable (X k))
    (hX_subg : ∀ k, IsSubgaussianTailVec (X k) K P) :
    P.real {ω | 864 * K ^ 2 * (Real.sqrt ((d + δ) / m) + (d + δ) / m) <
        Matrix.spectralNorm (empSecondMoment X ω - popSecondMoment X P)} <
      2 * Real.exp (-δ) := by
  have hk0 : Fin m := ⟨0, hm⟩
  have hK_pos : 0 < K := (hX_subg hk0).pos
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hpair_indep : iIndepFun (fun k ω ↦ (X k ω, X k ω)) P :=
    h_indep.comp (fun _ x ↦ (x, x)) (fun _ ↦ measurable_id.prodMk measurable_id)
  have hcross := subgaussian_crossMoment_tail hm hδ hpair_indep hX_meas hX_meas hX_subg hX_subg
  have hle_thresh : 432 * K * K *
      (Real.sqrt ((d + d + δ) / m) + (d + d + δ) / m) ≤
      864 * K ^ 2 * (Real.sqrt ((d + δ) / m) + (d + δ) / m) := by
    have hnum : (d : ℝ) + d + δ ≤ 2 * (d + δ) := by linarith
    have hdiv : ((d : ℝ) + d + δ) / m ≤ 2 * ((d + δ) / m) := by
      rw [show 2 * (((d : ℝ) + δ) / m) = (2 * (d + δ)) / m by ring]
      exact div_le_div_of_nonneg_right hnum hm_pos.le
    have hsqrt : Real.sqrt ((d + d + δ) / m) ≤ 2 * Real.sqrt ((d + δ) / m) := by
      have h1 := Real.sqrt_le_sqrt hdiv
      rw [Real.sqrt_mul zero_le_two] at h1
      have h2 : √2 ≤ 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_le_sqrt (by norm_num)
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _))
    have hsum : Real.sqrt ((d + d + δ) / m) + (d + d + δ) / m ≤
        2 * (Real.sqrt ((d + δ) / m) + (d + δ) / m) := by linarith
    calc
      432 * K * K * (Real.sqrt ((d + d + δ) / m) + (d + d + δ) / m)
          ≤ 432 * K * K * (2 * (Real.sqrt ((d + δ) / m) + (d + δ) / m)) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 864 * K ^ 2 * (Real.sqrt ((d + δ) / m) + (d + δ) / m) := by ring
  have hsub : {ω | 864 * K ^ 2 * (Real.sqrt ((d + δ) / m) + (d + δ) / m) <
        Matrix.spectralNorm (empSecondMoment X ω - popSecondMoment X P)} ⊆
      {ω | 432 * K * K * (Real.sqrt ((d + d + δ) / m) + (d + d + δ) / m) <
        Matrix.spectralNorm (empCrossSecondMoment X X ω - popCrossSecondMoment X X P)} := by
    intro ω hω
    rw [Set.mem_ofPred_eq, ← empSecondMoment_def, ← popSecondMoment_def]
    exact hle_thresh.trans_lt hω
  exact (measureReal_mono hsub).trans_lt hcross

private lemma vecMulVec_toEuclideanLin {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (hS : S.IsSymm) (z : EuclideanSpace ℝ (Fin d)) :
    Matrix.vecMulVec (S.toEuclideanLin z).ofLp (S.toEuclideanLin z).ofLp =
      S * Matrix.vecMulVec z.ofLp z.ofLp * S := by
  ext i j
  simp only [Matrix.vecMulVec_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  have hsj : S j s = S s j := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M j s) hS.symm
  rw [hsj]
  ring

/-- **Whitened sub-Gaussian second-moment concentration** (Vershynin Exercise 4.7.3):
if `S.PosDef` and the whitened rows $Z_k = S^{-1/2} X_k$ satisfy `IsSubgaussianTailVec (Z k) K P`,
then for $m \ge 1$ and $\delta > 0$,
$P^{\mathrm{real}}(\|m^{-1}\sum_k X_k X_k^{\top} - m^{-1}\sum_k \mathbb{E}[X_k X_k^{\top}]\|_2 >
864 K^2 \|S\|_2 (\sqrt{(d + \delta)/m} + (d + \delta)/m)) < 2 e^{-\delta}$. -/
theorem subgaussian_secondMoment_whitened_tail {Ω : Type*} [MeasurableSpace Ω] {m d : ℕ}
    (hm : 1 ≤ m) {δ K : ℝ} (hδ : 0 < δ) {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    {X : Fin m → Ω → EuclideanSpace ℝ (Fin d)}
    (h_indep : iIndepFun X P) (hX_meas : ∀ k, Measurable (X k))
    (hZ_subg : ∀ k, IsSubgaussianTailVec
      (fun ω ↦ (Matrix.posDefInvSqrt S).toEuclideanLin (X k ω)) K P) :
    P.real {ω | 864 * K ^ 2 * Matrix.spectralNorm S *
          (Real.sqrt ((d + δ) / m) + (d + δ) / m) <
        Matrix.spectralNorm (empSecondMoment X ω - popSecondMoment X P)} <
      2 * Real.exp (-δ) := by
  classical
  let W : Matrix (Fin d) (Fin d) ℝ := Matrix.posDefInvSqrt S
  let R : Matrix (Fin d) (Fin d) ℝ := Matrix.covSqrt S
  let Z : Fin m → Ω → EuclideanSpace ℝ (Fin d) := fun k ω ↦ W.toEuclideanLin (X k ω)
  have hR_symm : R.IsSymm := Matrix.isSymm_covSqrt S
  have hRW : R * W = 1 := hS.covSqrt_mul_posDefInvSqrt
  have hRR : R * R = S := hS.posSemidef.covSqrt_mul_self
  have hXZ : ∀ k ω, X k ω = R.toEuclideanLin (Z k ω) := fun k ω ↦ by
    simp only [Z]
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hRW, Matrix.toLpLin_one,
      LinearMap.id_apply]
  have hW_meas : Measurable (LinearMap.toContinuousLinearMap W.toEuclideanLin) :=
    ContinuousLinearMap.continuous _ |>.measurable
  have hZ_meas : ∀ k, Measurable (Z k) := fun k ↦ hW_meas.comp (hX_meas k)
  have hZ_indep : iIndepFun Z P := h_indep.comp (fun _ ↦ W.toEuclideanLin) (fun _ ↦ hW_meas)
  have hInt_Z : ∀ k i j, Integrable (fun ω ↦ (Z k ω).ofLp i * (Z k ω).ofLp j) P := by
    intro k i j
    let ei : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
    let ej : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j 1
    have hZi : AEStronglyMeasurable (fun ω ↦ ⟪Z k ω, ei⟫_ℝ) P :=
      (measurable_inner_right_vec (hZ_meas k) ei).aestronglyMeasurable
    have hZj : AEStronglyMeasurable (fun ω ↦ ⟪Z k ω, ej⟫_ℝ) P :=
      (measurable_inner_right_vec (hZ_meas k) ej).aestronglyMeasurable
    have hint := (hZ_subg k).integrable_inner_mul_inner (hZ_subg k) ei ej hZi hZj
    refine hint.congr (ae_of_all _ fun ω ↦ ?_)
    simp [Z, W, ei, ej, EuclideanSpace.inner_single_right]
  have hemp_eq : ∀ ω, empSecondMoment X ω = R * empSecondMoment Z ω * R := fun ω ↦ by
    simp only [empSecondMoment_def, empCrossSecondMoment_def]
    have hsum_eq : ∑ k : Fin m, Matrix.vecMulVec (X k ω).ofLp (X k ω).ofLp =
        R * (∑ k : Fin m, Matrix.vecMulVec (Z k ω).ofLp (Z k ω).ofLp) * R := by
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hXZ k ω, vecMulVec_toEuclideanLin R hR_symm (Z k ω)]
    rw [hsum_eq]
    simp only [Matrix.mul_smul, Matrix.smul_mul]
  have hpop_eq : popSecondMoment X P = R * popSecondMoment Z P * R := by
    ext i j
    simp only [popSecondMoment_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    have hentry : ∀ k, ∫ ω, (X k ω).ofLp i * (X k ω).ofLp j ∂P =
        ∑ r : Fin d, ∑ s : Fin d, R i r * (∫ ω, (Z k ω).ofLp r * (Z k ω).ofLp s ∂P) * R s j := by
      intro k
      have hpt : ∀ ω, (X k ω).ofLp i * (X k ω).ofLp j =
          ∑ r : Fin d, ∑ s : Fin d, R i r * R s j * ((Z k ω).ofLp r * (Z k ω).ofLp s) := by
        intro ω
        have hi : (X k ω).ofLp i = ∑ r : Fin d, R i r * (Z k ω).ofLp r := by
          rw [hXZ k ω]; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
        have hj : (X k ω).ofLp j = ∑ s : Fin d, R s j * (Z k ω).ofLp s := by
          rw [hXZ k ω]
          simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          have hsj : R j s = S.covSqrt s j := by
            have := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M j s) hR_symm.symm
            exact this
          rw [hsj]
        rw [hi, hj, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ by ring
      simp_rw [hpt]
      have hint_r : ∀ r, Integrable (fun ω ↦
          ∑ s : Fin d, R i r * R s j * ((Z k ω).ofLp r * (Z k ω).ofLp s)) P := fun r ↦
        integrable_finsetSum Finset.univ fun s _ ↦ (hInt_Z k r s).const_mul _
      rw [integral_finsetSum Finset.univ fun r _ ↦ hint_r r]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [integral_finsetSum Finset.univ fun s _ ↦ (hInt_Z k r s).const_mul _]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [integral_const_mul]
      ring
    simp_rw [hentry]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hnorm_diff : ∀ ω,
      Matrix.spectralNorm (empSecondMoment X ω - popSecondMoment X P) ≤
        Matrix.spectralNorm S *
          Matrix.spectralNorm (empSecondMoment Z ω - popSecondMoment Z P) := by
    intro ω
    rw [hemp_eq ω, hpop_eq]
    have hfac : R * empSecondMoment Z ω * R - R * popSecondMoment Z P * R =
        R * (empSecondMoment Z ω - popSecondMoment Z P) * R := by
      simp only [Matrix.mul_sub, Matrix.sub_mul]
    rw [hfac]
    have hR2 : Matrix.spectralNorm R ^ 2 = Matrix.spectralNorm S := by
      rw [← Matrix.spectralNorm_transpose_mul_self, hR_symm.eq, hRR]
    refine (Matrix.spectralNorm_mul_le _ _).trans ?_
    refine (mul_le_mul_of_nonneg_right (Matrix.spectralNorm_mul_le _ _)
      (Matrix.spectralNorm_nonneg _)).trans ?_
    calc
      Matrix.spectralNorm R * Matrix.spectralNorm (empSecondMoment Z ω - popSecondMoment Z P) *
          Matrix.spectralNorm R
          = Matrix.spectralNorm R ^ 2 *
              Matrix.spectralNorm (empSecondMoment Z ω - popSecondMoment Z P) := by ring
      _ = Matrix.spectralNorm S *
            Matrix.spectralNorm (empSecondMoment Z ω - popSecondMoment Z P) := by rw [hR2]
    exact le_rfl
  rcases eq_or_lt_of_le (Matrix.spectralNorm_nonneg S) with hS0 | hS_pos
  · have hS0' : Matrix.spectralNorm S = 0 := hS0.symm
    have hnull : {ω | 864 * K ^ 2 * Matrix.spectralNorm S *
          (Real.sqrt ((d + δ) / m) + (d + δ) / m) <
        Matrix.spectralNorm (empSecondMoment X ω - popSecondMoment X P)} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, hS0', mul_zero, zero_mul, Set.mem_empty_iff_false, iff_false,
        not_lt]
      exact (hnorm_diff ω).trans (by simp [hS0'])
    rw [hnull, measureReal_empty]
    positivity
  · have htail_Z := subgaussian_secondMoment_tail hm hδ hZ_indep hZ_meas hZ_subg
    have hsub : {ω | 864 * K ^ 2 * Matrix.spectralNorm S *
          (Real.sqrt ((d + δ) / m) + (d + δ) / m) <
        Matrix.spectralNorm (empSecondMoment X ω - popSecondMoment X P)} ⊆
        {ω | 864 * K ^ 2 * (Real.sqrt ((d + δ) / m) + (d + δ) / m) <
          Matrix.spectralNorm (empSecondMoment Z ω - popSecondMoment Z P)} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have hlt : Matrix.spectralNorm S *
          (864 * K ^ 2 * (Real.sqrt ((d + δ) / m) + (d + δ) / m)) <
          Matrix.spectralNorm S *
            Matrix.spectralNorm (empSecondMoment Z ω - popSecondMoment Z P) := by
        calc
          Matrix.spectralNorm S * (864 * K ^ 2 * (Real.sqrt ((d + δ) / m) + (d + δ) / m))
              = 864 * K ^ 2 * Matrix.spectralNorm S *
                  (Real.sqrt ((d + δ) / m) + (d + δ) / m) := by ring
          _ < Matrix.spectralNorm (empSecondMoment X ω - popSecondMoment X P) := hω
          _ ≤ Matrix.spectralNorm S *
                Matrix.spectralNorm (empSecondMoment Z ω - popSecondMoment Z P) := hnorm_diff ω
      exact lt_of_mul_lt_mul_left hlt (Matrix.spectralNorm_nonneg S)
    exact (measureReal_mono hsub).trans_lt htail_Z

end SecondMomentConcentration

/-! ### 4. Deterministic Matrix-Inverse Neumann Stability -/

section NeumannStability

end NeumannStability

end ProbabilityTheory

namespace Matrix

/-- **Neumann invertibility stability**: if `IsUnit Abar` and
`Matrix.spectralNorm Abar⁻¹ * Matrix.spectralNorm (A - Abar) ≤ 1 / 2`, then `IsUnit A`. -/
theorem isUnit_of_spectralNorm_inv_mul_sub_le_half {n : Type*} [Fintype n] [DecidableEq n]
    {A Abar : Matrix n n ℝ} (hAbar : IsUnit Abar)
    (hbound : Matrix.spectralNorm Abar⁻¹ * Matrix.spectralNorm (A - Abar) ≤ 1 / 2) :
    IsUnit A := by
  have h := Matrix.isUnit_add_and_l2_opNorm_inv_le hAbar (E := A - Abar) (by
    simpa only [Matrix.spectralNorm_eq_l2OpNorm] using hbound.trans_lt (by norm_num))
  simpa only [add_sub_cancel] using h.1

/-- **Neumann inverse norm bound**: if `IsUnit Abar` and
`Matrix.spectralNorm Abar⁻¹ * Matrix.spectralNorm (A - Abar) ≤ 1 / 2`, then
`Matrix.spectralNorm A⁻¹ ≤ 2 * Matrix.spectralNorm Abar⁻¹`. -/
theorem spectralNorm_inv_le_two_mul_of_sub_le {n : Type*} [Fintype n] [DecidableEq n]
    {A Abar : Matrix n n ℝ} (hAbar : IsUnit Abar)
    (hbound : Matrix.spectralNorm Abar⁻¹ * Matrix.spectralNorm (A - Abar) ≤ 1 / 2) :
    Matrix.spectralNorm A⁻¹ ≤ 2 * Matrix.spectralNorm Abar⁻¹ := by
  have h := Matrix.isUnit_add_and_l2_opNorm_inv_le hAbar (E := A - Abar) (by
    simpa only [Matrix.spectralNorm_eq_l2OpNorm] using hbound.trans_lt (by norm_num))
  have hle : Matrix.spectralNorm A⁻¹ ≤
      Matrix.spectralNorm Abar⁻¹ /
        (1 - Matrix.spectralNorm Abar⁻¹ * Matrix.spectralNorm (A - Abar)) := by
    simpa only [add_sub_cancel, Matrix.spectralNorm_eq_l2OpNorm] using h.2
  have hden : (1 / 2 : ℝ) ≤ 1 - Matrix.spectralNorm Abar⁻¹ * Matrix.spectralNorm (A - Abar) := by
    linarith
  have hdiv : Matrix.spectralNorm Abar⁻¹ /
      (1 - Matrix.spectralNorm Abar⁻¹ * Matrix.spectralNorm (A - Abar)) ≤
      Matrix.spectralNorm Abar⁻¹ / (1 / 2 : ℝ) :=
    div_le_div_of_nonneg_left (Matrix.spectralNorm_nonneg _) (by norm_num) hden
  exact (hle.trans hdiv).trans_eq (by ring)

/-- **Neumann perturbed linear-solve stability**: if `IsUnit Abar` and
`Matrix.spectralNorm Abar⁻¹ * Matrix.spectralNorm (A - Abar) ≤ 1 / 2`, then
`Matrix.spectralNorm (A⁻¹ * B - Abar⁻¹ * Bbar) ≤
(2 * Matrix.spectralNorm Abar⁻¹ ^ 2 * Matrix.spectralNorm Bbar + 2 * Matrix.spectralNorm Abar⁻¹) *
max (Matrix.spectralNorm (A - Abar)) (Matrix.spectralNorm (B - Bbar))`. -/
theorem spectralNorm_inv_mul_sub_inv_mul_le {n p : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] {A Abar : Matrix n n ℝ} {B Bbar : Matrix n p ℝ}
    (hAbar : IsUnit Abar)
    (hbound : Matrix.spectralNorm Abar⁻¹ * Matrix.spectralNorm (A - Abar) ≤ 1 / 2) :
    Matrix.spectralNorm (A⁻¹ * B - Abar⁻¹ * Bbar) ≤
      (2 * Matrix.spectralNorm Abar⁻¹ ^ 2 * Matrix.spectralNorm Bbar +
        2 * Matrix.spectralNorm Abar⁻¹) *
        max (Matrix.spectralNorm (A - Abar)) (Matrix.spectralNorm (B - Bbar)) := by
  have hA : IsUnit A := isUnit_of_spectralNorm_inv_mul_sub_le_half hAbar hbound
  have hA_inv : Matrix.spectralNorm A⁻¹ ≤ 2 * Matrix.spectralNorm Abar⁻¹ :=
    spectralNorm_inv_le_two_mul_of_sub_le hAbar hbound
  have hdetA : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  have hdetAbar : IsUnit Abar.det := Abar.isUnit_iff_isUnit_det.mp hAbar
  have hinv_diff : A⁻¹ - Abar⁻¹ = A⁻¹ * (Abar - A) * Abar⁻¹ := by
    calc
      A⁻¹ - Abar⁻¹ = A⁻¹ * (Abar * Abar⁻¹) - (A⁻¹ * A) * Abar⁻¹ := by
        rw [Matrix.mul_nonsing_inv Abar hdetAbar, Matrix.nonsing_inv_mul A hdetA,
          Matrix.mul_one, Matrix.one_mul]
      _ = A⁻¹ * (Abar - A) * Abar⁻¹ := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  have hid : A⁻¹ * B - Abar⁻¹ * Bbar =
      A⁻¹ * (B - Bbar) + A⁻¹ * (Abar - A) * Abar⁻¹ * Bbar := by
    calc
      A⁻¹ * B - Abar⁻¹ * Bbar = A⁻¹ * (B - Bbar) + (A⁻¹ - Abar⁻¹) * Bbar := by
        simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
      _ = A⁻¹ * (B - Bbar) + A⁻¹ * (Abar - A) * Abar⁻¹ * Bbar := by
        rw [hinv_diff]
  rw [hid]
  set M : ℝ := max (Matrix.spectralNorm (A - Abar)) (Matrix.spectralNorm (B - Bbar))
  have hA_le_M : Matrix.spectralNorm (Abar - A) ≤ M := by
    rw [Matrix.spectralNorm_sub_rev]
    exact le_max_left _ _
  have hB_le_M : Matrix.spectralNorm (B - Bbar) ≤ M := le_max_right _ _
  have hterm1 : Matrix.spectralNorm (A⁻¹ * (B - Bbar)) ≤ 2 * Matrix.spectralNorm Abar⁻¹ * M := by
    refine (Matrix.spectralNorm_mul_le _ _).trans ?_
    exact mul_le_mul hA_inv hB_le_M (Matrix.spectralNorm_nonneg _)
      (mul_nonneg zero_le_two (Matrix.spectralNorm_nonneg _))
  have hterm2 : Matrix.spectralNorm (A⁻¹ * (Abar - A) * Abar⁻¹ * Bbar) ≤
      2 * Matrix.spectralNorm Abar⁻¹ ^ 2 * Matrix.spectralNorm Bbar * M := by
    refine (Matrix.spectralNorm_mul_le _ _).trans ?_
    refine (mul_le_mul_of_nonneg_right (Matrix.spectralNorm_mul_le _ _)
      (Matrix.spectralNorm_nonneg _)).trans ?_
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Matrix.spectralNorm_mul_le _ _)
      (Matrix.spectralNorm_nonneg _)) (Matrix.spectralNorm_nonneg _)).trans ?_
    have hM_nn : 0 ≤ M := le_trans (Matrix.spectralNorm_nonneg _) hB_le_M
    have hmul : Matrix.spectralNorm A⁻¹ * Matrix.spectralNorm (Abar - A) *
        Matrix.spectralNorm Abar⁻¹ * Matrix.spectralNorm Bbar ≤
        (2 * Matrix.spectralNorm Abar⁻¹) * M * Matrix.spectralNorm Abar⁻¹ *
          Matrix.spectralNorm Bbar := by
      have h1 := mul_le_mul hA_inv hA_le_M (Matrix.spectralNorm_nonneg _)
        (mul_nonneg zero_le_two (Matrix.spectralNorm_nonneg _))
      have h2 := mul_le_mul_of_nonneg_right h1 (Matrix.spectralNorm_nonneg Abar⁻¹)
      exact mul_le_mul_of_nonneg_right h2 (Matrix.spectralNorm_nonneg Bbar)
    exact hmul.trans_eq (by ring)
  exact (Matrix.spectralNorm_add_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq (by ring))

end Matrix

/-! ### 5. Constructive Nontrivial Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

namespace ProbabilityTheory

section Witnesses

/-- Positive and negative witnesses for `IsSubgaussianTailVec` on `EuclideanSpace ℝ (Fin 2)`:
the standard Gaussian `multivariateGaussian 0 1` satisfies `IsSubgaussianTailVec id (√2)` and
is not almost-everywhere zero, whereas `Measure.dirac (EuclideanSpace.single 0 2)` violates
`IsSubgaussianTailVec id 1`. -/
theorem exists_nontrivial_isSubgaussianTailVec_and_not :
    (∃ (P : Measure (EuclideanSpace ℝ (Fin 2))) (_ : IsProbabilityMeasure P)
        (X : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      IsSubgaussianTailVec X (√2) P ∧ ¬ X =ᵐ[P] 0) ∧
    (∃ (P : Measure (EuclideanSpace ℝ (Fin 2))) (_ : IsProbabilityMeasure P)
        (X : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      ¬ IsSubgaussianTailVec X 1 P) := by
  refine ⟨⟨multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ), inferInstance, id, ?_, ?_⟩,
    ⟨Measure.dirac (EuclideanSpace.single (0 : Fin 2) (2 : ℝ)), inferInstance, id, ?_⟩⟩
  · have hlaw : HasLaw (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        (multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)) := HasLaw.id
    have hspec1 : Matrix.spectralNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
      rw [Matrix.spectralNorm_def]
      have hid : (LinearMap.toContinuousLinearMap (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin) =
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
        ext x i; simp
      rw [hid, ContinuousLinearMap.norm_id]
    simpa [hspec1] using isSubgaussianTailVec_multivariateGaussian_zero hlaw Matrix.PosDef.one
  · intro hae
    let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
    have hmap : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1).map (fun x ↦ ⟪e0, x⟫_ℝ) =
        gaussianReal 0 1 := by
      have he0 : ‖e0‖ = 1 := by simp [e0]
      simpa [he0] using
        TauCeti.Probability.map_inner_multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
          e0 Matrix.PosSemidef.one
    have hzero : (fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪e0, x⟫_ℝ) =ᵐ[multivariateGaussian 0 1] 0 :=
      hae.mono fun x hx ↦ by
        have hx0 : x = 0 := hx
        simp [hx0]
    have hdirac : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1).map
        (fun x ↦ ⟪e0, x⟫_ℝ) = Measure.dirac 0 :=
      (Measure.map_congr hzero).trans (by
        simp only [Pi.zero_def, Measure.map_const, measure_univ, one_smul])
    have hne : gaussianReal 0 (1 : ℝ≥0) ≠ Measure.dirac 0 := by
      rw [← gaussianReal_zero_var 0, ne_eq, gaussianReal_ext_iff]
      norm_num
    exact hne (hmap.symm.trans hdirac)
  · intro hsub
    let u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
    have hu : ‖u‖ = 1 := by simp [u]
    have htail := hsub.2 u hu 1 zero_le_one
    dsimp only [id_eq] at htail
    have hinner : ⟪(EuclideanSpace.single (0 : Fin 2) (2 : ℝ)), u⟫_ℝ = 2 := by
      simp [u, EuclideanSpace.inner_single_right]
    have hmem : (EuclideanSpace.single (0 : Fin 2) (2 : ℝ)) ∈ {ω | (1 : ℝ) < |⟪ω, u⟫_ℝ|} := by
      simp only [Set.mem_ofPred_eq, hinner]; norm_num
    have hmeas : MeasurableSet {ω : EuclideanSpace ℝ (Fin 2) | (1 : ℝ) < |⟪ω, u⟫_ℝ|} :=
      measurableSet_lt measurable_const
        (continuous_abs.comp (continuous_id.inner continuous_const)).measurable
    rw [Measure.real, Measure.dirac_apply' _ hmeas, Set.indicator_of_mem hmem, Pi.one_apply,
      ENNReal.toReal_one] at htail
    have hexp : Real.exp (-((1 / 1 : ℝ) ^ 2)) < 1 / 2 := by
      have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hprod : Real.exp 1 * Real.exp (-1) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hpos : 0 < Real.exp (-1) := Real.exp_pos _
      rw [show -((1 / 1 : ℝ) ^ 2) = -1 by norm_num]
      nlinarith
    linarith

end Witnesses

end ProbabilityTheory

end
