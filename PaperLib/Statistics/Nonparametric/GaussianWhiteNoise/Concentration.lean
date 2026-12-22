module

public import PaperLib.Probability.Concentration.SubgaussianQuadraticForm.GaussianTail
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Concentration Inequalities, Sobolev Ellipsoids, and Harmonic Series Rates

Foundational sub-gamma concentration inequalities, Sobolev ellipsoid geometry, and polynomial-decay
harmonic series rate bounds for Gaussian white noise and sequence models under standard Lean axioms:

1. **Weighted $\chi^2_1 - 1$ Gaussian quadratic tail inequalities**:
   `ProbabilityTheory.iIndepFun.measureReal_sum_mul_gaussianReal_sq_sub_one_gt_le` and
   `ProbabilityTheory.iIndepFun.measureReal_sum_mul_gaussianReal_sq_sub_one_ge_le`.
2. **Sobolev ellipsoids on real Hilbert spaces**:
   `HilbertBasis.sobolevEllipsoid`, `HilbertBasis.sobolevEllipsoid_def`,
   `HilbertBasis.mem_sobolevEllipsoid_iff`, `HilbertBasis.zero_mem_sobolevEllipsoid`,
   `HilbertBasis.sobolevEllipsoid_mono_radius`, `HilbertBasis.single_smul_mem_sobolevEllipsoid`,
   `HilbertBasis.finset_sum_smul_mem_sobolevEllipsoid`, and the Sobolev tail bound
   `HilbertBasis.tsum_sq_inner_drop_le_of_mem_sobolevEllipsoid`.
3. **Polynomial eigenvalue decay predicates**:
   `ProbabilityTheory.IsPolyDecay`, `ProbabilityTheory.isPolyDecay_def`,
   `ProbabilityTheory.isPolyDecay_iff`, `ProbabilityTheory.IsPolyDecay.pos`,
   `ProbabilityTheory.IsPolyDecay.summable`, `ProbabilityTheory.stdPolyDecay`,
   `ProbabilityTheory.stdPolyDecay_def`, `ProbabilityTheory.coe_stdPolyDecay`, and
   `ProbabilityTheory.isPolyDecay_stdPolyDecay`.
4. **Polynomial series and Pinsker harmonic rate bounds**:
   `Real.summable_nat_add_one_rpow_neg`, `Real.tsum_nat_add_rpow_neg_le`,
   `Real.tsum_nat_add_rpow_neg_le_of_pos`, `Real.le_tsum_nat_add_rpow_neg`,
   `Real.sum_range_nat_add_one_rpow_le`, `Real.tsum_rpow_div_one_add_mul_rpow_le`,
   `Real.le_tsum_rpow_div_one_add_mul_rpow`, `Real.tsum_weighted_rpow_div_le`, and
   `Real.le_tsum_weighted_rpow_div`.

## Main declarations

- `ProbabilityTheory.iIndepFun.measureReal_sum_mul_gaussianReal_sq_sub_one_gt_le`,
  `ProbabilityTheory.iIndepFun.measureReal_sum_mul_gaussianReal_sq_sub_one_ge_le`: sub-gamma tail
  bounds for centered weighted sums of squared independent standard Gaussian random variables.
- `HilbertBasis.sobolevEllipsoid`, `HilbertBasis.sobolevEllipsoid_def`,
  `HilbertBasis.mem_sobolevEllipsoid_iff`, `HilbertBasis.zero_mem_sobolevEllipsoid`,
  `HilbertBasis.sobolevEllipsoid_mono_radius`, `HilbertBasis.single_smul_mem_sobolevEllipsoid`,
  `HilbertBasis.finset_sum_smul_mem_sobolevEllipsoid`,
  `HilbertBasis.tsum_sq_inner_drop_le_of_mem_sobolevEllipsoid`: Sobolev ellipsoid membership,
  monotonicity, finite basis combinations, and tail truncation error bounds.
- `ProbabilityTheory.IsPolyDecay`, `ProbabilityTheory.isPolyDecay_def`,
  `ProbabilityTheory.isPolyDecay_iff`, `ProbabilityTheory.IsPolyDecay.pos`,
  `ProbabilityTheory.IsPolyDecay.summable`, `ProbabilityTheory.stdPolyDecay`,
  `ProbabilityTheory.stdPolyDecay_def`, `ProbabilityTheory.coe_stdPolyDecay`,
  `ProbabilityTheory.isPolyDecay_stdPolyDecay`: two-sided polynomial decay predicate and canonical
  sequence $(k + 1)^{-1 - 2\alpha}$.
- `Real.summable_nat_add_one_rpow_neg`, `Real.tsum_nat_add_rpow_neg_le`,
  `Real.tsum_nat_add_rpow_neg_le_of_pos`, `Real.le_tsum_nat_add_rpow_neg`,
  `Real.sum_range_nat_add_one_rpow_le`, `Real.tsum_rpow_div_one_add_mul_rpow_le`,
  `Real.le_tsum_rpow_div_one_add_mul_rpow`, `Real.tsum_weighted_rpow_div_le`,
  `Real.le_tsum_weighted_rpow_div`: polynomial series bounds and harmonic shrinkage rate
  equivalences.

## References

* Akira Horiguchi, Li Ma, Botond T. Szabó, *Sampling depth trade-off in function estimation
  under a two-level design*, arXiv:2310.02968 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal InnerProductSpace

/-! ### 1. Weighted $\chi^2_1 - 1$ Gaussian quadratic tail inequalities -/

namespace ProbabilityTheory

/-- Sub-gamma upper tail bound for $\sum_i \gamma_i (Z_i^2 - 1) \ge t$ with independent standard
Gaussian random variables $Z_i \sim \mathcal{N}(0, 1)$ and non-negative weights $\gamma_i \ge 0$
having $\|\gamma\|_\infty > 0$. -/
theorem iIndepFun.measureReal_sum_mul_gaussianReal_sq_sub_one_ge_le {Ω ι : Type*}
    [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} {Z : ι → Ω → ℝ} (hind : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P) {γ : ι → ℝ} (hγ : ∀ i, 0 ≤ γ i)
    {t : ℝ} (ht : 0 < t) (hnorm : 0 < ‖γ‖) :
    P.real {ω | ∑ i, γ i * (Z i ω ^ 2 - 1) ≥ t} ≤
      Real.exp (-t ^ 2 / (4 * (∑ i, γ i ^ 2 + t * ‖γ‖))) := by
  have hprob : IsProbabilityMeasure P := hind.isProbabilityMeasure
  let S : ℝ := ∑ i, γ i ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ sq_nonneg (γ i)
  let den : ℝ := 4 * (S + t * ‖γ‖)
  have hden : 0 < den := by positivity
  let u : ℝ := t ^ 2 / den
  have hu0 : 0 ≤ u := div_nonneg (sq_nonneg t) hden.le
  have hu_pos : 0 < u := div_pos (sq_pos_of_pos ht) hden
  have hlin_lt : 2 * ‖γ‖ * u < t := by
    have hsub_pos : 0 < t - 2 * ‖γ‖ * u := by
      have hid : t - 2 * ‖γ‖ * u = t * (4 * S + 2 * t * ‖γ‖) / den := by
        dsimp [u, den]
        field_simp [hden.ne']
        ring
      rw [hid]
      positivity
    linarith
  have hthresh : 2 * √(S * u) + 2 * ‖γ‖ * u < t := by
    have hdiff_sq : (t - 2 * ‖γ‖ * u) ^ 2 - (2 * √(S * u)) ^ 2 = 4 * ‖γ‖ ^ 2 * u ^ 2 := by
      rw [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, Real.sq_sqrt (mul_nonneg hS hu0)]
      have hden_u : den * u = t ^ 2 := mul_div_cancel₀ _ hden.ne'
      have hden_exp : den * u = 4 * S * u + 4 * t * ‖γ‖ * u := by
        dsimp [den]
        ring
      nlinarith
    have hsq_lt : (2 * √(S * u)) ^ 2 < (t - 2 * ‖γ‖ * u) ^ 2 := by
      have hpos_rhs : 0 < 4 * ‖γ‖ ^ 2 * u ^ 2 := by positivity
      linarith
    have hsqrt_lt : 2 * √(S * u) < t - 2 * ‖γ‖ * u := by
      nlinarith [Real.sqrt_nonneg (S * u)]
    linarith
  have hind_sq : iIndepFun (fun (i : ι) (ω : Ω) ↦ Z i ω ^ 2) P := by
    simpa [Function.comp_def] using hind.comp (fun (_ : ι) (x : ℝ) ↦ x ^ 2) (fun _ ↦ by fun_prop)
  have hchi : ∀ i : ι,
      HasLaw (fun ω ↦ Z i ω ^ 2) (TauCeti.Probability.chiSquaredMeasure 1) P := fun i ↦ by
    have hsq : HasLaw (fun x : ℝ ↦ x ^ 2) (TauCeti.Probability.chiSquaredMeasure 1)
        (gaussianReal 0 1) := ⟨by fun_prop, TauCeti.Probability.gaussianReal_map_sq⟩
    simpa [Function.comp_def] using hsq.comp (hZ i)
  have htail := PaperLib.ProbabilityTheory.iIndepFun.measureReal_sum_mul_chiSquared_one_gt_le
    hind_sq hchi hγ hu0
  have hsub : {ω | ∑ i, γ i * (Z i ω ^ 2 - 1) ≥ t} ⊆
      {ω | ∑ i, γ i * Z i ω ^ 2 > ∑ i, γ i + 2 * √(S * u) + 2 * ‖γ‖ * u} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hsum : ∑ i, γ i * (Z i ω ^ 2 - 1) = ∑ i, γ i * Z i ω ^ 2 - ∑ i, γ i := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
    linarith
  refine (measureReal_mono hsub).trans ?_
  have hexp_eq : -u = -t ^ 2 / (4 * (∑ i, γ i ^ 2 + t * ‖γ‖)) := by
    dsimp [u, den, S]
    ring
  simpa only [S, hexp_eq] using htail

/-- Sub-gamma upper tail bound for $\sum_i \gamma_i (Z_i^2 - 1) > t$ with independent standard
Gaussian random variables $Z_i \sim \mathcal{N}(0, 1)$ and non-negative weights $\gamma_i \ge 0$
having $\|\gamma\|_\infty > 0$. -/
theorem iIndepFun.measureReal_sum_mul_gaussianReal_sq_sub_one_gt_le {Ω ι : Type*}
    [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} {Z : ι → Ω → ℝ} (hind : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P) {γ : ι → ℝ} (hγ : ∀ i, 0 ≤ γ i)
    {t : ℝ} (ht : 0 < t) (hnorm : 0 < ‖γ‖) :
    P.real {ω | ∑ i, γ i * (Z i ω ^ 2 - 1) > t} ≤
      Real.exp (-t ^ 2 / (4 * (∑ i, γ i ^ 2 + t * ‖γ‖))) := by
  have hprob : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hsub : {ω | ∑ i, γ i * (Z i ω ^ 2 - 1) > t} ⊆
      {ω | ∑ i, γ i * (Z i ω ^ 2 - 1) ≥ t} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, ge_iff_le] at hω ⊢
    exact le_of_lt hω
  exact (measureReal_mono hsub).trans
    (hind.measureReal_sum_mul_gaussianReal_sq_sub_one_ge_le hZ hγ ht hnorm)

end ProbabilityTheory

/-! ### 2. Sobolev ellipsoids on real Hilbert spaces -/

namespace HilbertBasis

section SobolevEllipsoid

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Sobolev ellipsoid of smoothness $\alpha$ and radius $R$ with respect to a Hilbert basis
$\psi : \mathbb{N} \to E$:
$$\Theta(\alpha, R) = \left\{g \in E : \sum_{k=0}^{\infty} \langle \psi_k, g\rangle^2
  (k + 1)^{2\alpha} \le R^2\right\}.$$ -/
def sobolevEllipsoid (ψ : HilbertBasis ℕ ℝ E) (α R : ℝ) : Set E :=
  {g : E | Summable (fun k : ℕ ↦ ⟪ψ k, g⟫_ℝ ^ 2 * ((k + 1 : ℝ) ^ (2 * α))) ∧
    (∑' k : ℕ, ⟪ψ k, g⟫_ℝ ^ 2 * ((k + 1 : ℝ) ^ (2 * α))) ≤ R ^ 2}

/-- Definitional unfolding of `HilbertBasis.sobolevEllipsoid`. -/
theorem sobolevEllipsoid_def (ψ : HilbertBasis ℕ ℝ E) (α R : ℝ) :
    ψ.sobolevEllipsoid α R =
      {g : E | Summable (fun k : ℕ ↦ ⟪ψ k, g⟫_ℝ ^ 2 * ((k + 1 : ℝ) ^ (2 * α))) ∧
        (∑' k : ℕ, ⟪ψ k, g⟫_ℝ ^ 2 * ((k + 1 : ℝ) ^ (2 * α))) ≤ R ^ 2} := by
  rfl

/-- Membership characterization for `HilbertBasis.sobolevEllipsoid`. -/
@[simp, grind =]
theorem mem_sobolevEllipsoid_iff (ψ : HilbertBasis ℕ ℝ E) (α R : ℝ) (g : E) :
    g ∈ ψ.sobolevEllipsoid α R ↔
      Summable (fun k : ℕ ↦ ⟪ψ k, g⟫_ℝ ^ 2 * ((k + 1 : ℝ) ^ (2 * α))) ∧
        (∑' k : ℕ, ⟪ψ k, g⟫_ℝ ^ 2 * ((k + 1 : ℝ) ^ (2 * α))) ≤ R ^ 2 := by
  rfl

/-- The origin belongs to every Sobolev ellipsoid `ψ.sobolevEllipsoid α R`. -/
theorem zero_mem_sobolevEllipsoid (ψ : HilbertBasis ℕ ℝ E) (α R : ℝ) :
    (0 : E) ∈ ψ.sobolevEllipsoid α R := by
  simp only [mem_sobolevEllipsoid_iff, inner_zero_right, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_mul, summable_zero, tsum_zero, sq_nonneg, and_self]

/-- Monotonicity of `HilbertBasis.sobolevEllipsoid` in the radius parameter for `0 ≤ R₁ ≤ R₂`. -/
theorem sobolevEllipsoid_mono_radius (ψ : HilbertBasis ℕ ℝ E) (α : ℝ) {R₁ R₂ : ℝ}
    (hR₁ : 0 ≤ R₁) (hR : R₁ ≤ R₂) :
    ψ.sobolevEllipsoid α R₁ ⊆ ψ.sobolevEllipsoid α R₂ := by
  intro g hg
  rw [mem_sobolevEllipsoid_iff] at hg ⊢
  exact ⟨hg.1, hg.2.trans (by gcongr)⟩

/-- A single scaled basis element `c • ψ k` lies in `ψ.sobolevEllipsoid α R` whenever
`c ^ 2 * (k + 1) ^ (2 * α) ≤ R ^ 2`. -/
theorem single_smul_mem_sobolevEllipsoid (ψ : HilbertBasis ℕ ℝ E) (k : ℕ) {c R α : ℝ}
    (h : c ^ 2 * ((k + 1 : ℝ) ^ (2 * α)) ≤ R ^ 2) :
    (c • ψ k) ∈ ψ.sobolevEllipsoid α R := by
  rw [mem_sobolevEllipsoid_iff]
  have hterm : (fun j : ℕ ↦ ⟪ψ j, c • ψ k⟫_ℝ ^ 2 * ((j + 1 : ℝ) ^ (2 * α))) =
      fun j : ℕ ↦ if j = k then c ^ 2 * ((k + 1 : ℝ) ^ (2 * α)) else 0 := by
    ext j
    rw [real_inner_smul_right, orthonormal_iff_ite.mp ψ.orthonormal j k]
    split_ifs with hjk
    · subst hjk; simp
    · simp
  rw [hterm]
  exact ⟨(hasSum_ite_eq k _).summable, (tsum_ite_eq k _).le.trans h⟩

/-- Any finite linear combination `∑ k ∈ s, c k • ψ k` with
`∑ k ∈ s, c k ^ 2 * (k + 1) ^ (2 * α) ≤ R ^ 2` lies in `ψ.sobolevEllipsoid α R`. -/
theorem finset_sum_smul_mem_sobolevEllipsoid (ψ : HilbertBasis ℕ ℝ E) (s : Finset ℕ)
    (c : ℕ → ℝ) {R α : ℝ} (h : (∑ k ∈ s, c k ^ 2 * ((k + 1 : ℝ) ^ (2 * α))) ≤ R ^ 2) :
    (∑ k ∈ s, c k • ψ k) ∈ ψ.sobolevEllipsoid α R := by
  rw [mem_sobolevEllipsoid_iff]
  have hterm : (fun j : ℕ ↦ ⟪ψ j, ∑ k ∈ s, c k • ψ k⟫_ℝ ^ 2 * ((j + 1 : ℝ) ^ (2 * α))) =
      fun j : ℕ ↦ if j ∈ s then c j ^ 2 * ((j + 1 : ℝ) ^ (2 * α)) else 0 := by
    ext j
    rw [inner_sum]
    have hinner : (∑ k ∈ s, ⟪ψ j, c k • ψ k⟫_ℝ) = if j ∈ s then c j else 0 := by
      calc (∑ k ∈ s, ⟪ψ j, c k • ψ k⟫_ℝ)
          = ∑ k ∈ s, (if j = k then c k else 0) := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [real_inner_smul_right, orthonormal_iff_ite.mp ψ.orthonormal j k]
              split_ifs <;> simp
        _ = if j ∈ s then c j else 0 := Finset.sum_ite_eq s j c
    rw [hinner]
    split_ifs <;> simp
  rw [hterm]
  refine ⟨summable_of_ne_finset_zero (s := s) fun j hj ↦
    ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hj, ?_⟩
  rw [tsum_eq_sum (s := s) fun j hj ↦ ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hj]
  calc (∑ j ∈ s, if j ∈ s then c j ^ 2 * ((j + 1 : ℝ) ^ (2 * α)) else 0)
      = ∑ j ∈ s, c j ^ 2 * ((j + 1 : ℝ) ^ (2 * α)) :=
          Finset.sum_congr rfl fun j hj ↦ ite_eq_left_iff.mpr fun hmem ↦ absurd hj hmem
    _ ≤ R ^ 2 := h

/-- Sobolev ellipsoid tail truncation inequality: for `0 ≤ α` and `g ∈ ψ.sobolevEllipsoid α R`,
the squared coefficients beyond index `K` are summable and bounded by
`(K + 1) ^ (-2 * α) * R ^ 2`. -/
theorem tsum_sq_inner_drop_le_of_mem_sobolevEllipsoid (ψ : HilbertBasis ℕ ℝ E) {α R : ℝ}
    (hα : 0 ≤ α) {g : E} (hg : g ∈ ψ.sobolevEllipsoid α R) (K : ℕ) :
    Summable (fun k : ℕ ↦ ⟪ψ (k + K), g⟫_ℝ ^ 2) ∧
      (∑' k : ℕ, ⟪ψ (k + K), g⟫_ℝ ^ 2) ≤ ((K + 1 : ℝ) ^ (-2 * α)) * R ^ 2 := by
  rw [mem_sobolevEllipsoid_iff] at hg
  have hshift : Summable (fun k : ℕ ↦ ⟪ψ (k + K), g⟫_ℝ ^ 2 * ((k + K + 1 : ℝ) ^ (2 * α))) := by
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using (summable_nat_add_iff K).mpr hg.1
  have hK_pos : (0 : ℝ) < (K + 1 : ℝ) ^ (2 * α) := by positivity
  have hK_inv : ((K + 1 : ℝ) ^ (2 * α))⁻¹ = (K + 1 : ℝ) ^ (-2 * α) := by
    rw [← Real.rpow_neg (by positivity), neg_mul]
  have hpt : ∀ k : ℕ, ⟪ψ (k + K), g⟫_ℝ ^ 2 ≤
      ((K + 1 : ℝ) ^ (-2 * α)) * (⟪ψ (k + K), g⟫_ℝ ^ 2 * ((k + K + 1 : ℝ) ^ (2 * α))) := by
    intro k
    have hpow_le : (K + 1 : ℝ) ^ (2 * α) ≤ (k + K + 1 : ℝ) ^ (2 * α) := by
      refine Real.rpow_le_rpow (by positivity) ?_ (by linarith)
      exact_mod_cast (by omega : K + 1 ≤ k + K + 1)
    have hmul : ⟪ψ (k + K), g⟫_ℝ ^ 2 * ((K + 1 : ℝ) ^ (2 * α)) ≤
        ⟪ψ (k + K), g⟫_ℝ ^ 2 * ((k + K + 1 : ℝ) ^ (2 * α)) :=
      mul_le_mul_of_nonneg_left hpow_le (sq_nonneg _)
    rw [← hK_inv]
    calc ⟪ψ (k + K), g⟫_ℝ ^ 2
        = ((K + 1 : ℝ) ^ (2 * α))⁻¹ * (⟪ψ (k + K), g⟫_ℝ ^ 2 * ((K + 1 : ℝ) ^ (2 * α))) := by
            field_simp [hK_pos.ne']
      _ ≤ ((K + 1 : ℝ) ^ (2 * α))⁻¹ *
            (⟪ψ (k + K), g⟫_ℝ ^ 2 * ((k + K + 1 : ℝ) ^ (2 * α))) :=
            mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hK_pos.le)
  have hsum_drop : Summable (fun k : ℕ ↦ ⟪ψ (k + K), g⟫_ℝ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hpt (hshift.mul_left _)
  refine ⟨hsum_drop, ?_⟩
  have htsum_drop :
      (∑' k : ℕ, ⟪ψ (k + K), g⟫_ℝ ^ 2 * ((k + K + 1 : ℝ) ^ (2 * α))) ≤ R ^ 2 := by
    have hsplit := hg.1.sum_add_tsum_nat_add K
    have hhead : 0 ≤ ∑ j ∈ Finset.range K, ⟪ψ j, g⟫_ℝ ^ 2 * ((j + 1 : ℝ) ^ (2 * α)) :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (sq_nonneg _) (by positivity)
    have htail_le : (∑' k : ℕ, ⟪ψ (k + K), g⟫_ℝ ^ 2 * ((k + K + 1 : ℝ) ^ (2 * α))) ≤
        ∑' j : ℕ, ⟪ψ j, g⟫_ℝ ^ 2 * ((j + 1 : ℝ) ^ (2 * α)) := by
      have hcast : (fun k : ℕ ↦ ⟪ψ (k + K), g⟫_ℝ ^ 2 * ((k + K + 1 : ℝ) ^ (2 * α))) =
          fun k : ℕ ↦ ⟪ψ (k + K), g⟫_ℝ ^ 2 * (((k + K : ℕ) + 1 : ℝ) ^ (2 * α)) := by
        ext k; simp only [Nat.cast_add, add_assoc]
      rw [hcast]
      linarith
    exact htail_le.trans hg.2
  calc (∑' k : ℕ, ⟪ψ (k + K), g⟫_ℝ ^ 2)
      ≤ ∑' k : ℕ, ((K + 1 : ℝ) ^ (-2 * α)) *
          (⟪ψ (k + K), g⟫_ℝ ^ 2 * ((k + K + 1 : ℝ) ^ (2 * α))) :=
          hsum_drop.tsum_le_tsum hpt (hshift.mul_left _)
    _ = ((K + 1 : ℝ) ^ (-2 * α)) *
          (∑' k : ℕ, ⟪ψ (k + K), g⟫_ℝ ^ 2 * ((k + K + 1 : ℝ) ^ (2 * α))) :=
          tsum_mul_left
    _ ≤ ((K + 1 : ℝ) ^ (-2 * α)) * R ^ 2 :=
          mul_le_mul_of_nonneg_left htsum_drop (by positivity)

end SobolevEllipsoid

end HilbertBasis

/-! ### 3. Polynomial eigenvalue decay predicates and series bounds -/

namespace Real

/-- Summability of `(k + 1) ^ (-p)` over `k : ℕ` for any exponent `p > 1`. -/
theorem summable_nat_add_one_rpow_neg {p : ℝ} (hp : 1 < p) :
    Summable (fun k : ℕ ↦ ((k + 1 : ℝ) ^ (-p))) := by
  have h : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-p)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h

end Real

namespace ProbabilityTheory

/-- Two-sided polynomial decay of order `-1 - 2 * α` for a non-negative sequence `lam : ℕ → ℝ≥0`:
`0 < c₁ ≤ c₂` and `c₁ * (k + 1) ^ (-1 - 2 * α) ≤ lam k ≤ c₂ * (k + 1) ^ (-1 - 2 * α)` for all
`k : ℕ`. -/
def IsPolyDecay (lam : ℕ → ℝ≥0) (α c₁ c₂ : ℝ) : Prop :=
  0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ k : ℕ,
    c₁ * ((k + 1 : ℝ) ^ (-1 - 2 * α)) ≤ (lam k : ℝ) ∧
      (lam k : ℝ) ≤ c₂ * ((k + 1 : ℝ) ^ (-1 - 2 * α))

/-- Definitional unfolding of `ProbabilityTheory.IsPolyDecay`. -/
theorem isPolyDecay_def (lam : ℕ → ℝ≥0) (α c₁ c₂ : ℝ) :
    IsPolyDecay lam α c₁ c₂ =
      (0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ k : ℕ,
        c₁ * ((k + 1 : ℝ) ^ (-1 - 2 * α)) ≤ (lam k : ℝ) ∧
          (lam k : ℝ) ≤ c₂ * ((k + 1 : ℝ) ^ (-1 - 2 * α))) := by
  rfl

/-- Characterization of `ProbabilityTheory.IsPolyDecay`. -/
@[simp, grind =]
theorem isPolyDecay_iff (lam : ℕ → ℝ≥0) (α c₁ c₂ : ℝ) :
    IsPolyDecay lam α c₁ c₂ ↔
      0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ k : ℕ,
        c₁ * ((k + 1 : ℝ) ^ (-1 - 2 * α)) ≤ (lam k : ℝ) ∧
          (lam k : ℝ) ≤ c₂ * ((k + 1 : ℝ) ^ (-1 - 2 * α)) := by
  rfl

/-- Every coordinate of a sequence satisfying `ProbabilityTheory.IsPolyDecay` is strictly
positive. -/
theorem IsPolyDecay.pos {lam : ℕ → ℝ≥0} {α c₁ c₂ : ℝ} (h : IsPolyDecay lam α c₁ c₂)
    (k : ℕ) : 0 < lam k := by
  rw [← NNReal.coe_pos]
  exact lt_of_lt_of_le (mul_pos h.1 (by positivity)) (h.2.2 k).1

/-- Any sequence satisfying `ProbabilityTheory.IsPolyDecay` with exponent `α > 0` is summable. -/
theorem IsPolyDecay.summable {lam : ℕ → ℝ≥0} {α c₁ c₂ : ℝ} (h : IsPolyDecay lam α c₁ c₂)
    (hα : 0 < α) : Summable lam := by
  rw [← NNReal.summable_coe]
  have hsum : Summable (fun k : ℕ ↦ c₂ * ((k + 1 : ℝ) ^ (-1 - 2 * α))) := by
    have hp : Summable (fun k : ℕ ↦ ((k + 1 : ℝ) ^ (-(1 + 2 * α)))) :=
      Real.summable_nat_add_one_rpow_neg (by linarith)
    simpa only [show -(1 + 2 * α) = -1 - 2 * α by ring] using hp.mul_left c₂
  exact Summable.of_nonneg_of_le (fun k ↦ (lam k).coe_nonneg) (fun k ↦ (h.2.2 k).2) hsum

/-- Canonical polynomial-decay sequence `k ↦ (k + 1) ^ (-1 - 2 * α)` in `ℝ≥0`. -/
def stdPolyDecay (α : ℝ) (k : ℕ) : ℝ≥0 :=
  ⟨(k + 1 : ℝ) ^ (-1 - 2 * α), by positivity⟩

/-- Definitional unfolding of `ProbabilityTheory.stdPolyDecay`. -/
theorem stdPolyDecay_def (α : ℝ) (k : ℕ) :
    stdPolyDecay α k = ⟨(k + 1 : ℝ) ^ (-1 - 2 * α), by positivity⟩ := by
  rfl

/-- Coercion of `ProbabilityTheory.stdPolyDecay` to `ℝ`. -/
@[simp, grind =]
theorem coe_stdPolyDecay (α : ℝ) (k : ℕ) :
    (stdPolyDecay α k : ℝ) = (k + 1 : ℝ) ^ (-1 - 2 * α) := by
  rfl

/-- `ProbabilityTheory.stdPolyDecay α` satisfies `ProbabilityTheory.IsPolyDecay` with constants
`c₁ = 1` and `c₂ = 1`. -/
theorem isPolyDecay_stdPolyDecay (α : ℝ) : IsPolyDecay (stdPolyDecay α) α 1 1 := by
  simp only [isPolyDecay_iff, zero_lt_one, le_refl, coe_stdPolyDecay, one_mul, and_self,
    implies_true]

end ProbabilityTheory

/-! ### 4. Polynomial series and harmonic minimax rate bounds -/

namespace Real

/-- Right-endpoint Riemann integral bound for non-increasing real power functions: if `0 ≤ x₀`,
`r ≤ 0`, and `x ↦ x ^ r` is interval integrable on each `[x₀ + k, x₀ + k + 1]`, then
`∑ k ∈ Finset.range N, (x₀ + k + 1) ^ r ≤ ∫ x in x₀..(x₀ + N), x ^ r`. -/
private lemma sum_range_rpow_le_integral {x₀ r : ℝ} (hx₀ : 0 ≤ x₀) (hr0 : r ≤ 0)
    (hint : ∀ k : ℕ,
      IntervalIntegrable (fun x : ℝ ↦ x ^ r) volume (x₀ + k) (x₀ + (k + 1 : ℕ)))
    (hpos : ∀ k : ℕ, ∀ x ∈ Ioo (x₀ + k) (x₀ + (k + 1 : ℕ)), 0 < x) :
    ∀ N : ℕ, (∑ k ∈ Finset.range N, (x₀ + (k + 1 : ℕ)) ^ r) ≤ ∫ x in x₀..(x₀ + N), x ^ r
  | 0 => by simp
  | N + 1 => by
    rw [Finset.sum_range_succ]
    have hstep : (x₀ + (N + 1 : ℕ)) ^ r ≤
        ∫ x in (x₀ + N)..(x₀ + (N + 1 : ℕ)), x ^ r := by
      have hle : x₀ + (N : ℝ) ≤ x₀ + (N + 1 : ℕ) := by push_cast; linarith
      have hconst : (x₀ + (N + 1 : ℕ)) ^ r =
          ∫ _ in (x₀ + N)..(x₀ + (N + 1 : ℕ)), (x₀ + (N + 1 : ℕ)) ^ r := by
        simp [sub_eq_add_neg]; ring
      rw [hconst]
      refine intervalIntegral.integral_mono_on_of_le_Ioo hle intervalIntegrable_const (hint N)
        fun x hx ↦ ?_
      exact Real.rpow_le_rpow_of_nonpos (hpos N x hx) hx.2.le hr0
    have hint_prefix : IntervalIntegrable (fun x : ℝ ↦ x ^ r) volume x₀ (x₀ + N) := by
      clear hstep
      induction N with
      | zero => simp
      | succ m ihm => exact IntervalIntegrable.trans ihm (hint m)
    have hadj : (∫ x in x₀..(x₀ + N), x ^ r) +
        (∫ x in (x₀ + N)..(x₀ + (N + 1 : ℕ)), x ^ r) =
        ∫ x in x₀..(x₀ + (N + 1 : ℕ)), x ^ r :=
      intervalIntegral.integral_add_adjacent_intervals hint_prefix (hint N)
    linarith [sum_range_rpow_le_integral hx₀ hr0 hint hpos N]

/-- Left-endpoint Riemann integral bound for non-increasing real power functions on `[1, ∞)`:
if `1 ≤ x₀` and `r ≤ 0`, then
`∫ x in x₀..(x₀ + N), x ^ r ≤ ∑ k ∈ Finset.range N, (x₀ + k) ^ r`. -/
private lemma integral_le_sum_range_rpow {x₀ r : ℝ} (hx₀ : 1 ≤ x₀) (hr0 : r ≤ 0) :
    ∀ N : ℕ, ∫ x in x₀..(x₀ + N), x ^ r ≤ ∑ k ∈ Finset.range N, (x₀ + k) ^ r
  | 0 => by simp
  | N + 1 => by
    rw [Finset.sum_range_succ]
    have hint_k : ∀ k : ℕ,
        IntervalIntegrable (fun x : ℝ ↦ x ^ r) volume (x₀ + k) (x₀ + (k + 1 : ℕ)) := by
      intro k
      refine intervalIntegral.intervalIntegrable_rpow (Or.inr fun h0 ↦ ?_)
      rw [uIcc_of_le (by push_cast; linarith)] at h0
      linarith [h0.1]
    have hstep : (∫ x in (x₀ + N)..(x₀ + (N + 1 : ℕ)), x ^ r) ≤ (x₀ + N) ^ r := by
      have hle : x₀ + (N : ℝ) ≤ x₀ + (N + 1 : ℕ) := by push_cast; linarith
      have hconst : (x₀ + (N : ℝ)) ^ r =
          ∫ _ in (x₀ + N)..(x₀ + (N + 1 : ℕ)), (x₀ + (N : ℝ)) ^ r := by
        simp [sub_eq_add_neg]; ring
      rw [hconst]
      refine intervalIntegral.integral_mono_on hle (hint_k N) intervalIntegrable_const
        fun x hx ↦ ?_
      exact Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) hx.1 hr0
    have hint_prefix : IntervalIntegrable (fun x : ℝ ↦ x ^ r) volume x₀ (x₀ + N) := by
      clear hstep
      induction N with
      | zero => simp
      | succ m ihm => exact IntervalIntegrable.trans ihm (hint_k m)
    have hadj : (∫ x in x₀..(x₀ + N), x ^ r) +
        (∫ x in (x₀ + N)..(x₀ + (N + 1 : ℕ)), x ^ r) =
        ∫ x in x₀..(x₀ + (N + 1 : ℕ)), x ^ r :=
      intervalIntegral.integral_add_adjacent_intervals hint_prefix (hint_k N)
    linarith [integral_le_sum_range_rpow hx₀ hr0 N]

/-- Tail bound for `(k + K + 1) ^ (-p)` when `1 < p` and `1 ≤ K`:
`∑' k : ℕ, (k + K + 1) ^ (-p) ≤ (p - 1)⁻¹ * K ^ (1 - p)`. -/
theorem tsum_nat_add_rpow_neg_le_of_pos {p : ℝ} (hp : 1 < p) {K : ℕ} (hK : 1 ≤ K) :
    (∑' k : ℕ, ((k + K + 1 : ℝ) ^ (-p))) ≤ (p - 1)⁻¹ * (K : ℝ) ^ (1 - p) := by
  have hsum : Summable (fun k : ℕ ↦ ((k + K + 1 : ℝ) ^ (-p))) := by
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using
      (summable_nat_add_iff K).mpr (summable_nat_add_one_rpow_neg hp)
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hK_one : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr hK
  refine hsum.tsum_le_of_sum_range_le fun N ↦ ?_
  have hint : ∀ k : ℕ,
      IntervalIntegrable (fun x : ℝ ↦ x ^ (-p)) volume ((K : ℝ) + k) ((K : ℝ) + (k + 1 : ℕ)) :=
    fun k ↦ intervalIntegral.intervalIntegrable_rpow (Or.inr fun h0 ↦ by
      rw [uIcc_of_le (by push_cast; linarith)] at h0
      linarith [h0.1])
  have hpos : ∀ k : ℕ, ∀ x ∈ Ioo ((K : ℝ) + k) ((K : ℝ) + (k + 1 : ℕ)), 0 < x :=
    fun k x hx ↦ by linarith [hx.1]
  have hriem := sum_range_rpow_le_integral hK_pos.le (by linarith) hint hpos N
  have hrw_sum : (∑ k ∈ Finset.range N, ((k + K + 1 : ℝ) ^ (-p))) =
      ∑ k ∈ Finset.range N, ((K : ℝ) + (k + 1 : ℕ)) ^ (-p) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1; push_cast; ring
  have hint_eval : ∫ x in (K : ℝ)..((K : ℝ) + N), x ^ (-p) =
      (((K : ℝ) + N) ^ (-p + 1) - (K : ℝ) ^ (-p + 1)) / (-p + 1) := by
    refine integral_rpow (Or.inr ⟨by linarith, fun h0 ↦ ?_⟩)
    rw [uIcc_of_le (by linarith)] at h0
    linarith [h0.1]
  rw [hrw_sum]
  refine hriem.trans ?_
  rw [hint_eval, show (-p + 1 : ℝ) = 1 - p by ring]
  have hp1 : 0 < p - 1 := by linarith
  have hnonneg : 0 ≤ ((K : ℝ) + N) ^ (1 - p) := by positivity
  calc (((K : ℝ) + N) ^ (1 - p) - (K : ℝ) ^ (1 - p)) / (1 - p)
      = ((K : ℝ) ^ (1 - p) - ((K : ℝ) + N) ^ (1 - p)) / (p - 1) := by
          field_simp [sub_ne_zero.mpr hp.ne'.symm]; ring
    _ ≤ ((K : ℝ) ^ (1 - p) - 0) / (p - 1) :=
          div_le_div_of_nonneg_right (sub_le_sub_left hnonneg _) hp1.le
    _ = (p - 1)⁻¹ * (K : ℝ) ^ (1 - p) := by ring

/-- Tail bound for `(k + K + 1) ^ (-p)` for all `K : ℕ` and `1 < p`:
`∑' k : ℕ, (k + K + 1) ^ (-p) ≤ (1 + (p - 1)⁻¹) * (K + 1) ^ (1 - p)`. -/
theorem tsum_nat_add_rpow_neg_le {p : ℝ} (hp : 1 < p) (K : ℕ) :
    (∑' k : ℕ, ((k + K + 1 : ℝ) ^ (-p))) ≤ (1 + (p - 1)⁻¹) * ((K + 1 : ℝ) ^ (1 - p)) := by
  have hsum : Summable (fun k : ℕ ↦ ((k + K + 1 : ℝ) ^ (-p))) := by
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using
      (summable_nat_add_iff K).mpr (summable_nat_add_one_rpow_neg hp)
  rw [hsum.tsum_eq_zero_add]
  have hzero : ((0 + K + 1 : ℝ) ^ (-p)) ≤ (K + 1 : ℝ) ^ (1 - p) := by
    rw [zero_add]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ K + 1) (by linarith)
  have htail : (∑' k : ℕ, (((k + 1 : ℕ) + K + 1 : ℝ) ^ (-p))) ≤
      (p - 1)⁻¹ * ((K + 1 : ℝ) ^ (1 - p)) := by
    have h := tsum_nat_add_rpow_neg_le_of_pos hp (K := K + 1) (by omega)
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc, add_left_comm] using h
  linarith

/-- Lower tail bound for `(k + K + 1) ^ (-p)` for all `K : ℕ` and `1 < p`:
`(p - 1)⁻¹ * (K + 1) ^ (1 - p) ≤ ∑' k : ℕ, (k + K + 1) ^ (-p)`. -/
theorem le_tsum_nat_add_rpow_neg {p : ℝ} (hp : 1 < p) (K : ℕ) :
    (p - 1)⁻¹ * ((K + 1 : ℝ) ^ (1 - p)) ≤ (∑' k : ℕ, ((k + K + 1 : ℝ) ^ (-p))) := by
  have hsum : Summable (fun k : ℕ ↦ ((k + K + 1 : ℝ) ^ (-p))) := by
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using
      (summable_nat_add_iff K).mpr (summable_nat_add_one_rpow_neg hp)
  have hx₀ : (1 : ℝ) ≤ (K + 1 : ℝ) := by linarith
  have hpart : ∀ N : ℕ,
      (p - 1)⁻¹ * ((K + 1 : ℝ) ^ (1 - p) - ((K + 1 : ℝ) + N) ^ (1 - p)) ≤
        ∑' k : ℕ, ((k + K + 1 : ℝ) ^ (-p)) := by
    intro N
    have hint_eval : ∫ x in (K + 1 : ℝ)..((K + 1 : ℝ) + N), x ^ (-p) =
        (((K + 1 : ℝ) + N) ^ (-p + 1) - (K + 1 : ℝ) ^ (-p + 1)) / (-p + 1) := by
      refine integral_rpow (Or.inr ⟨by linarith, fun h0 ↦ ?_⟩)
      rw [uIcc_of_le (by linarith)] at h0
      linarith [h0.1]
    have hp1 : 0 < p - 1 := by linarith
    have heq_lhs : (p - 1)⁻¹ * ((K + 1 : ℝ) ^ (1 - p) - ((K + 1 : ℝ) + N) ^ (1 - p)) =
        ∫ x in (K + 1 : ℝ)..((K + 1 : ℝ) + N), x ^ (-p) := by
      rw [hint_eval, show (-p + 1 : ℝ) = 1 - p by ring]
      field_simp [sub_ne_zero.mpr hp.ne'.symm]
      ring
    have hriem := integral_le_sum_range_rpow hx₀ (by linarith : -p ≤ 0) N
    have hrw_sum : (∑ k ∈ Finset.range N, ((K + 1 : ℝ) + k) ^ (-p)) =
        ∑ k ∈ Finset.range N, ((k + K + 1 : ℝ) ^ (-p)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1; ring
    have hle_tsum : (∑ k ∈ Finset.range N, ((k + K + 1 : ℝ) ^ (-p))) ≤
        ∑' k : ℕ, ((k + K + 1 : ℝ) ^ (-p)) :=
      hsum.sum_le_tsum (Finset.range N) fun k _ ↦ by positivity
    rw [heq_lhs]
    exact hriem.trans (hrw_sum ▸ hle_tsum)
  have htend : Filter.Tendsto
      (fun N : ℕ ↦ (p - 1)⁻¹ * ((K + 1 : ℝ) ^ (1 - p) - ((K + 1 : ℝ) + N) ^ (1 - p)))
      Filter.atTop (nhds ((p - 1)⁻¹ * ((K + 1 : ℝ) ^ (1 - p) - 0))) := by
    refine Filter.Tendsto.const_mul _ (Filter.Tendsto.const_sub _ ?_)
    have hadd : Filter.Tendsto (fun N : ℕ ↦ (K + 1 : ℝ) + N) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_left Filter.atTop (K + 1 : ℝ) tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, neg_sub] using
      (tendsto_rpow_neg_atTop (by linarith : 0 < p - 1)).comp hadd
  simpa only [sub_zero] using le_of_tendsto htend (Filter.Eventually.of_forall hpart)

/-- Partial sum bound for `(k + 1) ^ q` over `Finset.range K` for all `-1 < q` and `K : ℕ`:
`∑ k ∈ Finset.range K, (k + 1) ^ q ≤ (1 + (q + 1)⁻¹) * K ^ (q + 1)`. -/
theorem sum_range_nat_add_one_rpow_le {q : ℝ} (hq : -1 < q) (K : ℕ) :
    (∑ k ∈ Finset.range K, ((k + 1 : ℝ) ^ q)) ≤ (1 + (q + 1)⁻¹) * ((K : ℝ) ^ (q + 1)) := by
  have hq1 : 0 < q + 1 := by linarith
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp [Real.zero_rpow hq1.ne']
  rcases le_or_gt q 0 with hq0 | hq0
  · have hint : ∀ k : ℕ,
        IntervalIntegrable (fun x : ℝ ↦ x ^ q) volume ((0 : ℝ) + k) ((0 : ℝ) + (k + 1 : ℕ)) :=
      fun _ ↦ intervalIntegral.intervalIntegrable_rpow' hq
    have hpos : ∀ k : ℕ, ∀ x ∈ Ioo ((0 : ℝ) + k) ((0 : ℝ) + (k + 1 : ℕ)), 0 < x :=
      fun k x hx ↦ by linarith [hx.1, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have hriem := sum_range_rpow_le_integral le_rfl hq0 hint hpos K
    have hrw_sum : (∑ k ∈ Finset.range K, ((k + 1 : ℝ) ^ q)) =
        ∑ k ∈ Finset.range K, ((0 : ℝ) + (k + 1 : ℕ)) ^ q := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp
    have hint_eval : ∫ x in (0 : ℝ)..((0 : ℝ) + K), x ^ q =
        (((0 : ℝ) + K) ^ (q + 1) - (0 : ℝ) ^ (q + 1)) / (q + 1) :=
      integral_rpow (Or.inl hq)
    rw [hrw_sum]
    refine hriem.trans ?_
    rw [hint_eval, zero_add, Real.zero_rpow hq1.ne', sub_zero,
      show (K : ℝ) ^ (q + 1) / (q + 1) = (q + 1)⁻¹ * (K : ℝ) ^ (q + 1) by ring]
    have hpow_nn : 0 ≤ (K : ℝ) ^ (q + 1) := by positivity
    nlinarith
  · obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK.ne'
    rw [Finset.sum_range_succ]
    have hhead : (∑ k ∈ Finset.range M, ((k + 1 : ℝ) ^ q)) ≤
        (q + 1)⁻¹ * ((M + 1 : ℝ) ^ (q + 1)) := by
      have hint_k : ∀ k : ℕ,
          IntervalIntegrable (fun x : ℝ ↦ x ^ q) volume ((1 : ℝ) + k) ((1 : ℝ) + (k + 1 : ℕ)) :=
        fun _ ↦ intervalIntegral.intervalIntegrable_rpow (Or.inl hq0.le)
      have hmono : ∀ m : ℕ,
          (∑ k ∈ Finset.range m, ((k + 1 : ℝ) ^ q)) ≤ ∫ x in (1 : ℝ)..((1 : ℝ) + m), x ^ q := by
        intro m
        induction m with
        | zero => simp
        | succ n ihn =>
          rw [Finset.sum_range_succ]
          have hstep : ((n + 1 : ℝ) ^ q) ≤
              ∫ x in ((1 : ℝ) + n)..((1 : ℝ) + (n + 1 : ℕ)), x ^ q := by
            have hle : (1 : ℝ) + n ≤ (1 : ℝ) + (n + 1 : ℕ) := by push_cast; linarith
            have hconst : ((n + 1 : ℝ) ^ q) =
                ∫ _ in ((1 : ℝ) + n)..((1 : ℝ) + (n + 1 : ℕ)), ((n + 1 : ℝ) ^ q) := by
              simp [sub_eq_add_neg]; ring
            rw [hconst]
            refine intervalIntegral.integral_mono_on hle intervalIntegrable_const (hint_k n)
              fun x hx ↦ ?_
            exact Real.rpow_le_rpow (by positivity) (by linarith [hx.1]) hq0.le
          have hint_pref : IntervalIntegrable (fun x : ℝ ↦ x ^ q) volume 1 ((1 : ℝ) + n) := by
            clear hstep ihn
            induction n with
            | zero => simp
            | succ j ihj => exact IntervalIntegrable.trans ihj (hint_k j)
          have hadj := intervalIntegral.integral_add_adjacent_intervals hint_pref (hint_k n)
          linarith
      have hint_eval : ∫ x in (1 : ℝ)..((1 : ℝ) + M), x ^ q =
          (((1 : ℝ) + M) ^ (q + 1) - (1 : ℝ) ^ (q + 1)) / (q + 1) :=
        integral_rpow (Or.inl hq)
      refine (hmono M).trans ?_
      rw [hint_eval, show (1 : ℝ) + M = (M + 1 : ℝ) by ring, Real.one_rpow]
      calc (((M + 1 : ℝ) ^ (q + 1) - 1) / (q + 1))
          ≤ ((M + 1 : ℝ) ^ (q + 1) - 0) / (q + 1) :=
              div_le_div_of_nonneg_right (sub_le_sub_left zero_le_one _) hq1.le
        _ = (q + 1)⁻¹ * ((M + 1 : ℝ) ^ (q + 1)) := by ring
    have hlast : ((M + 1 : ℝ) ^ q) ≤ ((M + 1 : ℝ) ^ (q + 1)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ M + 1) (by linarith)
    simp only [Nat.cast_succ]
    linarith

/-- Harmonic minimax upper rate bound: for `0 < α`, there exists `c > 0` such that for all
`M ≥ 1`, `∑' k : ℕ, (k + 1) ^ (-1 - 2 * α) / (1 + M * (k + 1) ^ (-1 - 2 * α)) ≤
c * M ^ (-(2 * α) / (1 + 2 * α))`. -/
theorem tsum_rpow_div_one_add_mul_rpow_le {α : ℝ} (hα : 0 < α) :
    ∃ c > 0, ∀ {M : ℝ}, 1 ≤ M →
      (∑' k : ℕ, ((k + 1 : ℝ) ^ (-1 - 2 * α)) / (1 + M * ((k + 1 : ℝ) ^ (-1 - 2 * α)))) ≤
        c * M ^ (-(2 * α) / (1 + 2 * α)) := by
  refine ⟨2 + (2 * α)⁻¹, by positivity, fun {M} hM ↦ ?_⟩
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  let f : ℕ → ℝ := fun k ↦
    ((k + 1 : ℝ) ^ (-1 - 2 * α)) / (1 + M * ((k + 1 : ℝ) ^ (-1 - 2 * α)))
  have hf_le_rpow : ∀ k : ℕ, f k ≤ (k + 1 : ℝ) ^ (-1 - 2 * α) := fun k ↦ by
    have hden : 1 ≤ 1 + M * ((k + 1 : ℝ) ^ (-1 - 2 * α)) := by
      have : 0 ≤ M * ((k + 1 : ℝ) ^ (-1 - 2 * α)) := by positivity
      linarith
    exact div_le_self (by positivity) hden
  have hsum_rpow : Summable (fun k : ℕ ↦ ((k + 1 : ℝ) ^ (-1 - 2 * α))) := by
    simpa only [show -(1 + 2 * α) = -1 - 2 * α by ring] using
      summable_nat_add_one_rpow_neg (by linarith : 1 < 1 + 2 * α)
  have hsum_f : Summable f :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hf_le_rpow hsum_rpow
  let K : ℕ := Nat.floor (M ^ (1 / (1 + 2 * α)))
  rw [← hsum_f.sum_add_tsum_nat_add K]
  have hhead : (∑ k ∈ Finset.range K, f k) ≤ M ^ (-(2 * α) / (1 + 2 * α)) := by
    have hterm : ∀ k ∈ Finset.range K, f k ≤ M⁻¹ := fun k _ ↦ by
      have hrp : 0 < (k + 1 : ℝ) ^ (-1 - 2 * α) := by positivity
      have hden : M * ((k + 1 : ℝ) ^ (-1 - 2 * α)) ≤
          1 + M * ((k + 1 : ℝ) ^ (-1 - 2 * α)) := by linarith
      calc f k ≤ ((k + 1 : ℝ) ^ (-1 - 2 * α)) / (M * ((k + 1 : ℝ) ^ (-1 - 2 * α))) :=
              div_le_div_of_nonneg_left hrp.le (mul_pos hM_pos hrp) hden
        _ = M⁻¹ := by field_simp [hrp.ne', hM_pos.ne']
    have hK_le : (K : ℝ) ≤ M ^ (1 / (1 + 2 * α)) := Nat.floor_le (by positivity)
    calc (∑ k ∈ Finset.range K, f k)
        ≤ ∑ _k ∈ Finset.range K, M⁻¹ := Finset.sum_le_sum hterm
      _ = (K : ℝ) * M⁻¹ := by simp
      _ ≤ M ^ (1 / (1 + 2 * α)) * M⁻¹ := mul_le_mul_of_nonneg_right hK_le (by positivity)
      _ = M ^ (-(2 * α) / (1 + 2 * α)) := by
          rw [← Real.rpow_neg_one M, ← Real.rpow_add hM_pos]
          congr 1
          field_simp
          ring
  have htail : (∑' k : ℕ, f (k + K)) ≤ (1 + (2 * α)⁻¹) * M ^ (-(2 * α) / (1 + 2 * α)) := by
    have hsum_drop : Summable (fun k : ℕ ↦ f (k + K)) := (summable_nat_add_iff K).mpr hsum_f
    have hsum_rpow_drop : Summable (fun k : ℕ ↦ ((k + K + 1 : ℝ) ^ (-(1 + 2 * α)))) := by
      simpa only [Nat.cast_add, Nat.cast_one, add_assoc, show -(1 + 2 * α) = -1 - 2 * α by ring]
        using (summable_nat_add_iff K).mpr hsum_rpow
    have hle_drop : (∑' k : ℕ, f (k + K)) ≤
        ∑' k : ℕ, ((k + K + 1 : ℝ) ^ (-(1 + 2 * α))) := by
      refine hsum_drop.tsum_le_tsum (fun k ↦ ?_) hsum_rpow_drop
      simpa only [Nat.cast_add, Nat.cast_one, add_assoc, show -(1 + 2 * α) = -1 - 2 * α by ring]
        using hf_le_rpow (k + K)
    have htsum_tail := tsum_nat_add_rpow_neg_le (by linarith : 1 < 1 + 2 * α) K
    have hlt_K : M ^ (1 / (1 + 2 * α)) < (K : ℝ) + 1 := Nat.lt_floor_add_one _
    have hpow_le : ((K + 1 : ℝ) ^ (1 - (1 + 2 * α))) ≤ M ^ (-(2 * α) / (1 + 2 * α)) := by
      rw [show (1 - (1 + 2 * α) : ℝ) = -2 * α by ring]
      calc ((K + 1 : ℝ) ^ (-2 * α))
          ≤ (M ^ (1 / (1 + 2 * α))) ^ (-2 * α) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hlt_K.le (by linarith)
        _ = M ^ (-(2 * α) / (1 + 2 * α)) := by
            rw [← Real.rpow_mul hM_pos.le]
            congr 1
            ring
    refine hle_drop.trans (htsum_tail.trans ?_)
    rw [show (1 + 2 * α - 1 : ℝ) = 2 * α by ring]
    exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
  linarith

/-- Harmonic minimax lower rate bound: for `0 < α`, there exists `c > 0` such that for all
`M ≥ 1`, `c * M ^ (-(2 * α) / (1 + 2 * α)) ≤
∑' k : ℕ, (k + 1) ^ (-1 - 2 * α) / (1 + M * (k + 1) ^ (-1 - 2 * α))`. -/
theorem le_tsum_rpow_div_one_add_mul_rpow {α : ℝ} (hα : 0 < α) :
    ∃ c > 0, ∀ {M : ℝ}, 1 ≤ M →
      c * M ^ (-(2 * α) / (1 + 2 * α)) ≤
        (∑' k : ℕ, ((k + 1 : ℝ) ^ (-1 - 2 * α)) / (1 + M * ((k + 1 : ℝ) ^ (-1 - 2 * α)))) := by
  refine ⟨1 / 4, by norm_num, fun {M} hM ↦ ?_⟩
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  let f : ℕ → ℝ := fun k ↦
    ((k + 1 : ℝ) ^ (-1 - 2 * α)) / (1 + M * ((k + 1 : ℝ) ^ (-1 - 2 * α)))
  have hsum_rpow : Summable (fun k : ℕ ↦ ((k + 1 : ℝ) ^ (-1 - 2 * α))) := by
    simpa only [show -(1 + 2 * α) = -1 - 2 * α by ring] using
      summable_nat_add_one_rpow_neg (by linarith : 1 < 1 + 2 * α)
  have hsum_f : Summable f :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun k ↦ div_le_self (by positivity) (le_add_of_nonneg_right (by positivity))) hsum_rpow
  let K : ℕ := Nat.floor (M ^ (1 / (1 + 2 * α)))
  have hK_ge : 1 ≤ K :=
    Nat.le_floor (by exact_mod_cast Real.one_le_rpow hM (by positivity))
  have hK_le : (K : ℝ) ≤ M ^ (1 / (1 + 2 * α)) := Nat.floor_le (by positivity)
  have hlt_K : M ^ (1 / (1 + 2 * α)) < (K : ℝ) + 1 := Nat.lt_floor_add_one _
  have hterm : ∀ k ∈ Finset.range K, M⁻¹ / 2 ≤ f k := fun k hk ↦ by
    have hk_lt : (k + 1 : ℝ) ≤ K := by
      exact_mod_cast (Finset.mem_range.mp hk : k < K)
    have hx_ge : M⁻¹ ≤ (k + 1 : ℝ) ^ (-1 - 2 * α) := by
      have hpow : (M ^ (1 / (1 + 2 * α))) ^ (-1 - 2 * α) ≤ (k + 1 : ℝ) ^ (-1 - 2 * α) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (hk_lt.trans hK_le) (by linarith)
      have hM_eq : (M ^ (1 / (1 + 2 * α))) ^ (-1 - 2 * α) = M⁻¹ := by
        rw [← Real.rpow_mul hM_pos.le, ← Real.rpow_neg_one M]
        congr 1
        field_simp
        ring
      exact hM_eq ▸ hpow
    have hden_pos : 0 < 1 + M * ((k + 1 : ℝ) ^ (-1 - 2 * α)) := by positivity
    rw [div_le_div_iff₀ two_pos hden_pos]
    calc M⁻¹ * (1 + M * ((k + 1 : ℝ) ^ (-1 - 2 * α)))
        = M⁻¹ + (k + 1 : ℝ) ^ (-1 - 2 * α) := by field_simp [hM_pos.ne']
      _ ≤ (k + 1 : ℝ) ^ (-1 - 2 * α) + (k + 1 : ℝ) ^ (-1 - 2 * α) := add_le_add_left hx_ge _
      _ = ((k + 1 : ℝ) ^ (-1 - 2 * α)) * 2 := by ring
  have hhead : (∑ k ∈ Finset.range K, f k) ≥ (1 / 4 : ℝ) * M ^ (-(2 * α) / (1 + 2 * α)) := by
    have hK_real_ge : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr hK_ge
    have hK_half : (1 / 2 : ℝ) * M ^ (1 / (1 + 2 * α)) ≤ K := by linarith
    calc (1 / 4 : ℝ) * M ^ (-(2 * α) / (1 + 2 * α))
        = (1 / 4 : ℝ) * (M ^ (1 / (1 + 2 * α)) * M⁻¹) := by
            congr 1
            rw [← Real.rpow_neg_one M, ← Real.rpow_add hM_pos]
            congr 1
            field_simp
            ring
      _ = ((1 / 2 : ℝ) * M ^ (1 / (1 + 2 * α))) * (M⁻¹ / 2) := by ring
      _ ≤ (K : ℝ) * (M⁻¹ / 2) := mul_le_mul_of_nonneg_right hK_half (by positivity)
      _ = ∑ _k ∈ Finset.range K, M⁻¹ / 2 := by simp
      _ ≤ ∑ k ∈ Finset.range K, f k := Finset.sum_le_sum hterm
  exact hhead.trans (hsum_f.sum_le_tsum (Finset.range K) fun _ _ ↦ by positivity)

/-- Upper bound for weighted polynomial-decay harmonic sums `∑' k, w k / (1 + M * w k)` when
`c₁ * (k + 1) ^ (-1 - 2 * α) ≤ w k ≤ c₂ * (k + 1) ^ (-1 - 2 * α)`. -/
theorem tsum_weighted_rpow_div_le {α c₁ c₂ : ℝ} (hα : 0 < α) (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) :
    ∃ C > 0, ∀ {w : ℕ → ℝ}, (∀ k : ℕ, 0 ≤ w k) →
      (∀ k : ℕ, c₁ * (k + 1 : ℝ) ^ (-1 - 2 * α) ≤ w k) →
      (∀ k : ℕ, w k ≤ c₂ * (k + 1 : ℝ) ^ (-1 - 2 * α)) →
      ∀ {M : ℝ}, 1 ≤ M →
        Summable (fun k : ℕ ↦ w k / (1 + M * w k)) ∧
          (∑' k : ℕ, w k / (1 + M * w k)) ≤ C * M ^ (-(2 * α) / (1 + 2 * α)) := by
  obtain ⟨c_up, hc_up, hup⟩ := tsum_rpow_div_one_add_mul_rpow_le hα
  let m₁ : ℝ := min 1 c₁
  have hm₁ : 0 < m₁ := lt_min zero_lt_one hc₁
  refine ⟨(c₂ + 1) / m₁ * c_up, by positivity, fun {w} hw0 hw_lo hw_hi {M} hM ↦ ?_⟩
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hsum_rpow : Summable (fun k : ℕ ↦ ((k + 1 : ℝ) ^ (-1 - 2 * α))) := by
    simpa only [show -(1 + 2 * α) = -1 - 2 * α by ring] using
      summable_nat_add_one_rpow_neg (by linarith : 1 < 1 + 2 * α)
  have hsum_w : Summable (fun k : ℕ ↦ w k / (1 + M * w k)) :=
    Summable.of_nonneg_of_le
      (fun k ↦ div_nonneg (hw0 k) (by linarith [mul_nonneg hM0 (hw0 k)]))
      (fun k ↦ (div_le_self (hw0 k) (by linarith [mul_nonneg hM0 (hw0 k)])).trans (hw_hi k))
      (hsum_rpow.mul_left c₂)
  refine ⟨hsum_w, ?_⟩
  let g : ℕ → ℝ := fun k ↦
    ((c₂ + 1) / m₁) * (((k + 1 : ℝ) ^ (-1 - 2 * α)) / (1 + M * ((k + 1 : ℝ) ^ (-1 - 2 * α))))
  have hsum_g : Summable g :=
    (Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun k ↦ div_le_self (by positivity) (le_add_of_nonneg_right (by positivity)))
      hsum_rpow).mul_left _
  have hpt : ∀ k : ℕ, w k / (1 + M * w k) ≤ g k := fun k ↦ by
    have h1 : m₁ * (1 + M * ((k + 1 : ℝ) ^ (-1 - 2 * α))) ≤ 1 + M * w k := by
      have hm_le_1 : m₁ ≤ 1 := min_le_left 1 c₁
      have hm_le_c₁ : m₁ ≤ c₁ := min_le_right 1 c₁
      have hmul_le : m₁ * (M * ((k + 1 : ℝ) ^ (-1 - 2 * α))) ≤ M * w k := by
        calc m₁ * (M * ((k + 1 : ℝ) ^ (-1 - 2 * α)))
            = M * (m₁ * ((k + 1 : ℝ) ^ (-1 - 2 * α))) := by ring
          _ ≤ M * (c₁ * ((k + 1 : ℝ) ^ (-1 - 2 * α))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm_le_c₁ (by positivity)) hM0
          _ ≤ M * w k := mul_le_mul_of_nonneg_left (hw_lo k) hM0
      linarith [mul_add m₁ 1 (M * ((k + 1 : ℝ) ^ (-1 - 2 * α)))]
    have hnum : w k ≤ (c₂ + 1) * ((k + 1 : ℝ) ^ (-1 - 2 * α)) := by
      have : (k + 1 : ℝ) ^ (-1 - 2 * α) ≥ 0 := by positivity
      linarith [hw_hi k]
    calc w k / (1 + M * w k)
        ≤ ((c₂ + 1) * ((k + 1 : ℝ) ^ (-1 - 2 * α))) /
            (m₁ * (1 + M * ((k + 1 : ℝ) ^ (-1 - 2 * α)))) :=
            div_le_div₀ (by positivity) hnum (by positivity) h1
      _ = g k := by
          have hden_pos : 0 < 1 + M * ((k + 1 : ℝ) ^ (-1 - 2 * α)) := by positivity
          simp only [g]
          field_simp [hm₁.ne', hden_pos.ne']
  calc (∑' k : ℕ, w k / (1 + M * w k))
      ≤ ∑' k : ℕ, g k := hsum_w.tsum_le_tsum hpt hsum_g
    _ = ((c₂ + 1) / m₁) *
          (∑' k : ℕ, ((k + 1 : ℝ) ^ (-1 - 2 * α)) / (1 + M * ((k + 1 : ℝ) ^ (-1 - 2 * α)))) :=
          tsum_mul_left
    _ ≤ ((c₂ + 1) / m₁) * (c_up * M ^ (-(2 * α) / (1 + 2 * α))) :=
          mul_le_mul_of_nonneg_left (hup hM) (by positivity)
    _ = ((c₂ + 1) / m₁ * c_up) * M ^ (-(2 * α) / (1 + 2 * α)) := by ring

/-- Lower bound for weighted polynomial-decay harmonic sums `∑' k, w k / (1 + M * w k)` when
`c₁ * (k + 1) ^ (-1 - 2 * α) ≤ w k ≤ c₂ * (k + 1) ^ (-1 - 2 * α)`. -/
theorem le_tsum_weighted_rpow_div {α c₁ c₂ : ℝ} (hα : 0 < α) (hc₁ : 0 < c₁) :
    ∃ C > 0, ∀ {w : ℕ → ℝ},
      (∀ k : ℕ, c₁ * (k + 1 : ℝ) ^ (-1 - 2 * α) ≤ w k) →
      (∀ k : ℕ, w k ≤ c₂ * (k + 1 : ℝ) ^ (-1 - 2 * α)) →
      ∀ {M : ℝ}, 1 ≤ M →
        C * M ^ (-(2 * α) / (1 + 2 * α)) ≤ (∑' k : ℕ, w k / (1 + M * w k)) := by
  obtain ⟨c_lo, hc_lo, hlo⟩ := le_tsum_rpow_div_one_add_mul_rpow hα
  let M₂ : ℝ := max 1 c₂
  have hM₂ : 0 < M₂ := lt_of_lt_of_le zero_lt_one (le_max_left 1 c₂)
  refine ⟨(c₁ / M₂) * c_lo, by positivity, fun {w} hw_lo hw_hi {M} hM ↦ ?_⟩
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hw0 : ∀ k, 0 ≤ w k := fun k ↦ le_trans (by positivity) (hw_lo k)
  have hsum_rpow : Summable (fun k : ℕ ↦ ((k + 1 : ℝ) ^ (-1 - 2 * α))) := by
    simpa only [show -(1 + 2 * α) = -1 - 2 * α by ring] using
      summable_nat_add_one_rpow_neg (by linarith : 1 < 1 + 2 * α)
  have hsum_w : Summable (fun k : ℕ ↦ w k / (1 + M * w k)) :=
    Summable.of_nonneg_of_le
      (fun k ↦ div_nonneg (hw0 k) (by linarith [mul_nonneg hM0 (hw0 k)]))
      (fun k ↦ (div_le_self (hw0 k) (by linarith [mul_nonneg hM0 (hw0 k)])).trans (hw_hi k))
      (hsum_rpow.mul_left c₂)
  let g : ℕ → ℝ := fun k ↦
    (c₁ / M₂) * (((k + 1 : ℝ) ^ (-1 - 2 * α)) / (1 + M * ((k + 1 : ℝ) ^ (-1 - 2 * α))))
  have hsum_g : Summable g :=
    (Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun k ↦ div_le_self (by positivity) (le_add_of_nonneg_right (by positivity)))
      hsum_rpow).mul_left _
  have hpt : ∀ k : ℕ, g k ≤ w k / (1 + M * w k) := fun k ↦ by
    have h1 : 1 + M * w k ≤ M₂ * (1 + M * ((k + 1 : ℝ) ^ (-1 - 2 * α))) := by
      have h1_le : 1 ≤ M₂ := le_max_left 1 c₂
      have hc₂_le : c₂ ≤ M₂ := le_max_right 1 c₂
      have hmul_le : M * w k ≤ M₂ * (M * ((k + 1 : ℝ) ^ (-1 - 2 * α))) := by
        calc M * w k
            ≤ M * (c₂ * ((k + 1 : ℝ) ^ (-1 - 2 * α))) := mul_le_mul_of_nonneg_left (hw_hi k) hM0
          _ ≤ M * (M₂ * ((k + 1 : ℝ) ^ (-1 - 2 * α))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc₂_le (by positivity)) hM0
          _ = M₂ * (M * ((k + 1 : ℝ) ^ (-1 - 2 * α))) := by ring
      linarith [mul_add M₂ 1 (M * ((k + 1 : ℝ) ^ (-1 - 2 * α)))]
    have hden_pos : 0 < 1 + M * ((k + 1 : ℝ) ^ (-1 - 2 * α)) := by positivity
    have hden2_pos : 0 < 1 + M * w k := by linarith [mul_nonneg hM0 (hw0 k)]
    calc g k
        = (c₁ * ((k + 1 : ℝ) ^ (-1 - 2 * α))) /
            (M₂ * (1 + M * ((k + 1 : ℝ) ^ (-1 - 2 * α)))) := by
            simp only [g]; field_simp [hM₂.ne', hden_pos.ne']
      _ ≤ w k / (1 + M * w k) :=
          div_le_div₀ (hw0 k) (hw_lo k) hden2_pos h1
  calc ((c₁ / M₂) * c_lo) * M ^ (-(2 * α) / (1 + 2 * α))
      = (c₁ / M₂) * (c_lo * M ^ (-(2 * α) / (1 + 2 * α))) := by ring
    _ ≤ (c₁ / M₂) *
          (∑' k : ℕ, ((k + 1 : ℝ) ^ (-1 - 2 * α)) / (1 + M * ((k + 1 : ℝ) ^ (-1 - 2 * α)))) :=
          mul_le_mul_of_nonneg_left (hlo hM) (by positivity)
    _ = ∑' k : ℕ, g k := tsum_mul_left.symm
    _ ≤ ∑' k : ℕ, w k / (1 + M * w k) := hsum_g.tsum_le_tsum hpt hsum_w

end Real
