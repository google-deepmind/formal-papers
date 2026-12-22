module

public import PaperLib.LinearAlgebra.Matrix.PerronReducible
public import PaperLib.Probability.MarkovChain.RelaxationTime

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Dobrushin Interdependence Matrices and Wu's Poincaré Inequality

Single-site conditional distributions, single-site and random-scan heat-bath transition matrices,
orthogonal-projection and conditional-variance identities in $\ell^2(\mu)$, finite-product
Dobrushin interdependence matrices with Boolean specialization and Perron-root bounds, and Wu's
spectral-gap and Poincaré inequalities on finite product spaces $\Omega = \prod_{i \in I} \Xi_i$.

## Main declarations

* `ProbabilityTheory.siteCondMass`, `ProbabilityTheory.siteCondDist`,
  `ProbabilityTheory.isProbDist_siteCondDist`: single-site conditional mass and distribution.
* `ProbabilityTheory.heatBathSite`, `ProbabilityTheory.heatBathScan`,
  `ProbabilityTheory.heatBathSite_mul_self`, `ProbabilityTheory.l2Inner_heatBathSite_mulVec_eq_sq`,
  `ProbabilityTheory.l2Inner_heatBathScan_mulVec_nonneg`,
  `ProbabilityTheory.nonneg_of_mem_spectrum_heatBathScan`,
  `ProbabilityTheory.secondEigenvalueAbs_heatBathScan`,
  `ProbabilityTheory.l2Inner_sub_heatBathSite_mulVec_eq_self`,
  `ProbabilityTheory.sum_l2Inner_sub_heatBathSite_mulVec`: heat-bath kernels and spectral/variance
  identities.
* `ProbabilityTheory.dobrushinMatrix`, `ProbabilityTheory.tvDistVec_bool_eq_abs_true`,
  `ProbabilityTheory.dobrushinMatrix_bool_eq_sup'_abs_flip`,
  `ProbabilityTheory.perronRoot_transpose`, `ProbabilityTheory.perronRoot_le_of_row_sum_le`,
  `ProbabilityTheory.perronRoot_smul_one_add_smul`,
  `ProbabilityTheory.perronRoot_one_sub_smul_add_smul`: Dobrushin matrix and Perron-root formulas.
* `ProbabilityTheory.one_sub_secondEigenvalue_mul_l2Inner_le`,
  `ProbabilityTheory.one_sub_perronRoot_div_card_le_one_sub_secondEigenvalue_heatBathScan`,
  `ProbabilityTheory.wu_dobrushin_poincare`, `ProbabilityTheory.uniformBoolPairDist`,
  `ProbabilityTheory.coupledBoolPairDist`,
  `ProbabilityTheory.dobrushin_poincare_uniformBoolPairDist_sharp`,
  `ProbabilityTheory.dobrushin_poincare_coupledBoolPairDist_sharp`: Wu's inequalities and witnesses.

## References

* Michael C. H. Choi, *From torpid to rapid mixing: group averaging for a weakly interacting
  Ising star*, arXiv:2609.15023 (2026) (source licensed under CC BY 4.0).
-/
@[expose] public section
open scoped BigOperators Matrix RealInnerProductSpace NNReal ENNReal
open Finset
namespace ProbabilityTheory
/-! ### 1. Single-site conditional laws, heat-bath kernels, and conditional variance -/
section SiteConditional
variable {I : Type*} {Ξ : I → Type*} [DecidableEq I] [∀ i, Fintype (Ξ i)]
/-- Single-site conditional mass $Z_i^\mu(z) = \sum_{u \in \Xi_i} \mu(z^{i \leftarrow u})$. -/
def siteCondMass (μ : (∀ i, Ξ i) → ℝ) (i : I) (z : ∀ j, Ξ j) : ℝ :=
  ∑ u : Ξ i, μ (Function.update z i u)

lemma siteCondMass_def (μ : (∀ i, Ξ i) → ℝ) (i : I) (z : ∀ j, Ξ j) :
    siteCondMass μ i z = ∑ u : Ξ i, μ (Function.update z i u) := rfl

/-- If $\mu \ge 0$ pointwise, then every single-site conditional mass is nonnegative. -/
theorem siteCondMass_nonneg {μ : (∀ i, Ξ i) → ℝ} (hμ : ∀ z, 0 ≤ μ z) (i : I) (z : ∀ j, Ξ j) :
    0 ≤ siteCondMass μ i z := sum_nonneg fun u _ ↦ hμ (Function.update z i u)

/-- If $\mu > 0$ pointwise, then every single-site conditional mass is strictly positive. -/
theorem siteCondMass_pos {μ : (∀ i, Ξ i) → ℝ} (hμ : ∀ z, 0 < μ z) (i : I) (z : ∀ j, Ξ j) :
    0 < siteCondMass μ i z := sum_pos (fun u _ ↦ hμ (Function.update z i u)) ⟨z i, mem_univ (z i)⟩

/-- Updating coordinate $i$ of $z$ leaves `siteCondMass μ i z` unchanged. -/
@[simp, grind =] theorem siteCondMass_update_self (μ : (∀ i, Ξ i) → ℝ) (i : I) (z : ∀ j, Ξ j)
    (v : Ξ i) : siteCondMass μ i (Function.update z i v) = siteCondMass μ i z := by
  simp [siteCondMass_def]

/-- Configurations agreeing outside coordinate $i$ have equal `siteCondMass` at $i$. -/
theorem siteCondMass_eq_of_forall_ne (μ : (∀ i, Ξ i) → ℝ) (i : I) {z w : ∀ j, Ξ j}
    (h : ∀ j ≠ i, w j = z j) : siteCondMass μ i w = siteCondMass μ i z :=
  sum_congr rfl fun _ _ ↦ congrArg μ (funext fun j ↦ by
    by_cases hji : j = i <;> [subst hji; skip] <;> [simp; simp [hji, h j hji]])

/-- Single-site conditional law $\mu_i(u \mid z_{-i}) = \mu(z^{i \leftarrow u}) / Z_i^\mu(z)$. -/
noncomputable def siteCondDist (μ : (∀ i, Ξ i) → ℝ) (i : I) (z : ∀ j, Ξ j) (u : Ξ i) : ℝ :=
  μ (Function.update z i u) / siteCondMass μ i z

lemma siteCondDist_def (μ : (∀ i, Ξ i) → ℝ) (i : I) (z : ∀ j, Ξ j) (u : Ξ i) :
    siteCondDist μ i z u = μ (Function.update z i u) / siteCondMass μ i z := rfl

/-- If $\mu \ge 0$ pointwise, then `siteCondDist μ i z` is pointwise nonnegative. -/
theorem siteCondDist_nonneg {μ : (∀ i, Ξ i) → ℝ} (hμ : ∀ z, 0 ≤ μ z) (i : I) (z : ∀ j, Ξ j)
    (u : Ξ i) : 0 ≤ siteCondDist μ i z u :=
  div_nonneg (hμ _) (siteCondMass_nonneg hμ i z)

/-- If $\mu > 0$ pointwise, then `siteCondDist μ i z` is pointwise strictly positive. -/
theorem siteCondDist_pos {μ : (∀ i, Ξ i) → ℝ} (hμ : ∀ z, 0 < μ z) (i : I) (z : ∀ j, Ξ j)
    (u : Ξ i) : 0 < siteCondDist μ i z u := div_pos (hμ _) (siteCondMass_pos hμ i z)

/-- When $\mu > 0$ pointwise, `siteCondDist μ i z` sums to $1$ over $\Xi_i$. -/
theorem sum_siteCondDist {μ : (∀ i, Ξ i) → ℝ} (hμ : ∀ z, 0 < μ z) (i : I) (z : ∀ j, Ξ j) :
    ∑ u : Ξ i, siteCondDist μ i z u = 1 := by
  simp only [siteCondDist_def, ← sum_div]; exact div_self (siteCondMass_pos hμ i z).ne'

/-- When $\mu > 0$ pointwise, `siteCondDist μ i z` is a probability distribution on $\Xi_i$. -/
theorem isProbDist_siteCondDist {μ : (∀ i, Ξ i) → ℝ} (hμ : ∀ z, 0 < μ z) (i : I) (z : ∀ j, Ξ j) :
    IsProbDist (siteCondDist μ i z) :=
  isProbDist_iff.mpr ⟨siteCondDist_nonneg (fun w ↦ (hμ w).le) i z, sum_siteCondDist hμ i z⟩

/-- Updating coordinate $i$ of $z$ leaves `siteCondDist μ i z` unchanged. -/
@[simp, grind =] theorem siteCondDist_update_self (μ : (∀ i, Ξ i) → ℝ) (i : I) (z : ∀ j, Ξ j)
    (v u : Ξ i) : siteCondDist μ i (Function.update z i v) u = siteCondDist μ i z u := by
  simp [siteCondDist_def]

/-- Configurations agreeing outside coordinate $i$ induce the same `siteCondDist` at $i$. -/
theorem siteCondDist_eq_of_forall_ne (μ : (∀ i, Ξ i) → ℝ) (i : I) {z w : ∀ j, Ξ j}
    (h : ∀ j ≠ i, w j = z j) (u : Ξ i) : siteCondDist μ i w u = siteCondDist μ i z u := by
  rw [siteCondDist_def, siteCondDist_def, siteCondMass_eq_of_forall_ne μ i h,
    show Function.update w i u = Function.update z i u from funext fun j ↦ by
      by_cases hji : j = i <;> [subst hji; skip] <;> [simp; simp [hji, h j hji]]]
end SiteConditional

section HeatBathKernels
variable {I : Type*} {Ξ : I → Type*} [Fintype I] [DecidableEq I]
  [∀ i, Fintype (Ξ i)] [∀ i, DecidableEq (Ξ i)]

/-- Single-site heat-bath transition matrix $B_i^\mu$ resampling coordinate $i$ from
`siteCondDist μ i z` while holding all coordinates $j \ne i$ fixed. -/
noncomputable def heatBathSite (μ : (∀ i, Ξ i) → ℝ) (i : I) : Matrix (∀ j, Ξ j) (∀ j, Ξ j) ℝ :=
  Matrix.of fun z w ↦ if ∀ j ≠ i, w j = z j then μ w / siteCondMass μ i z else 0

lemma heatBathSite_def (μ : (∀ i, Ξ i) → ℝ) (i : I) :
    heatBathSite μ i =
      Matrix.of fun z w ↦ if ∀ j ≠ i, w j = z j then μ w / siteCondMass μ i z else 0 := rfl

@[simp, grind =] lemma heatBathSite_apply (μ : (∀ i, Ξ i) → ℝ) (i : I) (z w : ∀ j, Ξ j) :
    heatBathSite μ i z w = if ∀ j ≠ i, w j = z j then μ w / siteCondMass μ i z else 0 := rfl

/-- Evaluating `heatBathSite μ i` at `Function.update z i u` yields `siteCondDist μ i z u`. -/
theorem heatBathSite_update (μ : (∀ i, Ξ i) → ℝ) (i : I) (z : ∀ j, Ξ j) (u : Ξ i) :
    heatBathSite μ i z (Function.update z i u) = siteCondDist μ i z u := by
  have hout : ∀ j ≠ i, Function.update z i u j = z j := fun j hj ↦ Function.update_of_ne hj u z
  rw [heatBathSite_apply, siteCondDist_def]; split_ifs; rfl

/-- `heatBathSite μ i z w` vanishes whenever $w$ differs from $z$ at some coordinate $j \ne i$. -/
theorem heatBathSite_eq_zero_of_ne (μ : (∀ i, Ξ i) → ℝ) (i : I) {z w : ∀ j, Ξ j} {j : I}
    (hji : j ≠ i) (hwz : w j ≠ z j) : heatBathSite μ i z w = 0 := by
  rw [heatBathSite_apply]; split_ifs with hall <;> [exact absurd (hall j hji) hwz; rfl]

/-- Action of `heatBathSite μ i` on $f$ as single-site conditional expectation. -/
theorem heatBathSite_mulVec (μ : (∀ i, Ξ i) → ℝ) (i : I) (f : (∀ j, Ξ j) → ℝ) (z : ∀ j, Ξ j) :
    (heatBathSite μ i *ᵥ f) z = ∑ u : Ξ i, siteCondDist μ i z u * f (Function.update z i u) := by
  simp only [Matrix.mulVec, dotProduct]
  have hinj : Function.Injective (fun u : Ξ i ↦ Function.update z i u) := fun _ _ h ↦ by
    simpa using congrFun h i
  rw [← sum_subset (subset_univ (univ.image (fun u : Ξ i ↦ Function.update z i u)))]
  · rw [sum_image fun _ _ _ _ h ↦ hinj h]; exact sum_congr rfl fun _ _ ↦ by rw [heatBathSite_update]
  · intro w _ hw
    have hnot : ¬ ∀ j ≠ i, w j = z j := fun hall ↦ hw (mem_image.mpr ⟨w i, mem_univ _,
      funext fun j ↦ by
        by_cases hji : j = i <;> [subst hji; skip] <;> [simp; simp [hji, hall j hji]]⟩)
    simp [heatBathSite_apply, hnot]

/-- When $\mu > 0$ pointwise, `heatBathSite μ i` is a row-stochastic matrix. -/
theorem isStochasticMatrix_heatBathSite {μ : (∀ i, Ξ i) → ℝ} (hμ : ∀ z, 0 < μ z) (i : I) :
    IsStochasticMatrix (heatBathSite μ i) := by
  rw [isStochasticMatrix_iff]; refine ⟨fun z w ↦ ?_, fun z ↦ ?_⟩
  · rw [heatBathSite_apply]
    split_ifs <;> [exact div_nonneg (hμ w).le (siteCondMass_pos hμ i z).le; exact le_rfl]
  · simpa [Matrix.mulVec, dotProduct, sum_siteCondDist hμ i z] using
      heatBathSite_mulVec μ i (fun _ ↦ 1) z

/-- Detailed balance of `heatBathSite μ i` with respect to $\mu$. -/
theorem isReversibleMeasure_heatBathSite (μ : (∀ i, Ξ i) → ℝ) (i : I) :
    IsReversibleMeasure (heatBathSite μ i) μ := by
  rw [isReversibleMeasure_iff]; intro z w; simp only [heatBathSite_apply]
  have hiff : (∀ j ≠ i, w j = z j) ↔ (∀ j ≠ i, z j = w j) := forall₂_congr fun _ _ ↦ eq_comm
  split_ifs with hwz hzw hzw <;> [ (rw [siteCondMass_eq_of_forall_ne μ i hwz]; ring);
    exact absurd (hiff.mp hwz) hzw; exact absurd (hiff.mpr hzw) hwz; ring ]

private lemma heatBathSite_update_left (μ : (∀ i, Ξ i) → ℝ) (i : I) (z w : ∀ j, Ξ j) (u : Ξ i) :
    heatBathSite μ i (Function.update z i u) w = heatBathSite μ i z w := by
  simp only [heatBathSite_apply, siteCondMass_update_self]
  have hiff : (∀ j ≠ i, w j = Function.update z i u j) ↔ (∀ j ≠ i, w j = z j) :=
    forall₂_congr fun j hj ↦ by rw [Function.update_of_ne hj]
  split_ifs with h1 h2 h2 <;>
    [rfl; exact absurd (hiff.mp h1) h2; exact absurd (hiff.mpr h2) h1; rfl]

/-- Idempotence of the single-site heat-bath kernel: $(B_i^\mu)^2 = B_i^\mu$. -/
theorem heatBathSite_mul_self (μ : (∀ i, Ξ i) → ℝ) (i : I) :
    heatBathSite μ i * heatBathSite μ i = heatBathSite μ i := by
  ext z w; change (heatBathSite μ i *ᵥ (fun x ↦ heatBathSite μ i x w)) z = heatBathSite μ i z w
  rw [heatBathSite_mulVec]; simp only [heatBathSite_update_left, ← sum_mul]
  by_cases hmass : siteCondMass μ i z = 0
  · simp [siteCondDist_def, heatBathSite_apply, hmass]
  · rw [show ∑ u : Ξ i, siteCondDist μ i z u = 1 by
      simp only [siteCondDist_def, ← sum_div]; exact div_self hmass, one_mul]

/-- Orthogonal-projection identity in $\ell^2(\mu)$:
$\langle f, B_i^\mu f \rangle_\mu = \langle B_i^\mu f, B_i^\mu f \rangle_\mu$. -/
theorem l2Inner_heatBathSite_mulVec_eq_sq (μ : (∀ i, Ξ i) → ℝ) (i : I) (f : (∀ j, Ξ j) → ℝ) :
    l2Inner μ f (heatBathSite μ i *ᵥ f) =
      l2Inner μ (heatBathSite μ i *ᵥ f) (heatBathSite μ i *ᵥ f) := by
  calc l2Inner μ f (heatBathSite μ i *ᵥ f)
      = l2Inner μ f ((heatBathSite μ i * heatBathSite μ i) *ᵥ f) := by rw [heatBathSite_mul_self]
    _ = l2Inner μ f (heatBathSite μ i *ᵥ (heatBathSite μ i *ᵥ f)) := by rw [← Matrix.mulVec_mulVec]
    _ = _ := (l2Inner_mulVec_eq (isReversibleMeasure_heatBathSite μ i) _ _).symm

/-- Positive semidefiniteness of `heatBathSite μ i` in $\ell^2(\mu)$ when $\mu \ge 0$. -/
theorem l2Inner_heatBathSite_mulVec_nonneg {μ : (∀ i, Ξ i) → ℝ} (hμ : ∀ z, 0 ≤ μ z) (i : I)
    (f : (∀ j, Ξ j) → ℝ) : 0 ≤ l2Inner μ f (heatBathSite μ i *ᵥ f) := by
  rw [l2Inner_heatBathSite_mulVec_eq_sq]; exact l2Inner_self_nonneg hμ _

/-- Single-site conditional-variance projection identity:
$\langle f, (I - B_i^\mu) f \rangle_\mu = \langle (I - B_i^\mu) f, (I - B_i^\mu) f \rangle_\mu$. -/
theorem l2Inner_sub_heatBathSite_mulVec_eq_self (μ : (∀ i, Ξ i) → ℝ) (i : I)
    (f : (∀ j, Ξ j) → ℝ) :
    l2Inner μ f (f - heatBathSite μ i *ᵥ f) =
      l2Inner μ (f - heatBathSite μ i *ᵥ f) (f - heatBathSite μ i *ᵥ f) := by
  set g := heatBathSite μ i *ᵥ f
  have h1 : l2Inner μ f (f - g) = l2Inner μ f f - l2Inner μ f g := by
    simp only [l2Inner_def, Pi.sub_apply, mul_sub, sum_sub_distrib]
  have h2 : l2Inner μ (f - g) (f - g) = l2Inner μ f f - 2 * l2Inner μ f g + l2Inner μ g g := by
    simp only [l2Inner_def, Pi.sub_apply, ← sum_sub_distrib, ← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun _ _ ↦ by ring
  rw [h1, h2, ← l2Inner_heatBathSite_mulVec_eq_sq μ i f]; ring

/-- Random-scan heat-bath transition matrix $Q^\mu = |I|^{-1} \sum_{i \in I} B_i^\mu$. -/
noncomputable def heatBathScan (μ : (∀ i, Ξ i) → ℝ) : Matrix (∀ j, Ξ j) (∀ j, Ξ j) ℝ :=
  (Fintype.card I : ℝ)⁻¹ • ∑ i : I, heatBathSite μ i

lemma heatBathScan_def (μ : (∀ i, Ξ i) → ℝ) :
    heatBathScan μ = (Fintype.card I : ℝ)⁻¹ • ∑ i : I, heatBathSite μ i := rfl

@[simp, grind =] lemma heatBathScan_apply (μ : (∀ i, Ξ i) → ℝ) (z w : ∀ j, Ξ j) :
    heatBathScan μ z w = (Fintype.card I : ℝ)⁻¹ * ∑ i : I, heatBathSite μ i z w := by
  simp [heatBathScan_def, Matrix.sum_apply]

/-- Off-diagonal single-site flip entry of `heatBathScan μ` when $u \ne z_i$. -/
theorem heatBathScan_apply_update_of_ne (μ : (∀ i, Ξ i) → ℝ) (z : ∀ j, Ξ j) (i : I) {u : Ξ i}
    (hu : u ≠ z i) :
    heatBathScan μ z (Function.update z i u) = (Fintype.card I : ℝ)⁻¹ * siteCondDist μ i z u := by
  rw [heatBathScan_apply, Fintype.sum_eq_single i] <;>
    [rw [heatBathSite_update];
     exact fun k hki ↦ heatBathSite_eq_zero_of_ne μ k hki.symm (by simpa using hu)]

/-- `heatBathScan μ z w` vanishes whenever $w$ differs from $z$ at two distinct coordinates. -/
theorem heatBathScan_apply_eq_zero_of_ne_of_ne (μ : (∀ i, Ξ i) → ℝ) {z w : ∀ j, Ξ j} {i₁ i₂ : I}
    (h12 : i₁ ≠ i₂) (h1 : w i₁ ≠ z i₁) (h2 : w i₂ ≠ z i₂) : heatBathScan μ z w = 0 := by
  rw [heatBathScan_apply, sum_eq_zero, mul_zero]; intro k _
  rcases eq_or_ne i₁ k with rfl | hk1 <;>
    [exact heatBathSite_eq_zero_of_ne μ i₁ h12.symm h2; exact heatBathSite_eq_zero_of_ne μ k hk1 h1]

/-- `heatBathScan μ z w` vanishes whenever $w$ differs from $z$ at two or more coordinates. -/
theorem heatBathScan_apply_eq_zero_of_two_le_card_ne (μ : (∀ i, Ξ i) → ℝ) {z w : ∀ j, Ξ j}
    (hcard : 2 ≤ (univ.filter fun j : I ↦ w j ≠ z j).card) : heatBathScan μ z w = 0 := by
  obtain ⟨i₁, i₂, hi₁, hi₂, h12⟩ := one_lt_card_iff.mp (lt_of_lt_of_le Nat.one_lt_two hcard)
  exact heatBathScan_apply_eq_zero_of_ne_of_ne μ h12 (mem_filter.mp hi₁).2 (mem_filter.mp hi₂).2

/-- Action of `heatBathScan μ` on $f$ as the uniform site average of `heatBathSite μ i *ᵥ f`. -/
theorem heatBathScan_mulVec (μ : (∀ i, Ξ i) → ℝ) (f : (∀ j, Ξ j) → ℝ) (z : ∀ j, Ξ j) :
    (heatBathScan μ *ᵥ f) z = (Fintype.card I : ℝ)⁻¹ * ∑ i : I, (heatBathSite μ i *ᵥ f) z := by
  simp only [Matrix.mulVec, dotProduct, heatBathScan_apply, mul_assoc, ← mul_sum]
  congr 1; simp only [sum_mul]; exact sum_comm

/-- On a nonempty index set $I$, `heatBathScan μ` is row-stochastic whenever $\mu > 0$ pointwise. -/
theorem isStochasticMatrix_heatBathScan [Nonempty I] {μ : (∀ i, Ξ i) → ℝ} (hμ : ∀ z, 0 < μ z) :
    IsStochasticMatrix (heatBathScan μ) := by
  rw [isStochasticMatrix_iff]; refine ⟨fun z w ↦ ?_, fun z ↦ ?_⟩
  · rw [heatBathScan_apply]; exact mul_nonneg (by positivity)
      (sum_nonneg fun i _ ↦ (isStochasticMatrix_heatBathSite hμ i).nonneg z w)
  · simp only [heatBathScan_apply, ← mul_sum]; rw [sum_comm]
    simp only [(isStochasticMatrix_heatBathSite hμ _).row_sum z, sum_const, card_univ,
      nsmul_eq_mul, mul_one]; exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- Detailed balance of `heatBathScan μ` with respect to $\mu$. -/
theorem isReversibleMeasure_heatBathScan (μ : (∀ i, Ξ i) → ℝ) :
    IsReversibleMeasure (heatBathScan μ) μ := by
  rw [isReversibleMeasure_iff]; intro z w; simp only [heatBathScan_apply]
  calc _ = (Fintype.card I : ℝ)⁻¹ * ∑ i : I, (μ z * heatBathSite μ i z w) := by
          rw [← mul_assoc, mul_comm (μ z), mul_assoc, mul_sum]
    _ = (Fintype.card I : ℝ)⁻¹ * ∑ i : I, (μ w * heatBathSite μ i w z) :=
          congrArg _ (sum_congr rfl fun i _ ↦ isReversibleMeasure_heatBathSite μ i z w)
    _ = _ := by rw [← mul_sum, ← mul_assoc, mul_comm _ (μ w), mul_assoc]

/-- Positive semidefiniteness of `heatBathScan μ` in $\ell^2(\mu)$ when $\mu \ge 0$. -/
theorem l2Inner_heatBathScan_mulVec_nonneg {μ : (∀ i, Ξ i) → ℝ} (hμ : ∀ z, 0 ≤ μ z)
    (f : (∀ j, Ξ j) → ℝ) : 0 ≤ l2Inner μ f (heatBathScan μ *ᵥ f) := by
  rw [show l2Inner μ f (heatBathScan μ *ᵥ f) =
      (Fintype.card I : ℝ)⁻¹ * ∑ i : I, l2Inner μ f (heatBathSite μ i *ᵥ f) by
    simp only [l2Inner_def, heatBathScan_mulVec, mul_sum]; rw [sum_comm]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring]
  exact mul_nonneg (by positivity)
    (sum_nonneg fun i _ ↦ l2Inner_heatBathSite_mulVec_nonneg hμ i f)

/-- Every real eigenvalue of `heatBathScan μ` is nonnegative when $\mu > 0$ pointwise. -/
theorem nonneg_of_mem_spectrum_heatBathScan {μ : (∀ i, Ξ i) → ℝ} (hμ : ∀ z, 0 < μ z) {r : ℝ}
    (hr : r ∈ spectrum ℝ (heatBathScan μ)) : 0 ≤ r := by
  rw [← Matrix.spectrum_symmetrizedMarkov_real hμ] at hr
  have hH : (Matrix.symmetrizedMarkov (heatBathScan μ) μ).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr
      (Matrix.isSymm_symmetrizedMarkov (isReversibleMeasure_heatBathScan μ) hμ)
  rw [hH.spectrum_real_eq_range_eigenvalues] at hr; obtain ⟨j, rfl⟩ := hr
  set u : EuclideanSpace ℝ (∀ k, Ξ k) := hH.eigenvectorBasis j
  set f : (∀ k, Ξ k) → ℝ := fun z ↦ u z / √(μ z)
  have hmul (z : ∀ k, Ξ k) : √(μ z) * f z = u z :=
    mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hμ z)).ne'
  have hQf : heatBathScan μ *ᵥ f = hH.eigenvalues j • f := by
    rw [Matrix.mulVec_eq_smul_iff_symmetrizedMarkov hμ, funext hmul]
    simpa [u] using hH.mulVec_eigenvectorBasis j
  have hnorm : l2Inner μ f f = 1 := by
    rw [Matrix.l2Inner_eq_inner_mul_sqrt (fun z ↦ (hμ z).le) f f,
      show (WithLp.toLp 2 (fun z ↦ √(μ z) * f z) : EuclideanSpace ℝ (∀ k, Ξ k)) = u by
        ext z; exact hmul z,
      real_inner_self_eq_norm_sq, hH.eigenvectorBasis.orthonormal.norm_eq_one j, one_pow]
  have hnn := l2Inner_heatBathScan_mulVec_nonneg (fun z ↦ (hμ z).le) f
  have hval : l2Inner μ f (heatBathScan μ *ᵥ f) = hH.eigenvalues j := by
    rw [hQf, l2Inner_comm, l2Inner_smul_left, l2Inner_comm, hnorm, mul_one]
  linarith

/-- On a nontrivial space ($I \ne \emptyset$, $\mu > 0$), $\lambda_*(Q^\mu) = \lambda_2(Q^\mu)$. -/
theorem secondEigenvalueAbs_heatBathScan [Nonempty I] [Nontrivial (∀ i, Ξ i)]
    {μ : (∀ i, Ξ i) → ℝ} (hμ : ∀ z, 0 < μ z) :
    (heatBathScan μ).secondEigenvalueAbs = (heatBathScan μ).secondEigenvalue := by
  have hZ : 0 < ∑ z : ∀ i, Ξ i, μ z := sum_pos (fun z _ ↦ hμ z) univ_nonempty
  set π : (∀ i, Ξ i) → ℝ := fun z ↦ μ z / ∑ w, μ w
  have hπ_pos : ∀ z, 0 < π z := fun z ↦ div_pos (hμ z) hZ
  have hπ_prob : IsProbDist π := isProbDist_iff.mpr
    ⟨fun z ↦ (hπ_pos z).le, by simp only [π, ← sum_div]; exact div_self hZ.ne'⟩
  have hrev_π : IsReversibleMeasure (heatBathScan μ) π := (isReversibleMeasure_iff _ _).mpr
    fun z w ↦ by simp only [π, div_mul_eq_mul_div, isReversibleMeasure_heatBathScan μ z w]
  exact Matrix.secondEigenvalueAbs_eq_secondEigenvalue_of_spectrum_nonneg
    (isStochasticMatrix_heatBathScan hμ) hrev_π hπ_prob hπ_pos
    (fun _ hr ↦ nonneg_of_mem_spectrum_heatBathScan hμ hr)

/-- Conditional-variance sum identity relating single-site projections to `heatBathScan μ`. -/
theorem sum_l2Inner_sub_heatBathSite_mulVec [Nonempty I] (μ : (∀ i, Ξ i) → ℝ)
    (f : (∀ j, Ξ j) → ℝ) : ∑ i : I, l2Inner μ f (f - heatBathSite μ i *ᵥ f) =
      (Fintype.card I : ℝ) * l2Inner μ f (f - heatBathScan μ *ᵥ f) := by
  have hcard : (Fintype.card I : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hscan : l2Inner μ f (heatBathScan μ *ᵥ f) =
      (Fintype.card I : ℝ)⁻¹ * ∑ i : I, l2Inner μ f (heatBathSite μ i *ᵥ f) := by
    simp only [l2Inner_def, heatBathScan_mulVec, mul_sum]; rw [sum_comm]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  have hsub (P : Matrix (∀ j, Ξ j) (∀ j, Ξ j) ℝ) :
      l2Inner μ f (f - P *ᵥ f) = l2Inner μ f f - l2Inner μ f (P *ᵥ f) := by
    simp only [l2Inner_def, Pi.sub_apply, mul_sub, sum_sub_distrib]
  simp only [hsub, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hscan, mul_sub,
    ← mul_assoc, mul_inv_cancel₀ hcard, one_mul]
end HeatBathKernels

/-! ### 2. Finite-product Dobrushin interdependence matrix and Perron-root bounds -/

section DobrushinMatrix
variable {I : Type*} {Ξ : I → Type*} [Fintype I] [DecidableEq I] [∀ i, Fintype (Ξ i)]

/-- Finite-product Dobrushin interdependence matrix $C^\mu \in \mathbb{R}^{I \times I}$ with zero
diagonal and off-diagonal entries given by maximum single-site conditional TV influence. -/
noncomputable def dobrushinMatrix (μ : (∀ i, Ξ i) → ℝ) : Matrix I I ℝ :=
  Matrix.of fun i j ↦ if i = j then 0
    else @dite _ (Nonempty (∀ k, Ξ k) ∧ Nonempty (Ξ j)) (Classical.propDecidable _)
      (fun h ↦ univ.sup' (@univ_nonempty ((∀ k, Ξ k) × Ξ j) _ (@instNonemptyProd _ _ h.1 h.2))
        (fun p ↦ tvDistVec (siteCondDist μ i p.1) (siteCondDist μ i (Function.update p.1 j p.2))))
      (fun _ ↦ 0)

lemma dobrushinMatrix_def (μ : (∀ i, Ξ i) → ℝ) :
    dobrushinMatrix μ = Matrix.of fun i j ↦ if i = j then 0
      else @dite _ (Nonempty (∀ k, Ξ k) ∧ Nonempty (Ξ j)) (Classical.propDecidable _)
        (fun h ↦ univ.sup' (@univ_nonempty ((∀ k, Ξ k) × Ξ j) _ (@instNonemptyProd _ _ h.1 h.2))
          (fun p ↦ tvDistVec (siteCondDist μ i p.1) (siteCondDist μ i (Function.update p.1 j p.2))))
        (fun _ ↦ 0) := rfl

/-- Every diagonal entry of `dobrushinMatrix μ` is zero. -/
@[simp, grind =] theorem dobrushinMatrix_diag (μ : (∀ i, Ξ i) → ℝ) (i : I) :
    dobrushinMatrix μ i i = 0 := by simp [dobrushinMatrix_def]

/-- Off-diagonal evaluation of `dobrushinMatrix μ` when every fiber $\Xi_k$ is nonempty. -/
theorem dobrushinMatrix_of_ne [∀ k, Nonempty (Ξ k)] (μ : (∀ i, Ξ i) → ℝ) {i j : I} (hij : i ≠ j) :
    dobrushinMatrix μ i j = univ.sup' univ_nonempty (fun p : (∀ k, Ξ k) × Ξ j ↦
      tvDistVec (siteCondDist μ i p.1) (siteCondDist μ i (Function.update p.1 j p.2))) := by
  rw [dobrushinMatrix_def, Matrix.of_apply]; split_ifs with h1 h2 <;>
    [exact absurd h1 hij; rfl; exact absurd ⟨inferInstance, inferInstance⟩ h2]

/-- Every entry of `dobrushinMatrix μ` is nonnegative. -/
theorem dobrushinMatrix_nonneg (μ : (∀ i, Ξ i) → ℝ) (i j : I) : 0 ≤ dobrushinMatrix μ i j := by
  rw [dobrushinMatrix_def, Matrix.of_apply]; split_ifs with h1 h2
  · exact le_rfl
  · let p₀ : (∀ k, Ξ k) × Ξ j := ⟨Classical.choice h2.1, Classical.choice h2.2⟩
    exact (tvDistVec_nonneg (siteCondDist μ i p₀.1)
      (siteCondDist μ i (Function.update p₀.1 j p₀.2))).trans (le_sup' (fun p : (∀ k, Ξ k) × Ξ j ↦
        tvDistVec (siteCondDist μ i p.1) (siteCondDist μ i (Function.update p.1 j p.2)))
        (mem_univ p₀))
  · exact le_rfl

/-- Pointwise single-site conditional total-variation bound for distinct sites $i \ne j$. -/
theorem tvDistVec_siteCondDist_le_dobrushinMatrix (μ : (∀ i, Ξ i) → ℝ) {i j : I} (hij : i ≠ j)
    (z : ∀ k, Ξ k) (u : Ξ j) :
    tvDistVec (siteCondDist μ i z) (siteCondDist μ i (Function.update z j u)) ≤
      dobrushinMatrix μ i j := by
  rw [dobrushinMatrix_def, Matrix.of_apply]; split_ifs with h1 h2 <;> [exact absurd h1 hij;
    exact le_sup' (fun p : (∀ k, Ξ k) × Ξ j ↦
      tvDistVec (siteCondDist μ i p.1) (siteCondDist μ i (Function.update p.1 j p.2)))
      (mem_univ (z, u)); exact absurd ⟨⟨z⟩, ⟨u⟩⟩ h2]
end DobrushinMatrix

section DobrushinBool
/-- Total-variation distance between two probability laws on `Bool` equals $|p(\top) - q(\top)|$. -/
theorem tvDistVec_bool_eq_abs_true {p q : Bool → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) :
    tvDistVec p q = |p true - q true| := by
  have hpsum : p true + p false = 1 := by simpa [Fintype.sum_bool] using hp.sum_eq_one
  have hqsum : q true + q false = 1 := by simpa [Fintype.sum_bool] using hq.sum_eq_one
  rw [tvDistVec_apply, Fintype.sum_bool, show p false - q false = -(p true - q true) by linarith,
    abs_neg]; ring

/-- Boolean single-flip formula for `dobrushinMatrix` when $\mu > 0$ and $i \ne j$. -/
theorem dobrushinMatrix_bool_eq_sup'_abs_flip {I : Type*} [Fintype I] [DecidableEq I]
    {μ : (I → Bool) → ℝ} (hμ : ∀ z, 0 < μ z) {i j : I} (hij : i ≠ j) :
    dobrushinMatrix μ i j = univ.sup' univ_nonempty (fun z : I → Bool ↦
      |siteCondDist μ i z true - siteCondDist μ i (Function.update z j (!z j)) true|) := by
  set F : (I → Bool) → ℝ := fun z ↦
    |siteCondDist μ i z true - siteCondDist μ i (Function.update z j (!z j)) true|
  rw [dobrushinMatrix_of_ne μ hij]
  refine le_antisymm (sup'_le _ _ fun p _ ↦ ?_) (sup'_le _ _ fun z _ ↦ ?_)
  · rw [tvDistVec_bool_eq_abs_true (isProbDist_siteCondDist hμ i p.1)
      (isProbDist_siteCondDist hμ i (Function.update p.1 j p.2))]
    by_cases hu : p.2 = p.1 j
    · rw [hu, Function.update_eq_self, sub_self, abs_zero]
      exact (abs_nonneg _).trans (le_sup' F (mem_univ p.1))
    · rw [show p.2 = !p.1 j by cases h1 : p.2 <;> cases h2 : p.1 j <;> simp_all]
      exact le_sup' F (mem_univ p.1)
  · rw [show F z = tvDistVec (siteCondDist μ i z) (siteCondDist μ i (Function.update z j (!z j)))
      from (tvDistVec_bool_eq_abs_true (isProbDist_siteCondDist hμ i z)
        (isProbDist_siteCondDist hμ i (Function.update z j (!z j)))).symm]
    exact le_sup' (fun p : (I → Bool) × Bool ↦
      tvDistVec (siteCondDist μ i p.1) (siteCondDist μ i (Function.update p.1 j p.2)))
      (mem_univ (z, !z j))
end DobrushinBool

section PerronRootBounds
variable {I : Type*} [Fintype I]
/-- Invariance of `Matrix.perronRoot` under matrix transposition. -/
@[simp] theorem perronRoot_transpose (A : Matrix I I ℝ) :
    Matrix.perronRoot Aᵀ = Matrix.perronRoot A := by
  have hmap : Aᵀ.map Complex.ofReal = (A.map Complex.ofReal)ᵀ := by ext i j; rfl
  rw [Matrix.perronRoot_def, Matrix.perronRoot_def, hmap, Matrix.spectralRadius_transpose]

/-- Row-sum upper bound on the Perron root: if $A \ge 0$ on $I \ne \emptyset$ and every row sum is
at most $\alpha$, then $\rho(A) \le \alpha$. -/
theorem perronRoot_le_of_row_sum_le [Nonempty I] {A : Matrix I I ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {α : ℝ} (hrow : ∀ i, ∑ j, A i j ≤ α) : Matrix.perronRoot A ≤ α := by
  classical
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  simpa only [pow_one] using (Matrix.perronRoot_lt_of_pow_rowSum_lt hA Nat.one_pos (M := α + ε)
    fun i ↦ by rw [pow_one]; linarith [hrow i]).le

/-- Affine shift-scale identity $\rho(a I + b C) = a + b\,\rho(C)$ for $C \ge 0$, $a, b \ge 0$. -/
theorem perronRoot_smul_one_add_smul [DecidableEq I] [Nonempty I] {C : Matrix I I ℝ}
    (hC : ∀ i j, 0 ≤ C i j) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Matrix.perronRoot (a • (1 : Matrix I I ℝ) + b • C) = a + b * Matrix.perronRoot C := by
  set A : Matrix I I ℝ := a • (1 : Matrix I I ℝ) + b • C
  obtain ⟨r, hr0, hspec, v, _, hvne, hCv⟩ := Matrix.exists_mulVec_eq_smul_of_nonneg hC
  have hr_eq : Matrix.perronRoot C = r := by
    rw [Matrix.perronRoot_def, hspec, ENNReal.toReal_ofReal hr0]
  have hAv : A *ᵥ v = (a + b * r) • v := by
    simp only [A, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hCv]
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hA_map : A.map Complex.ofReal =
      (a : ℂ) • (1 : Matrix I I ℂ) + (b : ℂ) • C.map Complex.ofReal := by
    ext i j; by_cases hij : i = j <;> simp [A, hij]
  have hradA : spectralRadius ℂ (A.map Complex.ofReal) = ENNReal.ofReal (a + b * r) := by
    refine Matrix.spectralRadius_eq_of_mulVec_eq_smul_of_forall_norm_le hvne hAv fun μ z hz hAz ↦ ?_
    set ν : ℂ := μ - a
    have hCz : (b : ℂ) • (C.map Complex.ofReal *ᵥ z) = ν • z := by
      rw [hA_map, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.smul_mulVec] at hAz
      ext i; have hi := congrFun hAz i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢; linear_combination hi
    have hν_norm : ‖ν‖ ≤ b * r := by
      rcases eq_or_lt_of_le hb with rfl | hb_pos
      · simp only [Complex.ofReal_zero, zero_smul] at hCz; obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hz
        rcases mul_eq_zero.mp (by simpa using (congrFun hCz i₀).symm : ν * z i₀ = 0) with hν0 | hzi
        · simp [hν0]
        · exact absurd hzi hi₀
      · have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb_pos.ne'
        have hC_eig : C.map Complex.ofReal *ᵥ z = (ν / b) • z := by
          ext i; have hi := congrFun hCz i; simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
          rw [div_mul_eq_mul_div, eq_div_iff hbC]; linear_combination hi
        have hmem := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨z, hz, hC_eig⟩
        have hle : (‖ν / b‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal r := by
          rw [← hspec, spectralRadius_eq_of_unital]
          exact le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ (C.map Complex.ofReal)) ↦ (‖k‖₊ : ℝ≥0∞))
            (ν / b) hmem
        rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, ENNReal.ofReal_le_ofReal_iff hr0,
          norm_div, Complex.norm_real, Real.norm_of_nonneg hb_pos.le, div_le_iff₀ hb_pos] at hle
        linarith
    calc ‖μ‖ = ‖(a : ℂ) + ν‖ := by simp [ν]
      _ ≤ ‖(a : ℂ)‖ + ‖ν‖ := norm_add_le _ _
      _ = a + ‖ν‖ := by rw [Complex.norm_real, Real.norm_of_nonneg ha]
      _ ≤ a + b * r := by linarith
  rw [Matrix.perronRoot_def, hradA, ENNReal.toReal_ofReal (by positivity), hr_eq]

/-- Convex shift-scale identity $\rho((1 - c) I + c C) = (1 - c) + c\,\rho(C)$ for $0 \le c \le 1$.
-/
theorem perronRoot_one_sub_smul_add_smul [DecidableEq I] [Nonempty I] {C : Matrix I I ℝ}
    (hC : ∀ i j, 0 ≤ C i j) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    Matrix.perronRoot ((1 - c) • (1 : Matrix I I ℝ) + c • C) = (1 - c) + c * Matrix.perronRoot C :=
  perronRoot_smul_one_add_smul hC (sub_nonneg.mpr hc1) hc0
end PerronRootBounds

/-! ### 3. Wu's Dobrushin spectral-gap and Poincaré inequalities -/

section RayleighPoincare
variable {S : Type*} [Fintype S] [DecidableEq S]
/-- Spectral Rayleigh-quotient Poincaré inequality for reversible row-stochastic matrices on a
nontrivial finite space. -/
theorem one_sub_secondEigenvalue_mul_l2Inner_le [Nontrivial S] {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ_prob : IsProbDist π)
    (hπ : ∀ x, 0 < π x) {g : S → ℝ} (hg : l2Inner π g (fun _ ↦ 1) = 0) :
    (1 - P.secondEigenvalue) * l2Inner π g g ≤ l2Inner π g (g - P *ᵥ g) := by
  set v : EuclideanSpace ℝ S := WithLp.toLp 2 (fun x ↦ √(π x) * g x)
  let w : Matrix.meanZeroSubmodule π :=
    ⟨v, (Matrix.mem_meanZeroSubmodule_mul_sqrt_iff hπ_prob.nonneg g).mpr hg⟩
  set T := Matrix.symmetrizedMarkovRestrict hP hrev hπ
  set b := Matrix.meanZeroEigenvectorBasis hP hrev hπ
  have hPv : (Matrix.symmetrizedMarkov P π).toEuclideanLin v =
      WithLp.toLp 2 (fun x ↦ √(π x) * (P *ᵥ g) x) := by
    ext x; simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.symmetrizedMarkov_apply, PiLp.toLp_apply, mul_sum, v]
    exact sum_congr rfl fun y _ ↦ by
      have hsy : √(π y) ≠ 0 := (Real.sqrt_pos.mpr (hπ y)).ne'; field_simp [hsy]
  have hgg : l2Inner π g g = ∑ j, ⟪b j, w⟫ ^ 2 := by
    rw [Matrix.l2Inner_eq_inner_mul_sqrt hπ_prob.nonneg g g, real_inner_self_eq_norm_sq,
      show ‖v‖ = ‖w‖ from rfl, ← b.sum_sq_norm_inner_right w]
    exact sum_congr rfl fun _ _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  have hgPg : l2Inner π g (P *ᵥ g) = ∑ j, Matrix.meanZeroEigenvalues hP hrev hπ j * ⟪b j, w⟫ ^ 2 :=
    calc l2Inner π g (P *ᵥ g)
        = ⟪(w : EuclideanSpace ℝ S),
            ((T w : Matrix.meanZeroSubmodule π) : EuclideanSpace ℝ S)⟫ := by
            rw [Matrix.l2Inner_eq_inner_mul_sqrt hπ_prob.nonneg g (P *ᵥ g), ← hPv,
              Matrix.coe_symmetrizedMarkovRestrict_apply]
      _ = ⟪w, T w⟫ := (Submodule.coe_inner (Matrix.meanZeroSubmodule π) w (T w)).symm
      _ = ∑ j, ⟪w, b j⟫ * ⟪b j, T w⟫ := (b.sum_inner_mul_inner w (T w)).symm
      _ = ∑ j, Matrix.meanZeroEigenvalues hP hrev hπ j * ⟪b j, w⟫ ^ 2 := sum_congr rfl fun j _ ↦ by
            have hinner : ⟪b j, T w⟫ = Matrix.meanZeroEigenvalues hP hrev hπ j * ⟪b j, w⟫ := by
              dsimp only [T, b]
              rw [← (Matrix.isSymmetric_symmetrizedMarkovRestrict hP hrev hπ) _ w,
                Matrix.apply_meanZeroEigenvectorBasis hP hrev hπ j]
              exact real_inner_smul_left _ w _
            rw [real_inner_comm (b j) w, hinner]; ring
  have hle_eig : l2Inner π g (P *ᵥ g) ≤ P.secondEigenvalue * l2Inner π g g := by
    rw [hgPg, hgg, mul_sum, Matrix.secondEigenvalue_eq_sup'_meanZeroEigenvalues hP hrev hπ_prob hπ]
    exact sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
      (le_sup' (Matrix.meanZeroEigenvalues hP hrev hπ) (mem_univ j)) (sq_nonneg _)
  have hsub : l2Inner π g (g - P *ᵥ g) = l2Inner π g g - l2Inner π g (P *ᵥ g) := by
    simp only [l2Inner_def, Pi.sub_apply, mul_sub, sum_sub_distrib]
  linarith
end RayleighPoincare

section CoordLipschitzBase
variable {I : Type*} {Ξ : I → Type*} [DecidableEq I]
private def IsCoordLipschitz (w : I → ℝ) (g : (∀ i, Ξ i) → ℝ) : Prop :=
  ∀ (j : I) (z : ∀ i, Ξ i) (u : Ξ j), |g (Function.update z j u) - g z| ≤ w j

private lemma abs_sub_le_sum_of_isCoordLipschitz [Fintype I] [∀ i, DecidableEq (Ξ i)]
    {w : I → ℝ} {g : (∀ i, Ξ i) → ℝ} (hg : IsCoordLipschitz w g) (x y : ∀ i, Ξ i) :
    |g x - g y| ≤ ∑ j : I, if x j ≠ y j then w j else 0 := by
  let patch : Finset I → (∀ i, Ξ i) := fun s i ↦ if i ∈ s then x i else y i
  suffices ∀ s : Finset I, |g (patch s) - g y| ≤ ∑ j ∈ s, if x j ≠ y j then w j else 0 by
    simpa [show patch univ = x from funext fun i ↦ by simp [patch]] using this univ
  intro s; induction s using Finset.induction_on with
  | empty => simp [show patch ∅ = y from funext fun i ↦ by simp [patch]]
  | @insert j₀ s hj₀ ih =>
    rw [sum_insert hj₀]; by_cases hxy : x j₀ = y j₀
    · simpa [show patch (insert j₀ s) = patch s from funext fun i ↦ by
        by_cases hi : i = j₀ <;> [subst hi; skip] <;> [simp [patch, hj₀, hxy]; simp [patch, hi]],
        hxy] using ih
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hxy h,
        show patch (insert j₀ s) = Function.update (patch s) j₀ (x j₀) from funext fun i ↦ by
          by_cases hi : i = j₀ <;> [subst hi; skip] <;> [simp [patch]; simp [patch, hi]]]
      exact (abs_sub_le _ (g (patch s)) _).trans (add_le_add (hg j₀ (patch s) (x j₀)) ih)
end CoordLipschitzBase

section WuDobrushinPoincare
variable {I : Type*} {Ξ : I → Type*} [Fintype I] [DecidableEq I]
  [∀ i, Fintype (Ξ i)] [∀ i, DecidableEq (Ξ i)]
private lemma abs_heatBathSite_mulVec_sub_le {μ : (∀ i, Ξ i) → ℝ} (hμ : ∀ z, 0 < μ z)
    {w : I → ℝ} (hw : ∀ j, 0 ≤ w j) {g : (∀ i, Ξ i) → ℝ} (hg : IsCoordLipschitz w g)
    (i j : I) (z : ∀ k, Ξ k) (u : Ξ j) :
    |(heatBathSite μ i *ᵥ g) (Function.update z j u) - (heatBathSite μ i *ᵥ g) z| ≤
      (if i = j then 0 else w j) + dobrushinMatrix μ i j * w i := by
  by_cases hij : i = j
  · subst hij; simp [heatBathSite_mulVec]
  · simp only [hij, ↓reduceIte]
    set z' := Function.update z j u; set p := siteCondDist μ i z; set p' := siteCondDist μ i z'
    have hp := isProbDist_siteCondDist hμ i z; have hp' := isProbDist_siteCondDist hμ i z'
    let h : Ξ i → ℝ := fun s ↦ g (Function.update z i s)
    let h' : Ξ i → ℝ := fun s ↦ g (Function.update z' i s)
    have hne : (univ : Finset (Ξ i)).Nonempty := ⟨z i, mem_univ (z i)⟩
    set M_sup := univ.sup' hne h; set M_inf := univ.inf' hne h; set mid := (M_sup + M_inf) / 2
    have hdecomp : (heatBathSite μ i *ᵥ g) z' - (heatBathSite μ i *ᵥ g) z =
        (∑ s : Ξ i, p' s * (h' s - h s)) + ∑ s : Ξ i, (p' s - p s) * (h s - mid) := by
      rw [heatBathSite_mulVec, heatBathSite_mulVec]
      have hzero : ∑ s : Ξ i, (p' s - p s) * mid = 0 := by
        rw [← sum_mul, sum_sub_distrib, hp'.sum_eq_one, hp.sum_eq_one, sub_self, zero_mul]
      calc _ = (∑ s : Ξ i, p' s * h' s - ∑ s : Ξ i, p s * h s) - ∑ s : Ξ i, (p' s - p s) * mid := by
              rw [hzero, sub_zero]
        _ = _ := by
              simp only [← sum_sub_distrib, ← sum_add_distrib]
              exact sum_congr rfl fun _ _ ↦ by ring
    have hsum1 : |∑ s : Ξ i, p' s * (h' s - h s)| ≤ w j :=
      calc _ ≤ ∑ s : Ξ i, |p' s * (h' s - h s)| := abs_sum_le_sum_abs _ _
        _ = ∑ s : Ξ i, p' s * |h' s - h s| := sum_congr rfl fun s _ ↦ by
              rw [abs_mul, abs_of_nonneg (hp'.nonneg s)]
        _ ≤ ∑ s : Ξ i, p' s * w j := sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
              (by dsimp only [h', h, z']; rw [Function.update_comm (Ne.symm hij)]
                  exact hg j (Function.update z i s) u) (hp'.nonneg s)
        _ = w j := by rw [← sum_mul, hp'.sum_eq_one, one_mul]
    obtain ⟨s₁, _, hs₁⟩ := exists_mem_eq_sup' hne h; obtain ⟨s₂, _, hs₂⟩ := exists_mem_eq_inf' hne h
    have hosc_i : M_sup - M_inf ≤ w i := by
      rw [show M_sup = h s₁ from hs₁, show M_inf = h s₂ from hs₂]; dsimp only [h]
      rw [show Function.update z i s₁ = Function.update (Function.update z i s₂) i s₁ by simp]
      exact (le_abs_self _).trans (hg i (Function.update z i s₂) s₁)
    have hmid (s : Ξ i) : |h s - mid| ≤ w i / 2 := by
      have := inf'_le h (mem_univ s); have := le_sup' h (mem_univ s)
      rw [abs_le]; dsimp only [mid]; constructor <;> linarith
    have hsum2 : |∑ s : Ξ i, (p' s - p s) * (h s - mid)| ≤ dobrushinMatrix μ i j * w i :=
      calc _ ≤ ∑ s : Ξ i, |(p' s - p s) * (h s - mid)| := abs_sum_le_sum_abs _ _
        _ = ∑ s : Ξ i, |p' s - p s| * |h s - mid| := sum_congr rfl fun _ _ ↦ abs_mul _ _
        _ ≤ ∑ s : Ξ i, |p' s - p s| * (w i / 2) := sum_le_sum fun s _ ↦
              mul_le_mul_of_nonneg_left (hmid s) (abs_nonneg _)
        _ = tvDistVec p p' * w i := by rw [← sum_mul, tvDistVec_comm p p', tvDistVec_apply]; ring
        _ ≤ dobrushinMatrix μ i j * w i := mul_le_mul_of_nonneg_right
              (tvDistVec_siteCondDist_le_dobrushinMatrix μ hij z u) (hw i)
    rw [hdecomp]; exact (abs_add_le _ _).trans (add_le_add hsum1 hsum2)

private lemma isCoordLipschitz_heatBathScan_mulVec [Nonempty I] {μ : (∀ i, Ξ i) → ℝ}
    (hμ : ∀ z, 0 < μ z) {w : I → ℝ} (hw : ∀ j, 0 ≤ w j) {g : (∀ i, Ξ i) → ℝ}
    (hg : IsCoordLipschitz w g) :
    IsCoordLipschitz (((1 - (Fintype.card I : ℝ)⁻¹) • (1 : Matrix I I ℝ) +
      (Fintype.card I : ℝ)⁻¹ • (dobrushinMatrix μ)ᵀ) *ᵥ w) (heatBathScan μ *ᵥ g) := fun j z u ↦ by
  have hcard : (Fintype.card I : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [heatBathScan_mulVec, heatBathScan_mulVec, ← mul_sub, ← sum_sub_distrib, abs_mul,
    abs_of_nonneg (by positivity)]
  calc _ ≤ (Fintype.card I : ℝ)⁻¹ *
          ∑ i : I, |(heatBathSite μ i *ᵥ g) (Function.update z j u) - (heatBathSite μ i *ᵥ g) z| :=
        mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (Fintype.card I : ℝ)⁻¹ *
          ∑ i : I, ((if i = j then 0 else w j) + dobrushinMatrix μ i j * w i) :=
        mul_le_mul_of_nonneg_left
          (sum_le_sum fun i _ ↦ abs_heatBathSite_mulVec_sub_le hμ hw hg i j z u) (by positivity)
    _ = _ := by
        have hite : ∑ i : I, (if i = j then (0 : ℝ) else w j) =
            ((Fintype.card I : ℝ) - 1) * w j := by
          have hsplit : (∑ i : I, if i = j then (0 : ℝ) else w j) +
              (∑ i : I, if i = j then w j else 0) = ∑ _i : I, w j := by
            rw [← sum_add_distrib]
            exact sum_congr rfl fun i _ ↦ by by_cases hij : i = j <;> simp [hij]
          simp only [sum_ite_eq', mem_univ, ↓reduceIte, sum_const, card_univ,
            nsmul_eq_mul] at hsplit; linarith
        rw [sum_add_distrib, hite]
        simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
          Matrix.transpose_apply, smul_eq_mul, add_mul, sum_add_distrib, mul_assoc, ← mul_sum,
          ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]; field_simp [hcard]

private lemma isCoordLipschitz_pow_heatBathScan [Nonempty I] {μ : (∀ i, Ξ i) → ℝ}
    (hμ : ∀ z, 0 < μ z) {w : I → ℝ} (hw : ∀ j, 0 ≤ w j) {g : (∀ i, Ξ i) → ℝ}
    (hg : IsCoordLipschitz w g) (k : ℕ) :
    let M : Matrix I I ℝ := (1 - (Fintype.card I : ℝ)⁻¹) • (1 : Matrix I I ℝ) +
      (Fintype.card I : ℝ)⁻¹ • (dobrushinMatrix μ)ᵀ
    (∀ j, 0 ≤ ((M ^ k) *ᵥ w) j) ∧
      IsCoordLipschitz ((M ^ k) *ᵥ w) ((heatBathScan μ ^ k) *ᵥ g) := by
  intro M
  have hc1 : (Fintype.card I : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast Fintype.card_pos)
  have hM_nn : ∀ a b : I, 0 ≤ M a b := fun a b ↦ by
    simp only [M, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
      Matrix.transpose_apply]
    rcases eq_or_ne a b with rfl | hab
    · simp only [↓reduceIte, mul_one, dobrushinMatrix_diag, mul_zero, add_zero, sub_nonneg]
      exact hc1
    · simp only [hab, ↓reduceIte, mul_zero, zero_add]
      exact mul_nonneg (by positivity) (dobrushinMatrix_nonneg μ b a)
  induction k with
  | zero => simpa [pow_zero, Matrix.one_mulVec] using ⟨hw, hg⟩
  | succ k ih =>
    rw [pow_succ' M k, pow_succ' (heatBathScan μ) k, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact ⟨fun j ↦ sum_nonneg fun l _ ↦ mul_nonneg (hM_nn j l) (ih.1 l),
      isCoordLipschitz_heatBathScan_mulVec hμ ih.1 ih.2⟩

private lemma le_of_pow_le_mul_pow {r ρ K : ℝ} (hρ : 0 < ρ)
    (hbound : ∀ k : ℕ, r ^ k ≤ K * ρ ^ k) : r ≤ ρ := by
  by_contra! hlt; set δ : ℝ := r / ρ - 1
  have hδ : 0 < δ := sub_pos.mpr ((one_lt_div hρ).mpr hlt)
  have hbern : ∀ k : ℕ, 1 + (k : ℝ) * δ ≤ (1 + δ) ^ k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Nat.cast_add, Nat.cast_one]
      linarith [mul_le_mul_of_nonneg_right ih (by positivity : 0 ≤ 1 + δ),
        show 0 ≤ (k : ℝ) * δ ^ 2 by positivity]
  obtain ⟨k, hk⟩ := exists_nat_gt (K / δ)
  have hkδ : K < (k : ℝ) * δ := (div_lt_iff₀ hδ).mp hk
  have h1 : 1 + (k : ℝ) * δ ≤ r ^ k / ρ ^ k := (hbern k).trans_eq (by simp [δ, div_pow])
  linarith [(div_le_iff₀ (pow_pos hρ k)).mpr (hbound k)]

/-- **Wu's Dobrushin spectral-gap inequality**: on a nontrivial finite product space
$\Omega = \prod_{i \in I} \Xi_i$ ($I \ne \emptyset$) with a strictly positive probability law $\mu$,
$(1 - \rho(C^\mu)) / |I| \le 1 - \lambda_2(Q^\mu)$. -/
theorem one_sub_perronRoot_div_card_le_one_sub_secondEigenvalue_heatBathScan
    [Nonempty I] [Nontrivial (∀ i, Ξ i)] {μ : (∀ i, Ξ i) → ℝ}
    (hμ_prob : IsProbDist μ) (hμ : ∀ z, 0 < μ z) :
    (1 - Matrix.perronRoot (dobrushinMatrix μ)) / (Fintype.card I : ℝ) ≤
      1 - (heatBathScan μ).secondEigenvalue := by
  set Q := heatBathScan μ
  have hQ_stoch : IsStochasticMatrix Q := isStochasticMatrix_heatBathScan hμ
  have hQ_rev : IsReversibleMeasure Q μ := isReversibleMeasure_heatBathScan μ
  obtain ⟨f, r, hf_ne, hf_mean, hQf, hr_abs⟩ :=
    Matrix.exists_meanZero_eigenvector_abs_eq_secondEigenvalueAbs hQ_stoch hQ_rev hμ_prob hμ
  obtain ⟨z₀, hz₀⟩ := Function.ne_iff.mp hf_ne
  have hf_pos : 0 < l2Inner μ f f := sum_pos' (fun z _ ↦ mul_nonneg (hμ z).le (mul_self_nonneg _))
    ⟨z₀, mem_univ z₀, mul_pos (hμ z₀) (mul_self_pos.mpr hz₀)⟩
  have hr_nonneg : 0 ≤ r := by
    have h1 := l2Inner_heatBathScan_mulVec_nonneg hμ_prob.nonneg f
    have h2 : l2Inner μ f (Q *ᵥ f) = r * l2Inner μ f f := by
      rw [hQf, l2Inner_comm, l2Inner_smul_left, l2Inner_comm]
    nlinarith
  have hr_eq : r = Q.secondEigenvalue := by
    rw [← secondEigenvalueAbs_heatBathScan hμ, ← hr_abs, abs_of_nonneg hr_nonneg]
  set osc : ℝ := univ.sup' univ_nonempty f - univ.inf' univ_nonempty f
  obtain ⟨x_max, _, hxmax⟩ := exists_mem_eq_sup' univ_nonempty f
  obtain ⟨x_min, _, hxmin⟩ := exists_mem_eq_inf' univ_nonempty f
  have hosc_pos : 0 < osc := by
    refine lt_of_le_of_ne (sub_nonneg.mpr
      ((inf'_le f (mem_univ x_max)).trans (le_sup' f (mem_univ x_max)))) fun h0 ↦ hf_ne ?_
    have hconst : ∀ z, f z = f x_min := fun z ↦ le_antisymm
      (by have := le_sup' f (mem_univ z); linarith [hxmin])
      (by have := inf'_le f (mem_univ z); linarith [hxmin])
    have hm := hf_mean
    simp only [l2Inner_def, hconst, mul_one, ← sum_mul, hμ_prob.sum_eq_one, one_mul] at hm
    ext z; rw [hconst z, hm, Pi.zero_apply]
  have hf_lip : IsCoordLipschitz (fun _ ↦ osc) f := fun j z u ↦ by
    have := inf'_le f (mem_univ (Function.update z j u))
    have := le_sup' f (mem_univ (Function.update z j u))
    have := inf'_le f (mem_univ z); have := le_sup' f (mem_univ z)
    rw [abs_le]; dsimp only [osc]; constructor <;> linarith
  have hQk_f : ∀ k : ℕ, (Q ^ k) *ᵥ f = (r ^ k) • f := fun k ↦ by
    induction k with
    | zero => simp [pow_zero, Matrix.one_mulVec]
    | succ k ih =>
      rw [pow_succ' Q k, ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hQf, smul_smul,
        ← pow_succ r k]
  set M : Matrix I I ℝ := (1 - (Fintype.card I : ℝ)⁻¹) • (1 : Matrix I I ℝ) +
    (Fintype.card I : ℝ)⁻¹ • (dobrushinMatrix μ)ᵀ
  have hrk_le : ∀ k : ℕ, r ^ k ≤ ∑ j : I, ∑ l : I, |(M ^ k) j l| := fun k ↦ by
    obtain ⟨hMk_nn, hMk_lip⟩ := isCoordLipschitz_pow_heatBathScan hμ (fun _ ↦ hosc_pos.le) hf_lip k
    rw [hQk_f k] at hMk_lip
    have hstep := abs_sub_le_sum_of_isCoordLipschitz hMk_lip x_max x_min
    have hleft : |(r ^ k • f) x_max - (r ^ k • f) x_min| = r ^ k * osc := by
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul,
        abs_of_nonneg (pow_nonneg hr_nonneg k)]
      rw [show f x_max - f x_min = osc by rw [← hxmax, ← hxmin], abs_of_pos hosc_pos]
    have hright : (∑ j : I, if x_max j ≠ x_min j then ((M ^ k) *ᵥ fun _ ↦ osc) j else 0) ≤
        osc * ∑ j : I, ∑ l : I, |(M ^ k) j l| :=
      calc _ ≤ ∑ j : I, ((M ^ k) *ᵥ fun _ ↦ osc) j := sum_le_sum fun j _ ↦ by
              split_ifs <;> [exact le_rfl; exact hMk_nn j]
        _ = osc * ∑ j : I, ∑ l : I, (M ^ k) j l := by
              simp only [Matrix.mulVec, dotProduct, mul_comm _ osc, ← mul_sum]
        _ ≤ osc * ∑ j : I, ∑ l : I, |(M ^ k) j l| := mul_le_mul_of_nonneg_left
              (sum_le_sum fun _ _ ↦ sum_le_sum fun _ _ ↦ le_abs_self _) hosc_pos.le
    exact le_of_mul_le_mul_right (by linarith) hosc_pos
  have hr_le_M : r ≤ Matrix.perronRoot M := by
    refine le_of_forall_gt_imp_ge_of_dense fun θ hθ ↦ ?_
    obtain ⟨C, _, ρ, ⟨hρ_pos, hρ_lt⟩, hM_pow⟩ := Matrix.exists_norm_pow_le_of_perronRoot_lt hθ
    have hbound : ∀ k : ℕ, r ^ k ≤ ((Fintype.card I : ℝ) ^ 2 * C) * ρ ^ k := fun k ↦
      (hrk_le k).trans <| (sum_le_sum fun j _ ↦ sum_le_sum fun l _ ↦ hM_pow k j l).trans_eq <| by
        simp only [sum_const, card_univ, nsmul_eq_mul]; ring
    exact (le_of_pow_le_mul_pow hρ_pos hbound).trans hρ_lt.le
  have hc1 : (Fintype.card I : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast Fintype.card_pos)
  have hroot_M : Matrix.perronRoot M = (1 - (Fintype.card I : ℝ)⁻¹) +
      (Fintype.card I : ℝ)⁻¹ * Matrix.perronRoot (dobrushinMatrix μ) := by
    dsimp only [M]; rw [perronRoot_one_sub_smul_add_smul (C := (dobrushinMatrix μ)ᵀ)
      (fun a b ↦ dobrushinMatrix_nonneg μ b a) (by positivity) hc1, perronRoot_transpose]
  rw [← hr_eq, div_eq_inv_mul]; linarith

/-- **Wu's Dobrushin Poincaré inequality**: on any finite product space
$\Omega = \prod_{i \in I} \Xi_i$ ($I \ne \emptyset$) with a strictly positive probability law $\mu$,
every observable $f : \Omega \to \mathbb{R}$ satisfies
$(1 - \rho(C^\mu))\,\mathrm{Var}_\mu(f) \le \sum_{i \in I} \langle f, (I - B_i^\mu) f \rangle_\mu$.
-/
theorem wu_dobrushin_poincare [Nonempty I] {μ : (∀ i, Ξ i) → ℝ} (hμ_prob : IsProbDist μ)
    (hμ : ∀ z, 0 < μ z) (f : (∀ i, Ξ i) → ℝ) :
    (1 - Matrix.perronRoot (dobrushinMatrix μ)) *
        (l2Inner μ f f - l2Inner μ f (fun _ ↦ 1) ^ 2) ≤
      ∑ i : I, l2Inner μ f (f - heatBathSite μ i *ᵥ f) := by
  set m : ℝ := l2Inner μ f (fun _ ↦ 1); set g : (∀ i, Ξ i) → ℝ := fun z ↦ f z - m
  have hg_mean : l2Inner μ g (fun _ ↦ 1) = 0 := by
    simp only [g, l2Inner_def, mul_one, mul_sub, sum_sub_distrib, ← sum_mul, hμ_prob.sum_eq_one,
      one_mul]; simp [m, l2Inner_def]
  have hg_var : l2Inner μ g g = l2Inner μ f f - m ^ 2 := by
    have hm_def : ∑ z, μ z * f z = m := by simp [m, l2Inner_def]
    calc l2Inner μ g g
        = ∑ z, μ z * (f z * f z) - 2 * m * ∑ z, μ z * f z + m ^ 2 * ∑ z, μ z := by
            simp only [g, l2Inner_def, ← sum_add_distrib, ← sum_sub_distrib, mul_sum]
            exact sum_congr rfl fun _ _ ↦ by ring
      _ = l2Inner μ f f - m ^ 2 := by rw [← l2Inner_def, hm_def, hμ_prob.sum_eq_one]; ring
  rw [← hg_var]; by_cases hnt : Nontrivial (∀ i, Ξ i)
  · set Q := heatBathScan μ
    have hQ_stoch : IsStochasticMatrix Q := isStochasticMatrix_heatBathScan hμ
    have hQ_rev : IsReversibleMeasure Q μ := isReversibleMeasure_heatBathScan μ
    have hf_eq : f = g + fun _ ↦ m := funext fun z ↦ by simp [g]
    have hQ_const (c : ℝ) : Q *ᵥ (fun _ ↦ c) = fun _ ↦ c := by
      ext z; simp [Matrix.mulVec, dotProduct, ← sum_mul, hQ_stoch.row_sum z]
    have hfg_sub : f - Q *ᵥ f = g - Q *ᵥ g := by
      rw [hf_eq, Matrix.mulVec_add, hQ_const m]; ext z; simp
    have hdir_eq : l2Inner μ f (f - Q *ᵥ f) = l2Inner μ g (g - Q *ᵥ g) := by
      rw [hfg_sub, hf_eq, l2Inner_add_left]
      suffices l2Inner μ (fun _ ↦ m) (g - Q *ᵥ g) = 0 by linarith
      have hQg_mean : l2Inner μ (Q *ᵥ g) (fun _ ↦ 1) = 0 := by
        rw [l2Inner_mulVec_eq hQ_rev, hQ_const 1, hg_mean]
      calc l2Inner μ (fun _ ↦ m) (g - Q *ᵥ g)
          = m * (l2Inner μ g (fun _ ↦ 1) - l2Inner μ (Q *ᵥ g) (fun _ ↦ 1)) := by
              simp only [l2Inner_def, Pi.sub_apply, ← sum_sub_distrib, mul_sum]
              exact sum_congr rfl fun _ _ ↦ by ring
        _ = 0 := by rw [hg_mean, hQg_mean, sub_self, mul_zero]
    have hcard_pos : (0 : ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
    have hgap' : 1 - Matrix.perronRoot (dobrushinMatrix μ) ≤
        (Fintype.card I : ℝ) * (1 - Q.secondEigenvalue) := by
      have := (div_le_iff₀ hcard_pos).mp
        (@one_sub_perronRoot_div_card_le_one_sub_secondEigenvalue_heatBathScan
          I Ξ _ _ _ _ _ hnt μ hμ_prob hμ); linarith
    have hray := @one_sub_secondEigenvalue_mul_l2Inner_le (∀ i, Ξ i) _ _ hnt Q μ
      hQ_stoch hQ_rev hμ_prob hμ g hg_mean
    rw [sum_l2Inner_sub_heatBathSite_mulVec, hdir_eq]
    calc (1 - Matrix.perronRoot (dobrushinMatrix μ)) * l2Inner μ g g
        ≤ ((Fintype.card I : ℝ) * (1 - Q.secondEigenvalue)) * l2Inner μ g g :=
          mul_le_mul_of_nonneg_right hgap' (l2Inner_self_nonneg hμ_prob.nonneg g)
      _ = (Fintype.card I : ℝ) * ((1 - Q.secondEigenvalue) * l2Inner μ g g) := mul_assoc _ _ _
      _ ≤ (Fintype.card I : ℝ) * l2Inner μ g (g - Q *ᵥ g) :=
          mul_le_mul_of_nonneg_left hray hcard_pos.le
  · rw [not_nontrivial_iff_subsingleton] at hnt; obtain ⟨z₀⟩ := hμ_prob.nonempty
    have hconst : ∀ z, g z = g z₀ := fun z ↦ congrArg g (Subsingleton.elim z z₀)
    have hm := hg_mean
    simp only [l2Inner_def, hconst, mul_one, ← sum_mul, hμ_prob.sum_eq_one, one_mul] at hm
    rw [show l2Inner μ g g = 0 by simp [l2Inner_def, hconst, hm], mul_zero]
    exact sum_nonneg fun i _ ↦ by
      rw [l2Inner_sub_heatBathSite_mulVec_eq_self]; exact l2Inner_self_nonneg hμ_prob.nonneg _
end WuDobrushinPoincare

/-! ### 4. Concrete non-vacuity and sharpness witnesses on `Fin 2 → Bool` -/

section Witnesses
private lemma fin2_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

private lemma sum_fin2_bool (F : (Fin 2 → Bool) → ℝ) :
    ∑ z : Fin 2 → Bool, F z = ∑ p : Bool × Bool, F (fun i ↦ if i = 0 then p.1 else p.2) := by
  let e : (Bool × Bool) ≃ (Fin 2 → Bool) :=
    { toFun := fun p i ↦ if i = 0 then p.1 else p.2, invFun := fun z ↦ (z 0, z 1)
      left_inv := fun ⟨_, _⟩ ↦ by simp
      right_inv := fun z ↦ by ext i; rcases fin2_eq_zero_or_one i with rfl | rfl <;> simp }
  exact (Equiv.sum_comp e F).symm

private lemma le_secondEigenvalue_of_meanZero_eigenvector {S : Type*} [Fintype S] [DecidableEq S]
    [Nontrivial S] {P : Matrix S S ℝ} {π : S → ℝ} (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ_prob : IsProbDist π) (hπ : ∀ x, 0 < π x)
    {f : S → ℝ} {r : ℝ} (hf_ne : f ≠ 0) (hf_mean : l2Inner π f (fun _ ↦ 1) = 0)
    (hPf : P *ᵥ f = r • f) : r ≤ P.secondEigenvalue := by
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hf_ne
  have hf_pos : 0 < l2Inner π f f := sum_pos' (fun x _ ↦ mul_nonneg (hπ x).le (mul_self_nonneg _))
    ⟨x₀, mem_univ x₀, mul_pos (hπ x₀) (mul_self_pos.mpr hx₀)⟩
  have hray := one_sub_secondEigenvalue_mul_l2Inner_le hP hrev hπ_prob hπ hf_mean
  have hrhs : l2Inner π f (f - P *ᵥ f) = (1 - r) * l2Inner π f f := by
    rw [hPf]; simp only [l2Inner_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun _ _ ↦ by ring
  rw [hrhs] at hray; linarith [le_of_mul_le_mul_right hray hf_pos]

/-- Uniform independent Bernoulli product law $\mu \equiv 1 / 4$ on `Fin 2 → Bool`. -/
noncomputable def uniformBoolPairDist (_ : Fin 2 → Bool) : ℝ := 1 / 4

/-- Coordinate-$0$ Ising spin observable $f_0(z) = \sigma(z_0) \in \{-1, +1\}$ on `Fin 2 → Bool`. -/
def boolCoordSpinZero (z : Fin 2 → Bool) : ℝ := if z 0 then 1 else -1

/-- `uniformBoolPairDist` is a strictly positive probability distribution on `Fin 2 → Bool`. -/
theorem isProbDist_uniformBoolPairDist :
    IsProbDist uniformBoolPairDist ∧ ∀ z, 0 < uniformBoolPairDist z :=
  ⟨isProbDist_iff.mpr ⟨fun _ ↦ by norm_num [uniformBoolPairDist], by
    rw [sum_fin2_bool]; norm_num [Fintype.sum_prod_type, Fintype.sum_bool, uniformBoolPairDist]⟩,
    fun _ ↦ by norm_num [uniformBoolPairDist]⟩

private lemma siteCondDist_uniformBoolPairDist (i : Fin 2) (z : Fin 2 → Bool) (u : Bool) :
    siteCondDist uniformBoolPairDist i z u = 1 / 2 := by
  simp only [siteCondDist_def, siteCondMass_def, Fintype.sum_bool, uniformBoolPairDist]; norm_num

private lemma heatBathScan_uniformBoolPairDist_mulVec_spinZero :
    heatBathScan uniformBoolPairDist *ᵥ boolCoordSpinZero = (1 / 2 : ℝ) • boolCoordSpinZero := by
  ext z; rw [heatBathScan_mulVec, Fin.sum_univ_two, heatBathSite_mulVec, heatBathSite_mulVec]
  simp only [Fintype.sum_bool, siteCondDist_uniformBoolPairDist, Fintype.card_fin, Pi.smul_apply,
    smul_eq_mul, boolCoordSpinZero, Function.update_self,
    Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]; cases z 0 <;> norm_num

/-- The Dobrushin interdependence matrix of `uniformBoolPairDist` is identically zero. -/
theorem dobrushinMatrix_uniformBoolPairDist : dobrushinMatrix uniformBoolPairDist = 0 := by
  ext i j; by_cases hij : i = j <;> [ (subst hij; simp);
    (rw [dobrushinMatrix_bool_eq_sup'_abs_flip isProbDist_uniformBoolPairDist.2 hij];
     simp [siteCondDist_uniformBoolPairDist]) ]

/-- The Perron root of `dobrushinMatrix uniformBoolPairDist` is $0$. -/
theorem perronRoot_dobrushinMatrix_uniformBoolPairDist :
    Matrix.perronRoot (dobrushinMatrix uniformBoolPairDist) = 0 := by
  rw [dobrushinMatrix_uniformBoolPairDist]
  exact le_antisymm (perronRoot_le_of_row_sum_le (fun _ _ ↦ le_rfl) fun _ ↦ by simp)
    (Matrix.perronRoot_nonneg _)

/-- The random-scan heat-bath kernel of `uniformBoolPairDist` has second eigenvalue $1 / 2$. -/
theorem secondEigenvalue_heatBathScan_uniformBoolPairDist :
    (heatBathScan uniformBoolPairDist).secondEigenvalue = 1 / 2 := by
  obtain ⟨hprob, hpos⟩ := isProbDist_uniformBoolPairDist
  have hgap := one_sub_perronRoot_div_card_le_one_sub_secondEigenvalue_heatBathScan hprob hpos
  rw [perronRoot_dobrushinMatrix_uniformBoolPairDist, Fintype.card_fin] at hgap
  have hne : boolCoordSpinZero ≠ 0 := fun h ↦ by
    have := congrFun h (fun _ ↦ true); norm_num [boolCoordSpinZero] at this
  have hmean : l2Inner uniformBoolPairDist boolCoordSpinZero (fun _ ↦ 1) = 0 := by
    rw [l2Inner_def, sum_fin2_bool]
    norm_num [Fintype.sum_prod_type, Fintype.sum_bool, uniformBoolPairDist, boolCoordSpinZero]
  have := le_secondEigenvalue_of_meanZero_eigenvector (isStochasticMatrix_heatBathScan hpos)
    (isReversibleMeasure_heatBathScan _) hprob hpos hne hmean
    heatBathScan_uniformBoolPairDist_mulVec_spinZero
  norm_num at hgap; linarith

/-- Sharpness witness 1: `boolCoordSpinZero` has variance $1$ and attains equality in
`wu_dobrushin_poincare` under `uniformBoolPairDist`. -/
theorem dobrushin_poincare_uniformBoolPairDist_sharp :
    l2Inner uniformBoolPairDist boolCoordSpinZero boolCoordSpinZero -
        l2Inner uniformBoolPairDist boolCoordSpinZero (fun _ ↦ 1) ^ 2 = 1 ∧
      (1 - Matrix.perronRoot (dobrushinMatrix uniformBoolPairDist)) *
          (l2Inner uniformBoolPairDist boolCoordSpinZero boolCoordSpinZero -
            l2Inner uniformBoolPairDist boolCoordSpinZero (fun _ ↦ 1) ^ 2) =
        ∑ i : Fin 2, l2Inner uniformBoolPairDist boolCoordSpinZero
          (boolCoordSpinZero - heatBathSite uniformBoolPairDist i *ᵥ boolCoordSpinZero) := by
  have hvar : l2Inner uniformBoolPairDist boolCoordSpinZero boolCoordSpinZero -
      l2Inner uniformBoolPairDist boolCoordSpinZero (fun _ ↦ 1) ^ 2 = 1 := by
    rw [l2Inner_def, l2Inner_def, sum_fin2_bool, sum_fin2_bool]
    norm_num [Fintype.sum_prod_type, Fintype.sum_bool, uniformBoolPairDist, boolCoordSpinZero]
  refine ⟨hvar, ?_⟩
  rw [perronRoot_dobrushinMatrix_uniformBoolPairDist, hvar, sum_l2Inner_sub_heatBathSite_mulVec,
    heatBathScan_uniformBoolPairDist_mulVec_spinZero, Fintype.card_fin, l2Inner_def, sum_fin2_bool]
  norm_num [Fintype.sum_prod_type, Fintype.sum_bool, uniformBoolPairDist, boolCoordSpinZero]

/-- Coupled ferromagnetic two-spin Gibbs law ($3/8$ aligned, $1/8$ anti-aligned). -/
noncomputable def coupledBoolPairDist (z : Fin 2 → Bool) : ℝ := if z 0 = z 1 then 3 / 8 else 1 / 8

/-- Total magnetization observable $f_{\mathrm{mag}}(z) = \sigma(z_0) + \sigma(z_1)$. -/
def boolPairMagnetization (z : Fin 2 → Bool) : ℝ := (if z 0 then 1 else -1) + if z 1 then 1 else -1

/-- `coupledBoolPairDist` is a strictly positive probability distribution on `Fin 2 → Bool`. -/
theorem isProbDist_coupledBoolPairDist :
    IsProbDist coupledBoolPairDist ∧ ∀ z, 0 < coupledBoolPairDist z :=
  ⟨isProbDist_iff.mpr ⟨fun z ↦ by simp only [coupledBoolPairDist]; split_ifs <;> norm_num, by
    rw [sum_fin2_bool]; norm_num [Fintype.sum_prod_type, Fintype.sum_bool, coupledBoolPairDist]⟩,
    fun z ↦ by simp only [coupledBoolPairDist]; split_ifs <;> norm_num⟩

private lemma siteCondMass_coupledBoolPairDist (i : Fin 2) (z : Fin 2 → Bool) :
    siteCondMass coupledBoolPairDist i z = 1 / 2 := by
  rw [siteCondMass_def, Fintype.sum_bool]; rcases fin2_eq_zero_or_one i with rfl | rfl <;>
    [ (simp only [coupledBoolPairDist, Function.update_self,
         Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]; cases z 1 <;> norm_num);
      (simp only [coupledBoolPairDist, Function.update_self,
         Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]; cases z 0 <;> norm_num) ]

/-- Off-diagonal Dobrushin entries of `coupledBoolPairDist` equal $1 / 2$. -/
theorem dobrushinMatrix_coupledBoolPairDist_offDiag {i j : Fin 2} (hij : i ≠ j) :
    dobrushinMatrix coupledBoolPairDist i j = 1 / 2 := by
  rw [dobrushinMatrix_bool_eq_sup'_abs_flip isProbDist_coupledBoolPairDist.2 hij]
  have hterm (z : Fin 2 → Bool) :
      |siteCondDist coupledBoolPairDist i z true -
        siteCondDist coupledBoolPairDist i (Function.update z j (!z j)) true| = 1 / 2 := by
    simp only [siteCondDist_def, siteCondMass_coupledBoolPairDist]
    rcases fin2_eq_zero_or_one i with rfl | rfl <;> rcases fin2_eq_zero_or_one j with rfl | rfl <;>
      [ exact absurd rfl hij;
        (simp only [coupledBoolPairDist, Function.update_self,
           Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]; cases z 1 <;> norm_num);
        (simp only [coupledBoolPairDist, Function.update_self,
           Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]; cases z 0 <;> norm_num);
        exact absurd rfl hij ]
  simp [hterm]

/-- The Dobrushin matrix of `coupledBoolPairDist` has exact Perron root $1 / 2 \in (0, 1)$. -/
theorem perronRoot_dobrushinMatrix_coupledBoolPairDist :
    Matrix.perronRoot (dobrushinMatrix coupledBoolPairDist) = 1 / 2 := by
  have hrow (i : Fin 2) : ∑ j : Fin 2, dobrushinMatrix coupledBoolPairDist i j = 1 / 2 := by
    rw [Fin.sum_univ_two]; rcases fin2_eq_zero_or_one i with rfl | rfl <;>
      [ (rw [dobrushinMatrix_diag, dobrushinMatrix_coupledBoolPairDist_offDiag (by decide)];
         norm_num);
        (rw [dobrushinMatrix_coupledBoolPairDist_offDiag (by decide), dobrushinMatrix_diag];
         norm_num) ]
  exact le_antisymm
    (perronRoot_le_of_row_sum_le (dobrushinMatrix_nonneg coupledBoolPairDist) fun i ↦ (hrow i).le)
    (Matrix.le_perronRoot_of_le_rowSum (dobrushinMatrix_nonneg coupledBoolPairDist)
      (by norm_num) fun i ↦ (hrow i).ge)

private lemma heatBathScan_coupledBoolPairDist_mulVec_mag :
    heatBathScan coupledBoolPairDist *ᵥ boolPairMagnetization =
      (3 / 4 : ℝ) • boolPairMagnetization := by
  ext z; rw [heatBathScan_mulVec, Fin.sum_univ_two, heatBathSite_mulVec, heatBathSite_mulVec]
  simp only [Fintype.sum_bool, siteCondDist_def, siteCondMass_coupledBoolPairDist, Fintype.card_fin,
    Pi.smul_apply, smul_eq_mul, coupledBoolPairDist, boolPairMagnetization, Function.update_self,
    Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
    Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]; cases z 0 <;> cases z 1 <;> norm_num

/-- The random-scan heat-bath kernel of `coupledBoolPairDist` has second eigenvalue $3 / 4$. -/
theorem secondEigenvalue_heatBathScan_coupledBoolPairDist :
    (heatBathScan coupledBoolPairDist).secondEigenvalue = 3 / 4 := by
  obtain ⟨hprob, hpos⟩ := isProbDist_coupledBoolPairDist
  have hgap := one_sub_perronRoot_div_card_le_one_sub_secondEigenvalue_heatBathScan hprob hpos
  rw [perronRoot_dobrushinMatrix_coupledBoolPairDist, Fintype.card_fin] at hgap
  have hne : boolPairMagnetization ≠ 0 := fun h ↦ by
    have := congrFun h (fun _ ↦ true); norm_num [boolPairMagnetization] at this
  have hmean : l2Inner coupledBoolPairDist boolPairMagnetization (fun _ ↦ 1) = 0 := by
    rw [l2Inner_def, sum_fin2_bool]
    norm_num [Fintype.sum_prod_type, Fintype.sum_bool, coupledBoolPairDist, boolPairMagnetization]
  have := le_secondEigenvalue_of_meanZero_eigenvector (isStochasticMatrix_heatBathScan hpos)
    (isReversibleMeasure_heatBathScan _) hprob hpos hne hmean
    heatBathScan_coupledBoolPairDist_mulVec_mag
  norm_num at hgap; linarith

/-- Sharpness witness 2: `coupledBoolPairDist` has $0 < \rho(C^\mu) = 1/2 < 1$ and
`boolPairMagnetization` has variance $3 > 0$ attaining equality in `wu_dobrushin_poincare`. -/
theorem dobrushin_poincare_coupledBoolPairDist_sharp :
    0 < Matrix.perronRoot (dobrushinMatrix coupledBoolPairDist) ∧
      Matrix.perronRoot (dobrushinMatrix coupledBoolPairDist) < 1 ∧
      l2Inner coupledBoolPairDist boolPairMagnetization boolPairMagnetization -
        l2Inner coupledBoolPairDist boolPairMagnetization (fun _ ↦ 1) ^ 2 = 3 ∧
      (1 - Matrix.perronRoot (dobrushinMatrix coupledBoolPairDist)) *
          (l2Inner coupledBoolPairDist boolPairMagnetization boolPairMagnetization -
            l2Inner coupledBoolPairDist boolPairMagnetization (fun _ ↦ 1) ^ 2) =
        ∑ i : Fin 2, l2Inner coupledBoolPairDist boolPairMagnetization
          (boolPairMagnetization -
            heatBathSite coupledBoolPairDist i *ᵥ boolPairMagnetization) := by
  have hvar : l2Inner coupledBoolPairDist boolPairMagnetization boolPairMagnetization -
      l2Inner coupledBoolPairDist boolPairMagnetization (fun _ ↦ 1) ^ 2 = 3 := by
    rw [l2Inner_def, l2Inner_def, sum_fin2_bool, sum_fin2_bool]
    norm_num [Fintype.sum_prod_type, Fintype.sum_bool, coupledBoolPairDist, boolPairMagnetization]
  rw [perronRoot_dobrushinMatrix_coupledBoolPairDist]
  refine ⟨by norm_num, by norm_num, hvar, ?_⟩
  rw [hvar, sum_l2Inner_sub_heatBathSite_mulVec, heatBathScan_coupledBoolPairDist_mulVec_mag,
    Fintype.card_fin, l2Inner_def, sum_fin2_bool]
  norm_num [Fintype.sum_prod_type, Fintype.sum_bool, coupledBoolPairDist, boolPairMagnetization]
end Witnesses
end ProbabilityTheory
