module

public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling

import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Finite Mixture Identifiability and Multivariate Gaussian Mixture Identifiability

This module formalizes finite mixture identifiability (`MeasureTheory.IsIdentifiableMixtureFamily`)
for dictionaries of measures on measurable spaces and proves the Yakowitz–Spragins (1968)
identifiability theorem for finite mixtures of multivariate Gaussian distributions on
`EuclideanSpace ℝ ι` (including singular positive-semidefinite covariances, nonsingular
positive-definite covariances, diagonal positive-definite covariances, and affine location-scale
pushforwards of the standard Gaussian measure), together with positive and negative witnesses.

1. **Identifiable mixture families** (`MeasureTheory.IsIdentifiableMixtureFamily`): a dictionary
   `A: Set (Measure Ω)` is identifiable if whenever two finite positive-weight convex combinations
   of pairwise distinct components in `A` coincide as measures, the component counts agree and
   there exists a bijection matching both components and weights. We provide unfolding APIs,
   monotonicity under subset inclusion, a general linear-independence criterion via separating test
   functionals, and identifiability of Dirac point-mass families
   (`MeasureTheory.isIdentifiableMixtureFamily_dirac`).
2. **Multivariate Gaussian MGF, parameter injectivity, and Yakowitz–Spragins identifiability**:
   for `ProbabilityTheory.multivariateGaussian m S` on `EuclideanSpace ℝ ι` with `S.PosSemidef`, we
   establish the exact directional moment generating function identity
   `∫ x, exp ⟪t, x⟫_ℝ ∂N(m, S) = exp (⟪t, m⟫_ℝ + (1 / 2) * ⟪t, S t⟫_ℝ)`, injectivity of the
   parameter map `(m, S) ↦ N(m, S)`, linear independence of distinct Gaussian moment generating
   functions via open-dense directional separation and asymptotic exponential dominance along rays,
   and `MeasureTheory.isIdentifiableMixtureFamily_multivariateGaussian_posSemidef` along with its
   `PosDef`, diagonal `PosDef`, and affine `stdGaussian` specializations.
3. **Positive and negative witnesses**: concrete 2-dimensional Gaussian mixture identifiability and
   distinct-component non-vacuity on `EuclideanSpace ℝ (Fin 2)`, contrasted with failure of finite
   mixture identifiability for uniform probability measures on compact intervals `[a, b] ⊂ ℝ`
   (`MeasureTheory.not_isIdentifiableMixtureFamily_Icc_uniform`).

## Main declarations

- `MeasureTheory.IsIdentifiableMixtureFamily`, `MeasureTheory.isIdentifiableMixtureFamily_def`,
  `MeasureTheory.isIdentifiableMixtureFamily_iff`, `MeasureTheory.IsIdentifiableMixtureFamily.mono`,
  `MeasureTheory.IsIdentifiableMixtureFamily.eq_card_and_equiv`,
  `MeasureTheory.IsIdentifiableMixtureFamily.eq_card_and_equiv_of_isWeightVec`,
  `MeasureTheory.isIdentifiableMixtureFamily_empty`,
  `MeasureTheory.isIdentifiableMixtureFamily_singleton`,
  `MeasureTheory.isIdentifiableMixtureFamily_of_linearIndependent_transform`,
  `MeasureTheory.isIdentifiableMixtureFamily_dirac`.
- `MeasureTheory.integrable_exp_inner_multivariateGaussian`,
  `MeasureTheory.integral_exp_inner_multivariateGaussian`,
  `MeasureTheory.multivariateGaussian_eq_iff_of_posSemidef`,
  `MeasureTheory.injective_multivariateGaussian_posSemidef`,
  `MeasureTheory.eq_zero_of_sum_mul_exp_inner_multivariateGaussian_eq_zero`,
  `MeasureTheory.isIdentifiableMixtureFamily_multivariateGaussian_posSemidef`,
  `MeasureTheory.isIdentifiableMixtureFamily_multivariateGaussian_posDef`,
  `MeasureTheory.isIdentifiableMixtureFamily_multivariateGaussian_diagPosDef`,
  `MeasureTheory.isIdentifiableMixtureFamily_multivariateGaussian_diagonal`,
  `MeasureTheory.isIdentifiableMixtureFamily_map_affine_stdGaussian_posDef`,
  `MeasureTheory.isIdentifiableMixtureFamily_map_affine_stdGaussian_diagPosDef`.
- `MeasureTheory.isIdentifiableMixtureFamily_multivariateGaussian_fin_two`,
  `MeasureTheory.exists_distinct_multivariateGaussian_posDef_fin_two`,
  `MeasureTheory.not_isIdentifiableMixtureFamily_Icc_uniform`.

## Source correspondence

- S. J. Yakowitz and J. D. Spragins, *On the Identifiability of Finite Mixtures*, Ann. Math.
  Statist. 39 (1968), 209–214: `IsIdentifiableMixtureFamily`,
  `isIdentifiableMixtureFamily_of_linearIndependent_transform`,
  `eq_zero_of_sum_mul_exp_inner_multivariateGaussian_eq_zero`,
  `isIdentifiableMixtureFamily_multivariateGaussian_posSemidef`,
  `not_isIdentifiableMixtureFamily_Icc_uniform`.
- Companion TeX fragment:
  - `IsIdentifiableMixtureFamily`,
    `IsIdentifiableMixtureFamily.mono`, `IsIdentifiableMixtureFamily.eq_card_and_equiv`,
    `isIdentifiableMixtureFamily_dirac`.
  -
    `integral_exp_inner_multivariateGaussian`, `injective_multivariateGaussian_posSemidef`,
    `isIdentifiableMixtureFamily_multivariateGaussian_posSemidef`,
    `isIdentifiableMixtureFamily_multivariateGaussian_posDef`,
    `isIdentifiableMixtureFamily_multivariateGaussian_diagPosDef`,
    `isIdentifiableMixtureFamily_multivariateGaussian_diagonal`,
    `isIdentifiableMixtureFamily_map_affine_stdGaussian_posDef`,
    `isIdentifiableMixtureFamily_map_affine_stdGaussian_diagPosDef`.
  -
    `isIdentifiableMixtureFamily_multivariateGaussian_fin_two`,
    `exists_distinct_multivariateGaussian_posDef_fin_two`,
    `not_isIdentifiableMixtureFamily_Icc_uniform`.

## References

* Songyan Luo, Yunxin Zhang, *Minkowski-Type Wasserstein Metrics and Barycenters for
  Location-Scale Mixtures with Application to Domain Adaptation*, arXiv:2606.26482 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Matrix ProbabilityTheory Set
open scoped ENNReal InnerProductSpace NNReal Topology

namespace MeasureTheory

/-! ### 1. Identifiable Finite Mixture Families -/

section IdentifiableMixtureFamily

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A set `A : Set (Measure Ω)` of component measures forms an **identifiable mixture family** if
any two nonempty finite convex combinations with strictly positive weights of pairwise distinct
components in `A` that yield the same mixture measure have a bijection between their index sets
matching both the component measures and the mixing weights. -/
def IsIdentifiableMixtureFamily (A : Set (Measure Ω)) : Prop :=
  ∀ ⦃J₀ J₁ : ℕ⦄, 0 < J₀ → 0 < J₁ →
    ∀ ⦃μ₀ : Fin J₀ → Measure Ω⦄, Function.Injective μ₀ → (∀ j, μ₀ j ∈ A) →
    ∀ ⦃μ₁ : Fin J₁ → Measure Ω⦄, Function.Injective μ₁ → (∀ j, μ₁ j ∈ A) →
    ∀ ⦃w₀ : Fin J₀ → ℝ⦄, (∀ j, 0 < w₀ j) → ∑ j, w₀ j = 1 →
    ∀ ⦃w₁ : Fin J₁ → ℝ⦄, (∀ j, 0 < w₁ j) → ∑ j, w₁ j = 1 →
    (∑ j, ENNReal.ofReal (w₀ j) • μ₀ j) = (∑ j, ENNReal.ofReal (w₁ j) • μ₁ j) →
    ∃ e : Fin J₀ ≃ Fin J₁, ∀ j, μ₁ (e j) = μ₀ j ∧ w₁ (e j) = w₀ j

/-- Definitional equation for `MeasureTheory.IsIdentifiableMixtureFamily`. -/
theorem isIdentifiableMixtureFamily_def (A : Set (Measure Ω)) :
    IsIdentifiableMixtureFamily A =
      (∀ ⦃J₀ J₁ : ℕ⦄, 0 < J₀ → 0 < J₁ →
        ∀ ⦃μ₀ : Fin J₀ → Measure Ω⦄, Function.Injective μ₀ → (∀ j, μ₀ j ∈ A) →
        ∀ ⦃μ₁ : Fin J₁ → Measure Ω⦄, Function.Injective μ₁ → (∀ j, μ₁ j ∈ A) →
        ∀ ⦃w₀ : Fin J₀ → ℝ⦄, (∀ j, 0 < w₀ j) → ∑ j, w₀ j = 1 →
        ∀ ⦃w₁ : Fin J₁ → ℝ⦄, (∀ j, 0 < w₁ j) → ∑ j, w₁ j = 1 →
        (∑ j, ENNReal.ofReal (w₀ j) • μ₀ j) = (∑ j, ENNReal.ofReal (w₁ j) • μ₁ j) →
        ∃ e : Fin J₀ ≃ Fin J₁, ∀ j, μ₁ (e j) = μ₀ j ∧ w₁ (e j) = w₀ j) :=
  rfl

/-- Characterization of `MeasureTheory.IsIdentifiableMixtureFamily`. -/
@[grind =]
theorem isIdentifiableMixtureFamily_iff (A : Set (Measure Ω)) :
    IsIdentifiableMixtureFamily A ↔
      ∀ ⦃J₀ J₁ : ℕ⦄, 0 < J₀ → 0 < J₁ →
        ∀ ⦃μ₀ : Fin J₀ → Measure Ω⦄, Function.Injective μ₀ → (∀ j, μ₀ j ∈ A) →
        ∀ ⦃μ₁ : Fin J₁ → Measure Ω⦄, Function.Injective μ₁ → (∀ j, μ₁ j ∈ A) →
        ∀ ⦃w₀ : Fin J₀ → ℝ⦄, (∀ j, 0 < w₀ j) → ∑ j, w₀ j = 1 →
        ∀ ⦃w₁ : Fin J₁ → ℝ⦄, (∀ j, 0 < w₁ j) → ∑ j, w₁ j = 1 →
        (∑ j, ENNReal.ofReal (w₀ j) • μ₀ j) = (∑ j, ENNReal.ofReal (w₁ j) • μ₁ j) →
        ∃ e : Fin J₀ ≃ Fin J₁, ∀ j, μ₁ (e j) = μ₀ j ∧ w₁ (e j) = w₀ j :=
  Iff.rfl

/-- Subset monotonicity for `MeasureTheory.IsIdentifiableMixtureFamily`: any sub-dictionary of an
identifiable mixture family is itself identifiable. -/
theorem IsIdentifiableMixtureFamily.mono {A B : Set (Measure Ω)}
    (hB : IsIdentifiableMixtureFamily B) (hAB : A ⊆ B) :
    IsIdentifiableMixtureFamily A :=
  fun _ _ hJ₀ hJ₁ _ hμ₀_inj hμ₀_mem _ hμ₁_inj hμ₁_mem _ hw₀_pos hw₀_sum _ hw₁_pos hw₁_sum hmix ↦
    hB hJ₀ hJ₁ hμ₀_inj (fun j ↦ hAB (hμ₀_mem j)) hμ₁_inj (fun j ↦ hAB (hμ₁_mem j))
      hw₀_pos hw₀_sum hw₁_pos hw₁_sum hmix

/-- Under `MeasureTheory.IsIdentifiableMixtureFamily A`, equality of two finite positive-weight
mixtures of pairwise distinct components in `A` forces both `J₀ = J₁` and an index equivalence
`e : Fin J₀ ≃ Fin J₁` matching components and weights. -/
theorem IsIdentifiableMixtureFamily.eq_card_and_equiv {A : Set (Measure Ω)}
    (hA : IsIdentifiableMixtureFamily A) {J₀ J₁ : ℕ} (hJ₀ : 0 < J₀) (hJ₁ : 0 < J₁)
    {μ₀ : Fin J₀ → Measure Ω} (hμ₀_inj : Function.Injective μ₀) (hμ₀_mem : ∀ j, μ₀ j ∈ A)
    {μ₁ : Fin J₁ → Measure Ω} (hμ₁_inj : Function.Injective μ₁) (hμ₁_mem : ∀ j, μ₁ j ∈ A)
    {w₀ : Fin J₀ → ℝ} (hw₀_pos : ∀ j, 0 < w₀ j) (hw₀_sum : ∑ j, w₀ j = 1)
    {w₁ : Fin J₁ → ℝ} (hw₁_pos : ∀ j, 0 < w₁ j) (hw₁_sum : ∑ j, w₁ j = 1)
    (hmix : (∑ j, ENNReal.ofReal (w₀ j) • μ₀ j) = (∑ j, ENNReal.ofReal (w₁ j) • μ₁ j)) :
    J₀ = J₁ ∧ ∃ e : Fin J₀ ≃ Fin J₁, ∀ j, μ₁ (e j) = μ₀ j ∧ w₁ (e j) = w₀ j := by
  obtain ⟨e, he⟩ := hA hJ₀ hJ₁ hμ₀_inj hμ₀_mem hμ₁_inj hμ₁_mem hw₀_pos hw₀_sum hw₁_pos hw₁_sum hmix
  exact ⟨by simpa using Fintype.card_congr e, e, he⟩

/-- Variant of `MeasureTheory.IsIdentifiableMixtureFamily.eq_card_and_equiv` taking strictly
positive `MeasureTheory.IsWeightVec` hypotheses (without requiring an explicit `0 < J` binder, as
`IsWeightVec` forces nonemptiness). -/
theorem IsIdentifiableMixtureFamily.eq_card_and_equiv_of_isWeightVec {A : Set (Measure Ω)}
    (hA : IsIdentifiableMixtureFamily A) {J₀ J₁ : ℕ}
    {μ₀ : Fin J₀ → Measure Ω} (hμ₀_inj : Function.Injective μ₀) (hμ₀_mem : ∀ j, μ₀ j ∈ A)
    {μ₁ : Fin J₁ → Measure Ω} (hμ₁_inj : Function.Injective μ₁) (hμ₁_mem : ∀ j, μ₁ j ∈ A)
    {w₀ : Fin J₀ → ℝ} (hw₀_wt : IsWeightVec w₀) (hw₀_pos : ∀ j, 0 < w₀ j)
    {w₁ : Fin J₁ → ℝ} (hw₁_wt : IsWeightVec w₁) (hw₁_pos : ∀ j, 0 < w₁ j)
    (hmix : (∑ j, ENNReal.ofReal (w₀ j) • μ₀ j) = (∑ j, ENNReal.ofReal (w₁ j) • μ₁ j)) :
    J₀ = J₁ ∧ ∃ e : Fin J₀ ≃ Fin J₁, ∀ j, μ₁ (e j) = μ₀ j ∧ w₁ (e j) = w₀ j := by
  have hJ₀ : 0 < J₀ := Fin.pos_iff_nonempty.mpr hw₀_wt.nonempty
  have hJ₁ : 0 < J₁ := Fin.pos_iff_nonempty.mpr hw₁_wt.nonempty
  exact hA.eq_card_and_equiv hJ₀ hJ₁ hμ₀_inj hμ₀_mem hμ₁_inj hμ₁_mem
    hw₀_pos hw₀_wt.sum_eq_one hw₁_pos hw₁_wt.sum_eq_one hmix

/-- The empty dictionary of measures is vacuously an identifiable mixture family. -/
@[simp]
theorem isIdentifiableMixtureFamily_empty :
    IsIdentifiableMixtureFamily (∅ : Set (Measure Ω)) := by
  intro J₀ _ hJ₀ _ μ₀ _ hμ₀_mem
  exact False.elim (Set.notMem_empty _ (hμ₀_mem ⟨0, hJ₀⟩))

/-- Every singleton dictionary `{μ}` is an identifiable mixture family. -/
@[simp]
theorem isIdentifiableMixtureFamily_singleton (μ : Measure Ω) :
    IsIdentifiableMixtureFamily ({μ} : Set (Measure Ω)) := by
  intro J₀ J₁ hJ₀ hJ₁ μ₀ hμ₀_inj hμ₀_mem μ₁ hμ₁_inj hμ₁_mem w₀ _ hw₀_sum w₁ _ hw₁_sum _
  have hJ₀_eq : J₀ = 1 := by
    by_contra hne
    have hgt : 1 < J₀ := by omega
    have h01 : (⟨0, hJ₀⟩ : Fin J₀) = ⟨1, hgt⟩ :=
      hμ₀_inj ((Set.mem_singleton_iff.mp (hμ₀_mem _)).trans
        (Set.mem_singleton_iff.mp (hμ₀_mem _)).symm)
    exact absurd (congrArg Fin.val h01) (by simp)
  have hJ₁_eq : J₁ = 1 := by
    by_contra hne
    have hgt : 1 < J₁ := by omega
    have h01 : (⟨0, hJ₁⟩ : Fin J₁) = ⟨1, hgt⟩ :=
      hμ₁_inj ((Set.mem_singleton_iff.mp (hμ₁_mem _)).trans
        (Set.mem_singleton_iff.mp (hμ₁_mem _)).symm)
    exact absurd (congrArg Fin.val h01) (by simp)
  subst hJ₀_eq hJ₁_eq
  refine ⟨Equiv.refl (Fin 1), fun j ↦ ?_⟩
  fin_cases j
  simp only [Equiv.refl_apply]
  have h0 : w₀ 0 = 1 := by simpa using hw₀_sum
  have h1 : w₁ 0 = 1 := by simpa using hw₁_sum
  exact ⟨(Set.mem_singleton_iff.mp (hμ₁_mem 0)).trans
    (Set.mem_singleton_iff.mp (hμ₀_mem 0)).symm, h1.trans h0.symm⟩

private lemma sum_grouped_weights_eq [DecidableEq (Measure Ω)] {J : ℕ} {μ : Fin J → Measure Ω}
    (hμ_inj : Function.Injective μ) (s : Finset (Measure Ω))
    (hs : ∀ j, μ j ∈ s) (w : Fin J → ℝ) (Φ : Measure Ω → ℝ) :
    (∑ ν ∈ s, (∑ j with μ j = ν, w j) * Φ ν) = ∑ j, w j * Φ (μ j) := by
  have himg : Finset.univ.image μ ⊆ s := by
    intro ν hν
    rcases Finset.mem_image.mp hν with ⟨j, _, rfl⟩
    exact hs j
  rw [← Finset.sum_subset himg]
  · rw [Finset.sum_image hμ_inj.injOn]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hflt : Finset.univ.filter (fun j' ↦ μ j' = μ j) = {j} := by
      ext j'
      simp [hμ_inj.eq_iff]
    rw [hflt, Finset.sum_singleton]
  · intro ν _ hν_not_img
    have hflt : Finset.univ.filter (fun j ↦ μ j = ν) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro h_eq
      exact hν_not_img (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, h_eq⟩)
    rw [hflt, Finset.sum_empty, zero_mul]

/-- **Yakowitz–Spragins linear-independence criterion for mixture identifiability**: if `Φ` maps
measures in `A` to real functions on a test space `Θ` so that finite positive-weight mixtures in
`A` map to the corresponding weighted sums of transforms and finitely many distinct atoms in `A`
have linearly independent transforms, then `A` is an identifiable mixture family. -/
theorem isIdentifiableMixtureFamily_of_linearIndependent_transform {Θ : Type*}
    {A : Set (Measure Ω)} (Φ : Θ → Measure Ω → ℝ)
    (h_lin : ∀ ⦃J : ℕ⦄ (μ : Fin J → Measure Ω), (∀ j, μ j ∈ A) →
      ∀ (w : Fin J → ℝ), (∀ j, 0 ≤ w j) → ∀ θ : Θ,
        Φ θ (∑ j, ENNReal.ofReal (w j) • μ j) = ∑ j, w j * Φ θ (μ j))
    (h_indep : ∀ (s : Finset (Measure Ω)), (↑s : Set (Measure Ω)) ⊆ A →
      ∀ c : Measure Ω → ℝ, (∀ θ : Θ, ∑ ν ∈ s, c ν * Φ θ ν = 0) → ∀ ν ∈ s, c ν = 0) :
    IsIdentifiableMixtureFamily A := by
  classical
  intro J₀ J₁ _ _ μ₀ hμ₀_inj hμ₀_mem μ₁ hμ₁_inj hμ₁_mem w₀ hw₀_pos _ w₁ hw₁_pos _ hmix
  let s : Finset (Measure Ω) := Finset.univ.image μ₀ ∪ Finset.univ.image μ₁
  have hs_sub : (↑s : Set (Measure Ω)) ⊆ A := by
    intro ν hν
    rcases Finset.mem_union.mp hν with h₀ | h₁
    · rcases Finset.mem_image.mp h₀ with ⟨j, _, rfl⟩; exact hμ₀_mem j
    · rcases Finset.mem_image.mp h₁ with ⟨k, _, rfl⟩; exact hμ₁_mem k
  have hμ₀_s : ∀ j, μ₀ j ∈ s := fun j ↦
    Finset.mem_union_left _ (Finset.mem_image_of_mem μ₀ (Finset.mem_univ j))
  have hμ₁_s : ∀ k, μ₁ k ∈ s := fun k ↦
    Finset.mem_union_right _ (Finset.mem_image_of_mem μ₁ (Finset.mem_univ k))
  let a₀ : Measure Ω → ℝ := fun ν ↦ ∑ j with μ₀ j = ν, w₀ j
  let a₁ : Measure Ω → ℝ := fun ν ↦ ∑ k with μ₁ k = ν, w₁ k
  have ha₀_apply (j : Fin J₀) : a₀ (μ₀ j) = w₀ j := by
    have hflt : Finset.univ.filter (fun j' ↦ μ₀ j' = μ₀ j) = {j} := by
      ext j'; simp [hμ₀_inj.eq_iff]
    simp [a₀, hflt]
  have ha₁_apply (k : Fin J₁) : a₁ (μ₁ k) = w₁ k := by
    have hflt : Finset.univ.filter (fun k' ↦ μ₁ k' = μ₁ k) = {k} := by
      ext k'; simp [hμ₁_inj.eq_iff]
    simp [a₁, hflt]
  have h_diff_zero : ∀ ν ∈ s, a₀ ν - a₁ ν = 0 := by
    refine h_indep s hs_sub (fun ν ↦ a₀ ν - a₁ ν) (fun θ ↦ ?_)
    have hθ : Φ θ (∑ j, ENNReal.ofReal (w₀ j) • μ₀ j) =
        Φ θ (∑ k, ENNReal.ofReal (w₁ k) • μ₁ k) := by rw [hmix]
    rw [h_lin μ₀ hμ₀_mem w₀ (fun j ↦ (hw₀_pos j).le) θ,
      h_lin μ₁ hμ₁_mem w₁ (fun k ↦ (hw₁_pos k).le) θ,
      ← sum_grouped_weights_eq hμ₀_inj s hμ₀_s w₀ (Φ θ),
      ← sum_grouped_weights_eq hμ₁_inj s hμ₁_s w₁ (Φ θ)] at hθ
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib, hθ, sub_self]
  have h_eq : ∀ ν ∈ s, a₀ ν = a₁ ν := fun ν hν ↦ sub_eq_zero.mp (h_diff_zero ν hν)
  have hex₁ (j : Fin J₀) : ∃ k : Fin J₁, μ₁ k = μ₀ j := by
    by_contra h_none
    push Not at h_none
    have ha₁_zero : a₁ (μ₀ j) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ False.elim (h_none k (Finset.mem_filter.mp hk).2)
    have hpos : 0 < a₁ (μ₀ j) := by
      rw [← h_eq (μ₀ j) (hμ₀_s j), ha₀_apply j]
      exact hw₀_pos j
    linarith
  have hex₀ (k : Fin J₁) : ∃ j : Fin J₀, μ₀ j = μ₁ k := by
    by_contra h_none
    push Not at h_none
    have ha₀_zero : a₀ (μ₁ k) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ False.elim (h_none j (Finset.mem_filter.mp hj).2)
    have hpos : 0 < a₀ (μ₁ k) := by
      rw [h_eq (μ₁ k) (hμ₁_s k), ha₁_apply k]
      exact hw₁_pos k
    linarith
  let f : Fin J₀ → Fin J₁ := fun j ↦ (hex₁ j).choose
  have hf_spec (j : Fin J₀) : μ₁ (f j) = μ₀ j := (hex₁ j).choose_spec
  have hf_bij : Function.Bijective f := by
    refine ⟨fun j j' hff ↦ hμ₀_inj ?_, fun k ↦ ?_⟩
    · rw [← hf_spec j, hff, hf_spec j']
    · obtain ⟨j, hj⟩ := hex₀ k
      exact ⟨j, hμ₁_inj ((hf_spec j).trans hj)⟩
  refine ⟨Equiv.ofBijective f hf_bij, fun j ↦ ⟨hf_spec j, ?_⟩⟩
  change w₁ (f j) = w₀ j
  rw [← ha₁_apply (f j), hf_spec j, ← h_eq (μ₀ j) (hμ₀_s j), ha₀_apply j]

/-- On any measurable space with measurable singletons, the dictionary `Set.range Measure.dirac`
of Dirac point masses forms an identifiable finite mixture family. -/
theorem isIdentifiableMixtureFamily_dirac [MeasurableSingletonClass Ω] :
    IsIdentifiableMixtureFamily (Set.range (Measure.dirac : Ω → Measure Ω)) := by
  classical
  refine isIdentifiableMixtureFamily_of_linearIndependent_transform
    (Θ := Ω) (Φ := fun z ν ↦ (ν {z}).toReal) ?_ ?_
  · intro J μ hμ_mem w hw z
    have hfin (j : Fin J) : ENNReal.ofReal (w j) * μ j {z} ≠ ⊤ := by
      rcases hμ_mem j with ⟨x, hx⟩
      rw [← hx]
      refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
      by_cases hzx : z = x <;> simp [hzx]
    simp only [sum_apply, smul_apply, smul_eq_mul]
    rw [ENNReal.toReal_sum fun j _ ↦ hfin j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hw j)]
  · intro s hs c hc ν hν
    rcases hs hν with ⟨x, hx⟩
    rw [← hx] at hν ⊢
    have hsum_x := hc x
    rw [← Finset.add_sum_erase s _ hν] at hsum_x
    have herase : ∑ μ ∈ s.erase (Measure.dirac x), c μ * (μ {x}).toReal = 0 := by
      refine Finset.sum_eq_zero fun μ hμ ↦ ?_
      have hne : μ ≠ Measure.dirac x := (Finset.mem_erase.mp hμ).1
      rcases hs (Finset.mem_of_mem_erase hμ) with ⟨y, hy⟩
      rw [← hy] at hne ⊢
      have hxy : x ≠ y := fun h ↦ hne (congrArg Measure.dirac h.symm)
      simp [hxy]
    rw [herase, add_zero] at hsum_x
    simpa [Measure.dirac_apply] using hsum_x

end IdentifiableMixtureFamily

/-! ### 2. Multivariate Gaussian MGF, Parameter Injectivity, and Yakowitz–Spragins Theorem -/

section MultivariateGaussianIdentifiability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For every mean `m : EuclideanSpace ℝ ι`, matrix `S : Matrix ι ι ℝ`, and direction
`t : EuclideanSpace ℝ ι`, `x ↦ Real.exp ⟪t, x⟫_ℝ` is integrable under
`ProbabilityTheory.multivariateGaussian m S`. -/
theorem integrable_exp_inner_multivariateGaussian (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (t : EuclideanSpace ℝ ι) :
    Integrable (fun x ↦ Real.exp ⟪t, x⟫_ℝ) (multivariateGaussian m S) := by
  have hmem : (1 : ℝ) ∈ integrableExpSet (fun x ↦ ⟪t, x⟫_ℝ) (multivariateGaussian m S) := by
    rw [TauCeti.Probability.integrableExpSet_inner_multivariateGaussian]
    exact Set.mem_univ 1
  simpa [integrableExpSet, one_mul] using hmem

/-- **Moment generating function of `ProbabilityTheory.multivariateGaussian`**: when `S` is
positive semidefinite, `∫ x, exp ⟪t, x⟫_ℝ ∂N(m, S) = exp (⟪t, m⟫_ℝ + (1 / 2) * ⟪t, S t⟫_ℝ)`. -/
theorem integral_exp_inner_multivariateGaussian (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (t : EuclideanSpace ℝ ι) :
    ∫ x, Real.exp ⟪t, x⟫_ℝ ∂multivariateGaussian m S =
      Real.exp (⟪t, m⟫_ℝ + (1 / 2 : ℝ) * ⟪t, S.toEuclideanLin t⟫_ℝ) := by
  have h := TauCeti.Probability.mgf_inner_multivariateGaussian m t hS 1
  simpa [ProbabilityTheory.mgf, one_mul, div_eq_mul_inv] using h

/-- Two positive-semidefinite multivariate Gaussian measures on `EuclideanSpace ℝ ι` are equal if
and only if their mean vectors and covariance matrices both coincide. -/
theorem multivariateGaussian_eq_iff_of_posSemidef {m₁ m₂ : EuclideanSpace ℝ ι}
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) :
    multivariateGaussian m₁ S₁ = multivariateGaussian m₂ S₂ ↔ m₁ = m₂ ∧ S₁ = S₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hm, hS⟩ ↦ by rw [hm, hS]⟩
  · calc
      m₁ = ∫ x, x ∂multivariateGaussian m₁ S₁ := integral_id_multivariateGaussian.symm
      _ = ∫ x, x ∂multivariateGaussian m₂ S₂ := by rw [h]
      _ = m₂ := integral_id_multivariateGaussian
  · ext i j
    calc
      S₁ i j = cov[fun x ↦ x i, fun x ↦ x j; multivariateGaussian m₁ S₁] :=
        (covariance_eval_multivariateGaussian hS₁ i j).symm
      _ = cov[fun x ↦ x i, fun x ↦ x j; multivariateGaussian m₂ S₂] := by rw [h]
      _ = S₂ i j := covariance_eval_multivariateGaussian hS₂ i j

/-- The multivariate Gaussian parametrization `(m, S) ↦ ProbabilityTheory.multivariateGaussian m S`
is injective on `EuclideanSpace ℝ ι × {S : Matrix ι ι ℝ // S.PosSemidef}`. -/
theorem injective_multivariateGaussian_posSemidef :
    Function.Injective
      (fun p : EuclideanSpace ℝ ι × {S : Matrix ι ι ℝ // S.PosSemidef} ↦
        multivariateGaussian p.1 p.2.val) := by
  rintro ⟨m₁, S₁, hS₁⟩ ⟨m₂, S₂, hS₂⟩ h
  obtain ⟨rfl, hS⟩ := (multivariateGaussian_eq_iff_of_posSemidef hS₁ hS₂).mp h
  exact Prod.ext rfl (Subtype.ext hS)

end MultivariateGaussianIdentifiability

/-! #### Open-dense separation and exponential ray dominance helpers -/

section RayDominanceHelpers

private lemma isOpen_and_dense_finset_biInter {α X : Type*} [TopologicalSpace X] (P : Finset α)
    {U : α → Set X} (hU : ∀ p ∈ P, IsOpen (U p) ∧ Dense (U p)) :
    IsOpen (⋂ p ∈ P, U p) ∧ Dense (⋂ p ∈ P, U p) := by
  classical
  induction P using Finset.induction_on with
  | empty =>
      simp [isOpen_univ, dense_univ]
  | @insert a s ha ih =>
      have haU := hU a (Finset.mem_insert_self a s)
      have hsU := ih fun p hp ↦ hU p (Finset.mem_insert_of_mem hp)
      rw [Finset.set_biInter_insert]
      exact ⟨haU.1.inter hsU.1, haU.2.inter_of_isOpen_left hsU.2 haU.1⟩

private lemma isOpen_and_dense_inner_ne_zero {ι : Type*} [Fintype ι]
    {d : EuclideanSpace ℝ ι} (hd : d ≠ 0) :
    IsOpen {u : EuclideanSpace ℝ ι | ⟪u, d⟫_ℝ ≠ 0} ∧
      Dense {u : EuclideanSpace ℝ ι | ⟪u, d⟫_ℝ ≠ 0} := by
  refine ⟨isOpen_ne_fun (by fun_prop) continuous_const, Metric.dense_iff.mpr fun u ε hε ↦ ?_⟩
  by_cases hu : ⟪u, d⟫_ℝ ≠ 0
  · exact ⟨u, Metric.mem_ball_self hε, hu⟩
  · push Not at hu
    have hd_norm : 0 < ‖d‖ := norm_pos_iff.mpr hd
    let s : ℝ := ε / (2 * ‖d‖)
    have hs : 0 < s := by positivity
    refine ⟨u + s • d, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.le]
      have hcalc : s * ‖d‖ = ε / 2 := by
        dsimp [s]
        field_simp [hd_norm.ne']
      linarith
    · simp only [Set.mem_ofPred_eq, inner_add_left, real_inner_smul_left, hu, zero_add,
        real_inner_self_eq_norm_sq]
      positivity

private lemma tendsto_exp_linear_quad_atTop {a b : ℝ} (hab : a < 0 ∨ a = 0 ∧ b < 0) :
    Tendsto (fun r : ℝ ↦ Real.exp (r * b + r ^ 2 * a)) atTop (𝓝 0) := by
  refine Real.tendsto_exp_atBot.comp (Filter.tendsto_atBot.mpr fun B ↦ ?_)
  rw [Filter.eventually_atTop]
  rcases hab with ha | ⟨rfl, hb⟩
  · have hna : 0 < -a := neg_pos.mpr ha
    refine ⟨max 1 (max ((b + 1) / (-a)) (-B)), fun r hr ↦ ?_⟩
    have hr1 : 1 ≤ r := le_trans (le_max_left _ _) hr
    have hr2 : (b + 1) / (-a) ≤ r :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hr)
    have hr3 : -B ≤ r :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hr)
    have hlin : b + 1 ≤ r * (-a) := (div_le_iff₀ hna).mp hr2
    have hmul : r * (b + r * a) ≤ r * (-1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith
  · have hnb : 0 < -b := neg_pos.mpr hb
    refine ⟨(-B) / (-b), fun r hr ↦ ?_⟩
    have hlin : -B ≤ r * (-b) := (div_le_iff₀ hnb).mp hr
    linarith

private lemma tendsto_finset_sum_zero {α : Type*} (s : Finset α) {f : α → ℝ → ℝ}
    (hf : ∀ a ∈ s, Tendsto (f a) atTop (𝓝 0)) :
    Tendsto (fun r ↦ ∑ a ∈ s, f a r) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
      simp_rw [Finset.sum_insert ha]
      simpa using (hf a (Finset.mem_insert_self a t)).add
        (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

end RayDominanceHelpers

section YakowitzSpragins

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma inner_toEuclideanLin_symm {D : Matrix ι ι ℝ} (hD : D.IsSymm)
    (x y : EuclideanSpace ℝ ι) :
    ⟪x, D.toEuclideanLin y⟫_ℝ = ⟪y, D.toEuclideanLin x⟫_ℝ := by
  have hadj : LinearMap.adjoint D.toEuclideanLin = D.toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial, hD.eq]
  calc
    ⟪x, D.toEuclideanLin y⟫_ℝ = ⟪LinearMap.adjoint D.toEuclideanLin x, y⟫_ℝ :=
      (LinearMap.adjoint_inner_left D.toEuclideanLin y x).symm
    _ = ⟪D.toEuclideanLin x, y⟫_ℝ := by rw [hadj]
    _ = ⟪y, D.toEuclideanLin x⟫_ℝ := real_inner_comm _ _

private lemma exists_inner_toEuclideanLin_ne_zero {D : Matrix ι ι ℝ} (hD_symm : D.IsSymm)
    (hD_ne : D ≠ 0) :
    ∃ v : EuclideanSpace ℝ ι, ⟪v, D.toEuclideanLin v⟫_ℝ ≠ 0 := by
  by_contra h_zero
  push Not at h_zero
  apply hD_ne
  ext i j
  let ei : EuclideanSpace ℝ ι := EuclideanSpace.single i 1
  let ej : EuclideanSpace ℝ ι := EuclideanSpace.single j 1
  have hpol : ⟪ei + ej, D.toEuclideanLin (ei + ej)⟫_ℝ =
      ⟪ei, D.toEuclideanLin ei⟫_ℝ + 2 * ⟪ei, D.toEuclideanLin ej⟫_ℝ +
        ⟪ej, D.toEuclideanLin ej⟫_ℝ := by
    simp only [map_add, inner_add_left, inner_add_right]
    have hcomm := inner_toEuclideanLin_symm hD_symm ej ei
    linarith
  have hij_zero : ⟪ei, D.toEuclideanLin ej⟫_ℝ = 0 := by
    linarith [h_zero (ei + ej), h_zero ei, h_zero ej]
  have hij_val : ⟪ei, D.toEuclideanLin ej⟫_ℝ = D i j := by
    simp [ei, ej, PiLp.inner_apply, Matrix.ofLp_toLpLin, Matrix.mulVec, dotProduct]
  simp only [Matrix.zero_apply]
  exact hij_val.symm.trans hij_zero

private lemma isOpen_and_dense_quad_ne_zero {D : Matrix ι ι ℝ} (hD_symm : D.IsSymm)
    (hD_ne : D ≠ 0) :
    IsOpen {u : EuclideanSpace ℝ ι | ⟪u, D.toEuclideanLin u⟫_ℝ ≠ 0} ∧
      Dense {u : EuclideanSpace ℝ ι | ⟪u, D.toEuclideanLin u⟫_ℝ ≠ 0} := by
  refine ⟨isOpen_ne_fun (by fun_prop) continuous_const, Metric.dense_iff.mpr fun u ε hε ↦ ?_⟩
  by_cases hu : ⟪u, D.toEuclideanLin u⟫_ℝ ≠ 0
  · exact ⟨u, Metric.mem_ball_self hε, hu⟩
  · push Not at hu
    obtain ⟨v, hv_quad⟩ := exists_inner_toEuclideanLin_ne_zero hD_symm hD_ne
    have hv_ne : v ≠ 0 := fun hv0 ↦ hv_quad (by simp [hv0])
    have hv_norm : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    let s : ℝ := ε / (2 * ‖v‖)
    have hs : 0 < s := by positivity
    have hball_pos : u + s • v ∈ Metric.ball u ε := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.le]
      have hcalc : s * ‖v‖ = ε / 2 := by
        dsimp [s]
        field_simp [hv_norm.ne']
      linarith
    have hball_neg : u - s • v ∈ Metric.ball u ε := by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg hs.le]
      have hcalc : s * ‖v‖ = ε / 2 := by
        dsimp [s]
        field_simp [hv_norm.ne']
      linarith
    by_cases hpos : ⟪u + s • v, D.toEuclideanLin (u + s • v)⟫_ℝ ≠ 0
    · exact ⟨u + s • v, hball_pos, hpos⟩
    · push Not at hpos
      refine ⟨u - s • v, hball_neg, fun hneg ↦ hv_quad ?_⟩
      have hsum : ⟪u + s • v, D.toEuclideanLin (u + s • v)⟫_ℝ +
          ⟪u - s • v, D.toEuclideanLin (u - s • v)⟫_ℝ =
          2 * ⟪u, D.toEuclideanLin u⟫_ℝ + 2 * s ^ 2 * ⟪v, D.toEuclideanLin v⟫_ℝ := by
        simp only [map_add, map_sub, map_smul, inner_add_left, inner_sub_left, inner_add_right,
          inner_sub_right, real_inner_smul_left, real_inner_smul_right]
        rw [inner_toEuclideanLin_symm hD_symm v u]
        ring
      have hmul0 : 2 * s ^ 2 * ⟪v, D.toEuclideanLin v⟫_ℝ = 0 := by
        linarith [hsum, hpos, hneg, hu]
      exact (mul_eq_zero.mp hmul0).resolve_left (by positivity)

/-- **Linear independence of distinct multivariate Gaussian moment generating functions**: if
`(m k, S k)` (`k : Fin M`) are pairwise distinct with each `S k` positive semidefinite and
`∑ k, c k * exp (⟪t, m k⟫_ℝ + (1 / 2) * ⟪t, S k t⟫_ℝ) = 0` for all `t`, then every `c k = 0`. -/
theorem eq_zero_of_sum_mul_exp_inner_multivariateGaussian_eq_zero {M : ℕ}
    {m : Fin M → EuclideanSpace ℝ ι} {S : Fin M → Matrix ι ι ℝ}
    (hS : ∀ k, (S k).PosSemidef)
    (h_inj : Function.Injective (fun k ↦ (m k, S k)))
    {c : Fin M → ℝ}
    (h_sum : ∀ t : EuclideanSpace ℝ ι,
      ∑ k : Fin M,
        c k * Real.exp (⟪t, m k⟫_ℝ + (1 / 2 : ℝ) * ⟪t, (S k).toEuclideanLin t⟫_ℝ) = 0) :
    ∀ k : Fin M, c k = 0 := by
  classical
  let K : Finset (Fin M) := Finset.univ.filter (fun k ↦ c k ≠ 0)
  by_contra h_not_all
  push Not at h_not_all
  obtain ⟨k_wit, hk_wit⟩ := h_not_all
  have hK_ne : K.Nonempty := ⟨k_wit, Finset.mem_filter.mpr ⟨Finset.mem_univ k_wit, hk_wit⟩⟩
  let P : Finset (Fin M × Fin M) := (K ×ˢ K).filter (fun p ↦ p.1 ≠ p.2)
  let U : Fin M × Fin M → Set (EuclideanSpace ℝ ι) := fun p ↦
    if S p.1 = S p.2 then
      {u | ⟪u, m p.1 - m p.2⟫_ℝ ≠ 0}
    else
      {u | ⟪u, (S p.1 - S p.2).toEuclideanLin u⟫_ℝ ≠ 0}
  have hU_od : ∀ p ∈ P, IsOpen (U p) ∧ Dense (U p) := by
    intro p hp
    have hp_ne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    have hpair_ne : (m p.1, S p.1) ≠ (m p.2, S p.2) := fun h ↦ hp_ne (h_inj h)
    dsimp [U]
    split_ifs with hS_eq
    · have hm_ne : m p.1 ≠ m p.2 := fun hm_eq ↦ hpair_ne (Prod.ext hm_eq hS_eq)
      exact isOpen_and_dense_inner_ne_zero (sub_ne_zero.mpr hm_ne)
    · have hsymm₁ : (S p.1).IsSymm := by
        simpa only [Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using
          (hS p.1).isHermitian.eq
      have hsymm₂ : (S p.2).IsSymm := by
        simpa only [Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using
          (hS p.2).isHermitian.eq
      have hD_symm : (S p.1 - S p.2).IsSymm := by
        rw [Matrix.IsSymm, Matrix.transpose_sub, hsymm₁.eq, hsymm₂.eq]
      exact isOpen_and_dense_quad_ne_zero hD_symm (sub_ne_zero.mpr hS_eq)
  obtain ⟨u, hu⟩ := (isOpen_and_dense_finset_biInter P hU_od).2.nonempty
  let α : Fin M → ℝ := fun k ↦ (1 / 2 : ℝ) * ⟪u, (S k).toEuclideanLin u⟫_ℝ
  let β : Fin M → ℝ := fun k ↦ ⟪u, m k⟫_ℝ
  have h_sep : ∀ k ∈ K, ∀ l ∈ K, k ≠ l → (α k, β k) ≠ (α l, β l) := by
    intro k hk l hl hkl h_eq
    have hmemP : (k, l) ∈ P :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hk, hl⟩, hkl⟩
    have hu_kl : u ∈ U (k, l) := by
      simp only [Set.mem_iInter] at hu
      exact hu (k, l) hmemP
    have hα_eq : ⟪u, (S k).toEuclideanLin u⟫_ℝ = ⟪u, (S l).toEuclideanLin u⟫_ℝ := by
      have := congrArg Prod.fst h_eq
      dsimp [α] at this
      linarith
    have hβ_eq : ⟪u, m k⟫_ℝ = ⟪u, m l⟫_ℝ := congrArg Prod.snd h_eq
    dsimp [U] at hu_kl
    split_ifs at hu_kl with hS_eq
    · apply hu_kl
      rw [inner_sub_right, hβ_eq, sub_self]
    · apply hu_kl
      rw [map_sub Matrix.toEuclideanLin, LinearMap.sub_apply, inner_sub_right, hα_eq, sub_self]
  obtain ⟨k₁, hk₁_mem, hk₁_max⟩ := K.exists_max_image α hK_ne
  let K₁ : Finset (Fin M) := K.filter (fun k ↦ α k = α k₁)
  have hK₁_ne : K₁.Nonempty := ⟨k₁, Finset.mem_filter.mpr ⟨hk₁_mem, rfl⟩⟩
  obtain ⟨k₀, hk₀_mem₁, hk₀_max⟩ := K₁.exists_max_image β hK₁_ne
  have hk₀_mem : k₀ ∈ K := (Finset.mem_filter.mp hk₀_mem₁).1
  have hk₀_α : α k₀ = α k₁ := (Finset.mem_filter.mp hk₀_mem₁).2
  have h_dom : ∀ k ∈ K.erase k₀,
      α k - α k₀ < 0 ∨ α k - α k₀ = 0 ∧ β k - β k₀ < 0 := by
    intro k hk
    obtain ⟨hk_ne, hk_K⟩ := Finset.mem_erase.mp hk
    have hα_le : α k ≤ α k₀ := hk₀_α ▸ hk₁_max k hk_K
    by_cases hα_eq : α k = α k₀
    · right
      refine ⟨sub_eq_zero.mpr hα_eq, sub_neg.mpr ?_⟩
      have hk_K₁ : k ∈ K₁ := Finset.mem_filter.mpr ⟨hk_K, hα_eq.trans hk₀_α⟩
      have hβ_le : β k ≤ β k₀ := hk₀_max k hk_K₁
      have hβ_ne : β k ≠ β k₀ := fun hβ_eq ↦
        h_sep k hk_K k₀ hk₀_mem hk_ne (Prod.ext hα_eq hβ_eq)
      exact lt_of_le_of_ne hβ_le hβ_ne
    · left
      exact sub_neg.mpr (lt_of_le_of_ne hα_le hα_eq)
  have h_ray (r : ℝ) :
      c k₀ + ∑ k ∈ K.erase k₀, c k * Real.exp (r * (β k - β k₀) + r ^ 2 * (α k - α k₀)) = 0 := by
    have hr_sum : ∑ k ∈ K, c k * Real.exp (r * β k + r ^ 2 * α k) = 0 := by
      have hfull := h_sum (r • u)
      have hsub : K ⊆ Finset.univ := Finset.filter_subset _ _
      rw [← Finset.sum_subset hsub (fun k _ hk ↦ by
        have hck : c k = 0 := by simpa [K] using hk
        simp [hck])] at hfull
      convert hfull using 2 with k
      congr 2
      simp only [α, β, real_inner_smul_left, map_smul, real_inner_smul_right]
      ring
    have hmul := congrArg (fun z ↦ z * Real.exp (-(r * β k₀ + r ^ 2 * α k₀))) hr_sum
    simp only [zero_mul, Finset.sum_mul] at hmul
    rw [← Finset.add_sum_erase K _ hk₀_mem] at hmul
    convert hmul using 1
    congr 1
    · rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
  have h_tendsto :
      Tendsto (fun r : ℝ ↦
        c k₀ + ∑ k ∈ K.erase k₀, c k * Real.exp (r * (β k - β k₀) + r ^ 2 * (α k - α k₀)))
        atTop (𝓝 (c k₀ + 0)) := by
    refine tendsto_const_nhds.add (tendsto_finset_sum_zero (K.erase k₀) fun k hk ↦ ?_)
    simpa using (tendsto_exp_linear_quad_atTop (h_dom k hk)).const_mul (c k)
  rw [add_zero] at h_tendsto
  have h_tendsto_zero :
      Tendsto (fun r : ℝ ↦
        c k₀ + ∑ k ∈ K.erase k₀, c k * Real.exp (r * (β k - β k₀) + r ^ 2 * (α k - α k₀)))
        atTop (𝓝 0) := by
    simpa only [h_ray] using (tendsto_const_nhds (x := (0 : ℝ)) (f := atTop))
  have hck₀_zero : c k₀ = 0 := tendsto_nhds_unique h_tendsto h_tendsto_zero
  exact (Finset.mem_filter.mp hk₀_mem).2 hck₀_zero

/-- **Yakowitz–Spragins Theorem (1968)**: the family of all multivariate Gaussian distributions
`ProbabilityTheory.multivariateGaussian m S` on `EuclideanSpace ℝ ι` with positive-semidefinite
covariance matrices `S.PosSemidef` (allowing singular/degenerate components as well as
full-rank ones) forms an identifiable finite mixture family. -/
theorem isIdentifiableMixtureFamily_multivariateGaussian_posSemidef :
    IsIdentifiableMixtureFamily
      {μ : Measure (EuclideanSpace ℝ ι) |
        ∃ (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ),
          S.PosSemidef ∧ μ = multivariateGaussian m S} := by
  refine isIdentifiableMixtureFamily_of_linearIndependent_transform
    (Θ := EuclideanSpace ℝ ι)
    (Φ := fun t ν ↦ ∫ x, Real.exp ⟪t, x⟫_ℝ ∂ν) ?_ ?_
  · intro J μ hμ_mem w hw t
    have hint (j : Fin J) :
        Integrable (fun x ↦ Real.exp ⟪t, x⟫_ℝ) (ENNReal.ofReal (w j) • μ j) := by
      rcases hμ_mem j with ⟨m, S, _, hμj⟩
      rw [hμj]
      exact (integrable_exp_inner_multivariateGaussian m S t).smul_measure ENNReal.ofReal_ne_top
    rw [integral_finsetSum_measure fun j _ ↦ hint j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (hw j)]
  · intro s hs c hc ν hν
    classical
    let e : Fin s.card ≃ s := s.equivFin.symm
    have hmem_e (k : Fin s.card) : (e k : Measure (EuclideanSpace ℝ ι)) ∈
        {μ : Measure (EuclideanSpace ℝ ι) |
          ∃ (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ),
            S.PosSemidef ∧ μ = multivariateGaussian m S} :=
      hs (e k).property
    let m : Fin s.card → EuclideanSpace ℝ ι := fun k ↦ (hmem_e k).choose
    let S : Fin s.card → Matrix ι ι ℝ := fun k ↦ (hmem_e k).choose_spec.choose
    have hS_psd (k : Fin s.card) : (S k).PosSemidef :=
      (hmem_e k).choose_spec.choose_spec.1
    have hμ_eq (k : Fin s.card) :
        (e k : Measure (EuclideanSpace ℝ ι)) = multivariateGaussian (m k) (S k) :=
      (hmem_e k).choose_spec.choose_spec.2
    have h_inj : Function.Injective (fun k ↦ (m k, S k)) := by
      intro k₁ k₂ hk
      obtain ⟨hm_eq, hS_eq⟩ := Prod.mk.inj hk
      have hmeas : (e k₁ : Measure (EuclideanSpace ℝ ι)) = e k₂ := by
        rw [hμ_eq k₁, hμ_eq k₂, hm_eq, hS_eq]
      exact e.injective (Subtype.ext hmeas)
    have h_sum_fin (t : EuclideanSpace ℝ ι) :
        ∑ k : Fin s.card,
          c (e k) * Real.exp (⟪t, m k⟫_ℝ + (1 / 2 : ℝ) * ⟪t, (S k).toEuclideanLin t⟫_ℝ) = 0 := by
      have ht := hc t
      rw [← Finset.sum_attach s, Finset.attach_eq_univ,
        ← e.sum_comp (fun x : s ↦ c x.val * ∫ y, Real.exp ⟪t, y⟫_ℝ ∂x.val)] at ht
      rw [← ht]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hμ_eq k, integral_exp_inner_multivariateGaussian (m k) (hS_psd k) t]
    have h_all_zero :=
      eq_zero_of_sum_mul_exp_inner_multivariateGaussian_eq_zero hS_psd h_inj h_sum_fin
    simpa using h_all_zero (e.symm ⟨ν, hν⟩)

/-- Finite mixtures of non-degenerate multivariate Gaussian distributions (`S.PosDef`) on
`EuclideanSpace ℝ ι` are identifiable. -/
theorem isIdentifiableMixtureFamily_multivariateGaussian_posDef :
    IsIdentifiableMixtureFamily
      {μ : Measure (EuclideanSpace ℝ ι) |
        ∃ (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ),
          S.PosDef ∧ μ = multivariateGaussian m S} :=
  isIdentifiableMixtureFamily_multivariateGaussian_posSemidef.mono <| by
    rintro _ ⟨m, S, hS, rfl⟩
    exact ⟨m, S, hS.posSemidef, rfl⟩

/-- Finite mixtures of diagonal positive-definite multivariate Gaussian distributions
(`Matrix.IsDiag S ∧ S.PosDef`) on `EuclideanSpace ℝ ι` are identifiable. -/
theorem isIdentifiableMixtureFamily_multivariateGaussian_diagPosDef :
    IsIdentifiableMixtureFamily
      {μ : Measure (EuclideanSpace ℝ ι) |
        ∃ (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ),
          Matrix.IsDiag S ∧ S.PosDef ∧ μ = multivariateGaussian m S} :=
  isIdentifiableMixtureFamily_multivariateGaussian_posDef.mono <| by
    rintro _ ⟨m, S, _, hS, rfl⟩
    exact ⟨m, S, hS, rfl⟩

/-- Finite mixtures of diagonal multivariate Gaussian distributions `N(m, Matrix.diagonal d)` with
strictly positive diagonal variances `∀ i, 0 < d i` on `EuclideanSpace ℝ ι` are identifiable. -/
theorem isIdentifiableMixtureFamily_multivariateGaussian_diagonal :
    IsIdentifiableMixtureFamily
      {μ : Measure (EuclideanSpace ℝ ι) |
        ∃ (m : EuclideanSpace ℝ ι) (d : ι → ℝ),
          (∀ i, 0 < d i) ∧ μ = multivariateGaussian m (Matrix.diagonal d)} :=
  isIdentifiableMixtureFamily_multivariateGaussian_diagPosDef.mono <| by
    rintro _ ⟨m, d, hd, rfl⟩
    exact ⟨m, Matrix.diagonal d, Matrix.isDiag_diagonal d, Matrix.posDef_diagonal_iff.mpr hd, rfl⟩

/-- Finite mixtures of positive-definite affine pushforwards `x ↦ A x + b` (`A.PosDef`) of
`ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)` are identifiable. -/
theorem isIdentifiableMixtureFamily_map_affine_stdGaussian_posDef :
    IsIdentifiableMixtureFamily
      {μ : Measure (EuclideanSpace ℝ ι) |
        ∃ (b : EuclideanSpace ℝ ι) (A : Matrix ι ι ℝ),
          A.PosDef ∧
            μ = (stdGaussian (EuclideanSpace ℝ ι)).map (fun x ↦ A.toEuclideanLin x + b)} :=
  isIdentifiableMixtureFamily_multivariateGaussian_posSemidef.mono <| by
    rintro _ ⟨b, A, _, rfl⟩
    refine ⟨b, A * Aᵀ, ?_, ?_⟩
    · simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_self_mul_conjTranspose A
    · have hmap := TauCeti.Probability.map_affine_multivariateGaussian
        (0 : EuclideanSpace ℝ ι) Matrix.PosSemidef.one A b
      simpa using hmap

/-- Finite mixtures of diagonal positive-definite affine pushforwards `x ↦ A x + b`
(`Matrix.IsDiag A ∧ A.PosDef`) of `ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)` are
identifiable. -/
theorem isIdentifiableMixtureFamily_map_affine_stdGaussian_diagPosDef :
    IsIdentifiableMixtureFamily
      {μ : Measure (EuclideanSpace ℝ ι) |
        ∃ (b : EuclideanSpace ℝ ι) (A : Matrix ι ι ℝ),
          Matrix.IsDiag A ∧ A.PosDef ∧
            μ = (stdGaussian (EuclideanSpace ℝ ι)).map (fun x ↦ A.toEuclideanLin x + b)} :=
  isIdentifiableMixtureFamily_map_affine_stdGaussian_posDef.mono <| by
    rintro _ ⟨b, A, _, hA, rfl⟩
    exact ⟨b, A, hA, rfl⟩

end YakowitzSpragins

/-! ### 3. Concrete Positive and Negative Witnesses -/

section Witnesses

/-- **Concrete positive witness**: the dictionary of positive-semidefinite bivariate Gaussian
measures on `EuclideanSpace ℝ (Fin 2)` forms an identifiable finite mixture family. -/
theorem isIdentifiableMixtureFamily_multivariateGaussian_fin_two :
    IsIdentifiableMixtureFamily
      {μ : Measure (EuclideanSpace ℝ (Fin 2)) |
        ∃ (m : EuclideanSpace ℝ (Fin 2)) (S : Matrix (Fin 2) (Fin 2) ℝ),
          S.PosSemidef ∧ μ = multivariateGaussian m S} :=
  isIdentifiableMixtureFamily_multivariateGaussian_posSemidef

/-- **Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`**: there exist two distinct non-degenerate
(`PosDef`) bivariate Gaussian components whose positive-weight mixture uniquely identifies the
component count `J = 2` and components/weights up to index permutation. -/
theorem exists_distinct_multivariateGaussian_posDef_fin_two :
    ∃ (μ : Fin 2 → Measure (EuclideanSpace ℝ (Fin 2))) (w : Fin 2 → ℝ),
      Function.Injective μ ∧
      (∀ j, μ j ∈ {ν : Measure (EuclideanSpace ℝ (Fin 2)) |
        ∃ (m : EuclideanSpace ℝ (Fin 2)) (S : Matrix (Fin 2) (Fin 2) ℝ),
          S.PosDef ∧ ν = multivariateGaussian m S}) ∧
      (∀ j, 0 < w j) ∧ ∑ j, w j = 1 ∧
      ∀ (J₁ : ℕ), 0 < J₁ →
        ∀ (μ₁ : Fin J₁ → Measure (EuclideanSpace ℝ (Fin 2))), Function.Injective μ₁ →
          (∀ k, μ₁ k ∈ {ν : Measure (EuclideanSpace ℝ (Fin 2)) |
            ∃ (m : EuclideanSpace ℝ (Fin 2)) (S : Matrix (Fin 2) (Fin 2) ℝ),
              S.PosDef ∧ ν = multivariateGaussian m S}) →
        ∀ (w₁ : Fin J₁ → ℝ), (∀ k, 0 < w₁ k) → ∑ k, w₁ k = 1 →
        (∑ j, ENNReal.ofReal (w j) • μ j) = (∑ k, ENNReal.ofReal (w₁ k) • μ₁ k) →
        2 = J₁ ∧ ∃ e : Fin 2 ≃ Fin J₁, ∀ j, μ₁ (e j) = μ j ∧ w₁ (e j) = w j := by
  let m₀ : EuclideanSpace ℝ (Fin 2) := 0
  let m₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let S₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let μ : Fin 2 → Measure (EuclideanSpace ℝ (Fin 2)) :=
    ![multivariateGaussian m₀ S₀, multivariateGaussian m₁ S₀]
  let w : Fin 2 → ℝ := ![1 / 3, 2 / 3]
  have hS₀ : S₀.PosDef := Matrix.PosDef.one
  have hm_ne : m₀ ≠ m₁ := by
    intro h
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
    simp [m₀, m₁] at h0
  have hμ_inj : Function.Injective μ := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exfalso
      have := (multivariateGaussian_eq_iff_of_posSemidef hS₀.posSemidef hS₀.posSemidef).mp hij
      exact hm_ne this.1
    · exfalso
      have := (multivariateGaussian_eq_iff_of_posSemidef hS₀.posSemidef hS₀.posSemidef).mp hij
      exact hm_ne this.1.symm
    · rfl
  have hμ_mem : ∀ j, μ j ∈ {ν : Measure (EuclideanSpace ℝ (Fin 2)) |
      ∃ (m : EuclideanSpace ℝ (Fin 2)) (S : Matrix (Fin 2) (Fin 2) ℝ),
        S.PosDef ∧ ν = multivariateGaussian m S} := by
    intro j
    fin_cases j
    · exact ⟨m₀, S₀, hS₀, rfl⟩
    · exact ⟨m₁, S₀, hS₀, rfl⟩
  have hw_pos : ∀ j, 0 < w j := by
    intro j; fin_cases j <;> norm_num [w]
  have hw_sum : ∑ j, w j = 1 := by
    simp [Fin.sum_univ_two, w]
    norm_num
  refine ⟨μ, w, hμ_inj, hμ_mem, hw_pos, hw_sum, ?_⟩
  intro J₁ hJ₁ μ₁ hμ₁_inj hμ₁_mem w₁ hw₁_pos hw₁_sum hmix
  exact isIdentifiableMixtureFamily_multivariateGaussian_posDef.eq_card_and_equiv
    (by decide) hJ₁ hμ_inj hμ_mem hμ₁_inj hμ₁_mem hw_pos hw_sum hw₁_pos hw₁_sum hmix

/-- **Concrete negative non-identifiability witness**: the family of uniform probability measures
`ProbabilityTheory.cond volume (Set.Icc a b)` on non-degenerate compact intervals `[a, b] ⊂ ℝ`
(`a < b`) is **not** an identifiable mixture family, because
`volume[|Set.Icc 0 2] = (1 / 2) • volume[|Set.Icc 0 1] + (1 / 2) • volume[|Set.Icc 1 2]` equates a
1-component representation with a 2-component representation of distinct atoms. -/
theorem not_isIdentifiableMixtureFamily_Icc_uniform :
    ¬ IsIdentifiableMixtureFamily
      {μ : Measure ℝ | ∃ a b : ℝ, a < b ∧ μ = ProbabilityTheory.cond volume (Set.Icc a b)} := by
  intro hA
  let A : Set (Measure ℝ) :=
    {μ : Measure ℝ | ∃ a b : ℝ, a < b ∧ μ = ProbabilityTheory.cond volume (Set.Icc a b)}
  let μ₀ : Fin 1 → Measure ℝ := fun _ ↦ ProbabilityTheory.cond volume (Set.Icc 0 2)
  let μ₁ : Fin 2 → Measure ℝ :=
    ![ProbabilityTheory.cond volume (Set.Icc 0 1), ProbabilityTheory.cond volume (Set.Icc 1 2)]
  let w₀ : Fin 1 → ℝ := fun _ ↦ 1
  let w₁ : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hμ₀_inj : Function.Injective μ₀ := fun i j _ ↦ Subsingleton.elim i j
  have hμ₀_mem : ∀ j, μ₀ j ∈ A := fun _ ↦ ⟨0, 2, by norm_num, rfl⟩
  have h01_ne : ProbabilityTheory.cond (volume : Measure ℝ) (Set.Icc 0 1) ≠
      ProbabilityTheory.cond (volume : Measure ℝ) (Set.Icc 1 2) := by
    intro heq
    have hset := congrArg (fun ν : Measure ℝ ↦ ν (Set.Icc 0 (1 / 2))) heq
    have hinter₁ : Set.Icc (0 : ℝ) 1 ∩ Set.Icc 0 (1 / 2) = Set.Icc 0 (1 / 2) :=
      Set.inter_eq_right.mpr (Set.Icc_subset_Icc_right (by norm_num))
    have hinter₂ : Set.Icc (1 : ℝ) 2 ∩ Set.Icc 0 (1 / 2) = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨hx1, _⟩, ⟨_, hx2⟩⟩
      linarith
    simp only [ProbabilityTheory.cond_apply measurableSet_Icc, Real.volume_Icc, hinter₁, hinter₂,
      measure_empty, mul_zero] at hset
    norm_num at hset
  have hμ₁_inj : Function.Injective μ₁ := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact False.elim (h01_ne hij)
    · exact False.elim (h01_ne hij.symm)
    · rfl
  have hμ₁_mem : ∀ k, μ₁ k ∈ A := by
    intro k
    fin_cases k
    · exact ⟨0, 1, by norm_num, rfl⟩
    · exact ⟨1, 2, by norm_num, rfl⟩
  have hw₀_pos : ∀ j, 0 < w₀ j := fun _ ↦ by norm_num
  have hw₀_sum : ∑ j, w₀ j = 1 := by simp [w₀]
  have hw₁_pos : ∀ k, 0 < w₁ k := fun _ ↦ by norm_num
  have hw₁_sum : ∑ k, w₁ k = 1 := by simp [w₁]
  have hmix : (∑ j, ENNReal.ofReal (w₀ j) • μ₀ j) = (∑ k, ENNReal.ofReal (w₁ k) • μ₁ k) := by
    ext s hs
    rw [Fin.sum_univ_one, Fin.sum_univ_two]
    simp only [add_apply, smul_apply, smul_eq_mul, μ₀, μ₁, w₀, w₁, Matrix.cons_val_zero,
      Matrix.cons_val_one, ProbabilityTheory.cond_apply measurableSet_Icc, Real.volume_Icc]
    have hunion : (Set.Icc (0 : ℝ) 1 ∩ s) ∪ (Set.Icc 1 2 ∩ s) = Set.Icc 0 2 ∩ s := by
      rw [← Set.union_inter_distrib_right, Set.Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
    have haedisj : AEDisjoint (volume : Measure ℝ) (Set.Icc (0 : ℝ) 1 ∩ s) (Set.Icc 1 2 ∩ s) := by
      refine MeasureTheory.measure_mono_null (t := {(1 : ℝ)}) (fun x hx ↦ ?_) Real.volume_singleton
      exact Set.mem_singleton_iff.mpr (le_antisymm hx.1.1.2 hx.2.1.1)
    have hvol_add : volume (Set.Icc (0 : ℝ) 2 ∩ s) =
        volume (Set.Icc (0 : ℝ) 1 ∩ s) + volume (Set.Icc (1 : ℝ) 2 ∩ s) := by
      rw [← hunion, measure_union₀ (measurableSet_Icc.inter hs).nullMeasurableSet haedisj]
    have htwo_inv : (ENNReal.ofReal (2 - 0))⁻¹ = ENNReal.ofReal (1 / 2) := by
      rw [show (2 : ℝ) - 0 = 2 by norm_num, show (1 : ℝ) / 2 = 2⁻¹ by norm_num,
        ENNReal.ofReal_inv_of_pos (by norm_num)]
    have hone_zero : (ENNReal.ofReal (1 - 0))⁻¹ = 1 := by simp
    have htwo_one : (ENNReal.ofReal (2 - 1))⁻¹ = 1 := by norm_num
    rw [ENNReal.ofReal_one, one_mul, htwo_inv, hone_zero, htwo_one, one_mul, one_mul, hvol_add,
      mul_add]
  have hcard := (hA.eq_card_and_equiv (by decide) (by decide) hμ₀_inj hμ₀_mem hμ₁_inj hμ₁_mem
    hw₀_pos hw₀_sum hw₁_pos hw₁_sum hmix).1
  omega

end Witnesses

end MeasureTheory
