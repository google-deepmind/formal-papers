module

public import PaperLib.Probability.Possibility.SupIntegral
public import Mathlib.Order.Filter.Extr

/-!
# Possibilistic Profile Pushforward Calculus and Marginal Reduction

This module develops the possibilistic profile-pushforward calculus and Cartesian-product marginals
for extended-nonnegative-real (`ℝ≥0∞`) and bounded nonnegative real (`ℝ`) possibility profiles:

1. **Possibilistic pushforward and product marginals** (`ProbabilityTheory.possPushforward`,
   `ProbabilityTheory.possPushforwardReal`, `ProbabilityTheory.marginalPossibilityFst`,
   `ProbabilityTheory.marginalPossibilitySnd`, `ProbabilityTheory.marginalPossibilityFstReal`,
   `ProbabilityTheory.marginalPossibilitySndReal`): fiber-supremum profile pushforwards, Kronecker
   singleton-indicator and additive-group difference-indicator integral representations, commutation
   with `possSet` / `possSetReal` and `PossibilityMeasure.map`, normalization equivalence, and
   cylinder-set marginals.
2. **Functoriality, mode equivariance, flat profiles, and sublevel reduction**: change of variables
   under `supIntegral` / `supIntegralReal`, identity and composition functoriality, global-mode
   equivariance (`ProbabilityTheory.IsMaxOn.possPushforward`,
   `ProbabilityTheory.IsMaxOn.possPushforwardReal`), flat-profile invariance on `Set.range T` and
   under surjections, and preordered sublevel active-boundary reduction.

## Main declarations

* `ProbabilityTheory.possPushforward`, `ProbabilityTheory.possPushforwardReal`,
  `ProbabilityTheory.marginalPossibilityFst`, `ProbabilityTheory.marginalPossibilitySnd`,
  `ProbabilityTheory.marginalPossibilityFstReal`, `ProbabilityTheory.marginalPossibilitySndReal`:
  possibilistic profile pushforwards and Cartesian-product marginals.
* `ProbabilityTheory.possSet_possPushforward`, `ProbabilityTheory.possSetReal_possPushforwardReal`,
  `ProbabilityTheory.isRealPossibilityDist_possPushforwardReal_iff`,
  `ProbabilityTheory.supIntegral_possPushforward`,
  `ProbabilityTheory.supIntegralReal_possPushforwardReal`, `ProbabilityTheory.possPushforward_comp`,
  `ProbabilityTheory.possPushforwardReal_comp`: set commutation, normalization equivalence, change
  of variables, and functoriality.
* `ProbabilityTheory.IsMaxOn.possPushforward`, `ProbabilityTheory.IsMaxOn.possPushforwardReal`,
  `ProbabilityTheory.possPushforwardReal_const_of_surjective`,
  `ProbabilityTheory.possSet_preimage_Iic_eq_possPushforward_of_isMaxOn`,
  `ProbabilityTheory.possSetReal_preimage_Iic_eq_possPushforwardReal_of_isMaxOn`: global-mode
  equivariance, flat-profile invariance, and active-boundary sublevel reduction.

## References

* Oliver J. Maclaren, *Is profile likelihood a true likelihood? An argument in favor*,
  arXiv:1801.04369 (2018) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

private lemma eq_of_ofReal_eq {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : ENNReal.ofReal u = ENNReal.ofReal v) : u = v := by
  simpa [ENNReal.toReal_ofReal hu, ENNReal.toReal_ofReal hv] using congrArg ENNReal.toReal h

section PossPushforward
variable {X Y Z : Type*}

/-- **Possibilistic pushforward** (profile operator) `(T ⋆_p L)(t) := possSet L (T ⁻¹' {t})`
in `ℝ≥0∞`. -/
noncomputable def possPushforward (T : X → Y) (L : X → ℝ≥0∞) (t : Y) : ℝ≥0∞ :=
  possSet L (T ⁻¹' {t})

/-- Function-level unfolding of `possPushforward T L`. -/
theorem possPushforward_def (T : X → Y) (L : X → ℝ≥0∞) :
    possPushforward T L = fun t ↦ possSet L (T ⁻¹' {t}) := rfl

/-- Fiber-supremum formula `possPushforward T L t = sSup (L '' {x | T x = t})`. -/
theorem possPushforward_apply (T : X → Y) (L : X → ℝ≥0∞) (t : Y) :
    possPushforward T L t = sSup (L '' {x | T x = t}) := by
  rw [possPushforward, possSet_apply]; rfl

/-- Pointwise bound `L x ≤ possPushforward T L (T x)`. -/
theorem le_possPushforward_apply (T : X → Y) (L : X → ℝ≥0∞) (x : X) :
    L x ≤ possPushforward T L (T x) := le_possSet L rfl

/-- Real-valued possibilistic pushforward `(T ⋆_p L)(t) := possSetReal L (T ⁻¹' {t})`. -/
noncomputable def possPushforwardReal (T : X → Y) (L : X → ℝ) (t : Y) : ℝ :=
  possSetReal L (T ⁻¹' {t})

/-- Function-level unfolding of `possPushforwardReal T L`. -/
theorem possPushforwardReal_def (T : X → Y) (L : X → ℝ) :
    possPushforwardReal T L = fun t ↦ possSetReal L (T ⁻¹' {t}) := rfl

/-- Fiber-supremum formula `possPushforwardReal T L t = sSup (L '' {x | T x = t})`. -/
theorem possPushforwardReal_apply (T : X → Y) (L : X → ℝ) (t : Y) :
    possPushforwardReal T L t = sSup (L '' {x | T x = t}) := by
  rw [possPushforwardReal, possSetReal_apply]; rfl

/-- Bridge between `possPushforwardReal` and `possPushforward` under `ENNReal.ofReal`. -/
theorem ennreal_ofReal_possPushforwardReal (T : X → Y) {L : X → ℝ}
    (hbdd : BddAbove (Set.range L)) (t : Y) :
    ENNReal.ofReal (possPushforwardReal T L t) =
      possPushforward T (fun x ↦ ENNReal.ofReal (L x)) t :=
  ennreal_ofReal_possSetReal hbdd (T ⁻¹' {t})

/-- First coordinate marginal possibility profile `π₁ ⋆_p L` on `X₁ × X₂`. -/
noncomputable def marginalPossibilityFst {X₁ X₂ : Type*} (L : X₁ × X₂ → ℝ≥0∞) : X₁ → ℝ≥0∞ :=
  possPushforward Prod.fst L

/-- Unfolding of `marginalPossibilityFst`. -/
theorem marginalPossibilityFst_def {X₁ X₂ : Type*} (L : X₁ × X₂ → ℝ≥0∞) :
    marginalPossibilityFst L = possPushforward Prod.fst L := rfl

/-- Pointwise slice-supremum formula for `marginalPossibilityFst`. -/
theorem marginalPossibilityFst_apply {X₁ X₂ : Type*} (L : X₁ × X₂ → ℝ≥0∞) (x₁ : X₁) :
    marginalPossibilityFst L x₁ = sSup (Set.range fun x₂ ↦ L (x₁, x₂)) := by
  rw [marginalPossibilityFst_def, possPushforward_apply]
  congr 1; ext y; constructor
  · rintro ⟨⟨a, b⟩, rfl, rfl⟩; exact ⟨b, rfl⟩
  · rintro ⟨b, rfl⟩; exact ⟨(x₁, b), rfl, rfl⟩

/-- Second coordinate marginal possibility profile `π₂ ⋆_p L` on `X₁ × X₂`. -/
noncomputable def marginalPossibilitySnd {X₁ X₂ : Type*} (L : X₁ × X₂ → ℝ≥0∞) : X₂ → ℝ≥0∞ :=
  possPushforward Prod.snd L

/-- Unfolding of `marginalPossibilitySnd`. -/
theorem marginalPossibilitySnd_def {X₁ X₂ : Type*} (L : X₁ × X₂ → ℝ≥0∞) :
    marginalPossibilitySnd L = possPushforward Prod.snd L := rfl

/-- Pointwise slice-supremum formula for `marginalPossibilitySnd`. -/
theorem marginalPossibilitySnd_apply {X₁ X₂ : Type*} (L : X₁ × X₂ → ℝ≥0∞) (x₂ : X₂) :
    marginalPossibilitySnd L x₂ = sSup (Set.range fun x₁ ↦ L (x₁, x₂)) := by
  rw [marginalPossibilitySnd_def, possPushforward_apply]
  congr 1; ext y; constructor
  · rintro ⟨⟨a, b⟩, rfl, rfl⟩; exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩; exact ⟨(a, x₂), rfl, rfl⟩

/-- Real-valued first coordinate marginal possibility profile on `X₁ × X₂`. -/
noncomputable def marginalPossibilityFstReal {X₁ X₂ : Type*} (L : X₁ × X₂ → ℝ) : X₁ → ℝ :=
  possPushforwardReal Prod.fst L

/-- Unfolding of `marginalPossibilityFstReal`. -/
theorem marginalPossibilityFstReal_def {X₁ X₂ : Type*} (L : X₁ × X₂ → ℝ) :
    marginalPossibilityFstReal L = possPushforwardReal Prod.fst L := rfl

/-- Pointwise slice-supremum formula for `marginalPossibilityFstReal`. -/
theorem marginalPossibilityFstReal_apply {X₁ X₂ : Type*} (L : X₁ × X₂ → ℝ) (x₁ : X₁) :
    marginalPossibilityFstReal L x₁ = sSup (Set.range fun x₂ ↦ L (x₁, x₂)) := by
  rw [marginalPossibilityFstReal_def, possPushforwardReal_apply]
  congr 1; ext y; constructor
  · rintro ⟨⟨a, b⟩, rfl, rfl⟩; exact ⟨b, rfl⟩
  · rintro ⟨b, rfl⟩; exact ⟨(x₁, b), rfl, rfl⟩

/-- Real-valued second coordinate marginal possibility profile on `X₁ × X₂`. -/
noncomputable def marginalPossibilitySndReal {X₁ X₂ : Type*} (L : X₁ × X₂ → ℝ) : X₂ → ℝ :=
  possPushforwardReal Prod.snd L

/-- Unfolding of `marginalPossibilitySndReal`. -/
theorem marginalPossibilitySndReal_def {X₁ X₂ : Type*} (L : X₁ × X₂ → ℝ) :
    marginalPossibilitySndReal L = possPushforwardReal Prod.snd L := rfl

/-- Pointwise slice-supremum formula for `marginalPossibilitySndReal`. -/
theorem marginalPossibilitySndReal_apply {X₁ X₂ : Type*} (L : X₁ × X₂ → ℝ) (x₂ : X₂) :
    marginalPossibilitySndReal L x₂ = sSup (Set.range fun x₁ ↦ L (x₁, x₂)) := by
  rw [marginalPossibilitySndReal_def, possPushforwardReal_apply]
  congr 1; ext y; constructor
  · rintro ⟨⟨a, b⟩, rfl, rfl⟩; exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩; exact ⟨(a, x₂), rfl, rfl⟩

/-- Kronecker singleton-indicator integral representation of `possPushforward`. -/
theorem possPushforward_eq_supIntegral_indicator (T : X → Y) (L : X → ℝ≥0∞) (t : Y) :
    possPushforward T L t = supIntegral L (Set.indicator {t} 1 ∘ T) := by
  have hind : Set.indicator ({t} : Set Y) (1 : Y → ℝ≥0∞) ∘ T = (T ⁻¹' {t}).indicator 1 := by
    ext x; by_cases hx : T x = t <;> simp [hx]
  rw [hind, supIntegral_indicator_one]; rfl

/-- Decidable `ite` Kronecker-delta integral representation of `possPushforward`. -/
theorem possPushforward_eq_supIntegral_ite [DecidableEq Y] (T : X → Y) (L : X → ℝ≥0∞) (t : Y) :
    possPushforward T L t = supIntegral L (fun x ↦ if t = T x then 1 else 0) := by
  rw [possPushforward_eq_supIntegral_indicator]
  congr 1; ext x; by_cases hx : t = T x <;> simp [hx, eq_comm]

/-- Additive-group difference-indicator representation
`possPushforward T L t = supIntegral L (Set.indicator {0} 1 ∘ fun x ↦ t - T x)`. -/
theorem possPushforward_eq_supIntegral_sub_eq_zero [AddGroup Y]
    (T : X → Y) (L : X → ℝ≥0∞) (t : Y) :
    possPushforward T L t = supIntegral L (Set.indicator {0} 1 ∘ fun x ↦ t - T x) := by
  rw [possPushforward_eq_supIntegral_indicator]
  congr 1; ext x
  by_cases hx : T x = t
  · subst hx; simp
  · have hsub : t - T x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
    simp [hx, hsub]

/-- Real Kronecker singleton-indicator integral representation of `possPushforwardReal`. -/
theorem possPushforwardReal_eq_supIntegralReal_indicator (T : X → Y) {L : X → ℝ}
    (h0 : ∀ x, 0 ≤ L x) (hbdd : BddAbove (Set.range L)) (t : Y) :
    possPushforwardReal T L t = supIntegralReal L (Set.indicator {t} 1 ∘ T) := by
  have hind : Set.indicator ({t} : Set Y) (1 : Y → ℝ) ∘ T = (T ⁻¹' {t}).indicator 1 := by
    ext x; by_cases hx : T x = t <;> simp [hx]
  rw [hind, supIntegralReal_indicator_one h0 hbdd]; rfl

/-- Real decidable `ite` Kronecker-delta integral representation of `possPushforwardReal`. -/
theorem possPushforwardReal_eq_supIntegralReal_ite [DecidableEq Y] (T : X → Y) {L : X → ℝ}
    (h0 : ∀ x, 0 ≤ L x) (hbdd : BddAbove (Set.range L)) (t : Y) :
    possPushforwardReal T L t = supIntegralReal L (fun x ↦ if t = T x then 1 else 0) := by
  rw [possPushforwardReal_eq_supIntegralReal_indicator T h0 hbdd]
  congr 1; ext x; by_cases hx : t = T x <;> simp [hx, eq_comm]

/-- Real additive-group difference-indicator representation of `possPushforwardReal`. -/
theorem possPushforwardReal_eq_supIntegralReal_sub_eq_zero [AddGroup Y] (T : X → Y) {L : X → ℝ}
    (h0 : ∀ x, 0 ≤ L x) (hbdd : BddAbove (Set.range L)) (t : Y) :
    possPushforwardReal T L t = supIntegralReal L (Set.indicator {0} 1 ∘ fun x ↦ t - T x) := by
  rw [possPushforwardReal_eq_supIntegralReal_indicator T h0 hbdd]
  congr 1; ext x
  by_cases hx : T x = t
  · subst hx; simp
  · have hsub : t - T x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
    simp [hx, hsub]

/-- Exact commutation `possSet (possPushforward T L) B = possSet L (T ⁻¹' B)` between profile
pushforward and preimage set pushforward. -/
theorem possSet_possPushforward (T : X → Y) (L : X → ℝ≥0∞) (B : Set Y) :
    possSet (possPushforward T L) B = possSet L (T ⁻¹' B) := by
  apply le_antisymm
  · refine possSet_le_iff.mpr fun t ht ↦ possSet_mono L fun x hx ↦ ?_
    simpa [Set.mem_preimage] using (Set.mem_singleton_iff.mp hx) ▸ ht
  · exact possSet_le_iff.mpr fun x hx ↦
      (le_possPushforward_apply T L x).trans (le_possSet (possPushforward T L) hx)

/-- `possPushforward T` preserves global supremum normalization. -/
@[simp] theorem sSup_range_possPushforward (T : X → Y) (L : X → ℝ≥0∞) :
    sSup (Set.range (possPushforward T L)) = sSup (Set.range L) := by
  rw [← possSet_univ, possSet_possPushforward, Set.preimage_univ, possSet_univ]

/-- Pushing forward a normalized point possibility distribution preserves `IsPossibilityDist`. -/
theorem IsPossibilityDist.possPushforward {L : X → ℝ≥0∞} (hL : IsPossibilityDist L)
    (T : X → Y) : IsPossibilityDist (ProbabilityTheory.possPushforward T L) := by
  rw [isPossibilityDist_iff, sSup_range_possPushforward]; exact isPossibilityDist_iff.mp hL

/-- `possPushforward T L` is normalized if and only if `L` is normalized. -/
theorem isPossibilityDist_possPushforward_iff (T : X → Y) {L : X → ℝ≥0∞} :
    IsPossibilityDist (possPushforward T L) ↔ IsPossibilityDist L := by
  simp only [isPossibilityDist_iff, sSup_range_possPushforward]

/-- Cylinder-set identity `possSet (marginalPossibilityFst L) A₁ = possSet L (A₁ ×ˢ Set.univ)`. -/
theorem possSet_marginalPossibilityFst {X₁ X₂ : Type*} (L : X₁ × X₂ → ℝ≥0∞) (A₁ : Set X₁) :
    possSet (marginalPossibilityFst L) A₁ = possSet L (A₁ ×ˢ Set.univ) := by
  rw [marginalPossibilityFst_def, possSet_possPushforward, ← Set.prod_univ]

/-- Cylinder-set identity `possSet (marginalPossibilitySnd L) A₂ = possSet L (Set.univ ×ˢ A₂)`. -/
theorem possSet_marginalPossibilitySnd {X₁ X₂ : Type*} (L : X₁ × X₂ → ℝ≥0∞) (A₂ : Set X₂) :
    possSet (marginalPossibilitySnd L) A₂ = possSet L (Set.univ ×ˢ A₂) := by
  rw [marginalPossibilitySnd_def, possSet_possPushforward, ← Set.univ_prod]

/-- Nonnegativity of `possPushforwardReal T L` when `L` is nonnegative and bounded above. -/
theorem possPushforwardReal_nonneg (T : X → Y) {L : X → ℝ}
    (h0 : ∀ x, 0 ≤ L x) (hbdd : BddAbove (Set.range L)) (t : Y) :
    0 ≤ possPushforwardReal T L t :=
  possSetReal_nonneg h0 hbdd (T ⁻¹' {t})

/-- Upper boundedness of `Set.range (possPushforwardReal T L)` when `Set.range L` is bounded
above. -/
theorem bddAbove_range_possPushforwardReal (T : X → Y) {L : X → ℝ}
    (hbdd : BddAbove (Set.range L)) :
    BddAbove (Set.range (possPushforwardReal T L)) := by
  obtain ⟨M, hM⟩ := hbdd
  refine ⟨max M 0, ?_⟩
  rintro y ⟨t, rfl⟩
  exact (possSetReal_le_iff ⟨M, hM⟩ (le_max_right M 0)).mpr fun x _ ↦
    (hM ⟨x, rfl⟩).trans (le_max_left M 0)

/-- Nonnegativity of `marginalPossibilityFstReal L` for bounded nonnegative `L`. -/
theorem marginalPossibilityFstReal_nonneg {X₁ X₂ : Type*} {L : X₁ × X₂ → ℝ}
    (h0 : ∀ p, 0 ≤ L p) (hbdd : BddAbove (Set.range L)) (x₁ : X₁) :
    0 ≤ marginalPossibilityFstReal L x₁ :=
  possPushforwardReal_nonneg Prod.fst h0 hbdd x₁

/-- Upper boundedness of `marginalPossibilityFstReal L` for bounded-above `L`. -/
theorem bddAbove_range_marginalPossibilityFstReal {X₁ X₂ : Type*} {L : X₁ × X₂ → ℝ}
    (hbdd : BddAbove (Set.range L)) :
    BddAbove (Set.range (marginalPossibilityFstReal L)) :=
  bddAbove_range_possPushforwardReal Prod.fst hbdd

/-- Nonnegativity of `marginalPossibilitySndReal L` for bounded nonnegative `L`. -/
theorem marginalPossibilitySndReal_nonneg {X₁ X₂ : Type*} {L : X₁ × X₂ → ℝ}
    (h0 : ∀ p, 0 ≤ L p) (hbdd : BddAbove (Set.range L)) (x₂ : X₂) :
    0 ≤ marginalPossibilitySndReal L x₂ :=
  possPushforwardReal_nonneg Prod.snd h0 hbdd x₂

/-- Upper boundedness of `marginalPossibilitySndReal L` for bounded-above `L`. -/
theorem bddAbove_range_marginalPossibilitySndReal {X₁ X₂ : Type*} {L : X₁ × X₂ → ℝ}
    (hbdd : BddAbove (Set.range L)) :
    BddAbove (Set.range (marginalPossibilitySndReal L)) :=
  bddAbove_range_possPushforwardReal Prod.snd hbdd

/-- Real commutation `possSetReal (possPushforwardReal T L) B = possSetReal L (T ⁻¹' B)`. -/
theorem possSetReal_possPushforwardReal (T : X → Y) {L : X → ℝ}
    (h0 : ∀ x, 0 ≤ L x) (hbdd : BddAbove (Set.range L)) (B : Set Y) :
    possSetReal (possPushforwardReal T L) B = possSetReal L (T ⁻¹' B) := by
  apply eq_of_ofReal_eq
    (possSetReal_nonneg (possPushforwardReal_nonneg T h0 hbdd)
      (bddAbove_range_possPushforwardReal T hbdd) B)
    (possSetReal_nonneg h0 hbdd (T ⁻¹' B))
  rw [ennreal_ofReal_possSetReal (bddAbove_range_possPushforwardReal T hbdd),
    ennreal_ofReal_possSetReal hbdd, ← possSet_possPushforward]
  congr 1; ext t; exact ennreal_ofReal_possPushforwardReal T hbdd t

/-- Real cylinder-set identity for the first coordinate marginal possibility profile. -/
theorem possSetReal_marginalPossibilityFstReal {X₁ X₂ : Type*} {L : X₁ × X₂ → ℝ}
    (h0 : ∀ p, 0 ≤ L p) (hbdd : BddAbove (Set.range L)) (A₁ : Set X₁) :
    possSetReal (marginalPossibilityFstReal L) A₁ = possSetReal L (A₁ ×ˢ Set.univ) := by
  rw [marginalPossibilityFstReal_def, possSetReal_possPushforwardReal Prod.fst h0 hbdd,
    ← Set.prod_univ]

/-- Real cylinder-set identity for the second coordinate marginal possibility profile. -/
theorem possSetReal_marginalPossibilitySndReal {X₁ X₂ : Type*} {L : X₁ × X₂ → ℝ}
    (h0 : ∀ p, 0 ≤ L p) (hbdd : BddAbove (Set.range L)) (A₂ : Set X₂) :
    possSetReal (marginalPossibilitySndReal L) A₂ = possSetReal L (Set.univ ×ˢ A₂) := by
  rw [marginalPossibilitySndReal_def, possSetReal_possPushforwardReal Prod.snd h0 hbdd,
    ← Set.univ_prod]

/-- Preservation of `sSup (Set.range _)` under `possPushforwardReal`. -/
theorem sSup_range_possPushforwardReal (T : X → Y) {L : X → ℝ}
    (h0 : ∀ x, 0 ≤ L x) (hbdd : BddAbove (Set.range L)) :
    sSup (Set.range (possPushforwardReal T L)) = sSup (Set.range L) := by
  rw [← possSetReal_univ, possSetReal_possPushforwardReal T h0 hbdd, Set.preimage_univ,
    possSetReal_univ]

/-- `possPushforwardReal T` preserves `IsRealPossibilityDist`. -/
theorem IsRealPossibilityDist.possPushforwardReal {L : X → ℝ}
    (hL : IsRealPossibilityDist L) (T : X → Y) :
    IsRealPossibilityDist (ProbabilityTheory.possPushforwardReal T L) :=
  ⟨ProbabilityTheory.possPushforwardReal_nonneg T hL.nonneg hL.bddAbove,
    bddAbove_range_possPushforwardReal T hL.bddAbove,
    (sSup_range_possPushforwardReal T hL.nonneg hL.bddAbove).trans hL.sSup_range⟩

/-- For any bounded-above nonnegative real profile `L : X → ℝ`, `possPushforwardReal T L` is
normalized if and only if `L` is normalized. -/
theorem isRealPossibilityDist_possPushforwardReal_iff (T : X → Y) {L : X → ℝ}
    (h0 : ∀ x, 0 ≤ L x) (hbdd : BddAbove (Set.range L)) :
    IsRealPossibilityDist (possPushforwardReal T L) ↔ IsRealPossibilityDist L := by
  refine ⟨fun hTL ↦ ⟨h0, hbdd, ?_⟩, fun hL ↦ hL.possPushforwardReal T⟩
  rw [← sSup_range_possPushforwardReal T h0 hbdd]
  exact hTL.sSup_range

/-- Bundled `PossibilityMeasure` generated by `possPushforwardReal T L` equals the pushforward
`hL.toPossibilityMeasure.map T`. -/
theorem IsRealPossibilityDist.toPossibilityMeasure_possPushforwardReal {L : X → ℝ}
    (hL : IsRealPossibilityDist L) (T : X → Y) :
    (hL.possPushforwardReal T).toPossibilityMeasure = hL.toPossibilityMeasure.map T := by
  ext B; simp [possSetReal_possPushforwardReal T hL.nonneg hL.bddAbove]

/-- Change-of-variables formula `supIntegral (possPushforward T L) g = supIntegral L (g ∘ T)`. -/
theorem supIntegral_possPushforward (T : X → Y) (L : X → ℝ≥0∞) (g : Y → ℝ≥0∞) :
    supIntegral (possPushforward T L) g = supIntegral L (g ∘ T) := by
  apply le_antisymm
  · refine supIntegral_le_iff.mpr fun t ↦ ?_
    rw [possPushforward, ← supIntegral_indicator_one, ← supIntegral_const_mul]
    refine supIntegral_le_iff.mpr fun x ↦ ?_
    by_cases hx : T x = t
    · simpa [hx] using le_supIntegral L (g ∘ T) x
    · simp [hx]
  · exact supIntegral_le_iff.mpr fun x ↦
      (mul_le_mul_of_nonneg_left (le_possPushforward_apply T L x) zero_le).trans
        (le_supIntegral (possPushforward T L) g (T x))

/-- Real change-of-variables formula for `supIntegralReal` and `possPushforwardReal`. -/
theorem supIntegralReal_possPushforwardReal (T : X → Y) {L : X → ℝ} {g : Y → ℝ}
    (hL0 : ∀ x, 0 ≤ L x) (hLb : BddAbove (Set.range L))
    (hg0 : ∀ y, 0 ≤ g y) (hgb : BddAbove (Set.range g)) :
    supIntegralReal (possPushforwardReal T L) g = supIntegralReal L (g ∘ T) := by
  have hgT0 : ∀ x, 0 ≤ (g ∘ T) x := fun x ↦ hg0 (T x)
  have hgTb : BddAbove (Set.range (g ∘ T)) := hgb.mono (Set.range_comp_subset_range T g)
  apply eq_of_ofReal_eq
    (supIntegralReal_nonneg (possPushforwardReal_nonneg T hL0 hLb)
      (bddAbove_range_possPushforwardReal T hLb) hg0 hgb)
    (supIntegralReal_nonneg hL0 hLb hgT0 hgTb)
  rw [ennreal_ofReal_supIntegralReal (possPushforwardReal_nonneg T hL0 hLb)
    (bddAbove_range_possPushforwardReal T hLb) hg0 hgb,
    ennreal_ofReal_supIntegralReal hL0 hLb hgT0 hgTb]
  have hcomp : (fun x ↦ ENNReal.ofReal ((g ∘ T) x)) = (fun y ↦ ENNReal.ofReal (g y)) ∘ T := rfl
  rw [hcomp, ← supIntegral_possPushforward T (fun x ↦ ENNReal.ofReal (L x))
    (fun y ↦ ENNReal.ofReal (g y))]
  congr 1; ext t; exact ennreal_ofReal_possPushforwardReal T hLb t

/-- Identity functoriality `possPushforward id L = L`. -/
@[simp] theorem possPushforward_id (L : X → ℝ≥0∞) : possPushforward id L = L := by
  ext x; simp [possPushforward_def]

/-- Composition functoriality
`possPushforward (S ∘ T) L = possPushforward S (possPushforward T L)`. -/
theorem possPushforward_comp (S : Y → Z) (T : X → Y) (L : X → ℝ≥0∞) :
    possPushforward (S ∘ T) L = possPushforward S (possPushforward T L) := by
  ext z; rw [possPushforward, possPushforward, Set.preimage_comp, possSet_possPushforward]

/-- Real identity functoriality `possPushforwardReal id L = L`. -/
@[simp] theorem possPushforwardReal_id (L : X → ℝ) : possPushforwardReal id L = L := by
  ext x; simp [possPushforwardReal_def]

/-- Real composition functoriality for bounded nonnegative profiles `L : X → ℝ`. -/
theorem possPushforwardReal_comp (S : Y → Z) (T : X → Y) {L : X → ℝ}
    (h0 : ∀ x, 0 ≤ L x) (hbdd : BddAbove (Set.range L)) :
    possPushforwardReal (S ∘ T) L = possPushforwardReal S (possPushforwardReal T L) := by
  ext z
  rw [possPushforwardReal, possPushforwardReal, Set.preimage_comp,
    possSetReal_possPushforwardReal T h0 hbdd]

/-- Value preservation at the image `T x₀` of a global mode `x₀` of `L : X → ℝ≥0∞`. -/
theorem possPushforward_apply_eq_of_isMaxOn {L : X → ℝ≥0∞} {x₀ : X}
    (hx : IsMaxOn L Set.univ x₀) (T : X → Y) :
    possPushforward T L (T x₀) = L x₀ :=
  le_antisymm (possSet_le_iff.mpr fun x _ ↦ hx (Set.mem_univ x)) (le_possPushforward_apply T L x₀)

/-- Global-mode equivariance: if `x₀` maximizes `L` on `Set.univ`, then `T x₀` maximizes
`possPushforward T L` on `Set.univ`. -/
theorem IsMaxOn.possPushforward {L : X → ℝ≥0∞} {x₀ : X}
    (hx : IsMaxOn L Set.univ x₀) (T : X → Y) :
    IsMaxOn (ProbabilityTheory.possPushforward T L) Set.univ (T x₀) := by
  intro t _
  rw [possPushforward_apply_eq_of_isMaxOn hx T]
  exact possSet_le_iff.mpr fun x _ ↦ hx (Set.mem_univ x)

/-- Real value preservation at `T x₀` for a global mode `x₀` of bounded nonnegative `L : X → ℝ`. -/
theorem possPushforwardReal_apply_eq_of_isMaxOn {L : X → ℝ} {x₀ : X}
    (h0 : ∀ x, 0 ≤ L x) (hbdd : BddAbove (Set.range L))
    (hx : IsMaxOn L Set.univ x₀) (T : X → Y) :
    possPushforwardReal T L (T x₀) = L x₀ :=
  le_antisymm ((possSetReal_le_iff hbdd (h0 x₀)).mpr fun x _ ↦ hx (Set.mem_univ x))
    (le_possSetReal hbdd (rfl : T x₀ = T x₀))

/-- Real global-mode equivariance under `possPushforwardReal T`. -/
theorem IsMaxOn.possPushforwardReal {L : X → ℝ} {x₀ : X}
    (h0 : ∀ x, 0 ≤ L x) (hbdd : BddAbove (Set.range L))
    (hx : IsMaxOn L Set.univ x₀) (T : X → Y) :
    IsMaxOn (ProbabilityTheory.possPushforwardReal T L) Set.univ (T x₀) := by
  intro t _
  rw [possPushforwardReal_apply_eq_of_isMaxOn h0 hbdd hx T]
  exact (possSetReal_le_iff hbdd (h0 x₀)).mpr fun x _ ↦ hx (Set.mem_univ x)

/-- Pushing forward a flat profile `fun _ ↦ c` evaluates to `c` on `Set.range T`. -/
theorem possPushforward_const_of_mem_range {T : X → Y} {t : Y}
    (ht : t ∈ Set.range T) (c : ℝ≥0∞) :
    possPushforward T (fun _ ↦ c) t = c := by
  obtain ⟨x₀, rfl⟩ := ht
  exact le_antisymm (possSet_le_iff.mpr fun _ _ ↦ le_rfl)
    (le_possPushforward_apply T (fun _ ↦ c) x₀)

/-- Pushing forward a flat profile `fun _ ↦ c` evaluates to `0` outside `Set.range T`. -/
theorem possPushforward_const_of_notMem_range {T : X → Y} {t : Y}
    (ht : t ∉ Set.range T) (c : ℝ≥0∞) :
    possPushforward T (fun _ ↦ c) t = 0 := by
  have hemp : T ⁻¹' ({t} : Set Y) = ∅ := Set.eq_empty_of_forall_notMem fun x hx ↦ ht ⟨x, hx⟩
  rw [possPushforward, hemp, possSet_empty]

/-- Surjectivity of `T` preserves flat possibility profiles `fun _ ↦ c` globally on `Y`. -/
theorem possPushforward_const_of_surjective {T : X → Y}
    (hT : Function.Surjective T) (c : ℝ≥0∞) :
    possPushforward T (fun _ ↦ c) = fun _ ↦ c := by
  ext t; exact possPushforward_const_of_mem_range (hT t) c

/-- Real flat-profile evaluation on `Set.range T`. -/
theorem possPushforwardReal_const_of_mem_range {T : X → Y} {t : Y}
    (ht : t ∈ Set.range T) (c : ℝ) :
    possPushforwardReal T (fun _ ↦ c) t = c := by
  obtain ⟨x₀, rfl⟩ := ht
  rw [possPushforwardReal_apply]
  have himg : ((fun _ : X ↦ c) '' {x : X | T x = T x₀}) = {c} := by
    ext y; constructor
    · rintro ⟨_, _, rfl⟩; exact rfl
    · rintro rfl; exact ⟨x₀, rfl, rfl⟩
  rw [himg, csSup_singleton]

/-- Real flat-profile evaluation outside `Set.range T`. -/
theorem possPushforwardReal_const_of_notMem_range {T : X → Y} {t : Y}
    (ht : t ∉ Set.range T) (c : ℝ) :
    possPushforwardReal T (fun _ ↦ c) t = 0 := by
  have hemp : T ⁻¹' ({t} : Set Y) = ∅ := Set.eq_empty_of_forall_notMem fun x hx ↦ ht ⟨x, hx⟩
  rw [possPushforwardReal, hemp, possSetReal_empty]

/-- Surjectivity of `T` preserves real flat profiles `fun _ ↦ c` globally on `Y`. -/
theorem possPushforwardReal_const_of_surjective {T : X → Y}
    (hT : Function.Surjective T) (c : ℝ) :
    possPushforwardReal T (fun _ ↦ c) = fun _ ↦ c := by
  ext t; exact possPushforwardReal_const_of_mem_range (hT t) c

/-- Sublevel inequality-constraint reduction `possSet L {x | T x ≤ t} =
possSet (possPushforward T L) (Set.Iic t)` on a preordered codomain. -/
theorem possSet_preimage_Iic [Preorder Y] (T : X → Y) (L : X → ℝ≥0∞) (t : Y) :
    possSet L {x | T x ≤ t} = possSet (possPushforward T L) (Set.Iic t) :=
  (possSet_possPushforward T L (Set.Iic t)).symm

/-- Equality fiber possibility is bounded above by sublevel possibility:
`possPushforward T L t ≤ possSet L {x | T x ≤ t}`. -/
theorem possPushforward_le_possSet_preimage_Iic [Preorder Y] (T : X → Y) (L : X → ℝ≥0∞) (t : Y) :
    possPushforward T L t ≤ possSet L {x | T x ≤ t} := by
  rw [possSet_preimage_Iic]; exact le_possSet (possPushforward T L) le_rfl

/-- Active-boundary equality reduction: if a sublevel maximizer `x₀` of `L` on `{x | T x ≤ t}`
satisfies `T x₀ = t`, then `possSet L {x | T x ≤ t} = possPushforward T L t`. -/
theorem possSet_preimage_Iic_eq_possPushforward_of_isMaxOn [Preorder Y]
    (T : X → Y) {L : X → ℝ≥0∞} {t : Y} {x₀ : X}
    (hmax : IsMaxOn L {x | T x ≤ t} x₀) (hact : T x₀ = t) :
    possSet L {x | T x ≤ t} = possPushforward T L t := by
  apply le_antisymm
  · refine possSet_le_iff.mpr fun x hx ↦ (hmax hx).trans ?_
    rw [← hact]; exact le_possPushforward_apply T L x₀
  · exact possPushforward_le_possSet_preimage_Iic T L t

/-- Real sublevel inequality-constraint reduction on `[Preorder Y]`. -/
theorem possSetReal_preimage_Iic [Preorder Y] (T : X → Y) {L : X → ℝ}
    (h0 : ∀ x, 0 ≤ L x) (hbdd : BddAbove (Set.range L)) (t : Y) :
    possSetReal L {x | T x ≤ t} = possSetReal (possPushforwardReal T L) (Set.Iic t) :=
  (possSetReal_possPushforwardReal T h0 hbdd (Set.Iic t)).symm

/-- Real boundary fiber bound `possPushforwardReal T L t ≤ possSetReal L {x | T x ≤ t}`. -/
theorem possPushforwardReal_le_possSetReal_preimage_Iic [Preorder Y] (T : X → Y) {L : X → ℝ}
    (h0 : ∀ x, 0 ≤ L x) (hbdd : BddAbove (Set.range L)) (t : Y) :
    possPushforwardReal T L t ≤ possSetReal L {x | T x ≤ t} := by
  rw [possSetReal_preimage_Iic T h0 hbdd]
  exact le_possSetReal (bddAbove_range_possPushforwardReal T hbdd) le_rfl

/-- Real active-boundary equality reduction on `[Preorder Y]`. -/
theorem possSetReal_preimage_Iic_eq_possPushforwardReal_of_isMaxOn [Preorder Y]
    (T : X → Y) {L : X → ℝ} (h0 : ∀ x, 0 ≤ L x) (hbdd : BddAbove (Set.range L))
    {t : Y} {x₀ : X} (hmax : IsMaxOn L {x | T x ≤ t} x₀) (hact : T x₀ = t) :
    possSetReal L {x | T x ≤ t} = possPushforwardReal T L t := by
  apply le_antisymm
  · refine (possSetReal_le_iff hbdd (possPushforwardReal_nonneg T h0 hbdd t)).mpr fun x hx ↦ ?_
    exact (hmax hx).trans (hact ▸ le_possSetReal hbdd (rfl : T x₀ = T x₀))
  · exact possPushforwardReal_le_possSetReal_preimage_Iic T h0 hbdd t

end PossPushforward

end ProbabilityTheory
