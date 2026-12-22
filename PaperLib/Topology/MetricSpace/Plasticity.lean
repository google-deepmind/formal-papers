module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Metric Plasticity, Strong Plasticity, and Plasticity Moduli

This module develops the functorial calculus of noncontractive maps and metric expansions between
pseudometric and metric spaces, qualitative expand-contract plasticity (`IsECPlasticPair`,
`IsECPlasticSpace`) and strong plasticity (`IsStronglyPlasticPair`, `IsStronglyPlasticSpace`),
quantitative plasticity moduli (`plasticityModulus`, `strongPlasticityModulus`) valued in `ℝ≥0∞`,
uniform expand-contract and uniform strong plasticity (`IsUniformlyECPlasticPair`,
`IsUniformlyStronglyPlasticPair`, `IsUniformlyECPlasticSpace`, `IsUniformlyStronglyPlasticSpace`),
strong plasticity of finite metric spaces, and expand-contract plasticity of closed balls in real
inner product spaces alongside failure of expand-contract plasticity on the Euclidean line `ℝ`.

All results in this module are proved under standard Lean axioms.

## Main declarations

- `Metric.IsNoncontractive`, `Metric.IsMetricExpansion`: noncontractive maps and metric expansions
  between pseudometric spaces, with composition, `1`-Lipschitz isometry characterization,
  injectivity on metric domains, and equal-cardinality finite bijectivity.
- `Metric.IsECPlasticPair`, `Metric.IsStronglyPlasticPair`, `Metric.IsECPlasticSpace`,
  `Metric.IsStronglyPlasticSpace`: qualitative expand-contract and strong plasticity for pairs and
  single pseudometric spaces, expand-contract reformulations, subsingleton base cases,
  invariance under `IsometryEquiv`, and strong plasticity of finite metric spaces.
- `Metric.IsAdmissiblePlasticityDefect`, `Metric.IsAdmissibleStrongPlasticityDefect`,
  `Metric.plasticityModulus`, `Metric.strongPlasticityModulus`: quantitative contraction defects
  and `[0, ∞]`-valued plasticity moduli, lower/upper bound helpers, monotonicity, positivity
  criteria, degenerate `⊤` regimes, and isometric invariance.
- `Metric.IsUniformlyECPlasticPair`, `Metric.IsUniformlyStronglyPlasticPair`,
  `Metric.IsUniformlyECPlasticSpace`, `Metric.IsUniformlyStronglyPlasticSpace`: uniform plasticity
  predicates and their implication hierarchy over qualitative plasticity.
- `Metric.isECPlasticSpace_closedBall_of_innerProductSpace`, `Metric.not_isECPlasticSpace_real`:
  expand-contract plasticity of every closed ball in a real inner product space, contrasted with
  non-plasticity of `ℝ`.

## References

* Vladimir Kadets, Olesia Zavarzina, *Plastic pairs of metric spaces*, arXiv:2301.06589 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open Function Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace Metric

/-! ### Noncontractive mappings and metric expansions -/

section NoncontractivePseudoMetric
variable {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]

/-- A map `f : X → Y` between pseudometric spaces is noncontractive if it preserves or increases
every pairwise distance: `dist x₁ x₂ ≤ dist (f x₁) (f x₂)` for all `x₁, x₂ : X`. -/
def IsNoncontractive (f : X → Y) : Prop :=
  ∀ x₁ x₂ : X, dist x₁ x₂ ≤ dist (f x₁) (f x₂)

theorem isNoncontractive_def (f : X → Y) :
    IsNoncontractive f ↔ ∀ x₁ x₂ : X, dist x₁ x₂ ≤ dist (f x₁) (f x₂) := Iff.rfl

theorem isNoncontractive_iff {f : X → Y} :
    IsNoncontractive f ↔ ∀ x₁ x₂ : X, dist x₁ x₂ ≤ dist (f x₁) (f x₂) := Iff.rfl

/-- A map `f : X → Y` between pseudometric spaces is a metric expansion if it is noncontractive
and strictly increases the distance between at least one pair of points. -/
def IsMetricExpansion (f : X → Y) : Prop :=
  IsNoncontractive f ∧ ∃ a b : X, dist a b < dist (f a) (f b)

theorem isMetricExpansion_def (f : X → Y) :
    IsMetricExpansion f ↔ IsNoncontractive f ∧ ∃ a b : X, dist a b < dist (f a) (f b) := Iff.rfl

theorem isMetricExpansion_iff {f : X → Y} :
    IsMetricExpansion f ↔ IsNoncontractive f ∧ ∃ a b : X, dist a b < dist (f a) (f b) := Iff.rfl

/-- Every metric expansion is noncontractive. -/
theorem IsMetricExpansion.isNoncontractive {f : X → Y} (hf : IsMetricExpansion f) :
    IsNoncontractive f := hf.1

/-- Every metric expansion strictly increases the distance between at least one pair of points. -/
theorem IsMetricExpansion.exists_lt {f : X → Y} (hf : IsMetricExpansion f) :
    ∃ a b : X, dist a b < dist (f a) (f b) := hf.2

/-- Every isometric embedding between pseudometric spaces is noncontractive. -/
theorem isNoncontractive_of_isometry {f : X → Y} (hf : Isometry f) :
    IsNoncontractive f := fun x₁ x₂ ↦ (hf.dist_eq x₁ x₂).ge

/-- The identity map on a pseudometric space is noncontractive. -/
@[simp] theorem IsNoncontractive.id : IsNoncontractive (id : X → X) :=
  isNoncontractive_of_isometry isometry_id

/-- The composite `g ∘ f` of two noncontractive maps is noncontractive. -/
theorem IsNoncontractive.comp {g : Y → Z} {f : X → Y}
    (hg : IsNoncontractive g) (hf : IsNoncontractive f) : IsNoncontractive (g ∘ f) :=
  fun x₁ x₂ ↦ (hf x₁ x₂).trans (hg (f x₁) (f x₂))

/-- A map between pseudometric spaces is an isometric embedding if and only if it is both
noncontractive and `1`-Lipschitz. -/
theorem isometry_iff_isNoncontractive_and_lipschitzWith_one {f : X → Y} :
    Isometry f ↔ IsNoncontractive f ∧ LipschitzWith 1 f := by
  refine ⟨fun hf ↦ ⟨isNoncontractive_of_isometry hf, hf.lipschitzWith⟩,
    fun ⟨hnc, hlip⟩ x₁ x₂ ↦ ?_⟩
  refine le_antisymm (by simpa using hlip x₁ x₂) ?_
  simpa only [edist_dist] using ENNReal.ofReal_le_ofReal (hnc x₁ x₂)

/-- A noncontractive map fails to be an isometric embedding if and only if it is a metric
expansion. -/
theorem IsNoncontractive.not_isometry_iff_isMetricExpansion {f : X → Y}
    (hf : IsNoncontractive f) : ¬ Isometry f ↔ IsMetricExpansion f := by
  rw [isometry_iff_dist_eq, isMetricExpansion_iff]
  push Not
  refine ⟨fun ⟨a, b, hne⟩ ↦ ⟨hf, a, b, lt_of_le_of_ne (hf a b) hne.symm⟩, ?_⟩
  rintro ⟨-, a, b, hlt⟩
  exact ⟨a, b, hlt.ne'⟩

/-- A map between pseudometric spaces is a metric expansion if and only if it is noncontractive
and not an isometric embedding. -/
theorem isMetricExpansion_iff_isNoncontractive_and_not_isometry {f : X → Y} :
    IsMetricExpansion f ↔ IsNoncontractive f ∧ ¬ Isometry f :=
  ⟨fun h ↦ ⟨h.isNoncontractive, h.isNoncontractive.not_isometry_iff_isMetricExpansion.mpr h⟩,
    fun ⟨hf, hni⟩ ↦ hf.not_isometry_iff_isMetricExpansion.mp hni⟩

end NoncontractivePseudoMetric

section NoncontractiveMetric
variable {X Y : Type*} [MetricSpace X] [PseudoMetricSpace Y]

/-- Every noncontractive map from a metric space into a pseudometric space is injective. -/
theorem IsNoncontractive.injective {f : X → Y} (hf : IsNoncontractive f) : Injective f := by
  intro x₁ x₂ hfx
  exact dist_le_zero.mp (by simpa [hfx] using hf x₁ x₂)

/-- Every metric expansion from a metric space into a pseudometric space is injective. -/
theorem IsMetricExpansion.injective {f : X → Y} (hf : IsMetricExpansion f) : Injective f :=
  hf.isNoncontractive.injective

/-- Every noncontractive map from a finite metric space into a finite pseudometric space of equal
cardinality is bijective. -/
theorem IsNoncontractive.bijective_of_card_eq [Fintype X] [Fintype Y] {f : X → Y}
    (hf : IsNoncontractive f) (hcard : Fintype.card X = Fintype.card Y) : Bijective f :=
  (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf.injective, hcard⟩

/-- Every metric expansion from a finite metric space into a finite pseudometric space of equal
cardinality is bijective. -/
theorem IsMetricExpansion.bijective_of_card_eq [Fintype X] [Fintype Y] {f : X → Y}
    (hf : IsMetricExpansion f) (hcard : Fintype.card X = Fintype.card Y) : Bijective f :=
  hf.isNoncontractive.bijective_of_card_eq hcard

end NoncontractiveMetric

/-! ### Qualitative plasticity for spaces and pairs -/

section QualitativePlasticityDefs
variable (X Y : Type*) [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- A pair `(X, Y)` of pseudometric spaces is expand-contract plastic (EC-plastic) if every
noncontractive bijection `f : X → Y` is an isometry. -/
def IsECPlasticPair : Prop := ∀ f : X → Y, Bijective f → IsNoncontractive f → Isometry f

theorem isECPlasticPair_def :
    IsECPlasticPair X Y ↔ ∀ f : X → Y, Bijective f → IsNoncontractive f → Isometry f := Iff.rfl

/-- A pair `(X, Y)` of pseudometric spaces is strongly plastic if every noncontractive map
`f : X → Y` is an isometric embedding. -/
def IsStronglyPlasticPair : Prop := ∀ f : X → Y, IsNoncontractive f → Isometry f

theorem isStronglyPlasticPair_def :
    IsStronglyPlasticPair X Y ↔ ∀ f : X → Y, IsNoncontractive f → Isometry f := Iff.rfl

/-- A pseudometric space `X` is expand-contract plastic (EC-plastic) if `(X, X)` is an EC-plastic
pair. -/
def IsECPlasticSpace : Prop := IsECPlasticPair X X

theorem isECPlasticSpace_def : IsECPlasticSpace X ↔ IsECPlasticPair X X := Iff.rfl

/-- A pseudometric space `X` is strongly plastic if `(X, X)` is a strongly plastic pair. -/
def IsStronglyPlasticSpace : Prop := IsStronglyPlasticPair X X

theorem isStronglyPlasticSpace_def : IsStronglyPlasticSpace X ↔ IsStronglyPlasticPair X X :=
  Iff.rfl

end QualitativePlasticityDefs

section QualitativePlasticity
variable {X Y X' Y' : Type*}
  [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace X'] [PseudoMetricSpace Y']

theorem isECPlasticPair_iff :
    IsECPlasticPair X Y ↔ ∀ f : X → Y, Bijective f → IsNoncontractive f → Isometry f := Iff.rfl

theorem isStronglyPlasticPair_iff :
    IsStronglyPlasticPair X Y ↔ ∀ f : X → Y, IsNoncontractive f → Isometry f := Iff.rfl

@[simp, grind =] theorem isECPlasticSpace_iff_isECPlasticPair :
    IsECPlasticSpace X ↔ IsECPlasticPair X X := Iff.rfl

theorem isECPlasticSpace_iff :
    IsECPlasticSpace X ↔ ∀ f : X → X, Bijective f → IsNoncontractive f → Isometry f := Iff.rfl

@[simp, grind =] theorem isStronglyPlasticSpace_iff_isStronglyPlasticPair :
    IsStronglyPlasticSpace X ↔ IsStronglyPlasticPair X X := Iff.rfl

theorem isStronglyPlasticSpace_iff :
    IsStronglyPlasticSpace X ↔ ∀ f : X → X, IsNoncontractive f → Isometry f := Iff.rfl

/-- A pair `(X, Y)` of pseudometric spaces is EC-plastic if and only if every bijection `f : X → Y`
that strictly increases some pairwise distance also strictly decreases some pairwise distance. -/
theorem isECPlasticPair_iff_exists_lt :
    IsECPlasticPair X Y ↔
      ∀ f : X → Y, Bijective f →
        (∃ x y : X, dist x y < dist (f x) (f y)) →
        ∃ x' y' : X, dist (f x') (f y') < dist x' y' := by
  constructor
  · intro h f hbij ⟨x, y, hxy⟩
    by_contra! hnc
    exact hxy.ne' ((h f hbij hnc).dist_eq x y)
  · intro h f hbij hnc
    refine Isometry.of_dist_eq fun x y ↦ le_antisymm ?_ (hnc x y)
    by_contra! hlt
    obtain ⟨x', y', hcontr⟩ := h f hbij ⟨x, y, hlt⟩
    exact (hnc x' y').not_gt hcontr

/-- A pseudometric space `X` is EC-plastic if and only if every self-bijection `f : X → X` that
strictly increases some pairwise distance also strictly decreases some pairwise distance. -/
theorem isECPlasticSpace_iff_exists_lt :
    IsECPlasticSpace X ↔
      ∀ f : X → X, Bijective f →
        (∃ x y : X, dist x y < dist (f x) (f y)) →
        ∃ x' y' : X, dist (f x') (f y') < dist x' y' :=
  isECPlasticSpace_iff_isECPlasticPair.trans isECPlasticPair_iff_exists_lt

/-- A pair `(X, Y)` of pseudometric spaces is strongly plastic if and only if there exists no
metric expansion `f : X → Y`. -/
theorem isStronglyPlasticPair_iff_not_exists_isMetricExpansion :
    IsStronglyPlasticPair X Y ↔ ¬ ∃ f : X → Y, IsMetricExpansion f := by
  simp only [isStronglyPlasticPair_iff, isMetricExpansion_iff_isNoncontractive_and_not_isometry]
  push Not
  rfl

/-- A pseudometric space `X` is strongly plastic if and only if there exists no metric expansion
`f : X → X`. -/
theorem isStronglyPlasticSpace_iff_not_exists_isMetricExpansion :
    IsStronglyPlasticSpace X ↔ ¬ ∃ f : X → X, IsMetricExpansion f :=
  isStronglyPlasticSpace_iff_isStronglyPlasticPair.trans
    isStronglyPlasticPair_iff_not_exists_isMetricExpansion

/-- A pair `(X, Y)` of pseudometric spaces is strongly plastic if and only if every map `f : X → Y`
that strictly increases some pairwise distance also strictly decreases some pairwise distance. -/
theorem isStronglyPlasticPair_iff_exists_lt :
    IsStronglyPlasticPair X Y ↔
      ∀ f : X → Y,
        (∃ x y : X, dist x y < dist (f x) (f y)) →
        ∃ x' y' : X, dist (f x') (f y') < dist x' y' := by
  rw [isStronglyPlasticPair_iff_not_exists_isMetricExpansion]
  simp only [isMetricExpansion_iff, isNoncontractive_iff]
  push Not
  exact forall_congr' fun _ ↦
    ⟨fun h hexp ↦ by
      by_contra! hnc
      obtain ⟨x, y, hlt⟩ := hexp
      exact hlt.not_ge (h hnc x y),
    fun h hnc x y ↦ by
      by_contra! hlt
      obtain ⟨x', y', hcontr⟩ := h ⟨x, y, hlt⟩
      exact (hnc x' y').not_gt hcontr⟩

/-- A pseudometric space `X` is strongly plastic if and only if every self-map `f : X → X` that
strictly increases some pairwise distance also strictly decreases some pairwise distance. -/
theorem isStronglyPlasticSpace_iff_exists_lt :
    IsStronglyPlasticSpace X ↔
      ∀ f : X → X,
        (∃ x y : X, dist x y < dist (f x) (f y)) →
        ∃ x' y' : X, dist (f x') (f y') < dist x' y' :=
  isStronglyPlasticSpace_iff_isStronglyPlasticPair.trans isStronglyPlasticPair_iff_exists_lt

/-- Every strongly plastic pair of pseudometric spaces is EC-plastic. -/
theorem IsStronglyPlasticPair.isECPlasticPair (h : IsStronglyPlasticPair X Y) :
    IsECPlasticPair X Y := fun f _ hf ↦ h f hf

/-- Every strongly plastic pseudometric space is EC-plastic. -/
theorem IsStronglyPlasticSpace.isECPlasticSpace (h : IsStronglyPlasticSpace X) :
    IsECPlasticSpace X := h.isECPlasticPair

/-- Any pair of pseudometric spaces whose domain is a subsingleton is strongly plastic. -/
@[simp] theorem isStronglyPlasticPair_of_subsingleton_left [Subsingleton X] :
    IsStronglyPlasticPair X Y := fun _ _ ↦ isometry_subsingleton

/-- Any pair of pseudometric spaces whose domain is a subsingleton is EC-plastic. -/
@[simp] theorem isECPlasticPair_of_subsingleton_left [Subsingleton X] : IsECPlasticPair X Y :=
  isStronglyPlasticPair_of_subsingleton_left.isECPlasticPair

/-- Every subsingleton pseudometric space is strongly plastic. -/
theorem isStronglyPlasticSpace_of_subsingleton [Subsingleton X] : IsStronglyPlasticSpace X :=
  isStronglyPlasticPair_of_subsingleton_left

/-- Every subsingleton pseudometric space is EC-plastic. -/
theorem isECPlasticSpace_of_subsingleton [Subsingleton X] : IsECPlasticSpace X :=
  isECPlasticPair_of_subsingleton_left

/-- Any pair of pseudometric spaces whose codomain is a subsingleton is strongly plastic. -/
@[simp] theorem isStronglyPlasticPair_of_subsingleton_right [Subsingleton Y] :
    IsStronglyPlasticPair X Y :=
  fun f hf ↦ Isometry.of_dist_eq fun x₁ x₂ ↦ by
    have hfy : dist (f x₁) (f x₂) = 0 := by simp [Subsingleton.elim (f x₁) (f x₂)]
    exact hfy.trans (le_antisymm (hfy ▸ hf x₁ x₂) dist_nonneg).symm

/-- Any pair of pseudometric spaces whose codomain is a subsingleton is EC-plastic. -/
@[simp] theorem isECPlasticPair_of_subsingleton_right [Subsingleton Y] : IsECPlasticPair X Y :=
  isStronglyPlasticPair_of_subsingleton_right.isECPlasticPair

private lemma isECPlasticPair_of_isometryEquiv (eX : X ≃ᵢ X') (eY : Y ≃ᵢ Y')
    (h : IsECPlasticPair X Y) : IsECPlasticPair X' Y' := by
  intro f' hf'bij hf'nc
  have hf : Isometry (eY.symm ∘ f' ∘ eX) :=
    h _ (eY.symm.bijective.comp (hf'bij.comp eX.bijective))
      ((isNoncontractive_of_isometry eY.symm.isometry).comp
        (hf'nc.comp (isNoncontractive_of_isometry eX.isometry)))
  have heq : f' = eY ∘ (eY.symm ∘ f' ∘ eX) ∘ eX.symm := funext fun _ ↦ by simp
  exact heq ▸ eY.isometry.comp (hf.comp eX.symm.isometry)

private lemma isStronglyPlasticPair_of_isometryEquiv (eX : X ≃ᵢ X') (eY : Y ≃ᵢ Y')
    (h : IsStronglyPlasticPair X Y) : IsStronglyPlasticPair X' Y' := by
  intro f' hf'nc
  have hf : Isometry (eY.symm ∘ f' ∘ eX) :=
    h _ ((isNoncontractive_of_isometry eY.symm.isometry).comp
      (hf'nc.comp (isNoncontractive_of_isometry eX.isometry)))
  have heq : f' = eY ∘ (eY.symm ∘ f' ∘ eX) ∘ eX.symm := funext fun _ ↦ by simp
  exact heq ▸ eY.isometry.comp (hf.comp eX.symm.isometry)

/-- EC-plasticity of pairs is invariant under isometric equivalence of both spaces. -/
theorem isECPlasticPair_congr (eX : X ≃ᵢ X') (eY : Y ≃ᵢ Y') :
    IsECPlasticPair X Y ↔ IsECPlasticPair X' Y' :=
  ⟨isECPlasticPair_of_isometryEquiv eX eY, isECPlasticPair_of_isometryEquiv eX.symm eY.symm⟩

/-- Strong plasticity of pairs is invariant under isometric equivalence of both spaces. -/
theorem isStronglyPlasticPair_congr (eX : X ≃ᵢ X') (eY : Y ≃ᵢ Y') :
    IsStronglyPlasticPair X Y ↔ IsStronglyPlasticPair X' Y' :=
  ⟨isStronglyPlasticPair_of_isometryEquiv eX eY,
    isStronglyPlasticPair_of_isometryEquiv eX.symm eY.symm⟩

/-- EC-plasticity of a pseudometric space is invariant under isometric equivalence. -/
theorem isECPlasticSpace_congr (e : X ≃ᵢ X') :
    IsECPlasticSpace X ↔ IsECPlasticSpace X' :=
  isECPlasticSpace_iff_isECPlasticPair.trans
    ((isECPlasticPair_congr e e).trans isECPlasticSpace_iff_isECPlasticPair.symm)

/-- Strong plasticity of a pseudometric space is invariant under isometric equivalence. -/
theorem isStronglyPlasticSpace_congr (e : X ≃ᵢ X') :
    IsStronglyPlasticSpace X ↔ IsStronglyPlasticSpace X' :=
  isStronglyPlasticSpace_iff_isStronglyPlasticPair.trans
    ((isStronglyPlasticPair_congr e e).trans isStronglyPlasticSpace_iff_isStronglyPlasticPair.symm)

end QualitativePlasticity

section FiniteSpacePlasticity
variable {X : Type*} [MetricSpace X] [Finite X]

/-- Every finite metric space is strongly plastic. -/
theorem isStronglyPlasticSpace_of_finite : IsStronglyPlasticSpace X := by
  cases nonempty_fintype X
  intro f hf
  have hbij : Bijective f := hf.bijective_of_card_eq rfl
  let e : X ≃ X := Equiv.ofBijective f hbij
  have hsum : ∑ p : X × X, (dist (f p.1) (f p.2) - dist p.1 p.2) = 0 := by
    rw [Finset.sum_sub_distrib]
    have hreindex : ∑ p : X × X, dist (f p.1) (f p.2) = ∑ p : X × X, dist p.1 p.2 :=
      Equiv.sum_comp (Equiv.prodCongr e e) fun p : X × X ↦ dist p.1 p.2
    rw [hreindex, sub_self]
  have hzero : ∀ p ∈ (Finset.univ : Finset (X × X)), dist (f p.1) (f p.2) - dist p.1 p.2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun p _ ↦ sub_nonneg.mpr (hf p.1 p.2)).mp hsum
  exact Isometry.of_dist_eq fun x₁ x₂ ↦ sub_eq_zero.mp (hzero (x₁, x₂) (Finset.mem_univ _))

/-- Every finite metric space is EC-plastic. -/
theorem isECPlasticSpace_of_finite : IsECPlasticSpace X :=
  isStronglyPlasticSpace_of_finite.isECPlasticSpace

end FiniteSpacePlasticity

/-! ### Plasticity moduli and uniform plasticity -/

section PlasticityModuliDefs
variable (X Y : Type*) [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- A real number `δ` is an admissible `ε`-plasticity defect for `(X, Y)` if `0 ≤ δ` and every
bijection `f : X → Y` expanding some pairwise distance by strictly more than `ε` contracts some
pairwise distance by strictly more than `δ`. -/
def IsAdmissiblePlasticityDefect (ε δ : ℝ) : Prop :=
  0 ≤ δ ∧ ∀ f : X → Y, Bijective f →
    (∃ x y : X, dist x y + ε < dist (f x) (f y)) →
    ∃ x' y' : X, dist (f x') (f y') < dist x' y' - δ

theorem isAdmissiblePlasticityDefect_def (ε δ : ℝ) :
    IsAdmissiblePlasticityDefect X Y ε δ ↔
      0 ≤ δ ∧ ∀ f : X → Y, Bijective f →
        (∃ x y : X, dist x y + ε < dist (f x) (f y)) →
        ∃ x' y' : X, dist (f x') (f y') < dist x' y' - δ := Iff.rfl

/-- A real number `δ` is an admissible strong `ε`-plasticity defect for `(X, Y)` if `0 ≤ δ` and
every map `f : X → Y` expanding some pairwise distance by strictly more than `ε` contracts some
pairwise distance by strictly more than `δ`. -/
def IsAdmissibleStrongPlasticityDefect (ε δ : ℝ) : Prop :=
  0 ≤ δ ∧ ∀ f : X → Y,
    (∃ x y : X, dist x y + ε < dist (f x) (f y)) →
    ∃ x' y' : X, dist (f x') (f y') < dist x' y' - δ

theorem isAdmissibleStrongPlasticityDefect_def (ε δ : ℝ) :
    IsAdmissibleStrongPlasticityDefect X Y ε δ ↔
      0 ≤ δ ∧ ∀ f : X → Y,
        (∃ x y : X, dist x y + ε < dist (f x) (f y)) →
        ∃ x' y' : X, dist (f x') (f y') < dist x' y' - δ := Iff.rfl

/-- The modulus of plasticity `δ_{X,Y}(ε) ∈ ℝ≥0∞` of a pair `(X, Y)` of pseudometric spaces,
defined as the supremum in `ℝ≥0∞` of all admissible `ε`-plasticity defects. -/
noncomputable def plasticityModulus (ε : ℝ) : ℝ≥0∞ :=
  sSup {r : ℝ≥0∞ | ∃ δ : ℝ, IsAdmissiblePlasticityDefect X Y ε δ ∧ r = ENNReal.ofReal δ}

theorem plasticityModulus_def (ε : ℝ) :
    plasticityModulus X Y ε =
      sSup {r : ℝ≥0∞ | ∃ δ : ℝ, IsAdmissiblePlasticityDefect X Y ε δ ∧ r = ENNReal.ofReal δ} := by
  rfl

/-- The modulus of strong plasticity `δ^s_{X,Y}(ε) ∈ ℝ≥0∞` of a pair `(X, Y)` of pseudometric
spaces, defined as the supremum in `ℝ≥0∞` of all admissible strong `ε`-plasticity defects. -/
noncomputable def strongPlasticityModulus (ε : ℝ) : ℝ≥0∞ :=
  sSup {r : ℝ≥0∞ | ∃ δ : ℝ, IsAdmissibleStrongPlasticityDefect X Y ε δ ∧ r = ENNReal.ofReal δ}

theorem strongPlasticityModulus_def (ε : ℝ) :
    strongPlasticityModulus X Y ε =
      sSup {r : ℝ≥0∞ |
        ∃ δ : ℝ, IsAdmissibleStrongPlasticityDefect X Y ε δ ∧ r = ENNReal.ofReal δ} := by
  rfl

/-- A pair `(X, Y)` of pseudometric spaces is uniformly EC-plastic if
`0 < plasticityModulus X Y ε` for every `ε > 0`. -/
def IsUniformlyECPlasticPair : Prop := ∀ ε : ℝ, 0 < ε → 0 < plasticityModulus X Y ε

theorem isUniformlyECPlasticPair_def :
    IsUniformlyECPlasticPair X Y ↔ ∀ ε : ℝ, 0 < ε → 0 < plasticityModulus X Y ε := Iff.rfl

/-- A pair `(X, Y)` of pseudometric spaces is uniformly strongly plastic if
`0 < strongPlasticityModulus X Y ε` for every `ε > 0`. -/
def IsUniformlyStronglyPlasticPair : Prop := ∀ ε : ℝ, 0 < ε → 0 < strongPlasticityModulus X Y ε

theorem isUniformlyStronglyPlasticPair_def :
    IsUniformlyStronglyPlasticPair X Y ↔ ∀ ε : ℝ, 0 < ε → 0 < strongPlasticityModulus X Y ε :=
  Iff.rfl

/-- A pseudometric space `X` is uniformly EC-plastic if `(X, X)` is a uniformly EC-plastic pair. -/
def IsUniformlyECPlasticSpace : Prop := IsUniformlyECPlasticPair X X

theorem isUniformlyECPlasticSpace_def :
    IsUniformlyECPlasticSpace X ↔ IsUniformlyECPlasticPair X X := Iff.rfl

/-- A pseudometric space `X` is uniformly strongly plastic if `(X, X)` is a uniformly strongly
plastic pair. -/
def IsUniformlyStronglyPlasticSpace : Prop := IsUniformlyStronglyPlasticPair X X

theorem isUniformlyStronglyPlasticSpace_def :
    IsUniformlyStronglyPlasticSpace X ↔ IsUniformlyStronglyPlasticPair X X := Iff.rfl

end PlasticityModuliDefs

section PlasticityModuli
variable {X Y X' Y' : Type*}
  [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace X'] [PseudoMetricSpace Y']

theorem isAdmissiblePlasticityDefect_iff {ε δ : ℝ} :
    IsAdmissiblePlasticityDefect X Y ε δ ↔
      0 ≤ δ ∧ ∀ f : X → Y, Bijective f →
        (∃ x y : X, dist x y + ε < dist (f x) (f y)) →
        ∃ x' y' : X, dist (f x') (f y') < dist x' y' - δ := Iff.rfl

theorem isAdmissibleStrongPlasticityDefect_iff {ε δ : ℝ} :
    IsAdmissibleStrongPlasticityDefect X Y ε δ ↔
      0 ≤ δ ∧ ∀ f : X → Y,
        (∃ x y : X, dist x y + ε < dist (f x) (f y)) →
        ∃ x' y' : X, dist (f x') (f y') < dist x' y' - δ := Iff.rfl

/-- Every admissible strong `ε`-plasticity defect is an admissible `ε`-plasticity defect. -/
theorem IsAdmissibleStrongPlasticityDefect.isAdmissiblePlasticityDefect {ε δ : ℝ}
    (h : IsAdmissibleStrongPlasticityDefect X Y ε δ) : IsAdmissiblePlasticityDefect X Y ε δ :=
  ⟨h.1, fun f _ hf ↦ h.2 f hf⟩

theorem isUniformlyECPlasticPair_iff :
    IsUniformlyECPlasticPair X Y ↔ ∀ ε : ℝ, 0 < ε → 0 < plasticityModulus X Y ε := Iff.rfl

theorem isUniformlyStronglyPlasticPair_iff :
    IsUniformlyStronglyPlasticPair X Y ↔ ∀ ε : ℝ, 0 < ε → 0 < strongPlasticityModulus X Y ε :=
  Iff.rfl

@[simp, grind =] theorem isUniformlyECPlasticSpace_iff_isUniformlyECPlasticPair :
    IsUniformlyECPlasticSpace X ↔ IsUniformlyECPlasticPair X X := Iff.rfl

theorem isUniformlyECPlasticSpace_iff :
    IsUniformlyECPlasticSpace X ↔ ∀ ε : ℝ, 0 < ε → 0 < plasticityModulus X X ε := Iff.rfl

@[simp, grind =] theorem isUniformlyStronglyPlasticSpace_iff_isUniformlyStronglyPlasticPair :
    IsUniformlyStronglyPlasticSpace X ↔ IsUniformlyStronglyPlasticPair X X := Iff.rfl

theorem isUniformlyStronglyPlasticSpace_iff :
    IsUniformlyStronglyPlasticSpace X ↔ ∀ ε : ℝ, 0 < ε → 0 < strongPlasticityModulus X X ε :=
  Iff.rfl

/-- Any admissible `ε`-plasticity defect `δ` bounds `plasticityModulus X Y ε` below by
`ENNReal.ofReal δ`. -/
theorem IsAdmissiblePlasticityDefect.ofReal_le_plasticityModulus {ε δ : ℝ}
    (h : IsAdmissiblePlasticityDefect X Y ε δ) : ENNReal.ofReal δ ≤ plasticityModulus X Y ε :=
  le_sSup ⟨δ, h, rfl⟩

/-- Any admissible strong `ε`-plasticity defect `δ` bounds `strongPlasticityModulus X Y ε` below
by `ENNReal.ofReal δ`. -/
theorem IsAdmissibleStrongPlasticityDefect.ofReal_le_strongPlasticityModulus {ε δ : ℝ}
    (h : IsAdmissibleStrongPlasticityDefect X Y ε δ) :
    ENNReal.ofReal δ ≤ strongPlasticityModulus X Y ε := le_sSup ⟨δ, h, rfl⟩

/-- If no real number strictly greater than `δ` is an admissible `ε`-plasticity defect for
`(X, Y)`, then `plasticityModulus X Y ε ≤ ENNReal.ofReal δ`. -/
theorem plasticityModulus_le_of_not_isAdmissiblePlasticityDefect {ε δ : ℝ}
    (h : ∀ δ' > δ, ¬ IsAdmissiblePlasticityDefect X Y ε δ') :
    plasticityModulus X Y ε ≤ ENNReal.ofReal δ :=
  sSup_le fun _ ⟨δ', hδ', hr⟩ ↦
    hr ▸ ENNReal.ofReal_le_ofReal (le_of_not_gt fun hgt ↦ h δ' hgt hδ')

/-- If no real number strictly greater than `δ` is an admissible strong `ε`-plasticity defect for
`(X, Y)`, then `strongPlasticityModulus X Y ε ≤ ENNReal.ofReal δ`. -/
theorem strongPlasticityModulus_le_of_not_isAdmissibleStrongPlasticityDefect {ε δ : ℝ}
    (h : ∀ δ' > δ, ¬ IsAdmissibleStrongPlasticityDefect X Y ε δ') :
    strongPlasticityModulus X Y ε ≤ ENNReal.ofReal δ :=
  sSup_le fun _ ⟨δ', hδ', hr⟩ ↦
    hr ▸ ENNReal.ofReal_le_ofReal (le_of_not_gt fun hgt ↦ h δ' hgt hδ')

/-- Any bijection `f : X → Y` that expands some pairwise distance by strictly more than `ε` while
contracting every pairwise distance by at most `δ` bounds `plasticityModulus X Y ε` above by
`ENNReal.ofReal δ`. -/
theorem plasticityModulus_le_of_exists_bijective {f : X → Y} {ε δ : ℝ} (hf : Bijective f)
    (hexp : ∃ x y : X, dist x y + ε < dist (f x) (f y))
    (hcontr : ∀ x' y' : X, dist x' y' - δ ≤ dist (f x') (f y')) :
    plasticityModulus X Y ε ≤ ENNReal.ofReal δ := by
  refine plasticityModulus_le_of_not_isAdmissiblePlasticityDefect fun δ' hδ' hadm ↦ ?_
  obtain ⟨x', y', hlt⟩ := hadm.2 f hf hexp
  linarith [hcontr x' y']

/-- Any map `f : X → Y` that expands some pairwise distance by strictly more than `ε` while
contracting every pairwise distance by at most `δ` bounds `strongPlasticityModulus X Y ε` above by
`ENNReal.ofReal δ`. -/
theorem strongPlasticityModulus_le_of_exists_map {f : X → Y} {ε δ : ℝ}
    (hexp : ∃ x y : X, dist x y + ε < dist (f x) (f y))
    (hcontr : ∀ x' y' : X, dist x' y' - δ ≤ dist (f x') (f y')) :
    strongPlasticityModulus X Y ε ≤ ENNReal.ofReal δ := by
  refine strongPlasticityModulus_le_of_not_isAdmissibleStrongPlasticityDefect fun δ' hδ' hadm ↦ ?_
  obtain ⟨x', y', hlt⟩ := hadm.2 f hexp
  linarith [hcontr x' y']

/-- For every pair of pseudometric spaces `(X, Y)` and every `ε : ℝ`, the strong plasticity modulus
is bounded above by the plasticity modulus. -/
theorem strongPlasticityModulus_le_plasticityModulus {ε : ℝ} :
    strongPlasticityModulus X Y ε ≤ plasticityModulus X Y ε :=
  sSup_le_sSup fun _ ⟨δ, hδ, hr⟩ ↦ ⟨δ, hδ.isAdmissiblePlasticityDefect, hr⟩

/-- Admissibility of an `ε`-plasticity defect is monotone nondecreasing in `ε`. -/
theorem IsAdmissiblePlasticityDefect.mono_eps {ε₁ ε₂ δ : ℝ}
    (h : IsAdmissiblePlasticityDefect X Y ε₁ δ) (hε : ε₁ ≤ ε₂) :
    IsAdmissiblePlasticityDefect X Y ε₂ δ :=
  ⟨h.1, fun f hf ⟨x, y, hxy⟩ ↦ h.2 f hf ⟨x, y, by linarith⟩⟩

/-- Admissibility of a strong `ε`-plasticity defect is monotone nondecreasing in `ε`. -/
theorem IsAdmissibleStrongPlasticityDefect.mono_eps {ε₁ ε₂ δ : ℝ}
    (h : IsAdmissibleStrongPlasticityDefect X Y ε₁ δ) (hε : ε₁ ≤ ε₂) :
    IsAdmissibleStrongPlasticityDefect X Y ε₂ δ :=
  ⟨h.1, fun f ⟨x, y, hxy⟩ ↦ h.2 f ⟨x, y, by linarith⟩⟩

/-- The plasticity modulus `ε ↦ plasticityModulus X Y ε` is monotone nondecreasing on `ℝ`. -/
theorem monotone_plasticityModulus : Monotone (plasticityModulus X Y) :=
  fun _ _ hε ↦ sSup_le_sSup fun _ ⟨δ, hδ, hr⟩ ↦ ⟨δ, hδ.mono_eps hε, hr⟩

/-- The strong plasticity modulus `ε ↦ strongPlasticityModulus X Y ε` is monotone nondecreasing on
`ℝ`. -/
theorem monotone_strongPlasticityModulus : Monotone (strongPlasticityModulus X Y) :=
  fun _ _ hε ↦ sSup_le_sSup fun _ ⟨δ, hδ, hr⟩ ↦ ⟨δ, hδ.mono_eps hε, hr⟩

/-- `plasticityModulus X Y ε` is strictly positive if and only if `(X, Y)` admits a strictly
positive admissible `ε`-plasticity defect. -/
theorem plasticityModulus_pos_iff {ε : ℝ} :
    0 < plasticityModulus X Y ε ↔ ∃ δ > 0, IsAdmissiblePlasticityDefect X Y ε δ := by
  rw [plasticityModulus_def, lt_sSup_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨δ, hδ, rfl⟩, hpos⟩
    exact ⟨δ, ENNReal.ofReal_pos.mp hpos, hδ⟩
  · rintro ⟨δ, hδpos, hδ⟩
    exact ⟨ENNReal.ofReal δ, ⟨δ, hδ, rfl⟩, ENNReal.ofReal_pos.mpr hδpos⟩

/-- `strongPlasticityModulus X Y ε` is strictly positive if and only if `(X, Y)` admits a strictly
positive admissible strong `ε`-plasticity defect. -/
theorem strongPlasticityModulus_pos_iff {ε : ℝ} :
    0 < strongPlasticityModulus X Y ε ↔ ∃ δ > 0, IsAdmissibleStrongPlasticityDefect X Y ε δ := by
  rw [strongPlasticityModulus_def, lt_sSup_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨δ, hδ, rfl⟩, hpos⟩
    exact ⟨δ, ENNReal.ofReal_pos.mp hpos, hδ⟩
  · rintro ⟨δ, hδpos, hδ⟩
    exact ⟨ENNReal.ofReal δ, ⟨δ, hδ, rfl⟩, ENNReal.ofReal_pos.mpr hδpos⟩

/-- A pair `(X, Y)` of pseudometric spaces is uniformly EC-plastic if and only if for every
`ε > 0` there exists `δ > 0` such that every bijection `f : X → Y` expanding some pair by strictly
more than `ε` contracts some pair by strictly more than `δ`. -/
theorem isUniformlyECPlasticPair_iff_exists_pos :
    IsUniformlyECPlasticPair X Y ↔
      ∀ ε > 0, ∃ δ > 0, ∀ f : X → Y, Bijective f →
        (∃ x y : X, dist x y + ε < dist (f x) (f y)) →
        ∃ x' y' : X, dist (f x') (f y') < dist x' y' - δ := by
  simp only [isUniformlyECPlasticPair_iff, plasticityModulus_pos_iff,
    isAdmissiblePlasticityDefect_iff]
  exact forall₂_congr fun _ _ ↦ exists_congr fun _ ↦
    ⟨fun ⟨hpos, ⟨_, hf⟩⟩ ↦ ⟨hpos, hf⟩, fun ⟨hpos, hf⟩ ↦ ⟨hpos, hpos.le, hf⟩⟩

/-- A pair `(X, Y)` of pseudometric spaces is uniformly strongly plastic if and only if for every
`ε > 0` there exists `δ > 0` such that every map `f : X → Y` expanding some pair by strictly more
than `ε` contracts some pair by strictly more than `δ`. -/
theorem isUniformlyStronglyPlasticPair_iff_exists_pos :
    IsUniformlyStronglyPlasticPair X Y ↔
      ∀ ε > 0, ∃ δ > 0, ∀ f : X → Y,
        (∃ x y : X, dist x y + ε < dist (f x) (f y)) →
        ∃ x' y' : X, dist (f x') (f y') < dist x' y' - δ := by
  simp only [isUniformlyStronglyPlasticPair_iff, strongPlasticityModulus_pos_iff,
    isAdmissibleStrongPlasticityDefect_iff]
  exact forall₂_congr fun _ _ ↦ exists_congr fun _ ↦
    ⟨fun ⟨hpos, ⟨_, hf⟩⟩ ↦ ⟨hpos, hf⟩, fun ⟨hpos, hf⟩ ↦ ⟨hpos, hpos.le, hf⟩⟩

/-- A pseudometric space `X` is uniformly EC-plastic if and only if for every `ε > 0` there exists
`δ > 0` such that every self-bijection `f : X → X` expanding some pair by strictly more than `ε`
contracts some pair by strictly more than `δ`. -/
theorem isUniformlyECPlasticSpace_iff_exists_pos :
    IsUniformlyECPlasticSpace X ↔
      ∀ ε > 0, ∃ δ > 0, ∀ f : X → X, Bijective f →
        (∃ x y : X, dist x y + ε < dist (f x) (f y)) →
        ∃ x' y' : X, dist (f x') (f y') < dist x' y' - δ :=
  isUniformlyECPlasticSpace_iff_isUniformlyECPlasticPair.trans
    isUniformlyECPlasticPair_iff_exists_pos

/-- A pseudometric space `X` is uniformly strongly plastic if and only if for every `ε > 0` there
exists `δ > 0` such that every self-map `f : X → X` expanding some pair by strictly more than `ε`
contracts some pair by strictly more than `δ`. -/
theorem isUniformlyStronglyPlasticSpace_iff_exists_pos :
    IsUniformlyStronglyPlasticSpace X ↔
      ∀ ε > 0, ∃ δ > 0, ∀ f : X → X,
        (∃ x y : X, dist x y + ε < dist (f x) (f y)) →
        ∃ x' y' : X, dist (f x') (f y') < dist x' y' - δ :=
  isUniformlyStronglyPlasticSpace_iff_isUniformlyStronglyPlasticPair.trans
    isUniformlyStronglyPlasticPair_iff_exists_pos

/-- If every bijection `f : X → Y` expands every pairwise distance by at most `ε`, then every
`δ ≥ 0` is vacuously admissible and `plasticityModulus X Y ε = ⊤`. -/
theorem plasticityModulus_eq_top_of_forall_le {ε : ℝ}
    (h : ∀ f : X → Y, Bijective f → ∀ x y : X, dist (f x) (f y) ≤ dist x y + ε) :
    plasticityModulus X Y ε = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun c ↦ ?_
  have hadm : IsAdmissiblePlasticityDefect X Y ε c :=
    ⟨c.coe_nonneg, fun f hf ⟨x, y, hxy⟩ ↦ False.elim ((h f hf x y).not_gt hxy)⟩
  simpa using hadm.ofReal_le_plasticityModulus

/-- If every map `f : X → Y` expands every pairwise distance by at most `ε`, then every `δ ≥ 0` is
vacuously admissible and `strongPlasticityModulus X Y ε = ⊤`. -/
theorem strongPlasticityModulus_eq_top_of_forall_le {ε : ℝ}
    (h : ∀ f : X → Y, ∀ x y : X, dist (f x) (f y) ≤ dist x y + ε) :
    strongPlasticityModulus X Y ε = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun c ↦ ?_
  have hadm : IsAdmissibleStrongPlasticityDefect X Y ε c :=
    ⟨c.coe_nonneg, fun f ⟨x, y, hxy⟩ ↦ False.elim ((h f x y).not_gt hxy)⟩
  simpa using hadm.ofReal_le_strongPlasticityModulus

/-- When `Y` is a bounded pseudometric space and `diam (univ : Set Y) ≤ ε`, the strong plasticity
modulus `strongPlasticityModulus X Y ε` equals `⊤`. -/
theorem strongPlasticityModulus_eq_top_of_diam_le [BoundedSpace Y] {ε : ℝ}
    (hε : diam (univ : Set Y) ≤ ε) : strongPlasticityModulus X Y ε = ⊤ := by
  refine strongPlasticityModulus_eq_top_of_forall_le fun f x y ↦ ?_
  have hfy : dist (f x) (f y) ≤ diam (univ : Set Y) :=
    dist_le_diam_of_mem BoundedSpace.bounded_univ (mem_univ _) (mem_univ _)
  linarith [(dist_nonneg : 0 ≤ dist x y)]

/-- When `Y` is a bounded pseudometric space and `diam (univ : Set Y) ≤ ε`, the plasticity modulus
`plasticityModulus X Y ε` equals `⊤`. -/
theorem plasticityModulus_eq_top_of_diam_le [BoundedSpace Y] {ε : ℝ}
    (hε : diam (univ : Set Y) ≤ ε) : plasticityModulus X Y ε = ⊤ :=
  eq_top_mono strongPlasticityModulus_le_plasticityModulus
    (strongPlasticityModulus_eq_top_of_diam_le hε)

/-- On any pseudometric space `X` of cardinality at most `2`, every self-bijection is an isometry,
so `plasticityModulus X X ε = ⊤` for every `ε ≥ 0`. -/
theorem plasticityModulus_self_eq_top_of_card_le_two [Fintype X] (hX : Fintype.card X ≤ 2)
    {ε : ℝ} (hε : 0 ≤ ε) : plasticityModulus X X ε = ⊤ := by
  classical
  refine plasticityModulus_eq_top_of_forall_le fun f hf x y ↦ ?_
  suffices hdist : dist (f x) (f y) = dist x y by linarith
  by_cases hxy : x = y
  · simp [hxy]
  · have hmem : ∀ z : X, z = x ∨ z = y := by
      intro z
      by_contra! hz
      have hcard3 : ({z, x, y} : Finset X).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hxy]
        simp [hz.1, hz.2]
      have hle : ({z, x, y} : Finset X).card ≤ Fintype.card X := Finset.card_le_univ _
      omega
    have hfxne : f x ≠ f y := hf.injective.ne hxy
    rcases hmem (f x) with hfx | hfx <;> rcases hmem (f y) with hfy | hfy
    · exact absurd (hfx.trans hfy.symm) hfxne
    · rw [hfx, hfy]
    · rw [hfx, hfy, dist_comm]
    · exact absurd (hfx.trans hfy.symm) hfxne

/-- Every uniformly strongly plastic pair of pseudometric spaces is uniformly EC-plastic. -/
theorem IsUniformlyStronglyPlasticPair.isUniformlyECPlasticPair
    (h : IsUniformlyStronglyPlasticPair X Y) : IsUniformlyECPlasticPair X Y :=
  fun ε hε ↦ (h ε hε).trans_le strongPlasticityModulus_le_plasticityModulus

/-- Every uniformly strongly plastic pair of pseudometric spaces is strongly plastic. -/
theorem IsUniformlyStronglyPlasticPair.isStronglyPlasticPair
    (h : IsUniformlyStronglyPlasticPair X Y) : IsStronglyPlasticPair X Y := by
  rw [isStronglyPlasticPair_iff_exists_lt]
  rintro f ⟨x, y, hxy⟩
  have hε : 0 < (dist (f x) (f y) - dist x y) / 2 := by linarith
  obtain ⟨δ, hδpos, hδ⟩ := isUniformlyStronglyPlasticPair_iff_exists_pos.mp h _ hε
  obtain ⟨x', y', hlt⟩ := hδ f ⟨x, y, by linarith⟩
  exact ⟨x', y', by linarith⟩

/-- Every uniformly EC-plastic pair of pseudometric spaces is EC-plastic. -/
theorem IsUniformlyECPlasticPair.isECPlasticPair (h : IsUniformlyECPlasticPair X Y) :
    IsECPlasticPair X Y := by
  rw [isECPlasticPair_iff_exists_lt]
  rintro f hf ⟨x, y, hxy⟩
  have hε : 0 < (dist (f x) (f y) - dist x y) / 2 := by linarith
  obtain ⟨δ, hδpos, hδ⟩ := isUniformlyECPlasticPair_iff_exists_pos.mp h _ hε
  obtain ⟨x', y', hlt⟩ := hδ f hf ⟨x, y, by linarith⟩
  exact ⟨x', y', by linarith⟩

/-- Every uniformly strongly plastic pseudometric space is uniformly EC-plastic. -/
theorem IsUniformlyStronglyPlasticSpace.isUniformlyECPlasticSpace
    (h : IsUniformlyStronglyPlasticSpace X) : IsUniformlyECPlasticSpace X :=
  h.isUniformlyECPlasticPair

/-- Every uniformly strongly plastic pseudometric space is strongly plastic. -/
theorem IsUniformlyStronglyPlasticSpace.isStronglyPlasticSpace
    (h : IsUniformlyStronglyPlasticSpace X) : IsStronglyPlasticSpace X := h.isStronglyPlasticPair

/-- Every uniformly EC-plastic pseudometric space is EC-plastic. -/
theorem IsUniformlyECPlasticSpace.isECPlasticSpace (h : IsUniformlyECPlasticSpace X) :
    IsECPlasticSpace X := h.isECPlasticPair

private lemma isAdmissiblePlasticityDefect_of_isometryEquiv (eX : X ≃ᵢ X') (eY : Y ≃ᵢ Y')
    {ε δ : ℝ} (h : IsAdmissiblePlasticityDefect X Y ε δ) :
    IsAdmissiblePlasticityDefect X' Y' ε δ := by
  refine ⟨h.1, fun f' hf' ⟨x', y', hexp'⟩ ↦ ?_⟩
  have hfbij : Bijective (eY.symm ∘ f' ∘ eX) :=
    eY.symm.bijective.comp (hf'.comp eX.bijective)
  have hexp : dist (eX.symm x') (eX.symm y') + ε <
      dist ((eY.symm ∘ f' ∘ eX) (eX.symm x')) ((eY.symm ∘ f' ∘ eX) (eX.symm y')) := by
    simpa [eX.symm.dist_eq, eY.symm.dist_eq] using hexp'
  obtain ⟨a, b, hcontr⟩ := h.2 _ hfbij ⟨eX.symm x', eX.symm y', hexp⟩
  exact ⟨eX a, eX b, by simpa [eX.dist_eq, eY.symm.dist_eq] using hcontr⟩

private lemma isAdmissibleStrongPlasticityDefect_of_isometryEquiv (eX : X ≃ᵢ X') (eY : Y ≃ᵢ Y')
    {ε δ : ℝ} (h : IsAdmissibleStrongPlasticityDefect X Y ε δ) :
    IsAdmissibleStrongPlasticityDefect X' Y' ε δ := by
  refine ⟨h.1, fun f' ⟨x', y', hexp'⟩ ↦ ?_⟩
  have hexp : dist (eX.symm x') (eX.symm y') + ε <
      dist ((eY.symm ∘ f' ∘ eX) (eX.symm x')) ((eY.symm ∘ f' ∘ eX) (eX.symm y')) := by
    simpa [eX.symm.dist_eq, eY.symm.dist_eq] using hexp'
  obtain ⟨a, b, hcontr⟩ := h.2 (eY.symm ∘ f' ∘ eX) ⟨eX.symm x', eX.symm y', hexp⟩
  exact ⟨eX a, eX b, by simpa [eX.dist_eq, eY.symm.dist_eq] using hcontr⟩

/-- The plasticity modulus is invariant under isometric equivalence of both spaces. -/
theorem plasticityModulus_congr (eX : X ≃ᵢ X') (eY : Y ≃ᵢ Y') (ε : ℝ) :
    plasticityModulus X Y ε = plasticityModulus X' Y' ε := by
  have hiff : ∀ δ : ℝ,
      IsAdmissiblePlasticityDefect X Y ε δ ↔ IsAdmissiblePlasticityDefect X' Y' ε δ :=
    fun _ ↦ ⟨isAdmissiblePlasticityDefect_of_isometryEquiv eX eY,
      isAdmissiblePlasticityDefect_of_isometryEquiv eX.symm eY.symm⟩
  simp only [plasticityModulus_def, hiff]

/-- The strong plasticity modulus is invariant under isometric equivalence of both spaces. -/
theorem strongPlasticityModulus_congr (eX : X ≃ᵢ X') (eY : Y ≃ᵢ Y') (ε : ℝ) :
    strongPlasticityModulus X Y ε = strongPlasticityModulus X' Y' ε := by
  have hiff : ∀ δ : ℝ,
      IsAdmissibleStrongPlasticityDefect X Y ε δ ↔ IsAdmissibleStrongPlasticityDefect X' Y' ε δ :=
    fun _ ↦ ⟨isAdmissibleStrongPlasticityDefect_of_isometryEquiv eX eY,
      isAdmissibleStrongPlasticityDefect_of_isometryEquiv eX.symm eY.symm⟩
  simp only [strongPlasticityModulus_def, hiff]

/-- Uniform EC-plasticity of pairs is invariant under isometric equivalence of both spaces. -/
theorem isUniformlyECPlasticPair_congr (eX : X ≃ᵢ X') (eY : Y ≃ᵢ Y') :
    IsUniformlyECPlasticPair X Y ↔ IsUniformlyECPlasticPair X' Y' :=
  forall₂_congr fun ε _ ↦ by rw [plasticityModulus_congr eX eY ε]

/-- Uniform strong plasticity of pairs is invariant under isometric equivalence of both spaces. -/
theorem isUniformlyStronglyPlasticPair_congr (eX : X ≃ᵢ X') (eY : Y ≃ᵢ Y') :
    IsUniformlyStronglyPlasticPair X Y ↔ IsUniformlyStronglyPlasticPair X' Y' :=
  forall₂_congr fun ε _ ↦ by rw [strongPlasticityModulus_congr eX eY ε]

/-- Uniform EC-plasticity of a pseudometric space is invariant under isometric equivalence. -/
theorem isUniformlyECPlasticSpace_congr (e : X ≃ᵢ X') :
    IsUniformlyECPlasticSpace X ↔ IsUniformlyECPlasticSpace X' :=
  isUniformlyECPlasticSpace_iff_isUniformlyECPlasticPair.trans
    ((isUniformlyECPlasticPair_congr e e).trans
      isUniformlyECPlasticSpace_iff_isUniformlyECPlasticPair.symm)

/-- Uniform strong plasticity of a pseudometric space is invariant under isometric equivalence. -/
theorem isUniformlyStronglyPlasticSpace_congr (e : X ≃ᵢ X') :
    IsUniformlyStronglyPlasticSpace X ↔ IsUniformlyStronglyPlasticSpace X' :=
  isUniformlyStronglyPlasticSpace_iff_isUniformlyStronglyPlasticPair.trans
    ((isUniformlyStronglyPlasticPair_congr e e).trans
      isUniformlyStronglyPlasticSpace_iff_isUniformlyStronglyPlasticPair.symm)

end PlasticityModuli

/-! ### Closed balls in real inner product spaces and Euclidean non-plasticity -/

section InnerProductBall
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma isECPlasticSpace_unitBall :
    IsECPlasticSpace (closedBall (0 : E) 1) := by
  intro F hFbij hFnc
  let e : closedBall (0 : E) 1 ≃ closedBall (0 : E) 1 := Equiv.ofBijective F hFbij
  let G : closedBall (0 : E) 1 → closedBall (0 : E) 1 := e.symm
  have hFG : ∀ x, F (G x) = x := e.apply_symm_apply
  have hGF : ∀ x, G (F x) = x := e.symm_apply_apply
  have hGlip : ∀ a b : closedBall (0 : E) 1, ‖(G a : E) - (G b : E)‖ ≤ ‖(a : E) - (b : E)‖ := by
    intro a b
    have h := hFnc (G a) (G b)
    rwa [hFG a, hFG b, Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm] at h
  have hmem_neg : ∀ x : closedBall (0 : E) 1, -(x : E) ∈ closedBall (0 : E) 1 := by
    intro x
    simpa [mem_closedBall_zero_iff] using (mem_closedBall_zero_iff.mp x.property)
  have hmem_smul : ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 → ∀ x : closedBall (0 : E) 1,
      t • (x : E) ∈ closedBall (0 : E) 1 := by
    intro t ht0 ht1 x
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg ht0]
    nlinarith [norm_nonneg (x : E), mem_closedBall_zero_iff.mp x.property]
  have hSphere : ∀ u : closedBall (0 : E) 1, ‖(u : E)‖ = 1 →
      ‖(F u : E)‖ = 1 ∧ (F ⟨-(u : E), hmem_neg u⟩ : E) = -(F u : E) := by
    intro u hu
    let mu : closedBall (0 : E) 1 := ⟨-(u : E), hmem_neg u⟩
    have hdu : ‖(u : E) - (mu : E)‖ = 2 := by
      change ‖(u : E) - -(u : E)‖ = 2
      rw [sub_neg_eq_add, ← two_smul ℝ (u : E), norm_smul, Real.norm_of_nonneg (by positivity), hu,
        mul_one]
    have hdf : 2 ≤ ‖(F u : E) - (F mu : E)‖ := by
      have h := hFnc u mu
      rwa [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm, hdu] at h
    have hfu : ‖(F u : E)‖ ≤ 1 := mem_closedBall_zero_iff.mp (F u).property
    have hfmu : ‖(F mu : E)‖ ≤ 1 := mem_closedBall_zero_iff.mp (F mu).property
    have hfu2 : ‖(F u : E)‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (F u : E)]
    have hfmu2 : ‖(F mu : E)‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (F mu : E)]
    have hdf2 : 4 ≤ ‖(F u : E) - (F mu : E)‖ ^ 2 := by nlinarith
    have hpar := parallelogram_law_with_norm ℝ (F u : E) (F mu : E)
    have hsum_sq : ‖(F u : E) + (F mu : E)‖ ^ 2 ≤ 0 := by linarith
    have hsum_zero : (F u : E) + (F mu : E) = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsum_sq (sq_nonneg _)))
    have hnorm_sq : ‖(F u : E)‖ ^ 2 = 1 := by
      have : ‖(F u : E) + (F mu : E)‖ ^ 2 = 0 := by simp [hsum_zero]
      linarith
    have hnorm1 : ‖(F u : E)‖ = 1 := by nlinarith [norm_nonneg (F u : E)]
    exact ⟨hnorm1, eq_neg_of_add_eq_zero_right hsum_zero⟩
  have hRadial : ∀ (u : closedBall (0 : E) 1), ‖(u : E)‖ = 1 →
      ∀ {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1),
      (F ⟨t • (u : E), hmem_smul ht0 ht1 u⟩ : E) = t • (F u : E) := by
    intro u hu t ht0 ht1
    obtain ⟨hFu_norm, hFu_neg⟩ := hSphere u hu
    let w : closedBall (0 : E) 1 := F u
    let mw : closedBall (0 : E) 1 := ⟨-(w : E), hmem_neg w⟩
    let tw : closedBall (0 : E) 1 := ⟨t • (w : E), hmem_smul ht0 ht1 w⟩
    let tu : closedBall (0 : E) 1 := ⟨t • (u : E), hmem_smul ht0 ht1 u⟩
    have hGw : G w = u := hGF u
    have hGmw : G mw = ⟨-(u : E), hmem_neg u⟩ := by
      have hFmu : F ⟨-(u : E), hmem_neg u⟩ = mw := Subtype.ext hFu_neg
      exact hFmu ▸ hGF ⟨-(u : E), hmem_neg u⟩
    have h1 : ‖(G tw : E) + (u : E)‖ ≤ 1 + t := by
      have h := hGlip tw mw
      have hsubG : (G tw : E) - (G mw : E) = (G tw : E) + (u : E) := by
        rw [hGmw]; change (G tw : E) - -(u : E) = _; rw [sub_neg_eq_add]
      have hsubW : ‖(tw : E) - (mw : E)‖ = 1 + t := by
        change ‖t • (w : E) - -(w : E)‖ = 1 + t
        rw [sub_neg_eq_add, show t • (w : E) + (w : E) = (1 + t) • (w : E) by module,
          norm_smul, Real.norm_of_nonneg (by linarith), hFu_norm, mul_one]
      rwa [hsubG, hsubW] at h
    have h2 : ‖(G tw : E) - (u : E)‖ ≤ 1 - t := by
      have h := hGlip tw w
      have hsubG : (G tw : E) - (G w : E) = (G tw : E) - (u : E) := by rw [hGw]
      have hsubW : ‖(tw : E) - (w : E)‖ = 1 - t := by
        change ‖t • (w : E) - (w : E)‖ = 1 - t
        rw [show t • (w : E) - (w : E) = (-(1 - t)) • (w : E) by module,
          norm_smul, norm_neg, Real.norm_of_nonneg (by linarith), hFu_norm, mul_one]
      rwa [hsubG, hsubW] at h
    set z : E := (G tw : E)
    have h1sq : ‖z + (u : E)‖ ^ 2 ≤ (1 + t) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h2sq : ‖z - (u : E)‖ ^ 2 ≤ (1 - t) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h2 2
    have hid : (1 - t) * ‖z + (u : E)‖ ^ 2 + (1 + t) * ‖z - (u : E)‖ ^ 2 =
        2 * ‖z - t • (u : E)‖ ^ 2 + 2 * (1 - t ^ 2) := by
      rw [norm_add_sq_real, norm_sub_sq_real, norm_sub_sq_real, norm_smul,
        Real.norm_of_nonneg ht0, hu, mul_one, inner_smul_right]
      ring
    have hcomb : (1 - t) * ‖z + (u : E)‖ ^ 2 + (1 + t) * ‖z - (u : E)‖ ^ 2 ≤ 2 * (1 - t ^ 2) := by
      have ha : (1 - t) * ‖z + (u : E)‖ ^ 2 ≤ (1 - t) * (1 + t) ^ 2 :=
        mul_le_mul_of_nonneg_left h1sq (by linarith)
      have hb : (1 + t) * ‖z - (u : E)‖ ^ 2 ≤ (1 + t) * (1 - t) ^ 2 :=
        mul_le_mul_of_nonneg_left h2sq (by linarith)
      linarith [show (1 - t) * (1 + t) ^ 2 + (1 + t) * (1 - t) ^ 2 = 2 * (1 - t ^ 2) by ring]
    have hztu_sq : ‖z - t • (u : E)‖ ^ 2 ≤ 0 := by linarith
    have hztu : z = t • (u : E) :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hztu_sq (sq_nonneg _))))
    have hGeq : G tw = tu := Subtype.ext hztu
    have hFtu : F tu = tw := by rw [← hGeq, hFG]
    exact congrArg Subtype.val hFtu
  have hInnerSphere : ∀ u v : closedBall (0 : E) 1, ‖(u : E)‖ = 1 → ‖(v : E)‖ = 1 →
      ⟪(F u : E), (F v : E)⟫ = ⟪(u : E), (v : E)⟫ := by
    intro u v hu hv
    have hle_inner : ∀ a b : closedBall (0 : E) 1, ‖(a : E)‖ = 1 → ‖(b : E)‖ = 1 →
        ⟪(F a : E), (F b : E)⟫ ≤ ⟪(a : E), (b : E)⟫ := by
      intro a b ha hb
      have hFa := (hSphere a ha).1
      have hFb := (hSphere b hb).1
      have hnc := hFnc a b
      rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm] at hnc
      have hnc2 : ‖(a : E) - (b : E)‖ ^ 2 ≤ ‖(F a : E) - (F b : E)‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnc 2
      rw [norm_sub_sq_real, norm_sub_sq_real, ha, hb, hFa, hFb] at hnc2
      linarith
    have h1 := hle_inner u v hu hv
    let mv : closedBall (0 : E) 1 := ⟨-(v : E), hmem_neg v⟩
    have hmv : ‖(mv : E)‖ = 1 := by simpa [mv] using hv
    have h2 := hle_inner u mv hu hmv
    rw [(hSphere v hv).2, inner_neg_right] at h2
    change -⟪(F u : E), (F v : E)⟫ ≤ ⟪(u : E), -(v : E)⟫ at h2
    rw [inner_neg_right] at h2
    linarith
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · have : Subsingleton (closedBall (0 : E) 1) := inferInstance
    exact isometry_subsingleton
  · obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
    have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀
    let u₀_val : E := ‖v₀‖⁻¹ • v₀
    have hu₀_norm : ‖u₀_val‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv₀_pos.le), inv_mul_cancel₀ hv₀_pos.ne']
    let u₀ : closedBall (0 : E) 1 := ⟨u₀_val, by rw [mem_closedBall_zero_iff, hu₀_norm]⟩
    have hZero : (F ⟨0, by simp⟩ : E) = 0 := by
      simpa using hRadial u₀ hu₀_norm le_rfl zero_le_one
    have hNorm : ∀ x : closedBall (0 : E) 1, ‖(F x : E)‖ = ‖(x : E)‖ := by
      intro x
      by_cases hx : (x : E) = 0
      · have hx0 : x = ⟨0, by simp⟩ := Subtype.ext hx
        simp [hx0, hZero]
      · have hx_pos : 0 < ‖(x : E)‖ := norm_pos_iff.mpr hx
        have hx_le : ‖(x : E)‖ ≤ 1 := mem_closedBall_zero_iff.mp x.property
        let ux_val : E := ‖(x : E)‖⁻¹ • (x : E)
        have hux_norm : ‖ux_val‖ = 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le),
            inv_mul_cancel₀ hx_pos.ne']
        let ux : closedBall (0 : E) 1 := ⟨ux_val, by rw [mem_closedBall_zero_iff, hux_norm]⟩
        have hx_eq : x = ⟨‖(x : E)‖ • (ux : E), hmem_smul hx_pos.le hx_le ux⟩ :=
          Subtype.ext (by simp [ux, ux_val, smul_smul, mul_inv_cancel₀ hx_pos.ne'])
        conv_lhs => rw [hx_eq]
        rw [hRadial ux hux_norm hx_pos.le hx_le, norm_smul,
          Real.norm_of_nonneg hx_pos.le, (hSphere ux hux_norm).1, mul_one]
    have hInner : ∀ x y : closedBall (0 : E) 1, ⟪(F x : E), (F y : E)⟫ = ⟪(x : E), (y : E)⟫ := by
      intro x y
      by_cases hx : (x : E) = 0
      · have hx0 : x = ⟨0, by simp⟩ := Subtype.ext hx
        simp [hx0, hZero]
      · by_cases hy : (y : E) = 0
        · have hy0 : y = ⟨0, by simp⟩ := Subtype.ext hy
          simp [hy0, hZero]
        · have hx_pos : 0 < ‖(x : E)‖ := norm_pos_iff.mpr hx
          have hy_pos : 0 < ‖(y : E)‖ := norm_pos_iff.mpr hy
          have hx_le : ‖(x : E)‖ ≤ 1 := mem_closedBall_zero_iff.mp x.property
          have hy_le : ‖(y : E)‖ ≤ 1 := mem_closedBall_zero_iff.mp y.property
          let ux : closedBall (0 : E) 1 := ⟨‖(x : E)‖⁻¹ • (x : E), by
            rw [mem_closedBall_zero_iff, norm_smul,
              Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_cancel₀ hx_pos.ne']⟩
          let uy : closedBall (0 : E) 1 := ⟨‖(y : E)‖⁻¹ • (y : E), by
            rw [mem_closedBall_zero_iff, norm_smul,
              Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le), inv_mul_cancel₀ hy_pos.ne']⟩
          have hux_norm : ‖(ux : E)‖ = 1 := by
            change ‖‖(x : E)‖⁻¹ • (x : E)‖ = 1
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le),
              inv_mul_cancel₀ hx_pos.ne']
          have huy_norm : ‖(uy : E)‖ = 1 := by
            change ‖‖(y : E)‖⁻¹ • (y : E)‖ = 1
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le),
              inv_mul_cancel₀ hy_pos.ne']
          have hx_eq : x = ⟨‖(x : E)‖ • (ux : E), hmem_smul hx_pos.le hx_le ux⟩ :=
            Subtype.ext (by simp [ux, smul_smul, mul_inv_cancel₀ hx_pos.ne'])
          have hy_eq : y = ⟨‖(y : E)‖ • (uy : E), hmem_smul hy_pos.le hy_le uy⟩ :=
            Subtype.ext (by simp [uy, smul_smul, mul_inv_cancel₀ hy_pos.ne'])
          have hFx : (F x : E) = ‖(x : E)‖ • (F ux : E) := by
            conv_lhs => rw [hx_eq]
            exact hRadial ux hux_norm hx_pos.le hx_le
          have hFy : (F y : E) = ‖(y : E)‖ • (F uy : E) := by
            conv_lhs => rw [hy_eq]
            exact hRadial uy huy_norm hy_pos.le hy_le
          have hx_val : (x : E) = ‖(x : E)‖ • (ux : E) := by
            simp [ux, smul_smul, mul_inv_cancel₀ hx_pos.ne']
          have hy_val : (y : E) = ‖(y : E)‖ • (uy : E) := by
            simp [uy, smul_smul, mul_inv_cancel₀ hy_pos.ne']
          rw [hFx, hFy, inner_smul_left, inner_smul_right, hInnerSphere ux uy hux_norm huy_norm]
          conv_rhs => rw [hx_val, hy_val, inner_smul_left, inner_smul_right]
    refine Isometry.of_dist_eq fun x y ↦ ?_
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    have hsq : ‖(F x : E) - (F y : E)‖ ^ 2 = ‖(x : E) - (y : E)‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_sub_sq_real, hNorm x, hNorm y, hInner x y]
    nlinarith [norm_nonneg ((F x : E) - (F y : E)), norm_nonneg ((x : E) - (y : E))]

/-- Every closed ball `closedBall c r` in a real inner product space `E` is expand-contract
plastic. -/
theorem isECPlasticSpace_closedBall_of_innerProductSpace (c : E) (r : ℝ) :
    IsECPlasticSpace (closedBall c r) := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · have : IsEmpty (closedBall c r) := ⟨fun x ↦ (mem_closedBall.mp x.property).not_gt
      (hr.trans_le dist_nonneg)⟩
    exact isECPlasticSpace_of_subsingleton
  · have : Subsingleton (closedBall c 0) :=
      ⟨fun x y ↦ Subtype.ext (by
        have hx : (x : E) = c := dist_le_zero.mp (mem_closedBall.mp x.property)
        have hy : (y : E) = c := dist_le_zero.mp (mem_closedBall.mp y.property)
        exact hx.trans hy.symm)⟩
    exact isECPlasticSpace_of_subsingleton
  · intro f hfbij hfnc
    have hto : ∀ u : closedBall (0 : E) 1, c + r • (u : E) ∈ closedBall c r := by
      intro u
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hr.le]
      exact mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.mp u.property)
    have hfrom : ∀ x : closedBall c r, r⁻¹ • ((x : E) - c) ∈ closedBall (0 : E) 1 := by
      intro x
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
      have hx : ‖(x : E) - c‖ ≤ r := by rw [← dist_eq_norm, ← mem_closedBall]; exact x.property
      exact (inv_mul_le_iff₀ hr).mpr (by linarith)
    let φ : closedBall (0 : E) 1 ≃ closedBall c r :=
      { toFun := fun u ↦ ⟨c + r • (u : E), hto u⟩
        invFun := fun x ↦ ⟨r⁻¹ • ((x : E) - c), hfrom x⟩
        left_inv := fun u ↦ Subtype.ext (by simp [smul_smul, inv_mul_cancel₀ hr.ne'])
        right_inv := fun x ↦ Subtype.ext (by simp [smul_smul, mul_inv_cancel₀ hr.ne']) }
    have hφ_dist : ∀ u v : closedBall (0 : E) 1, dist (φ u) (φ v) = r * dist u v := by
      intro u v
      rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
      change ‖(c + r • (u : E)) - (c + r • (v : E))‖ = r * ‖(u : E) - (v : E)‖
      rw [show (c + r • (u : E)) - (c + r • (v : E)) = r • ((u : E) - (v : E)) by module,
        norm_smul, Real.norm_of_nonneg hr.le]
    have hφsymm_dist : ∀ x y : closedBall c r, dist (φ.symm x) (φ.symm y) = r⁻¹ * dist x y := by
      intro x y
      have h := hφ_dist (φ.symm x) (φ.symm y)
      rw [φ.apply_symm_apply, φ.apply_symm_apply] at h
      calc dist (φ.symm x) (φ.symm y)
          = r⁻¹ * (r * dist (φ.symm x) (φ.symm y)) := by
              rw [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
        _ = r⁻¹ * dist x y := by rw [← h]
    let g : closedBall (0 : E) 1 → closedBall (0 : E) 1 := φ.symm ∘ f ∘ φ
    have hgbij : Bijective g := φ.symm.bijective.comp (hfbij.comp φ.bijective)
    have hgnc : IsNoncontractive g := by
      intro u v
      simp only [g, comp_apply, hφsymm_dist]
      have hfuv := hfnc (φ u) (φ v)
      rw [hφ_dist] at hfuv
      calc dist u v = r⁻¹ * (r * dist u v) := by
              rw [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
        _ ≤ r⁻¹ * dist (f (φ u)) (f (φ v)) :=
              mul_le_mul_of_nonneg_left hfuv (inv_nonneg.mpr hr.le)
    have hgiso : Isometry g := isECPlasticSpace_unitBall g hgbij hgnc
    refine Isometry.of_dist_eq fun x y ↦ ?_
    have hgxy : dist (g (φ.symm x)) (g (φ.symm y)) = dist (φ.symm x) (φ.symm y) :=
      hgiso.dist_eq (φ.symm x) (φ.symm y)
    simp only [g, comp_apply, φ.apply_symm_apply, hφsymm_dist] at hgxy
    exact mul_left_cancel₀ (inv_ne_zero hr.ne') hgxy

end InnerProductBall

section RealNonPlastic

/-- The Euclidean line `ℝ` is not expand-contract plastic: `x ↦ 2 * x` is a noncontractive
bijection that strictly increases positive distances. -/
theorem not_isECPlasticSpace_real : ¬ IsECPlasticSpace ℝ := by
  intro h
  let f : ℝ → ℝ := fun x ↦ 2 * x
  have hbij : Bijective f :=
    ⟨fun x y hxy ↦ by dsimp [f] at hxy; linarith,
     fun y ↦ ⟨y / 2, by dsimp [f]; ring⟩⟩
  have hnc : IsNoncontractive f := fun x y ↦ by
    simp only [f, Real.dist_eq]
    have : |2 * x - 2 * y| = 2 * |x - y| := by
      rw [show 2 * x - 2 * y = 2 * (x - y) by ring, abs_mul, abs_of_pos two_pos]
    linarith [abs_nonneg (x - y)]
  have hiso : Isometry f := h f hbij hnc
  have hd := hiso.dist_eq 0 1
  simp [f, Real.dist_eq] at hd

end RealNonPlastic

end Metric
