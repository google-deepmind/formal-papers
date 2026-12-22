module

public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Topology.EMetricSpace.Basic

/-!
# Categories of Extended Pseudometric Spaces, Quotients, and Cocompleteness

Develops non-expansive maps (`Metric.NonExpansiveMap`), the concrete categories of extended
pseudometric spaces (`CategoryTheory.PseudoEMetricCat`), extended metric spaces
(`CategoryTheory.EMetricCat`), ordinary metric spaces (`CategoryTheory.MetricCat`), and finite
extended pseudometric spaces (`CategoryTheory.FinPseudoEMetricCat`), together with disjoint-union
extended pseudometric coproducts (`Metric.SigmaPseudoEMetric`), $\sim$-path quotient extended
pseudometrics (`Metric.IsSimPath`, `Metric.quotientEdist`, `Metric.QuotPseudoEMetric`),
coequalizers, and small cocompleteness (`HasColimits PseudoEMetricCat.{u}` and
`HasColimitsOfSize.{0, 0} PseudoEMetricCat.{u}`). We also prove that `MetricCat` lacks binary
coproducts of nonempty spaces (`CategoryTheory.MetricCat.not_hasColimit_pair`), that
`FinPseudoEMetricCat` is finitely cocomplete
(`CategoryTheory.FinPseudoEMetricCat.instHasFiniteColimits`) yet lacks countable coproducts
(`CategoryTheory.FinPseudoEMetricCat.not_hasColimit_countable_punit`), and exhibit a 4-point
shortcut configuration where naive infimum quotient distances violate the triangle inequality while
`Metric.quotientEdist` satisfies it (`Metric.naiveQuotient_breaks_triangle`). All results are proved
under standard Lean axioms.

## Main declarations

- `Metric.NonExpansiveMap`: bundled $1$-Lipschitz maps between extended pseudometric spaces.
- `Metric.SigmaPseudoEMetric`, `Metric.sigmaPseudoEMetricSpace`, `Metric.sigmaEMetricSpace`:
  disjoint-union extended (pseudo)metric assigning distance `⊤` across distinct summands.
- `Metric.IsSimPath`, `Metric.simPathLength`, `Metric.quotientEdist`, `Metric.QuotPseudoEMetric`:
  $\sim$-paths, path lengths, quotient extended pseudometric, universal property, ball enlargement,
  and induced maps into quotients.
- `CategoryTheory.PseudoEMetricCat`, `CategoryTheory.EMetricCat`, `CategoryTheory.MetricCat`,
  `CategoryTheory.finitePseudoEMetricProp`, `CategoryTheory.FinPseudoEMetricCat`: concrete
  categories, forgetful functors, full/faithful embeddings, and finite full subcategory.
- `CategoryTheory.MetricCat.not_hasColimit_pair`: binary coproducts of nonempty metric spaces fail
  to exist in `MetricCat`.
- `CategoryTheory.PseudoEMetricCat.instHasCoproducts`,
  `CategoryTheory.PseudoEMetricCat.instHasCoequalizers`,
  `CategoryTheory.PseudoEMetricCat.instHasColimits`,
  `CategoryTheory.PseudoEMetricCat.instHasColimitsOfSizeZero`: arbitrary coproducts, coequalizers,
  and small cocompleteness of `PseudoEMetricCat`.
- `CategoryTheory.FinPseudoEMetricCat.instHasFiniteColimits`,
  `CategoryTheory.FinPseudoEMetricCat.not_hasColimit_countable_punit`: finite cocompleteness and
  countable coproduct counterexample in `FinPseudoEMetricCat`.
- `Metric.naiveQuotient_breaks_triangle`: non-vacuous shortcut equivalence-class witness on `Fin 4`.

## References

* David Wegmann, *The Theory behind UMAP?*, arXiv:2603.03375 (2026) (source licensed under CC BY
  4.0).
-/

public section

open CategoryTheory Limits Set
open scoped ENNReal NNReal Topology

universe u v w

namespace Metric

section NonExpansiveMap

/-- A non-expansive ($1$-Lipschitz) map `f : α → β` between extended pseudometric spaces,
satisfying `edist (f x) (f y) ≤ edist x y` for all `x, y : α`. -/
structure NonExpansiveMap (α : Type u) (β : Type v)
    [PseudoEMetricSpace α] [PseudoEMetricSpace β] where
  /-- The underlying function. -/
  toFun : α → β
  /-- The $1$-Lipschitz property `LipschitzWith 1 toFun`. -/
  lipschitzWith_one' : LipschitzWith 1 toFun

/-- The identity non-expansive map on `α`. -/
@[expose]
def NonExpansiveMap.id (α : Type u) [PseudoEMetricSpace α] : NonExpansiveMap α α where
  toFun := _root_.id
  lipschitzWith_one' := LipschitzWith.id

/-- Constant non-expansive map `fun _ ↦ y`. -/
@[expose]
def NonExpansiveMap.const (α : Type u) {β : Type v} [PseudoEMetricSpace α]
    [PseudoEMetricSpace β] (y : β) : NonExpansiveMap α β where
  toFun _ := y
  lipschitzWith_one' := (LipschitzWith.const y).weaken zero_le_one

section Basic
variable {α : Type u} {β : Type v} {γ : Type w}
  [PseudoEMetricSpace α] [PseudoEMetricSpace β] [PseudoEMetricSpace γ]

instance instFunLikeNonExpansiveMap : FunLike (NonExpansiveMap α β) α β where
  coe := NonExpansiveMap.toFun
  coe_injective := by
    intro f g h; cases f; cases g; congr

instance instContinuousMapClassNonExpansiveMap :
    ContinuousMapClass (NonExpansiveMap α β) α β where
  map_continuous f := f.lipschitzWith_one'.continuous

/-- Extensionality for non-expansive maps. -/
@[ext]
theorem NonExpansiveMap.ext {f g : NonExpansiveMap α β} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Definitional formula for applying a `NonExpansiveMap`. -/
@[simp, grind =]
theorem NonExpansiveMap.coe_mk (f : α → β) (hf : LipschitzWith 1 f) :
    ((⟨f, hf⟩ : NonExpansiveMap α β) : α → β) = f := rfl

/-- Construct a `NonExpansiveMap` directly from the extended distance inequality
`∀ x y, edist (f x) (f y) ≤ edist x y`. -/
@[expose]
def NonExpansiveMap.ofEDistLe (f : α → β) (hf : ∀ x y, edist (f x) (f y) ≤ edist x y) :
    NonExpansiveMap α β where
  toFun := f
  lipschitzWith_one' := LipschitzWith.of_edist_le hf

@[simp, grind =]
theorem NonExpansiveMap.ofEDistLe_apply (f : α → β)
    (hf : ∀ x y, edist (f x) (f y) ≤ edist x y) (x : α) :
    NonExpansiveMap.ofEDistLe f hf x = f x := rfl

/-- The underlying map satisfies `LipschitzWith 1`. -/
theorem NonExpansiveMap.lipschitzWith (f : NonExpansiveMap α β) : LipschitzWith 1 f :=
  f.lipschitzWith_one'

/-- Non-expansiveness bound on extended distances. -/
theorem NonExpansiveMap.edist_le (f : NonExpansiveMap α β) (x y : α) :
    edist (f x) (f y) ≤ edist x y := by
  simpa only [ENNReal.coe_one, one_mul] using f.lipschitzWith x y

/-- Every non-expansive map is uniformly continuous. -/
theorem NonExpansiveMap.uniformContinuous (f : NonExpansiveMap α β) : UniformContinuous f :=
  f.lipschitzWith.uniformContinuous

/-- Every non-expansive map is continuous. -/
theorem NonExpansiveMap.continuous (f : NonExpansiveMap α β) : Continuous f :=
  f.lipschitzWith.continuous

@[simp, grind =]
theorem NonExpansiveMap.id_apply (x : α) : NonExpansiveMap.id α x = x := rfl

@[simp, grind =]
theorem NonExpansiveMap.const_apply (y : β) (x : α) : NonExpansiveMap.const α y x = y := rfl

/-- Composition of non-expansive maps. -/
@[expose]
def NonExpansiveMap.comp (g : NonExpansiveMap β γ) (f : NonExpansiveMap α β) :
    NonExpansiveMap α γ where
  toFun := g ∘ f
  lipschitzWith_one' := by
    simpa only [mul_one] using g.lipschitzWith.comp f.lipschitzWith

@[simp, grind =]
theorem NonExpansiveMap.comp_apply (g : NonExpansiveMap β γ) (f : NonExpansiveMap α β) (x : α) :
    g.comp f x = g (f x) := rfl

@[simp]
theorem NonExpansiveMap.comp_id (f : NonExpansiveMap α β) :
    f.comp (NonExpansiveMap.id α) = f := rfl

@[simp]
theorem NonExpansiveMap.id_comp (f : NonExpansiveMap α β) :
    (NonExpansiveMap.id β).comp f = f := rfl

end Basic

theorem NonExpansiveMap.comp_assoc {α β γ δ : Type*}
    [PseudoEMetricSpace α] [PseudoEMetricSpace β] [PseudoEMetricSpace γ] [PseudoEMetricSpace δ]
    (h : NonExpansiveMap γ δ) (g : NonExpansiveMap β γ) (f : NonExpansiveMap α β) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

end NonExpansiveMap

section SigmaPseudoEMetric

/-- Disjoint union carrier `Σ i, E i` equipped with the extended pseudometric assigning `⊤`
between distinct components. -/
@[expose]
def SigmaPseudoEMetric {ι : Type w} (E : ι → Type u) : Type (max w u) :=
  Σ i, E i

/-- Injection of the `i`-th component into `SigmaPseudoEMetric E`. -/
@[expose]
def SigmaPseudoEMetric.mk {ι : Type w} {E : ι → Type u} (i : ι) (x : E i) :
    SigmaPseudoEMetric E :=
  ⟨i, x⟩

/-- Index component of an element of `SigmaPseudoEMetric E`. -/
@[expose]
def SigmaPseudoEMetric.fst {ι : Type w} {E : ι → Type u} (x : SigmaPseudoEMetric E) : ι :=
  Sigma.fst x

/-- Fiber element of an element of `SigmaPseudoEMetric E`. -/
@[expose]
def SigmaPseudoEMetric.snd {ι : Type w} {E : ι → Type u} (x : SigmaPseudoEMetric E) : E x.fst :=
  Sigma.snd x

@[simp, grind =]
theorem SigmaPseudoEMetric.fst_mk {ι : Type w} {E : ι → Type u} (i : ι) (x : E i) :
    (SigmaPseudoEMetric.mk i x).fst = i := rfl

@[simp, grind =]
theorem SigmaPseudoEMetric.snd_mk {ι : Type w} {E : ι → Type u} (i : ι) (x : E i) :
    (SigmaPseudoEMetric.mk i x).snd = x := rfl

/-- Eta reconstruction for `SigmaPseudoEMetric E`. -/
@[simp]
theorem SigmaPseudoEMetric.eta {ι : Type w} {E : ι → Type u} (x : SigmaPseudoEMetric E) :
    SigmaPseudoEMetric.mk x.fst x.snd = x := rfl

/-- Existential decomposition of a point in `SigmaPseudoEMetric E`. -/
theorem SigmaPseudoEMetric.exists_mk {ι : Type w} {E : ι → Type u} (x : SigmaPseudoEMetric E) :
    ∃ i y, x = SigmaPseudoEMetric.mk i y :=
  ⟨x.1, x.2, rfl⟩

/-- Induction principle for `SigmaPseudoEMetric E`. -/
@[elab_as_elim]
theorem SigmaPseudoEMetric.induction {ι : Type w} {E : ι → Type u}
    {motive : SigmaPseudoEMetric E → Prop} (h : ∀ i y, motive (SigmaPseudoEMetric.mk i y))
    (x : SigmaPseudoEMetric E) : motive x :=
  h x.1 x.2

/-- Injectivity of `SigmaPseudoEMetric.mk` within a fixed component. -/
theorem SigmaPseudoEMetric.mk_inj {ι : Type w} {E : ι → Type u} {i : ι} {x y : E i} :
    SigmaPseudoEMetric.mk i x = SigmaPseudoEMetric.mk i y ↔ x = y :=
  ⟨fun h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2, congrArg (SigmaPseudoEMetric.mk i)⟩

/-- Disjoint components give distinct points in `SigmaPseudoEMetric E`. -/
theorem SigmaPseudoEMetric.mk_ne {ι : Type w} {E : ι → Type u} {i j : ι} (hij : i ≠ j)
    (x : E i) (y : E j) : SigmaPseudoEMetric.mk i x ≠ SigmaPseudoEMetric.mk j y :=
  fun h ↦ hij (congrArg SigmaPseudoEMetric.fst h)

/-- Canonical equivalence between `SigmaPseudoEMetric E` and `Σ i, E i`. -/
@[expose]
def SigmaPseudoEMetric.equivSigma {ι : Type w} (E : ι → Type u) :
    SigmaPseudoEMetric E ≃ Σ i, E i :=
  Equiv.refl _

/-- Eliminator from `SigmaPseudoEMetric E` determined by a family of functions. -/
@[expose]
def SigmaPseudoEMetric.elim {ι : Type w} {E : ι → Type u} {β : Type*}
    (f : ∀ i, E i → β) : SigmaPseudoEMetric E → β :=
  fun ⟨i, x⟩ ↦ f i x

@[simp, grind =]
theorem SigmaPseudoEMetric.elim_mk {ι : Type w} {E : ι → Type u} {β : Type*}
    (f : ∀ i, E i → β) (i : ι) (x : E i) :
    SigmaPseudoEMetric.elim f (SigmaPseudoEMetric.mk i x) = f i x := rfl

instance instFiniteSigmaPseudoEMetric {ι : Type w} {E : ι → Type u}
    [Finite ι] [∀ i, Finite (E i)] : Finite (SigmaPseudoEMetric E) :=
  inferInstanceAs (Finite (Σ i, E i))

/-- Extended distance on `Σ i, E i` equal to `edist` inside each fiber and `⊤` across distinct
fibers. -/
@[expose]
noncomputable def sigmaEDist {ι : Type w} (E : ι → Type u) [∀ i, EDist (E i)] :
    (Σ i, E i) → (Σ i, E i) → ℝ≥0∞
  | ⟨i, x⟩, ⟨j, y⟩ => by
    classical
    exact if h : i = j then edist x (cast (congrArg E h.symm) y) else ⊤

/-- Definitional formula for `Metric.sigmaEDist`. -/
theorem sigmaEDist_def {ι : Type w} (E : ι → Type u) [∀ i, EDist (E i)]
    (a b : Σ i, E i) :
    sigmaEDist E a b =
      (by classical
        exact if h : a.1 = b.1 then edist a.2 (cast (congrArg E h.symm) b.2) else ⊤) := by
  cases a; cases b; rfl

@[simp, grind =]
theorem sigmaEDist_same {ι : Type w} (E : ι → Type u) [∀ i, EDist (E i)]
    (i : ι) (x y : E i) : sigmaEDist E ⟨i, x⟩ ⟨i, y⟩ = edist x y := by
  classical
  simp [sigmaEDist]

@[simp, grind =]
theorem sigmaEDist_ne {ι : Type w} (E : ι → Type u) [∀ i, EDist (E i)]
    {i j : ι} (h : i ≠ j) (x : E i) (y : E j) : sigmaEDist E ⟨i, x⟩ ⟨j, y⟩ = ⊤ := by
  classical
  simp [sigmaEDist, h]

/-- Extended pseudometric structure on a disjoint union `Σ i, E i` with infinite inter-component
distance. -/
@[expose, instance_reducible]
noncomputable def sigmaPseudoEMetricSpace {ι : Type w} (E : ι → Type u)
    [∀ i, PseudoEMetricSpace (E i)] : PseudoEMetricSpace (Σ i, E i) where
  edist := sigmaEDist E
  edist_self a := by rcases a with ⟨i, x⟩; rw [sigmaEDist_same, edist_self]
  edist_comm a b := by
    rcases a with ⟨i, x⟩; rcases b with ⟨j, y⟩
    by_cases h : i = j
    · subst h; simp only [sigmaEDist_same, edist_comm]
    · simp only [sigmaEDist_ne E h, sigmaEDist_ne E (Ne.symm h)]
  edist_triangle a b c := by
    rcases a with ⟨i, x⟩; rcases b with ⟨j, y⟩; rcases c with ⟨k, z⟩
    by_cases hij : i = j
    · subst hij
      by_cases hjk : i = k
      · subst hjk; simp only [sigmaEDist_same, edist_triangle]
      · simp only [sigmaEDist_ne E hjk, add_top, le_top]
    · simp only [sigmaEDist_ne E hij, top_add, le_top]

noncomputable instance instPseudoEMetricSpaceSigmaPseudoEMetric
    {ι : Type w} (E : ι → Type u) [∀ i, PseudoEMetricSpace (E i)] :
    PseudoEMetricSpace (SigmaPseudoEMetric E) :=
  sigmaPseudoEMetricSpace E

/-- Definitional characterization of `edist` on `SigmaPseudoEMetric E`. -/
theorem sigmaPseudoEMetric_edist_def {ι : Type w} {E : ι → Type u}
    [∀ i, PseudoEMetricSpace (E i)] (a b : SigmaPseudoEMetric E) :
    edist a b = sigmaEDist E a b := rfl

@[simp, grind =]
theorem sigmaPseudoEMetric_edist_same {ι : Type w} {E : ι → Type u}
    [∀ i, PseudoEMetricSpace (E i)] (i : ι) (x y : E i) :
    edist (SigmaPseudoEMetric.mk i x) (SigmaPseudoEMetric.mk i y) = edist x y :=
  sigmaEDist_same E i x y

@[simp, grind =]
theorem sigmaPseudoEMetric_edist_ne {ι : Type w} {E : ι → Type u}
    [∀ i, PseudoEMetricSpace (E i)] {i j : ι} (h : i ≠ j) (x : E i) (y : E j) :
    edist (SigmaPseudoEMetric.mk i x) (SigmaPseudoEMetric.mk j y) = ⊤ :=
  sigmaEDist_ne E h x y

/-- A map out of `SigmaPseudoEMetric E` is non-expansive iff each component is non-expansive. -/
theorem lipschitzWith_sigma_iff {ι : Type w} {E : ι → Type u} {Z : Type v}
    [∀ i, PseudoEMetricSpace (E i)] [PseudoEMetricSpace Z]
    (g : SigmaPseudoEMetric E → Z) :
    LipschitzWith 1 g ↔ ∀ i, LipschitzWith 1 (g ∘ SigmaPseudoEMetric.mk i) := by
  refine ⟨fun hg i x y ↦ ?_, fun hg a b ↦ ?_⟩
  · simpa only [Function.comp_apply, sigmaPseudoEMetric_edist_same] using
      hg (SigmaPseudoEMetric.mk i x) (SigmaPseudoEMetric.mk i y)
  · rcases a with ⟨i, x⟩
    rcases b with ⟨j, y⟩
    by_cases hij : i = j
    · subst hij
      change edist (g (SigmaPseudoEMetric.mk i x)) (g (SigmaPseudoEMetric.mk i y)) ≤
        (1 : ℝ≥0) * edist (SigmaPseudoEMetric.mk i x) (SigmaPseudoEMetric.mk i y)
      rw [sigmaPseudoEMetric_edist_same]
      exact hg i x y
    · change edist (g (SigmaPseudoEMetric.mk i x)) (g (SigmaPseudoEMetric.mk j y)) ≤
        (1 : ℝ≥0) * edist (SigmaPseudoEMetric.mk i x) (SigmaPseudoEMetric.mk j y)
      rw [sigmaPseudoEMetric_edist_ne hij, ENNReal.coe_one, one_mul]
      exact le_top

/-- If each factor `E i` is a separated `EMetricSpace`, then `Σ i, E i` with
`sigmaPseudoEMetricSpace` is an `EMetricSpace`. -/
@[expose, instance_reducible]
noncomputable def sigmaEMetricSpace {ι : Type w} (E : ι → Type u)
    [∀ i, EMetricSpace (E i)] : EMetricSpace (Σ i, E i) :=
  { sigmaPseudoEMetricSpace E with
    eq_of_edist_eq_zero := by
      rintro ⟨i, x⟩ ⟨j, y⟩ h
      by_cases hij : i = j
      · subst hij
        change sigmaEDist E ⟨i, x⟩ ⟨i, y⟩ = 0 at h
        rw [sigmaEDist_same] at h
        rw [eq_of_edist_eq_zero h]
      · change sigmaEDist E ⟨i, x⟩ ⟨j, y⟩ = 0 at h
        rw [sigmaEDist_ne E hij] at h
        exact absurd h ENNReal.top_ne_zero }

/-- Canonical inclusion `E i → SigmaPseudoEMetric E` is non-expansive. -/
@[expose]
noncomputable def SigmaPseudoEMetric.mkMap {ι : Type w} (E : ι → Type u)
    [∀ i, PseudoEMetricSpace (E i)] (i : ι) :
    NonExpansiveMap (E i) (SigmaPseudoEMetric E) where
  toFun := SigmaPseudoEMetric.mk i
  lipschitzWith_one' x y := by simp

@[simp, grind =]
theorem SigmaPseudoEMetric.mkMap_apply {ι : Type w} (E : ι → Type u)
    [∀ i, PseudoEMetricSpace (E i)] (i : ι) (x : E i) :
    SigmaPseudoEMetric.mkMap E i x = SigmaPseudoEMetric.mk i x := rfl

/-- Copairing of non-expansive maps out of `SigmaPseudoEMetric E` is non-expansive. -/
@[expose]
noncomputable def SigmaPseudoEMetric.descMap {ι : Type w} {E : ι → Type u} {N : Type v}
    [∀ i, PseudoEMetricSpace (E i)] [PseudoEMetricSpace N]
    (f : ∀ i, NonExpansiveMap (E i) N) :
    NonExpansiveMap (SigmaPseudoEMetric E) N where
  toFun := SigmaPseudoEMetric.elim (fun i x ↦ f i x)
  lipschitzWith_one' a b := by
    induction a using SigmaPseudoEMetric.induction with | h i x =>
    induction b using SigmaPseudoEMetric.induction with | h j y =>
    rw [ENNReal.coe_one, one_mul]
    by_cases h : i = j
    · subst h
      simpa only [SigmaPseudoEMetric.elim_mk, sigmaPseudoEMetric_edist_same] using
        (f i).edist_le x y
    · simp only [sigmaPseudoEMetric_edist_ne h, le_top]

@[simp, grind =]
theorem SigmaPseudoEMetric.descMap_mk {ι : Type w} {E : ι → Type u} {N : Type v}
    [∀ i, PseudoEMetricSpace (E i)] [PseudoEMetricSpace N]
    (f : ∀ i, NonExpansiveMap (E i) N) (i : ι) (x : E i) :
    SigmaPseudoEMetric.descMap f (SigmaPseudoEMetric.mk i x) = f i x := rfl

end SigmaPseudoEMetric

section SimPathAndQuotient

/-- A nonempty finite `r`-path `(p₁, q₁), ..., (pₙ, qₙ)` from `x` to `y` in `M`, meaning
`r x p₁`, `r qᵢ pᵢ₊₁`, and `r qₙ y`. -/
inductive IsSimPath {M : Type u} (r : M → M → Prop) : M → M → List (M × M) → Prop
  | single (x p q y : M) : r x p → r q y → IsSimPath r x y [(p, q)]
  | cons (x p q : M) {y : M} {rest : List (M × M)} :
      r x p → IsSimPath r q y rest → IsSimPath r x y ((p, q) :: rest)

/-- Total length of a list of pairs `(pᵢ, qᵢ)` measured by `edist pᵢ qᵢ`. -/
@[expose]
def simPathLength {M : Type u} [EDist M] (l : List (M × M)) : ℝ≥0∞ :=
  (l.map fun pq ↦ edist pq.1 pq.2).sum

/-- Definitional formula for `Metric.simPathLength`. -/
theorem simPathLength_def {M : Type u} [EDist M] (l : List (M × M)) :
    simPathLength l = (l.map fun pq ↦ edist pq.1 pq.2).sum := rfl

@[simp, grind =]
theorem simPathLength_nil {M : Type u} [EDist M] : simPathLength (M := M) [] = 0 := rfl

@[simp, grind =]
theorem simPathLength_cons {M : Type u} [EDist M] (pq : M × M) (l : List (M × M)) :
    simPathLength (pq :: l) = edist pq.1 pq.2 + simPathLength l := rfl

@[simp, grind =]
theorem simPathLength_append {M : Type u} [EDist M] (l₁ l₂ : List (M × M)) :
    simPathLength (l₁ ++ l₂) = simPathLength l₁ + simPathLength l₂ := by
  simp [simPathLength, List.map_append, List.sum_append]

/-- Reversing and swapping pairs preserves `simPathLength` in an extended pseudometric space. -/
theorem simPathLength_reverse_swap {M : Type u} [PseudoEMetricSpace M] (l : List (M × M)) :
    simPathLength (l.reverse.map Prod.swap) = simPathLength l := by
  induction l with
  | nil => simp
  | cons pq rest ih =>
    rw [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, simPathLength_append,
      simPathLength_cons, simPathLength_cons, simPathLength_nil, add_zero, ih, Prod.fst_swap,
      Prod.snd_swap, edist_comm, add_comm]

/-- Every `IsSimPath r x y l` is nonempty. -/
theorem IsSimPath.nonempty {M : Type u} {r : M → M → Prop} {x y : M} {l : List (M × M)}
    (h : IsSimPath r x y l) : l ≠ [] := by
  cases h <;> simp

/-- One-step direct path `[(x, y)]` when `r` is reflexive. -/
theorem IsSimPath.direct {M : Type u} {r : M → M → Prop} (hr : ∀ x, r x x) (x y : M) :
    IsSimPath r x y [(x, y)] :=
  IsSimPath.single x x y y (hr x) (hr y)

/-- Relabeling the start of an `IsSimPath` along an `r`-equivalent element. -/
theorem IsSimPath.trans_left {M : Type u} {r : M → M → Prop}
    (ht : ∀ ⦃a b c⦄, r a b → r b c → r a c)
    {x' x y : M} {l : List (M × M)} (hxx' : r x' x) (h : IsSimPath r x y l) :
    IsSimPath r x' y l := by
  cases h with
  | single _ p q _ hxp hqy => exact IsSimPath.single x' p q y (ht hxx' hxp) hqy
  | cons _ p q hxp hrest => exact IsSimPath.cons x' p q (ht hxx' hxp) hrest

/-- Relabeling the end of an `IsSimPath` along an `r`-equivalent element. -/
theorem IsSimPath.trans_right {M : Type u} {r : M → M → Prop}
    (ht : ∀ ⦃a b c⦄, r a b → r b c → r a c)
    {x y y' : M} {l : List (M × M)} (h : IsSimPath r x y l) (hyy' : r y y') :
    IsSimPath r x y' l := by
  induction h with
  | single a p q b hap hqb => exact IsSimPath.single a p q y' hap (ht hqb hyy')
  | cons a p q hxp _ ih => exact IsSimPath.cons a p q hxp (ih hyy')

/-- Appending a single step `(y, p')` to an `IsSimPath r x y l` ending at `y`, without requiring
reflexivity or transitivity of `r`. -/
theorem IsSimPath.snoc_self {M : Type u} {r : M → M → Prop}
    {x y p' z : M} {l : List (M × M)} (h : IsSimPath r x y l) (hpz : r p' z) :
    IsSimPath r x z (l ++ [(y, p')]) := by
  induction h with
  | single a p q b hap hqb =>
    exact IsSimPath.cons a p q hap (IsSimPath.single q b p' z hqb hpz)
  | cons a p q hxp _ ih =>
    exact IsSimPath.cons a p q hxp ih

/-- Concatenation of compatible `r`-paths when `r` is transitive. -/
theorem IsSimPath.append {M : Type u} {r : M → M → Prop}
    (ht : ∀ ⦃a b c⦄, r a b → r b c → r a c)
    {x y z : M} {l₁ l₂ : List (M × M)} (h₁ : IsSimPath r x y l₁) (h₂ : IsSimPath r y z l₂) :
    IsSimPath r x z (l₁ ++ l₂) := by
  induction h₁ with
  | single a p q b hap hqb =>
    exact IsSimPath.cons a p q hap (h₂.trans_left ht hqb)
  | cons a p q hxp _ ih =>
    exact IsSimPath.cons a p q hxp (ih h₂)

/-- Reversal of an `r`-path when `r` is symmetric. -/
theorem IsSimPath.reverse_swap {M : Type u} {r : M → M → Prop}
    (hs : ∀ ⦃a b⦄, r a b → r b a) {x y : M} {l : List (M × M)} (h : IsSimPath r x y l) :
    IsSimPath r y x (l.reverse.map Prod.swap) := by
  induction h with
  | single a p q b hap hqb =>
    simpa using IsSimPath.single b q p a (hs hqb) (hs hap)
  | cons a p q hxp _ ih =>
    rw [List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
    exact ih.snoc_self (hs hxp)

/-- Transporting an `r`-path along a function sending `r` to `s`. -/
theorem IsSimPath.map {M : Type u} {N : Type v} {r : M → M → Prop} {s : N → N → Prop}
    {f : M → N} (hf : ∀ a b, r a b → s (f a) (f b)) {x y : M} {l : List (M × M)}
    (h : IsSimPath r x y l) : IsSimPath s (f x) (f y) (l.map (Prod.map f f)) := by
  induction h with
  | single a p q b hap hqb =>
    exact IsSimPath.single (f a) (f p) (f q) (f b) (hf a p hap) (hf q b hqb)
  | cons a p q hxp _ ih =>
    exact IsSimPath.cons (f a) (f p) (f q) (hf a p hxp) ih

/-- Transporting an `r`-path through a map `f` that is constant on `r`-related pairs yields an
`Eq`-path whose length bounds `edist (f x) (f y)`. -/
theorem IsSimPath.edist_le_length_eq {N : Type v} [PseudoEMetricSpace N]
    {x y : N} {l : List (N × N)} (h : IsSimPath Eq x y l) :
    edist x y ≤ simPathLength l := by
  induction h with
  | single a p q b hap hqb =>
    subst hap hqb
    simp
  | cons a p q hxp _ ih =>
    subst hxp
    refine le_trans (edist_triangle a q _) ?_
    exact add_le_add_right ih _

/-- Non-expansive image of an `IsSimPath` does not increase `simPathLength`. -/
theorem simPathLength_map_le {M : Type u} {N : Type v}
    [PseudoEMetricSpace M] [PseudoEMetricSpace N]
    (f : NonExpansiveMap M N) (l : List (M × M)) :
    simPathLength (l.map (Prod.map f f)) ≤ simPathLength l := by
  induction l with
  | nil => simp
  | cons pq rest ih =>
    simp only [List.map_cons, simPathLength_cons]
    exact add_le_add (f.edist_le pq.1 pq.2) ih

/-- Quotient extended pseudometric distance between `x, y : M` wrt relation `r`, defined as the
infimum of lengths of `r`-paths from `x` to `y`. -/
@[expose]
noncomputable def quotientEdist {M : Type u} [EDist M] (r : M → M → Prop) (x y : M) : ℝ≥0∞ :=
  sInf (simPathLength '' { l | IsSimPath r x y l })

/-- Definitional formula for `Metric.quotientEdist`. -/
theorem quotientEdist_def {M : Type u} [EDist M] (r : M → M → Prop) (x y : M) :
    quotientEdist r x y = sInf (simPathLength '' { l | IsSimPath r x y l }) := rfl

/-- Every `r`-path from `x` to `y` bounds `quotientEdist r x y` above. -/
theorem quotientEdist_le_simPathLength {M : Type u} [EDist M] {r : M → M → Prop}
    {x y : M} {l : List (M × M)} (h : IsSimPath r x y l) :
    quotientEdist r x y ≤ simPathLength l :=
  sInf_le ⟨l, h, rfl⟩

/-- Lower bound criterion for `quotientEdist r x y`. -/
theorem le_quotientEdist {M : Type u} [EDist M] {r : M → M → Prop} {x y : M} {c : ℝ≥0∞}
    (h : ∀ l, IsSimPath r x y l → c ≤ simPathLength l) :
    c ≤ quotientEdist r x y := by
  refine le_sInf ?_
  rintro d ⟨l, hl, rfl⟩
  exact h l hl

/-- Direct distance dominates the quotient distance when `r` is reflexive. -/
theorem quotientEdist_le_edist {M : Type u} [EDist M] {r : M → M → Prop}
    (hr : ∀ x, r x x) (x y : M) : quotientEdist r x y ≤ edist x y := by
  simpa [simPathLength] using quotientEdist_le_simPathLength (IsSimPath.direct hr x y)

/-- Reflexivity of `quotientEdist`. -/
theorem quotientEdist_self {M : Type u} [PseudoEMetricSpace M] {r : M → M → Prop}
    (hr : ∀ x, r x x) (x : M) : quotientEdist r x x = 0 :=
  le_antisymm ((quotientEdist_le_edist hr x x).trans_eq (edist_self x)) bot_le

/-- Symmetry of `quotientEdist` when `r` is symmetric. -/
theorem quotientEdist_comm {M : Type u} [PseudoEMetricSpace M] {r : M → M → Prop}
    (hs : ∀ ⦃a b⦄, r a b → r b a) (x y : M) : quotientEdist r x y = quotientEdist r y x := by
  refine le_antisymm ?_ ?_
  · refine le_quotientEdist fun l hl ↦ ?_
    simpa only [simPathLength_reverse_swap] using
      quotientEdist_le_simPathLength (hl.reverse_swap hs)
  · refine le_quotientEdist fun l hl ↦ ?_
    simpa only [simPathLength_reverse_swap] using
      quotientEdist_le_simPathLength (hl.reverse_swap hs)

/-- Triangle inequality for `quotientEdist` when `r` is transitive. -/
theorem quotientEdist_triangle {M : Type u} [PseudoEMetricSpace M] {r : M → M → Prop}
    (ht : ∀ ⦃a b c⦄, r a b → r b c → r a c) (x y z : M) :
    quotientEdist r x z ≤ quotientEdist r x y + quotientEdist r y z := by
  rw [quotientEdist_def, quotientEdist_def, ENNReal.sInf_add]
  refine le_iInf₂ ?_
  rintro d₁ ⟨l₁, hl₁, rfl⟩
  rw [add_comm, quotientEdist_def, ENNReal.sInf_add]
  refine le_iInf₂ ?_
  rintro d₂ ⟨l₂, hl₂, rfl⟩
  rw [add_comm]
  exact (quotientEdist_le_simPathLength (hl₁.append ht hl₂)).trans_eq (simPathLength_append l₁ l₂)

/-- Left invariance of `quotientEdist` under an equivalence relation `r`. -/
theorem quotientEdist_congr_left {M : Type u} [PseudoEMetricSpace M] {r : M → M → Prop}
    (hs : ∀ ⦃a b⦄, r a b → r b a) (ht : ∀ ⦃a b c⦄, r a b → r b c → r a c)
    {x x' y : M} (hxx' : r x x') :
    quotientEdist r x y = quotientEdist r x' y :=
  le_antisymm
    (le_quotientEdist fun _ hl ↦ quotientEdist_le_simPathLength (hl.trans_left ht hxx'))
    (le_quotientEdist fun _ hl ↦ quotientEdist_le_simPathLength (hl.trans_left ht (hs hxx')))

/-- Congruence of `quotientEdist` in both arguments under an equivalence relation `r`. -/
theorem quotientEdist_congr {M : Type u} [PseudoEMetricSpace M] {r : M → M → Prop}
    (hs : ∀ ⦃a b⦄, r a b → r b a) (ht : ∀ ⦃a b c⦄, r a b → r b c → r a c)
    {x x' y y' : M} (hxx' : r x x') (hyy' : r y y') :
    quotientEdist r x y = quotientEdist r x' y' := by
  calc quotientEdist r x y
      = quotientEdist r x' y := quotientEdist_congr_left hs ht hxx'
    _ = quotientEdist r y x' := quotientEdist_comm hs x' y
    _ = quotientEdist r y' x' := quotientEdist_congr_left hs ht hyy'
    _ = quotientEdist r x' y' := quotientEdist_comm hs y' x'

/-- Non-expansive maps constant on `r`-related pairs factor cleanly against `quotientEdist`. -/
theorem edist_le_quotientEdist_of_nonExpansive {M : Type u} {N : Type v}
    [PseudoEMetricSpace M] [PseudoEMetricSpace N] {r : M → M → Prop}
    (f : NonExpansiveMap M N) (hf : ∀ a b, r a b → f a = f b) (x y : M) :
    edist (f x) (f y) ≤ quotientEdist r x y := by
  refine le_quotientEdist fun l hl ↦ ?_
  calc edist (f x) (f y)
      ≤ simPathLength (l.map (Prod.map f f)) := (hl.map hf).edist_le_length_eq
    _ ≤ simPathLength l := simPathLength_map_le f l

/-- Quotient extended pseudometric space on `M` by a `Setoid M`. -/
@[expose]
def QuotPseudoEMetric {M : Type u} (s : Setoid M) : Type u :=
  Quotient s

/-- Canonical quotient projection `M → QuotPseudoEMetric s`. -/
@[expose]
def QuotPseudoEMetric.mk {M : Type u} (s : Setoid M) (x : M) : QuotPseudoEMetric s :=
  Quotient.mk s x

/-- Equivalence of representatives gives equality in `QuotPseudoEMetric s`. -/
theorem QuotPseudoEMetric.sound {M : Type u} {s : Setoid M} {x y : M} (h : s.r x y) :
    QuotPseudoEMetric.mk s x = QuotPseudoEMetric.mk s y :=
  Quotient.sound h

/-- Equality in `QuotPseudoEMetric s` implies `s`-equivalence of representatives. -/
theorem QuotPseudoEMetric.exact {M : Type u} {s : Setoid M} {x y : M}
    (h : QuotPseudoEMetric.mk s x = QuotPseudoEMetric.mk s y) : s.r x y :=
  Quotient.exact h

/-- Surjectivity of `QuotPseudoEMetric.mk s`. -/
theorem QuotPseudoEMetric.mk_surjective {M : Type u} (s : Setoid M) :
    Function.Surjective (QuotPseudoEMetric.mk s) :=
  Quotient.mk_surjective

/-- Induction principle for `QuotPseudoEMetric s`. -/
@[elab_as_elim]
theorem QuotPseudoEMetric.ind {M : Type u} {s : Setoid M}
    {motive : QuotPseudoEMetric s → Prop} (h : ∀ x, motive (QuotPseudoEMetric.mk s x))
    (q : QuotPseudoEMetric s) : motive q :=
  Quotient.ind h q

/-- Lifting a function constant on `s`-classes to `QuotPseudoEMetric s`. -/
@[expose]
def QuotPseudoEMetric.lift {M : Type u} {β : Type v} {s : Setoid M}
    (f : M → β) (h : ∀ a b, s.r a b → f a = f b) : QuotPseudoEMetric s → β :=
  Quotient.lift f h

@[simp, grind =]
theorem QuotPseudoEMetric.lift_mk {M : Type u} {β : Type v} {s : Setoid M}
    (f : M → β) (h : ∀ a b, s.r a b → f a = f b) (x : M) :
    QuotPseudoEMetric.lift f h (QuotPseudoEMetric.mk s x) = f x := rfl

instance QuotPseudoEMetric.instFinite {M : Type u} (s : Setoid M) [Finite M] :
    Finite (QuotPseudoEMetric s) :=
  inferInstanceAs (Finite (Quotient s))

/-- Quotient extended distance function on `QuotPseudoEMetric s`. -/
@[expose]
noncomputable def QuotPseudoEMetric.quotEdist {M : Type u} [PseudoEMetricSpace M] (s : Setoid M) :
    QuotPseudoEMetric s → QuotPseudoEMetric s → ℝ≥0∞ :=
  @Quotient.lift₂ M M ℝ≥0∞ s s (quotientEdist s.r) fun _ _ _ _ h₁ h₂ ↦
    quotientEdist_congr (r := s.r) (fun _ _ h ↦ s.iseqv.symm h)
      (fun _ _ _ h₁' h₂' ↦ s.iseqv.trans h₁' h₂') h₁ h₂

/-- Value of `QuotPseudoEMetric.quotEdist` on equivalence class representatives. -/
theorem QuotPseudoEMetric.quotEdist_mk {M : Type u} [PseudoEMetricSpace M] (s : Setoid M)
    (x y : M) :
    QuotPseudoEMetric.quotEdist s (QuotPseudoEMetric.mk s x) (QuotPseudoEMetric.mk s y) =
      quotientEdist s.r x y := rfl

noncomputable instance QuotPseudoEMetric.instPseudoEMetricSpace {M : Type u}
    [PseudoEMetricSpace M] (s : Setoid M) :
    PseudoEMetricSpace (QuotPseudoEMetric s) where
  edist := QuotPseudoEMetric.quotEdist s
  edist_self x := by
    rcases QuotPseudoEMetric.mk_surjective s x with ⟨x, rfl⟩
    rw [QuotPseudoEMetric.quotEdist_mk]
    exact le_antisymm
      ((quotientEdist_le_edist (r := s.r) (fun _ ↦ s.iseqv.refl _) x x).trans_eq
        (edist_self x)) bot_le
  edist_comm x y := by
    rcases QuotPseudoEMetric.mk_surjective s x with ⟨x, rfl⟩
    rcases QuotPseudoEMetric.mk_surjective s y with ⟨y, rfl⟩
    rw [QuotPseudoEMetric.quotEdist_mk, QuotPseudoEMetric.quotEdist_mk]
    exact quotientEdist_comm (r := s.r) (fun _ _ h ↦ s.iseqv.symm h) x y
  edist_triangle x y z := by
    rcases QuotPseudoEMetric.mk_surjective s x with ⟨x, rfl⟩
    rcases QuotPseudoEMetric.mk_surjective s y with ⟨y, rfl⟩
    rcases QuotPseudoEMetric.mk_surjective s z with ⟨z, rfl⟩
    rw [QuotPseudoEMetric.quotEdist_mk, QuotPseudoEMetric.quotEdist_mk,
      QuotPseudoEMetric.quotEdist_mk]
    exact quotientEdist_triangle (r := s.r) (fun _ _ _ h₁ h₂ ↦ s.iseqv.trans h₁ h₂) x y z

@[simp, grind =]
theorem QuotPseudoEMetric.edist_mk {M : Type u} [PseudoEMetricSpace M] (s : Setoid M)
    (x y : M) :
    edist (QuotPseudoEMetric.mk s x) (QuotPseudoEMetric.mk s y) = quotientEdist s.r x y := rfl

/-- Quotient distances never exceed original distances. -/
theorem QuotPseudoEMetric.edist_mk_le {M : Type u} [PseudoEMetricSpace M] (s : Setoid M)
    (x y : M) :
    edist (QuotPseudoEMetric.mk s x) (QuotPseudoEMetric.mk s y) ≤ edist x y :=
  quotientEdist_le_edist (r := s.r) (fun _ ↦ s.iseqv.refl _) x y

/-- Canonical non-expansive projection `M → QuotPseudoEMetric s`. -/
@[expose]
noncomputable def QuotPseudoEMetric.mkMap {M : Type u} [PseudoEMetricSpace M] (s : Setoid M) :
    NonExpansiveMap M (QuotPseudoEMetric s) where
  toFun := QuotPseudoEMetric.mk s
  lipschitzWith_one' x y := by
    simpa only [ENNReal.coe_one, one_mul] using QuotPseudoEMetric.edist_mk_le s x y

@[simp, grind =]
theorem QuotPseudoEMetric.mkMap_apply {M : Type u} [PseudoEMetricSpace M] (s : Setoid M) (x : M) :
    QuotPseudoEMetric.mkMap s x = QuotPseudoEMetric.mk s x := rfl

/-- Quotients enlarge open `edist`-balls: `π '' eball x ε ⊆ eball (π x) ε`. -/
theorem QuotPseudoEMetric.image_eball_subset_eball {M : Type u} [PseudoEMetricSpace M]
    (s : Setoid M) (x : M) (ε : ℝ≥0∞) :
    QuotPseudoEMetric.mk s '' eball x ε ⊆ eball (QuotPseudoEMetric.mk s x) ε := by
  rintro _ ⟨y, hy, rfl⟩
  exact lt_of_le_of_lt (QuotPseudoEMetric.edist_mk_le s y x) hy

/-- Any non-expansive map `f : M → N` induces a non-expansive map `M → N / ~`. -/
@[expose]
noncomputable def QuotPseudoEMetric.compMk {M : Type u} {N : Type v}
    [PseudoEMetricSpace M] [PseudoEMetricSpace N] (s : Setoid N) (f : NonExpansiveMap M N) :
    NonExpansiveMap M (QuotPseudoEMetric s) :=
  (QuotPseudoEMetric.mkMap s).comp f

@[simp, grind =]
theorem QuotPseudoEMetric.compMk_apply {M : Type u} {N : Type v}
    [PseudoEMetricSpace M] [PseudoEMetricSpace N] (s : Setoid N) (f : NonExpansiveMap M N)
    (x : M) : QuotPseudoEMetric.compMk s f x = QuotPseudoEMetric.mk s (f x) := rfl

/-- Universal property of `QuotPseudoEMetric s`: any non-expansive `f : M → N` constant on
`s`-classes descends uniquely to a non-expansive map `QuotPseudoEMetric s → N`. -/
@[expose]
noncomputable def QuotPseudoEMetric.liftMap {M : Type u} {N : Type v}
    [PseudoEMetricSpace M] [PseudoEMetricSpace N] {s : Setoid M}
    (f : NonExpansiveMap M N) (hf : ∀ a b, s.r a b → f a = f b) :
    NonExpansiveMap (QuotPseudoEMetric s) N where
  toFun := QuotPseudoEMetric.lift f hf
  lipschitzWith_one' := by
    intro q₁ q₂
    induction q₁ using QuotPseudoEMetric.ind with | h x =>
    induction q₂ using QuotPseudoEMetric.ind with | h y =>
    simpa only [QuotPseudoEMetric.lift_mk, ENNReal.coe_one, one_mul, QuotPseudoEMetric.edist_mk]
      using edist_le_quotientEdist_of_nonExpansive f hf x y

@[simp, grind =]
theorem QuotPseudoEMetric.liftMap_mk {M : Type u} {N : Type v}
    [PseudoEMetricSpace M] [PseudoEMetricSpace N] {s : Setoid M}
    (f : NonExpansiveMap M N) (hf : ∀ a b, s.r a b → f a = f b) (x : M) :
    QuotPseudoEMetric.liftMap f hf (QuotPseudoEMetric.mk s x) = f x := rfl

/-- Uniqueness of the descended non-expansive map out of `QuotPseudoEMetric s`. -/
theorem QuotPseudoEMetric.liftMap_unique {M : Type u} {N : Type v}
    [PseudoEMetricSpace M] [PseudoEMetricSpace N] {s : Setoid M}
    (f : NonExpansiveMap M N) (hf : ∀ a b, s.r a b → f a = f b)
    (g : NonExpansiveMap (QuotPseudoEMetric s) N)
    (hg : g.comp (QuotPseudoEMetric.mkMap s) = f) :
    g = QuotPseudoEMetric.liftMap f hf := by
  ext q
  induction q using QuotPseudoEMetric.ind with
  | h x =>
    simpa only [NonExpansiveMap.comp_apply, QuotPseudoEMetric.mkMap_apply,
      QuotPseudoEMetric.liftMap_mk] using DFunLike.congr_fun hg x

/-- Naive infimum quotient distance `inf_{p ~ x, q ~ y} edist p q`, which fails the triangle
inequality when shortcut equivalence classes exist. -/
@[expose]
noncomputable def naiveQuotientEdist {M : Type u} [EDist M]
    (r : M → M → Prop) (x y : M) : ℝ≥0∞ :=
  sInf { d | ∃ p q, r x p ∧ r y q ∧ edist p q = d }

/-- Real line embedding for the 4-point shortcut configuration. -/
@[expose]
noncomputable def shortcutFin4Pos : Fin 4 → ℝ := ![0, 1, 10, 11]

/-- Extended pseudometric on `Fin 4` pulled back along `Metric.shortcutFin4Pos`. -/
@[expose, instance_reducible]
noncomputable def shortcutFin4PM : PseudoEMetricSpace (Fin 4) :=
  PseudoEMetricSpace.induced shortcutFin4Pos inferInstance

/-- Equivalence relation on `Fin 4` identifying `1` and `2`. -/
@[expose]
def shortcutFin4Setoid : Setoid (Fin 4) where
  r i j := i = j ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
  iseqv :=
    { refl _ := Or.inl rfl
      symm := by
        rintro a b (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      trans := by
        rintro a b c (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (rfl | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨h₁, h₂⟩)
        · exact Or.inr (Or.inr ⟨h₁, h₂⟩)
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · cases h₁
        · cases h₁; cases h₂; exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        · cases h₁; cases h₂; exact Or.inl rfl
        · cases h₁ }

private theorem shortcutFin4_edist (i j : Fin 4) :
    @edist (Fin 4) shortcutFin4PM.toEDist i j =
      ENNReal.ofReal |(shortcutFin4Pos i : ℝ) - shortcutFin4Pos j| := by
  change edist (shortcutFin4Pos i) (shortcutFin4Pos j) = _
  rw [edist_dist, Real.dist_eq]

/-- Four-point shortcut equivalence-class witness where `Metric.naiveQuotientEdist` strictly
violates the triangle inequality (`11 > 1 + 1`). -/
theorem naiveQuotient_breaks_triangle :
    ∃ (pm : PseudoEMetricSpace (Fin 4)) (s : Setoid (Fin 4)) (x y z : Fin 4),
      @naiveQuotientEdist (Fin 4) pm.toEDist s.r x y +
        @naiveQuotientEdist (Fin 4) pm.toEDist s.r y z <
        @naiveQuotientEdist (Fin 4) pm.toEDist s.r x z := by
  refine ⟨shortcutFin4PM, shortcutFin4Setoid, 0, 1, 3, ?_⟩
  have h01 : @naiveQuotientEdist (Fin 4) shortcutFin4PM.toEDist shortcutFin4Setoid.r 0 1 ≤ 1 := by
    refine sInf_le ⟨0, 1, Or.inl rfl, Or.inl rfl, ?_⟩
    rw [shortcutFin4_edist]
    simp [shortcutFin4Pos]
  have h13 : @naiveQuotientEdist (Fin 4) shortcutFin4PM.toEDist shortcutFin4Setoid.r 1 3 ≤ 1 := by
    refine sInf_le ⟨2, 3, Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inl rfl, ?_⟩
    rw [shortcutFin4_edist]
    norm_num [shortcutFin4Pos]
  have h03 : (11 : ℝ≥0∞) ≤
      @naiveQuotientEdist (Fin 4) shortcutFin4PM.toEDist shortcutFin4Setoid.r 0 3 := by
    refine le_sInf ?_
    rintro d ⟨p, q, hp, hq, rfl⟩
    have hp0 : p = 0 := by rcases hp with rfl | ⟨h, _⟩ | ⟨h, _⟩ <;> simp_all
    have hq3 : q = 3 := by rcases hq with rfl | ⟨_, h⟩ | ⟨_, h⟩ <;> simp_all
    subst hp0 hq3
    rw [shortcutFin4_edist]
    norm_num [shortcutFin4Pos]
  calc @naiveQuotientEdist (Fin 4) shortcutFin4PM.toEDist shortcutFin4Setoid.r 0 1 +
        @naiveQuotientEdist (Fin 4) shortcutFin4PM.toEDist shortcutFin4Setoid.r 1 3
      ≤ 1 + 1 := add_le_add h01 h13
    _ < 11 := by norm_num
    _ ≤ @naiveQuotientEdist (Fin 4) shortcutFin4PM.toEDist shortcutFin4Setoid.r 0 3 := h03

private noncomputable def shortcutPhiFun (i : Fin 4) : ℝ :=
  if i = 0 then 0 else if i = 3 then 2 else 1

private noncomputable def shortcutPhi :
    @NonExpansiveMap (Fin 4) ℝ shortcutFin4PM inferInstance :=
  @NonExpansiveMap.mk (Fin 4) ℝ shortcutFin4PM inferInstance shortcutPhiFun (by
    intro a b
    have hf4 : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
    change edist (shortcutPhiFun a) (shortcutPhiFun b) ≤
      (1 : ℝ≥0) * @edist (Fin 4) shortcutFin4PM.toEDist a b
    rw [ENNReal.coe_one, one_mul, shortcutFin4_edist, edist_dist, Real.dist_eq]
    rcases hf4 a with rfl | rfl | rfl | rfl <;>
      rcases hf4 b with rfl | rfl | rfl | rfl <;>
      norm_num [shortcutPhiFun, shortcutFin4Pos])

example :
    @quotientEdist (Fin 4) shortcutFin4PM.toEDist shortcutFin4Setoid.r 0 3 = 2 ∧
    @quotientEdist (Fin 4) shortcutFin4PM.toEDist shortcutFin4Setoid.r 0 3 ≤
      @quotientEdist (Fin 4) shortcutFin4PM.toEDist shortcutFin4Setoid.r 0 1 +
      @quotientEdist (Fin 4) shortcutFin4PM.toEDist shortcutFin4Setoid.r 1 3 := by
  have hpath : IsSimPath shortcutFin4Setoid.r 0 3 [(0, 1), (2, 3)] :=
    IsSimPath.cons 0 0 1 (Or.inl rfl)
      (IsSimPath.single 1 2 3 3 (Or.inr (Or.inl ⟨rfl, rfl⟩)) (Or.inl rfl))
  have hlen : @simPathLength (Fin 4) shortcutFin4PM.toEDist [(0, 1), (2, 3)] = 2 := by
    simp only [simPathLength_cons, simPathLength_nil, add_zero, shortcutFin4_edist]
    norm_num [shortcutFin4Pos]
  have hle : @quotientEdist (Fin 4) shortcutFin4PM.toEDist shortcutFin4Setoid.r 0 3 ≤ 2 :=
    hlen ▸ @quotientEdist_le_simPathLength (Fin 4) shortcutFin4PM.toEDist _ 0 3 _ hpath
  have htri : @quotientEdist (Fin 4) shortcutFin4PM.toEDist shortcutFin4Setoid.r 0 3 ≤
      @quotientEdist (Fin 4) shortcutFin4PM.toEDist shortcutFin4Setoid.r 0 1 +
      @quotientEdist (Fin 4) shortcutFin4PM.toEDist shortcutFin4Setoid.r 1 3 :=
    @quotientEdist_triangle (Fin 4) shortcutFin4PM shortcutFin4Setoid.r
      (fun _ _ _ ↦ shortcutFin4Setoid.trans) 0 1 3
  have hge : (2 : ℝ≥0∞) ≤
      @quotientEdist (Fin 4) shortcutFin4PM.toEDist shortcutFin4Setoid.r 0 3 := by
    have hconst : ∀ a b, shortcutFin4Setoid.r a b → shortcutPhi a = shortcutPhi b := by
      rintro a b (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rfl
    have hφ :=
      @edist_le_quotientEdist_of_nonExpansive (Fin 4) ℝ shortcutFin4PM _ _ shortcutPhi hconst 0 3
    have hd : edist (shortcutPhi 0) (shortcutPhi 3) = 2 := by
      change edist (shortcutPhiFun 0) (shortcutPhiFun 3) = 2
      rw [edist_dist, Real.dist_eq]
      norm_num [shortcutPhiFun]
    exact hd ▸ hφ
  exact ⟨le_antisymm hle hge, htri⟩

end SimPathAndQuotient

end Metric

namespace CategoryTheory

open Metric

section Categories

/-- Bundled object in the category of extended pseudometric spaces and non-expansive maps. -/
structure PseudoEMetricCat : Type (u + 1) where
  /-- Construct a bundled `PseudoEMetricCat` from a type with `[PseudoEMetricSpace]`. -/
  of ::
  /-- The underlying extended pseudometric space. -/
  carrier : Type u
  [str : PseudoEMetricSpace carrier]

attribute [instance] PseudoEMetricCat.str

namespace PseudoEMetricCat

instance : CoeSort PseudoEMetricCat.{u} (Type u) := ⟨carrier⟩

/-- Morphism in `PseudoEMetricCat`, i.e., a `Metric.NonExpansiveMap`. -/
@[ext]
structure Hom (X Y : PseudoEMetricCat.{u}) where
  /-- The underlying non-expansive map. -/
  hom' : NonExpansiveMap X Y

instance : LargeCategory.{u} PseudoEMetricCat.{u} where
  Hom := Hom
  id X := ⟨NonExpansiveMap.id X⟩
  comp f g := ⟨g.hom'.comp f.hom'⟩
  id_comp _ := Hom.ext (NonExpansiveMap.id_comp _)
  comp_id _ := Hom.ext (NonExpansiveMap.comp_id _)
  assoc _ _ _ := Hom.ext (NonExpansiveMap.comp_assoc _ _ _).symm

instance : ConcreteCategory PseudoEMetricCat.{u} (fun X Y ↦ NonExpansiveMap X Y) where
  hom f := f.hom'
  ofHom f := ⟨f⟩

/-- Recover the underlying `Metric.NonExpansiveMap` of a morphism in `PseudoEMetricCat`. -/
abbrev Hom.hom {X Y : PseudoEMetricCat.{u}} (f : Hom X Y) :=
  ConcreteCategory.hom (C := PseudoEMetricCat) f

/-- Lift a `Metric.NonExpansiveMap` to a morphism in `PseudoEMetricCat`. -/
abbrev ofHom {X Y : Type u} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (f : NonExpansiveMap X Y) : of X ⟶ of Y :=
  ConcreteCategory.ofHom f

/-- Lift a function satisfying `∀ x y, edist (f x) (f y) ≤ edist x y` to a morphism in
`PseudoEMetricCat`. -/
abbrev ofHomOfEDistLe {X Y : Type u} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (f : X → Y) (hf : ∀ x y, edist (f x) (f y) ≤ edist x y) : of X ⟶ of Y :=
  ofHom (NonExpansiveMap.ofEDistLe f hf)

/-- Build an isomorphism in `PseudoEMetricCat` from a distance-preserving equivalence. -/
@[expose]
def isoOfIsometryEquiv {X Y : Type u} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (e : X ≃ Y) (he : ∀ x₁ x₂, edist (e x₁) (e x₂) = edist x₁ x₂) :
    of X ≅ of Y where
  hom := ofHomOfEDistLe e fun x₁ x₂ ↦ (he x₁ x₂).le
  inv := ofHomOfEDistLe e.symm fun y₁ y₂ ↦ by
    simpa only [Equiv.apply_symm_apply] using (he (e.symm y₁) (e.symm y₂)).symm.le
  hom_inv_id := by ext x; exact e.symm_apply_apply x
  inv_hom_id := by ext y; exact e.apply_symm_apply y

@[simp]
theorem coe_of (X : Type u) [PseudoEMetricSpace X] : (of X : Type u) = X := rfl

@[simp]
theorem hom_ofHom {X Y : Type u} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (f : NonExpansiveMap X Y) : (ofHom f).hom = f := rfl

@[simp]
theorem hom_id (X : PseudoEMetricCat.{u}) : (𝟙 X : X ⟶ X).hom = NonExpansiveMap.id X := rfl

@[simp]
theorem hom_comp {X Y Z : PseudoEMetricCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl

@[simp]
theorem id_apply (X : PseudoEMetricCat.{u}) (x : X) : (𝟙 X : X ⟶ X) x = x := rfl

@[simp]
theorem comp_apply {X Y Z : PseudoEMetricCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    (f ≫ g) x = g (f x) := rfl

@[ext]
theorem hom_ext {X Y : PseudoEMetricCat.{u}} {f g : X ⟶ Y} (h : ∀ x, f x = g x) : f = g :=
  Hom.ext (NonExpansiveMap.ext h)

theorem nonExpansive {X Y : PseudoEMetricCat.{u}} (f : X ⟶ Y) (x y : X) :
    edist (f x) (f y) ≤ edist x y :=
  f.hom.edist_le x y

instance : Inhabited PseudoEMetricCat.{u} := ⟨of (ULift.{u} Empty)⟩

end PseudoEMetricCat

/-- Bundled object in the category of extended metric spaces and non-expansive maps. -/
structure EMetricCat : Type (u + 1) where
  /-- Construct a bundled `EMetricCat` from a type with `[EMetricSpace]`. -/
  of ::
  /-- The underlying extended metric space. -/
  carrier : Type u
  [str : EMetricSpace carrier]

attribute [instance] EMetricCat.str

namespace EMetricCat

instance : CoeSort EMetricCat.{u} (Type u) := ⟨carrier⟩

/-- Morphism in `EMetricCat`, i.e., a `Metric.NonExpansiveMap`. -/
@[ext]
structure Hom (X Y : EMetricCat.{u}) where
  /-- The underlying non-expansive map. -/
  hom' : NonExpansiveMap X Y

instance : LargeCategory.{u} EMetricCat.{u} where
  Hom := Hom
  id X := ⟨NonExpansiveMap.id X⟩
  comp f g := ⟨g.hom'.comp f.hom'⟩
  id_comp _ := Hom.ext (NonExpansiveMap.id_comp _)
  comp_id _ := Hom.ext (NonExpansiveMap.comp_id _)
  assoc _ _ _ := Hom.ext (NonExpansiveMap.comp_assoc _ _ _).symm

instance : ConcreteCategory EMetricCat.{u} (fun X Y ↦ NonExpansiveMap X Y) where
  hom f := f.hom'
  ofHom f := ⟨f⟩

/-- Recover the underlying `Metric.NonExpansiveMap` of a morphism in `EMetricCat`. -/
abbrev Hom.hom {X Y : EMetricCat.{u}} (f : Hom X Y) :=
  ConcreteCategory.hom (C := EMetricCat) f

/-- Lift a `Metric.NonExpansiveMap` to a morphism in `EMetricCat`. -/
abbrev ofHom {X Y : Type u} [EMetricSpace X] [EMetricSpace Y]
    (f : NonExpansiveMap X Y) : of X ⟶ of Y :=
  ConcreteCategory.ofHom f

@[simp]
theorem coe_of (X : Type u) [EMetricSpace X] : (of X : Type u) = X := rfl

@[ext]
theorem hom_ext {X Y : EMetricCat.{u}} {f g : X ⟶ Y} (h : ∀ x, f x = g x) : f = g :=
  Hom.ext (NonExpansiveMap.ext h)

instance : Inhabited EMetricCat.{u} := ⟨of (ULift.{u} Empty)⟩

end EMetricCat

/-- Full and faithful inclusion `EMetricCat ⥤ PseudoEMetricCat`. -/
@[expose]
def emetricCatToPseudoEMetricCat : EMetricCat.{u} ⥤ PseudoEMetricCat.{u} where
  obj X := PseudoEMetricCat.of X
  map f := PseudoEMetricCat.ofHom f.hom

instance instFullEmetricCatToPseudoEMetricCat :
    (emetricCatToPseudoEMetricCat.{u}).Full where
  map_surjective f := ⟨EMetricCat.ofHom f.hom, rfl⟩

instance instFaithfulEmetricCatToPseudoEMetricCat :
    (emetricCatToPseudoEMetricCat.{u}).Faithful where
  map_injective h := EMetricCat.hom_ext (fun x ↦ congrArg (fun k ↦ k x) h)

/-- Bundled object in the category of ordinary metric spaces and non-expansive maps. -/
structure MetricCat : Type (u + 1) where
  /-- Construct a bundled `MetricCat` from a type with `[MetricSpace]`. -/
  of ::
  /-- The underlying metric space. -/
  carrier : Type u
  [str : MetricSpace carrier]

attribute [instance] MetricCat.str

namespace MetricCat

instance : CoeSort MetricCat.{u} (Type u) := ⟨carrier⟩

/-- Morphism in `MetricCat`, i.e., a `Metric.NonExpansiveMap`. -/
@[ext]
structure Hom (X Y : MetricCat.{u}) where
  /-- The underlying non-expansive map. -/
  hom' : NonExpansiveMap X Y

instance : LargeCategory.{u} MetricCat.{u} where
  Hom := Hom
  id X := ⟨NonExpansiveMap.id X⟩
  comp f g := ⟨g.hom'.comp f.hom'⟩
  id_comp _ := Hom.ext (NonExpansiveMap.id_comp _)
  comp_id _ := Hom.ext (NonExpansiveMap.comp_id _)
  assoc _ _ _ := Hom.ext (NonExpansiveMap.comp_assoc _ _ _).symm

instance : ConcreteCategory MetricCat.{u} (fun X Y ↦ NonExpansiveMap X Y) where
  hom f := f.hom'
  ofHom f := ⟨f⟩

/-- Recover the underlying `Metric.NonExpansiveMap` of a morphism in `MetricCat`. -/
abbrev Hom.hom {X Y : MetricCat.{u}} (f : Hom X Y) :=
  ConcreteCategory.hom (C := MetricCat) f

/-- Lift a `Metric.NonExpansiveMap` to a morphism in `MetricCat`. -/
abbrev ofHom {X Y : Type u} [MetricSpace X] [MetricSpace Y]
    (f : NonExpansiveMap X Y) : of X ⟶ of Y :=
  ConcreteCategory.ofHom f

@[simp]
theorem coe_of (X : Type u) [MetricSpace X] : (of X : Type u) = X := rfl

@[simp]
theorem hom_ofHom {X Y : Type u} [MetricSpace X] [MetricSpace Y]
    (f : NonExpansiveMap X Y) : (ofHom f).hom = f := rfl

@[simp]
theorem comp_apply {X Y Z : MetricCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    (f ≫ g) x = g (f x) := rfl

@[ext]
theorem hom_ext {X Y : MetricCat.{u}} {f g : X ⟶ Y} (h : ∀ x, f x = g x) : f = g :=
  Hom.ext (NonExpansiveMap.ext h)

instance : Inhabited MetricCat.{u} := ⟨of (ULift.{u} Empty)⟩

@[instance_reducible]
private noncomputable def scaledBoolMetricSpace (c : ℝ) (hc : 0 < c) :
    MetricSpace (ULift.{u} Bool) :=
  MetricSpace.induced (fun b : ULift.{u} Bool ↦ if b.down then c else 0)
    (fun a b hab ↦ by
      cases a with | up a =>
      cases b with | up b =>
      cases a <;> cases b <;> simp_all [hc.ne, hc.ne.symm])
    inferInstance

private noncomputable def scaledBoolCat (c : ℝ) (hc : 0 < c) : MetricCat.{u} :=
  @MetricCat.of (ULift.{u} Bool) (scaledBoolMetricSpace c hc)

private theorem scaledBoolCat_edist (c : ℝ) (hc : 0 < c) :
    @edist (scaledBoolCat.{u} c hc) (scaledBoolCat.{u} c hc).str.toEDist
      (ULift.up false) (ULift.up true) = ENNReal.ofReal c := by
  change @edist (ULift.{u} Bool) (scaledBoolMetricSpace c hc).toEDist
    (ULift.up false) (ULift.up true) = ENNReal.ofReal c
  change edist (0 : ℝ) c = ENNReal.ofReal c
  rw [edist_dist, Real.dist_eq, zero_sub, abs_neg, abs_of_pos hc]

/-- Binary coproducts of nonempty metric spaces do not exist in `MetricCat`. -/
theorem not_hasColimit_pair (M₁ M₂ : MetricCat.{u}) [Nonempty M₁] [Nonempty M₂] :
    ¬ HasColimit (pair M₁ M₂) := by
  rintro ⟨⟨c, hc⟩⟩
  obtain ⟨x₁⟩ := ‹Nonempty M₁›
  obtain ⟨x₂⟩ := ‹Nonempty M₂›
  let y₁ : c.pt := c.ι.app ⟨WalkingPair.left⟩ x₁
  let y₂ : c.pt := c.ι.app ⟨WalkingPair.right⟩ x₂
  let R : ℝ := dist y₁ y₂ + 1
  have hR : 0 < R := add_pos_of_nonneg_of_pos dist_nonneg one_pos
  let B : MetricCat.{u} := scaledBoolCat.{u} R hR
  let f₁ : M₁ ⟶ B :=
    @MetricCat.ofHom M₁ (ULift.{u} Bool) _ (scaledBoolMetricSpace R hR)
      (@NonExpansiveMap.const M₁ (ULift.{u} Bool) _
        (scaledBoolMetricSpace R hR).toPseudoEMetricSpace (ULift.up false))
  let f₂ : M₂ ⟶ B :=
    @MetricCat.ofHom M₂ (ULift.{u} Bool) _ (scaledBoolMetricSpace R hR)
      (@NonExpansiveMap.const M₂ (ULift.{u} Bool) _
        (scaledBoolMetricSpace R hR).toPseudoEMetricSpace (ULift.up true))
  let s : Cocone (pair M₁ M₂) := Cofan.mk B (fun p ↦ match p with
    | .left => f₁
    | .right => f₂)
  let h : c.pt ⟶ B := hc.desc s
  have hy₁ : h.hom y₁ = ULift.up false := by
    have hf := congrArg (fun k : M₁ ⟶ B ↦ k.hom x₁) (hc.fac s ⟨WalkingPair.left⟩)
    exact hf
  have hy₂ : h.hom y₂ = ULift.up true := by
    have hf := congrArg (fun k : M₂ ⟶ B ↦ k.hom x₂) (hc.fac s ⟨WalkingPair.right⟩)
    exact hf
  have hed : @edist B.carrier B.str.toEDist (h.hom y₁) (h.hom y₂) ≤ edist y₁ y₂ :=
    @NonExpansiveMap.edist_le c.pt B.carrier c.pt.str.toPseudoEMetricSpace
      B.str.toPseudoEMetricSpace h.hom y₁ y₂
  rw [hy₁, hy₂] at hed
  have hed_val : @edist B.carrier B.str.toEDist (ULift.up false) (ULift.up true) =
      ENNReal.ofReal R :=
    scaledBoolCat_edist.{u} R hR
  rw [hed_val, edist_dist] at hed
  have hle : R ≤ dist y₁ y₂ := (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp hed
  linarith [show R = dist y₁ y₂ + 1 from rfl]

end MetricCat

/-- Full and faithful inclusion `MetricCat ⥤ EMetricCat`. -/
@[expose]
def metricCatToEMetricCat : MetricCat.{u} ⥤ EMetricCat.{u} where
  obj X := EMetricCat.of X
  map f := EMetricCat.ofHom f.hom

instance instFullMetricCatToEMetricCat : (metricCatToEMetricCat.{u}).Full where
  map_surjective f := ⟨MetricCat.ofHom f.hom, rfl⟩

instance instFaithfulMetricCatToEMetricCat : (metricCatToEMetricCat.{u}).Faithful where
  map_injective h := MetricCat.hom_ext (fun x ↦ congrArg (fun k ↦ k x) h)

/-- Full and faithful inclusion `MetricCat ⥤ PseudoEMetricCat`. -/
@[expose]
def metricCatToPseudoEMetricCat : MetricCat.{u} ⥤ PseudoEMetricCat.{u} where
  obj X := PseudoEMetricCat.of X
  map f := PseudoEMetricCat.ofHom f.hom

instance instFullMetricCatToPseudoEMetricCat : (metricCatToPseudoEMetricCat.{u}).Full where
  map_surjective f := ⟨MetricCat.ofHom f.hom, rfl⟩

instance instFaithfulMetricCatToPseudoEMetricCat :
    (metricCatToPseudoEMetricCat.{u}).Faithful where
  map_injective h := MetricCat.hom_ext (fun x ↦ congrArg (fun k ↦ k x) h)

end Categories

namespace PseudoEMetricCat

/-- Canonical coproduct cofan in `PseudoEMetricCat` built from `Metric.SigmaPseudoEMetric`. -/
@[expose]
noncomputable def coproductCofan {J : Type w} (f : J → PseudoEMetricCat.{max w u}) :
    Cofan f :=
  Cofan.mk (PseudoEMetricCat.of (SigmaPseudoEMetric (fun j ↦ f j)))
    (fun j ↦ PseudoEMetricCat.ofHom (SigmaPseudoEMetric.mkMap (fun j ↦ f j) j))

@[simp]
theorem coproductCofan_inj {J : Type w} (f : J → PseudoEMetricCat.{max w u}) (j : J) (x : f j) :
    (coproductCofan f).inj j x = SigmaPseudoEMetric.mk j x := rfl

/-- Universal property of `coproductCofan` showing it is a colimit cofan. -/
@[expose]
noncomputable def isColimitCoproductCofan {J : Type w} (f : J → PseudoEMetricCat.{max w u}) :
    IsColimit (coproductCofan f) :=
  Cofan.IsColimit.mk (coproductCofan f)
    (fun s ↦ PseudoEMetricCat.ofHom (SigmaPseudoEMetric.descMap fun j ↦ (s.inj j).hom))
    (fun s j ↦ by ext x; rfl)
    (fun s m hm ↦ by
      ext x
      induction x using SigmaPseudoEMetric.induction with
      | h j y =>
        have hmj := congrArg (fun k : f j ⟶ s.pt ↦ k y) (hm j)
        change m (SigmaPseudoEMetric.mk j y) =
          (SigmaPseudoEMetric.descMap fun j ↦ (s.inj j).hom) (SigmaPseudoEMetric.mk j y)
        rw [SigmaPseudoEMetric.descMap_mk]
        exact hmj)

private instance instHasColimitDiscreteSmall {J : Type 0} (g : J → PseudoEMetricCat.{u}) :
    HasColimit (Discrete.functor g) :=
  ⟨⟨⟨coproductCofan g, isColimitCoproductCofan g⟩⟩⟩

instance instHasColimitsOfShapeDiscreteSmall {J : Type 0} :
    HasColimitsOfShape (Discrete J) PseudoEMetricCat.{u} where
  has_colimit _ := hasColimit_of_iso Discrete.natIsoFunctor

instance instHasCoproductsZero : HasCoproducts.{0} PseudoEMetricCat.{u} where
  hasColimitsOfShape_discrete _ := inferInstance

private instance instHasColimitDiscreteU {J : Type u} (g : J → PseudoEMetricCat.{u}) :
    HasColimit (Discrete.functor g) :=
  ⟨⟨⟨coproductCofan g, isColimitCoproductCofan g⟩⟩⟩

instance instHasCoproducts : HasCoproducts.{u} PseudoEMetricCat.{u} where
  hasColimitsOfShape_discrete _ :=
    { has_colimit := fun _ ↦ hasColimit_of_iso Discrete.natIsoFunctor }

/-- Equivalence relation on `Y` generated by identifying `f x` with `g x` for parallel
morphisms `f g : X ⟶ Y` in `PseudoEMetricCat`. -/
@[expose]
def coequalizerSetoid {X Y : PseudoEMetricCat.{u}} (f g : X ⟶ Y) : Setoid Y :=
  Relation.EqvGen.setoid (fun a b ↦ ∃ x : X, f x = a ∧ g x = b)

/-- Canonical coequalizer cofork of `f, g : X ⟶ Y` in `PseudoEMetricCat`. -/
@[expose]
noncomputable def coequalizerCofork {X Y : PseudoEMetricCat.{u}} (f g : X ⟶ Y) :
    Cofork f g :=
  Cofork.ofπ (PseudoEMetricCat.ofHom (QuotPseudoEMetric.mkMap (coequalizerSetoid f g)))
    (by
      ext x
      exact QuotPseudoEMetric.sound (Relation.EqvGen.rel _ _ ⟨x, rfl, rfl⟩))

@[simp]
theorem coequalizerCofork_π_apply {X Y : PseudoEMetricCat.{u}} (f g : X ⟶ Y) (y : Y) :
    (coequalizerCofork f g).π y = QuotPseudoEMetric.mk (coequalizerSetoid f g) y := rfl

/-- Universal property of `coequalizerCofork` showing it is a colimit cofork. -/
@[expose]
noncomputable def isColimitCoequalizerCofork {X Y : PseudoEMetricCat.{u}} (f g : X ⟶ Y) :
    IsColimit (coequalizerCofork f g) :=
  Cofork.IsColimit.mk (coequalizerCofork f g)
    (fun s ↦ PseudoEMetricCat.ofHom (QuotPseudoEMetric.liftMap s.π.hom fun a b hab ↦ by
      induction hab with
      | rel _ _ h =>
        rcases h with ⟨x, rfl, rfl⟩
        exact congrArg (fun k : X ⟶ s.pt ↦ k x) s.condition
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂))
    (fun s ↦ by ext y; rfl)
    (fun s m hm ↦ by
      ext q
      induction q using QuotPseudoEMetric.ind with
      | h y =>
        have hmy := congrArg (fun k : Y ⟶ s.pt ↦ k y) hm
        change m (QuotPseudoEMetric.mk (coequalizerSetoid f g) y) =
          (QuotPseudoEMetric.liftMap s.π.hom _) (QuotPseudoEMetric.mk (coequalizerSetoid f g) y)
        rw [QuotPseudoEMetric.liftMap_mk]
        exact hmy)

private instance instHasCoequalizerPair {X Y : PseudoEMetricCat.{u}} (f g : X ⟶ Y) :
    HasColimit (parallelPair f g) :=
  ⟨⟨⟨coequalizerCofork f g, isColimitCoequalizerCofork f g⟩⟩⟩

instance instHasCoequalizers : HasCoequalizers PseudoEMetricCat.{u} where
  has_colimit F := hasColimit_of_iso (diagramIsoParallelPair F)

instance instHasColimitsOfSizeZero : HasColimitsOfSize.{0, 0} PseudoEMetricCat.{u} :=
  has_colimits_of_hasCoequalizers_and_coproducts.{0}

instance instHasColimits : HasColimits PseudoEMetricCat.{u} :=
  has_colimits_of_hasCoequalizers_and_coproducts.{u}

end PseudoEMetricCat

/-- Object property picking out extended pseudometric spaces with a finite underlying type. -/
@[expose]
def finitePseudoEMetricProp : ObjectProperty PseudoEMetricCat.{u} :=
  fun X ↦ Finite X

/-- Full subcategory of finite extended pseudometric spaces (`FinEPMet`). -/
abbrev FinPseudoEMetricCat : Type (u + 1) :=
  finitePseudoEMetricProp.{u}.FullSubcategory

namespace FinPseudoEMetricCat

/-- Construct an object of `FinPseudoEMetricCat` from a finite extended pseudometric space. -/
@[expose]
def of (X : Type u) [PseudoEMetricSpace X] [Finite X] : FinPseudoEMetricCat.{u} :=
  ⟨PseudoEMetricCat.of X, show Finite X from inferInstance⟩

/-- Lift a non-expansive map to a morphism in `FinPseudoEMetricCat`. -/
abbrev ofHom {X Y : Type u} [PseudoEMetricSpace X] [Finite X]
    [PseudoEMetricSpace Y] [Finite Y] (f : NonExpansiveMap X Y) : of X ⟶ of Y :=
  ObjectProperty.homMk (PseudoEMetricCat.ofHom f)

@[simp]
theorem coe_of (X : Type u) [PseudoEMetricSpace X] [Finite X] :
    (of X).obj.carrier = X := rfl

@[ext]
theorem hom_ext {X Y : FinPseudoEMetricCat.{u}} {f g : X ⟶ Y}
    (h : ∀ x : X.obj, f.hom x = g.hom x) : f = g :=
  ObjectProperty.hom_ext _ (PseudoEMetricCat.hom_ext h)

instance : Inhabited FinPseudoEMetricCat.{u} := ⟨of (ULift.{u} Empty)⟩

@[instance_reducible]
private noncomputable def createsFiniteCoproduct (n : ℕ)
    (F : Discrete (Fin n) ⥤ FinPseudoEMetricCat.{u}) :
    CreatesColimit F finitePseudoEMetricProp.{u}.ι :=
  let G : Discrete (Fin n) ⥤ PseudoEMetricCat.{u} := F ⋙ finitePseudoEMetricProp.{u}.ι
  let c : Cofan (G.obj ∘ Discrete.mk) := PseudoEMetricCat.coproductCofan (G.obj ∘ Discrete.mk)
  let hc : IsColimit c := PseudoEMetricCat.isColimitCoproductCofan (G.obj ∘ Discrete.mk)
  let hcc : IsColimit ((Cocone.precompose (Discrete.natIsoFunctor (F := G)).hom).obj c) :=
    (IsColimit.precomposeHomEquiv (Discrete.natIsoFunctor (F := G)) c).symm hc
  createsColimitFullSubcategoryInclusion' F hcc
    (by
      change Finite (SigmaPseudoEMetric (fun j : Fin n ↦ (G.obj ⟨j⟩).carrier))
      have : ∀ j : Fin n, Finite ((G.obj ⟨j⟩).carrier) := fun j ↦ (F.obj ⟨j⟩).property
      infer_instance)

instance instHasFiniteCoproducts : HasFiniteCoproducts FinPseudoEMetricCat.{u} where
  out n :=
    { has_colimit := fun F ↦
        have := createsFiniteCoproduct n F
        hasColimit_of_created F finitePseudoEMetricProp.{u}.ι }

@[instance_reducible]
private noncomputable def createsCoequalizer
    (F : WalkingParallelPair ⥤ FinPseudoEMetricCat.{u}) :
    CreatesColimit F finitePseudoEMetricProp.{u}.ι :=
  let G : WalkingParallelPair ⥤ PseudoEMetricCat.{u} := F ⋙ finitePseudoEMetricProp.{u}.ι
  let f : G.obj .zero ⟶ G.obj .one := G.map WalkingParallelPairHom.left
  let g : G.obj .zero ⟶ G.obj .one := G.map WalkingParallelPairHom.right
  let c₀ : Cofork f g := PseudoEMetricCat.coequalizerCofork f g
  let hc₀ : IsColimit c₀ := PseudoEMetricCat.isColimitCoequalizerCofork f g
  let hcc : IsColimit ((Cocone.precompose (diagramIsoParallelPair G).hom).obj c₀) :=
    (IsColimit.precomposeHomEquiv (diagramIsoParallelPair G) c₀).symm hc₀
  createsColimitFullSubcategoryInclusion' F hcc
    (by
      change Finite (QuotPseudoEMetric (PseudoEMetricCat.coequalizerSetoid f g))
      have : Finite (G.obj .one) := (F.obj .one).property
      infer_instance)

instance instHasCoequalizers : HasCoequalizers FinPseudoEMetricCat.{u} where
  has_colimit F :=
    have := createsCoequalizer F
    hasColimit_of_created F finitePseudoEMetricProp.{u}.ι

instance instHasFiniteColimits : HasFiniteColimits FinPseudoEMetricCat.{u} :=
  hasFiniteColimits_of_hasCoequalizers_and_finite_coproducts

/-- Countable coproducts of singletons do not exist in `FinPseudoEMetricCat`. -/
theorem not_hasColimit_countable_punit :
    ¬ HasColimit (Discrete.functor fun _ : ℕ ↦ of (ULift.{u, 0} PUnit.{1})) := by
  rintro ⟨⟨c, hc⟩⟩
  have hfin : Finite c.pt.obj := c.pt.property
  let _instFin : Fintype c.pt.obj := Fintype.ofFinite c.pt.obj
  let N : ℕ := Fintype.card c.pt.obj
  let X : FinPseudoEMetricCat.{u} :=
    @of (ULift.{u, 0} (Fin (N + 1)))
      (PseudoEMetricSpace.induced (fun x : ULift.{u, 0} (Fin (N + 1)) ↦ (x.down : ℝ)) inferInstance)
      inferInstance
  let f : ∀ n : ℕ, of (ULift.{u, 0} PUnit.{1}) ⟶ X := fun n ↦
    @ofHom (ULift.{u, 0} PUnit.{1}) (ULift.{u, 0} (Fin (N + 1))) _ _
      (PseudoEMetricSpace.induced (fun x : ULift.{u, 0} (Fin (N + 1)) ↦ (x.down : ℝ)) inferInstance)
      inferInstance
      (@NonExpansiveMap.const (ULift.{u, 0} PUnit.{1}) (ULift.{u, 0} (Fin (N + 1))) _
        (PseudoEMetricSpace.induced (fun x : ULift.{u, 0} (Fin (N + 1)) ↦ (x.down : ℝ))
          inferInstance)
        (ULift.up ⟨n % (N + 1), Nat.mod_lt _ (Nat.succ_pos N)⟩))
  let s : Cocone (Discrete.functor fun _ : ℕ ↦ of (ULift.{u, 0} PUnit.{1})) := Cofan.mk X f
  let m : c.pt ⟶ X := hc.desc s
  let mapIdx : Fin (N + 1) → c.pt.obj := fun i ↦ (c.ι.app ⟨i.val⟩).hom (ULift.up PUnit.unit)
  have hinj : Function.Injective mapIdx := by
    intro i j hij
    have hm_i : m.hom (mapIdx i) = (f i.val).hom (ULift.up PUnit.unit) :=
      congrArg (fun k : of (ULift.{u, 0} PUnit.{1}) ⟶ X ↦ k.hom (ULift.up PUnit.unit))
        (hc.fac s ⟨i.val⟩)
    have hm_j : m.hom (mapIdx j) = (f j.val).hom (ULift.up PUnit.unit) :=
      congrArg (fun k : of (ULift.{u, 0} PUnit.{1}) ⟶ X ↦ k.hom (ULift.up PUnit.unit))
        (hc.fac s ⟨j.val⟩)
    have heq : (f i.val).hom (ULift.up PUnit.unit) = (f j.val).hom (ULift.up PUnit.unit) := by
      rw [← hm_i, ← hm_j, hij]
    have hmod : i.val % (N + 1) = j.val % (N + 1) :=
      congrArg (fun z : ULift.{u, 0} (Fin (N + 1)) ↦ z.down.val) heq
    rw [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at hmod
    exact Fin.ext hmod
  have hle : N + 1 ≤ N := by
    simpa only [N, Fintype.card_fin] using Fintype.card_le_of_injective mapIdx hinj
  exact Nat.not_succ_le_self N hle

end FinPseudoEMetricCat

end CategoryTheory
