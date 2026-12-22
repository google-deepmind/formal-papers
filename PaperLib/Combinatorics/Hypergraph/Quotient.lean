module

public import PaperLib.Combinatorics.Hypergraph.BergePath
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Set.SymmDiff
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace

import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.FinCases

/-!
# Hypergraph Quotients and Symmetric-Difference `ZMod 2` Vector Spaces

This module develops two foundational constructions used in combinatorial and matroidal hypergraph
theory:

1. **Hypergraph quotients and vertex-augmented quotients (`Hypergraph`)**:
   `Hypergraph.quotient` and `Hypergraph.vaugQuotient`, which contract equivalence classes of a
   `Setoid` on `V(H)` (or on an ambient superset `F ⊇ V(H)`) and filter projected hyperedges by
   a lower extended-cardinality bound `minCard : ℕ := 1` (`(minCard : ENat) ≤ f.encard`, retaining
   infinite projected hyperedges as well as finite ones of size at least `minCard`), together with
   their canonical isomorphism `Hypergraph.quotientIsoVaugQuotient`.
2. **Symmetric-difference $\mathbb{F}_2$-vector spaces (`Finset.SymmDiffSpace`,
   `Set.SymmDiffSpace`)**:
   the `AddCommGroup` and `Module (ZMod 2)` structures given by symmetric difference `∆` on finite
   and arbitrary subsets of a type `α`, canonical linear equivalences `toFinsuppLinearEquiv` and
   `toFunLinearEquiv` onto indicator maps `α →₀ ZMod 2` and `α → ZMod 2`, and the unconditional
   singleton basis `Finset.SymmDiffSpace.singletonBasis` (plus `Set.SymmDiffSpace.singletonBasis`
   when `[Finite α]`).
3. **Non-vacuity `[Nontrivial]` witnesses**: concrete witnesses on `Fin 3`, `Fin 4`, and `ℕ`
   illustrating `Hypergraph.quotientIsoVaugQuotient` (at `minCard = 1`, at `minCard = 2` where an
   edge collapses to a loop and drops below `minCard = 2`, and on an infinite hyperedge) and
   `Finset.SymmDiffSpace.singletonBasis`.

## Main declarations

- `Hypergraph.quotient`, `Hypergraph.quotient_def`, `Hypergraph.quotient_vertexSet`,
  `Hypergraph.mem_quotient_edgeSet_iff`, `Hypergraph.mem_quotient_edgeSet_iff_of_finite`,
  `Hypergraph.mem_quotient_edgeSet_iff_inter_subset`:
  quotient hypergraph on `Quotient R` with lower edge-cardinality threshold `minCard`.
- `Hypergraph.vaugQuotient`, `Hypergraph.vaugQuotient_def`, `Hypergraph.vaugQuotient_vertexSet`,
  `Hypergraph.mem_vaugQuotient_edgeSet_iff`, `Hypergraph.mem_vaugQuotient_edgeSet_iff_of_finite`:
  vertex-augmented quotient hypergraph with respect to a superset `F ⊇ V(H)` and an equivalence
  relation `R : Setoid F`.
- `Hypergraph.encard_mapSet`, `Hypergraph.quotientIsoVaugQuotient`,
  `Hypergraph.quotientIsoVaugQuotient_apply`: canonical hypergraph isomorphism between
  `H.quotient (R.comap ...) minCard` and `H.vaugQuotient F hVF R minCard`.
- `Finset.SymmDiffSpace`, `Finset.SymmDiffSpace.add_def`, `Finset.SymmDiffSpace.zero_def`,
  `Finset.SymmDiffSpace.neg_def`, `Finset.SymmDiffSpace.smul_def`,
  `Finset.SymmDiffSpace.toFinsupp`, `Finset.SymmDiffSpace.toFinsuppLinearEquiv`,
  `Finset.SymmDiffSpace.singletonBasis`:
  symmetric-difference `ZMod 2`-vector space on `Finset α` and its unconditional singleton basis.
- `Set.SymmDiffSpace`, `Set.SymmDiffSpace.add_def`, `Set.SymmDiffSpace.zero_def`,
  `Set.SymmDiffSpace.neg_def`, `Set.SymmDiffSpace.smul_def`,
  `Set.SymmDiffSpace.toFunLinearEquiv`, `Set.SymmDiffSpace.singletonBasis`:
  symmetric-difference `ZMod 2`-vector space on `Set α` and its finite-type basis.
- `Hypergraph.quotient_fin_three_witness`, `Hypergraph.quotient_minCard_two_loop_drop_fin_four`,
  `Hypergraph.quotient_infinite_edge_nat_witness`,
  `Finset.SymmDiffSpace.singletonBasis_fin_three_witness`: `[Nontrivial]` non-vacuity witnesses.

## References

* Sean Trinity Vittadello, *Transformations on hypergraph families*, arXiv:2309.13641 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Hypergraph

section Quotients

variable {V : Type*}

/-- The *quotient hypergraph* of `H` by an equivalence relation `R : Setoid V(H)` with lower
hyperedge-cardinality bound `minCard : ℕ := 1`. Its vertex set is `Set.univ` in `Quotient R`, and
its hyperedges are the projected images of hyperedges of `H` satisfying
`(minCard : ENat) ≤ f.encard`. -/
def quotient (H : Hypergraph V) (R : Setoid V(H)) (minCard : ℕ := 1) : Hypergraph (Quotient R) where
  vertexSet := Set.univ
  edgeSet := { f : Set (Quotient R) |
    (minCard : ENat) ≤ f.encard ∧
      ∃ e ∈ E(H), f = (fun x : V(H) ↦ Quotient.mk R x) '' (Subtype.val ⁻¹' e) }
  subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _

/-- Definitional unfolding of `Hypergraph.quotient`. -/
lemma quotient_def (H : Hypergraph V) (R : Setoid V(H)) (minCard : ℕ := 1) :
    H.quotient R minCard =
      { vertexSet := Set.univ
        edgeSet := { f : Set (Quotient R) | (minCard : ENat) ≤ f.encard ∧
          ∃ e ∈ E(H), f = (fun x : V(H) ↦ Quotient.mk R x) '' (Subtype.val ⁻¹' e) }
        subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ } := rfl

/-- The vertex set of `H.quotient R minCard` is `Set.univ`. -/
@[simp]
theorem quotient_vertexSet (H : Hypergraph V) (R : Setoid V(H)) (minCard : ℕ := 1) :
    V(H.quotient R minCard) = Set.univ := rfl

/-- Membership characterization for the hyperedge set of `H.quotient R minCard`. -/
@[simp, grind =]
theorem mem_quotient_edgeSet_iff {H : Hypergraph V} {R : Setoid V(H)} {minCard : ℕ}
    {f : Set (Quotient R)} :
    f ∈ E(H.quotient R minCard) ↔
      (minCard : ENat) ≤ f.encard ∧
        ∃ e ∈ E(H), f = (fun x : V(H) ↦ Quotient.mk R x) '' (Subtype.val ⁻¹' e) := Iff.rfl

/-- Finite-edge characterization of membership in `E(H.quotient R minCard)` in terms of
`Set.ncard`. -/
theorem mem_quotient_edgeSet_iff_of_finite {H : Hypergraph V} {R : Setoid V(H)} {minCard : ℕ}
    {f : Set (Quotient R)} (hf : f.Finite) :
    f ∈ E(H.quotient R minCard) ↔
      minCard ≤ f.ncard ∧
        ∃ e ∈ E(H), f = (fun x : V(H) ↦ Quotient.mk R x) '' (Subtype.val ⁻¹' e) := by
  rw [mem_quotient_edgeSet_iff, ← hf.cast_ncard_eq, Nat.cast_le]

/-- Elementwise incidence characterization of hyperedges in `H.quotient R minCard`:
`f ∈ E(H.quotient R minCard)` holds if and only if `(minCard : ENat) ≤ f.encard` and there exists
`e ∈ E(H)` such that every class `q ∈ f` meets `e` and every vertex `v ∈ e` projects into `f`. -/
theorem mem_quotient_edgeSet_iff_inter_subset {H : Hypergraph V} {R : Setoid V(H)} {minCard : ℕ}
    {f : Set (Quotient R)} :
    f ∈ E(H.quotient R minCard) ↔
      (minCard : ENat) ≤ f.encard ∧
        ∃ e ∈ E(H),
          (∀ q ∈ f, ∃ v ∈ e, ∀ hv : v ∈ V(H), Quotient.mk R ⟨v, hv⟩ = q) ∧
          (∀ v ∈ e, ∃ hv : v ∈ V(H), Quotient.mk R ⟨v, hv⟩ ∈ f) := by
  rw [mem_quotient_edgeSet_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨e, he, rfl⟩
    have heV : e ⊆ V(H) := H.subset_vertexSet_of_mem_edgeSet he
    refine ⟨e, he, ?_, ?_⟩
    · rintro q ⟨x, hx, rfl⟩
      exact ⟨x.val, hx, fun _ ↦ rfl⟩
    · intro v hv
      exact ⟨heV hv, ⟨⟨v, heV hv⟩, hv, rfl⟩⟩
  · rintro ⟨e, he, h1, h2⟩
    have heV : e ⊆ V(H) := H.subset_vertexSet_of_mem_edgeSet he
    refine ⟨e, he, ?_⟩
    ext q
    constructor
    · intro hq
      obtain ⟨v, hve, hvq⟩ := h1 q hq
      exact ⟨⟨v, heV hve⟩, hve, hvq (heV hve)⟩
    · rintro ⟨x, hxe, rfl⟩
      obtain ⟨hxV, hmem⟩ := h2 x.val hxe
      exact hmem

/-- The *vertex-augmented quotient hypergraph* of `H` with respect to an ambient superset
`F ⊇ V(H)` and an equivalence relation `R : Setoid F` with threshold `minCard : ℕ := 1`. Its
vertex set is the image of `V(H)` in `Quotient R`, and its hyperedges are the projected images of
hyperedges of `H` satisfying `(minCard : ENat) ≤ f.encard`. -/
def vaugQuotient (H : Hypergraph V) (F : Set V) (hVF : V(H) ⊆ F) (R : Setoid F)
    (minCard : ℕ := 1) : Hypergraph (Quotient R) where
  vertexSet := (fun x : V(H) ↦ Quotient.mk R ⟨x.val, hVF x.property⟩) '' Set.univ
  edgeSet := { f : Set (Quotient R) |
    (minCard : ENat) ≤ f.encard ∧
      ∃ e ∈ E(H), f = (fun x : F ↦ Quotient.mk R x) '' (Subtype.val ⁻¹' e) }
  subset_vertexSet_of_mem_edgeSet' := by
    rintro f ⟨-, e, he, rfl⟩ q ⟨x, hx, rfl⟩
    exact ⟨⟨x.val, H.mem_vertexSet_of_mem_edgeSet he hx⟩, Set.mem_univ _, rfl⟩

/-- Definitional unfolding of `Hypergraph.vaugQuotient`. -/
lemma vaugQuotient_def (H : Hypergraph V) (F : Set V) (hVF : V(H) ⊆ F) (R : Setoid F)
    (minCard : ℕ := 1) :
    H.vaugQuotient F hVF R minCard =
      { vertexSet := (fun x : V(H) ↦ Quotient.mk R ⟨x.val, hVF x.property⟩) '' Set.univ
        edgeSet := { f : Set (Quotient R) | (minCard : ENat) ≤ f.encard ∧
          ∃ e ∈ E(H), f = (fun x : F ↦ Quotient.mk R x) '' (Subtype.val ⁻¹' e) }
        subset_vertexSet_of_mem_edgeSet' := by
          rintro f ⟨-, e, he, rfl⟩ q ⟨x, hx, rfl⟩
          exact ⟨⟨x.val, H.mem_vertexSet_of_mem_edgeSet he hx⟩, Set.mem_univ _, rfl⟩ } := rfl

/-- The vertex set of `H.vaugQuotient F hVF R minCard` is the projection image of `V(H)` in
`Quotient R`. -/
@[simp]
theorem vaugQuotient_vertexSet (H : Hypergraph V) (F : Set V) (hVF : V(H) ⊆ F) (R : Setoid F)
    (minCard : ℕ := 1) :
    V(H.vaugQuotient F hVF R minCard) =
      (fun x : V(H) ↦ Quotient.mk R ⟨x.val, hVF x.property⟩) '' Set.univ := rfl

/-- Membership characterization for the hyperedge set of `H.vaugQuotient F hVF R minCard`. -/
@[simp, grind =]
theorem mem_vaugQuotient_edgeSet_iff {H : Hypergraph V} {F : Set V} {hVF : V(H) ⊆ F}
    {R : Setoid F} {minCard : ℕ} {f : Set (Quotient R)} :
    f ∈ E(H.vaugQuotient F hVF R minCard) ↔
      (minCard : ENat) ≤ f.encard ∧
        ∃ e ∈ E(H), f = (fun x : F ↦ Quotient.mk R x) '' (Subtype.val ⁻¹' e) := Iff.rfl

/-- Finite-edge characterization of membership in `E(H.vaugQuotient F hVF R minCard)` in terms of
`Set.ncard`. -/
theorem mem_vaugQuotient_edgeSet_iff_of_finite {H : Hypergraph V} {F : Set V} {hVF : V(H) ⊆ F}
    {R : Setoid F} {minCard : ℕ} {f : Set (Quotient R)} (hf : f.Finite) :
    f ∈ E(H.vaugQuotient F hVF R minCard) ↔
      minCard ≤ f.ncard ∧
        ∃ e ∈ E(H), f = (fun x : F ↦ Quotient.mk R x) '' (Subtype.val ⁻¹' e) := by
  rw [mem_vaugQuotient_edgeSet_iff, ← hf.cast_ncard_eq, Nat.cast_le]

/-- `mapSet e` preserves `Set.encard` for subsets of `V(G)`. -/
theorem encard_mapSet {W : Type*} {G : Hypergraph V} {H : Hypergraph W}
    (e : V(G) ≃ V(H)) {s : Set V} (hs : s ⊆ V(G)) :
    (mapSet e s).encard = s.encard := by
  by_cases hsfin : s.Finite
  · have hmfin : (mapSet e s).Finite := (finite_mapSet_iff e hs).mpr hsfin
    rw [← hmfin.cast_ncard_eq, ← hsfin.cast_ncard_eq, ncard_mapSet e hs]
  · have hminf : (mapSet e s).Infinite := mt (finite_mapSet_iff e hs).mp hsfin
    rw [hminf.encard_eq, Set.Infinite.encard_eq hsfin]

/-- Canonical equivalence between the vertex subtype of `H.quotient (R.comap ...)` and that of
`H.vaugQuotient F hVF R`. -/
noncomputable def quotientToVaugEquiv (H : Hypergraph V) (F : Set V) (hVF : V(H) ⊆ F)
    (R : Setoid F) (minCard : ℕ := 1) :
    V(H.quotient (R.comap fun x : V(H) ↦ ⟨x.val, hVF x.property⟩) minCard) ≃
      V(H.vaugQuotient F hVF R minCard) where
  toFun q :=
    ⟨Quotient.liftOn q.val (fun x ↦ Quotient.mk R ⟨x.val, hVF x.property⟩)
      (fun _ _ h ↦ Quotient.sound h), by
      obtain ⟨qval, -⟩ := q
      induction qval using Quotient.inductionOn with
      | _ x => exact ⟨x, Set.mem_univ _, rfl⟩⟩
  invFun q :=
    ⟨Quotient.mk _ q.property.choose, Set.mem_univ _⟩
  left_inv p := by
    obtain ⟨pval, hp⟩ := p
    induction pval using Quotient.inductionOn with
    | _ x =>
      apply Subtype.ext
      let q : V(H.vaugQuotient F hVF R minCard) :=
        ⟨Quotient.mk R ⟨x.val, hVF x.property⟩, ⟨x, Set.mem_univ _, rfl⟩⟩
      have hspec : Quotient.mk R ⟨q.property.choose.val, hVF q.property.choose.property⟩ =
          Quotient.mk R ⟨x.val, hVF x.property⟩ := by
        simpa using q.property.choose_spec.2
      have hrel : (R.comap fun y : V(H) ↦ ⟨y.val, hVF y.property⟩) q.property.choose x := by
        rw [Setoid.comap_rel]
        exact Quotient.exact hspec
      exact Quotient.sound hrel
  right_inv q := by
    apply Subtype.ext
    exact q.property.choose_spec.2

theorem quotientToVaugEquiv_apply (H : Hypergraph V) (F : Set V) (hVF : V(H) ⊆ F)
    (R : Setoid F) (minCard : ℕ := 1) (x : V(H)) :
    ((quotientToVaugEquiv H F hVF R minCard)
      ⟨Quotient.mk (R.comap fun y : V(H) ↦ ⟨y.val, hVF y.property⟩) x, Set.mem_univ _⟩ : Quotient
          R) =
      Quotient.mk R ⟨x.val, hVF x.property⟩ := rfl

/-- Canonical hypergraph isomorphism identifying the intrinsic quotient
`H.quotient (R.comap fun x : V(H) ↦ ⟨x.1, hVF x.2⟩) minCard` with the vertex-augmented quotient
`H.vaugQuotient F hVF R minCard`. -/
noncomputable def quotientIsoVaugQuotient (H : Hypergraph V) (F : Set V) (hVF : V(H) ⊆ F)
    (R : Setoid F) (minCard : ℕ := 1) :
    (H.quotient (R.comap fun x : V(H) ↦ ⟨x.val, hVF x.property⟩) minCard).Iso
      (H.vaugQuotient F hVF R minCard) where
  toEquiv := quotientToVaugEquiv H F hVF R minCard
  map_edgeSet' := by
    let R' := R.comap (fun x : V(H) ↦ ⟨x.val, hVF x.property⟩)
    let φ := quotientToVaugEquiv H F hVF R minCard
    have hmap : ∀ {e : Set V}, e ⊆ V(H) →
        mapSet φ ((fun x : V(H) ↦ Quotient.mk R' x) '' (Subtype.val ⁻¹' e)) =
          (fun x : F ↦ Quotient.mk R x) '' (Subtype.val ⁻¹' e) := by
      intro e he
      ext q
      rw [mem_mapSet_iff]
      constructor
      · rintro ⟨⟨q', _⟩, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨⟨x.val, hVF x.property⟩, hx, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        refine ⟨⟨Quotient.mk R' ⟨y.val, he hy⟩, Set.mem_univ _⟩,
          ⟨⟨y.val, he hy⟩, hy, rfl⟩, rfl⟩
    ext f
    simp only [Set.mem_image, mem_quotient_edgeSet_iff, mem_vaugQuotient_edgeSet_iff]
    constructor
    · rintro ⟨f₀, ⟨hcard, e, he, rfl⟩, rfl⟩
      have heV : e ⊆ V(H) := H.subset_vertexSet_of_mem_edgeSet he
      let f₀ : Set (Quotient R') := (fun x : V(H) ↦ Quotient.mk R' x) '' (Subtype.val ⁻¹' e)
      have hf₀V : f₀ ⊆ V(H.quotient R' minCard) := fun _ _ ↦ Set.mem_univ _
      refine ⟨?_, e, he, hmap heV⟩
      have heq := encard_mapSet (quotientToVaugEquiv H F hVF R minCard) hf₀V
      change (minCard : ENat) ≤ (mapSet (quotientToVaugEquiv H F hVF R minCard) f₀).encard
      rw [heq]
      exact hcard
    · rintro ⟨hcard, e, he, rfl⟩
      have heV : e ⊆ V(H) := H.subset_vertexSet_of_mem_edgeSet he
      let f₀ : Set (Quotient R') := (fun x : V(H) ↦ Quotient.mk R' x) '' (Subtype.val ⁻¹' e)
      have hf₀V : f₀ ⊆ V(H.quotient R' minCard) := fun _ _ ↦ Set.mem_univ _
      refine ⟨f₀, ⟨?_, e, he, rfl⟩, hmap heV⟩
      rw [← hmap heV] at hcard
      rwa [← encard_mapSet φ hf₀V]

/-- Explicit action of `quotientIsoVaugQuotient` on a quotient class `⟦x⟧`. -/
theorem quotientIsoVaugQuotient_apply (H : Hypergraph V) (F : Set V) (hVF : V(H) ⊆ F)
    (R : Setoid F) (minCard : ℕ := 1) (x : V(H)) :
    ((H.quotientIsoVaugQuotient F hVF R minCard).toEquiv
      ⟨Quotient.mk (R.comap fun y : V(H) ↦ ⟨y.val, hVF y.property⟩) x, Set.mem_univ _⟩ : Quotient
          R) =
      Quotient.mk R ⟨x.val, hVF x.property⟩ := rfl

end Quotients

end Hypergraph

section SymmDiffSpaces

open scoped symmDiff

namespace Finset

/-- The $\mathbb{F}_2$-vector space of finite subsets of `α`, with addition given by symmetric
difference `∆` and zero given by `∅`. -/
@[ext]
structure SymmDiffSpace (α : Type*) where
  /-- The underlying finite subset of `α`. -/
  toFinset : Finset α

namespace SymmDiffSpace

section Algebra

variable {α : Type*}

private lemma add_assoc_aux (x y z : Finset.SymmDiffSpace α) :
    (have _ := Classical.decEq α;
      (⟨(⟨x.toFinset ∆ y.toFinset⟩ : Finset.SymmDiffSpace α).toFinset ∆ z.toFinset⟩ :
        Finset.SymmDiffSpace α)) =
      (have _ := Classical.decEq α;
        ⟨x.toFinset ∆ (⟨y.toFinset ∆ z.toFinset⟩ : Finset.SymmDiffSpace α).toFinset⟩) := by
  classical
  ext a
  simp only [Finset.mem_symmDiff]
  tauto

private lemma add_comm_aux (x y : Finset.SymmDiffSpace α) :
    (have _ := Classical.decEq α; ⟨x.toFinset ∆ y.toFinset⟩ : Finset.SymmDiffSpace α) =
      (have _ := Classical.decEq α; ⟨y.toFinset ∆ x.toFinset⟩) := by
  classical
  ext a
  simp only [Finset.mem_symmDiff]
  tauto

private lemma add_zero_aux (x : Finset.SymmDiffSpace α) :
    (have _ := Classical.decEq α; ⟨x.toFinset ∆ ∅⟩ : Finset.SymmDiffSpace α) = x := by
  classical
  ext a
  simp [Finset.mem_symmDiff]

private lemma add_self_aux (x : Finset.SymmDiffSpace α) :
    (have _ := Classical.decEq α; ⟨x.toFinset ∆ x.toFinset⟩ : Finset.SymmDiffSpace α) = ⟨∅⟩ := by
  classical
  ext a
  simp

/-- Additive commutative group structure on `Finset.SymmDiffSpace α`, with `+` equal to
symmetric difference `∆` (using `Classical.decEq α`), `0 = ⟨∅⟩`, and `neg = id`. -/
noncomputable instance instAddCommGroup : AddCommGroup (Finset.SymmDiffSpace α) where
  add x y := have _ := Classical.decEq α; ⟨x.toFinset ∆ y.toFinset⟩
  add_assoc := by exact add_assoc_aux
  zero := ⟨∅⟩
  zero_add x := by exact (add_comm_aux ⟨∅⟩ x).trans (add_zero_aux x)
  add_zero := by exact add_zero_aux
  nsmul :=
    let _ : Zero (Finset.SymmDiffSpace α) := ⟨⟨∅⟩⟩
    let _ : Add (Finset.SymmDiffSpace α) :=
      ⟨fun x y ↦ have _ := Classical.decEq α; ⟨x.toFinset ∆ y.toFinset⟩⟩
    nsmulRec
  neg := id
  zsmul :=
    let _ : Zero (Finset.SymmDiffSpace α) := ⟨⟨∅⟩⟩
    let _ : Add (Finset.SymmDiffSpace α) :=
      ⟨fun x y ↦ have _ := Classical.decEq α; ⟨x.toFinset ∆ y.toFinset⟩⟩
    let _ : Neg (Finset.SymmDiffSpace α) := ⟨id⟩
    zsmulRec
  neg_add_cancel := by exact add_self_aux
  add_comm := by exact add_comm_aux

/-- Definitional unfolding of addition on `Finset.SymmDiffSpace α`. -/
lemma add_def (x y : Finset.SymmDiffSpace α) :
    x + y = (have _ := Classical.decEq α; ⟨x.toFinset ∆ y.toFinset⟩) := rfl

/-- Definitional unfolding of zero on `Finset.SymmDiffSpace α`. -/
lemma zero_def : (0 : Finset.SymmDiffSpace α) = ⟨∅⟩ := rfl

/-- Definitional unfolding of negation on `Finset.SymmDiffSpace α`. -/
lemma neg_def (x : Finset.SymmDiffSpace α) : -x = x := rfl

@[simp]
theorem toFinset_zero : (0 : Finset.SymmDiffSpace α).toFinset = ∅ := rfl

@[simp]
theorem toFinset_neg (x : Finset.SymmDiffSpace α) : (-x).toFinset = x.toFinset := rfl

@[simp, grind =]
theorem toFinset_add [DecidableEq α] (x y : Finset.SymmDiffSpace α) :
    (x + y).toFinset = x.toFinset ∆ y.toFinset := by
  rw [add_def]
  ext a
  classical
  simp [Finset.mem_symmDiff]

@[simp, grind =]
theorem mem_toFinset_add {x y : Finset.SymmDiffSpace α} {a : α} :
    a ∈ (x + y).toFinset ↔
      (a ∈ x.toFinset ∧ a ∉ y.toFinset) ∨ (a ∈ y.toFinset ∧ a ∉ x.toFinset) := by
  classical
  rw [toFinset_add, Finset.mem_symmDiff]

/-- Every element of `Finset.SymmDiffSpace α` has order dividing `2`. -/
@[simp]
theorem two_nsmul (x : Finset.SymmDiffSpace α) : (2 : ℕ) • x = 0 := by
  rw [two_smul]
  have hneg : -x = x := neg_def x
  conv_lhs => lhs; rw [← hneg]
  exact neg_add_cancel x

/-- Scalar multiplication by `ZMod 2` on `Finset.SymmDiffSpace α`, given by `0 • x = 0` and
`1 • x = x`. -/
noncomputable instance instModuleZModTwo : Module (ZMod 2) (Finset.SymmDiffSpace α) :=
  AddCommGroup.zmodModule two_nsmul

private lemma zmodTwo_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Definitional unfolding of `ZMod 2` scalar multiplication on `Finset.SymmDiffSpace α`. -/
lemma smul_def (c : ZMod 2) (x : Finset.SymmDiffSpace α) :
    c • x = if c = 0 then 0 else x := by
  rcases zmodTwo_cases c with rfl | rfl
  · simp
  · simp

@[simp]
theorem toFinset_smul (c : ZMod 2) (x : Finset.SymmDiffSpace α) :
    (c • x).toFinset = if c = 0 then ∅ else x.toFinset := by
  rw [smul_def]
  split_ifs <;> rfl

/-- Indicator map sending `x : Finset.SymmDiffSpace α` to `α →₀ ZMod 2`, mapping `a ∈ x.toFinset`
to `1` and `a ∉ x.toFinset` to `0`. -/
noncomputable def toFinsupp (x : Finset.SymmDiffSpace α) : α →₀ ZMod 2 :=
  Finsupp.indicator x.toFinset (fun _ _ ↦ 1)

lemma toFinsupp_def (x : Finset.SymmDiffSpace α) :
    x.toFinsupp = Finsupp.indicator x.toFinset (fun _ _ ↦ 1) := rfl

@[simp, grind =]
theorem toFinsupp_apply (x : Finset.SymmDiffSpace α) (a : α) :
    x.toFinsupp a = (have _ := Classical.decEq α; if a ∈ x.toFinset then 1 else 0) := by
  classical
  rw [toFinsupp_def, Finsupp.indicator_apply]
  split_ifs <;> rfl

/-- Canonical `ZMod 2`-linear equivalence `Finset.SymmDiffSpace α ≃ₗ[ZMod 2] (α →₀ ZMod 2)`,
requiring no finiteness or decidable-equality assumptions on `α`. -/
noncomputable def toFinsuppLinearEquiv (α : Type*) :
    Finset.SymmDiffSpace α ≃ₗ[ZMod 2] (α →₀ ZMod 2) where
  toFun := toFinsupp
  invFun f := ⟨f.support⟩
  left_inv x := by
    ext a
    simp only [Finsupp.mem_support_iff, toFinsupp_apply, ne_eq]
    classical
    split_ifs with h <;> simp [h]
  right_inv f := by
    ext a
    simp only [toFinsupp_apply, Finsupp.mem_support_iff, ne_eq]
    classical
    rcases zmodTwo_cases (f a) with h | h <;> simp [h]
  map_add' x y := by
    classical
    ext a
    simp only [FunLike.coe_add, Pi.add_apply, toFinsupp_apply, mem_toFinset_add]
    by_cases hx : a ∈ x.toFinset <;> by_cases hy : a ∈ y.toFinset
    · simp only [hx, hy, not_true_eq_false, or_self, ↓reduceIte]
      exact (CharTwo.add_self_eq_zero (1 : ZMod 2)).symm
    · simp [hx, hy]
    · simp [hx, hy]
    · simp [hx, hy]
  map_smul' c x := by
    ext a
    simp only [RingHom.id_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, toFinsupp_apply]
    rcases zmodTwo_cases c with rfl | rfl
    · simp
    · rw [one_smul, one_mul]

@[simp]
theorem toFinsuppLinearEquiv_apply (x : Finset.SymmDiffSpace α) :
    toFinsuppLinearEquiv α x = x.toFinsupp := rfl

@[simp]
theorem toFinsuppLinearEquiv_symm_apply (f : α →₀ ZMod 2) :
    ((toFinsuppLinearEquiv α).symm f).toFinset = f.support := rfl

/-- Unconditional `ZMod 2`-basis of `Finset.SymmDiffSpace α` indexed by `α`, with `i`-th basis
vector `⟨{i}⟩`. -/
noncomputable def singletonBasis (α : Type*) :
    Module.Basis α (ZMod 2) (Finset.SymmDiffSpace α) :=
  Module.Basis.ofRepr (toFinsuppLinearEquiv α)

@[simp]
theorem singletonBasis_apply (i : α) :
    singletonBasis α i = ⟨{i}⟩ := by
  ext a
  simp only [singletonBasis, Module.Basis.coe_ofRepr, toFinsuppLinearEquiv_symm_apply,
    Finsupp.mem_support_iff, ne_eq, Finset.mem_singleton]
  classical
  by_cases h : i = a
  · subst h; simp
  · simp [h, eq_comm]

@[simp]
theorem singletonBasis_repr (x : Finset.SymmDiffSpace α) (i : α) :
    (singletonBasis α).repr x i = x.toFinsupp i := rfl

end Algebra

end SymmDiffSpace

end Finset

namespace Set

/-- The $\mathbb{F}_2$-vector space of arbitrary subsets of `α`, with addition given by symmetric
difference `∆` and zero given by `∅`. -/
@[ext]
structure SymmDiffSpace (α : Type*) where
  /-- The underlying subset of `α`. -/
  toSet : Set α

namespace SymmDiffSpace

section Algebra

variable {α : Type*}

private lemma add_assoc_aux (x y z : Set.SymmDiffSpace α) :
    (⟨(⟨x.toSet ∆ y.toSet⟩ : Set.SymmDiffSpace α).toSet ∆ z.toSet⟩ : Set.SymmDiffSpace α) =
      ⟨x.toSet ∆ (⟨y.toSet ∆ z.toSet⟩ : Set.SymmDiffSpace α).toSet⟩ := by
  ext a
  simp only [Set.mem_symmDiff]
  tauto

private lemma add_comm_aux (x y : Set.SymmDiffSpace α) :
    (⟨x.toSet ∆ y.toSet⟩ : Set.SymmDiffSpace α) = ⟨y.toSet ∆ x.toSet⟩ := by
  ext a
  simp only [Set.mem_symmDiff]
  tauto

private lemma add_zero_aux (x : Set.SymmDiffSpace α) :
    (⟨x.toSet ∆ ∅⟩ : Set.SymmDiffSpace α) = x := by
  ext a
  simp [Set.mem_symmDiff]

private lemma add_self_aux (x : Set.SymmDiffSpace α) :
    (⟨x.toSet ∆ x.toSet⟩ : Set.SymmDiffSpace α) = ⟨∅⟩ := by
  ext a
  simp

/-- Additive commutative group structure on `Set.SymmDiffSpace α`, with `+` equal to symmetric
difference `∆`, `0 = ⟨∅⟩`, and `neg = id`. -/
instance instAddCommGroup : AddCommGroup (Set.SymmDiffSpace α) where
  add x y := ⟨x.toSet ∆ y.toSet⟩
  add_assoc := by exact add_assoc_aux
  zero := ⟨∅⟩
  zero_add x := by exact (add_comm_aux ⟨∅⟩ x).trans (add_zero_aux x)
  add_zero := by exact add_zero_aux
  nsmul :=
    let _ : Zero (Set.SymmDiffSpace α) := ⟨⟨∅⟩⟩
    let _ : Add (Set.SymmDiffSpace α) := ⟨fun x y ↦ ⟨x.toSet ∆ y.toSet⟩⟩
    nsmulRec
  neg := id
  zsmul :=
    let _ : Zero (Set.SymmDiffSpace α) := ⟨⟨∅⟩⟩
    let _ : Add (Set.SymmDiffSpace α) := ⟨fun x y ↦ ⟨x.toSet ∆ y.toSet⟩⟩
    let _ : Neg (Set.SymmDiffSpace α) := ⟨id⟩
    zsmulRec
  neg_add_cancel := by exact add_self_aux
  add_comm := by exact add_comm_aux

/-- Definitional unfolding of addition on `Set.SymmDiffSpace α`. -/
lemma add_def (x y : Set.SymmDiffSpace α) : x + y = ⟨x.toSet ∆ y.toSet⟩ := rfl

/-- Definitional unfolding of zero on `Set.SymmDiffSpace α`. -/
lemma zero_def : (0 : Set.SymmDiffSpace α) = ⟨∅⟩ := rfl

/-- Definitional unfolding of negation on `Set.SymmDiffSpace α`. -/
lemma neg_def (x : Set.SymmDiffSpace α) : -x = x := rfl

@[simp]
theorem toSet_zero : (0 : Set.SymmDiffSpace α).toSet = ∅ := rfl

@[simp]
theorem toSet_neg (x : Set.SymmDiffSpace α) : (-x).toSet = x.toSet := rfl

@[simp, grind =]
theorem toSet_add (x y : Set.SymmDiffSpace α) : (x + y).toSet = x.toSet ∆ y.toSet := rfl

/-- Every element of `Set.SymmDiffSpace α` has order dividing `2`. -/
@[simp]
theorem two_nsmul (x : Set.SymmDiffSpace α) : (2 : ℕ) • x = 0 := by
  rw [two_smul]
  have hneg : -x = x := neg_def x
  conv_lhs => lhs; rw [← hneg]
  exact neg_add_cancel x

/-- Scalar multiplication by `ZMod 2` on `Set.SymmDiffSpace α`, given by `0 • x = 0` and
`1 • x = x`. -/
instance instModuleZModTwo : Module (ZMod 2) (Set.SymmDiffSpace α) :=
  AddCommGroup.zmodModule two_nsmul

private lemma zmodTwo_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Definitional unfolding of `ZMod 2` scalar multiplication on `Set.SymmDiffSpace α`. -/
lemma smul_def (c : ZMod 2) (x : Set.SymmDiffSpace α) : c • x = if c = 0 then 0 else x := by
  rcases zmodTwo_cases c with rfl | rfl
  · simp
  · simp

@[simp]
theorem toSet_smul (c : ZMod 2) (x : Set.SymmDiffSpace α) :
    (c • x).toSet = if c = 0 then ∅ else x.toSet := by
  rw [smul_def]
  split_ifs <;> rfl

/-- Canonical `ZMod 2`-linear equivalence `Set.SymmDiffSpace α ≃ₗ[ZMod 2] (α → ZMod 2)` sending
`x` to the indicator function of `x.toSet`. -/
noncomputable def toFunLinearEquiv (α : Type*) :
    Set.SymmDiffSpace α ≃ₗ[ZMod 2] (α → ZMod 2) where
  toFun x a := by classical exact if a ∈ x.toSet then 1 else 0
  invFun f := ⟨{a | f a = 1}⟩
  left_inv x := by
    ext a
    classical
    simp only [Set.mem_ofPred_eq]
    split_ifs with h <;> simp [h]
  right_inv f := by
    ext a
    classical
    simp only [Set.mem_ofPred_eq]
    rcases zmodTwo_cases (f a) with h | h <;> simp [h]
  map_add' x y := by
    ext a
    classical
    simp only [toSet_add, Set.mem_symmDiff, Pi.add_apply]
    by_cases hx : a ∈ x.toSet <;> by_cases hy : a ∈ y.toSet
    · simp only [hx, hy, not_true_eq_false, or_self, ↓reduceIte]
      exact (CharTwo.add_self_eq_zero (1 : ZMod 2)).symm
    · simp [hx, hy]
    · simp [hx, hy]
    · simp [hx, hy]
  map_smul' c x := by
    ext a
    classical
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, toSet_smul]
    rcases zmodTwo_cases c with rfl | rfl <;> simp

@[simp]
theorem toFunLinearEquiv_apply (x : Set.SymmDiffSpace α) (a : α) :
    toFunLinearEquiv α x a = (have _ := Classical.propDecidable (a ∈ x.toSet);
      if a ∈ x.toSet then 1 else 0) := by
  classical
  change (by classical exact if a ∈ x.toSet then (1 : ZMod 2) else 0) = _
  split_ifs <;> simp

@[simp]
theorem toFunLinearEquiv_symm_apply (f : α → ZMod 2) :
    ((toFunLinearEquiv α).symm f).toSet = {a | f a = 1} := rfl

/-- Under `[Finite α]`, the `ZMod 2`-basis of `Set.SymmDiffSpace α` indexed by `α` with `i`-th
basis vector `⟨{i}⟩`. -/
noncomputable def singletonBasis (α : Type*) [Finite α] :
    Module.Basis α (ZMod 2) (Set.SymmDiffSpace α) :=
  Module.Basis.ofEquivFun (toFunLinearEquiv α)

@[simp]
theorem singletonBasis_apply [Finite α] (i : α) :
    singletonBasis α i = ⟨{i}⟩ := by
  classical
  ext a
  simp only [singletonBasis, Module.Basis.coe_ofEquivFun, toFunLinearEquiv_symm_apply,
    Set.mem_ofPred_eq, Pi.single_apply, Set.mem_singleton_iff]
  by_cases h : i = a
  · subst h; simp
  · simp [h, eq_comm]

@[simp]
theorem singletonBasis_repr [Finite α] (x : Set.SymmDiffSpace α) (i : α) :
    (singletonBasis α).repr x i = toFunLinearEquiv α x i := rfl

end Algebra

end SymmDiffSpace

end Set

end SymmDiffSpaces

section NonVacuityWitnesses

namespace Hypergraph

/-- `[Nontrivial]` witness on `Fin 3`: contracting `{0, 1}` inside `F = Set.univ` of the `2`-edge
hypergraph on `{0, 1}` and `{1, 2}` yields a `minCard = 1` quotient isomorphic to the
vertex-augmented quotient (`quotientIsoVaugQuotient`), containing both the loop `{⟦1⟧}` and the
`2`-edge `{⟦1⟧, ⟦2⟧}`. -/
theorem quotient_fin_three_witness :
    ∃ (H : Hypergraph (Fin 3)) (F : Set (Fin 3)) (hVF : V(H) ⊆ F) (R : Setoid F),
      Nonempty ((H.quotient (R.comap fun x : V(H) ↦ ⟨x.val, hVF x.property⟩) 1).Iso
        (H.vaugQuotient F hVF R 1)) ∧
        (H.vaugQuotient F hVF R 1).size = 2 := by
  let H : Hypergraph (Fin 3) :=
    { vertexSet := Set.univ
      edgeSet := {{0, 1}, {1, 2}}
      subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }
  let F : Set (Fin 3) := Set.univ
  have hVF : V(H) ⊆ F := Set.Subset.rfl
  let cl : F → Fin 2 := fun x ↦ if x.val = 2 then 1 else 0
  let R : Setoid F := Setoid.ker cl
  refine ⟨H, F, hVF, R, ⟨H.quotientIsoVaugQuotient F hVF R 1⟩, ?_⟩
  let q0 : Quotient R := Quotient.mk R ⟨(0 : Fin 3), Set.mem_univ _⟩
  let q2 : Quotient R := Quotient.mk R ⟨(2 : Fin 3), Set.mem_univ _⟩
  have hq01 : Quotient.mk R ⟨(1 : Fin 3), Set.mem_univ _⟩ = q0 :=
    Quotient.sound (by simp [R, cl])
  have hq02 : q0 ≠ q2 := fun h ↦ by
    have hrel : cl ⟨(0 : Fin 3), Set.mem_univ _⟩ = cl ⟨(2 : Fin 3), Set.mem_univ _⟩ :=
      Quotient.exact h
    simp [cl] at hrel
  have h01img : (fun x : F ↦ Quotient.mk R x) '' (Subtype.val ⁻¹' ({0, 1} : Set (Fin 3))) =
      {q0} := by
    ext q
    constructor
    · rintro ⟨x, (h0 | h1), rfl⟩
      · rw [show x = ⟨(0 : Fin 3), Set.mem_univ _⟩ from Subtype.ext h0]; rfl
      · rw [show x = ⟨(1 : Fin 3), Set.mem_univ _⟩ from Subtype.ext h1]; exact hq01
    · intro hq
      rw [Set.mem_singleton_iff.mp hq]
      exact ⟨⟨(0 : Fin 3), Set.mem_univ _⟩, Or.inl rfl, rfl⟩
  have h12img : (fun x : F ↦ Quotient.mk R x) '' (Subtype.val ⁻¹' ({1, 2} : Set (Fin 3))) =
      {q0, q2} := by
    ext q
    constructor
    · rintro ⟨x, (h1 | h2), rfl⟩
      · rw [show x = ⟨(1 : Fin 3), Set.mem_univ _⟩ from Subtype.ext h1]
        change Quotient.mk R ⟨(1 : Fin 3), Set.mem_univ _⟩ ∈ ({q0, q2} : Set (Quotient R))
        rw [hq01]
        exact Or.inl rfl
      · rw [show x = ⟨(2 : Fin 3), Set.mem_univ _⟩ from Subtype.ext h2]
        exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨⟨(1 : Fin 3), Set.mem_univ _⟩, Or.inl rfl, hq01⟩
      · exact ⟨⟨(2 : Fin 3), Set.mem_univ _⟩, Or.inr rfl, rfl⟩
  have hE : E(H.vaugQuotient F hVF R 1) = {{q0}, {q0, q2}} := by
    ext f
    rw [mem_vaugQuotient_edgeSet_iff_of_finite (Set.toFinite f)]
    constructor
    · rintro ⟨_, e, (rfl | rfl), rfl⟩
      · exact h01img ▸ Or.inl rfl
      · exact h12img ▸ Or.inr rfl
    · rintro (rfl | rfl)
      · refine ⟨?_, {0, 1}, Or.inl rfl, h01img.symm⟩
        rw [Set.ncard_singleton]
      · refine ⟨?_, {1, 2}, Or.inr rfl, h12img.symm⟩
        rw [Set.ncard_pair hq02]
        decide
  have hneS : ({q0} : Set (Quotient R)) ≠ {q0, q2} := fun h ↦ by
    have hmem : q2 ∈ ({q0} : Set (Quotient R)) := h ▸ Or.inr rfl
    exact hq02 (Set.mem_singleton_iff.mp hmem).symm
  rw [size_def, hE, Set.ncard_pair hneS]

/-- `[Nontrivial]` witness on `Fin 4`: contracting `{0, 1}` in `{{0, 1}, {1, 2, 3}}` collapses
`{0, 1}` to a loop `{⟦0⟧}` of cardinality `1`, which survives in `H.quotient R 1` (`size = 2`)
but is dropped in `H.quotient R 2` (`size = 1`), where `quotientIsoVaugQuotient` still
identifies the intrinsic and vertex-augmented quotients. -/
theorem quotient_minCard_two_loop_drop_fin_four :
    ∃ (H : Hypergraph (Fin 4)) (F : Set (Fin 4)) (hVF : V(H) ⊆ F) (R : Setoid F),
      Nonempty ((H.quotient (R.comap fun x : V(H) ↦ ⟨x.val, hVF x.property⟩) 2).Iso
        (H.vaugQuotient F hVF R 2)) ∧
        (H.vaugQuotient F hVF R 1).size = 2 ∧
        (H.vaugQuotient F hVF R 2).size = 1 := by
  let H : Hypergraph (Fin 4) :=
    { vertexSet := Set.univ
      edgeSet := {{0, 1}, {1, 2, 3}}
      subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }
  let F : Set (Fin 4) := Set.univ
  have hVF : V(H) ⊆ F := Set.Subset.rfl
  let cl : F → Fin 3 := fun x ↦ if x.val = 0 ∨ x.val = 1 then 0 else if x.val = 2 then 1 else 2
  let R : Setoid F := Setoid.ker cl
  refine ⟨H, F, hVF, R, ⟨H.quotientIsoVaugQuotient F hVF R 2⟩, ?_⟩
  let q0 : Quotient R := Quotient.mk R ⟨(0 : Fin 4), Set.mem_univ _⟩
  let q2 : Quotient R := Quotient.mk R ⟨(2 : Fin 4), Set.mem_univ _⟩
  let q3 : Quotient R := Quotient.mk R ⟨(3 : Fin 4), Set.mem_univ _⟩
  have hq01 : Quotient.mk R ⟨(1 : Fin 4), Set.mem_univ _⟩ = q0 :=
    Quotient.sound (by simp [R, cl])
  have hq02 : q0 ≠ q2 := fun h ↦ by
    have hrel : cl ⟨(0 : Fin 4), Set.mem_univ _⟩ = cl ⟨(2 : Fin 4), Set.mem_univ _⟩ :=
      Quotient.exact h
    simp [cl] at hrel
  have hq03 : q0 ≠ q3 := fun h ↦ by
    have hrel : cl ⟨(0 : Fin 4), Set.mem_univ _⟩ = cl ⟨(3 : Fin 4), Set.mem_univ _⟩ :=
      Quotient.exact h
    simp [cl] at hrel
  have hq23 : q2 ≠ q3 := fun h ↦ by
    have hrel : cl ⟨(2 : Fin 4), Set.mem_univ _⟩ = cl ⟨(3 : Fin 4), Set.mem_univ _⟩ :=
      Quotient.exact h
    simp [cl] at hrel
  have h01img : (fun x : F ↦ Quotient.mk R x) '' (Subtype.val ⁻¹' ({0, 1} : Set (Fin 4))) =
      {q0} := by
    ext q
    constructor
    · rintro ⟨x, (h0 | h1), rfl⟩
      · rw [show x = ⟨(0 : Fin 4), Set.mem_univ _⟩ from Subtype.ext h0]; rfl
      · rw [show x = ⟨(1 : Fin 4), Set.mem_univ _⟩ from Subtype.ext h1]; exact hq01
    · intro hq
      rw [Set.mem_singleton_iff.mp hq]
      exact ⟨⟨(0 : Fin 4), Set.mem_univ _⟩, Or.inl rfl, rfl⟩
  have h123img : (fun x : F ↦ Quotient.mk R x) '' (Subtype.val ⁻¹' ({1, 2, 3} : Set (Fin 4))) =
      {q0, q2, q3} := by
    ext q
    constructor
    · rintro ⟨x, (h1 | h2 | h3), rfl⟩
      · rw [show x = ⟨(1 : Fin 4), Set.mem_univ _⟩ from Subtype.ext h1]
        change Quotient.mk R ⟨(1 : Fin 4), Set.mem_univ _⟩ ∈ ({q0, q2, q3} : Set (Quotient R))
        rw [hq01]
        exact Or.inl rfl
      · rw [show x = ⟨(2 : Fin 4), Set.mem_univ _⟩ from Subtype.ext h2]
        exact Or.inr (Or.inl rfl)
      · rw [show x = ⟨(3 : Fin 4), Set.mem_univ _⟩ from Subtype.ext h3]
        exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨⟨(1 : Fin 4), Set.mem_univ _⟩, Or.inl rfl, hq01⟩
      · exact ⟨⟨(2 : Fin 4), Set.mem_univ _⟩, Or.inr (Or.inl rfl), rfl⟩
      · exact ⟨⟨(3 : Fin 4), Set.mem_univ _⟩, Or.inr (Or.inr rfl), rfl⟩
  have hq0_not : q0 ∉ ({q2, q3} : Set (Quotient R)) := by
    rintro (h | h)
    · exact hq02 h
    · exact hq03 h
  have hcard123 : ({q0, q2, q3} : Set (Quotient R)).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem hq0_not, Set.ncard_pair hq23]
  constructor
  · have hE1 : E(H.vaugQuotient F hVF R 1) = {{q0}, {q0, q2, q3}} := by
      ext f
      rw [mem_vaugQuotient_edgeSet_iff_of_finite (Set.toFinite f)]
      constructor
      · rintro ⟨_, e, (rfl | rfl), rfl⟩
        · exact h01img ▸ Or.inl rfl
        · exact h123img ▸ Or.inr rfl
      · rintro (rfl | rfl)
        · refine ⟨?_, {0, 1}, Or.inl rfl, h01img.symm⟩
          rw [Set.ncard_singleton]
        · refine ⟨?_, {1, 2, 3}, Or.inr rfl, h123img.symm⟩
          rw [hcard123]
          decide
    have hneS : ({q0} : Set (Quotient R)) ≠ {q0, q2, q3} := fun h ↦ by
      have hmem : q2 ∈ ({q0} : Set (Quotient R)) := h ▸ Or.inr (Or.inl rfl)
      exact hq02 (Set.mem_singleton_iff.mp hmem).symm
    rw [size_def, hE1, Set.ncard_pair hneS]
  · have hE2 : E(H.vaugQuotient F hVF R 2) = {{q0, q2, q3}} := by
      ext f
      rw [mem_vaugQuotient_edgeSet_iff_of_finite (Set.toFinite f)]
      constructor
      · rintro ⟨hcard, e, (rfl | rfl), rfl⟩
        · rw [h01img, Set.ncard_singleton] at hcard
          omega
        · exact h123img ▸ rfl
      · rintro rfl
        refine ⟨?_, {1, 2, 3}, Or.inr rfl, h123img.symm⟩
        rw [hcard123]
        decide
    rw [size_def, hE2, Set.ncard_singleton]

/-- `[Nontrivial]` witness on `ℕ`: the hypergraph with single infinite hyperedge `Set.univ`
retains `Set.univ` in both `H.quotient ⊥ m` and `H.vaugQuotient Set.univ _ ⊥ m` for every
threshold `m : ℕ` (since `Set.univ.encard = ⊤`). -/
theorem quotient_infinite_edge_nat_witness (m : ℕ) :
    ∃ (H : Hypergraph ℕ) (F : Set ℕ) (hVF : V(H) ⊆ F) (R : Setoid F),
      Nonempty ((H.quotient (R.comap fun x : V(H) ↦ ⟨x.val, hVF x.property⟩) m).Iso
        (H.vaugQuotient F hVF R m)) ∧
        E(H.vaugQuotient F hVF R m) = {Set.univ} := by
  let H : Hypergraph ℕ :=
    { vertexSet := Set.univ
      edgeSet := {Set.univ}
      subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }
  let F : Set ℕ := Set.univ
  have hVF : V(H) ⊆ F := Set.Subset.rfl
  let R : Setoid F := ⊥
  refine ⟨H, F, hVF, R, ⟨H.quotientIsoVaugQuotient F hVF R m⟩, ?_⟩
  have himg : (fun x : F ↦ Quotient.mk R x) '' (Subtype.val ⁻¹' (Set.univ : Set ℕ)) =
      Set.univ := by
    ext q
    simp only [Set.preimage_univ, Set.image_univ, Set.mem_range, Set.mem_univ, iff_true]
    exact Quotient.exists_rep q
  have hinf : (Set.univ : Set (Quotient R)).Infinite := by
    have _ : Infinite F := Infinite.of_injective (fun n : ℕ ↦ (⟨n, Set.mem_univ n⟩ : F))
      (fun a b h ↦ congrArg Subtype.val h)
    have _ : Infinite (Quotient R) :=
      Infinite.of_injective (Quotient.mk R) (fun a b h ↦ by
        have hab : R a b := Quotient.exact h
        exact hab)
    exact Set.infinite_univ
  ext f
  rw [mem_vaugQuotient_edgeSet_iff]
  constructor
  · rintro ⟨_, e, he, rfl⟩
    rw [Set.mem_singleton_iff.mp he, himg]
    exact Set.mem_singleton _
  · intro hf
    rw [Set.mem_singleton_iff.mp hf]
    refine ⟨?_, Set.univ, Set.mem_singleton _, himg.symm⟩
    rw [hinf.encard_eq]
    exact le_top

end Hypergraph

namespace Finset.SymmDiffSpace

/-- `[Nontrivial]` witness on `Fin 3` for `Finset.SymmDiffSpace.singletonBasis`:
`({0, 1} : Finset (Fin 3)) ∆ ({1, 2} : Finset (Fin 3)) = {0, 2}`, and the linear combination
of the singleton basis with indicator `repr ⟨{0, 2}⟩` reconstructs `⟨{0, 2}⟩`. -/
theorem singletonBasis_fin_three_witness :
    let b := Finset.SymmDiffSpace.singletonBasis (Fin 3)
    (⟨{0, 1}⟩ : Finset.SymmDiffSpace (Fin 3)) + ⟨{1, 2}⟩ = ⟨{0, 2}⟩ ∧
      b 0 + b 2 = ⟨{0, 2}⟩ ∧
      b.repr ⟨{0, 2}⟩ 0 = 1 ∧ b.repr ⟨{0, 2}⟩ 1 = 0 ∧ b.repr ⟨{0, 2}⟩ 2 = 1 := by
  intro b
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext a
    fin_cases a <;> simp [Finset.mem_symmDiff]
  · rw [singletonBasis_apply, singletonBasis_apply]
    ext a
    fin_cases a <;> simp [Finset.mem_symmDiff]
  · simp [b]
  · simp [b]
  · simp [b]

end Finset.SymmDiffSpace

end NonVacuityWitnesses
