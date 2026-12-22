module

public import PaperLib.Algebra.GraphAlgebra.CuntzKrieger
public import TauCeti.RepresentationTheory.Quiver.Preprojective.Basic

import TauCeti.RepresentationTheory.Quiver.PathAlgebra.OfArrows

/-!
# Universal Leavitt Path Algebras, Normal-Form Spanning, and Faithful Representations

This module constructs the universal Leavitt path algebra `Quiver.LeavittPathAlgebra k V` of a
quiver `V` with finite vertex type over a commutative ring `k` as the quotient of the doubled path
algebra `TauCeti.pathAlgebra k (Quiver.Symmetrify V)` modulo its Cuntz–Krieger relation ideal:

1. **Doubled path presentation and universal property**: `Quiver.cuntzKriegerRelatorSet`,
   `Quiver.cuntzKriegerIdeal`, `Quiver.LeavittPathAlgebra`, `mkAlgHom`, `vertex`, `arrow`,
   `ghostArrow`, `realPath`, `ghostPath`, `isCuntzKriegerFamily_universal`,
   `isUnitalCuntzKriegerFamily_universal`, `liftAlgHom`, `algHom_ext`, `algHomEquiv`, and
   `mapRingHom`.
2. **Canonical involution and normal-form spanning**: `invol`, `opAlgEquiv`, `normalFormMonomial`,
   `normalFormSet`, `normalFormMonomial_mul_eq_zero_or_mem`, and `span_normalFormSet_eq_top`.
3. **Classical models and faithful representation**: `edgelessAlgEquiv`, `orientedA2AlgEquiv`, and
   the faithful endomorphism representation on `((V × List (Σ a b : V, a ⟶ b) × ℕ) →₀ k)` proving
   nonvanishing of all vertex idempotents, arrows, ghost arrows, and path evaluations.

## Main declarations

* `Quiver.cuntzKriegerRelatorSet`, `Quiver.cuntzKriegerIdeal`, `Quiver.LeavittPathAlgebra`,
  `mkAlgHom`, `vertex`, `arrow`, `ghostArrow`, `realPath`, `ghostPath`.
* `isCuntzKriegerFamily_universal`, `isUnitalCuntzKriegerFamily_universal`, `liftAlgHom`,
  `algHom_ext`, `algHomEquiv`, `mapRingHom`, `invol`, `opAlgEquiv`.
* `normalFormMonomial`, `normalFormSet`, `normalFormMonomial_mul_eq_zero_or_mem`,
  `span_normalFormSet_eq_top`, `edgelessAlgEquiv`, `orientedA2AlgEquiv`.
* `freeRepVertex`, `freeRepArrow`, `freeRepGhostArrow`, `isCuntzKriegerFamily_freeRep`,
  `isUnitalCuntzKriegerFamily_freeRep`, `freeRepVertex_ne_zero`, `vertex_ne_zero`, `arrow_ne_zero`,
  `ghostArrow_ne_zero`, `realPath_ne_zero`, `ghostPath_ne_zero`, `instNontrivial`.

## References

* Roozbeh Hazrat, Zachary Mesyan, Benjamin Steinberg, *Zhang twists for semigroups and
  groupoids, with applications to Steinberg algebras*, arXiv:2610.21005 (2026) (source licensed
  under CC BY 4.0).
-/

public section

universe u v w w'

namespace Quiver

/-! ### 1. Doubled path presentation, universal property, and canonical involution -/

section RelatorsAndIdeal

variable (k : Type w) [Ring k] (V : Type u) [Quiver.{v} V]

/-- Defining generator set of the Cuntz–Krieger ideal in `TauCeti.pathAlgebra k (Symmetrify V)`:
head-backtrack relators `e e* - e_v`, cross-orthogonality relators `e f*` for distinct outgoing
arrows in `Quiver.Star u`, and regular-vertex relators `e_u - ∑ᶠ x : Star u, x* x`. -/
def cuntzKriegerRelatorSet : Set (TauCeti.pathAlgebra k (Symmetrify V)) :=
  {r | (∃ (u v : V) (e : u ⟶ v),
        r = TauCeti.headBacktrackElem k e - TauCeti.doubledVertexIdempotent k v) ∨
      (∃ (u v₁ v₂ : V) (e : u ⟶ v₁) (f : u ⟶ v₂), (⟨v₁, e⟩ : Star u) ≠ ⟨v₂, f⟩ ∧
        r = TauCeti.PathAlgebra.ofArrow (Symmetrify.of.map e) *
          TauCeti.PathAlgebra.ofArrow (Quiver.reverse (Symmetrify.of.map f))) ∨
      (∃ u : V, IsRegularVertex u ∧
        r = TauCeti.doubledVertexIdempotent k u - ∑ᶠ x : Star u, TauCeti.tailBacktrackElem k x.2)}

/-- Definitional unfolding of `cuntzKriegerRelatorSet`. -/
theorem cuntzKriegerRelatorSet_def : cuntzKriegerRelatorSet k V =
    {r | (∃ (u v : V) (e : u ⟶ v),
          r = TauCeti.headBacktrackElem k e - TauCeti.doubledVertexIdempotent k v) ∨
        (∃ (u v₁ v₂ : V) (e : u ⟶ v₁) (f : u ⟶ v₂), (⟨v₁, e⟩ : Star u) ≠ ⟨v₂, f⟩ ∧
          r = TauCeti.PathAlgebra.ofArrow (Symmetrify.of.map e) *
            TauCeti.PathAlgebra.ofArrow (Quiver.reverse (Symmetrify.of.map f))) ∨
        (∃ u : V, IsRegularVertex u ∧
          r = TauCeti.doubledVertexIdempotent k u -
            ∑ᶠ x : Star u, TauCeti.tailBacktrackElem k x.2)} := by rfl

/-- Membership characterization for `cuntzKriegerRelatorSet`. -/
@[simp, grind =] theorem mem_cuntzKriegerRelatorSet_iff {r : TauCeti.pathAlgebra k (Symmetrify V)} :
    r ∈ cuntzKriegerRelatorSet k V ↔
      (∃ (u v : V) (e : u ⟶ v),
        r = TauCeti.headBacktrackElem k e - TauCeti.doubledVertexIdempotent k v) ∨
      (∃ (u v₁ v₂ : V) (e : u ⟶ v₁) (f : u ⟶ v₂), (⟨v₁, e⟩ : Star u) ≠ ⟨v₂, f⟩ ∧
        r = TauCeti.PathAlgebra.ofArrow (Symmetrify.of.map e) *
          TauCeti.PathAlgebra.ofArrow (Quiver.reverse (Symmetrify.of.map f))) ∨
      (∃ u : V, IsRegularVertex u ∧ r = TauCeti.doubledVertexIdempotent k u -
        ∑ᶠ x : Star u, TauCeti.tailBacktrackElem k x.2) := by rfl

/-- Containment of `cuntzKriegerRelatorSet k V` in any set `S` reduces to checking the three
Cuntz–Krieger relator families directly. -/
theorem cuntzKriegerRelatorSet_subset_iff {S : Set (TauCeti.pathAlgebra k (Symmetrify V))} :
    cuntzKriegerRelatorSet k V ⊆ S ↔
      (∀ {u v : V} (e : u ⟶ v),
        TauCeti.headBacktrackElem k e - TauCeti.doubledVertexIdempotent k v ∈ S) ∧
      (∀ {u v₁ v₂ : V} (e : u ⟶ v₁) (f : u ⟶ v₂), (⟨v₁, e⟩ : Star u) ≠ ⟨v₂, f⟩ →
        TauCeti.PathAlgebra.ofArrow (Symmetrify.of.map e) *
          TauCeti.PathAlgebra.ofArrow (Quiver.reverse (Symmetrify.of.map f)) ∈ S) ∧
      (∀ {u : V}, IsRegularVertex u → TauCeti.doubledVertexIdempotent k u -
        (∑ᶠ x : Star u, TauCeti.tailBacktrackElem k x.2) ∈ S) := by
  refine ⟨fun h ↦ ⟨fun e ↦ h (Or.inl ⟨_, _, e, rfl⟩),
    fun e f hne ↦ h (Or.inr (Or.inl ⟨_, _, _, e, f, hne, rfl⟩)),
    fun hu ↦ h (Or.inr (Or.inr ⟨_, hu, rfl⟩))⟩, ?_⟩
  rintro ⟨h1, h2, h3⟩ _ (⟨_, _, e, rfl⟩ | ⟨_, _, _, e, f, hne, rfl⟩ | ⟨_, hu, rfl⟩)
  exacts [h1 e, h2 e f hne, h3 hu]

/-- The **Cuntz–Krieger two-sided ideal** `I_CK(k, V)` of `TauCeti.pathAlgebra k (Symmetrify V)`,
generated by `cuntzKriegerRelatorSet k V`. -/
noncomputable def cuntzKriegerIdeal : TwoSidedIdeal (TauCeti.pathAlgebra k (Symmetrify V)) :=
  TwoSidedIdeal.span (cuntzKriegerRelatorSet k V)

/-- Definitional unfolding of `cuntzKriegerIdeal` as a two-sided ideal span. -/
theorem cuntzKriegerIdeal_eq_span :
    cuntzKriegerIdeal k V = TwoSidedIdeal.span (cuntzKriegerRelatorSet k V) := by rfl

variable {V}

/-- Every head-backtrack relator `e e* - e_v` lies in `cuntzKriegerIdeal k V`. -/
theorem headBacktrack_sub_mem_cuntzKriegerIdeal {u v : V} (e : u ⟶ v) :
    TauCeti.headBacktrackElem k e - TauCeti.doubledVertexIdempotent k v ∈ cuntzKriegerIdeal k V :=
  TwoSidedIdeal.subset_span (Or.inl ⟨u, v, e, rfl⟩)

/-- Every cross-arrow relator `e f*` for distinct outgoing arrows lies in
`cuntzKriegerIdeal k V`. -/
theorem crossArrow_mem_cuntzKriegerIdeal {u v₁ v₂ : V} (e : u ⟶ v₁) (f : u ⟶ v₂)
    (h : (⟨v₁, e⟩ : Star u) ≠ ⟨v₂, f⟩) :
    TauCeti.PathAlgebra.ofArrow (Symmetrify.of.map e) *
        TauCeti.PathAlgebra.ofArrow (Quiver.reverse (Symmetrify.of.map f)) ∈
      cuntzKriegerIdeal k V :=
  TwoSidedIdeal.subset_span (Or.inr (Or.inl ⟨u, v₁, v₂, e, f, h, rfl⟩))

/-- Every regular-vertex relator `e_u - ∑ᶠ x : Star u, x* x` lies in `cuntzKriegerIdeal k V`. -/
theorem regularVertex_sub_mem_cuntzKriegerIdeal {u : V} (hu : IsRegularVertex u) :
    TauCeti.doubledVertexIdempotent k u - (∑ᶠ x : Star u, TauCeti.tailBacktrackElem k x.2) ∈
      cuntzKriegerIdeal k V :=
  TwoSidedIdeal.subset_span (Or.inr (Or.inr ⟨u, hu, rfl⟩))

end RelatorsAndIdeal

/-- The **Leavitt path algebra** `L_k(V)` of a quiver `V` with finite vertex type over a
commutative ring `k`: the quotient of `TauCeti.pathAlgebra k (Symmetrify V)` modulo
`(cuntzKriegerIdeal k V).asIdeal`. -/
noncomputable abbrev LeavittPathAlgebra (k : Type w) [CommRing k] (V : Type u)
    [Quiver.{v} V] [Finite V] : Type (max u v w) :=
  TauCeti.pathAlgebra k (Symmetrify V) ⧸ (cuntzKriegerIdeal k V).asIdeal

namespace LeavittPathAlgebra

section UniversalAndInvolution

variable (k : Type w) [CommRing k] (V : Type u) [Quiver.{v} V] [Finite V]

/-- Canonical quotient `k`-algebra homomorphism `k V̂ →ₐ[k] LeavittPathAlgebra k V`. -/
noncomputable def mkAlgHom : TauCeti.pathAlgebra k (Symmetrify V) →ₐ[k] LeavittPathAlgebra k V :=
  Ideal.Quotient.mkₐ k (cuntzKriegerIdeal k V).asIdeal

/-- Definitional unfolding of `mkAlgHom`. -/
theorem mkAlgHom_def : mkAlgHom k V = Ideal.Quotient.mkₐ k (cuntzKriegerIdeal k V).asIdeal := by rfl

/-- Evaluation of `mkAlgHom` as `Ideal.Quotient.mk`. -/
theorem mkAlgHom_apply (x : TauCeti.pathAlgebra k (Symmetrify V)) :
    mkAlgHom k V x = Ideal.Quotient.mk (cuntzKriegerIdeal k V).asIdeal x :=
  congrFun (Ideal.Quotient.mkₐ_eq_mk k (cuntzKriegerIdeal k V).asIdeal) x

/-- The canonical quotient homomorphism `mkAlgHom k V` is surjective. -/
theorem mkAlgHom_surjective : Function.Surjective (mkAlgHom k V) := Ideal.Quotient.mk_surjective

/-- An element of `TauCeti.pathAlgebra k (Symmetrify V)` maps to `0` under `mkAlgHom k V` iff it
belongs to `cuntzKriegerIdeal k V`. -/
@[simp, grind =] theorem mkAlgHom_eq_zero_iff {x : TauCeti.pathAlgebra k (Symmetrify V)} :
    mkAlgHom k V x = 0 ↔ x ∈ cuntzKriegerIdeal k V := by
  rw [mkAlgHom_apply, Ideal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.mem_asIdeal]

variable {V}

/-- Canonical vertex idempotent `p_u` in `LeavittPathAlgebra k V`. -/
noncomputable def vertex (u : V) : LeavittPathAlgebra k V :=
  mkAlgHom k V (TauCeti.doubledVertexIdempotent k u)

/-- Definitional unfolding of `vertex`. -/
theorem vertex_def (u : V) :
    vertex k u = mkAlgHom k V (TauCeti.doubledVertexIdempotent k u) := by rfl

/-- Canonical real arrow generator `s_e` in `LeavittPathAlgebra k V` for `e : u ⟶ v`. -/
noncomputable def arrow ⦃u v : V⦄ (e : u ⟶ v) : LeavittPathAlgebra k V :=
  mkAlgHom k V (TauCeti.PathAlgebra.ofArrow (Symmetrify.of.map e))

/-- Definitional unfolding of `arrow`. -/
theorem arrow_def ⦃u v : V⦄ (e : u ⟶ v) :
    arrow k e = mkAlgHom k V (TauCeti.PathAlgebra.ofArrow (Symmetrify.of.map e)) := by rfl

/-- Canonical reverse ghost arrow generator `t_e` in `LeavittPathAlgebra k V` for `e : u ⟶ v`. -/
noncomputable def ghostArrow ⦃u v : V⦄ (e : u ⟶ v) : LeavittPathAlgebra k V :=
  mkAlgHom k V (TauCeti.PathAlgebra.ofArrow (Quiver.reverse (Symmetrify.of.map e)))

/-- Definitional unfolding of `ghostArrow`. -/
theorem ghostArrow_def ⦃u v : V⦄ (e : u ⟶ v) :
    ghostArrow k e =
      mkAlgHom k V (TauCeti.PathAlgebra.ofArrow (Quiver.reverse (Symmetrify.of.map e))) := by rfl

/-- Canonical real path evaluation `σ(α)` in `LeavittPathAlgebra k V`. -/
noncomputable def realPath {u w : V} (α : Path u w) : LeavittPathAlgebra k V :=
  ckRealPath (vertex k (V := V)) (arrow k) α

/-- Definitional unfolding of `realPath`. -/
theorem realPath_def {u w : V} (α : Path u w) :
    realPath k α = ckRealPath (vertex k (V := V)) (arrow k) α := by rfl

/-- Canonical ghost path evaluation `τ(α)` in `LeavittPathAlgebra k V`. -/
noncomputable def ghostPath {u w : V} (α : Path u w) : LeavittPathAlgebra k V :=
  ckGhostPath (vertex k (V := V)) (ghostArrow k) α

/-- Definitional unfolding of `ghostPath`. -/
theorem ghostPath_def {u w : V} (α : Path u w) :
    ghostPath k α = ckGhostPath (vertex k (V := V)) (ghostArrow k) α := by rfl

/-- Real path evaluation of the trivial path `.nil` at `u` is `vertex k u`. -/
@[simp, grind =] theorem realPath_nil (u : V) : realPath k (.nil : Path u u) = vertex k u := by
  rw [realPath_def, ckRealPath_nil]

/-- Real path evaluation of `α.cons e` multiplies on the left by `arrow k e`. -/
@[simp, grind =] theorem realPath_cons {u x w : V} (α : Path u x) (e : x ⟶ w) :
    realPath k (α.cons e) = arrow k e * realPath k α := by
  rw [realPath_def, ckRealPath_cons, ← realPath_def]

/-- Ghost path evaluation of the trivial path `.nil` at `u` is `vertex k u`. -/
@[simp, grind =] theorem ghostPath_nil (u : V) : ghostPath k (.nil : Path u u) = vertex k u := by
  rw [ghostPath_def, ckGhostPath_nil]

/-- Ghost path evaluation of `α.cons e` multiplies on the right by `ghostArrow k e`. -/
@[simp, grind =] theorem ghostPath_cons {u x w : V} (α : Path u x) (e : x ⟶ w) :
    ghostPath k (α.cons e) = ghostPath k α * ghostArrow k e := by
  rw [ghostPath_def, ckGhostPath_cons, ← ghostPath_def]

variable (V) in
/-- The canonical generators `(vertex, arrow, ghostArrow)` form a Cuntz–Krieger `V`-family in
`LeavittPathAlgebra k V`. -/
theorem isCuntzKriegerFamily_universal :
    IsCuntzKriegerFamily (vertex k (V := V)) (arrow k) (ghostArrow k) := by
  refine ⟨fun u ↦ ?_, fun {u v} h ↦ ?_, fun {u v} e ↦ ⟨?_, ?_, ?_, ?_⟩,
    fun {u v} e ↦ ?_, fun {u v₁ v₂} e f h ↦ ?_, fun u hu ↦ ?_⟩
  · rw [vertex_def, ← map_mul, TauCeti.doubledVertexIdempotent_def,
      TauCeti.PathAlgebra.vertexIdempotent_mul_self]
  · have hobj : (Symmetrify.of.obj u : Symmetrify V) ≠ Symmetrify.of.obj v :=
      fun heq ↦ h (TauCeti.symmetrify_of_obj_bijective.1 heq)
    rw [vertex_def, vertex_def, ← map_mul, TauCeti.doubledVertexIdempotent_def,
      TauCeti.doubledVertexIdempotent_def,
      TauCeti.PathAlgebra.vertexIdempotent_mul_vertexIdempotent_of_ne hobj, map_zero]
  · rw [vertex_def, arrow_def, ← map_mul, TauCeti.doubledVertexIdempotent_def,
      TauCeti.PathAlgebra.vertexIdempotent_mul_ofArrow_self]
  · rw [vertex_def, arrow_def, ← map_mul, TauCeti.doubledVertexIdempotent_def,
      TauCeti.PathAlgebra.ofArrow_mul_vertexIdempotent_self]
  · rw [vertex_def, ghostArrow_def, ← map_mul, TauCeti.doubledVertexIdempotent_def,
      TauCeti.PathAlgebra.vertexIdempotent_mul_ofArrow_self]
  · rw [vertex_def, ghostArrow_def, ← map_mul, TauCeti.doubledVertexIdempotent_def,
      TauCeti.PathAlgebra.ofArrow_mul_vertexIdempotent_self]
  · rw [arrow_def, ghostArrow_def, ← map_mul,
      TauCeti.ofArrow_mul_ofArrow_reverse_eq_headBacktrackElem, vertex_def, ← sub_eq_zero,
      ← map_sub, mkAlgHom_eq_zero_iff]
    exact headBacktrack_sub_mem_cuntzKriegerIdeal k e
  · rw [arrow_def, ghostArrow_def, ← map_mul, mkAlgHom_eq_zero_iff]
    exact crossArrow_mem_cuntzKriegerIdeal k e f h
  · have _ : Finite (Star u) := (isRegularVertex_iff_nonempty_star.mp hu).2
    let _ := Fintype.ofFinite (Star u)
    have hmem := regularVertex_sub_mem_cuntzKriegerIdeal k hu
    rw [finsum_eq_sum_of_fintype, ← mkAlgHom_eq_zero_iff, map_sub, sub_eq_zero, map_sum] at hmem
    rw [finsum_eq_sum_of_fintype, vertex_def, hmem]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [ghostArrow_def, arrow_def, ← map_mul,
        TauCeti.ofArrow_reverse_mul_ofArrow_eq_tailBacktrackElem]

variable (V) in
/-- The canonical generators `(vertex, arrow, ghostArrow)` form a **unital** Cuntz–Krieger
`V`-family in `LeavittPathAlgebra k V`. -/
theorem isUnitalCuntzKriegerFamily_universal :
    IsUnitalCuntzKriegerFamily (vertex k (V := V)) (arrow k) (ghostArrow k) := by
  let _ := Fintype.ofFinite V
  let _ : Fintype (Symmetrify V) := TauCeti.instFintypeSymmetrify V
  rw [isUnitalCuntzKriegerFamily_iff_sum]
  refine ⟨isCuntzKriegerFamily_universal k V, ?_⟩
  have hsum : (∑ u : V, TauCeti.doubledVertexIdempotent k u) =
      (1 : TauCeti.pathAlgebra k (Symmetrify V)) := by
    rw [TauCeti.PathAlgebra.one_def]
    refine Fintype.sum_equiv (Equiv.ofBijective _ TauCeti.symmetrify_of_obj_bijective) _ _
      fun u ↦ ?_
    rw [Equiv.ofBijective_apply, TauCeti.doubledVertexIdempotent_def]
  calc ∑ u : V, vertex k u
    _ = mkAlgHom k V (∑ u : V, TauCeti.doubledVertexIdempotent k u) := by
      simp only [vertex_def, map_sum]
    _ = 1 := by rw [hsum, map_one]

/-- Each vertex generator `vertex k u` is idempotent. -/
@[simp, grind =] theorem vertex_mul_self (u : V) : vertex k u * vertex k u = vertex k u :=
  (isCuntzKriegerFamily_universal k V).vertex_mul_self u

/-- Distinct vertex generators `vertex k u` and `vertex k v` are orthogonal. -/
@[simp, grind =] theorem vertex_mul_of_ne {u v : V} (h : u ≠ v) : vertex k u * vertex k v = 0 :=
  (isCuntzKriegerFamily_universal k V).vertex_mul_of_ne h

/-- Left-multiplication of `arrow k e` by its target vertex idempotent `vertex k v`. -/
@[simp, grind =] theorem vertex_mul_arrow {u v : V} (e : u ⟶ v) :
    vertex k v * arrow k e = arrow k e := (isCuntzKriegerFamily_universal k V).vertex_mul_arrow e

/-- Right-multiplication of `arrow k e` by its source vertex idempotent `vertex k u`. -/
@[simp, grind =] theorem arrow_mul_vertex {u v : V} (e : u ⟶ v) :
    arrow k e * vertex k u = arrow k e := (isCuntzKriegerFamily_universal k V).arrow_mul_vertex e

/-- Left-multiplication of `ghostArrow k e` by its source vertex idempotent `vertex k u`. -/
@[simp, grind =] theorem vertex_mul_ghostArrow {u v : V} (e : u ⟶ v) :
    vertex k u * ghostArrow k e = ghostArrow k e :=
  (isCuntzKriegerFamily_universal k V).vertex_mul_ghostArrow e

/-- Right-multiplication of `ghostArrow k e` by its target vertex idempotent `vertex k v`. -/
@[simp, grind =] theorem ghostArrow_mul_vertex {u v : V} (e : u ⟶ v) :
    ghostArrow k e * vertex k v = ghostArrow k e :=
  (isCuntzKriegerFamily_universal k V).ghostArrow_mul_vertex e

/-- First Cuntz–Krieger relation (CK1) for the universal generators: `s_e * t_e = p_v`. -/
@[simp, grind =] theorem arrow_mul_ghostArrow_self {u v : V} (e : u ⟶ v) :
    arrow k e * ghostArrow k e = vertex k v :=
  (isCuntzKriegerFamily_universal k V).arrow_mul_ghostArrow_self e

/-- Cross-orthogonality (CK1) for distinct outgoing arrows `e` and `f` from `u`. -/
theorem arrow_mul_ghostArrow_of_star_ne {u v₁ v₂ : V} (e : u ⟶ v₁) (f : u ⟶ v₂)
    (h : (⟨v₁, e⟩ : Star u) ≠ ⟨v₂, f⟩) : arrow k e * ghostArrow k f = 0 :=
  (isCuntzKriegerFamily_universal k V).arrow_mul_ghostArrow_of_star_ne e f h

/-- Second Cuntz–Krieger relation (CK2) at a regular vertex `u` via `finsum`. -/
theorem vertex_eq_finsum_star {u : V} (hu : IsRegularVertex u) :
    vertex k u = ∑ᶠ x : Star u, ghostArrow k x.2 * arrow k x.2 :=
  (isCuntzKriegerFamily_universal k V).vertex_eq_finsum_star hu

/-- Second Cuntz–Krieger relation (CK2) at a regular vertex `u` via `Finset.sum`. -/
theorem vertex_eq_sum_star {u : V} [Fintype (Star u)] (hu : IsRegularVertex u) :
    vertex k u = ∑ x : Star u, ghostArrow k x.2 * arrow k x.2 :=
  (isCuntzKriegerFamily_universal k V).vertex_eq_sum_star hu

/-- Real path evaluation of a single-edge path `e.toPath` is `arrow k e`. -/
@[simp, grind =] theorem realPath_toPath {u v : V} (e : u ⟶ v) :
    realPath k e.toPath = arrow k e := by
  rw [realPath_def, (isCuntzKriegerFamily_universal k V).ckRealPath_toPath]

/-- Ghost path evaluation of a single-edge path `e.toPath` is `ghostArrow k e`. -/
@[simp, grind =] theorem ghostPath_toPath {u v : V} (e : u ⟶ v) :
    ghostPath k e.toPath = ghostArrow k e := by
  rw [ghostPath_def, (isCuntzKriegerFamily_universal k V).ckGhostPath_toPath]

/-- Real path evaluation is contravariantly multiplicative under path composition. -/
theorem realPath_comp {u x w : V} (α₁ : Path u x) (α₂ : Path x w) :
    realPath k (α₁.comp α₂) = realPath k α₂ * realPath k α₁ := by
  simp only [realPath_def, (isCuntzKriegerFamily_universal k V).ckRealPath_comp]

/-- Ghost path evaluation is covariantly multiplicative under path composition. -/
theorem ghostPath_comp {u x w : V} (α₁ : Path u x) (α₂ : Path x w) :
    ghostPath k (α₁.comp α₂) = ghostPath k α₁ * ghostPath k α₂ := by
  simp only [ghostPath_def, (isCuntzKriegerFamily_universal k V).ckGhostPath_comp]

private theorem map_sub_eq_zero_of_eq {R A : Type*} [Ring R] [Algebra k R]
    [Semiring A] [Algebra k A] (φ : R →ₐ[k] A) {x y : R} (h : φ x = φ y) : φ (x - y) = 0 := by
  calc φ (x - y)
    _ = φ (x + (-1 : k) • y) := by rw [neg_one_smul, sub_eq_add_neg]
    _ = (1 : k) • φ y + (-1 : k) • φ y := by rw [map_add, map_smul, h, one_smul]
    _ = 0 := by rw [← add_smul, add_neg_cancel, zero_smul]

private def doubledArrowEval {A : Type*} (s t : ∀ ⦃u v : V⦄, (u ⟶ v) → A)
    {x y : Symmetrify V} (b : x ⟶ y) : A := Sum.elim (@s x y) (@t y x) b

omit [Finite V] in
private theorem doubledArrowEval_left {A : Type*} [Semiring A]
    {p : V → A} {s t : ∀ ⦃u v : V⦄, (u ⟶ v) → A} (hF : IsCuntzKriegerFamily p s t)
    {x y : Symmetrify V} (b : x ⟶ y) : p y * doubledArrowEval s t b = doubledArrowEval s t b := by
  rcases b with e | e; exacts [hF.vertex_mul_arrow e, hF.vertex_mul_ghostArrow e]

omit [Finite V] in
private theorem doubledArrowEval_right {A : Type*} [Semiring A]
    {p : V → A} {s t : ∀ ⦃u v : V⦄, (u ⟶ v) → A} (hF : IsCuntzKriegerFamily p s t)
    {x y : Symmetrify V} (b : x ⟶ y) : doubledArrowEval s t b * p x = doubledArrowEval s t b := by
  rcases b with e | e; exacts [hF.arrow_mul_vertex e, hF.ghostArrow_mul_vertex e]

private noncomputable def liftDoubledAlgHom {A : Type*} [Semiring A] [Algebra k A]
    (p : V → A) (s t : ∀ ⦃u v : V⦄, (u ⟶ v) → A) (hF : IsUnitalCuntzKriegerFamily p s t) :
    TauCeti.pathAlgebra k (Symmetrify V) →ₐ[k] A :=
  let hvFin : Fintype V := Fintype.ofFinite V
  @TauCeti.PathAlgebra.liftAlgHomOfArrows k (Symmetrify V) _ _
    (@TauCeti.instFintypeSymmetrify V hvFin) A _ _ (fun x : Symmetrify V ↦ p x)
    ⟨⟨fun x ↦ hF.1.vertex_mul_self x, fun _ _ h ↦ hF.1.vertex_mul_of_ne h⟩,
      @IsUnitalCuntzKriegerFamily.sum_vertex_eq_one V _ A _ hvFin p s t hF⟩
    (doubledArrowEval s t) (doubledArrowEval_left hF.1) (doubledArrowEval_right hF.1)

private theorem liftDoubledAlgHom_doubledVertexIdempotent {A : Type*} [Semiring A] [Algebra k A]
    (p : V → A) (s t : ∀ ⦃u v : V⦄, (u ⟶ v) → A) (hF : IsUnitalCuntzKriegerFamily p s t) (u : V) :
    liftDoubledAlgHom k p s t hF (TauCeti.doubledVertexIdempotent k u) = p u := by
  let hvFin : Fintype V := Fintype.ofFinite V
  rw [liftDoubledAlgHom, TauCeti.doubledVertexIdempotent_def]
  exact @TauCeti.PathAlgebra.liftAlgHomOfArrows_vertexIdempotent k (Symmetrify V) _ _
    (@TauCeti.instFintypeSymmetrify V hvFin) A _ _ (fun x : Symmetrify V ↦ p x) _
    (doubledArrowEval s t) (doubledArrowEval_left hF.1) (doubledArrowEval_right hF.1)
    (Symmetrify.of.obj u)

private theorem liftDoubledAlgHom_inl {A : Type*} [Semiring A] [Algebra k A]
    (p : V → A) (s t : ∀ ⦃u v : V⦄, (u ⟶ v) → A) (hF : IsUnitalCuntzKriegerFamily p s t)
    {u v : V} (e : u ⟶ v) :
    liftDoubledAlgHom k p s t hF (TauCeti.PathAlgebra.ofArrow (Symmetrify.of.map e)) = s e := by
  let hvFin : Fintype V := Fintype.ofFinite V
  rw [liftDoubledAlgHom, TauCeti.PathAlgebra.ofArrow_eq_ofPath]
  exact @TauCeti.PathAlgebra.liftAlgHomOfArrows_ofPath_toPath k (Symmetrify V) _ _
    (@TauCeti.instFintypeSymmetrify V hvFin) A _ _ (fun x : Symmetrify V ↦ p x) _
    (doubledArrowEval s t) (doubledArrowEval_left hF.1) (doubledArrowEval_right hF.1) _ _
    (Symmetrify.of.map e)

private theorem liftDoubledAlgHom_inr {A : Type*} [Semiring A] [Algebra k A]
    (p : V → A) (s t : ∀ ⦃u v : V⦄, (u ⟶ v) → A) (hF : IsUnitalCuntzKriegerFamily p s t)
    {u v : V} (e : u ⟶ v) :
    liftDoubledAlgHom k p s t hF
      (TauCeti.PathAlgebra.ofArrow (Quiver.reverse (Symmetrify.of.map e))) = t e := by
  let hvFin : Fintype V := Fintype.ofFinite V
  rw [liftDoubledAlgHom, TauCeti.PathAlgebra.ofArrow_eq_ofPath]
  exact @TauCeti.PathAlgebra.liftAlgHomOfArrows_ofPath_toPath k (Symmetrify V) _ _
    (@TauCeti.instFintypeSymmetrify V hvFin) A _ _ (fun x : Symmetrify V ↦ p x) _
    (doubledArrowEval s t) (doubledArrowEval_left hF.1) (doubledArrowEval_right hF.1) _ _
    (Quiver.reverse (Symmetrify.of.map e))

private theorem cuntzKriegerIdeal_le_ker_liftDoubledAlgHom {A : Type*} [Semiring A] [Algebra k A]
    (p : V → A) (s t : ∀ ⦃u v : V⦄, (u ⟶ v) → A) (hF : IsUnitalCuntzKriegerFamily p s t) :
    cuntzKriegerIdeal k V ≤ TwoSidedIdeal.ker (liftDoubledAlgHom k p s t hF) := by
  rw [cuntzKriegerIdeal_eq_span, TwoSidedIdeal.span_le, cuntzKriegerRelatorSet_subset_iff]
  refine ⟨fun {u v} e ↦ ?_, fun {u v₁ v₂} e f hne ↦ ?_, fun {u} hu ↦ ?_⟩
  · rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker]
    refine map_sub_eq_zero_of_eq k (liftDoubledAlgHom k p s t hF) ?_
    rw [← TauCeti.ofArrow_mul_ofArrow_reverse_eq_headBacktrackElem, map_mul,
      liftDoubledAlgHom_inl, liftDoubledAlgHom_inr, liftDoubledAlgHom_doubledVertexIdempotent,
      hF.1.arrow_mul_ghostArrow_self]
  · rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker, map_mul, liftDoubledAlgHom_inl,
      liftDoubledAlgHom_inr, hF.1.arrow_mul_ghostArrow_of_star_ne e f hne]
  · rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker]
    have _ : Finite (Star u) := (isRegularVertex_iff_nonempty_star.mp hu).2
    let _ := Fintype.ofFinite (Star u)
    rw [finsum_eq_sum_of_fintype]
    refine map_sub_eq_zero_of_eq k (liftDoubledAlgHom k p s t hF) ?_
    rw [liftDoubledAlgHom_doubledVertexIdempotent, map_sum, hF.1.vertex_eq_sum_star hu]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [← TauCeti.ofArrow_reverse_mul_ofArrow_eq_tailBacktrackElem, map_mul,
        liftDoubledAlgHom_inr, liftDoubledAlgHom_inl]

private theorem liftDoubledAlgHom_vanishes {A : Type*} [Semiring A] [Algebra k A]
    (p : V → A) (s t : ∀ ⦃u v : V⦄, (u ⟶ v) → A) (hF : IsUnitalCuntzKriegerFamily p s t) :
    ∀ a ∈ (cuntzKriegerIdeal k V).asIdeal, liftDoubledAlgHom k p s t hF a = 0 :=
  fun _ hx ↦ (TwoSidedIdeal.mem_ker (liftDoubledAlgHom k p s t hF)).mp
    (cuntzKriegerIdeal_le_ker_liftDoubledAlgHom k p s t hF (TwoSidedIdeal.mem_asIdeal.mp hx))

/-- **Universal property of `LeavittPathAlgebra k V`**: any unital Cuntz–Krieger `V`-family
`(p, s, t)` in a `k`-algebra `A` lifts to a `k`-algebra homomorphism
`LeavittPathAlgebra k V →ₐ[k] A`. -/
noncomputable def liftAlgHom {A : Type*} [Semiring A] [Algebra k A]
    (p : V → A) (s t : ∀ ⦃u v : V⦄, (u ⟶ v) → A) (hF : IsUnitalCuntzKriegerFamily p s t) :
    LeavittPathAlgebra k V →ₐ[k] A :=
  Ideal.Quotient.liftₐ (cuntzKriegerIdeal k V).asIdeal (liftDoubledAlgHom k p s t hF)
    (liftDoubledAlgHom_vanishes k p s t hF)

private theorem liftAlgHom_mkAlgHom {A : Type*} [Semiring A] [Algebra k A]
    (p : V → A) (s t : ∀ ⦃u v : V⦄, (u ⟶ v) → A) (hF : IsUnitalCuntzKriegerFamily p s t)
    (x : TauCeti.pathAlgebra k (Symmetrify V)) :
    liftAlgHom k p s t hF (mkAlgHom k V x) = liftDoubledAlgHom k p s t hF x :=
  DFunLike.congr_fun
    (Ideal.Quotient.liftₐ_comp (cuntzKriegerIdeal k V).asIdeal (liftDoubledAlgHom k p s t hF)
      (liftDoubledAlgHom_vanishes k p s t hF)) x

/-- `liftAlgHom` evaluates on a vertex idempotent `vertex k u` to `p u`. -/
@[simp, grind =] theorem liftAlgHom_vertex {A : Type*} [Semiring A] [Algebra k A]
    (p : V → A) (s t : ∀ ⦃u v : V⦄, (u ⟶ v) → A) (hF : IsUnitalCuntzKriegerFamily p s t) (u : V) :
    liftAlgHom k p s t hF (vertex k u) = p u := by
  rw [vertex_def, liftAlgHom_mkAlgHom, liftDoubledAlgHom_doubledVertexIdempotent]

/-- `liftAlgHom` evaluates on a real arrow generator `arrow k e` to `s e`. -/
@[simp, grind =] theorem liftAlgHom_arrow {A : Type*} [Semiring A] [Algebra k A]
    (p : V → A) (s t : ∀ ⦃u v : V⦄, (u ⟶ v) → A) (hF : IsUnitalCuntzKriegerFamily p s t)
    {u v : V} (e : u ⟶ v) : liftAlgHom k p s t hF (arrow k e) = s e := by
  rw [arrow_def, liftAlgHom_mkAlgHom, liftDoubledAlgHom_inl]

/-- `liftAlgHom` evaluates on a ghost arrow generator `ghostArrow k e` to `t e`. -/
@[simp, grind =] theorem liftAlgHom_ghostArrow {A : Type*} [Semiring A] [Algebra k A]
    (p : V → A) (s t : ∀ ⦃u v : V⦄, (u ⟶ v) → A) (hF : IsUnitalCuntzKriegerFamily p s t)
    {u v : V} (e : u ⟶ v) : liftAlgHom k p s t hF (ghostArrow k e) = t e := by
  rw [ghostArrow_def, liftAlgHom_mkAlgHom, liftDoubledAlgHom_inr]

/-- `liftAlgHom` sends `realPath k α` to `ckRealPath p s α`. -/
@[simp, grind =] theorem liftAlgHom_realPath {A : Type*} [Semiring A] [Algebra k A]
    (p : V → A) (s t : ∀ ⦃u v : V⦄, (u ⟶ v) → A) (hF : IsUnitalCuntzKriegerFamily p s t)
    {u w : V} (α : Path u w) : liftAlgHom k p s t hF (realPath k α) = ckRealPath p s α := by
  rw [realPath_def, map_ckRealPath]; simp only [liftAlgHom_vertex, liftAlgHom_arrow]

/-- `liftAlgHom` sends `ghostPath k α` to `ckGhostPath p t α`. -/
@[simp, grind =] theorem liftAlgHom_ghostPath {A : Type*} [Semiring A] [Algebra k A]
    (p : V → A) (s t : ∀ ⦃u v : V⦄, (u ⟶ v) → A) (hF : IsUnitalCuntzKriegerFamily p s t)
    {u w : V} (α : Path u w) : liftAlgHom k p s t hF (ghostPath k α) = ckGhostPath p t α := by
  rw [ghostPath_def, map_ckGhostPath]; simp only [liftAlgHom_vertex, liftAlgHom_ghostArrow]

variable {k} in
/-- Two `k`-algebra homomorphisms out of `LeavittPathAlgebra k V` coincide iff they agree on all
vertex idempotents, real arrows, and ghost arrows. -/
@[ext] theorem algHom_ext {A : Type*} [Semiring A] [Algebra k A]
    {φ ψ : LeavittPathAlgebra k V →ₐ[k] A}
    (hv : ∀ u : V, φ (vertex k u) = ψ (vertex k u))
    (hs : ∀ {u v : V} (e : u ⟶ v), φ (arrow k e) = ψ (arrow k e))
    (ht : ∀ {u v : V} (e : u ⟶ v), φ (ghostArrow k e) = ψ (ghostArrow k e)) : φ = ψ := by
  have hcomp : φ.comp (mkAlgHom k V) = ψ.comp (mkAlgHom k V) := by
    apply TauCeti.PathAlgebra.algHom_ext_vertexIdempotent_ofArrow k
    · intro x
      obtain ⟨u, rfl⟩ := TauCeti.symmetrify_of_obj_bijective.2 x
      simpa only [AlgHom.comp_apply, ← TauCeti.doubledVertexIdempotent_def, ← vertex_def] using hv u
    · intro x y b
      obtain ⟨u, rfl⟩ := TauCeti.symmetrify_of_obj_bijective.2 x
      obtain ⟨v, rfl⟩ := TauCeti.symmetrify_of_obj_bijective.2 y
      rcases b with e | e; exacts [hs e, ht e]
  refine AlgHom.ext fun z ↦ ?_
  obtain ⟨x, rfl⟩ := mkAlgHom_surjective k V z
  exact DFunLike.congr_fun hcomp x

variable (V) in
/-- **Universal equivalence of `LeavittPathAlgebra k V`**: `k`-algebra homomorphisms
`LeavittPathAlgebra k V →ₐ[k] A` correspond bijectively to unital Cuntz–Krieger `V`-families in
`A`. -/
noncomputable def algHomEquiv (A : Type w') [Semiring A] [Algebra k A] :
    (LeavittPathAlgebra k V →ₐ[k] A) ≃
      {F : (V → A) × (∀ ⦃u v : V⦄, (u ⟶ v) → A) × (∀ ⦃u v : V⦄, (u ⟶ v) → A) //
        IsUnitalCuntzKriegerFamily F.1 F.2.1 F.2.2} where
  toFun φ := ⟨(fun u ↦ φ (vertex k u), fun _ _ e ↦ φ (arrow k e), fun _ _ e ↦ φ (ghostArrow k e)),
    (isUnitalCuntzKriegerFamily_universal k V).map φ⟩
  invFun F := liftAlgHom k F.val.1 F.val.2.1 F.val.2.2 F.property
  left_inv φ := algHom_ext
    (fun u ↦ liftAlgHom_vertex k _ _ _ ((isUnitalCuntzKriegerFamily_universal k V).map φ) u)
    (fun e ↦ liftAlgHom_arrow k _ _ _ ((isUnitalCuntzKriegerFamily_universal k V).map φ) e)
    (fun e ↦ liftAlgHom_ghostArrow k _ _ _ ((isUnitalCuntzKriegerFamily_universal k V).map φ) e)
  right_inv F := Subtype.ext <| Prod.ext (funext fun u ↦ liftAlgHom_vertex k _ _ _ F.property u) <|
    Prod.ext (funext fun _ ↦ funext fun _ ↦ funext fun e ↦ liftAlgHom_arrow k _ _ _ F.property e)
      (funext fun _ ↦ funext fun _ ↦ funext fun e ↦ liftAlgHom_ghostArrow k _ _ _ F.property e)

/-- Underlying triple of generators assigned by `algHomEquiv` to a `k`-algebra homomorphism `φ`. -/
@[simp, grind =] theorem algHomEquiv_apply_coe {A : Type w'} [Semiring A] [Algebra k A]
    (φ : LeavittPathAlgebra k V →ₐ[k] A) :
    ((algHomEquiv k V A φ) :
      (V → A) × (∀ ⦃u v : V⦄, (u ⟶ v) → A) × (∀ ⦃u v : V⦄, (u ⟶ v) → A)) =
      (fun u ↦ φ (vertex k u), fun _ _ e ↦ φ (arrow k e), fun _ _ e ↦ φ (ghostArrow k e)) := by rfl

/-- Evaluation of `(algHomEquiv k V A).symm` as `liftAlgHom`. -/
@[simp, grind =] theorem algHomEquiv_symm_apply {A : Type w'} [Semiring A] [Algebra k A]
    (F : {F : (V → A) × (∀ ⦃u v : V⦄, (u ⟶ v) → A) × (∀ ⦃u v : V⦄, (u ⟶ v) → A) //
      IsUnitalCuntzKriegerFamily F.1 F.2.1 F.2.2}) :
    (algHomEquiv k V A).symm F = liftAlgHom k F.val.1 F.val.2.1 F.val.2.2 F.property := by rfl

variable {k} (V) in
/-- Functorial ring homomorphism `LeavittPathAlgebra k V →+* LeavittPathAlgebra k' V` induced by
scalar base change along `η : k →+* k'`. -/
noncomputable def mapRingHom {k' : Type w'} [CommRing k'] (η : k →+* k') :
    LeavittPathAlgebra k V →+* LeavittPathAlgebra k' V :=
  let _ : Algebra k (LeavittPathAlgebra k' V) := Algebra.compHom (LeavittPathAlgebra k' V) η
  (liftAlgHom k (vertex k' (V := V)) (arrow k') (ghostArrow k')
    (isUnitalCuntzKriegerFamily_universal k' V)).toRingHom

/-- Scalar base change `mapRingHom` preserves every vertex idempotent `vertex k u`. -/
@[simp, grind =] theorem mapRingHom_vertex {k' : Type w'} [CommRing k'] (η : k →+* k') (u : V) :
    mapRingHom V η (vertex k u) = vertex k' u := by
  let _ : Algebra k (LeavittPathAlgebra k' V) := Algebra.compHom (LeavittPathAlgebra k' V) η
  exact liftAlgHom_vertex k _ _ _ (isUnitalCuntzKriegerFamily_universal k' V) u

/-- Scalar base change `mapRingHom` preserves every real arrow generator `arrow k e`. -/
@[simp, grind =] theorem mapRingHom_arrow {k' : Type w'} [CommRing k'] (η : k →+* k')
    {u v : V} (e : u ⟶ v) : mapRingHom V η (arrow k e) = arrow k' e := by
  let _ : Algebra k (LeavittPathAlgebra k' V) := Algebra.compHom (LeavittPathAlgebra k' V) η
  exact liftAlgHom_arrow k _ _ _ (isUnitalCuntzKriegerFamily_universal k' V) e

/-- Scalar base change `mapRingHom` preserves every ghost arrow generator `ghostArrow k e`. -/
@[simp, grind =] theorem mapRingHom_ghostArrow {k' : Type w'} [CommRing k'] (η : k →+* k')
    {u v : V} (e : u ⟶ v) : mapRingHom V η (ghostArrow k e) = ghostArrow k' e := by
  let _ : Algebra k (LeavittPathAlgebra k' V) := Algebra.compHom (LeavittPathAlgebra k' V) η
  exact liftAlgHom_ghostArrow k _ _ _ (isUnitalCuntzKriegerFamily_universal k' V) e

/-- Scalar base change `mapRingHom` commutes with `algebraMap` along `η`. -/
@[simp, grind =] theorem mapRingHom_algebraMap {k' : Type w'} [CommRing k'] (η : k →+* k') (r : k) :
    mapRingHom V η (algebraMap k (LeavittPathAlgebra k V) r) =
      algebraMap k' (LeavittPathAlgebra k' V) (η r) := by
  let _ : Algebra k (LeavittPathAlgebra k' V) := Algebra.compHom (LeavittPathAlgebra k' V) η
  exact AlgHom.commutes
    (liftAlgHom k (vertex k' (V := V)) (arrow k') (ghostArrow k')
      (isUnitalCuntzKriegerFamily_universal k' V)) r

private noncomputable def revAlgHom :
    LeavittPathAlgebra k V →ₐ[k] (LeavittPathAlgebra k V)ᵐᵒᵖ :=
  liftAlgHom k (fun u ↦ MulOpposite.op (vertex k u))
    (fun _ _ e ↦ MulOpposite.op (ghostArrow k e)) (fun _ _ e ↦ MulOpposite.op (arrow k e))
    (isUnitalCuntzKriegerFamily_universal k V).mulOpposite

private noncomputable def involLinearMap : LeavittPathAlgebra k V →ₗ[k] LeavittPathAlgebra k V :=
  (MulOpposite.opLinearEquiv k).symm.toLinearMap.comp (revAlgHom k (V := V)).toLinearMap

private theorem involLinearMap_apply (x : LeavittPathAlgebra k V) :
    involLinearMap k x = (revAlgHom k x).unop := rfl

private theorem involLinearMap_one : involLinearMap k (1 : LeavittPathAlgebra k V) = 1 :=
  congrArg MulOpposite.unop (map_one (revAlgHom k (V := V)))

private theorem involLinearMap_mul (x y : LeavittPathAlgebra k V) :
    involLinearMap k (x * y) = involLinearMap k y * involLinearMap k x :=
  congrArg MulOpposite.unop (map_mul (revAlgHom k (V := V)) x y)

private theorem involLinearMap_involLinearMap (x : LeavittPathAlgebra k V) :
    involLinearMap k (involLinearMap k x) = x := by
  let sqHom : LeavittPathAlgebra k V →ₐ[k] LeavittPathAlgebra k V :=
    AlgHom.ofLinearMap ((involLinearMap k).comp (involLinearMap k))
      (by simp only [LinearMap.comp_apply, involLinearMap_one])
      (fun a b ↦ by simp only [LinearMap.comp_apply, involLinearMap_mul])
  have hsq : sqHom = AlgHom.id k (LeavittPathAlgebra k V) :=
    algHom_ext
      (fun u ↦ by
        change involLinearMap k (involLinearMap k (vertex k u)) = vertex k u
        simp only [involLinearMap_apply, revAlgHom, liftAlgHom_vertex, MulOpposite.unop_op])
      (fun e ↦ by
        change involLinearMap k (involLinearMap k (arrow k e)) = arrow k e
        simp only [involLinearMap_apply, revAlgHom, liftAlgHom_arrow, liftAlgHom_ghostArrow,
          MulOpposite.unop_op])
      (fun e ↦ by
        change involLinearMap k (involLinearMap k (ghostArrow k e)) = ghostArrow k e
        simp only [involLinearMap_apply, revAlgHom, liftAlgHom_arrow, liftAlgHom_ghostArrow,
          MulOpposite.unop_op])
  exact DFunLike.congr_fun hsq x

variable (V) in
/-- The **canonical `k`-linear involution** `x ↦ x*` on `LeavittPathAlgebra k V`, an involutive
ring anti-automorphism fixing `vertex k u` and exchanging `arrow k e ↔ ghostArrow k e`. -/
noncomputable def invol : LeavittPathAlgebra k V ≃ₗ[k] LeavittPathAlgebra k V :=
  LinearEquiv.ofLinearMap (involLinearMap k) (involLinearMap k)
    (LinearMap.ext (involLinearMap_involLinearMap k))
    (LinearMap.ext (involLinearMap_involLinearMap k))

private theorem invol_apply_eq_involLinearMap (x : LeavittPathAlgebra k V) :
    invol k V x = involLinearMap k x := rfl

/-- The canonical involution `invol` is its own inverse. -/
@[simp, grind =] theorem invol_symm : (invol k V).symm = invol k V := by ext x; rfl

/-- Applying the canonical involution `invol` twice yields the identity. -/
@[simp, grind =] theorem invol_invol (x : LeavittPathAlgebra k V) :
    invol k V (invol k V x) = x := involLinearMap_involLinearMap k x

/-- The canonical involution `invol` fixes `1`. -/
@[simp, grind =] theorem invol_one : invol k V (1 : LeavittPathAlgebra k V) = 1 :=
  involLinearMap_one k

/-- The canonical involution `invol` reverses products: `(x * y)* = y* * x*`. -/
@[simp, grind =] theorem invol_mul (x y : LeavittPathAlgebra k V) :
    invol k V (x * y) = invol k V y * invol k V x := involLinearMap_mul k x y

/-- The canonical involution `invol` fixes every vertex idempotent `vertex k u`. -/
@[simp, grind =] theorem invol_vertex (u : V) : invol k V (vertex k u) = vertex k u := by
  rw [invol_apply_eq_involLinearMap, involLinearMap_apply, revAlgHom, liftAlgHom_vertex,
    MulOpposite.unop_op]

/-- The canonical involution `invol` maps `arrow k e` to `ghostArrow k e`. -/
@[simp, grind =] theorem invol_arrow {u v : V} (e : u ⟶ v) :
    invol k V (arrow k e) = ghostArrow k e := by
  rw [invol_apply_eq_involLinearMap, involLinearMap_apply, revAlgHom, liftAlgHom_arrow,
    MulOpposite.unop_op]

/-- The canonical involution `invol` maps `ghostArrow k e` to `arrow k e`. -/
@[simp, grind =] theorem invol_ghostArrow {u v : V} (e : u ⟶ v) :
    invol k V (ghostArrow k e) = arrow k e := by
  rw [invol_apply_eq_involLinearMap, involLinearMap_apply, revAlgHom, liftAlgHom_ghostArrow,
    MulOpposite.unop_op]

/-- The canonical involution `invol` maps `realPath k α` to `ghostPath k α`. -/
@[simp, grind =] theorem invol_realPath {u w : V} (α : Path u w) :
    invol k V (realPath k α) = ghostPath k α := by
  induction α with
  | nil => rw [realPath_nil, ghostPath_nil, invol_vertex]
  | cons α' e ih => rw [realPath_cons, invol_mul, invol_arrow, ih, ghostPath_cons]

/-- The canonical involution `invol` maps `ghostPath k α` to `realPath k α`. -/
@[simp, grind =] theorem invol_ghostPath {u w : V} (α : Path u w) :
    invol k V (ghostPath k α) = realPath k α := by rw [← invol_realPath, invol_invol]

/-- The canonical involution exchanges common-head normal-form factors:
`(τ(β) * σ(α))* = τ(α) * σ(β)`. -/
theorem invol_ghostPath_mul_realPath {u v w : V} (α : Path u w) (β : Path v w) :
    invol k V (ghostPath k β * realPath k α) = ghostPath k α * realPath k β := by
  rw [invol_mul, invol_realPath, invol_ghostPath]

variable (V) in
/-- **Canonical opposite `k`-algebra isomorphism** `LeavittPathAlgebra k V ≃ₐ[k]
(LeavittPathAlgebra k V)ᵐᵒᵖ` fixing `vertex k u` and exchanging `arrow k e ↔ ghostArrow k e`. -/
noncomputable def opAlgEquiv : LeavittPathAlgebra k V ≃ₐ[k] (LeavittPathAlgebra k V)ᵐᵒᵖ :=
  AlgEquiv.ofAlgHom (revAlgHom k (V := V))
    (AlgHom.ofLinearMap
      ((invol k V).toLinearMap.comp (MulOpposite.opLinearEquiv k).symm.toLinearMap)
      (invol_one k) (fun a b ↦ invol_mul k b.unop a.unop))
    (AlgHom.ext fun y ↦ MulOpposite.unop_injective (by
      change (revAlgHom k (invol k V y.unop)).unop = y.unop
      rw [← involLinearMap_apply, ← invol_apply_eq_involLinearMap, invol_invol]))
    (algHom_ext
      (fun u ↦ by
        change invol k V (revAlgHom k (vertex k u)).unop = vertex k u
        rw [revAlgHom, liftAlgHom_vertex, MulOpposite.unop_op, invol_vertex])
      (fun e ↦ by
        change invol k V (revAlgHom k (arrow k e)).unop = arrow k e
        rw [revAlgHom, liftAlgHom_arrow, MulOpposite.unop_op, invol_ghostArrow])
      (fun e ↦ by
        change invol k V (revAlgHom k (ghostArrow k e)).unop = ghostArrow k e
        rw [revAlgHom, liftAlgHom_ghostArrow, MulOpposite.unop_op, invol_arrow]))

/-- Evaluation of `opAlgEquiv` in terms of the canonical involution `invol`. -/
@[simp, grind =] theorem opAlgEquiv_apply (x : LeavittPathAlgebra k V) :
    opAlgEquiv k V x = MulOpposite.op (invol k V x) := by
  change revAlgHom k x = MulOpposite.op (invol k V x)
  rw [invol_apply_eq_involLinearMap, involLinearMap_apply, MulOpposite.op_unop]

/-- Evaluation of `(opAlgEquiv k V).symm` in terms of the canonical involution `invol`. -/
@[simp, grind =] theorem opAlgEquiv_symm_apply (y : (LeavittPathAlgebra k V)ᵐᵒᵖ) :
    (opAlgEquiv k V).symm y = invol k V y.unop := by rfl
end UniversalAndInvolution
/-! ### 2. Normal-form monomial spanning -/
section NormalForm
variable (k : Type w) [CommRing k] {V : Type u} [Quiver.{v} V] [Finite V]
/-- The **normal-form monomial** `τ(β) * σ(α)` in `LeavittPathAlgebra k V` attached to a
common-head pair of directed paths `α : Path u w` and `β : Path v w`. -/
noncomputable def normalFormMonomial {u v w : V} (α : Path u w) (β : Path v w) :
    LeavittPathAlgebra k V := ghostPath k β * realPath k α

/-- Definitional unfolding of `normalFormMonomial`. -/
theorem normalFormMonomial_def {u v w : V} (α : Path u w) (β : Path v w) :
    normalFormMonomial k α β = ghostPath k β * realPath k α := by rfl

/-- The canonical involution swaps the two path arguments of `normalFormMonomial`. -/
@[simp, grind =] theorem invol_normalFormMonomial {u v w : V} (α : Path u w) (β : Path v w) :
    invol k V (normalFormMonomial k α β) = normalFormMonomial k β α := by
  rw [normalFormMonomial_def, normalFormMonomial_def, invol_ghostPath_mul_realPath]

variable (V) in
/-- Set `𝒩_{k, V}` of all common-head normal-form monomials `τ(β) * σ(α)` in
`LeavittPathAlgebra k V`. -/
def normalFormSet : Set (LeavittPathAlgebra k V) :=
  {x | ∃ (u v w : V) (α : Path u w) (β : Path v w), x = normalFormMonomial k α β}

variable (V) in
/-- Definitional unfolding of `normalFormSet`. -/
theorem normalFormSet_def : normalFormSet k V =
    {x | ∃ (u v w : V) (α : Path u w) (β : Path v w), x = normalFormMonomial k α β} := by rfl

/-- Membership characterization for `normalFormSet`. -/
@[simp, grind =] theorem mem_normalFormSet_iff {x : LeavittPathAlgebra k V} :
    x ∈ normalFormSet k V ↔
      ∃ (u v w : V) (α : Path u w) (β : Path v w), x = normalFormMonomial k α β := by rfl

/-- Every vertex idempotent `vertex k u` belongs to `normalFormSet k V`. -/
theorem vertex_mem_normalFormSet (u : V) : vertex k u ∈ normalFormSet k V :=
  (mem_normalFormSet_iff k).mpr ⟨u, u, u, .nil, .nil, by
    rw [normalFormMonomial_def, ghostPath_nil, realPath_nil, vertex_mul_self]⟩

/-- Every real arrow generator `arrow k e` belongs to `normalFormSet k V`. -/
theorem arrow_mem_normalFormSet {u v : V} (e : u ⟶ v) : arrow k e ∈ normalFormSet k V :=
  (mem_normalFormSet_iff k).mpr ⟨u, v, v, e.toPath, .nil, by
    rw [normalFormMonomial_def, ghostPath_nil, realPath_toPath, vertex_mul_arrow]⟩

/-- Every ghost arrow generator `ghostArrow k e` belongs to `normalFormSet k V`. -/
theorem ghostArrow_mem_normalFormSet {u v : V} (e : u ⟶ v) : ghostArrow k e ∈ normalFormSet k V :=
  (mem_normalFormSet_iff k).mpr ⟨v, u, v, .nil, e.toPath, by
    rw [normalFormMonomial_def, ghostPath_toPath, realPath_nil, ghostArrow_mul_vertex]⟩

/-- Every product of two normal-form monomials either vanishes or belongs to `normalFormSet k V`. -/
theorem normalFormMonomial_mul_eq_zero_or_mem {u₁ v₁ w₁ u₂ v₂ w₂ : V}
    (α₁ : Path u₁ w₁) (β₁ : Path v₁ w₁) (α₂ : Path u₂ w₂) (β₂ : Path v₂ w₂) :
    normalFormMonomial k α₁ β₁ * normalFormMonomial k α₂ β₂ = 0 ∨
      normalFormMonomial k α₁ β₁ * normalFormMonomial k α₂ β₂ ∈ normalFormSet k V := by
  have hU := isCuntzKriegerFamily_universal k V
  have hassoc : normalFormMonomial k α₁ β₁ * normalFormMonomial k α₂ β₂ =
      ghostPath k β₁ * (realPath k α₁ * ghostPath k β₂) * realPath k α₂ := by
    simp only [normalFormMonomial_def, mul_assoc]
  classical
  by_cases huv : u₁ = v₂
  · subst huv
    by_cases h1 : TauCeti.Quiver.TotalPath.IsPrefix ⟨u₁, w₂, β₂⟩ ⟨u₁, w₁, α₁⟩
    · obtain ⟨γ, rfl⟩ := totalPath_isPrefix_mk_iff.mp h1
      refine Or.inr ((mem_normalFormSet_iff k).mpr ⟨u₂, v₁, w₁, α₂.comp γ, β₁, ?_⟩)
      have hmid : realPath k (β₂.comp γ) * ghostPath k β₂ = realPath k γ := by
        rw [realPath_def, ghostPath_def, hU.ckRealPath_comp_mul_ckGhostPath, ← realPath_def]
      rw [hassoc, hmid, mul_assoc, ← realPath_comp, ← normalFormMonomial_def]
    · by_cases h2 : TauCeti.Quiver.TotalPath.IsPrefix ⟨u₁, w₁, α₁⟩ ⟨u₁, w₂, β₂⟩
      · obtain ⟨δ, rfl⟩ := totalPath_isPrefix_mk_iff.mp h2
        refine Or.inr ((mem_normalFormSet_iff k).mpr ⟨u₂, v₁, w₂, α₂, β₁.comp δ, ?_⟩)
        have hmid : realPath k α₁ * ghostPath k (α₁.comp δ) = ghostPath k δ := by
          rw [realPath_def, ghostPath_def, hU.ckRealPath_mul_ckGhostPath_comp, ← ghostPath_def]
        rw [hassoc, hmid, ← ghostPath_comp, ← normalFormMonomial_def]
      · refine Or.inl ?_
        have hmid : realPath k α₁ * ghostPath k β₂ = 0 := by
          rw [realPath_def, ghostPath_def,
            hU.ckRealPath_mul_ckGhostPath_eq_zero_of_not_isPrefix α₁ β₂ h2 h1]
        rw [hassoc, hmid, mul_zero, zero_mul]
  · refine Or.inl ?_
    have hmid : realPath k α₁ * ghostPath k β₂ = 0 := by
      rw [realPath_def, ghostPath_def, hU.ckRealPath_mul_ckGhostPath_of_source_ne α₁ β₂ huv]
    rw [hassoc, hmid, mul_zero, zero_mul]

variable (V) in
/-- **Normal-form monomial spanning**: `LeavittPathAlgebra k V` is spanned over `k` by its
common-head normal-form monomials `τ(β) * σ(α)`. -/
theorem span_normalFormSet_eq_top : Submodule.span k (normalFormSet k V) = ⊤ := by
  set S := Submodule.span k (normalFormSet k V)
  have h1 : (1 : LeavittPathAlgebra k V) ∈ S := by
    let _ := Fintype.ofFinite V
    rw [← (isUnitalCuntzKriegerFamily_universal k V).sum_vertex_eq_one]
    exact S.sum_mem fun u _ ↦ Submodule.subset_span (vertex_mem_normalFormSet k u)
  have hmul : ∀ {x y : LeavittPathAlgebra k V}, x ∈ S → y ∈ S → x * y ∈ S := by
    intro x y hx hy
    induction hx using Submodule.span_induction with
    | mem a ha =>
      induction hy using Submodule.span_induction with
      | mem b hb =>
        obtain ⟨u₁, v₁, w₁, α₁, β₁, rfl⟩ := (mem_normalFormSet_iff k).mp ha
        obtain ⟨u₂, v₂, w₂, α₂, β₂, rfl⟩ := (mem_normalFormSet_iff k).mp hb
        rcases normalFormMonomial_mul_eq_zero_or_mem k α₁ β₁ α₂ β₂ with h0 | hmem
        exacts [h0 ▸ S.zero_mem, Submodule.subset_span hmem]
      | zero => rw [mul_zero]; exact S.zero_mem
      | add _ _ _ _ ih₁ ih₂ => rw [mul_add]; exact S.add_mem ih₁ ih₂
      | smul r _ _ ih => rw [mul_smul_comm]; exact S.smul_mem r ih
    | zero => rw [zero_mul]; exact S.zero_mem
    | add _ _ _ _ ih₁ ih₂ => rw [add_mul]; exact S.add_mem ih₁ ih₂
    | smul r _ _ ih => rw [smul_mul_assoc]; exact S.smul_mem r ih
  let A₀ : Subalgebra k (LeavittPathAlgebra k V) :=
    { S with
      one_mem' := h1
      mul_mem' := hmul
      algebraMap_mem' := fun r ↦ by
        change algebraMap k (LeavittPathAlgebra k V) r ∈ S
        rw [Algebra.algebraMap_eq_smul_one]
        exact S.smul_mem r h1 }
  have htop_pre : A₀.comap (mkAlgHom k V) = ⊤ := by
    rw [eq_top_iff, ← TauCeti.PathAlgebra.adjoin_vertexIdempotents_union_arrows,
      Algebra.adjoin_le_iff]
    rintro _ (⟨x, rfl⟩ | ⟨⟨x, y, b⟩, rfl⟩)
    · obtain ⟨u, rfl⟩ := TauCeti.symmetrify_of_obj_bijective.2 x
      change mkAlgHom k V (TauCeti.PathAlgebra.vertexIdempotent k (Symmetrify.of.obj u)) ∈ S
      rw [← TauCeti.doubledVertexIdempotent_def, ← vertex_def]
      exact Submodule.subset_span (vertex_mem_normalFormSet k u)
    · obtain ⟨u, rfl⟩ := TauCeti.symmetrify_of_obj_bijective.2 x
      obtain ⟨v, rfl⟩ := TauCeti.symmetrify_of_obj_bijective.2 y
      rcases b with e | e
      exacts [Submodule.subset_span (arrow_mem_normalFormSet k e),
        Submodule.subset_span (ghostArrow_mem_normalFormSet k e)]
  rw [eq_top_iff]; intro z _
  obtain ⟨x, rfl⟩ := mkAlgHom_surjective k V z
  exact show x ∈ A₀.comap (mkAlgHom k V) by rw [htop_pre]; trivial
end NormalForm
/-! ### 3. Edgeless and oriented-`A₂` classical models -/
section EdgelessModel
variable (k : Type w) [CommRing k] (V : Type u) [Quiver.{v} V] [Finite V]
  [∀ u v : V, IsEmpty (u ⟶ v)]
private noncomputable def edgelessInd (u : V) : V → k := by classical exact Pi.single u 1

private theorem isUnitalCuntzKriegerFamily_edgelessInd :
    IsUnitalCuntzKriegerFamily (edgelessInd k V)
      (fun _ _ e ↦ isEmptyElim e) (fun _ _ e ↦ isEmptyElim e) := by
  classical
  let _ := Fintype.ofFinite V
  rw [isUnitalCuntzKriegerFamily_iff_sum]
  refine ⟨⟨fun u ↦ ?_, fun {u v} h ↦ ?_, fun e ↦ isEmptyElim e, fun e ↦ isEmptyElim e,
    fun e ↦ isEmptyElim e, fun u hu ↦ ?_⟩, ?_⟩
  · ext w; simp only [edgelessInd, Pi.mul_apply, Pi.single_apply]; split_ifs <;> simp
  · ext w; simp only [edgelessInd, Pi.mul_apply, Pi.zero_apply, Pi.single_apply]
    by_cases hwu : w = u
    · subst hwu; simp [h]
    · simp [hwu]
  · obtain ⟨⟨_, e⟩⟩ := (isRegularVertex_iff_nonempty_star.mp hu).1; exact isEmptyElim e
  · ext w
    simp only [Finset.sum_apply, edgelessInd, Pi.single_apply, Pi.one_apply]
    rw [Finset.sum_eq_single w]
    · simp
    · intro u _ huw; simp [huw.symm]
    · intro hw; exact absurd (Finset.mem_univ w) hw

/-- **Edgeless Leavitt path algebra model**: if `V` has no arrows, then
`LeavittPathAlgebra k V ≃ₐ[k] (V → k)` via `vertex k u ↦ 1_{u}`. -/
noncomputable def edgelessAlgEquiv : LeavittPathAlgebra k V ≃ₐ[k] (V → k) :=
  let _ := Fintype.ofFinite V
  AlgEquiv.ofAlgHom
    (liftAlgHom k (edgelessInd k V) (fun _ _ e ↦ isEmptyElim e)
      (fun _ _ e ↦ isEmptyElim e) (isUnitalCuntzKriegerFamily_edgelessInd k V))
    { toFun := fun g ↦ ∑ u : V, g u • vertex k u
      map_one' := by
        simpa only [Pi.one_apply, one_smul] using
          (isUnitalCuntzKriegerFamily_universal k V).sum_vertex_eq_one
      map_mul' := fun g₁ g₂ ↦ by
        classical
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_eq_single u]
        · rw [Pi.mul_apply, smul_mul_smul_comm, vertex_mul_self, mul_smul]
        · intro v _ hvu; rw [smul_mul_smul_comm, vertex_mul_of_ne k hvu.symm, smul_zero]
        · intro hu; exact absurd (Finset.mem_univ u) hu
      map_zero' := by simp
      map_add' := fun g₁ g₂ ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      commutes' := fun r ↦ by
        calc (∑ u : V, (algebraMap k (V → k) r) u • vertex k u)
          _ = ∑ u : V, r • vertex k u := Finset.sum_congr rfl fun _ _ ↦ rfl
          _ = r • ∑ u : V, vertex k u := Finset.smul_sum.symm
          _ = algebraMap k (LeavittPathAlgebra k V) r := by
            rw [(isUnitalCuntzKriegerFamily_universal k V).sum_vertex_eq_one,
              Algebra.algebraMap_eq_smul_one] }
    (AlgHom.ext fun g ↦ funext fun w ↦ by
      classical
      simp only [AlgHom.comp_apply, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
        OneHom.coe_mk, map_sum, map_smul, liftAlgHom_vertex, Finset.sum_apply, Pi.smul_apply,
        edgelessInd, Pi.single_apply, smul_eq_mul, AlgHom.id_apply]
      rw [Finset.sum_eq_single w]
      · simp
      · intro u _ huw; simp [huw.symm]
      · intro hw; exact absurd (Finset.mem_univ w) hw)
    (algHom_ext
      (fun u ↦ by
        classical
        simp only [AlgHom.comp_apply, liftAlgHom_vertex, AlgHom.coe_mk, RingHom.coe_mk,
          MonoidHom.coe_mk, OneHom.coe_mk, edgelessInd, Pi.single_apply, AlgHom.id_apply]
        rw [Finset.sum_eq_single u]
        · simp
        · intro v _ hvu; simp [hvu]
        · intro hu; exact absurd (Finset.mem_univ u) hu)
      (fun e ↦ isEmptyElim e) (fun e ↦ isEmptyElim e))

/-- The edgeless equivalence evaluates `vertex k u` to `1` at `u`. -/
@[simp, grind =] theorem edgelessAlgEquiv_vertex_self (u : V) :
    edgelessAlgEquiv k V (vertex k u) u = 1 := by
  classical
  change liftAlgHom k (edgelessInd k V) (fun _ _ e ↦ isEmptyElim e)
    (fun _ _ e ↦ isEmptyElim e) (isUnitalCuntzKriegerFamily_edgelessInd k V) (vertex k u) u = 1
  simp only [liftAlgHom_vertex, edgelessInd, Pi.single_eq_same]

/-- The edgeless equivalence evaluates `vertex k u` to `0` at any vertex `w ≠ u`. -/
@[simp, grind =] theorem edgelessAlgEquiv_vertex_of_ne {u w : V} (h : w ≠ u) :
    edgelessAlgEquiv k V (vertex k u) w = 0 := by
  classical
  change liftAlgHom k (edgelessInd k V) (fun _ _ e ↦ isEmptyElim e)
    (fun _ _ e ↦ isEmptyElim e) (isUnitalCuntzKriegerFamily_edgelessInd k V) (vertex k u) w = 0
  simp only [liftAlgHom_vertex, edgelessInd, Pi.single_eq_of_ne h]
end EdgelessModel
section OrientedA2Model
variable (k : Type w) [CommRing k]
private noncomputable def a2FromMatrixLinearMap :
    Matrix (Fin 2) (Fin 2) k →ₗ[k] LeavittPathAlgebra k OrientedA2 where
  toFun M := M 0 0 • vertex k OrientedA2.v₀ + M 0 1 • ghostArrow k OrientedA2.edge +
    M 1 0 • arrow k OrientedA2.edge + M 1 1 • vertex k OrientedA2.v₁
  map_add' M N := by simp only [Matrix.add_apply, add_smul]; abel
  map_smul' r M := by
    simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, smul_add]

private theorem a2_vertex_v₀_eq_ghostArrow_mul_arrow :
    vertex k OrientedA2.v₀ = ghostArrow k OrientedA2.edge * arrow k OrientedA2.edge := by
  rw [vertex_eq_sum_star k OrientedA2.isRegularVertex_v₀, Finset.univ_unique, Finset.sum_singleton]
  rfl

/-- **Oriented-`A₂` matrix model**: `LeavittPathAlgebra k OrientedA2 ≃ₐ[k] Matrix (Fin 2) (Fin 2) k`
sending `vertex k v₀ ↦ E_{0,0}`, `ghostArrow k edge ↦ E_{0,1}`, `arrow k edge ↦ E_{1,0}`, and
`vertex k v₁ ↦ E_{1,1}`. -/
noncomputable def orientedA2AlgEquiv :
    LeavittPathAlgebra k OrientedA2 ≃ₐ[k] Matrix (Fin 2) (Fin 2) k :=
  let Φ := liftAlgHom k (OrientedA2.matVertex k) (OrientedA2.matArrow k)
    (OrientedA2.matGhostArrow k) (OrientedA2.isUnitalCuntzKriegerFamily_mat k)
  AlgEquiv.ofLinearEquiv
    (LinearEquiv.ofLinearMap Φ.toLinearMap (a2FromMatrixLinearMap k)
      (LinearMap.ext fun M ↦ by
        ext i j
        simp only [LinearMap.comp_apply, a2FromMatrixLinearMap, LinearMap.coe_mk, AddHom.coe_mk,
          AlgHom.toLinearMap_apply, map_add, map_smul, Φ, liftAlgHom_vertex, liftAlgHom_ghostArrow,
          liftAlgHom_arrow, LinearMap.id_apply, OrientedA2.matVertex_v₀, OrientedA2.matVertex_v₁,
          OrientedA2.matGhostArrow_apply, OrientedA2.matArrow_apply]
        fin_cases i <;> fin_cases j <;> simp)
      (by
        have hspan : Submodule.span k (normalFormSet k OrientedA2) ≤
            LinearMap.eqLocus ((a2FromMatrixLinearMap k).comp Φ.toLinearMap) LinearMap.id := by
          rw [Submodule.span_le]
          rintro z hz
          obtain ⟨u, v, w, α, β, rfl⟩ := (mem_normalFormSet_iff k).mp hz
          change a2FromMatrixLinearMap k (Φ (normalFormMonomial k α β)) = normalFormMonomial k α β
          have checkGen : ∀ z ∈ ({vertex k OrientedA2.v₀, ghostArrow k OrientedA2.edge,
              arrow k OrientedA2.edge, vertex k OrientedA2.v₁} :
                Set (LeavittPathAlgebra k OrientedA2)),
              a2FromMatrixLinearMap k (Φ z) = z := by
            rintro z (rfl | rfl | rfl | rfl) <;> simp [Φ, a2FromMatrixLinearMap]
          refine checkGen _ ?_
          rw [normalFormMonomial_def]
          cases α with
          | nil =>
            cases β with
            | nil =>
              rw [ghostPath_nil, realPath_nil, vertex_mul_self]
              fin_cases u; exacts [Or.inl rfl, Or.inr (Or.inr (Or.inr rfl))]
            | cons β' f =>
              cases f; cases β' with
              | nil =>
                rw [ghostPath_cons, ghostPath_nil, realPath_nil, vertex_mul_ghostArrow,
                  ghostArrow_mul_vertex]
                exact Or.inr (Or.inl rfl)
              | cons _ g => cases g
          | cons α' e =>
            cases e; cases α' with
            | nil =>
              cases β with
              | nil =>
                rw [ghostPath_nil, realPath_cons, realPath_nil, arrow_mul_vertex, vertex_mul_arrow]
                exact Or.inr (Or.inr (Or.inl rfl))
              | cons β' f =>
                cases f; cases β' with
                | nil =>
                  rw [ghostPath_cons, ghostPath_nil, realPath_cons, realPath_nil,
                    vertex_mul_ghostArrow, arrow_mul_vertex]
                  exact Or.inl (a2_vertex_v₀_eq_ghostArrow_mul_arrow k).symm
                | cons _ g => cases g
            | cons _ g => cases g
        rw [span_normalFormSet_eq_top] at hspan
        exact LinearMap.ext fun z ↦ hspan trivial))
    (map_mul Φ)

/-- The oriented-`A₂` equivalence sends `vertex k v₀` to the matrix unit `E_{0,0}`. -/
@[simp, grind =] theorem orientedA2AlgEquiv_vertex_v₀ :
    orientedA2AlgEquiv k (vertex k OrientedA2.v₀) = Matrix.single 0 0 1 :=
  (liftAlgHom_vertex k (OrientedA2.matVertex k) (OrientedA2.matArrow k)
    (OrientedA2.matGhostArrow k) (OrientedA2.isUnitalCuntzKriegerFamily_mat k)
    OrientedA2.v₀).trans (OrientedA2.matVertex_v₀ k)

/-- The oriented-`A₂` equivalence sends `vertex k v₁` to the matrix unit `E_{1,1}`. -/
@[simp, grind =] theorem orientedA2AlgEquiv_vertex_v₁ :
    orientedA2AlgEquiv k (vertex k OrientedA2.v₁) = Matrix.single 1 1 1 :=
  (liftAlgHom_vertex k (OrientedA2.matVertex k) (OrientedA2.matArrow k)
    (OrientedA2.matGhostArrow k) (OrientedA2.isUnitalCuntzKriegerFamily_mat k)
    OrientedA2.v₁).trans (OrientedA2.matVertex_v₁ k)

/-- The oriented-`A₂` equivalence sends `arrow k edge` to the matrix unit `E_{1,0}`. -/
@[simp, grind =] theorem orientedA2AlgEquiv_arrow_edge :
    orientedA2AlgEquiv k (arrow k OrientedA2.edge) = Matrix.single 1 0 1 :=
  (liftAlgHom_arrow k (OrientedA2.matVertex k) (OrientedA2.matArrow k)
    (OrientedA2.matGhostArrow k) (OrientedA2.isUnitalCuntzKriegerFamily_mat k)
    OrientedA2.edge).trans (OrientedA2.matArrow_apply k OrientedA2.edge)

/-- The oriented-`A₂` equivalence sends `ghostArrow k edge` to the matrix unit `E_{0,1}`. -/
@[simp, grind =] theorem orientedA2AlgEquiv_ghostArrow_edge :
    orientedA2AlgEquiv k (ghostArrow k OrientedA2.edge) = Matrix.single 0 1 1 :=
  (liftAlgHom_ghostArrow k (OrientedA2.matVertex k) (OrientedA2.matArrow k)
    (OrientedA2.matGhostArrow k) (OrientedA2.isUnitalCuntzKriegerFamily_mat k)
    OrientedA2.edge).trans (OrientedA2.matGhostArrow_apply k OrientedA2.edge)
end OrientedA2Model
/-! ### 4. Faithful free-module representation and generator nonvanishing -/
section FaithfulRepresentation
variable (k : Type w) [CommRing k] {V : Type u} [Quiver.{v} V]
private noncomputable def starCard {u : V} (hu : IsRegularVertex u) : ℕ :=
  have _ : Finite (Star u) := (isRegularVertex_iff_nonempty_star.mp hu).2
  @Fintype.card (Star u) (Fintype.ofFinite (Star u))

private theorem starCard_pos {u : V} (hu : IsRegularVertex u) : 0 < starCard hu := by
  have _ : Finite (Star u) := (isRegularVertex_iff_nonempty_star.mp hu).2
  exact @Fintype.card_pos (Star u) (Fintype.ofFinite (Star u))
    (isRegularVertex_iff_nonempty_star.mp hu).1

private noncomputable def starFinEquiv {u : V} (hu : IsRegularVertex u) :
    Star u ≃ Fin (starCard hu) :=
  have _ : Finite (Star u) := (isRegularVertex_iff_nonempty_star.mp hu).2
  let _ := Fintype.ofFinite (Star u)
  Fintype.equivFin (Star u)

/-- Vertex projection endomorphism `P_u` on the free module
`((V × List (Σ a b : V, a ⟶ b) × ℕ) →₀ k)`. -/
noncomputable def freeRepVertex (u : V) :
    Module.End k ((V × List (Σ a b : V, a ⟶ b) × ℕ) →₀ k) :=
  Finsupp.linearCombination k fun b ↦ by classical exact if b.1 = u then Finsupp.single b 1 else 0

/-- Real arrow endomorphism `S_e` on `((V × List (Σ a b : V, a ⟶ b) × ℕ) →₀ k)` for `e : u ⟶ v`. -/
noncomputable def freeRepArrow ⦃u v : V⦄ (e : u ⟶ v) :
    Module.End k ((V × List (Σ a b : V, a ⟶ b) × ℕ) →₀ k) :=
  Finsupp.linearCombination k fun b ↦ by
    classical
    exact if hu : IsRegularVertex u then
      if b.1 = u ∧ b.2.2 % starCard hu = (starFinEquiv hu ⟨v, e⟩).val then
        Finsupp.single (v, b.2.1, b.2.2 / starCard hu) 1 else 0
    else match b.2.1 with
      | [] => 0
      | η :: w' => if b.1 = u ∧ η = ⟨u, v, e⟩ then Finsupp.single (v, w', b.2.2) 1 else 0

/-- Ghost arrow endomorphism `T_e` on `((V × List (Σ a b : V, a ⟶ b) × ℕ) →₀ k)` for `e : u ⟶ v`. -/
noncomputable def freeRepGhostArrow ⦃u v : V⦄ (e : u ⟶ v) :
    Module.End k ((V × List (Σ a b : V, a ⟶ b) × ℕ) →₀ k) :=
  Finsupp.linearCombination k fun b ↦ by
    classical
    exact if hu : IsRegularVertex u then
      if b.1 = v then
        Finsupp.single (u, b.2.1, starCard hu * b.2.2 + (starFinEquiv hu ⟨v, e⟩).val) 1 else 0
    else if b.1 = v then Finsupp.single (u, ⟨u, v, e⟩ :: b.2.1, b.2.2) 1 else 0

private theorem end_finsupp_ext {B : Type*} {f g : Module.End k (B →₀ k)}
    (h : ∀ b : B, f (Finsupp.single b 1) = g (Finsupp.single b 1)) : f = g :=
  Finsupp.lhom_ext' fun b ↦ LinearMap.ext_ring (by simpa using h b)

private theorem freeRepVertex_single (u : V) (b : V × List (Σ a b : V, a ⟶ b) × ℕ) :
    freeRepVertex k u (Finsupp.single b 1) =
      by classical exact if b.1 = u then Finsupp.single b 1 else 0 := by
  classical simp only [freeRepVertex, Finsupp.linearCombination_single, one_smul]

private theorem freeRepArrow_single_reg {u v : V} (hu : IsRegularVertex u) (e : u ⟶ v)
    (b : V × List (Σ a b : V, a ⟶ b) × ℕ) :
    freeRepArrow k e (Finsupp.single b 1) =
      by classical exact if b.1 = u ∧ b.2.2 % starCard hu = (starFinEquiv hu ⟨v, e⟩).val then
          Finsupp.single (v, b.2.1, b.2.2 / starCard hu) 1 else 0 := by
  classical simp only [freeRepArrow, Finsupp.linearCombination_single, one_smul, dite_eq_left hu]

private theorem freeRepArrow_single_sing {u v : V} (hu : ¬ IsRegularVertex u) (e : u ⟶ v)
    (b : V × List (Σ a b : V, a ⟶ b) × ℕ) :
    freeRepArrow k e (Finsupp.single b 1) =
      by classical exact match b.2.1 with
        | [] => 0
        | η :: w' => if b.1 = u ∧ η = ⟨u, v, e⟩ then Finsupp.single (v, w', b.2.2) 1 else 0 := by
  classical simp only [freeRepArrow, Finsupp.linearCombination_single, one_smul, dite_eq_right hu]

private theorem freeRepGhostArrow_single_reg {u v : V} (hu : IsRegularVertex u) (e : u ⟶ v)
    (b : V × List (Σ a b : V, a ⟶ b) × ℕ) :
    freeRepGhostArrow k e (Finsupp.single b 1) =
      by classical exact if b.1 = v then
          Finsupp.single (u, b.2.1, starCard hu * b.2.2 +
              (starFinEquiv hu ⟨v, e⟩).val) 1 else 0 := by
  classical
  simp only [freeRepGhostArrow, Finsupp.linearCombination_single, one_smul, dite_eq_left hu]

private theorem freeRepGhostArrow_single_sing {u v : V} (hu : ¬ IsRegularVertex u) (e : u ⟶ v)
    (b : V × List (Σ a b : V, a ⟶ b) × ℕ) :
    freeRepGhostArrow k e (Finsupp.single b 1) = by
      classical exact if b.1 = v then Finsupp.single (u, ⟨u, v, e⟩ :: b.2.1, b.2.2) 1 else 0 := by
  classical
  simp only [freeRepGhostArrow, Finsupp.linearCombination_single, one_smul, dite_eq_right hu]

variable (V) in
/-- `(freeRepVertex, freeRepArrow, freeRepGhostArrow)` is a Cuntz–Krieger `V`-family in
`Module.End k ((V × List (Σ a b : V, a ⟶ b) × ℕ) →₀ k)`. -/
theorem isCuntzKriegerFamily_freeRep :
    IsCuntzKriegerFamily (freeRepVertex k (V := V)) (freeRepArrow k) (freeRepGhostArrow k) := by
  classical
  refine ⟨fun u ↦ end_finsupp_ext k fun b ↦ ?_, fun {u v} h ↦ end_finsupp_ext k fun b ↦ ?_,
    fun {u v} e ↦ ⟨end_finsupp_ext k fun b ↦ ?_, end_finsupp_ext k fun b ↦ ?_,
      end_finsupp_ext k fun b ↦ ?_, end_finsupp_ext k fun b ↦ ?_⟩,
    fun {u v} e ↦ end_finsupp_ext k fun b ↦ ?_,
    fun {u v₁ v₂} e f hne ↦ end_finsupp_ext k fun b ↦ ?_, fun u hu ↦ end_finsupp_ext k fun b ↦ ?_⟩
  · rw [mul_apply_eq_comp, freeRepVertex_single]
    split_ifs with hb <;> simp [freeRepVertex_single, hb]
  · rw [mul_apply_eq_comp, freeRepVertex_single, LinearMap.zero_apply]
    split_ifs with hb
    exacts [by rw [freeRepVertex_single, ite_eq_right (hb ▸ h.symm)], map_zero _]
  · rw [mul_apply_eq_comp]
    by_cases hu : IsRegularVertex u
    · rw [freeRepArrow_single_reg k hu]; split_ifs <;> simp [freeRepVertex_single]
    · rw [freeRepArrow_single_sing k hu]
      rcases b with ⟨x, _ | ⟨η, w'⟩, r⟩
      exacts [map_zero _, by dsimp only; split_ifs <;> simp [freeRepVertex_single]]
  · rw [mul_apply_eq_comp, freeRepVertex_single]
    by_cases hu : IsRegularVertex u
    · split_ifs with hb
      exacts [rfl, by rw [map_zero, freeRepArrow_single_reg k hu, ite_eq_right (fun hc ↦ hb hc.1)]]
    · split_ifs with hb
      · rfl
      · rw [map_zero, freeRepArrow_single_sing k hu]
        rcases b with ⟨x, _ | ⟨η, w'⟩, r⟩; exacts [rfl, (ite_eq_right fun hc ↦ hb hc.1).symm]
  · rw [mul_apply_eq_comp]
    by_cases hu : IsRegularVertex u
    · rw [freeRepGhostArrow_single_reg k hu]; split_ifs <;> simp [freeRepVertex_single]
    · rw [freeRepGhostArrow_single_sing k hu]; split_ifs <;> simp [freeRepVertex_single]
  · rw [mul_apply_eq_comp, freeRepVertex_single]
    by_cases hu : IsRegularVertex u
    · split_ifs with hb
      exacts [rfl, by rw [map_zero, freeRepGhostArrow_single_reg k hu, ite_eq_right hb]]
    · split_ifs with hb
      exacts [rfl, by rw [map_zero, freeRepGhostArrow_single_sing k hu, ite_eq_right hb]]
  · rw [mul_apply_eq_comp, freeRepVertex_single]
    by_cases hu : IsRegularVertex u
    · rw [freeRepGhostArrow_single_reg k hu]
      split_ifs with hb
      · rw [freeRepArrow_single_reg k hu]
        have hj := (starFinEquiv hu ⟨v, e⟩).isLt
        have hmod : (starCard hu * b.2.2 + (starFinEquiv hu ⟨v, e⟩).val) % starCard hu =
            (starFinEquiv hu ⟨v, e⟩).val := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
        have hdiv : (starCard hu * b.2.2 + (starFinEquiv hu ⟨v, e⟩).val) / starCard hu = b.2.2 := by
          rw [Nat.mul_add_div (starCard_pos hu), Nat.div_eq_of_lt hj, add_zero]
        rw [ite_eq_left ⟨rfl, hmod⟩, hdiv]; rcases b with ⟨x, w, n⟩; subst hb; rfl
      · exact map_zero _
    · rw [freeRepGhostArrow_single_sing k hu]
      split_ifs with hb
      · rw [freeRepArrow_single_sing k hu]; dsimp only; rw [ite_eq_left ⟨rfl, rfl⟩]
        rcases b with ⟨x, w, n⟩; subst hb; rfl
      · exact map_zero _
  · rw [mul_apply_eq_comp, LinearMap.zero_apply]
    by_cases hu : IsRegularVertex u
    · rw [freeRepGhostArrow_single_reg k hu]
      split_ifs with hb
      · rw [freeRepArrow_single_reg k hu]
        have hj := (starFinEquiv hu ⟨v₂, f⟩).isLt
        have hmod : (starCard hu * b.2.2 + (starFinEquiv hu ⟨v₂, f⟩).val) % starCard hu =
            (starFinEquiv hu ⟨v₂, f⟩).val := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
        refine ite_eq_right fun ⟨_, heq⟩ ↦ ?_
        rw [hmod] at heq; exact hne ((starFinEquiv hu).injective (Fin.ext heq.symm))
      · exact map_zero _
    · rw [freeRepGhostArrow_single_sing k hu]
      split_ifs with hb
      · rw [freeRepArrow_single_sing k hu]; dsimp only
        refine ite_eq_right fun ⟨_, heq⟩ ↦ hne (eq_of_heq (Sigma.mk.inj heq).2).symm
      · exact map_zero _
  · have _ : Finite (Star u) := (isRegularVertex_iff_nonempty_star.mp hu).2
    let _ := Fintype.ofFinite (Star u)
    rw [finsum_eq_sum_of_fintype, LinearMap.sum_apply, freeRepVertex_single]
    split_ifs with hb
    · let y₀ : Star u := (starFinEquiv hu).symm
        ⟨b.2.2 % starCard hu, Nat.mod_lt _ (starCard_pos hu)⟩
      symm; rw [Finset.sum_eq_single y₀]
      · rw [mul_apply_eq_comp, freeRepArrow_single_reg k hu]
        have hy₀ : (starFinEquiv hu y₀).val = b.2.2 % starCard hu := by
          simp only [y₀, Equiv.apply_symm_apply]
        rw [ite_eq_left ⟨hb, hy₀.symm⟩, freeRepGhostArrow_single_reg k hu, ite_eq_left rfl, hy₀,
          Nat.div_add_mod]
        rcases b with ⟨x, w, r⟩; subst hb; rfl
      · intro y _ hy
        rw [mul_apply_eq_comp, freeRepArrow_single_reg k hu, ite_eq_right]
        · exact map_zero _
        · rintro ⟨-, hmod⟩
          exact hy ((starFinEquiv hu).injective (Fin.ext
            (by simpa only [y₀, Equiv.apply_symm_apply] using hmod.symm)))
      · intro hy₀; exact absurd (Finset.mem_univ y₀) hy₀
    · symm
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      rw [mul_apply_eq_comp, freeRepArrow_single_reg k hu, ite_eq_right (fun hc ↦ hb hc.1),
        map_zero]

variable (V) in
/-- When `V` is finite, `(freeRepVertex, freeRepArrow, freeRepGhostArrow)` is a **unital**
Cuntz–Krieger `V`-family in `Module.End k ((V × List (Σ a b : V, a ⟶ b) × ℕ) →₀ k)`. -/
theorem isUnitalCuntzKriegerFamily_freeRep [Finite V] :
    IsUnitalCuntzKriegerFamily (freeRepVertex k (V := V)) (freeRepArrow k)
      (freeRepGhostArrow k) := by
  classical
  let _ := Fintype.ofFinite V
  rw [isUnitalCuntzKriegerFamily_iff_sum]
  refine ⟨isCuntzKriegerFamily_freeRep k V, end_finsupp_ext k fun b ↦ ?_⟩
  rw [LinearMap.sum_apply, one_apply_eq_self, Finset.sum_eq_single b.1]
  · rw [freeRepVertex_single, ite_eq_left rfl]
  · intro u _ hub; rw [freeRepVertex_single, ite_eq_right hub.symm]
  · intro hb; exact absurd (Finset.mem_univ b.1) hb

/-- Over a nontrivial ring `k`, every vertex projection `freeRepVertex k u` is nonzero. -/
theorem freeRepVertex_ne_zero [Nontrivial k] (u : V) : freeRepVertex k (V := V) u ≠ 0 := by
  intro h0
  have eval0 := LinearMap.congr_fun h0 (Finsupp.single (u, [], 0) (1 : k))
  rw [freeRepVertex_single, ite_eq_left rfl, LinearMap.zero_apply] at eval0
  exact Finsupp.single_ne_zero.mpr one_ne_zero eval0

/-- Over a nontrivial ring `k` and finite vertex set `V`, every canonical vertex idempotent
`vertex k u` in `LeavittPathAlgebra k V` is nonzero. -/
@[simp] theorem vertex_ne_zero [Finite V] [Nontrivial k] (u : V) : vertex k u ≠ 0 := by
  intro h0
  let ρ := liftAlgHom k (freeRepVertex k (V := V)) (freeRepArrow k) (freeRepGhostArrow k)
    (isUnitalCuntzKriegerFamily_freeRep k V)
  have hρ : ρ (vertex k u) = 0 := by rw [h0, map_zero]
  rw [liftAlgHom_vertex] at hρ
  exact freeRepVertex_ne_zero k u hρ

/-- Over a nontrivial ring `k` and finite vertex set `V`, every real arrow generator `arrow k e`
in `LeavittPathAlgebra k V` is nonzero. -/
@[simp] theorem arrow_ne_zero [Finite V] [Nontrivial k] {u v : V} (e : u ⟶ v) : arrow k e ≠ 0 :=
  fun h0 ↦ vertex_ne_zero k v (by rw [← arrow_mul_ghostArrow_self k e, h0, zero_mul])

/-- Over a nontrivial ring `k` and finite vertex set `V`, every ghost arrow generator
`ghostArrow k e` in `LeavittPathAlgebra k V` is nonzero. -/
@[simp] theorem ghostArrow_ne_zero [Finite V] [Nontrivial k] {u v : V} (e : u ⟶ v) :
    ghostArrow k e ≠ 0 :=
  fun h0 ↦ vertex_ne_zero k v (by rw [← arrow_mul_ghostArrow_self k e, h0, mul_zero])

/-- Over a nontrivial ring `k` and finite vertex set `V`, every real path evaluation `realPath k α`
is nonzero. -/
theorem realPath_ne_zero [Finite V] [Nontrivial k] {u w : V} (α : Path u w) : realPath k α ≠ 0 := by
  intro h0
  have hw := (isCuntzKriegerFamily_universal k V).ckRealPath_mul_ckGhostPath_self α
  rw [← realPath_def, h0, zero_mul] at hw
  exact vertex_ne_zero k w hw.symm

/-- Over a nontrivial ring `k` and finite vertex set `V`, every ghost path evaluation
`ghostPath k α` is nonzero. -/
theorem ghostPath_ne_zero [Finite V] [Nontrivial k] {u w : V} (α : Path u w) :
    ghostPath k α ≠ 0 := by
  intro h0
  have hw := (isCuntzKriegerFamily_universal k V).ckRealPath_mul_ckGhostPath_self α
  rw [← ghostPath_def, h0, mul_zero] at hw
  exact vertex_ne_zero k w hw.symm

/-- `LeavittPathAlgebra k V` is nontrivial whenever `V` is nonempty and `k` is nontrivial. -/
instance instNontrivial [Finite V] [Nonempty V] [Nontrivial k] :
    Nontrivial (LeavittPathAlgebra k V) :=
  let ⟨u⟩ := ‹Nonempty V›; ⟨⟨vertex k u, 0, vertex_ne_zero k u⟩⟩
end FaithfulRepresentation
end LeavittPathAlgebra
end Quiver
