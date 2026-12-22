module

public import PaperLib.Algebra.LeavittPathAlgebra.Basic.Family
public import TauCeti.RepresentationTheory.Quiver.Preprojective.Basic

import TauCeti.RepresentationTheory.Quiver.PathAlgebra.OfArrows

/-!
# Quotient Presentation and Universal Property of Leavitt Path Algebras

For a commutative ring `R` and a quiver `E` with finite vertex set (permitting arbitrary, possibly
infinite arrow sets and infinite emitters), this module defines doubled-quiver arrow generators,
the diagonal and off-diagonal CK1 relators and regular-vertex CK2 relators, the two-sided
Cuntz--Krieger ideal `TauCeti.leavittIdeal R E` in `TauCeti.pathAlgebra R (Quiver.Symmetrify E)`
under `TauCeti`'s later-factor-first multiplication, the quotient Leavitt path algebra
`TauCeti.leavittPathAlgebra R E`, its canonical Cuntz--Krieger family, algebra generation, and its
universal factorization equivalence `TauCeti.LeavittPathAlgebra.liftEquiv`.

## Main declarations

* `TauCeti.doubledRealArrow`, `TauCeti.doubledGhostArrow`, `TauCeti.ckOneDiagRelator`,
  `TauCeti.ckOneOffDiagRelator`, `TauCeti.ckTwoRelator`, `TauCeti.ckRelatorSet`,
  `TauCeti.leavittIdeal`, `TauCeti.leavittPathAlgebra`: doubled-quiver arrow generators,
  Cuntz--Krieger relators, the two-sided Cuntz--Krieger ideal, and the quotient Leavitt path
  algebra.
* `TauCeti.LeavittPathAlgebra.mk`, `TauCeti.LeavittPathAlgebra.vertex`,
  `TauCeti.LeavittPathAlgebra.realArrow`, `TauCeti.LeavittPathAlgebra.ghostArrow`,
  `TauCeti.LeavittPathAlgebra.canonicalCKFamily`, `TauCeti.LeavittPathAlgebra.adjoin_generators`,
  `TauCeti.LeavittPathAlgebra.algHom_ext`, `TauCeti.LeavittPathAlgebra.leavittIdeal_le_ker_iff`,
  `TauCeti.LeavittPathAlgebra.lift`, `TauCeti.LeavittPathAlgebra.lift_unique`,
  `TauCeti.LeavittPathAlgebra.liftEquiv`: canonical generators, algebra generation, universal
  lifting, and the bijection with Cuntz--Krieger `E`-families.
-/

public section

namespace TauCeti

open _root_.Quiver PathAlgebra

universe u v w z

/-! ### 1. Doubled-quiver arrows, Cuntz--Krieger relators, and `leavittPathAlgebra` -/

section DoubledRelators

variable (R : Type w) {E : Type u} [CommRing R] [Quiver.{v} E]

/-- Basis element `x_e` in `pathAlgebra R (Symmetrify E)` for a real arrow `e : u ⟶ v` of `E`. -/
noncomputable def doubledRealArrow {u v : E} (e : u ⟶ v) : pathAlgebra R (Symmetrify E) :=
  ofArrow (Symmetrify.of.map e)

/-- Explicit unfolding formula for `doubledRealArrow`. -/
theorem doubledRealArrow_def {u v : E} (e : u ⟶ v) :
    doubledRealArrow R e = ofArrow (Symmetrify.of.map e) := by rw [doubledRealArrow]

/-- Basis element `y_e = x_{e*}` in `pathAlgebra R (Symmetrify E)` for the reverse of `e`. -/
noncomputable def doubledGhostArrow {u v : E} (e : u ⟶ v) : pathAlgebra R (Symmetrify E) :=
  ofArrow (Quiver.reverse (Symmetrify.of.map e))

/-- Explicit unfolding formula for `doubledGhostArrow`. -/
theorem doubledGhostArrow_def {u v : E} (e : u ⟶ v) :
    doubledGhostArrow R e = ofArrow (Quiver.reverse (Symmetrify.of.map e)) := by
  rw [doubledGhostArrow]

private theorem ofArrow_symmetrify_eq {i j : Symmetrify E} (b : i ⟶ j) :
    (ofArrow b : pathAlgebra R (Symmetrify E)) =
      Sum.elim (fun e : (show E from i) ⟶ (show E from j) ↦ doubledRealArrow R e)
        (fun e : (show E from j) ⟶ (show E from i) ↦ doubledGhostArrow R e) b := by
  rcases b with e | e
  · exact (doubledRealArrow_def R (e : (show E from i) ⟶ (show E from j))).symm
  · exact (doubledGhostArrow_def R (e : (show E from j) ⟶ (show E from i))).symm

@[simp, grind =] theorem doubledVertexIdempotent_mul_self (v : E) :
    doubledVertexIdempotent R v * doubledVertexIdempotent R v = doubledVertexIdempotent R v := by
  rw [doubledVertexIdempotent_def, vertexIdempotent_mul_self]

@[simp, grind =] theorem doubledVertexIdempotent_mul_of_ne {u v : E} (h : u ≠ v) :
    doubledVertexIdempotent R u * doubledVertexIdempotent R v = 0 := by
  rw [doubledVertexIdempotent_def, doubledVertexIdempotent_def]
  exact vertexIdempotent_mul_vertexIdempotent_of_ne (u := Symmetrify.of.obj u)
    (v := Symmetrify.of.obj v) h

@[simp, grind =] theorem doubledVertexIdempotent_mul_doubledRealArrow {u v : E} (e : u ⟶ v) :
    doubledVertexIdempotent R v * doubledRealArrow R e = doubledRealArrow R e := by
  rw [doubledVertexIdempotent_def, doubledRealArrow_def, vertexIdempotent_mul_ofArrow_self]

@[simp, grind =] theorem doubledRealArrow_mul_doubledVertexIdempotent {u v : E} (e : u ⟶ v) :
    doubledRealArrow R e * doubledVertexIdempotent R u = doubledRealArrow R e := by
  rw [doubledVertexIdempotent_def, doubledRealArrow_def, ofArrow_mul_vertexIdempotent_self]

@[simp, grind =] theorem doubledVertexIdempotent_mul_doubledGhostArrow {u v : E} (e : u ⟶ v) :
    doubledVertexIdempotent R u * doubledGhostArrow R e = doubledGhostArrow R e := by
  rw [doubledVertexIdempotent_def, doubledGhostArrow_def, vertexIdempotent_mul_ofArrow_self]

@[simp, grind =] theorem doubledGhostArrow_mul_doubledVertexIdempotent {u v : E} (e : u ⟶ v) :
    doubledGhostArrow R e * doubledVertexIdempotent R v = doubledGhostArrow R e := by
  rw [doubledVertexIdempotent_def, doubledGhostArrow_def, ofArrow_mul_vertexIdempotent_self]

@[simp] theorem doubledRealArrow_mul_doubledGhostArrow_self {u v : E} (e : u ⟶ v) :
    doubledRealArrow R e * doubledGhostArrow R e = headBacktrackElem R e := by
  rw [doubledRealArrow_def, doubledGhostArrow_def, ofArrow_mul_ofArrow_reverse_eq_headBacktrackElem]

@[simp] theorem doubledGhostArrow_mul_doubledRealArrow_self {u v : E} (e : u ⟶ v) :
    doubledGhostArrow R e * doubledRealArrow R e = tailBacktrackElem R e := by
  rw [doubledRealArrow_def, doubledGhostArrow_def, ofArrow_reverse_mul_ofArrow_eq_tailBacktrackElem]

/-- Diagonal CK1 relator `x_e y_e - p_v` in `pathAlgebra R (Symmetrify E)` for `e : u ⟶ v`. -/
noncomputable def ckOneDiagRelator {u v : E} (e : u ⟶ v) : pathAlgebra R (Symmetrify E) :=
  headBacktrackElem R e - doubledVertexIdempotent R v

/-- Explicit unfolding formula for `ckOneDiagRelator`. -/
theorem ckOneDiagRelator_def {u v : E} (e : u ⟶ v) :
    ckOneDiagRelator R e = headBacktrackElem R e - doubledVertexIdempotent R v := by
  rw [ckOneDiagRelator]

/-- Off-diagonal CK1 relator `x_e y_f` in `pathAlgebra R (Symmetrify E)` for `e : u ⟶ v` and
`f : u ⟶ v'`. -/
noncomputable def ckOneOffDiagRelator {u v v' : E} (e : u ⟶ v) (f : u ⟶ v') :
    pathAlgebra R (Symmetrify E) := doubledRealArrow R e * doubledGhostArrow R f

/-- Explicit unfolding formula for `ckOneOffDiagRelator`. -/
theorem ckOneOffDiagRelator_def {u v v' : E} (e : u ⟶ v) (f : u ⟶ v') :
    ckOneOffDiagRelator R e f = doubledRealArrow R e * doubledGhostArrow R f := by
  rw [ckOneOffDiagRelator]

/-- Regular-vertex CK2 relator `p_u - ∑_{s ∈ Star(u)} y_{s.2} x_{s.2}` in
`pathAlgebra R (Symmetrify E)` at a regular vertex `u : E`. -/
noncomputable def ckTwoRelator (u : E) (hu : Quiver.IsRegularVertex u) :
    pathAlgebra R (Symmetrify E) :=
  let inst : Fintype (Quiver.Star u) := @Fintype.ofFinite (Quiver.Star u) hu.2
  doubledVertexIdempotent R u -
    @Finset.sum _ _ _ (@Finset.univ (Quiver.Star u) inst) (fun s ↦ tailBacktrackElem R s.2)

/-- Unfolding formula for `ckTwoRelator` with respect to any `Fintype (Quiver.Star u)` instance. -/
theorem ckTwoRelator_eq_sub_sum (u : E) (hu : Quiver.IsRegularVertex u)
    [Fintype (Quiver.Star u)] :
    ckTwoRelator R u hu =
      doubledVertexIdempotent R u - ∑ s : Quiver.Star u, tailBacktrackElem R s.2 := by
  rw [ckTwoRelator]
  dsimp only
  congr 1
  exact Finset.sum_congr (congrArg (@Finset.univ (Quiver.Star u)) (Subsingleton.elim _ _))
    fun _ _ ↦ rfl

variable (E)

/-- Generating set of all diagonal CK1, off-diagonal CK1, and regular-vertex CK2 relators in
`pathAlgebra R (Symmetrify E)`. -/
def ckRelatorSet : Set (pathAlgebra R (Symmetrify E)) :=
  {r | (∃ (u v : E) (e : u ⟶ v), r = ckOneDiagRelator R e) ∨
    (∃ (u v v' : E) (e : u ⟶ v) (f : u ⟶ v'),
      (⟨v, e⟩ : Quiver.Star u) ≠ ⟨v', f⟩ ∧ r = ckOneOffDiagRelator R e f) ∨
    (∃ (u : E) (hu : Quiver.IsRegularVertex u), r = ckTwoRelator R u hu)}

/-- Explicit set-comprehension unfolding of `ckRelatorSet`. -/
theorem ckRelatorSet_def :
    ckRelatorSet R E =
      {r | (∃ (u v : E) (e : u ⟶ v), r = ckOneDiagRelator R e) ∨
        (∃ (u v v' : E) (e : u ⟶ v) (f : u ⟶ v'),
          (⟨v, e⟩ : Quiver.Star u) ≠ ⟨v', f⟩ ∧ r = ckOneOffDiagRelator R e f) ∨
        (∃ (u : E) (hu : Quiver.IsRegularVertex u), r = ckTwoRelator R u hu)} := by
  rw [ckRelatorSet]

@[simp, grind =] theorem mem_ckRelatorSet_iff {r : pathAlgebra R (Symmetrify E)} :
    r ∈ ckRelatorSet R E ↔
      (∃ (u v : E) (e : u ⟶ v), r = ckOneDiagRelator R e) ∨
      (∃ (u v v' : E) (e : u ⟶ v) (f : u ⟶ v'),
        (⟨v, e⟩ : Quiver.Star u) ≠ ⟨v', f⟩ ∧ r = ckOneOffDiagRelator R e f) ∨
      (∃ (u : E) (hu : Quiver.IsRegularVertex u), r = ckTwoRelator R u hu) := by
  rw [ckRelatorSet_def]; rfl

/-- The two-sided Cuntz--Krieger ideal `I_{CK}(R, E)` in `pathAlgebra R (Symmetrify E)` generated by
`ckRelatorSet R E`. -/
noncomputable def leavittIdeal : TwoSidedIdeal (pathAlgebra R (Symmetrify E)) :=
  TwoSidedIdeal.span (ckRelatorSet R E)

/-- Explicit unfolding formula for `leavittIdeal`. -/
theorem leavittIdeal_def : leavittIdeal R E = TwoSidedIdeal.span (ckRelatorSet R E) := by
  rw [leavittIdeal]

/-- Every diagonal CK1 relator `ckOneDiagRelator R e` belongs to `leavittIdeal R E`. -/
theorem ckOneDiagRelator_mem_leavittIdeal {u v : E} (e : u ⟶ v) :
    ckOneDiagRelator R e ∈ leavittIdeal R E := by
  rw [leavittIdeal_def]
  exact TwoSidedIdeal.subset_span ((mem_ckRelatorSet_iff R E).mpr (Or.inl ⟨u, v, e, rfl⟩))

/-- Every off-diagonal CK1 relator for distinct outgoing arrows belongs to `leavittIdeal R E`. -/
theorem ckOneOffDiagRelator_mem_leavittIdeal {u v v' : E} (e : u ⟶ v) (f : u ⟶ v')
    (h : (⟨v, e⟩ : Quiver.Star u) ≠ ⟨v', f⟩) : ckOneOffDiagRelator R e f ∈ leavittIdeal R E := by
  rw [leavittIdeal_def]
  exact TwoSidedIdeal.subset_span
    ((mem_ckRelatorSet_iff R E).mpr (Or.inr (Or.inl ⟨u, v, v', e, f, h, rfl⟩)))

/-- Every regular-vertex CK2 relator `ckTwoRelator R u hu` belongs to `leavittIdeal R E`. -/
theorem ckTwoRelator_mem_leavittIdeal (u : E) (hu : Quiver.IsRegularVertex u) :
    ckTwoRelator R u hu ∈ leavittIdeal R E := by
  rw [leavittIdeal_def]
  exact TwoSidedIdeal.subset_span ((mem_ckRelatorSet_iff R E).mpr (Or.inr (Or.inr ⟨u, hu, rfl⟩)))

/-- The *Leavitt path algebra* `L_R(E)` of a quiver `E` with finite vertex set over `R`: the
quotient of `pathAlgebra R (Symmetrify E)` by `leavittIdeal R E`. -/
noncomputable abbrev leavittPathAlgebra [Finite E] : Type _ :=
  pathAlgebra R (Symmetrify E) ⧸ (leavittIdeal R E).asIdeal

end DoubledRelators

/-! ### 2. Canonical generators and universal property -/

namespace LeavittPathAlgebra

section GeneratorsAndUniversal

variable (R : Type w) (E : Type u) [CommRing R] [Quiver.{v} E] [Finite E]

/-- Canonical quotient `R`-algebra projection `π_E : pathAlgebra R (Symmetrify E) →ₐ[R]
leavittPathAlgebra R E`. -/
noncomputable def mk : pathAlgebra R (Symmetrify E) →ₐ[R] leavittPathAlgebra R E :=
  Ideal.Quotient.mkₐ R (leavittIdeal R E).asIdeal

/-- Explicit evaluation formula for `LeavittPathAlgebra.mk` as `Ideal.Quotient.mk`. -/
theorem mk_apply (x : pathAlgebra R (Symmetrify E)) :
    mk R E x = Ideal.Quotient.mk (leavittIdeal R E).asIdeal x := by
  rw [mk, Ideal.Quotient.mkₐ_eq_mk]

/-- The canonical quotient projection `LeavittPathAlgebra.mk R E` is surjective. -/
theorem mk_surjective : Function.Surjective (mk R E) := Ideal.Quotient.mk_surjective

@[simp, grind =] theorem mk_eq_zero_iff {x : pathAlgebra R (Symmetrify E)} :
    mk R E x = 0 ↔ x ∈ leavittIdeal R E := by
  rw [mk_apply, Ideal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.mem_asIdeal]

@[simp] theorem ker_mk_eq_leavittIdeal : TwoSidedIdeal.ker (mk R E) = leavittIdeal R E := by
  ext x; exact (TwoSidedIdeal.mem_ker (mk R E)).trans (mk_eq_zero_iff R E)

variable {E}

/-- Canonical vertex idempotent `p̄_v` in `leavittPathAlgebra R E`. -/
noncomputable def vertex (v : E) : leavittPathAlgebra R E := mk R E (doubledVertexIdempotent R v)

/-- Explicit unfolding formula for `LeavittPathAlgebra.vertex`. -/
theorem vertex_def (v : E) : vertex R v = mk R E (doubledVertexIdempotent R v) := by rw [vertex]

/-- Canonical real-arrow generator `x̄_e` in `leavittPathAlgebra R E` for `e : u ⟶ v`. -/
noncomputable def realArrow {u v : E} (e : u ⟶ v) : leavittPathAlgebra R E :=
  mk R E (doubledRealArrow R e)

/-- Explicit unfolding formula for `LeavittPathAlgebra.realArrow`. -/
theorem realArrow_def {u v : E} (e : u ⟶ v) : realArrow R e = mk R E (doubledRealArrow R e) := by
  rw [realArrow]

/-- Canonical ghost-arrow generator `ȳ_e` in `leavittPathAlgebra R E` for `e : u ⟶ v`. -/
noncomputable def ghostArrow {u v : E} (e : u ⟶ v) : leavittPathAlgebra R E :=
  mk R E (doubledGhostArrow R e)

/-- Explicit unfolding formula for `LeavittPathAlgebra.ghostArrow`. -/
theorem ghostArrow_def {u v : E} (e : u ⟶ v) :
    ghostArrow R e = mk R E (doubledGhostArrow R e) := by rw [ghostArrow]

@[simp, grind =] theorem mk_doubledVertexIdempotent (v : E) :
    mk R E (doubledVertexIdempotent R v) = vertex R v := (vertex_def R v).symm

@[simp, grind =] theorem mk_vertexIdempotent (v : Symmetrify E) :
    mk R E (vertexIdempotent R v) = vertex R (show E from v) := by
  rw [vertex_def, doubledVertexIdempotent_def]; rfl

@[simp, grind =] theorem mk_doubledRealArrow {u v : E} (e : u ⟶ v) :
    mk R E (doubledRealArrow R e) = realArrow R e := (realArrow_def R e).symm

@[simp, grind =] theorem mk_doubledGhostArrow {u v : E} (e : u ⟶ v) :
    mk R E (doubledGhostArrow R e) = ghostArrow R e := (ghostArrow_def R e).symm

private theorem mk_ofArrow_symmetrify {i j : Symmetrify E} (b : i ⟶ j) :
    mk R E (ofArrow b) =
      Sum.elim (fun e : (show E from i) ⟶ (show E from j) ↦ realArrow R e)
        (fun e : (show E from j) ⟶ (show E from i) ↦ ghostArrow R e) b := by
  rw [ofArrow_symmetrify_eq]
  rcases b with e | e <;> [exact mk_doubledRealArrow R e; exact mk_doubledGhostArrow R e]

@[simp] theorem mk_headBacktrackElem {u v : E} (e : u ⟶ v) :
    mk R E (headBacktrackElem R e) = vertex R v := by
  have h0 := (mk_eq_zero_iff R E).mpr (ckOneDiagRelator_mem_leavittIdeal R E e)
  rwa [ckOneDiagRelator_def, map_sub, mk_doubledVertexIdempotent, sub_eq_zero] at h0

@[simp] theorem mk_tailBacktrackElem {u v : E} (e : u ⟶ v) :
    mk R E (tailBacktrackElem R e) = ghostArrow R e * realArrow R e := by
  rw [← doubledGhostArrow_mul_doubledRealArrow_self, map_mul, mk_doubledGhostArrow,
    mk_doubledRealArrow]

@[simp, grind =] theorem vertex_mul_self (v : E) : vertex R v * vertex R v = vertex R v := by
  rw [vertex_def, ← map_mul, doubledVertexIdempotent_mul_self]

/-- Every canonical vertex generator `vertex R v` in `leavittPathAlgebra R E` is idempotent. -/
theorem isIdempotentElem_vertex (v : E) : IsIdempotentElem (vertex R v) := vertex_mul_self R v

@[simp, grind =] theorem vertex_mul_vertex_of_ne {u v : E} (h : u ≠ v) :
    vertex R u * vertex R v = 0 := by
  rw [vertex_def, vertex_def, ← map_mul, doubledVertexIdempotent_mul_of_ne R h, map_zero]

end GeneratorsAndUniversal

section SumVertex

variable (R : Type w) {E : Type u} [CommRing R] [Quiver.{v} E] [Fintype E]

/-- The canonical vertex idempotents of `leavittPathAlgebra R E` sum to `1`. -/
theorem sum_vertex : ∑ v : E, vertex R v = 1 := by
  have hsum : ∑ v : E, vertex R v = ∑ v : Symmetrify E, mk R E (vertexIdempotent R v) :=
    Finset.sum_congr rfl fun v _ ↦ (mk_vertexIdempotent R (Symmetrify.of.obj v)).symm
  rw [hsum, ← map_sum, ← PathAlgebra.one_def, map_one]

end SumVertex

section GeneratorsAndUniversalRest

variable (R : Type w) {E : Type u} [CommRing R] [Quiver.{v} E] [Finite E]

@[simp, grind =] theorem vertex_mul_realArrow {u v : E} (e : u ⟶ v) :
    vertex R v * realArrow R e = realArrow R e := by
  rw [vertex_def, realArrow_def, ← map_mul, doubledVertexIdempotent_mul_doubledRealArrow]

@[simp, grind =] theorem realArrow_mul_vertex {u v : E} (e : u ⟶ v) :
    realArrow R e * vertex R u = realArrow R e := by
  rw [vertex_def, realArrow_def, ← map_mul, doubledRealArrow_mul_doubledVertexIdempotent]

@[simp, grind =] theorem vertex_mul_ghostArrow {u v : E} (e : u ⟶ v) :
    vertex R u * ghostArrow R e = ghostArrow R e := by
  rw [vertex_def, ghostArrow_def, ← map_mul, doubledVertexIdempotent_mul_doubledGhostArrow]

@[simp, grind =] theorem ghostArrow_mul_vertex {u v : E} (e : u ⟶ v) :
    ghostArrow R e * vertex R v = ghostArrow R e := by
  rw [vertex_def, ghostArrow_def, ← map_mul, doubledGhostArrow_mul_doubledVertexIdempotent]

@[simp, grind =] theorem realArrow_mul_ghostArrow_self {u v : E} (e : u ⟶ v) :
    realArrow R e * ghostArrow R e = vertex R v := by
  rw [realArrow_def, ghostArrow_def, ← map_mul, doubledRealArrow_mul_doubledGhostArrow_self,
    mk_headBacktrackElem]

/-- Off-diagonal CK1 relation: `x̄_e ȳ_f = 0` for distinct outgoing arrows in `Quiver.Star u`. -/
theorem realArrow_mul_ghostArrow_of_ne {u v v' : E} (e : u ⟶ v) (f : u ⟶ v')
    (h : (⟨v, e⟩ : Quiver.Star u) ≠ ⟨v', f⟩) : realArrow R e * ghostArrow R f = 0 := by
  rw [realArrow_def, ghostArrow_def, ← map_mul, ← ckOneOffDiagRelator_def]
  exact (mk_eq_zero_iff R E).mpr (ckOneOffDiagRelator_mem_leavittIdeal R E e f h)

/-- Regular-vertex CK2 relation: `p̄_u = ∑ s : Quiver.Star u, ȳ_{s.2} x̄_{s.2}` at regular `u`. -/
theorem vertex_eq_sum_ghostArrow_mul_realArrow (u : E) (hu : Quiver.IsRegularVertex u)
    [Fintype (Quiver.Star u)] :
    vertex R u = ∑ s : Quiver.Star u, ghostArrow R s.2 * realArrow R s.2 := by
  have h0 := (mk_eq_zero_iff R E).mpr (ckTwoRelator_mem_leavittIdeal R E u hu)
  rw [ckTwoRelator_eq_sub_sum, map_sub, mk_doubledVertexIdempotent, map_sum, sub_eq_zero] at h0
  simpa only [mk_tailBacktrackElem] using h0

variable (E)

/-- Canonical Cuntz--Krieger `E`-family `(vertex R, realArrow R, ghostArrow R)` in
`leavittPathAlgebra R E`. -/
noncomputable def canonicalCKFamily : CuntzKriegerFamily E (leavittPathAlgebra R E) where
  vertex := vertex R
  realArrow := realArrow R
  ghostArrow := ghostArrow R
  vertex_idem := isIdempotentElem_vertex R
  vertex_ortho := vertex_mul_vertex_of_ne R
  sum_vertex := sum_vertex R
  vertex_mul_realArrow := vertex_mul_realArrow R
  realArrow_mul_vertex := realArrow_mul_vertex R
  vertex_mul_ghostArrow := vertex_mul_ghostArrow R
  ghostArrow_mul_vertex := ghostArrow_mul_vertex R
  ck_one_diag := realArrow_mul_ghostArrow_self R
  ck_one_offDiag := realArrow_mul_ghostArrow_of_ne R
  ck_two := vertex_eq_sum_ghostArrow_mul_realArrow R

@[simp, grind =] theorem canonicalCKFamily_vertex (v : E) :
    (canonicalCKFamily R E).vertex v = vertex R v := by rw [canonicalCKFamily]

@[simp, grind =] theorem canonicalCKFamily_realArrow {u v : E} (e : u ⟶ v) :
    (canonicalCKFamily R E).realArrow e = realArrow R e := by rw [canonicalCKFamily]

@[simp, grind =] theorem canonicalCKFamily_ghostArrow {u v : E} (e : u ⟶ v) :
    (canonicalCKFamily R E).ghostArrow e = ghostArrow R e := by rw [canonicalCKFamily]

/-- The canonical vertex idempotents, real arrows, and ghost arrows generate
`leavittPathAlgebra R E` as an `R`-algebra. -/
theorem adjoin_generators :
    Algebra.adjoin R
        (Set.range (vertex R (E := E)) ∪
          (Set.range fun e : Σ u v : E, u ⟶ v ↦ realArrow R e.2.2) ∪
          (Set.range fun e : Σ u v : E, u ⟶ v ↦ ghostArrow R e.2.2)) = ⊤ := by
  rw [eq_top_iff, ← (AlgHom.range_eq_top (mk R E)).mpr (mk_surjective R E),
    ← Algebra.map_top, ← PathAlgebra.adjoin_vertexIdempotents_union_arrows, AlgHom.map_adjoin]
  refine Algebra.adjoin_mono ?_
  rintro _ ⟨x, hx, rfl⟩
  rcases hx with ⟨v, rfl⟩ | ⟨⟨i, j, b⟩, rfl⟩
  · exact Or.inl (Or.inl ⟨show E from v, (mk_vertexIdempotent R v).symm⟩)
  · dsimp only; rw [mk_ofArrow_symmetrify]; rcases b with e | e
    · exact Or.inl (Or.inr ⟨⟨show E from i, show E from j, e⟩, rfl⟩)
    · exact Or.inr ⟨⟨show E from j, show E from i, e⟩, rfl⟩

variable {R E}

/-- Two `R`-algebra homomorphisms out of `leavittPathAlgebra R E` are equal if they agree on all
vertex idempotents, real arrows, and ghost arrows. -/
@[ext]
theorem algHom_ext {A : Type z} [Semiring A] [Algebra R A]
    {φ ψ : leavittPathAlgebra R E →ₐ[R] A}
    (hv : ∀ v : E, φ (vertex R v) = ψ (vertex R v))
    (hx : ∀ {u v : E} (e : u ⟶ v), φ (realArrow R e) = ψ (realArrow R e))
    (hy : ∀ {u v : E} (e : u ⟶ v), φ (ghostArrow R e) = ψ (ghostArrow R e)) : φ = ψ := by
  apply AlgHom.ext_of_adjoin_eq_top (adjoin_generators R E)
  rintro _ ((⟨v, rfl⟩ | ⟨⟨u, v, e⟩, rfl⟩) | ⟨⟨u, v, e⟩, rfl⟩)
  exacts [hv v, hx e, hy e]

variable (R E)

private theorem algHom_map_sub_eq_zero_iff {A : Type z} [Semiring A] [Algebra R A]
    (Φ : pathAlgebra R (Symmetrify E) →ₐ[R] A) (x y : pathAlgebra R (Symmetrify E)) :
    Φ (x - y) = 0 ↔ Φ x = Φ y := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc Φ x = Φ (x - y + y) := by rw [sub_add_cancel]
      _ = Φ (x - y) + Φ y := map_add Φ _ _
      _ = Φ y := by rw [h, zero_add]
  · calc Φ (x - y) = Φ x + Φ (-y) := by rw [sub_eq_add_neg, map_add]
      _ = Φ (y + -y) := by rw [h, ← map_add]
      _ = 0 := by rw [add_neg_cancel, map_zero]

/-- An `R`-algebra homomorphism `Φ : pathAlgebra R (Symmetrify E) →ₐ[R] A` annihilates
`leavittIdeal R E` iff `(Φ ∘ p, Φ ∘ x, Φ ∘ y)` satisfies CK1 and CK2. -/
theorem leavittIdeal_le_ker_iff {A : Type z} [Semiring A] [Algebra R A]
    (Φ : pathAlgebra R (Symmetrify E) →ₐ[R] A) :
    leavittIdeal R E ≤ TwoSidedIdeal.ker Φ ↔
      (∀ {u v : E} (e : u ⟶ v),
        Φ (doubledRealArrow R e) * Φ (doubledGhostArrow R e) = Φ (doubledVertexIdempotent R v)) ∧
      (∀ {u v v' : E} (e : u ⟶ v) (f : u ⟶ v'),
        (⟨v, e⟩ : Quiver.Star u) ≠ ⟨v', f⟩ →
          Φ (doubledRealArrow R e) * Φ (doubledGhostArrow R f) = 0) ∧
      (∀ (u : E), Quiver.IsRegularVertex u → ∀ [Fintype (Quiver.Star u)],
        Φ (doubledVertexIdempotent R u) =
          ∑ s : Quiver.Star u, Φ (doubledGhostArrow R s.2) * Φ (doubledRealArrow R s.2)) := by
  rw [leavittIdeal_def, TwoSidedIdeal.span_le]
  constructor
  · intro h
    refine ⟨fun e ↦ ?_, fun e f hef ↦ ?_, fun u hu _ ↦ ?_⟩
    · have hd := (TwoSidedIdeal.mem_ker Φ).mp
        (h ((mem_ckRelatorSet_iff R E).mpr (Or.inl ⟨_, _, e, rfl⟩)))
      rwa [ckOneDiagRelator_def, ← doubledRealArrow_mul_doubledGhostArrow_self,
        algHom_map_sub_eq_zero_iff, map_mul] at hd
    · have ho := (TwoSidedIdeal.mem_ker Φ).mp
        (h ((mem_ckRelatorSet_iff R E).mpr (Or.inr (Or.inl ⟨_, _, _, e, f, hef, rfl⟩))))
      rwa [ckOneOffDiagRelator_def, map_mul] at ho
    · have hr := (TwoSidedIdeal.mem_ker Φ).mp
        (h ((mem_ckRelatorSet_iff R E).mpr (Or.inr (Or.inr ⟨u, hu, rfl⟩))))
      rw [ckTwoRelator_eq_sub_sum, algHom_map_sub_eq_zero_iff, map_sum] at hr
      simpa only [← doubledGhostArrow_mul_doubledRealArrow_self, map_mul] using hr
  · rintro ⟨hdiag, hoff, hreg⟩ r hr
    rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker]
    rcases (mem_ckRelatorSet_iff R E).mp hr with
      ⟨u, v, e, rfl⟩ | ⟨u, v, v', e, f, hef, rfl⟩ | ⟨u, hu, rfl⟩
    · rw [ckOneDiagRelator_def, ← doubledRealArrow_mul_doubledGhostArrow_self,
        algHom_map_sub_eq_zero_iff, map_mul]
      exact hdiag e
    · rw [ckOneOffDiagRelator_def, map_mul, hoff e f hef]
    · let _ : Fintype (Quiver.Star u) := @Fintype.ofFinite (Quiver.Star u) hu.2
      rw [ckTwoRelator_eq_sub_sum, algHom_map_sub_eq_zero_iff, map_sum]
      simpa only [← doubledGhostArrow_mul_doubledRealArrow_self, map_mul] using hreg u hu

section LiftConstruction

variable {E} {A : Type z} [Semiring A] [Algebra R A]

private def doubledVertexEval (C : CuntzKriegerFamily E A) (v : Symmetrify E) : A :=
  C.vertex (show E from v)

private def doubledArrowEval (C : CuntzKriegerFamily E A) {i j : Symmetrify E} (b : i ⟶ j) : A :=
  Sum.elim (fun e : (show E from i) ⟶ (show E from j) ↦ C.realArrow e)
    (fun e : (show E from j) ⟶ (show E from i) ↦ C.ghostArrow e) b

private theorem doubledArrowEval_hl (C : CuntzKriegerFamily E A) {i j : Symmetrify E}
    (b : i ⟶ j) : doubledVertexEval C j * doubledArrowEval C b = doubledArrowEval C b := by
  rcases b with e | e <;> [exact C.vertex_mul_realArrow e; exact C.vertex_mul_ghostArrow e]

private theorem doubledArrowEval_hr (C : CuntzKriegerFamily E A) {i j : Symmetrify E}
    (b : i ⟶ j) : doubledArrowEval C b * doubledVertexEval C i = doubledArrowEval C b := by
  rcases b with e | e <;> [exact C.realArrow_mul_vertex e; exact C.ghostArrow_mul_vertex e]

private noncomputable def liftDoubledAlgHom (C : CuntzKriegerFamily E A) :
    pathAlgebra R (Symmetrify E) →ₐ[R] A :=
  let instE : Fintype E := Fintype.ofFinite E
  liftAlgHomOfArrows R (doubledVertexEval C)
    ⟨⟨fun v ↦ C.vertex_mul_self (show E from v), fun _ _ h ↦ C.vertex_ortho h⟩, @C.sum_vertex instE⟩
    (doubledArrowEval C) (doubledArrowEval_hl C) (doubledArrowEval_hr C)

private theorem liftDoubledAlgHom_ofPath_toPath (C : CuntzKriegerFamily E A)
    {i j : Symmetrify E} (b : i ⟶ j) :
    liftDoubledAlgHom R C (ofArrow b) = doubledArrowEval C b := by
  let instE : Fintype E := Fintype.ofFinite E
  rw [liftDoubledAlgHom, ofArrow_eq_ofPath]
  exact liftAlgHomOfArrows_ofPath_toPath R (doubledVertexEval C)
    ⟨⟨fun v ↦ C.vertex_mul_self (show E from v), fun _ _ h ↦ C.vertex_ortho h⟩, @C.sum_vertex instE⟩
    (doubledArrowEval C) (doubledArrowEval_hl C) (doubledArrowEval_hr C) b

private theorem liftDoubledAlgHom_doubledVertexIdempotent (C : CuntzKriegerFamily E A) (v : E) :
    liftDoubledAlgHom R C (doubledVertexIdempotent R v) = C.vertex v := by
  let instE : Fintype E := Fintype.ofFinite E
  rw [liftDoubledAlgHom, doubledVertexIdempotent_def]
  exact liftAlgHomOfArrows_vertexIdempotent R (doubledVertexEval C)
    ⟨⟨fun v ↦ C.vertex_mul_self (show E from v), fun _ _ h ↦ C.vertex_ortho h⟩, @C.sum_vertex instE⟩
    (doubledArrowEval C) (doubledArrowEval_hl C) (doubledArrowEval_hr C) (Symmetrify.of.obj v)

private theorem liftDoubledAlgHom_doubledRealArrow (C : CuntzKriegerFamily E A)
    {u v : E} (e : u ⟶ v) : liftDoubledAlgHom R C (doubledRealArrow R e) = C.realArrow e := by
  rw [doubledRealArrow_def, liftDoubledAlgHom_ofPath_toPath]; rfl

private theorem liftDoubledAlgHom_doubledGhostArrow (C : CuntzKriegerFamily E A)
    {u v : E} (e : u ⟶ v) : liftDoubledAlgHom R C (doubledGhostArrow R e) = C.ghostArrow e := by
  rw [doubledGhostArrow_def, liftDoubledAlgHom_ofPath_toPath]; rfl

private theorem liftDoubledAlgHom_annihilates (C : CuntzKriegerFamily E A)
    (a : pathAlgebra R (Symmetrify E)) (ha : a ∈ (leavittIdeal R E).asIdeal) :
    liftDoubledAlgHom R C a = 0 := by
  have hle : leavittIdeal R E ≤ TwoSidedIdeal.ker (liftDoubledAlgHom R C) := by
    rw [leavittIdeal_le_ker_iff]
    refine ⟨fun e ↦ ?_, fun e f hef ↦ ?_, fun u hu _ ↦ ?_⟩
    · simp only [liftDoubledAlgHom_doubledRealArrow, liftDoubledAlgHom_doubledGhostArrow,
        liftDoubledAlgHom_doubledVertexIdempotent, C.ck_one_diag]
    · simp only [liftDoubledAlgHom_doubledRealArrow, liftDoubledAlgHom_doubledGhostArrow,
        C.ck_one_offDiag e f hef]
    · simp only [liftDoubledAlgHom_doubledVertexIdempotent, liftDoubledAlgHom_doubledGhostArrow,
        liftDoubledAlgHom_doubledRealArrow, C.ck_two u hu]
  exact (TwoSidedIdeal.mem_ker _).mp (hle (TwoSidedIdeal.mem_asIdeal.mp ha))

/-- **Universal property of `leavittPathAlgebra`**: every Cuntz--Krieger `E`-family `C` in an
`R`-algebra `A` lifts to a unique `R`-algebra homomorphism `leavittPathAlgebra R E →ₐ[R] A`. -/
noncomputable def lift (C : CuntzKriegerFamily E A) : leavittPathAlgebra R E →ₐ[R] A :=
  Ideal.Quotient.liftₐ (leavittIdeal R E).asIdeal (liftDoubledAlgHom R C)
    (liftDoubledAlgHom_annihilates R C)

private theorem lift_mk (C : CuntzKriegerFamily E A) (x : pathAlgebra R (Symmetrify E)) :
    lift R C (mk R E x) = liftDoubledAlgHom R C x := by
  rw [lift, mk]
  exact AlgHom.congr_fun
    (Ideal.Quotient.liftₐ_comp (leavittIdeal R E).asIdeal (liftDoubledAlgHom R C)
      (liftDoubledAlgHom_annihilates R C)) x

@[simp, grind =] theorem lift_vertex (C : CuntzKriegerFamily E A) (v : E) :
    lift R C (vertex R v) = C.vertex v := by
  rw [vertex_def, lift_mk, liftDoubledAlgHom_doubledVertexIdempotent]

@[simp, grind =] theorem lift_realArrow (C : CuntzKriegerFamily E A) {u v : E} (e : u ⟶ v) :
    lift R C (realArrow R e) = C.realArrow e := by
  rw [realArrow_def, lift_mk, liftDoubledAlgHom_doubledRealArrow]

@[simp, grind =] theorem lift_ghostArrow (C : CuntzKriegerFamily E A) {u v : E} (e : u ⟶ v) :
    lift R C (ghostArrow R e) = C.ghostArrow e := by
  rw [ghostArrow_def, lift_mk, liftDoubledAlgHom_doubledGhostArrow]

/-- Uniqueness of the universal lift out of `leavittPathAlgebra R E`. -/
theorem lift_unique (C : CuntzKriegerFamily E A) (φ : leavittPathAlgebra R E →ₐ[R] A)
    (hv : ∀ v : E, φ (vertex R v) = C.vertex v)
    (hx : ∀ {u v : E} (e : u ⟶ v), φ (realArrow R e) = C.realArrow e)
    (hy : ∀ {u v : E} (e : u ⟶ v), φ (ghostArrow R e) = C.ghostArrow e) : φ = lift R C :=
  algHom_ext (fun v ↦ (hv v).trans (lift_vertex R C v).symm)
    (fun e ↦ (hx e).trans (lift_realArrow R C e).symm)
    (fun e ↦ (hy e).trans (lift_ghostArrow R C e).symm)

@[simp] theorem lift_canonicalCKFamily :
    lift R (canonicalCKFamily R E) = AlgHom.id R (leavittPathAlgebra R E) :=
  (lift_unique R (canonicalCKFamily R E) (AlgHom.id R _)
    (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp)).symm

@[simp] theorem map_canonicalCKFamily (φ : leavittPathAlgebra R E →ₐ[R] A) :
    lift R ((canonicalCKFamily R E).map φ) = φ :=
  (lift_unique R _ φ (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp)).symm

end LiftConstruction

/-- Canonical universal equivalence `CuntzKriegerFamily E A ≃ (leavittPathAlgebra R E →ₐ[R] A)`. -/
noncomputable def liftEquiv (A : Type z) [Semiring A] [Algebra R A] :
    CuntzKriegerFamily E A ≃ (leavittPathAlgebra R E →ₐ[R] A) where
  toFun := lift R
  invFun φ := (canonicalCKFamily R E).map φ
  left_inv _ := CuntzKriegerFamily.ext_data (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp)
  right_inv φ := map_canonicalCKFamily R φ

@[simp] theorem liftEquiv_apply {A : Type z} [Semiring A] [Algebra R A]
    (C : CuntzKriegerFamily E A) : liftEquiv R E A C = lift R C := by rw [liftEquiv]; rfl

@[simp] theorem liftEquiv_symm_apply {A : Type z} [Semiring A] [Algebra R A]
    (φ : leavittPathAlgebra R E →ₐ[R] A) :
    (liftEquiv R E A).symm φ = (canonicalCKFamily R E).map φ := by rw [liftEquiv]; rfl

end GeneratorsAndUniversalRest

end LeavittPathAlgebra

end TauCeti
