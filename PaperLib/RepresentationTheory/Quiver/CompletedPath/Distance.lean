/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import PaperLib.RepresentationTheory.Quiver.AuxiliaryQuiver

import Mathlib.Algebra.Order.Ring.Pow

/-!
# Quiver Metrics, Return Distances, Adjacency and Return Matrices, and Circulant Step Quivers

This module develops combinatorial and metric invariants of directed quivers used in the
matrix-valued analysis of completed path algebras and potentials, proved unconditionally under
standard Lean axioms:

1. **Acyclicity and multiplicity predicates**:
   `Quiver.IsLoopless` (no self-loops), `Quiver.IsTwoAcyclic` (no loops or oriented `2`-cycles),
   and `Quiver.IsSimplyLaced` (at most one arrow between each ordered pair of vertices), together
   with their characterizations and the bridge `TauCeti.Quiver.IsAcyclic.isTwoAcyclic`.
2. **Extended directed distance and return distance**:
   the `ℕ∞`-valued shortest-path distance
   `Quiver.edist i j = ⨅ p : Quiver.Path i j, (p.length : ℕ∞)`,
   its basic metric and reachability API, monotonicity under prefunctors and arrow-cardinality
   dominance (`Quiver.edist_le_edist_of_card_le`), and the arrow return distance
   `Quiver.returnDist a = Quiver.edist j i` with uniform lower bounds `1 ≤ returnDist a` for
   loopless quivers and `2 ≤ returnDist a` for `2`-acyclic quivers.
3. **Adjacency and return-distance matrices**:
   `Quiver.arrowAdjMatrix` counting arrows `(i ⟶ j)` with row and column sums matching
   `outDegree` and `inDegree`, the extended exponential weight `Quiver.rhoPow` sending `⊤ ↦ 0`, and
   `Quiver.returnMatrix`, satisfying `returnMatrix Q ρ i j ≤ (ρ ^ 2 • arrowAdjMatrix Q ℝ) i j` for
   `2`-acyclic quivers and `returnMatrix Q ρ i j ≤ (ρ • arrowAdjMatrix Q ℝ) i j` for loopless
   quivers when `0 ≤ ρ ≤ 1`.
4. **Circulant step quivers**:
   `Quiver.CirculantStepQuiver n k` on `Fin n` (with equivalence to `ZMod n` for
   `[NeZero n]`) having arrows `i ⟶ i + s` for `s ∈ {1, ..., k}`, its regularity, `2`-acyclicity
   for `2 * k < n`, simple-lacedness for `k < n`, the exact closed-form return distance formula
   `(((n - s + k - 1) / k : ℕ) : ℕ∞)` for `0 < k < n`, and concrete `n = 9, k = 3` and
   `n = 10, k = 2` witnesses.

## Main definitions

* `Quiver.IsLoopless`, `Quiver.IsTwoAcyclic`, `Quiver.IsSimplyLaced`: local acyclicity and
  multiplicity predicates on quivers.
* `Quiver.edist`, `Quiver.returnDist`: `ℕ∞`-valued extended directed distance between vertices and
  return distance of an arrow.
* `Quiver.arrowAdjMatrix`, `Quiver.rhoPow`, `Quiver.returnMatrix`: adjacency matrix, extended
  exponential weight on `ℕ∞`, and return-distance matrix.
* `Quiver.CirculantStepQuiver`, `Quiver.CirculantStepQuiver.equivFin`,
  `Quiver.CirculantStepQuiver.equivZMod`, `Quiver.CirculantStepQuiver.arrow`: circulant step
  quivers on `Fin n` with forward steps `1, ..., k`.

## Main results

* `Quiver.isTwoAcyclic_iff_no_loops_no_two_cycles`, `Quiver.IsTwoAcyclic.isLoopless`,
  `TauCeti.Quiver.IsAcyclic.isTwoAcyclic`, `Quiver.isSimplyLaced_iff_isThin`: structural
  characterizations and implications among acyclicity and thinness predicates.
* `Quiver.edist_eq_zero_iff`, `Quiver.edist_triangle`, `Quiver.edist_eq_top_iff`,
  `Quiver.exists_path_length_eq_of_edist_eq_natCast`, `Prefunctor.edist_map_le`,
  `Quiver.edist_le_edist_of_card_le`, `Quiver.one_le_returnDist_of_isLoopless`,
  `Quiver.two_le_returnDist_of_isTwoAcyclic`: metric, functoriality, and return-distance bounds.
* `Quiver.sum_arrowAdjMatrix_eq_outDegree`, `Quiver.sum_arrowAdjMatrix_transpose_eq_inDegree`,
  `Quiver.returnMatrix_le_sq_smul_arrowAdjMatrix`, `Quiver.returnMatrix_le_smul_arrowAdjMatrix`:
  degree row/column sums and return-matrix dominance inequalities.
* `Quiver.isRegular_circulantStepQuiver`, `Quiver.isBalanced_circulantStepQuiver`,
  `Quiver.isSimplyLaced_circulantStepQuiver`, `Quiver.isTwoAcyclic_circulantStepQuiver`,
  `Quiver.returnDist_circulantStepQuiver`, `Quiver.returnDist_circulantStepQuiver_le_of_le`,
  `Quiver.sum_returnMatrix_circulantStepQuiver`: structural invariants and closed-form return
  distances for `CirculantStepQuiver`.

## References

* Harm Derksen and Jerzy Weyman, *An Introduction to Quiver Representations*, Graduate Studies in
  Mathematics, vol. 184, American Mathematical Society, 2017, doi:10.1090/gsm/184,
  ISBN 978-1-4704-2556-2.
* Harm Derksen, Jerzy Weyman, and Andrei Zelevinsky, *Quivers with potentials and their
  representations I: Mutations*, Selecta Mathematica **14** (2008), no. 1, 59–119,
  doi:10.1007/s00029-008-0057-9.
* Ralf Schiffler, *Quiver Representations*, CMS Books in Mathematics, Springer, 2014,
  doi:10.1007/978-3-319-09204-1, ISBN 978-3-319-09203-4.
* Wen Chang, QuanYu Tang, *Obstructions to Jacobi-Finiteness of Quivers with Potentials*,
  arXiv:2609.11200 (2026) (source licensed under CC BY 4.0).
-/

public section

universe u v w u₁ v₁ u₂ v₂

/-! ### Acyclicity and multiplicity predicates -/

namespace Quiver

section Predicates

variable (Q : Type u) [Quiver.{v} Q]

/-- A quiver is loopless if no vertex admits a self-loop `i ⟶ i`. -/
@[expose] def IsLoopless : Prop := ∀ i : Q, IsEmpty (i ⟶ i)

/-- Definitional unfolding of `Quiver.IsLoopless`. -/
theorem isLoopless_def : IsLoopless Q = ∀ i : Q, IsEmpty (i ⟶ i) := rfl

@[simp, grind =]
theorem isLoopless_iff : IsLoopless Q ↔ ∀ i : Q, IsEmpty (i ⟶ i) := Iff.rfl

/-- A quiver is `2`-acyclic if it contains neither loops nor oriented `2`-cycles. -/
@[expose] def IsTwoAcyclic : Prop := ∀ {i j : Q}, (i ⟶ j) → (j ⟶ i) → False

/-- Definitional unfolding of `Quiver.IsTwoAcyclic`. -/
theorem isTwoAcyclic_def : IsTwoAcyclic Q = ∀ {i j : Q}, (i ⟶ j) → (j ⟶ i) → False := rfl

@[simp, grind =]
theorem isTwoAcyclic_iff : IsTwoAcyclic Q ↔ ∀ {i j : Q}, (i ⟶ j) → (j ⟶ i) → False := Iff.rfl

/-- A quiver is simply laced if there is at most one arrow between any ordered pair of vertices. -/
@[expose] def IsSimplyLaced : Prop := ∀ i j : Q, Subsingleton (i ⟶ j)

/-- Definitional unfolding of `Quiver.IsSimplyLaced`. -/
theorem isSimplyLaced_def : IsSimplyLaced Q = ∀ i j : Q, Subsingleton (i ⟶ j) := rfl

@[simp, grind =]
theorem isSimplyLaced_iff : IsSimplyLaced Q ↔ ∀ i j : Q, Subsingleton (i ⟶ j) := Iff.rfl

variable {Q}

/-- A loopless quiver has no self-loop at any vertex. -/
theorem IsLoopless.isEmpty_hom_self (h : IsLoopless Q) (i : Q) : IsEmpty (i ⟶ i) := h i

/-- A loopless quiver admits no arrow from a vertex to itself. -/
theorem IsLoopless.not_hom_self (h : IsLoopless Q) {i : Q} (a : i ⟶ i) : False := (h i).false a

/-- Endpoints of an arrow in a loopless quiver are distinct. -/
theorem IsLoopless.ne_of_hom (h : IsLoopless Q) {i j : Q} (a : i ⟶ j) : i ≠ j := by
  rintro rfl
  exact h.not_hom_self a

/-- A quiver is `2`-acyclic if and only if it has no self-loops and no pairs of opposite arrows. -/
theorem isTwoAcyclic_iff_no_loops_no_two_cycles :
    IsTwoAcyclic Q ↔ (∀ i : Q, IsEmpty (i ⟶ i)) ∧ (∀ i j : Q, IsEmpty ((i ⟶ j) × (j ⟶ i))) := by
  refine ⟨fun h ↦ ⟨fun i ↦ ⟨fun a ↦ h a a⟩, fun i j ↦ ⟨fun p ↦ h p.1 p.2⟩⟩, ?_⟩
  rintro ⟨_, h2⟩ i j a b
  exact (h2 i j).false (a, b)

/-- Every `2`-acyclic quiver is loopless. -/
theorem IsTwoAcyclic.isLoopless (h : IsTwoAcyclic Q) : IsLoopless Q :=
  fun _ ↦ ⟨fun a ↦ h a a⟩

/-- In a `2`-acyclic quiver, an arrow `i ⟶ j` excludes every reverse arrow `j ⟶ i`. -/
theorem IsTwoAcyclic.isEmpty_hom_of_hom (h : IsTwoAcyclic Q) {i j : Q} (a : i ⟶ j) :
    IsEmpty (j ⟶ i) :=
  ⟨fun b ↦ h a b⟩

/-- A quiver is simply laced if and only if it is thin (`Quiver.IsThin`). -/
theorem isSimplyLaced_iff_isThin : IsSimplyLaced Q ↔ IsThin Q := Iff.rfl

end Predicates

end Quiver

namespace TauCeti.Quiver

/-- Every acyclic quiver in the sense of `TauCeti.Quiver.IsAcyclic` is `2`-acyclic. -/
theorem IsAcyclic.isTwoAcyclic {Q : Type u} [_root_.Quiver.{v} Q] (h : IsAcyclic Q) :
    _root_.Quiver.IsTwoAcyclic Q :=
  fun {_ _} a b ↦ (h.isEmpty_hom_of_path a.toPath).false b

end TauCeti.Quiver

/-! ### Extended directed distance and return distance -/

namespace Quiver

section Distance

variable {Q : Type u} [Quiver.{v} Q]

/-- The extended directed distance from `i` to `j` in a quiver `Q`: the infimum in `ℕ∞` of the
lengths of all directed paths from `i` to `j`, equal to `⊤` when `j` is not reachable from `i`. -/
@[expose] noncomputable def edist (i j : Q) : ℕ∞ :=
  ⨅ p : Path i j, (p.length : ℕ∞)

/-- Definitional unfolding of `Quiver.edist`. -/
theorem edist_def (i j : Q) : edist i j = ⨅ p : Path i j, (p.length : ℕ∞) := rfl

/-- The extended directed distance from `i` to `j` is at most the length of any directed path from
`i` to `j`. -/
theorem edist_le_length {i j : Q} (p : Path i j) : edist i j ≤ p.length :=
  iInf_le (fun p : Path i j ↦ (p.length : ℕ∞)) p

/-- The extended directed distance from `i` to `j` is `0` if and only if `i = j`. -/
@[simp]
theorem edist_eq_zero_iff {i j : Q} : edist i j = 0 ↔ i = j := by
  rw [edist_def, ENat.iInf_eq_zero]
  constructor
  · rintro ⟨p, hp⟩
    exact p.eq_of_length_zero (Nat.cast_eq_zero.mp hp)
  · rintro rfl
    exact ⟨Path.nil, rfl⟩

/-- The extended directed distance from a vertex to itself is `0`. -/
@[simp]
theorem edist_self (i : Q) : edist i i = 0 :=
  edist_eq_zero_iff.mpr rfl

/-- Distinct vertices have strictly positive extended directed distance. -/
theorem edist_pos_of_ne {i j : Q} (hne : i ≠ j) : 0 < edist i j :=
  pos_iff_ne_zero.mpr (edist_eq_zero_iff.not.mpr hne)

/-- If there is an arrow from `i` to `j`, then `edist i j ≤ 1`. -/
theorem edist_le_of_hom {i j : Q} (a : i ⟶ j) : edist i j ≤ 1 := by
  simpa using edist_le_length a.toPath

/-- If there is an arrow between distinct vertices `i` and `j`, then `edist i j = 1`. -/
theorem edist_eq_one_of_hom_of_ne {i j : Q} (a : i ⟶ j) (hne : i ≠ j) : edist i j = 1 :=
  le_antisymm (edist_le_of_hom a) (Order.one_le_iff_pos.mpr (edist_pos_of_ne hne))

/-- Lower-bound characterization of `Quiver.edist`: `d ≤ edist i j` if and only if every directed
path from `i` to `j` has length at least `d`. -/
theorem le_edist_iff {i j : Q} {d : ℕ∞} :
    d ≤ edist i j ↔ ∀ p : Path i j, d ≤ p.length := by
  simp [edist_def]

/-- The extended directed distance from `i` to `j` is `⊤` if and only if there is no directed path
from `i` to `j`. -/
theorem edist_eq_top_iff {i j : Q} : edist i j = ⊤ ↔ IsEmpty (Path i j) :=
  ENat.iInf_natCast_eq_top

/-- The extended directed distance from `i` to `j` is finite if and only if there exists a directed
path from `i` to `j`. -/
theorem edist_ne_top_iff {i j : Q} : edist i j ≠ ⊤ ↔ Nonempty (Path i j) :=
  ENat.iInf_natCast_ne_top

/-- The extended directed distance from `i` to `j` is finite if and only if `j` is reachable from
`i`. -/
theorem edist_ne_top_iff_reachable {i j : Q} : edist i j ≠ ⊤ ↔ Reachable i j :=
  edist_ne_top_iff

/-- Whenever `edist i j = (n : ℕ∞)`, there is a directed path from `i` to `j` of exact length
`n`. -/
theorem exists_path_length_eq_of_edist_eq_natCast {i j : Q} {n : ℕ} (h : edist i j = n) :
    ∃ p : Path i j, p.length = n := by
  obtain ⟨⟨p, hp⟩, -⟩ := ENat.iInf_eq_natCast_iff.mp h
  exact ⟨p, Nat.cast_injective hp⟩

/-- Whenever `edist i j ≠ ⊤`, there is a directed path from `i` to `j` realizing `edist i j`. -/
theorem exists_path_length_eq_edist_of_ne_top {i j : Q} (h : edist i j ≠ ⊤) :
    ∃ p : Path i j, (p.length : ℕ∞) = edist i j := by
  have : Nonempty (Path i j) := edist_ne_top_iff.mp h
  exact ENat.exists_eq_iInf (fun p : Path i j ↦ (p.length : ℕ∞))

/-- For `n : ℕ`, `edist i j ≤ n` holds if and only if there is a directed path from `i` to `j` of
length at most `n`. -/
theorem edist_le_iff_exists_path {i j : Q} {n : ℕ} :
    edist i j ≤ n ↔ ∃ p : Path i j, p.length ≤ n := by
  refine ⟨fun h ↦ ?_, fun ⟨p, hp⟩ ↦ (edist_le_length p).trans (Nat.cast_le.mpr hp)⟩
  obtain ⟨p, hp⟩ := exists_path_length_eq_edist_of_ne_top
    (ne_top_of_le_ne_top (ENat.natCast_ne_top n) h)
  exact ⟨p, Nat.cast_le.mp (hp.trans_le h)⟩

/-- **Directed triangle inequality**: `edist i k ≤ edist i j + edist j k`. -/
theorem edist_triangle (i j k : Q) : edist i k ≤ edist i j + edist j k := by
  rw [edist_def, edist_def]
  refine ENat.le_iInf_add_iInf fun p q ↦ ?_
  rw [← Nat.cast_add, ← Path.length_comp]
  exact edist_le_length (p.comp q)

/-- The return distance of an arrow `a : i ⟶ j`, defined as the extended directed distance
`edist j i` from its target back to its source. -/
@[expose] noncomputable def returnDist {i j : Q} (_ : i ⟶ j) : ℕ∞ := edist j i

/-- Definitional unfolding of `Quiver.returnDist`. -/
theorem returnDist_def {i j : Q} (a : i ⟶ j) : returnDist a = edist j i := rfl

/-- In a loopless quiver, every arrow has return distance at least `1`. -/
theorem one_le_returnDist_of_isLoopless (hQ : IsLoopless Q) {i j : Q} (a : i ⟶ j) :
    1 ≤ returnDist a :=
  Order.one_le_iff_pos.mpr (edist_pos_of_ne (hQ.ne_of_hom a).symm)

/-- In a `2`-acyclic quiver, every arrow has return distance at least `2`. -/
theorem two_le_returnDist_of_isTwoAcyclic (hQ : IsTwoAcyclic Q) {i j : Q} (a : i ⟶ j) :
    2 ≤ returnDist a := by
  rw [returnDist_def, le_edist_iff]
  intro p
  cases p with
  | nil => exact (hQ a a).elim
  | @cons k _ q b =>
    cases q with
    | nil => exact (hQ a b).elim
    | cons r _ =>
      exact_mod_cast (show 2 ≤ r.length + 1 + 1 by omega)

end Distance

end Quiver

namespace Prefunctor

/-- Prefunctors do not increase extended directed distance `Quiver.edist`. -/
theorem edist_map_le {Q₁ : Type u₁} [_root_.Quiver.{v₁} Q₁]
    {Q₂ : Type u₂} [_root_.Quiver.{v₂} Q₂] (F : Q₁ ⥤q Q₂) (i j : Q₁) :
    _root_.Quiver.edist (F.obj i) (F.obj j) ≤ _root_.Quiver.edist i j := by
  rw [_root_.Quiver.edist_def]
  refine le_iInf fun p ↦ ?_
  rw [← F.length_mapPath p]
  exact _root_.Quiver.edist_le_length (F.mapPath p)

end Prefunctor

namespace Quiver

section Comparison

/-- Dominance of `Quiver.edist` along any arrow-existence comparison between two quiver structures
on the same vertex type `V`. -/
theorem edist_le_edist_of_nonempty_hom {V : Type u} (q : Quiver.{v} V) (q' : Quiver.{w} V)
    (h : ∀ i j : V, Nonempty (@Hom V q' i j) → Nonempty (@Hom V q i j)) (i j : V) :
    @edist V q i j ≤ @edist V q' i j := by
  classical
  let F : @Prefunctor V q' V q :=
    @Prefunctor.mk V q' V q id fun {x y} a ↦ Classical.choice (h x y ⟨a⟩)
  exact @Prefunctor.edist_map_le V q' V q F i j

/-- If two quiver structures on the same vertex type `V` have finite arrow types and every ordered
pair of vertices has at least as many arrows in `q` as in `q'`, then `edist` in `q` is at most
`edist` in `q'`. -/
theorem edist_le_edist_of_card_le {V : Type u} (q : Quiver.{v} V) (q' : Quiver.{w} V)
    [hfin : ∀ i j : V, Fintype (@Hom V q i j)]
    [hfin' : ∀ i j : V, Fintype (@Hom V q' i j)]
    (hcard : ∀ i j : V,
      @Fintype.card (@Hom V q' i j) (hfin' i j) ≤ @Fintype.card (@Hom V q i j) (hfin i j))
    (i j : V) :
    @edist V q i j ≤ @edist V q' i j := by
  refine edist_le_edist_of_nonempty_hom q q' (fun x y ⟨a⟩ ↦ ?_) i j
  have hpos' : 0 < @Fintype.card (@Hom V q' x y) (hfin' x y) :=
    (@Fintype.card_pos_iff _ (hfin' x y)).mpr ⟨a⟩
  have hpos : 0 < @Fintype.card (@Hom V q x y) (hfin x y) := hpos'.trans_le (hcard x y)
  exact (@Fintype.card_pos_iff _ (hfin x y)).mp hpos

end Comparison

end Quiver

/-! ### Adjacency matrices, exponential weight, and return-distance matrices -/

namespace Quiver

section Matrices

open Matrix

/-- The adjacency matrix of a locally finite quiver `Q` over `R`: entry `(i, j)` is the number of
arrows from `i` to `j`. -/
@[expose] def arrowAdjMatrix (Q : Type u) [Quiver.{v} Q] (R : Type*) [NatCast R]
    [∀ i j : Q, Fintype (i ⟶ j)] : Matrix Q Q R :=
  Matrix.of fun i j ↦ (Fintype.card (i ⟶ j) : R)

/-- Evaluation of `Quiver.arrowAdjMatrix` at `(i, j)`. -/
@[simp, grind =]
theorem arrowAdjMatrix_apply (Q : Type u) [Quiver.{v} Q] (R : Type*) [NatCast R]
    [∀ i j : Q, Fintype (i ⟶ j)] (i j : Q) :
    arrowAdjMatrix Q R i j = (Fintype.card (i ⟶ j) : R) := rfl

/-- The `i`-th row sum of `Quiver.arrowAdjMatrix Q R` equals the out-degree of `i`. -/
theorem sum_arrowAdjMatrix_eq_outDegree {Q : Type u} [Quiver.{v} Q] [Fintype Q]
    [∀ i j : Q, Fintype (i ⟶ j)] (R : Type*) [AddCommMonoidWithOne R] (i : Q) :
    ∑ j : Q, arrowAdjMatrix Q R i j = (outDegree Q i : R) := by
  rw [outDegree_def, Nat.card_eq_fintype_card, Fintype.card_sigma, Nat.cast_sum]
  rfl

/-- The `j`-th row sum of `(Quiver.arrowAdjMatrix Q R)ᵀ` equals the in-degree of `j`. -/
theorem sum_arrowAdjMatrix_transpose_eq_inDegree {Q : Type u} [Quiver.{v} Q] [Fintype Q]
    [∀ i j : Q, Fintype (i ⟶ j)] (R : Type*) [AddCommMonoidWithOne R] (j : Q) :
    ∑ i : Q, (arrowAdjMatrix Q R)ᵀ j i = (inDegree Q j : R) := by
  rw [inDegree_def, Nat.card_eq_fintype_card, Fintype.card_sigma, Nat.cast_sum]
  simp [arrowAdjMatrix_apply]

/-- Every entry of `Quiver.arrowAdjMatrix Q R` for a simply laced quiver is at most `1`. -/
theorem arrowAdjMatrix_le_one_of_isSimplyLaced {Q : Type u} [Quiver.{v} Q]
    [∀ i j : Q, Fintype (i ⟶ j)] (hQ : IsSimplyLaced Q)
    (R : Type*) [AddMonoidWithOne R] [PartialOrder R] [ZeroLEOneClass R] (i j : Q) :
    arrowAdjMatrix Q R i j ≤ 1 := by
  rw [arrowAdjMatrix_apply]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp
      (Fintype.card_le_one_iff_subsingleton.mpr (hQ i j)) with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Every diagonal entry of `Quiver.arrowAdjMatrix Q R` for a loopless quiver is `0`. -/
theorem arrowAdjMatrix_apply_self_eq_zero_of_isLoopless {Q : Type u} [Quiver.{v} Q]
    [∀ i j : Q, Fintype (i ⟶ j)] (hQ : IsLoopless Q) (R : Type*) [AddMonoidWithOne R] (i : Q) :
    arrowAdjMatrix Q R i i = 0 := by
  rw [arrowAdjMatrix_apply, Fintype.card_eq_zero_iff.mpr (hQ i), Nat.cast_zero]

/-- The diagonal of `Quiver.arrowAdjMatrix Q R` for a loopless quiver vanishes. -/
theorem arrowAdjMatrix_diag_eq_zero_of_isLoopless {Q : Type u} [Quiver.{v} Q]
    [∀ i j : Q, Fintype (i ⟶ j)] (hQ : IsLoopless Q) (R : Type*) [AddMonoidWithOne R] :
    (arrowAdjMatrix Q R).diag = 0 := by
  ext i
  exact arrowAdjMatrix_apply_self_eq_zero_of_isLoopless hQ R i

/-- The extended exponential `d ↦ ρ ^ d` on `ℕ∞`, with `rhoPow ρ ⊤ = 0`. -/
@[expose] def rhoPow (ρ : ℝ) (d : ℕ∞) : ℝ :=
  d.recTopCoe 0 fun n : ℕ ↦ ρ ^ n

@[simp, grind =]
theorem rhoPow_coe (ρ : ℝ) (n : ℕ) : rhoPow ρ n = ρ ^ n := rfl

@[simp, grind =]
theorem rhoPow_top (ρ : ℝ) : rhoPow ρ ⊤ = 0 := rfl

@[simp]
theorem rhoPow_zero (ρ : ℝ) : rhoPow ρ 0 = 1 :=
  (rhoPow_coe ρ 0).trans (pow_zero ρ)

@[simp]
theorem rhoPow_one (ρ : ℝ) : rhoPow ρ 1 = ρ :=
  (rhoPow_coe ρ 1).trans (pow_one ρ)

/-- `rhoPow ρ` is nonnegative whenever `0 ≤ ρ`. -/
theorem rhoPow_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (d : ℕ∞) : 0 ≤ rhoPow ρ d := by
  cases d with
  | top => simp
  | coe n => exact (rhoPow_coe ρ n).symm ▸ pow_nonneg hρ n

/-- `rhoPow ρ` is antitone on `ℕ∞` whenever `0 ≤ ρ ≤ 1`. -/
theorem rhoPow_antitone {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) {a b : ℕ∞} (hab : a ≤ b) :
    rhoPow ρ b ≤ rhoPow ρ a := by
  cases b with
  | top =>
    rw [rhoPow_top]
    exact rhoPow_nonneg hρ₀ a
  | coe m =>
    cases a with
    | top => exact absurd hab (not_le_of_gt (ENat.natCast_lt_top m))
    | coe n =>
      rw [rhoPow_coe, rhoPow_coe]
      exact pow_le_pow_of_le_one hρ₀ hρ₁ (Nat.cast_le.mp hab)

/-- `rhoPow ρ` turns addition in `ℕ∞` into multiplication in `ℝ`. -/
theorem rhoPow_add (ρ : ℝ) (a b : ℕ∞) :
    rhoPow ρ (a + b) = rhoPow ρ a * rhoPow ρ b := by
  cases a with
  | top => simp
  | coe m =>
    cases b with
    | top => simp
    | coe n =>
      rw [← ENat.natCast_add, rhoPow_coe, rhoPow_coe, rhoPow_coe, pow_add]

/-- The return-distance matrix of a locally finite quiver `Q` at parameter `ρ : ℝ`, whose
`(i, j)`-entry is `∑ a : i ⟶ j, rhoPow ρ (returnDist a)`. -/
@[expose] noncomputable def returnMatrix (Q : Type u) [Quiver.{v} Q] [∀ i j : Q, Fintype (i ⟶ j)]
    (ρ : ℝ) : Matrix Q Q ℝ :=
  Matrix.of fun i j ↦ ∑ a : i ⟶ j, rhoPow ρ (returnDist a)

/-- Evaluation of `Quiver.returnMatrix` at `(i, j)`. -/
@[simp, grind =]
theorem returnMatrix_apply (Q : Type u) [Quiver.{v} Q] [∀ i j : Q, Fintype (i ⟶ j)]
    (ρ : ℝ) (i j : Q) :
    returnMatrix Q ρ i j = ∑ a : i ⟶ j, rhoPow ρ (returnDist a) := rfl

/-- Because `returnDist a = edist j i` depends only on the endpoints of `a : i ⟶ j`, each entry of
`returnMatrix Q ρ` factors as the arrow multiplicity times `rhoPow ρ (edist j i)`. -/
theorem returnMatrix_apply_eq_card_mul (Q : Type u) [Quiver.{v} Q] [∀ i j : Q, Fintype (i ⟶ j)]
    (ρ : ℝ) (i j : Q) :
    returnMatrix Q ρ i j = (Fintype.card (i ⟶ j) : ℝ) * rhoPow ρ (edist j i) := by
  rw [returnMatrix_apply]
  have hconst : ∀ a : i ⟶ j, rhoPow ρ (returnDist a) = rhoPow ρ (edist j i) := fun _ ↦ rfl
  simp [hconst]

/-- Entrywise nonnegativity of `Quiver.returnMatrix Q ρ` for `0 ≤ ρ`. -/
theorem returnMatrix_nonneg (Q : Type u) [Quiver.{v} Q] [∀ i j : Q, Fintype (i ⟶ j)]
    {ρ : ℝ} (hρ : 0 ≤ ρ) (i j : Q) :
    0 ≤ returnMatrix Q ρ i j := by
  rw [returnMatrix_apply]
  exact Finset.sum_nonneg fun a _ ↦ rhoPow_nonneg hρ (returnDist a)

/-- For a `2`-acyclic quiver and `0 ≤ ρ ≤ 1`, the return-distance matrix is bounded entrywise by
`ρ ^ 2 • arrowAdjMatrix Q ℝ`. -/
theorem returnMatrix_le_sq_smul_arrowAdjMatrix {Q : Type u} [Quiver.{v} Q]
    [∀ i j : Q, Fintype (i ⟶ j)] (hQ : IsTwoAcyclic Q) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (i j : Q) :
    returnMatrix Q ρ i j ≤ (ρ ^ 2 • arrowAdjMatrix Q ℝ) i j := by
  rw [returnMatrix_apply, Matrix.smul_apply, arrowAdjMatrix_apply, smul_eq_mul]
  calc ∑ a : i ⟶ j, rhoPow ρ (returnDist a)
      ≤ ∑ _ : i ⟶ j, ρ ^ 2 := Finset.sum_le_sum fun a _ ↦
        (rhoPow_antitone hρ₀ hρ₁ (two_le_returnDist_of_isTwoAcyclic hQ a)).trans_eq (rhoPow_coe ρ 2)
    _ = (Fintype.card (i ⟶ j) : ℝ) * ρ ^ 2 := by simp
    _ = ρ ^ 2 * (Fintype.card (i ⟶ j) : ℝ) := mul_comm _ _

/-- For a loopless quiver and `0 ≤ ρ ≤ 1`, the return-distance matrix is bounded entrywise by
`ρ • arrowAdjMatrix Q ℝ`. -/
theorem returnMatrix_le_smul_arrowAdjMatrix {Q : Type u} [Quiver.{v} Q]
    [∀ i j : Q, Fintype (i ⟶ j)] (hQ : IsLoopless Q) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (i j : Q) :
    returnMatrix Q ρ i j ≤ (ρ • arrowAdjMatrix Q ℝ) i j := by
  rw [returnMatrix_apply, Matrix.smul_apply, arrowAdjMatrix_apply, smul_eq_mul]
  calc ∑ a : i ⟶ j, rhoPow ρ (returnDist a)
      ≤ ∑ _ : i ⟶ j, ρ := Finset.sum_le_sum fun a _ ↦
        (rhoPow_antitone hρ₀ hρ₁ (one_le_returnDist_of_isLoopless hQ a)).trans_eq (rhoPow_one ρ)
    _ = (Fintype.card (i ⟶ j) : ℝ) * ρ := by simp
    _ = ρ * (Fintype.card (i ⟶ j) : ℝ) := mul_comm _ _

end Matrices

end Quiver

/-! ### Circulant step quivers -/

namespace Quiver

/-- The circulant step quiver on `n` vertices (`Fin n`) with forward step sizes `1, ..., k`:
arrows from `i` to `j` are indices `s : Fin k` satisfying `(i.val + (s.1 + 1)) % n = j.val`. -/
@[ext, nolint unusedArguments]
structure CirculantStepQuiver (n k : ℕ) : Type where
  /-- The underlying vertex residue in `Fin n`. -/
  val : Fin n

/-- Decidable equality on `CirculantStepQuiver n k`, exposed for downstream `decide` proofs. -/
instance instDecidableEqCirculantStepQuiver {n k : ℕ} :
    DecidableEq (CirculantStepQuiver n k) :=
  fun a b ↦
    if h : a.val = b.val then
      isTrue (CirculantStepQuiver.ext h)
    else
      isFalse (fun hab ↦ h (congrArg CirculantStepQuiver.val hab))

namespace CirculantStepQuiver

/-- Equivalence between vertices of `CirculantStepQuiver n k` and `Fin n`. -/
@[expose, simps]
def equivFin (n k : ℕ) : CirculantStepQuiver n k ≃ Fin n :=
  ⟨val, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Equivalence between vertices of `CirculantStepQuiver n k` and `ZMod n` when `[NeZero n]`. -/
@[expose, simps!]
def equivZMod (n k : ℕ) [NeZero n] : CirculantStepQuiver n k ≃ ZMod n :=
  (equivFin n k).trans (ZMod.finEquiv n).toEquiv

instance instFintype (n k : ℕ) : Fintype (CirculantStepQuiver n k) :=
  Fintype.ofEquiv (Fin n) (equivFin n k).symm

@[simp, grind =]
theorem card_circulantStepQuiver (n k : ℕ) :
    Fintype.card (CirculantStepQuiver n k) = n := by
  rw [Fintype.card_congr (equivFin n k), Fintype.card_fin]

instance instQuiver (n k : ℕ) : _root_.Quiver.{0} (CirculantStepQuiver n k) where
  Hom i j := {s : Fin k // ((i.val : ℕ) + (s.val + 1)) % n = j.val}

instance instDecidableEqHom {n k : ℕ} (i j : CirculantStepQuiver n k) :
    DecidableEq (i ⟶ j) :=
  inferInstanceAs (DecidableEq {s : Fin k // ((i.val : ℕ) + (s.val + 1)) % n = j.val})

instance instFintypeHom {n k : ℕ} (i j : CirculantStepQuiver n k) :
    Fintype (i ⟶ j) :=
  inferInstanceAs (Fintype {s : Fin k // ((i.val : ℕ) + (s.val + 1)) % n = j.val})

/-- Construct the outgoing step arrow at vertex `i` of step length `s.1 + 1`. -/
@[expose] def arrow {n k : ℕ} (hn : 0 < n) (i : CirculantStepQuiver n k) (s : Fin k) :
    i ⟶ ⟨⟨((i.val : ℕ) + (s.val + 1)) % n, Nat.mod_lt _ hn⟩⟩ :=
  ⟨s, rfl⟩

/-- Bijection between outgoing arrows at `i` in `CirculantStepQuiver n k` and `Fin k`. -/
private def starEquiv {n k : ℕ} (hn : 0 < n) (i : CirculantStepQuiver n k) :
    _root_.Quiver.Star i ≃ Fin k where
  toFun x := x.2.val
  invFun s := ⟨⟨⟨((i.val : ℕ) + (s.val + 1)) % n, Nat.mod_lt _ hn⟩⟩, ⟨s, rfl⟩⟩
  left_inv := by
    rintro ⟨⟨⟨j, hj⟩⟩, ⟨s, hs⟩⟩
    dsimp only at hs
    subst hs
    rfl
  right_inv _ := rfl

private theorem mod_add_sub_mod_cancel {i r n : ℕ} (hi : i < n) (hr : r < n) :
    ((i + r) % n + n - r) % n = i := by
  by_cases hlt : i + r < n
  · rw [Nat.mod_eq_of_lt hlt, show i + r + n - r = i + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hi]
  · have hir : (i + r) % n = i + r - n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hir, show i + r - n + n - r = i by omega, Nat.mod_eq_of_lt hi]

/-- Bijection between incoming arrows into `j` in `CirculantStepQuiver n k` and `Fin k`. -/
private def costarEquiv {n k : ℕ} (hn : 0 < n) (j : CirculantStepQuiver n k) :
    _root_.Quiver.Costar j ≃ Fin k where
  toFun x := x.2.val
  invFun s :=
    ⟨⟨⟨((j.val : ℕ) + n - (s.val + 1) % n) % n, Nat.mod_lt _ hn⟩⟩,
      ⟨s, by
        have hr : (s.val + 1) % n < n := Nat.mod_lt _ hn
        have hj : (j.val : ℕ) < n := j.val.isLt
        rw [Nat.add_mod (((j.val : ℕ) + n - (s.val + 1) % n) % n) (s.val + 1) n, Nat.mod_mod,
          Nat.mod_add_mod, Nat.sub_add_cancel (by omega), Nat.add_mod_right,
          Nat.mod_eq_of_lt hj]⟩⟩
  left_inv := by
    rintro ⟨⟨⟨i, hi⟩⟩, ⟨s, hs⟩⟩
    dsimp only at hs
    ext
    · dsimp only
      rw [← hs, Nat.add_mod i (s.val + 1) n, Nat.mod_eq_of_lt hi]
      exact mod_add_sub_mod_cancel hi (Nat.mod_lt _ hn)
    · rfl
  right_inv _ := rfl

end CirculantStepQuiver

/-- Every circulant step quiver `CirculantStepQuiver n k` with `0 < n` is `k`-regular. -/
theorem isRegular_circulantStepQuiver {n k : ℕ} (hn : 0 < n) :
    _root_.Quiver.IsRegular (CirculantStepQuiver n k) k := by
  rw [_root_.Quiver.isRegular_iff]
  intro x
  refine ⟨?_, ?_⟩
  · rw [_root_.Quiver.inDegree_def, Nat.card_congr (CirculantStepQuiver.costarEquiv hn x),
      Nat.card_eq_fintype_card, Fintype.card_fin]
  · rw [_root_.Quiver.outDegree_def, Nat.card_congr (CirculantStepQuiver.starEquiv hn x),
      Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Every circulant step quiver `CirculantStepQuiver n k` with `0 < n` is balanced. -/
theorem isBalanced_circulantStepQuiver {n k : ℕ} (hn : 0 < n) :
    _root_.Quiver.IsBalanced (CirculantStepQuiver n k) :=
  (isRegular_circulantStepQuiver hn).isBalanced

/-- `CirculantStepQuiver n k` is simply laced whenever `k < n`. -/
theorem isSimplyLaced_circulantStepQuiver {n k : ℕ} (hn : k < n) :
    _root_.Quiver.IsSimplyLaced (CirculantStepQuiver n k) := by
  intro i j
  refine ⟨fun a b ↦ ?_⟩
  have ha := a.property
  have hb := b.property
  have hai : a.val.val < k := a.val.isLt
  have hbi : b.val.val < k := b.val.isLt
  have hmod : ((i.val : ℕ) + (a.val.val + 1)) % n = ((i.val : ℕ) + (b.val.val + 1)) % n :=
      ha.trans hb.symm
  have hdiv : ∀ {x y : ℕ}, y < k → x ≤ y →
      ((i.val : ℕ) + (x + 1)) % n = ((i.val : ℕ) + (y + 1)) % n → x = y := by
    intro x y hy hxy hxyMod
    have h0 : y - x < n := by omega
    have hq1 := Nat.div_add_mod ((i.val : ℕ) + (x + 1)) n
    have hq2 := Nat.div_add_mod ((i.val : ℕ) + (y + 1)) n
    have hdvd : n ∣ (y - x) := by
      refine ⟨((i.val : ℕ) + (y + 1)) / n - ((i.val : ℕ) + (x + 1)) / n, ?_⟩
      rw [Nat.mul_sub_left_distrib]
      omega
    have hz : y - x = 0 := Nat.eq_zero_of_dvd_of_lt hdvd h0
    omega
  apply Subtype.ext
  apply Fin.ext
  rcases le_total a.val.val b.val.val with hab | hba
  · exact hdiv hbi hab hmod
  · exact (hdiv hai hba hmod.symm).symm

/-- `CirculantStepQuiver n k` is `2`-acyclic whenever `2 * k < n`. -/
theorem isTwoAcyclic_circulantStepQuiver {n k : ℕ} (hn : 2 * k < n) :
    _root_.Quiver.IsTwoAcyclic (CirculantStepQuiver n k) := by
  intro i j a b
  have ha := a.property
  have hb := b.property
  have := i.val.isLt
  have hsum : ((i.val : ℕ) + ((a.val.val + 1) + (b.val.val + 1))) % n = (i.val : ℕ) := by
    rw [← Nat.add_assoc, ← Nat.mod_add_mod, ha, hb]
  set d := (a.val.val + 1) + (b.val.val + 1)
  have hd_pos : 0 < d := by omega
  have hd_lt : d < n := by
    have := a.val.isLt
    have := b.val.isLt
    omega
  by_cases hlt : (i.val : ℕ) + d < n
  · rw [Nat.mod_eq_of_lt hlt] at hsum
    omega
  · have hlt2 : (i.val : ℕ) + d < n + n := by omega
    have hsub : ((i.val : ℕ) + d) % n = (i.val : ℕ) + d - n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hsub] at hsum
    omega

section ReturnDist

/-- Total step sum along a path in `CirculantStepQuiver n k`. -/
private def pathTotalStep {n k : ℕ} :
    ∀ {u v : CirculantStepQuiver n k}, _root_.Quiver.Path u v → ℕ
  | _, _, .nil => 0
  | _, _, .cons p a => pathTotalStep p + (a.val.val + 1)

@[simp]
private theorem pathTotalStep_nil {n k : ℕ} (u : CirculantStepQuiver n k) :
    pathTotalStep (_root_.Quiver.Path.nil : _root_.Quiver.Path u u) = 0 := by
  simp [pathTotalStep]

@[simp]
private theorem pathTotalStep_cons {n k : ℕ} {u v w : CirculantStepQuiver n k}
    (p : _root_.Quiver.Path u v) (a : v ⟶ w) :
    pathTotalStep (p.cons a) = pathTotalStep p + (a.val.val + 1) := by
  simp [pathTotalStep]

private theorem length_cast {Q : Type u} [_root_.Quiver.{v} Q] {u v v' : Q} (hv : v = v')
    (p : _root_.Quiver.Path u v) : (hv ▸ p).length = p.length := by
  subst hv
  rfl

private theorem val_add_pathTotalStep_mod {n k : ℕ} {u v : CirculantStepQuiver n k}
    (p : _root_.Quiver.Path u v) :
    ((u.val : ℕ) + pathTotalStep p) % n = v.val := by
  induction p with
  | nil =>
    rw [pathTotalStep_nil, Nat.add_zero]
    exact Nat.mod_eq_of_lt u.val.isLt
  | cons q a ih =>
    rw [pathTotalStep_cons, ← Nat.add_assoc, ← Nat.mod_add_mod, ih]
    exact a.property

private theorem pathTotalStep_le_mul_length {n k : ℕ} {u v : CirculantStepQuiver n k}
    (p : _root_.Quiver.Path u v) :
    pathTotalStep p ≤ k * p.length := by
  induction p with
  | nil => simp
  | cons q a ih =>
    have ha : a.val.val + 1 ≤ k := a.val.isLt
    rw [pathTotalStep_cons, _root_.Quiver.Path.length_cons, Nat.mul_succ]
    omega

private theorem exists_path_add_length_eq {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    ∀ (D : ℕ) (u : CirculantStepQuiver n k),
      ∃ p : _root_.Quiver.Path u ⟨⟨((u.val : ℕ) + D) % n, Nat.mod_lt _ hn⟩⟩,
        p.length = (D + k - 1) / k := by
  intro D
  induction D using Nat.strong_induction_on with
  | ind D ih =>
    intro u
    -- Step 1: base cases `D = 0` (empty path) and `0 < D ≤ k` (single step arrow).
    by_cases hD0 : D = 0
    · subst hD0
      have hdiv : (0 + k - 1) / k = 0 := Nat.div_eq_of_lt (by omega)
      have heq : u =
          (⟨⟨((u.val : ℕ) + 0) % n, Nat.mod_lt _ hn⟩⟩ : CirculantStepQuiver n k) := by
        ext
        simp [Nat.mod_eq_of_lt u.val.isLt]
      refine ⟨heq ▸ (_root_.Quiver.Path.nil : _root_.Quiver.Path u u), ?_⟩
      rw [length_cast heq, hdiv]
      rfl
    · by_cases hDk : D ≤ k
      · have hs : D - 1 < k := by omega
        let a := CirculantStepQuiver.arrow hn u ⟨D - 1, hs⟩
        have heq : (⟨⟨((u.val : ℕ) + ((⟨D - 1, hs⟩ : Fin k).val + 1)) % n,
            Nat.mod_lt _ hn⟩⟩ : CirculantStepQuiver n k) =
            ⟨⟨((u.val : ℕ) + D) % n, Nat.mod_lt _ hn⟩⟩ := by
          ext
          dsimp only
          congr 2
          omega
        refine ⟨heq ▸ a.toPath, ?_⟩
        have hdiv : (D + k - 1) / k = 1 := le_antisymm
          (Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega)))
          ((Nat.le_div_iff_mul_le hk).mpr (by omega))
        rw [length_cast heq, _root_.Quiver.Path.length_toPath, hdiv]
      · -- Step 2: greedy step of maximal length `k` followed by inductive path for `D - k`.
        let u' : CirculantStepQuiver n k := ⟨⟨((u.val : ℕ) + k) % n, Nat.mod_lt _ hn⟩⟩
        have hklt : k - 1 < k := by omega
        let a := CirculantStepQuiver.arrow hn u ⟨k - 1, hklt⟩
        have heq1 : (⟨⟨((u.val : ℕ) + ((⟨k - 1, hklt⟩ : Fin k).val + 1)) % n,
            Nat.mod_lt _ hn⟩⟩ : CirculantStepQuiver n k) = u' := by
          ext
          dsimp only [u']
          congr 2
          omega
        obtain ⟨q, hqlen⟩ := ih (D - k) (by omega) u'
        have heq2 : (⟨⟨((u'.val : ℕ) + (D - k)) % n, Nat.mod_lt _ hn⟩⟩ :
            CirculantStepQuiver n k) = ⟨⟨((u.val : ℕ) + D) % n, Nat.mod_lt _ hn⟩⟩ := by
          ext
          dsimp only [u']
          rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_sub_cancel' (by omega)]
        refine ⟨heq2 ▸ (heq1 ▸ a.toPath).comp q, ?_⟩
        rw [length_cast heq2, _root_.Quiver.Path.length_comp, length_cast heq1,
          _root_.Quiver.Path.length_toPath, hqlen]
        rw [show D - k + k - 1 = D - 1 by omega,
          show D + k - 1 = (D - 1) + k by omega, Nat.add_div_right _ hk, Nat.add_comm]

/-- Exact return distance formula for arrows in `CirculantStepQuiver n k` when `0 < k < n`:
an arrow `a : i ⟶ j` of step `s = a.1.1 + 1` has return distance `⌈(n - s) / k⌉`, written as
`(n - s + k - 1) / k`. -/
theorem returnDist_circulantStepQuiver {n k : ℕ} (hk : 0 < k) (hn : k < n)
    {i j : CirculantStepQuiver n k} (a : i ⟶ j) :
    _root_.Quiver.returnDist a = (((n - (a.val.val + 1) + k - 1) / k : ℕ) : ℕ∞) := by
  set s := a.val.val + 1
  have ha2 : ((i.val : ℕ) + s) % n = j.val := a.property
  have hs_pos : 0 < s := Nat.succ_pos _
  have := a.val.isLt
  have hn0 : 0 < n := hk.trans hn
  rw [_root_.Quiver.returnDist_def]
  refine le_antisymm ?_ ?_
  · -- Step 1: upper bound via greedy return path of total offset `n - s`.
    obtain ⟨p, hp⟩ := exists_path_add_length_eq hn0 hk (n - s) j
    have hdest : ((j.val : ℕ) + (n - s)) % n = i.val := by
      rw [← ha2, Nat.mod_add_mod, Nat.add_assoc, Nat.add_sub_cancel' (by omega),
        Nat.add_mod_right, Nat.mod_eq_of_lt i.val.isLt]
    have heq : (⟨⟨((j.val : ℕ) + (n - s)) % n, Nat.mod_lt _ hn0⟩⟩ :
        CirculantStepQuiver n k) = i := by
      ext
      exact hdest
    exact (_root_.Quiver.edist_le_length (heq ▸ p)).trans_eq
      (congrArg Nat.cast ((length_cast heq p).trans hp))
  · -- Step 2: lower bound from `n ∣ s + pathTotalStep p` and `pathTotalStep p ≤ k * p.length`.
    rw [_root_.Quiver.le_edist_iff]
    intro p
    have hpmod : ((i.val : ℕ) + (s + pathTotalStep p)) % n = i.val := by
      rw [← Nat.add_assoc, ← Nat.mod_add_mod, ha2]
      exact val_add_pathTotalStep_mod p
    have hdvd : n ∣ s + pathTotalStep p := by
      set y := s + pathTotalStep p
      have hq := Nat.div_add_mod ((i.val : ℕ) + y) n
      rw [hpmod] at hq
      exact ⟨((i.val : ℕ) + y) / n, by omega⟩
    have hny : n ≤ s + pathTotalStep p := Nat.le_of_dvd (by omega) hdvd
    have hD : n - s ≤ k * p.length :=
      (Nat.sub_le_iff_le_add'.mpr hny).trans (pathTotalStep_le_mul_length p)
    have hlt : n - s + k - 1 < k * (p.length + 1) := by
      rw [Nat.mul_succ]
      omega
    exact_mod_cast Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul hlt)

/-- Monotonicity of return distances in `n` for fixed step `s` and bound `k`. -/
theorem returnDist_circulantStepQuiver_le_of_le {n₁ n₂ k : ℕ} (hk : 0 < k) (hn₁ : k < n₁)
    (hle : n₁ ≤ n₂) {i₁ j₁ : CirculantStepQuiver n₁ k} (a₁ : i₁ ⟶ j₁)
    {i₂ j₂ : CirculantStepQuiver n₂ k} (a₂ : i₂ ⟶ j₂) (hstep : a₁.val = a₂.val) :
    _root_.Quiver.returnDist a₁ ≤ _root_.Quiver.returnDist a₂ := by
  have hn₂ : k < n₂ := hn₁.trans_le hle
  rw [returnDist_circulantStepQuiver hk hn₁ a₁, returnDist_circulantStepQuiver hk hn₂ a₂]
  have := congrArg Fin.val hstep
  exact_mod_cast Nat.div_le_div_right (by omega)

/-- For `0 < k < n`, the `i`-th row sum of the return-distance matrix of
`CirculantStepQuiver n k` equals `∑ s : Fin k, ρ ^ ((n - (s.1 + 1) + k - 1) / k)`. -/
theorem sum_returnMatrix_circulantStepQuiver {n k : ℕ} (hk : 0 < k) (hn : k < n)
    (ρ : ℝ) (i : CirculantStepQuiver n k) :
    ∑ j : CirculantStepQuiver n k,
        _root_.Quiver.returnMatrix (CirculantStepQuiver n k) ρ i j =
      ∑ s : Fin k, ρ ^ ((n - (s.val + 1) + k - 1) / k) := by
  have hn0 : 0 < n := hk.trans hn
  simp only [_root_.Quiver.returnMatrix_apply]
  rw [← Fintype.sum_sigma (α := fun j : CirculantStepQuiver n k ↦ i ⟶ j)
    (f := fun x ↦ _root_.Quiver.rhoPow ρ (_root_.Quiver.returnDist x.2))]
  refine Fintype.sum_equiv (CirculantStepQuiver.starEquiv hn0 i) _ _ fun x ↦ ?_
  change _root_.Quiver.rhoPow ρ (_root_.Quiver.returnDist x.2) =
    ρ ^ ((n - (x.2.val.val + 1) + k - 1) / k)
  rw [returnDist_circulantStepQuiver hk hn x.2, _root_.Quiver.rhoPow_coe]

end ReturnDist

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete witness for `n = 9, k = 3`: `CirculantStepQuiver 9 3` is nontrivial, `2`-acyclic,
simply laced, `3`-regular, and its arrows of steps `1, 2, 3` have return distances `3, 3, 2`. -/
theorem circulantStepQuiver_nine_three_returnDist :
    Nontrivial (CirculantStepQuiver 9 3) ∧
      _root_.Quiver.IsTwoAcyclic (CirculantStepQuiver 9 3) ∧
      _root_.Quiver.IsSimplyLaced (CirculantStepQuiver 9 3) ∧
      _root_.Quiver.IsRegular (CirculantStepQuiver 9 3) 3 ∧
      (∀ {i j : CirculantStepQuiver 9 3} (a : i ⟶ j),
        (a.val = 0 → _root_.Quiver.returnDist a = 3) ∧
        (a.val = 1 → _root_.Quiver.returnDist a = 3) ∧
        (a.val = 2 → _root_.Quiver.returnDist a = 2)) := by
  refine ⟨⟨⟨⟨0⟩, ⟨1⟩, by decide⟩⟩,
    isTwoAcyclic_circulantStepQuiver (by omega),
    isSimplyLaced_circulantStepQuiver (by omega),
    isRegular_circulantStepQuiver (by omega), ?_⟩
  intro i j a
  rw [returnDist_circulantStepQuiver (by omega) (by omega) a]
  refine ⟨fun h ↦ by simp [h], fun h ↦ by simp [h], fun h ↦ by simp [h]⟩

/-- Return-matrix row-sum evaluation for `CirculantStepQuiver 9 3` at `ρ = 1 / 2`. -/
theorem circulantStepQuiver_nine_three_sum_returnMatrix (i : CirculantStepQuiver 9 3) :
    ∑ j : CirculantStepQuiver 9 3,
        _root_.Quiver.returnMatrix (CirculantStepQuiver 9 3) (1 / 2) i j = 1 / 2 := by
  rw [sum_returnMatrix_circulantStepQuiver (by omega) (by omega) (1 / 2) i, Fin.sum_univ_three]
  norm_num

/-- Concrete witness for `n = 10, k = 2`: `CirculantStepQuiver 10 2` is nontrivial, `2`-acyclic,
simply laced, `2`-regular, and its arrows of steps `1, 2` have return distances `5, 4`. -/
theorem circulantStepQuiver_ten_two_returnDist :
    Nontrivial (CirculantStepQuiver 10 2) ∧
      _root_.Quiver.IsTwoAcyclic (CirculantStepQuiver 10 2) ∧
      _root_.Quiver.IsSimplyLaced (CirculantStepQuiver 10 2) ∧
      _root_.Quiver.IsRegular (CirculantStepQuiver 10 2) 2 ∧
      (∀ {i j : CirculantStepQuiver 10 2} (a : i ⟶ j),
        (a.val = 0 → _root_.Quiver.returnDist a = 5) ∧
        (a.val = 1 → _root_.Quiver.returnDist a = 4)) := by
  refine ⟨⟨⟨⟨0⟩, ⟨1⟩, by decide⟩⟩,
    isTwoAcyclic_circulantStepQuiver (by omega),
    isSimplyLaced_circulantStepQuiver (by omega),
    isRegular_circulantStepQuiver (by omega), ?_⟩
  intro i j a
  rw [returnDist_circulantStepQuiver (by omega) (by omega) a]
  refine ⟨fun h ↦ by simp [h], fun h ↦ by simp [h]⟩

/-- Return-matrix row-sum evaluation for `CirculantStepQuiver 10 2` at `ρ = 2 / 3`. -/
theorem circulantStepQuiver_ten_two_sum_returnMatrix (i : CirculantStepQuiver 10 2) :
    1 - 2 * (2 / 3 : ℝ) + ∑ j : CirculantStepQuiver 10 2,
        _root_.Quiver.returnMatrix (CirculantStepQuiver 10 2) (2 / 3) i j = -(1 / 243) := by
  rw [sum_returnMatrix_circulantStepQuiver (by omega) (by omega) (2 / 3) i, Fin.sum_univ_two]
  norm_num

/-- Sharpness witnesses for `CirculantStepQuiver`: at `n = 4, k = 2` (boundary `2 * k = n`), the
quiver is not `2`-acyclic; at `n = 2, k = 3` (`k > n`), it is neither loopless nor simply
laced. -/
theorem circulantStepQuiver_sharpness_witnesses :
    ¬ _root_.Quiver.IsTwoAcyclic (CirculantStepQuiver 4 2) ∧
      ¬ _root_.Quiver.IsLoopless (CirculantStepQuiver 2 3) ∧
      ¬ _root_.Quiver.IsSimplyLaced (CirculantStepQuiver 2 3) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · exact h (⟨1, by decide⟩ : (⟨0⟩ : CirculantStepQuiver 4 2) ⟶ ⟨2⟩)
      (⟨1, by decide⟩ : (⟨2⟩ : CirculantStepQuiver 4 2) ⟶ ⟨0⟩)
  · exact h.not_hom_self (⟨1, by decide⟩ : (⟨0⟩ : CirculantStepQuiver 2 3) ⟶ ⟨0⟩)
  · have hsub := h (⟨0⟩ : CirculantStepQuiver 2 3) ⟨1⟩
    have h02 : (⟨0, by decide⟩ : (⟨0⟩ : CirculantStepQuiver 2 3) ⟶ ⟨1⟩) = ⟨2, by decide⟩ :=
      Subsingleton.elim _ _
    exact absurd (congrArg (fun x ↦ x.val) h02) (by decide)

end Witnesses

end Quiver
