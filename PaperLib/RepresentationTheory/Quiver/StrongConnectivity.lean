module

public import PaperLib.Algebra.WeightedGraphAlgebra.NormalForm.Defs
public import Mathlib.Combinatorics.Quiver.ConnectedComponent
public import TauCeti.RepresentationTheory.Quiver.Acyclic.Basic
public import TauCeti.RepresentationTheory.Quiver.EulerForm

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strong Connectivity, Oriented Cycles, Simple Dimension Vectors, and Arrow Contraction

This module develops combinatorial foundations for quiver strong connectivity, oriented cycles,
and the combinatorial reduction behind the Le Bruyn--Procesi characterization of dimension vectors
of simple quiver representations:

1. **Cycle-freeness outside loops**: `Quiver.IsCycleFreeExceptLoops` and its characterizations,
   generalizing `TauCeti.Quiver.IsAcyclic` by permitting loops.
2. **Full induced subquivers and strong connectivity on subsets**: reusing canonical
   `Quiver.FullSubquiver` (with its induced quiver structure), this module provides the canonical
   inclusion prefunctor `Quiver.fullSubquiverIncl`, vertex-subset strong connectivity
   `Quiver.IsStronglyConnectedOn`, and dimension-vector support `Quiver.dimSupport`.
3. **Oriented cycles on subsets**: `Quiver.IsOrientedCycleOn`, total-arrow-count characterizations
   (`Quiver.isOrientedCycleOn_iff_card_arrows_eq_card`,
   `Quiver.not_isOrientedCycleOn_iff_card_arrows_gt`), canonical successor permutation and cyclic
   enumeration (`Quiver.IsOrientedCycleOn.nextEquiv`, `Quiver.IsOrientedCycleOn.cycleEquiv`), and
   constancy of subharmonic dimension vectors on an oriented cycle
   (`Quiver.IsOrientedCycleOn.eq_const_of_le_sum_out`).
4. **Simple dimension vectors and combinatorial reduction**: `Quiver.IsSimpleDimVector`, Euler-form
   coordinate inequalities, the combinatorial dichotomy between unit-decrement deformation and
   unique-bridge contraction (`Quiver.combinatorial_dichotomy_of_isSimpleDimVector`), and the
   contracted quiver `Quiver.ContractedQuiver` preserving strong connectivity, non-cyclicity, and
   nonpositive Euler pairings while strictly lowering total dimension.

## Main declarations

* `Quiver.IsCycleFreeExceptLoops`, `Quiver.isCycleFreeExceptLoops_def`,
  `Quiver.isCycleFreeExceptLoops_iff`, `Quiver.isCycleFreeExceptLoops_of_isAcyclic`.
* `Quiver.fullSubquiverIncl`, `Quiver.fullSubquiverEquivSubtype`,
  `Quiver.IsStronglyConnectedOn`, `Quiver.isStronglyConnectedOn_def`,
  `Quiver.isStronglyConnectedOn_iff_isStronglyConnected`,
  `Quiver.isStronglyConnectedOn_iff_exists_path`, `Quiver.isStronglyConnectedOn_singleton`,
  `Quiver.isStronglyConnectedOn_univ_iff`, `Quiver.dimSupport`, `Quiver.mem_dimSupport_iff`.
* `Quiver.IsOrientedCycleOn`, `Quiver.isOrientedCycleOn_def`, `Quiver.isOrientedCycleOn_iff`,
  `Quiver.isOrientedCycleOn_singleton_iff`, `Quiver.exists_loop_of_isOrientedCycleOn_singleton`,
  `Quiver.isOrientedCycleOn_iff_card_arrows_eq_card`,
  `Quiver.not_isOrientedCycleOn_iff_card_arrows_gt`, `Quiver.IsOrientedCycleOn.next`,
  `Quiver.IsOrientedCycleOn.nextArrow`, `Quiver.IsOrientedCycleOn.nextEquiv`,
  `Quiver.IsOrientedCycleOn.cycleEquiv`, `Quiver.IsOrientedCycleOn.eq_const_of_le_sum_out`.
* `Quiver.IsSimpleDimVector`, `Quiver.isSimpleDimVector_def`, `Quiver.isSimpleDimVector_iff`,
  `Quiver.combinatorial_dichotomy_of_isSimpleDimVector`, `Quiver.ContractedQuiver`.

## Source correspondence

* L. Le Bruyn and C. Procesi, *Semisimple representations of quivers*, Trans. Amer. Math. Soc.
  **317** (1990), no. 2, 585--598, Theorem 1 (combinatorial reduction).

## References

* Lydia Gösmann, *A nilpotent version of the first Kac conjecture*, arXiv:2610.37207 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators

namespace Quiver

universe v w

/-! ### 1. Cycle-freeness outside loops -/

section CycleFreeExceptLoops

/-- A quiver has no directed cycles outside loops if whenever there are directed paths from `i` to
`j` and from `j` to `i`, the vertices `i` and `j` coincide. -/
def IsCycleFreeExceptLoops (Q : Type v) [Quiver.{w} Q] : Prop :=
  ∀ ⦃i j : Q⦄, Path i j → Path j i → i = j

variable {Q : Type v} [Quiver.{w} Q]

/-- Definitional unfolding of `Quiver.IsCycleFreeExceptLoops`. -/
theorem isCycleFreeExceptLoops_def :
    IsCycleFreeExceptLoops Q ↔ ∀ ⦃i j : Q⦄, Path i j → Path j i → i = j := by rfl

/-- Characterization of `Quiver.IsCycleFreeExceptLoops` via emptiness of return paths between
distinct vertices. -/
theorem isCycleFreeExceptLoops_iff :
    IsCycleFreeExceptLoops Q ↔
      ∀ (i j : Q), i ≠ j → ∀ (_p : Path i j), IsEmpty (Path j i) := by
  refine ⟨fun h i j hij p ↦ ⟨fun q ↦ hij (h p q)⟩, fun h i j p q ↦ ?_⟩
  by_contra hij
  exact (h i j hij p).false q

/-- Every acyclic quiver is cycle-free outside loops. -/
theorem isCycleFreeExceptLoops_of_isAcyclic (hQ : TauCeti.Quiver.IsAcyclic Q) :
    IsCycleFreeExceptLoops Q :=
  fun _ _ p q ↦ hQ.eq_of_paths p q

end CycleFreeExceptLoops

/-! ### 2. Full subquiver inclusion, strong connectivity on subsets, and dimension support -/

section FullSubquiverAPI

/-- Canonical equivalence identifying `Quiver.FullSubquiver S` with the subtype `{x : Q // x ∈ S}`.
-/
def fullSubquiverEquivSubtype {Q : Type v} (S : Set Q) : FullSubquiver S ≃ {x : Q // x ∈ S} where
  toFun x := ⟨x.val, x.property⟩
  invFun x := ⟨x.val, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem fullSubquiverEquivSubtype_apply {Q : Type v} (S : Set Q) (x : FullSubquiver S) :
    (fullSubquiverEquivSubtype S x).val = x.val := by rfl

@[simp, grind =]
theorem fullSubquiverEquivSubtype_symm_apply {Q : Type v} (S : Set Q) (x : {x : Q // x ∈ S}) :
    ((fullSubquiverEquivSubtype S).symm x).val = x.val := by rfl

/-- Canonical prefunctor embedding the full subquiver on `S` into `Q`. -/
@[expose] def fullSubquiverIncl {Q : Type v} [Quiver.{w} Q] (S : Set Q) :
    FullSubquiver S ⥤q Q where
  obj x := x.val
  map f := f

@[simp, grind =]
theorem fullSubquiverIncl_obj {Q : Type v} [Quiver.{w} Q] (S : Set Q) (x : FullSubquiver S) :
    (fullSubquiverIncl S).obj x = x.val := by rfl

@[simp, grind =]
theorem fullSubquiverIncl_map {Q : Type v} [Quiver.{w} Q] (S : Set Q)
    {x y : FullSubquiver S} (f : x ⟶ y) :
    (fullSubquiverIncl S).map f = f := by rfl

/-- Lift a path in `Q` whose vertices all lie in `S` to a path in `FullSubquiver S`. -/
private def liftPathFullSubquiver {Q : Type v} [Quiver.{w} Q] {S : Set Q} :
    ∀ {a b : Q} (p : Path a b),
      (∀ u ∈ p.vertices, u ∈ S) → (ha : a ∈ S) → (hb : b ∈ S) →
        Path (⟨a, ha⟩ : FullSubquiver S) ⟨b, hb⟩
  | _, _, .nil, _, _, _ => Path.nil
  | _, _, .cons (b := b) p e, hp, ha, _ =>
    have hb : b ∈ S := hp b ((Path.mem_vertices_cons p e).mpr (Or.inl (Path.end_mem_vertices p)))
    (liftPathFullSubquiver p
      (fun u hu ↦ hp u ((Path.mem_vertices_cons p e).mpr (Or.inl hu))) ha hb).cons e

private theorem mem_vertices_mapPath_fullSubquiver {Q : Type v} [Quiver.{w} Q] {S : Set Q} :
    ∀ {a b : FullSubquiver S} (p : Path a b) (u : Q),
      u ∈ ((fullSubquiverIncl S).mapPath p).vertices → u ∈ S
  | a, _, .nil, u, hu => by
    simp only [Prefunctor.mapPath_nil, Path.vertices_nil, List.mem_singleton] at hu
    exact hu ▸ a.property
  | _, c, .cons p e, u, hu => by
    rw [Prefunctor.mapPath_cons, Path.mem_vertices_cons] at hu
    rcases hu with hu | rfl
    · exact mem_vertices_mapPath_fullSubquiver p u hu
    · exact c.property

/-- A quiver `Q` is **strongly connected on a vertex subset `S`** if every ordered pair of vertices
in `S` is joined by a directed path in the full subquiver `FullSubquiver S`. -/
def IsStronglyConnectedOn (Q : Type v) [Quiver.{w} Q] (S : Set Q) : Prop :=
  ∀ (i : Q) (hi : i ∈ S) (j : Q) (hj : j ∈ S),
    Nonempty (Path (⟨i, hi⟩ : FullSubquiver S) ⟨j, hj⟩)

/-- Definitional unfolding of `Quiver.IsStronglyConnectedOn`. -/
theorem isStronglyConnectedOn_def (Q : Type v) [Quiver.{w} Q] (S : Set Q) :
    IsStronglyConnectedOn Q S =
      ∀ (i : Q) (hi : i ∈ S) (j : Q) (hj : j ∈ S),
        Nonempty (Path (⟨i, hi⟩ : FullSubquiver S) ⟨j, hj⟩) := by rfl

/-- Strong connectivity on `S` is equivalent to `Quiver.IsStronglyConnected (FullSubquiver S)`. -/
theorem isStronglyConnectedOn_iff_isStronglyConnected (Q : Type v) [Quiver.{w} Q] (S : Set Q) :
    IsStronglyConnectedOn Q S ↔ IsStronglyConnected (FullSubquiver S) := by
  rw [isStronglyConnected_iff]
  refine ⟨fun h ⟨i, hi⟩ ⟨j, hj⟩ ↦ h i hi j hj, fun h i hi j hj ↦ h ⟨i, hi⟩ ⟨j, hj⟩⟩

/-- Strong connectivity on `S` holds iff every ordered pair in `S` is joined by a directed path in
`Q` all of whose vertices lie in `S`. -/
theorem isStronglyConnectedOn_iff_exists_path (Q : Type v) [Quiver.{w} Q] (S : Set Q) :
    IsStronglyConnectedOn Q S ↔
      ∀ i ∈ S, ∀ j ∈ S, ∃ p : Path i j, ∀ u ∈ p.vertices, u ∈ S := by
  refine ⟨fun h i hi j hj ↦ ?_, fun h i hi j hj ↦ ?_⟩
  · obtain ⟨p⟩ := h i hi j hj
    exact ⟨(fullSubquiverIncl S).mapPath p, fun u hu ↦ mem_vertices_mapPath_fullSubquiver p u hu⟩
  · obtain ⟨p, hp⟩ := h i hi j hj
    exact ⟨liftPathFullSubquiver p hp hi hj⟩

/-- Every singleton vertex subset is strongly connected. -/
theorem isStronglyConnectedOn_singleton (Q : Type v) [Quiver.{w} Q] (i : Q) :
    IsStronglyConnectedOn Q {i} := by
  intro a ha b hb
  rcases ha with rfl
  rcases hb with rfl
  exact ⟨Path.nil⟩

/-- Strong connectivity on `Set.univ` is equivalent to global strong connectivity
`Quiver.IsStronglyConnected Q`. -/
theorem isStronglyConnectedOn_univ_iff (Q : Type v) [Quiver.{w} Q] :
    IsStronglyConnectedOn Q Set.univ ↔ IsStronglyConnected Q := by
  rw [isStronglyConnectedOn_iff_exists_path, isStronglyConnected_iff]
  refine ⟨fun h i j ↦ ?_, fun h i _ j _ ↦ ?_⟩
  · obtain ⟨p, -⟩ := h i trivial j trivial
    exact ⟨p⟩
  · obtain ⟨p⟩ := h i j
    exact ⟨p, fun _ _ ↦ trivial⟩

/-- The support `{i : Q | 0 < d i}` of a dimension vector `d : Q → ℕ`. -/
def dimSupport {Q : Type v} (d : Q → ℕ) : Set Q :=
  {i : Q | 0 < d i}

/-- Definitional unfolding of `Quiver.dimSupport`. -/
theorem dimSupport_def {Q : Type v} (d : Q → ℕ) :
    dimSupport d = {i : Q | 0 < d i} := by rfl

/-- Membership in `Quiver.dimSupport d` is positivity of `d i`. -/
@[simp, grind =]
theorem mem_dimSupport_iff {Q : Type v} {d : Q → ℕ} {i : Q} :
    i ∈ dimSupport d ↔ 0 < d i := by rfl

/-- The support of a dimension vector is nonempty iff the vector is nonzero. -/
theorem dimSupport_nonempty_iff {Q : Type v} {d : Q → ℕ} :
    (dimSupport d).Nonempty ↔ d ≠ 0 := by
  refine ⟨fun ⟨i, hi⟩ h0 ↦ ?_, fun hne ↦ ?_⟩
  · rw [h0] at hi
    exact Nat.not_lt_zero 0 hi
  · by_contra hempty
    apply hne
    funext i
    by_contra hi
    exact hempty ⟨i, Nat.pos_of_ne_zero hi⟩

/-- The support of a positive simple dimension vector `Pi.single i n` is `{i}`. -/
@[simp]
theorem dimSupport_single {Q : Type v} [DecidableEq Q] (i : Q) {n : ℕ} (hn : 0 < n) :
    dimSupport (Pi.single i n : Q → ℕ) = {i} := by
  ext j
  simp only [mem_dimSupport_iff, Set.mem_singleton_iff, Pi.single_apply]
  split_ifs with hji
  · simp [hji, hn]
  · simp [hji]

end FullSubquiverAPI

/-! ### 3. Oriented cycles on vertex subsets -/

section FullSubquiverSum

/-- Helper converting a `Fintype` sum over `FullSubquiver S` into a filtered `Finset` sum. -/
private theorem sum_fullSubquiver_eq_filter {Q : Type v} [Fintype Q] {S : Set Q}
    [DecidablePred (· ∈ S)] (f : Q → ℕ) :
    let _ : Fintype (FullSubquiver S) :=
      Fintype.ofEquiv {z : Q // z ∈ S} (fullSubquiverEquivSubtype S).symm
    (∑ x : FullSubquiver S, f x.val) = ∑ j ∈ Finset.univ.filter (· ∈ S), f j := by
  intro _
  calc
    ∑ x : FullSubquiver S, f x.val
        = ∑ z : {z : Q // z ∈ S}, f z.val :=
          Fintype.sum_equiv (fullSubquiverEquivSubtype S) _ _ fun _ ↦ rfl
    _ = ∑ j ∈ Finset.univ.filter (· ∈ S), f j :=
          (Finset.sum_subtype (Finset.univ.filter (· ∈ S)) (fun z ↦ by simp) f).symm

end FullSubquiverSum

section OrientedCycle

/-- A vertex subset `S : Set Q` forms an **oriented cycle** if `S` is nonempty, `Q` is strongly
connected on `S`, and every vertex in `S` has internal out-degree `1` and internal in-degree `1`
inside `S`. Note that a singleton `{i}` with a single loop `i ⟶ i` is an oriented cycle of length
`1`. -/
def IsOrientedCycleOn (Q : Type v) [Quiver.{w} Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] (S : Set Q) : Prop :=
  let _ := Classical.decPred (· ∈ S)
  S.Nonempty ∧ IsStronglyConnectedOn Q S ∧
    ∀ i ∈ S,
      (∑ j ∈ Finset.univ.filter (· ∈ S), Fintype.card (i ⟶ j)) = 1 ∧
      (∑ j ∈ Finset.univ.filter (· ∈ S), Fintype.card (j ⟶ i)) = 1

variable {Q : Type v} [Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]

/-- Definitional unfolding of `Quiver.IsOrientedCycleOn`. -/
theorem isOrientedCycleOn_def (S : Set Q) :
    IsOrientedCycleOn Q S =
      (let _ := Classical.decPred (· ∈ S)
      S.Nonempty ∧ IsStronglyConnectedOn Q S ∧
        ∀ i ∈ S,
          (∑ j ∈ Finset.univ.filter (· ∈ S), Fintype.card (i ⟶ j)) = 1 ∧
          (∑ j ∈ Finset.univ.filter (· ∈ S), Fintype.card (j ⟶ i)) = 1) := by rfl

/-- Characterization of `Quiver.IsOrientedCycleOn` with an arbitrary `[DecidablePred (· ∈ S)]`. -/
theorem isOrientedCycleOn_iff (S : Set Q) [DecidablePred (· ∈ S)] :
    IsOrientedCycleOn Q S ↔
      S.Nonempty ∧ IsStronglyConnectedOn Q S ∧
        ∀ i ∈ S,
          (∑ j ∈ Finset.univ.filter (· ∈ S), Fintype.card (i ⟶ j)) = 1 ∧
          (∑ j ∈ Finset.univ.filter (· ∈ S), Fintype.card (j ⟶ i)) = 1 := by
  rw [isOrientedCycleOn_def]
  have hdec : Classical.decPred (· ∈ S) = ‹DecidablePred (· ∈ S)› := Subsingleton.elim _ _
  rw [hdec]

/-- Characterization of `IsOrientedCycleOn Q Set.univ`. -/
theorem isOrientedCycleOn_univ_iff :
    IsOrientedCycleOn Q Set.univ ↔
      Nonempty Q ∧ IsStronglyConnected Q ∧
        ∀ i : Q, (∑ j : Q, Fintype.card (i ⟶ j)) = 1 ∧
          (∑ j : Q, Fintype.card (j ⟶ i)) = 1 := by
  rw [isOrientedCycleOn_iff]
  simp [Set.nonempty_iff_univ_nonempty, isStronglyConnectedOn_univ_iff]

/-- On a singleton `{i}`, `IsOrientedCycleOn Q {i}` holds iff `i` carries exactly one loop. -/
theorem isOrientedCycleOn_singleton_iff (i : Q) :
    IsOrientedCycleOn Q {i} ↔ Fintype.card (i ⟶ i) = 1 := by
  classical
  rw [isOrientedCycleOn_iff]
  have hfilt : Finset.univ.filter (· ∈ ({i} : Set Q)) = {i} := by
    ext x
    simp
  rw [hfilt]
  simp [isStronglyConnectedOn_singleton]

/-- If `{i}` is an oriented cycle, then there exists a loop `i ⟶ i`. -/
theorem exists_loop_of_isOrientedCycleOn_singleton {i : Q} (h : IsOrientedCycleOn Q {i}) :
    Nonempty (i ⟶ i) := by
  have hcard : Fintype.card (i ⟶ i) = 1 := (isOrientedCycleOn_singleton_iff i).mp h
  exact Fintype.card_pos_iff.mp (by omega)

/-- Extract the first arrow of a positive-length path. -/
private theorem exists_first_arrow_of_ne {V : Type v} [Quiver.{w} V] {a b : V}
    (p : Path a b) (hab : a ≠ b) : ∃ c : V, Nonempty (a ⟶ c) := by
  induction p with
  | nil => exact absurd rfl hab
  | @cons c d _ e ih =>
    by_cases hac : a = c
    · subst hac
      exact ⟨d, ⟨e⟩⟩
    · exact ih hac

/-- Extract the last arrow of a positive-length path. -/
private theorem exists_last_arrow_of_ne {V : Type v} [Quiver.{w} V] {a b : V}
    (p : Path a b) (hab : a ≠ b) : ∃ c : V, Nonempty (c ⟶ b) := by
  cases p with
  | nil => exact absurd rfl hab
  | cons _ e => exact ⟨_, ⟨e⟩⟩

/-- In a strongly connected subset `S` with at least two vertices, every vertex in `S` has internal
out-degree and internal in-degree at least `1`. -/
theorem one_le_outdeg_and_indeg_of_isStronglyConnectedOn {S : Set Q} [DecidablePred (· ∈ S)]
    (hsc : IsStronglyConnectedOn Q S) (hcard : 2 ≤ (Finset.univ.filter (· ∈ S)).card)
    {i : Q} (hi : i ∈ S) :
    1 ≤ (∑ j ∈ Finset.univ.filter (· ∈ S), Fintype.card (i ⟶ j)) ∧
    1 ≤ (∑ j ∈ Finset.univ.filter (· ∈ S), Fintype.card (j ⟶ i)) := by
  have hex : ∃ j ∈ Finset.univ.filter (· ∈ S), j ≠ i := by
    by_contra hno
    push Not at hno
    have hsub : Finset.univ.filter (· ∈ S) ⊆ {i} := fun x hx ↦
      Finset.mem_singleton.mpr (hno x hx)
    have hle := Finset.card_le_card hsub
    simp at hle
    omega
  obtain ⟨j, hjf, hji⟩ := hex
  have hj : j ∈ S := (Finset.mem_filter.mp hjf).2
  obtain ⟨p⟩ := hsc i hi j hj
  obtain ⟨q⟩ := hsc j hj i hi
  have hne : (⟨i, hi⟩ : FullSubquiver S) ≠ ⟨j, hj⟩ :=
    fun h ↦ hji (congrArg FullSubquiver.val h).symm
  obtain ⟨c, ⟨e₁⟩⟩ := exists_first_arrow_of_ne p hne
  obtain ⟨d, ⟨e₂⟩⟩ := exists_last_arrow_of_ne q hne.symm
  refine ⟨?_, ?_⟩
  · have hc_mem : c.val ∈ Finset.univ.filter (· ∈ S) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.property⟩
    have hpos : 1 ≤ Fintype.card (i ⟶ c.val) :=
      Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr ⟨e₁⟩)
    exact hpos.trans
      (Finset.single_le_sum (f := fun k ↦ Fintype.card (i ⟶ k)) (fun _ _ ↦ Nat.zero_le _) hc_mem)
  · have hd_mem : d.val ∈ Finset.univ.filter (· ∈ S) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, d.property⟩
    have hpos : 1 ≤ Fintype.card (d.val ⟶ i) :=
      Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr ⟨e₂⟩)
    exact hpos.trans
      (Finset.single_le_sum (f := fun k ↦ Fintype.card (k ⟶ i)) (fun _ _ ↦ Nat.zero_le _) hd_mem)

/-- A nonempty strongly connected subset `S` is an oriented cycle if and only if the total number
of internal arrows in `S` equals the number of vertices in `S`. -/
theorem isOrientedCycleOn_iff_card_arrows_eq_card {S : Set Q} [DecidablePred (· ∈ S)]
    (hne : S.Nonempty) (hsc : IsStronglyConnectedOn Q S) :
    IsOrientedCycleOn Q S ↔
      (∑ i ∈ Finset.univ.filter (· ∈ S),
        ∑ j ∈ Finset.univ.filter (· ∈ S), Fintype.card (i ⟶ j)) =
      (Finset.univ.filter (· ∈ S)).card := by
  let fs := Finset.univ.filter (· ∈ S)
  have hfs_pos : 0 < fs.card := by
    obtain ⟨v₀, hv₀⟩ := hne
    exact Finset.card_pos.mpr ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₀⟩⟩
  rw [isOrientedCycleOn_iff]
  refine ⟨fun ⟨_, _, hdeg⟩ ↦ ?_, fun hsum ↦ ⟨hne, hsc, ?_⟩⟩
  · calc
      ∑ i ∈ fs, ∑ j ∈ fs, Fintype.card (i ⟶ j)
          = ∑ i ∈ fs, 1 := Finset.sum_congr rfl fun i hi ↦ (hdeg i (Finset.mem_filter.mp hi).2).1
      _ = fs.card := by simp
  · by_cases hcard1 : fs.card = 1
    · obtain ⟨v₀, hv₀⟩ := Finset.card_eq_one.mp hcard1
      have hS_eq : S = {v₀} := by
        ext x
        have hx : x ∈ fs ↔ x ∈ ({v₀} : Finset Q) := by rw [hv₀]
        simpa [fs] using hx
      have hsum' : Fintype.card (v₀ ⟶ v₀) = 1 := by
        change (∑ i ∈ fs, ∑ j ∈ fs, Fintype.card (i ⟶ j)) = fs.card at hsum
        simpa [hv₀] using hsum
      intro i hi
      have hio : i = v₀ := by simpa [hS_eq] using hi
      subst hio
      change (∑ j ∈ fs, Fintype.card (i ⟶ j)) = 1 ∧ (∑ j ∈ fs, Fintype.card (j ⟶ i)) = 1
      simpa [hv₀] using hsum'
    · have hge2 : 2 ≤ fs.card := by omega
      have hout_ge : ∀ i ∈ fs, 1 ≤ ∑ j ∈ fs, Fintype.card (i ⟶ j) := fun i hi ↦
        (one_le_outdeg_and_indeg_of_isStronglyConnectedOn hsc hge2 (Finset.mem_filter.mp hi).2).1
      have hin_ge : ∀ j ∈ fs, 1 ≤ ∑ i ∈ fs, Fintype.card (i ⟶ j) := fun j hj ↦
        (one_le_outdeg_and_indeg_of_isStronglyConnectedOn hsc hge2 (Finset.mem_filter.mp hj).2).2
      have hout_eq : ∀ i ∈ fs, (∑ j ∈ fs, Fintype.card (i ⟶ j)) = 1 := by
        have hsum' : ∑ i ∈ fs, (∑ j ∈ fs, Fintype.card (i ⟶ j)) = ∑ _i ∈ fs, 1 := by
          simpa using hsum
        exact fun i hi ↦ ((Finset.sum_eq_sum_iff_of_le (s := fs) hout_ge).mp hsum'.symm i hi).symm
      have hin_eq : ∀ j ∈ fs, (∑ i ∈ fs, Fintype.card (i ⟶ j)) = 1 := by
        have hsum' : ∑ j ∈ fs, (∑ i ∈ fs, Fintype.card (i ⟶ j)) = ∑ _j ∈ fs, 1 := by
          rw [Finset.sum_comm]
          simpa using hsum
        exact fun j hj ↦ ((Finset.sum_eq_sum_iff_of_le (s := fs) hin_ge).mp hsum'.symm j hj).symm
      intro i hi
      have hif : i ∈ fs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      exact ⟨hout_eq i hif, hin_eq i hif⟩

/-- In a strongly connected subset `S` with at least two vertices (or a loop), the total number of
internal arrows is at least `|S|`. -/
theorem card_le_sum_arrows_of_isStronglyConnectedOn {S : Set Q} [DecidablePred (· ∈ S)]
    (hsc : IsStronglyConnectedOn Q S)
    (hsize : 2 ≤ (Finset.univ.filter (· ∈ S)).card ∨ ∃ i ∈ S, Nonempty (i ⟶ i)) :
    (Finset.univ.filter (· ∈ S)).card ≤
      ∑ i ∈ Finset.univ.filter (· ∈ S),
        ∑ j ∈ Finset.univ.filter (· ∈ S), Fintype.card (i ⟶ j) := by
  let fs := Finset.univ.filter (· ∈ S)
  have hge2_case : 2 ≤ fs.card → fs.card ≤ ∑ i ∈ fs, ∑ j ∈ fs, Fintype.card (i ⟶ j) :=
    fun hge2 ↦ calc
      fs.card = ∑ _i ∈ fs, 1 := by simp
      _ ≤ ∑ i ∈ fs, ∑ j ∈ fs, Fintype.card (i ⟶ j) :=
        Finset.sum_le_sum fun i hi ↦
          (one_le_outdeg_and_indeg_of_isStronglyConnectedOn hsc hge2 (Finset.mem_filter.mp hi).2).1
  rcases hsize with hge2 | ⟨v₀, hv₀, ⟨e⟩⟩
  · exact hge2_case hge2
  · by_cases hge2 : 2 ≤ fs.card
    · exact hge2_case hge2
    · have hv₀f : v₀ ∈ fs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₀⟩
      have hpos : 1 ≤ fs.card := Finset.card_pos.mpr ⟨v₀, hv₀f⟩
      have h1 : 1 ≤ Fintype.card (v₀ ⟶ v₀) := Fintype.card_pos_iff.mpr ⟨e⟩
      have h2 : Fintype.card (v₀ ⟶ v₀) ≤ ∑ j ∈ fs, Fintype.card (v₀ ⟶ j) :=
        Finset.single_le_sum (f := fun j ↦ Fintype.card (v₀ ⟶ j)) (fun _ _ ↦ Nat.zero_le _) hv₀f
      have h3 : ∑ j ∈ fs, Fintype.card (v₀ ⟶ j) ≤
          ∑ i ∈ fs, ∑ j ∈ fs, Fintype.card (i ⟶ j) :=
        Finset.single_le_sum (f := fun i ↦ ∑ j ∈ fs, Fintype.card (i ⟶ j))
          (fun _ _ ↦ Nat.zero_le _) hv₀f
      change fs.card ≤ ∑ i ∈ fs, ∑ j ∈ fs, Fintype.card (i ⟶ j)
      omega

/-- In a nonempty strongly connected subset `S` with at least two vertices (or a loop), `S` fails
to be an oriented cycle if and only if the total number of internal arrows strictly exceeds `|S|`.
-/
theorem not_isOrientedCycleOn_iff_card_arrows_gt {S : Set Q} [DecidablePred (· ∈ S)]
    (hne : S.Nonempty) (hsc : IsStronglyConnectedOn Q S)
    (hsize : 2 ≤ (Finset.univ.filter (· ∈ S)).card ∨ ∃ i ∈ S, Nonempty (i ⟶ i)) :
    ¬ IsOrientedCycleOn Q S ↔
      (Finset.univ.filter (· ∈ S)).card <
        ∑ i ∈ Finset.univ.filter (· ∈ S),
          ∑ j ∈ Finset.univ.filter (· ∈ S), Fintype.card (i ⟶ j) := by
  rw [isOrientedCycleOn_iff_card_arrows_eq_card hne hsc]
  have hle := card_le_sum_arrows_of_isStronglyConnectedOn hsc hsize
  omega

namespace IsOrientedCycleOn

/-- Auxiliary existence of the unique outgoing neighbor and arrow inside an oriented cycle `S`. -/
private theorem existsUnique_out {S : Set Q} (hcyc : IsOrientedCycleOn Q S)
    (x : FullSubquiver S) :
    ∃! _p : Σ y : FullSubquiver S, x ⟶ y, True := by
  classical
  have hout := ((isOrientedCycleOn_iff S).mp hcyc).2.2 x.val x.property |>.1
  let _ : Fintype (FullSubquiver S) :=
    Fintype.ofEquiv {z : Q // z ∈ S} (fullSubquiverEquivSubtype S).symm
  have hcard_sigma : Fintype.card (Σ y : FullSubquiver S, x ⟶ y) = 1 := by
    rw [Fintype.card_sigma]
    have hsum_eq := sum_fullSubquiver_eq_filter (S := S) (fun j ↦ Fintype.card (x.val ⟶ j))
    exact hsum_eq.trans hout
  obtain ⟨p, hp⟩ := Fintype.card_eq_one_iff.mp hcard_sigma
  exact ⟨p, trivial, fun q _ ↦ hp q⟩

/-- The unique successor of a vertex along an oriented cycle `S`. -/
noncomputable def next {S : Set Q} (hcyc : IsOrientedCycleOn Q S)
    (x : FullSubquiver S) : FullSubquiver S :=
  (existsUnique_out hcyc x).exists.choose.1

/-- The unique outgoing arrow from `x` inside an oriented cycle `S`. -/
noncomputable def nextArrow {S : Set Q} (hcyc : IsOrientedCycleOn Q S)
    (x : FullSubquiver S) : x ⟶ hcyc.next x :=
  (existsUnique_out hcyc x).exists.choose.2

/-- Every arrow inside an oriented cycle `S` starting at `x` targets `hcyc.next x`. -/
theorem eq_next_of_hom {S : Set Q} (hcyc : IsOrientedCycleOn Q S)
    {x y : FullSubquiver S} (a : x ⟶ y) : y = hcyc.next x := by
  have huniq := (existsUnique_out hcyc x).unique (y₁ := ⟨y, a⟩)
    (y₂ := (existsUnique_out hcyc x).exists.choose) trivial trivial
  exact congrArg Sigma.fst huniq

/-- Every arrow `x ⟶ hcyc.next x` inside an oriented cycle `S` equals `hcyc.nextArrow x`. -/
theorem hom_eq_nextArrow {S : Set Q} (hcyc : IsOrientedCycleOn Q S)
    {x : FullSubquiver S} (a : x ⟶ hcyc.next x) : a = hcyc.nextArrow x := by
  have huniq := (existsUnique_out hcyc x).unique (y₁ := ⟨hcyc.next x, a⟩)
    (y₂ := (existsUnique_out hcyc x).exists.choose) trivial trivial
  have heq : (⟨hcyc.next x, a⟩ : Σ y : FullSubquiver S, x ⟶ y) =
      ⟨hcyc.next x, hcyc.nextArrow x⟩ := huniq
  exact eq_of_heq (Sigma.mk.inj_iff.mp heq).2

/-- Every arrow `i ⟶ j` between vertices of an oriented cycle `S` satisfies `j = (hcyc.next i).val`.
-/
theorem card_hom_eq_ite {S : Set Q} [DecidableEq Q] (hcyc : IsOrientedCycleOn Q S)
    (x : FullSubquiver S) (j : Q) (hj : j ∈ S) :
    Fintype.card (x.val ⟶ j) = if j = (hcyc.next x).val then 1 else 0 := by
  by_cases h : j = (hcyc.next x).val
  · subst h
    rw [ite_eq_left rfl]
    exact Fintype.card_eq_one_iff.mpr ⟨hcyc.nextArrow x, fun a ↦ hcyc.hom_eq_nextArrow a⟩
  · rw [ite_eq_right h]
    refine Fintype.card_eq_zero_iff.mpr ⟨fun a ↦ ?_⟩
    have heq := hcyc.eq_next_of_hom (y := ⟨j, hj⟩) a
    exact h (congrArg FullSubquiver.val heq)

/-- The successor map `hcyc.next` along an oriented cycle is injective. -/
theorem next_injective {S : Set Q} (hcyc : IsOrientedCycleOn Q S) :
    Function.Injective hcyc.next := by
  classical
  intro x₁ x₂ h
  have hin :=
    (((isOrientedCycleOn_iff S).mp hcyc).2.2 (hcyc.next x₁).val (hcyc.next x₁).property).2
  let _ : Fintype (FullSubquiver S) :=
    Fintype.ofEquiv {z : Q // z ∈ S} (fullSubquiverEquivSubtype S).symm
  have hcard_in : Fintype.card (Σ u : FullSubquiver S, u ⟶ hcyc.next x₁) = 1 := by
    rw [Fintype.card_sigma]
    have hsum_eq := sum_fullSubquiver_eq_filter (S := S)
      (fun j ↦ Fintype.card (j ⟶ (hcyc.next x₁).val))
    exact hsum_eq.trans hin
  obtain ⟨p, hp⟩ := Fintype.card_eq_one_iff.mp hcard_in
  have h1 : (⟨x₁, hcyc.nextArrow x₁⟩ : Σ u : FullSubquiver S, u ⟶ hcyc.next x₁) = p := hp _
  have ha₂ : x₂ ⟶ hcyc.next x₁ := h.symm ▸ hcyc.nextArrow x₂
  have h2 : (⟨x₂, ha₂⟩ : Σ u : FullSubquiver S, u ⟶ hcyc.next x₁) = p := hp _
  exact congrArg Sigma.fst (h1.trans h2.symm)

/-- The canonical successor permutation `Equiv.Perm (FullSubquiver S)` on an oriented cycle. -/
noncomputable def nextEquiv {S : Set Q} (hcyc : IsOrientedCycleOn Q S) :
    Equiv.Perm (FullSubquiver S) :=
  have _ : Finite (FullSubquiver S) :=
    Finite.of_equiv {z : Q // z ∈ S} (fullSubquiverEquivSubtype S).symm
  Equiv.ofBijective hcyc.next (Finite.injective_iff_bijective.mp hcyc.next_injective)

@[simp, grind =]
theorem nextEquiv_apply {S : Set Q} (hcyc : IsOrientedCycleOn Q S) (x : FullSubquiver S) :
    hcyc.nextEquiv x = hcyc.next x := by rfl

/-- Any path `p : Path x y` inside an oriented cycle advances by `p.length` steps of `hcyc.next`.
-/
theorem eq_iterate_next_of_path {S : Set Q} (hcyc : IsOrientedCycleOn Q S)
    {x y : FullSubquiver S} (p : Path x y) :
    y = hcyc.next^[p.length] x := by
  induction p with
  | nil => rfl
  | @cons _ _ _ a ih =>
    rw [Path.length_cons, Function.iterate_succ_apply', ← ih]
    exact hcyc.eq_next_of_hom a

/-- Every vertex of an oriented cycle returns to itself under a positive iterate of `hcyc.next`. -/
theorem exists_pos_iterate_next_eq {S : Set Q} (hcyc : IsOrientedCycleOn Q S)
    (x₀ : FullSubquiver S) : ∃ m : ℕ, 0 < m ∧ hcyc.next^[m] x₀ = x₀ := by
  have _ : Finite (FullSubquiver S) :=
    Finite.of_equiv {z : Q // z ∈ S} (fullSubquiverEquivSubtype S).symm
  obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ ↦ hcyc.next^[n] x₀)
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · refine ⟨b - a, by omega, ?_⟩
    have hcomp : hcyc.next^[a] (hcyc.next^[b - a] x₀) = hcyc.next^[a] x₀ := by
      rw [← Function.iterate_add_apply, show a + (b - a) = b by omega, heq]
    exact hcyc.next_injective.iterate a hcomp
  · refine ⟨a - b, by omega, ?_⟩
    have hcomp : hcyc.next^[b] (hcyc.next^[a - b] x₀) = hcyc.next^[b] x₀ := by
      rw [← Function.iterate_add_apply, show b + (a - b) = a by omega, heq.symm]
    exact hcyc.next_injective.iterate b hcomp

/-- The minimal positive period of an oriented cycle (equal to `|S|`). -/
noncomputable def period {S : Set Q} (hcyc : IsOrientedCycleOn Q S)
    (x₀ : FullSubquiver S) : ℕ :=
  let _ := Classical.decPred (fun m : ℕ ↦ 0 < m ∧ hcyc.next^[m] x₀ = x₀)
  Nat.find (hcyc.exists_pos_iterate_next_eq x₀)

/-- The cycle period is strictly positive. -/
theorem period_pos {S : Set Q} (hcyc : IsOrientedCycleOn Q S) (x₀ : FullSubquiver S) :
    0 < hcyc.period x₀ := by
  let _ := Classical.decPred (fun m : ℕ ↦ 0 < m ∧ hcyc.next^[m] x₀ = x₀)
  exact (Nat.find_spec (hcyc.exists_pos_iterate_next_eq x₀)).1

/-- Iterating `hcyc.next` by `hcyc.period x₀` returns to `x₀`. -/
theorem iterate_period_next {S : Set Q} (hcyc : IsOrientedCycleOn Q S) (x₀ : FullSubquiver S) :
    hcyc.next^[hcyc.period x₀] x₀ = x₀ := by
  let _ := Classical.decPred (fun m : ℕ ↦ 0 < m ∧ hcyc.next^[m] x₀ = x₀)
  exact (Nat.find_spec (hcyc.exists_pos_iterate_next_eq x₀)).2

/-- No strictly smaller positive iterate returns `x₀` to itself. -/
private theorem period_min {S : Set Q} (hcyc : IsOrientedCycleOn Q S) (x₀ : FullSubquiver S)
    {m : ℕ} (hm0 : 0 < m) (hmlt : m < hcyc.period x₀) : hcyc.next^[m] x₀ ≠ x₀ := by
  let _ := Classical.decPred (fun m : ℕ ↦ 0 < m ∧ hcyc.next^[m] x₀ = x₀)
  intro heq
  exact Nat.find_min (hcyc.exists_pos_iterate_next_eq x₀) hmlt ⟨hm0, heq⟩

/-- Cyclic enumeration `Fin (hcyc.period x₀) ≃ FullSubquiver S` sending `r ↦ next^[r] x₀`. -/
noncomputable def cycleEquiv {S : Set Q} (hcyc : IsOrientedCycleOn Q S)
    (x₀ : FullSubquiver S) : Fin (hcyc.period x₀) ≃ FullSubquiver S := by
  refine Equiv.ofBijective (fun r : Fin (hcyc.period x₀) ↦ hcyc.next^[r.val] x₀) ⟨?_, ?_⟩
  · intro r₁ r₂ hr
    by_contra hne
    have hval : r₁.val ≠ r₂.val := fun h ↦ hne (Fin.ext h)
    rcases lt_or_gt_of_ne hval with hlt | hgt
    · have h1 : hcyc.next^[r₁.val] (hcyc.next^[r₂.val - r₁.val] x₀) = hcyc.next^[r₁.val] x₀ := by
        rw [← Function.iterate_add_apply, show r₁.val + (r₂.val - r₁.val) = r₂.val by omega]
        exact hr.symm
      exact hcyc.period_min x₀ (by omega) (by omega) (hcyc.next_injective.iterate r₁.val h1)
    · have h1 : hcyc.next^[r₂.val] (hcyc.next^[r₁.val - r₂.val] x₀) = hcyc.next^[r₂.val] x₀ := by
        rw [← Function.iterate_add_apply, show r₂.val + (r₁.val - r₂.val) = r₁.val by omega]
        exact hr
      exact hcyc.period_min x₀ (by omega) (by omega) (hcyc.next_injective.iterate r₂.val h1)
  · intro y
    have hsc : IsStronglyConnectedOn Q S := hcyc.2.1
    obtain ⟨p⟩ := hsc x₀.val x₀.property y.val y.property
    have hy : y = hcyc.next^[p.length] x₀ := hcyc.eq_iterate_next_of_path p
    have hp_pos : 0 < hcyc.period x₀ := hcyc.period_pos x₀
    refine ⟨⟨p.length % hcyc.period x₀, Nat.mod_lt _ hp_pos⟩, ?_⟩
    have hdiv : p.length =
        p.length % hcyc.period x₀ + hcyc.period x₀ * (p.length / hcyc.period x₀) := by
      rw [add_comm, Nat.div_add_mod]
    have hmul : ∀ q : ℕ, hcyc.next^[hcyc.period x₀ * q] x₀ = x₀ := fun q ↦ by
      induction q with
      | zero => rfl
      | succ q ih =>
        rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ih, hcyc.iterate_period_next x₀]
    calc
      hcyc.next^[p.length % hcyc.period x₀] x₀
          = hcyc.next^[p.length % hcyc.period x₀]
              (hcyc.next^[hcyc.period x₀ * (p.length / hcyc.period x₀)] x₀) := by rw [hmul]
      _ = hcyc.next^[p.length] x₀ := by rw [← Function.iterate_add_apply, ← hdiv]
      _ = y := hy.symm

@[simp, grind =]
theorem cycleEquiv_apply {S : Set Q} (hcyc : IsOrientedCycleOn Q S)
    (x₀ : FullSubquiver S) (r : Fin (hcyc.period x₀)) :
    hcyc.cycleEquiv x₀ r = hcyc.next^[r.val] x₀ := by rfl

/-- Any function `d : Q → ℕ` satisfying `d i ≤ ∑_{j ∈ S} |i ⟶ j| · d j` on an oriented cycle `S`
is constant on `S`. -/
theorem eq_const_of_le_sum_out {S : Set Q} [DecidablePred (· ∈ S)] (hcyc : IsOrientedCycleOn Q S)
    {d : Q → ℕ}
    (hle : ∀ i ∈ S, d i ≤ ∑ j ∈ Finset.univ.filter (· ∈ S), Fintype.card (i ⟶ j) * d j)
    {i j : Q} (hi : i ∈ S) (hj : j ∈ S) : d i = d j := by
  classical
  have hstep : ∀ x : FullSubquiver S, d x.val ≤ d (hcyc.next x).val := fun x ↦ by
    have h1 := hle x.val x.property
    have hsum : ∑ k ∈ Finset.univ.filter (· ∈ S), Fintype.card (x.val ⟶ k) * d k =
        d (hcyc.next x).val := by
      have hrewrite : ∀ k ∈ Finset.univ.filter (· ∈ S),
          Fintype.card (x.val ⟶ k) * d k =
            if k = (hcyc.next x).val then d k else 0 := fun k hk ↦ by
        rw [hcyc.card_hom_eq_ite x k (Finset.mem_filter.mp hk).2]
        split_ifs <;> simp
      rw [Finset.sum_congr rfl hrewrite, Finset.sum_ite_eq']
      rw [ite_eq_left (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcyc.next x).property⟩)]
    omega
  have hiter : ∀ (r : ℕ) (x : FullSubquiver S), d x.val ≤ d (hcyc.next^[r] x).val := fun r ↦ by
    induction r with
    | zero => intro _; exact le_rfl
    | succ r ih =>
      intro x
      rw [Function.iterate_succ_apply']
      exact (ih x).trans (hstep _)
  obtain ⟨p⟩ := hcyc.2.1 i hi j hj
  obtain ⟨q⟩ := hcyc.2.1 j hj i hi
  have hij : d i ≤ d j := by
    have h := hiter p.length ⟨i, hi⟩
    rwa [← hcyc.eq_iterate_next_of_path p] at h
  have hji : d j ≤ d i := by
    have h := hiter q.length ⟨j, hj⟩
    rwa [← hcyc.eq_iterate_next_of_path q] at h
  exact le_antisymm hij hji

end IsOrientedCycleOn

end OrientedCycle

/-! ### 4. Simple dimension vectors and Euler-form inequalities -/

section SimpleDimVectorDef

/-- Casting `Pi.single i 1 : Q → ℕ` to `ℤ` equals `Pi.single i 1 : Q → ℤ`. -/
theorem natCast_comp_single {Q : Type v} [DecidableEq Q] (i : Q) :
    (Nat.cast ∘ (Pi.single i 1 : Q → ℕ) : Q → ℤ) = (Pi.single i 1 : Q → ℤ) := by
  funext j
  simp [Pi.single_apply]

variable {Q : Type v} [Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]

/-- Nonpositivity of `eulerForm Q (Pi.single i 1) d` is equivalent to the outgoing dimension bound
`d i ≤ ∑ b, |i ⟶ b| · d b`. -/
theorem eulerForm_single_left_le_zero_iff [DecidableEq Q] (d : Q → ℕ) (i : Q) :
    TauCeti.eulerForm Q (Nat.cast ∘ Pi.single i 1) (Nat.cast ∘ d) ≤ 0 ↔
      d i ≤ ∑ b : Q, Fintype.card (i ⟶ b) * d b := by
  rw [natCast_comp_single, TauCeti.eulerForm_single_left]
  simp only [Function.comp_apply, sub_nonpos]
  exact_mod_cast Iff.rfl

/-- Nonpositivity of `eulerForm Q d (Pi.single i 1)` is equivalent to the incoming dimension bound
`d i ≤ ∑ a, |a ⟶ i| · d a`. -/
theorem eulerForm_single_right_le_zero_iff [DecidableEq Q] (d : Q → ℕ) (i : Q) :
    TauCeti.eulerForm Q (Nat.cast ∘ d) (Nat.cast ∘ Pi.single i 1) ≤ 0 ↔
      d i ≤ ∑ a : Q, Fintype.card (a ⟶ i) * d a := by
  rw [natCast_comp_single, TauCeti.eulerForm_single_right]
  simp only [Function.comp_apply, sub_nonpos]
  exact_mod_cast Iff.rfl

end SimpleDimVectorDef

section IsSimpleDimVectorAPI

/-- **Le Bruyn--Procesi combinatorial characterization of simple dimension vectors**: a dimension
vector `d : Q → ℕ` is a **simple dimension vector** (`Quiver.IsSimpleDimVector Q d`) if either:
1. `d = e_i` for a loopless vertex `i`; or
2. `dimSupport d` is an oriented cycle and `d i = 1` for all `i ∈ dimSupport d`; or
3. `dimSupport d` is nonempty, strongly connected, not an oriented cycle, and `⟨d, e_i⟩ ≤ 0` and
   `⟨e_i, d⟩ ≤ 0` for all `i : Q`. -/
def IsSimpleDimVector (Q : Type v) [Quiver.{w} Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] (d : Q → ℕ) : Prop :=
  let _ := Classical.decEq Q
  (∃ i : Q, d = Pi.single i 1 ∧ IsEmpty (i ⟶ i)) ∨
  (IsOrientedCycleOn Q (dimSupport d) ∧ ∀ i ∈ dimSupport d, d i = 1) ∨
  ((dimSupport d).Nonempty ∧ IsStronglyConnectedOn Q (dimSupport d) ∧
    ¬ IsOrientedCycleOn Q (dimSupport d) ∧
    ∀ i : Q, TauCeti.eulerForm Q (Nat.cast ∘ d) (Nat.cast ∘ Pi.single i 1) ≤ 0 ∧
             TauCeti.eulerForm Q (Nat.cast ∘ Pi.single i 1) (Nat.cast ∘ d) ≤ 0)

variable {Q : Type v} [Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]

/-- Definitional unfolding of `Quiver.IsSimpleDimVector`. -/
theorem isSimpleDimVector_def (d : Q → ℕ) :
    IsSimpleDimVector Q d =
      (let _ := Classical.decEq Q
      (∃ i : Q, d = Pi.single i 1 ∧ IsEmpty (i ⟶ i)) ∨
      (IsOrientedCycleOn Q (dimSupport d) ∧ ∀ i ∈ dimSupport d, d i = 1) ∨
      ((dimSupport d).Nonempty ∧ IsStronglyConnectedOn Q (dimSupport d) ∧
        ¬ IsOrientedCycleOn Q (dimSupport d) ∧
        ∀ i : Q, TauCeti.eulerForm Q (Nat.cast ∘ d) (Nat.cast ∘ Pi.single i 1) ≤ 0 ∧
                 TauCeti.eulerForm Q (Nat.cast ∘ Pi.single i 1) (Nat.cast ∘ d) ≤ 0)) := by rfl

/-- Characterization of `Quiver.IsSimpleDimVector` with an explicit `[DecidableEq Q]`. -/
theorem isSimpleDimVector_iff [DecidableEq Q] (d : Q → ℕ) :
    IsSimpleDimVector Q d ↔
      (∃ i : Q, d = Pi.single i 1 ∧ IsEmpty (i ⟶ i)) ∨
      (IsOrientedCycleOn Q (dimSupport d) ∧ ∀ i ∈ dimSupport d, d i = 1) ∨
      ((dimSupport d).Nonempty ∧ IsStronglyConnectedOn Q (dimSupport d) ∧
        ¬ IsOrientedCycleOn Q (dimSupport d) ∧
        ∀ i : Q, TauCeti.eulerForm Q (Nat.cast ∘ d) (Nat.cast ∘ Pi.single i 1) ≤ 0 ∧
                 TauCeti.eulerForm Q (Nat.cast ∘ Pi.single i 1) (Nat.cast ∘ d) ≤ 0) := by
  rw [isSimpleDimVector_def]
  have hdec : Classical.decEq Q = ‹DecidableEq Q› := Subsingleton.elim _ _
  rw [hdec]

end IsSimpleDimVectorAPI

/-! ### 5. Combinatorial dichotomy for Case (3) simple dimension vectors -/

section CombinatorialDichotomyHelpers

/-- Existence of a non-loop outgoing arrow from `a` along any path to a distinct vertex `b`. -/
private theorem exists_ne_out_arrow_of_path {Q : Type v} [Quiver.{w} Q]
    [∀ a b : Q, Fintype (a ⟶ b)] {a b : Q} (p : Path a b) (hab : a ≠ b) :
    ∃ z : Q, z ≠ a ∧ 0 < Fintype.card (a ⟶ z) := by
  classical
  induction p with
  | nil => exact absurd rfl hab
  | @cons u z _ e ih =>
    by_cases hau : a = u
    · subst hau
      exact ⟨z, hab.symm, Fintype.card_pos_iff.mpr ⟨e⟩⟩
    · exact ih hau

/-- Existence of a non-loop incoming arrow into `b` along any path from a distinct vertex `a`. -/
private theorem exists_ne_in_arrow_of_path {Q : Type v} [Quiver.{w} Q]
    [∀ a b : Q, Fintype (a ⟶ b)] {a b : Q} (p : Path a b) (hab : a ≠ b) :
    ∃ z : Q, z ≠ b ∧ 0 < Fintype.card (z ⟶ b) := by
  classical
  induction p with
  | nil => exact absurd rfl hab
  | @cons u z _ e ih =>
    by_cases huz : u = z
    · subst huz
      exact ih hab
    · exact ⟨u, huz, Fintype.card_pos_iff.mpr ⟨e⟩⟩

/-- Weighted strict inequality after decrementing `i` when a non-`i` neighbor has positive weight.
-/
private theorem strict_sum_at_decrement {Q : Type v} [Fintype Q] [DecidableEq Q]
    {d w : Q → ℕ} {i : Q} (hd_pos : ∀ a : Q, 0 < d a) (hi2 : 2 ≤ d i)
    (hle : d i ≤ ∑ x : Q, w x * d x) (hne : ∃ z : Q, z ≠ i ∧ 0 < w z) :
    (d i - 1) < ∑ x : Q, w x * (if x = i then d i - 1 else d x) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ite_eq_left rfl]
  have herase : ∑ x ∈ Finset.univ.erase i, w x * (if x = i then d i - 1 else d x) =
      ∑ x ∈ Finset.univ.erase i, w x * d x :=
    Finset.sum_congr rfl fun x hx ↦ by rw [ite_eq_right (Finset.ne_of_mem_erase hx)]
  rw [herase]
  by_cases hloop : w i = 0
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hloop, zero_mul, zero_add] at hle
    rw [hloop, zero_mul, zero_add]
    omega
  · obtain ⟨z₀, hz₀ne, hz₀pos⟩ := hne
    have hterm : 1 ≤ w z₀ * d z₀ := Nat.succ_le_of_lt (Nat.mul_pos hz₀pos (hd_pos z₀))
    have hrest : 1 ≤ ∑ x ∈ Finset.univ.erase i, w x * d x :=
      hterm.trans (Finset.single_le_sum (f := fun x ↦ w x * d x) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_erase.mpr ⟨hz₀ne, Finset.mem_univ _⟩))
    have hmul : d i - 1 ≤ w i * (d i - 1) := Nat.le_mul_of_pos_left _ (by omega)
    omega

/-- Arithmetic characterization of failure of a weighted degree bound after decrementing a maximal
vertex `i`. -/
private theorem unique_neighbor_of_decrement_fail {Q : Type v} [Fintype Q] [DecidableEq Q]
    {d w : Q → ℕ} {M : ℕ} (hM2 : 2 ≤ M)
    (hd_pos : ∀ a : Q, 0 < d a) (hd_le : ∀ a : Q, d a ≤ M)
    {i j : Q} (hdi : d i = M)
    (hfail : ∑ x : Q, w x * (if x = i then d i - 1 else d x) < d j)
    (hhold : d j ≤ ∑ x : Q, w x * d x) :
    d j = M ∧ w i = 1 ∧ ∀ x : Q, x ≠ i → w x = 0 := by
  let R := ∑ x ∈ Finset.univ.erase i, w x * d x
  have hsum1 : ∑ x : Q, w x * (if x = i then d i - 1 else d x) = w i * (M - 1) + R := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ite_eq_left rfl, hdi]
    congr 1
    exact Finset.sum_congr rfl fun x hx ↦ by rw [ite_eq_right (Finset.ne_of_mem_erase hx)]
  have hsum2 : ∑ x : Q, w x * d x = w i * M + R := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdi]
  rw [hsum1] at hfail
  rw [hsum2] at hhold
  have hdj_le : d j ≤ M := hd_le j
  have hcard_pos : 1 ≤ w i := by
    by_contra h0
    have hc : w i = 0 := by omega
    rw [hc, zero_mul, zero_add] at hfail hhold
    omega
  have hcard_le1 : w i ≤ 1 := by
    by_contra h2
    have hc : 2 ≤ w i := by omega
    have hmul : 2 * (M - 1) ≤ w i * (M - 1) := Nat.mul_le_mul_right _ hc
    omega
  have hcard1 : w i = 1 := by omega
  rw [hcard1, one_mul] at hfail
  have hR0 : R = 0 := by omega
  have hdjM : d j = M := by omega
  refine ⟨hdjM, hcard1, fun x hxi ↦ ?_⟩
  have hmem : x ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hxi, Finset.mem_univ _⟩
  rcases mul_eq_zero.mp ((Finset.sum_eq_zero_iff.mp hR0) x hmem) with h | h
  · exact h
  · exact absurd h (Nat.ne_of_gt (hd_pos x))

/-- An infinite sequence of unique-incoming steps forces a strongly connected quiver to be an
oriented cycle. -/
private theorem isOrientedCycleOn_of_unique_in_chain {Q : Type v} [Quiver.{w} Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] (hsc : IsStronglyConnected Q) {f : ℕ → Q}
    (hstep : ∀ r : ℕ, Fintype.card (f r ⟶ f (r + 1)) = 1 ∧
      ∀ x : Q, x ≠ f r → Fintype.card (x ⟶ f (r + 1)) = 0) :
    IsOrientedCycleOn Q Set.univ := by
  classical
  obtain ⟨p, q, hpq, heq⟩ := Finite.exists_ne_map_eq_of_infinite f
  wlog hlt : p < q generalizing p q
  · exact this q p hpq.symm heq.symm (by omega)
  let C : Set Q := {w : Q | ∃ r : ℕ, p ≤ r ∧ r < q ∧ f r = w}
  have hC_in : ∀ w ∈ C, (∑ x : Q, Fintype.card (x ⟶ w)) = 1 ∧
      ∀ x : Q, Nonempty (x ⟶ w) → x ∈ C := by
    rintro w ⟨r, hpr, hrq, rfl⟩
    let prev : ℕ := if r = p then q - 1 else r - 1
    have hprev_mem : p ≤ prev ∧ prev < q := by dsimp only [prev]; split_ifs <;> omega
    have hprev_succ : f (prev + 1) = f r := by
      dsimp only [prev]
      split_ifs with hrp
      · rw [show q - 1 + 1 = q by omega, hrp, heq.symm]
      · rw [show r - 1 + 1 = r by omega]
    have hs := hstep prev
    rw [hprev_succ] at hs
    refine ⟨?_, fun x ⟨e⟩ ↦ ?_⟩
    · rw [Finset.sum_eq_single (f prev)]
      · exact hs.1
      · intro x _ hx; exact hs.2 x hx
      · intro h; exact absurd (Finset.mem_univ _) h
    · by_contra hxne
      have hx : x ≠ f prev := fun h ↦ hxne ⟨prev, hprev_mem.1, hprev_mem.2, h.symm⟩
      have hpos : 0 < Fintype.card (x ⟶ f r) := Fintype.card_pos_iff.mpr ⟨e⟩
      have h0 := hs.2 x hx
      omega
  have hC_univ : ∀ z : Q, z ∈ C := fun z ↦ by
    obtain ⟨path⟩ := hsc z (f p)
    have hback : ∀ {a b : Q}, Path a b → b ∈ C → a ∈ C := by
      intro a b path
      induction path with
      | nil => exact id
      | @cons u v _ e ih => intro hv; exact ih ((hC_in v hv).2 u ⟨e⟩)
    exact hback path ⟨p, le_rfl, hlt, rfl⟩
  have htot : (∑ a : Q, ∑ b : Q, Fintype.card (a ⟶ b)) = Fintype.card Q := by
    rw [Finset.sum_comm]
    calc
      ∑ b : Q, ∑ a : Q, Fintype.card (a ⟶ b) = ∑ _b : Q, 1 :=
        Finset.sum_congr rfl fun b _ ↦ (hC_in b (hC_univ b)).1
      _ = Fintype.card Q := by simp
  rw [isOrientedCycleOn_iff_card_arrows_eq_card ⟨f p, trivial⟩
    ((isStronglyConnectedOn_univ_iff Q).mpr hsc)]
  simpa using htot

/-- Dual: an infinite sequence of unique-outgoing steps forces a strongly connected quiver to be an
oriented cycle. -/
private theorem isOrientedCycleOn_of_unique_out_chain {Q : Type v} [Quiver.{w} Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] (hsc : IsStronglyConnected Q) {g : ℕ → Q}
    (hstep : ∀ r : ℕ, Fintype.card (g (r + 1) ⟶ g r) = 1 ∧
      ∀ y : Q, y ≠ g r → Fintype.card (g (r + 1) ⟶ y) = 0) :
    IsOrientedCycleOn Q Set.univ := by
  classical
  obtain ⟨p, q, hpq, heq⟩ := Finite.exists_ne_map_eq_of_infinite g
  wlog hlt : p < q generalizing p q
  · exact this q p hpq.symm heq.symm (by omega)
  let C : Set Q := {w : Q | ∃ r : ℕ, p ≤ r ∧ r < q ∧ g r = w}
  have hC_out : ∀ w ∈ C, (∑ y : Q, Fintype.card (w ⟶ y)) = 1 ∧
      ∀ y : Q, Nonempty (w ⟶ y) → y ∈ C := by
    rintro w ⟨r, hpr, hrq, rfl⟩
    let prev : ℕ := if r = p then q - 1 else r - 1
    have hprev_mem : p ≤ prev ∧ prev < q := by dsimp only [prev]; split_ifs <;> omega
    have hprev_succ : g (prev + 1) = g r := by
      dsimp only [prev]
      split_ifs with hrp
      · rw [show q - 1 + 1 = q by omega, hrp, heq.symm]
      · rw [show r - 1 + 1 = r by omega]
    have hs := hstep prev
    rw [hprev_succ] at hs
    refine ⟨?_, fun y ⟨e⟩ ↦ ?_⟩
    · rw [Finset.sum_eq_single (g prev)]
      · exact hs.1
      · intro y _ hy; exact hs.2 y hy
      · intro h; exact absurd (Finset.mem_univ _) h
    · by_contra hyne
      have hy : y ≠ g prev := fun h ↦ hyne ⟨prev, hprev_mem.1, hprev_mem.2, h.symm⟩
      have hpos : 0 < Fintype.card (g r ⟶ y) := Fintype.card_pos_iff.mpr ⟨e⟩
      have h0 := hs.2 y hy
      omega
  have hC_univ : ∀ z : Q, z ∈ C := fun z ↦ by
    obtain ⟨path⟩ := hsc (g p) z
    have hfwd : ∀ {a b : Q}, Path a b → a ∈ C → b ∈ C := by
      intro a b path
      induction path with
      | nil => exact id
      | @cons u v _ e ih => intro ha; exact (hC_out u (ih ha)).2 v ⟨e⟩
    exact hfwd path ⟨p, le_rfl, hlt, rfl⟩
  have htot : (∑ a : Q, ∑ b : Q, Fintype.card (a ⟶ b)) = Fintype.card Q := by
    calc
      ∑ a : Q, ∑ b : Q, Fintype.card (a ⟶ b) = ∑ _a : Q, 1 :=
        Finset.sum_congr rfl fun a _ ↦ (hC_out a (hC_univ a)).1
      _ = Fintype.card Q := by simp
  rw [isOrientedCycleOn_iff_card_arrows_eq_card ⟨g p, trivial⟩
    ((isStronglyConnectedOn_univ_iff Q).mpr hsc)]
  simpa using htot

end CombinatorialDichotomyHelpers

section CombinatorialDichotomy

variable {Q : Type v} [Quiver.{w} Q] [Fintype Q] [DecidableEq Q]
  [∀ a b : Q, Fintype (a ⟶ b)]

private theorem euler_strict_at_decrement {d : Q → ℕ}
    (hcard : 2 ≤ Fintype.card Q) (hd_pos : ∀ a : Q, 0 < d a)
    (hsc : IsStronglyConnected Q)
    (heuler_in : ∀ a : Q, d a ≤ ∑ x : Q, Fintype.card (x ⟶ a) * d x)
    (heuler_out : ∀ a : Q, d a ≤ ∑ y : Q, Fintype.card (a ⟶ y) * d y)
    {i : Q} (hi2 : 2 ≤ d i) :
    let d' : Q → ℕ := fun a ↦ if a = i then d i - 1 else d a
    d' i < ∑ x : Q, Fintype.card (x ⟶ i) * d' x ∧
    d' i < ∑ y : Q, Fintype.card (i ⟶ y) * d' y := by
  intro d'
  have hex : ∃ j : Q, j ≠ i := by
    by_contra h
    push Not at h
    have hle : Fintype.card Q ≤ 1 :=
      Fintype.card_le_one_iff_subsingleton.mpr ⟨fun a b ↦ (h a).trans (h b).symm⟩
    omega
  obtain ⟨j, hji⟩ := hex
  obtain ⟨p⟩ := hsc i j
  obtain ⟨q⟩ := hsc j i
  have hne_out := exists_ne_out_arrow_of_path p hji.symm
  have hne_in := exists_ne_in_arrow_of_path q hji
  dsimp only [d']
  rw [ite_eq_left rfl]
  exact ⟨strict_sum_at_decrement (w := fun x ↦ Fintype.card (x ⟶ i)) hd_pos hi2
      (heuler_in i) hne_in,
    strict_sum_at_decrement (w := fun y ↦ Fintype.card (i ⟶ y)) hd_pos hi2
      (heuler_out i) hne_out⟩

/-- **Le Bruyn--Procesi Combinatorial Dichotomy**: on a non-cyclic strongly connected finite quiver
with at least two vertices and a strictly positive dimension vector `d` having maximum `≥ 2` and
nonpositive Euler pairings against all simple vectors, either:
1. *(Unit-decrement move)* there exists `i : Q` with `2 ≤ d i` such that `d' = d - e_i` still
   satisfies all Euler inequalities and `⟨d', e_i⟩ < 0`, `⟨e_i, d'⟩ < 0`; or
2. *(Arrow-contraction move)* there exist distinct vertices `u ≠ v` with `2 ≤ d u`, `d u = d v`,
   a unique arrow `u ⟶ v`, no other outgoing arrows from `u`, and no other incoming arrows into `v`.
-/
theorem combinatorial_dichotomy_of_isSimpleDimVector {d : Q → ℕ}
    (hcard : 2 ≤ Fintype.card Q) (hd_pos : ∀ a : Q, 0 < d a) (hM_ex : ∃ a : Q, 2 ≤ d a)
    (hsc : IsStronglyConnected Q) (hnc : ¬ IsOrientedCycleOn Q Set.univ)
    (heuler_in : ∀ a : Q, d a ≤ ∑ x : Q, Fintype.card (x ⟶ a) * d x)
    (heuler_out : ∀ a : Q, d a ≤ ∑ y : Q, Fintype.card (a ⟶ y) * d y) :
    (∃ i : Q, 2 ≤ d i ∧
      let d' : Q → ℕ := fun a ↦ if a = i then d i - 1 else d a
      (∀ a : Q, d' a ≤ ∑ x : Q, Fintype.card (x ⟶ a) * d' x) ∧
      (∀ a : Q, d' a ≤ ∑ y : Q, Fintype.card (a ⟶ y) * d' y) ∧
      d' i < ∑ x : Q, Fintype.card (x ⟶ i) * d' x ∧
      d' i < ∑ y : Q, Fintype.card (i ⟶ y) * d' y) ∨
    (∃ u v : Q, u ≠ v ∧ 2 ≤ d u ∧ d u = d v ∧ Fintype.card (u ⟶ v) = 1 ∧
      (∀ b : Q, b ≠ v → Fintype.card (u ⟶ b) = 0) ∧
      (∀ a : Q, a ≠ u → Fintype.card (a ⟶ v) = 0)) := by
  by_contra hboth
  push Not at hboth
  obtain ⟨hno1, hno3⟩ := hboth
  have hQne : Nonempty Q := Fintype.card_pos_iff.mp (by omega)
  let M : ℕ := Finset.univ.sup d
  have hd_le : ∀ a : Q, d a ≤ M := fun a ↦ Finset.le_sup (f := d) (Finset.mem_univ a)
  obtain ⟨v₀, -, hv₀_max⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty d
  have hM2 : 2 ≤ M := by
    obtain ⟨a, ha⟩ := hM_ex
    exact ha.trans (hd_le a)
  have hstep : ∀ i : Q, d i = M →
      (∃ j : Q, j ≠ i ∧ d j = M ∧ Fintype.card (i ⟶ j) = 1 ∧
        ∀ x : Q, x ≠ i → Fintype.card (x ⟶ j) = 0) ∨
      (∃ j : Q, j ≠ i ∧ d j = M ∧ Fintype.card (j ⟶ i) = 1 ∧
        ∀ y : Q, y ≠ i → Fintype.card (j ⟶ y) = 0) := by
    intro i hdi
    have hi2 : 2 ≤ d i := by omega
    have hstrict := euler_strict_at_decrement hcard hd_pos hsc heuler_in heuler_out hi2
    have hfail := hno1 i hi2
    by_cases hin_ok : ∀ a : Q,
        (if a = i then d i - 1 else d a) ≤
          ∑ x : Q, Fintype.card (x ⟶ a) * (if x = i then d i - 1 else d x)
    · have hout_fail : ¬ ∀ a : Q,
          (if a = i then d i - 1 else d a) ≤
            ∑ y : Q, Fintype.card (a ⟶ y) * (if y = i then d i - 1 else d y) :=
        fun hout_ok ↦ hfail ⟨hin_ok, hout_ok, hstrict.1, hstrict.2⟩
      push Not at hout_fail
      obtain ⟨j, hj⟩ := hout_fail
      have hji : j ≠ i := fun h ↦ by
        subst h
        exact absurd hstrict.2 (not_lt.mpr (le_of_lt hj))
      rw [ite_eq_right hji] at hj
      obtain ⟨hdjM, hc1, hrest⟩ :=
        unique_neighbor_of_decrement_fail (w := fun y ↦ Fintype.card (j ⟶ y))
          hM2 hd_pos hd_le hdi hj (heuler_out j)
      exact Or.inr ⟨j, hji, hdjM, hc1, hrest⟩
    · push Not at hin_ok
      obtain ⟨j, hj⟩ := hin_ok
      have hji : j ≠ i := fun h ↦ by
        subst h
        exact absurd hstrict.1 (not_lt.mpr (le_of_lt hj))
      rw [ite_eq_right hji] at hj
      obtain ⟨hdjM, hc1, hrest⟩ :=
        unique_neighbor_of_decrement_fail (w := fun x ↦ Fintype.card (x ⟶ j))
          hM2 hd_pos hd_le hdi hj (heuler_in j)
      exact Or.inl ⟨j, hji, hdjM, hc1, hrest⟩
  have hfwd_next : ∀ {u v : Q}, u ≠ v → d u = M → d v = M → Fintype.card (u ⟶ v) = 1 →
      (∀ x : Q, x ≠ u → Fintype.card (x ⟶ v) = 0) →
      ∃ w : Q, w ≠ v ∧ d w = M ∧ Fintype.card (v ⟶ w) = 1 ∧
        ∀ x : Q, x ≠ v → Fintype.card (x ⟶ w) = 0 := by
    intro u v huv hdu hdv hc1 hin0
    rcases hstep v hdv with hf | ⟨w, _, _, _, hout0⟩
    · exact hf
    · have hwu : w = u := by
        by_contra hne
        have := hin0 w hne
        omega
      subst hwu
      obtain ⟨a, hau, hpos⟩ := hno3 w v huv (by omega) (hdu.trans hdv.symm) hc1 hout0
      exact absurd (hin0 a hau) hpos
  have hbwd_next : ∀ {u v : Q}, u ≠ v → d u = M → d v = M → Fintype.card (u ⟶ v) = 1 →
      (∀ y : Q, y ≠ v → Fintype.card (u ⟶ y) = 0) →
      ∃ w : Q, w ≠ u ∧ d w = M ∧ Fintype.card (w ⟶ u) = 1 ∧
        ∀ y : Q, y ≠ u → Fintype.card (w ⟶ y) = 0 := by
    intro u v huv hdu hdv hc1 hout0
    rcases hstep u hdu with ⟨w, _, _, _, hin0⟩ | hb
    · have hwv : w = v := by
        by_contra hne
        have := hout0 w hne
        omega
      subst hwv
      obtain ⟨a, hau, hpos⟩ := hno3 u w huv (by omega) (hdu.trans hdv.symm) hc1 hout0
      exact absurd (hin0 a hau) hpos
    · exact hb
  rcases hstep v₀ hv₀_max.symm with
    ⟨v₁, hv₁ne, hv₁M, hv₁c, hv₁in⟩ | ⟨v₁, hv₁ne, hv₁M, hv₁c, hv₁out⟩
  · let State := {p : Q × Q // p.1 ≠ p.2 ∧ d p.1 = M ∧ d p.2 = M ∧
      Fintype.card (p.1 ⟶ p.2) = 1 ∧ ∀ x : Q, x ≠ p.1 → Fintype.card (x ⟶ p.2) = 0}
    let nextS : State → State := fun s ↦
      let h := hfwd_next s.property.1 s.property.2.1 s.property.2.2.1 s.property.2.2.2.1
          s.property.2.2.2.2
      ⟨(s.val.2, h.choose), h.choose_spec.1.symm, s.property.2.2.1, h.choose_spec.2.1,
        h.choose_spec.2.2.1, h.choose_spec.2.2.2⟩
    let s₀ : State := ⟨(v₀, v₁), hv₁ne.symm, hv₀_max.symm, hv₁M, hv₁c, hv₁in⟩
    let f : ℕ → Q := fun r ↦ (nextS^[r] s₀).val.1
    have hf_step : ∀ r : ℕ, Fintype.card (f r ⟶ f (r + 1)) = 1 ∧
        ∀ x : Q, x ≠ f r → Fintype.card (x ⟶ f (r + 1)) = 0 := fun r ↦ by
      have hsucc : f (r + 1) = (nextS^[r] s₀).val.2 := by
        simp only [f, Function.iterate_succ_apply', nextS]
      rw [hsucc]
      exact ⟨(nextS^[r] s₀).property.2.2.2.1, (nextS^[r] s₀).property.2.2.2.2⟩
    exact hnc (isOrientedCycleOn_of_unique_in_chain hsc hf_step)
  · let State := {p : Q × Q // p.1 ≠ p.2 ∧ d p.1 = M ∧ d p.2 = M ∧
      Fintype.card (p.1 ⟶ p.2) = 1 ∧ ∀ y : Q, y ≠ p.2 → Fintype.card (p.1 ⟶ y) = 0}
    let nextS : State → State := fun s ↦
      let h := hbwd_next s.property.1 s.property.2.1 s.property.2.2.1 s.property.2.2.2.1
          s.property.2.2.2.2
      ⟨(h.choose, s.val.1), h.choose_spec.1, h.choose_spec.2.1, s.property.2.1,
        h.choose_spec.2.2.1, h.choose_spec.2.2.2⟩
    let s₀ : State := ⟨(v₁, v₀), hv₁ne, hv₁M, hv₀_max.symm, hv₁c, hv₁out⟩
    let g : ℕ → Q := fun r ↦ (nextS^[r] s₀).val.2
    have hg_step : ∀ r : ℕ, Fintype.card (g (r + 1) ⟶ g r) = 1 ∧
        ∀ y : Q, y ≠ g r → Fintype.card (g (r + 1) ⟶ y) = 0 := fun r ↦ by
      have hsucc : g (r + 1) = (nextS^[r] s₀).val.1 := by
        simp only [g, Function.iterate_succ_apply', nextS]
      rw [hsucc]
      exact ⟨(nextS^[r] s₀).property.2.2.2.1, (nextS^[r] s₀).property.2.2.2.2⟩
    exact hnc (isOrientedCycleOn_of_unique_out_chain hsc hg_step)

end CombinatorialDichotomy

/-! ### 6. Arrow-contraction quiver and combinatorial preservation -/

section ArrowContraction

/-- The vertex type obtained by contracting an arrow `u ⟶ v` (identifying `v` with `u` and deleting
`v` from the vertex set). -/
@[ext]
structure ContractedQuiver {Q : Type v} (u v : Q) : Type v where
  /-- The underlying vertex in `Q`, distinct from `v`. -/
  val : Q
  /-- Proof that this vertex is not the deleted vertex `v`. -/
  ne_tgt : val ≠ v

namespace ContractedQuiver

variable {Q : Type v}

/-- Equivalence identifying `ContractedQuiver u v` with `{x : Q // x ≠ v}`. -/
def equivSubtype (u v : Q) : ContractedQuiver u v ≃ {x : Q // x ≠ v} where
  toFun x := ⟨x.val, x.ne_tgt⟩
  invFun x := ⟨x.val, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instDecidableEq [DecidableEq Q] (u v : Q) : DecidableEq (ContractedQuiver u v) :=
  fun x y ↦ decidable_of_iff (x.val = y.val)
    ⟨fun h ↦ ContractedQuiver.ext h, fun h ↦ congrArg val h⟩

instance instFintype [Fintype Q] [DecidableEq Q] (u v : Q) : Fintype (ContractedQuiver u v) :=
  Fintype.ofEquiv {x : Q // x ≠ v} (equivSubtype u v).symm

/-- Quiver structure on `ContractedQuiver u v`: arrows leaving `u` in the contracted quiver are the
arrows leaving `v` in `Q`, while all other arrows retain their source and target. -/
instance instQuiver [Quiver.{w} Q] [DecidableEq Q] (u v : Q) :
    Quiver.{w} (ContractedQuiver u v) where
  Hom x y := if x.val = u then (v ⟶ y.val) else (x.val ⟶ y.val)

instance instFintypeHom [Quiver.{w} Q] [DecidableEq Q] [∀ a b : Q, Fintype (a ⟶ b)]
    (u v : Q) (x y : ContractedQuiver u v) : Fintype (x ⟶ y) := by
  change Fintype (if x.val = u then (v ⟶ y.val) else (x.val ⟶ y.val))
  split_ifs <;> infer_instance

/-- Helper converting a sum over `ContractedQuiver u v` to a sum over `Finset.univ.erase v`. -/
private theorem sum_eq_erase [Fintype Q] [DecidableEq Q] (u v : Q) (f : Q → ℕ) :
    (∑ x : ContractedQuiver u v, f x.val) = ∑ a ∈ Finset.univ.erase v, f a := by
  calc
    ∑ x : ContractedQuiver u v, f x.val
        = ∑ z : {z : Q // z ≠ v}, f z.val :=
          Fintype.sum_equiv (equivSubtype u v) _ _ fun _ ↦ rfl
    _ = ∑ a ∈ Finset.univ.erase v, f a :=
          (Finset.sum_subtype (Finset.univ.erase v) (fun a ↦ by simp) f).symm

/-- Cardinality of the contracted arrow set between `x` and `y`. -/
theorem card_hom [Quiver.{w} Q] [DecidableEq Q] [∀ a b : Q, Fintype (a ⟶ b)]
    (u v : Q) (x y : ContractedQuiver u v) :
    Fintype.card (x ⟶ y) =
      if x.val = u then Fintype.card (v ⟶ y.val) else Fintype.card (x.val ⟶ y.val) := by
  by_cases h : x.val = u
  · have heq : (x ⟶ y) = (v ⟶ y.val) := ite_eq_left h
    rw [ite_eq_left h]
    exact Fintype.card_congr (Equiv.cast heq)
  · have heq : (x ⟶ y) = (x.val ⟶ y.val) := ite_eq_right h
    rw [ite_eq_right h]
    exact Fintype.card_congr (Equiv.cast heq)

/-- The merged vertex `u` in `ContractedQuiver u v` when `u ≠ v`. -/
def srcVertex {u v : Q} (huv : u ≠ v) : ContractedQuiver u v :=
  ⟨u, huv⟩

/-- Vertex projection `Q → ContractedQuiver u v` collapsing `v` onto `u`. -/
def proj [DecidableEq Q] {u v : Q} (huv : u ≠ v) (a : Q) : ContractedQuiver u v :=
  if h : a = v then srcVertex huv else ⟨a, h⟩

@[simp]
theorem proj_tgt [DecidableEq Q] {u v : Q} (huv : u ≠ v) :
    proj huv v = srcVertex huv := dite_eq_left rfl

@[simp]
theorem proj_val [DecidableEq Q] {u v : Q} (huv : u ≠ v) (x : ContractedQuiver u v) :
    proj huv x.val = x := by
  simp [proj, x.ne_tgt]

/-- Contracting a unique bridge `u ⟶ v` strictly decreases the number of vertices by `1`. -/
theorem card_contracted [Fintype Q] [DecidableEq Q] (u v : Q) :
    Fintype.card (ContractedQuiver u v) + 1 = Fintype.card Q := by
  rw [Fintype.card_congr (equivSubtype u v), Fintype.card_subtype_compl]
  have h1 : Fintype.card {x : Q // x = v} = 1 := Fintype.card_unique
  have hpos : 1 ≤ Fintype.card Q := Fintype.card_pos_iff.mpr ⟨v⟩
  omega

/-- Contracting a unique bridge `u ⟶ v` strictly decreases the total dimension when `0 < d v`. -/
theorem sum_dim_lt [Fintype Q] [DecidableEq Q] {u v : Q} {d : Q → ℕ} (hdv : 0 < d v) :
    (∑ x : ContractedQuiver u v, d x.val) < ∑ a : Q, d a := by
  rw [sum_eq_erase, ← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
  omega

/-- Contracting a unique bridge `u ⟶ v` preserves strong connectivity. -/
theorem isStronglyConnected [Quiver.{w} Q] [DecidableEq Q] [∀ a b : Q, Fintype (a ⟶ b)]
    {u v : Q} (huv : u ≠ v)
    (hout_u : ∀ b : Q, b ≠ v → Fintype.card (u ⟶ b) = 0)
    (hin_v : ∀ a : Q, a ≠ u → Fintype.card (a ⟶ v) = 0)
    (hsc : IsStronglyConnected Q) :
    IsStronglyConnected (ContractedQuiver u v) := by
  have hproj_arrow : ∀ {a b : Q}, (a ⟶ b) → Nonempty (Path (proj huv a) (proj huv b)) := by
    intro a b e
    by_cases hau : a = u
    · subst hau
      have hbv : b = v := by
        by_contra hb
        have hpos : 0 < Fintype.card (a ⟶ b) := Fintype.card_pos_iff.mpr ⟨e⟩
        have h0 := hout_u b hb
        omega
      subst hbv
      have hproj_a : proj huv a = srcVertex huv := by simp [proj, huv, srcVertex]
      rw [hproj_a, proj_tgt]
      exact ⟨Path.nil⟩
    · have hbv : b ≠ v := by
        intro hb
        subst hb
        have hpos : 0 < Fintype.card (a ⟶ b) := Fintype.card_pos_iff.mpr ⟨e⟩
        have h0 := hin_v a hau
        omega
      by_cases hav : a = v
      · subst a
        rw [proj_tgt]
        have hpb : proj huv b = ⟨b, hbv⟩ := dite_eq_right hbv
        rw [hpb]
        have he' : srcVertex huv ⟶ (⟨b, hbv⟩ : ContractedQuiver u v) :=
          cast (show (v ⟶ b) = (srcVertex huv ⟶ (⟨b, hbv⟩ : ContractedQuiver u v)) by
            change (v ⟶ b) = if (srcVertex huv).val = u then (v ⟶ b) else _
            simp [srcVertex]) e
        exact ⟨he'.toPath⟩
      · have hpa : proj huv a = ⟨a, hav⟩ := dite_eq_right hav
        have hpb : proj huv b = ⟨b, hbv⟩ := dite_eq_right hbv
        rw [hpa, hpb]
        have he' : (⟨a, hav⟩ : ContractedQuiver u v) ⟶ ⟨b, hbv⟩ :=
          cast (show (a ⟶ b) = ((⟨a, hav⟩ : ContractedQuiver u v) ⟶ ⟨b, hbv⟩) by
            change (a ⟶ b) = if a = u then (v ⟶ b) else (a ⟶ b)
            rw [ite_eq_right hau]) e
        exact ⟨he'.toPath⟩
  have hproj_path : ∀ {a b : Q}, Path a b → Nonempty (Path (proj huv a) (proj huv b)) := by
    intro a b p
    induction p with
    | nil => exact ⟨Path.nil⟩
    | @cons _ _ _ e ih =>
      obtain ⟨p₁⟩ := ih
      obtain ⟨p₂⟩ := hproj_arrow e
      exact ⟨p₁.comp p₂⟩
  rw [isStronglyConnected_iff]
  intro x y
  obtain ⟨p⟩ := hsc x.val y.val
  obtain ⟨p'⟩ := hproj_path p
  rw [proj_val, proj_val] at p'
  exact ⟨p'⟩

/-- Contracting a unique bridge `u ⟶ v` reduces the total arrow count by `1`, so non-cyclicity is
preserved. -/
theorem not_isOrientedCycleOn [Quiver.{w} Q] [Fintype Q] [DecidableEq Q]
    [∀ a b : Q, Fintype (a ⟶ b)]
    {u v : Q} (huv : u ≠ v) (hcard : 2 ≤ Fintype.card Q)
    (hc1 : Fintype.card (u ⟶ v) = 1)
    (hout_u : ∀ b : Q, b ≠ v → Fintype.card (u ⟶ b) = 0)
    (hin_v : ∀ a : Q, a ≠ u → Fintype.card (a ⟶ v) = 0)
    (hsc : IsStronglyConnected Q)
    (hnc : ¬ IsOrientedCycleOn Q Set.univ) :
    ¬ IsOrientedCycleOn (ContractedQuiver u v) Set.univ := by
  have hsc' : IsStronglyConnected (ContractedQuiver u v) :=
    isStronglyConnected huv hout_u hin_v hsc
  have hne' : (Set.univ : Set (ContractedQuiver u v)).Nonempty := ⟨srcVertex huv, trivial⟩
  rw [isOrientedCycleOn_iff_card_arrows_eq_card hne'
    ((isStronglyConnectedOn_univ_iff _).mpr hsc')]
  have hgt : Fintype.card Q < ∑ a : Q, ∑ b : Q, Fintype.card (a ⟶ b) := by
    have h := (not_isOrientedCycleOn_iff_card_arrows_gt (Q := Q) (S := Set.univ)
      ⟨u, trivial⟩ ((isStronglyConnectedOn_univ_iff Q).mpr hsc)
      (Or.inl (by simpa using hcard))).mp hnc
    simpa using h
  have hrow : ∀ x : ContractedQuiver u v,
      (∑ y : ContractedQuiver u v, Fintype.card (x ⟶ y)) =
        if x.val = u then ∑ b : Q, Fintype.card (v ⟶ b)
        else ∑ b : Q, Fintype.card (x.val ⟶ b) := by
    intro x
    have hsum_sub : ∀ a : Q, a ≠ u →
        (∑ y : ContractedQuiver u v, Fintype.card (a ⟶ y.val)) =
          ∑ b : Q, Fintype.card (a ⟶ b) := fun a hau ↦ by
      rw [sum_eq_erase u v (fun b ↦ Fintype.card (a ⟶ b)),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ v), hin_v a hau, zero_add]
    by_cases hxu : x.val = u
    · rw [ite_eq_left hxu]
      have hrw : ∀ y : ContractedQuiver u v, Fintype.card (x ⟶ y) = Fintype.card (v ⟶ y.val) :=
        fun y ↦ by rw [card_hom, ite_eq_left hxu]
      simp_rw [hrw]
      exact hsum_sub v huv.symm
    · rw [ite_eq_right hxu]
      have hrw : ∀ y : ContractedQuiver u v,
          Fintype.card (x ⟶ y) = Fintype.card (x.val ⟶ y.val) :=
        fun y ↦ by rw [card_hom, ite_eq_right hxu]
      simp_rw [hrw]
      exact hsum_sub x.val hxu
  have htot_eq :
      (∑ x : ContractedQuiver u v, ∑ y : ContractedQuiver u v, Fintype.card (x ⟶ y)) + 1 =
      ∑ a : Q, ∑ b : Q, Fintype.card (a ⟶ b) := by
    simp_rw [hrow]
    have hsplit_Q : (∑ a : Q, ∑ b : Q, Fintype.card (a ⟶ b)) =
        (∑ b : Q, Fintype.card (u ⟶ b)) + (∑ b : Q, Fintype.card (v ⟶ b)) +
          ∑ a ∈ (Finset.univ.erase v).erase u, ∑ b : Q, Fintype.card (a ⟶ b) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huv, Finset.mem_univ u⟩)]
      ring
    have hu_out : (∑ b : Q, Fintype.card (u ⟶ b)) = 1 := by
      rw [Finset.sum_eq_single v]
      · exact hc1
      · intro b _ hb; exact hout_u b hb
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsplit_C : (∑ x : ContractedQuiver u v,
        if x.val = u then ∑ b : Q, Fintype.card (v ⟶ b)
        else ∑ b : Q, Fintype.card (x.val ⟶ b)) =
        (∑ b : Q, Fintype.card (v ⟶ b)) +
          ∑ a ∈ (Finset.univ.erase v).erase u, ∑ b : Q, Fintype.card (a ⟶ b) := by
      rw [sum_eq_erase u v (fun a ↦ if a = u then ∑ b : Q, Fintype.card (v ⟶ b)
          else ∑ b : Q, Fintype.card (a ⟶ b)),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huv, Finset.mem_univ u⟩),
        ite_eq_left rfl]
      congr 1
      exact Finset.sum_congr rfl fun a ha ↦ by rw [ite_eq_right (Finset.ne_of_mem_erase ha)]
    rw [hsplit_C, hsplit_Q, hu_out]
    ring
  have hcard' := card_contracted u v
  have hfilt : Finset.univ.filter (· ∈ (Set.univ : Set (ContractedQuiver u v))) = Finset.univ := by
    ext x
    simp
  rw [hfilt, Finset.card_univ]
  omega

/-- Contracting a unique bridge `u ⟶ v` with `d u = d v` preserves both Euler inequalities. -/
theorem euler_le_zero [Quiver.{w} Q] [Fintype Q] [DecidableEq Q]
    [∀ a b : Q, Fintype (a ⟶ b)]
    {u v : Q} {d : Q → ℕ} (huv : u ≠ v) (hduv : d u = d v)
    (hout_u : ∀ b : Q, b ≠ v → Fintype.card (u ⟶ b) = 0)
    (hin_v : ∀ a : Q, a ≠ u → Fintype.card (a ⟶ v) = 0)
    (heuler_in : ∀ a : Q, d a ≤ ∑ x : Q, Fintype.card (x ⟶ a) * d x)
    (heuler_out : ∀ a : Q, d a ≤ ∑ y : Q, Fintype.card (a ⟶ y) * d y)
    (x : ContractedQuiver u v) :
    d x.val ≤ (∑ y : ContractedQuiver u v, Fintype.card (y ⟶ x) * d y.val) ∧
    d x.val ≤ (∑ y : ContractedQuiver u v, Fintype.card (x ⟶ y) * d y.val) := by
  refine ⟨?_, ?_⟩
  · have hin_eq : (∑ y : ContractedQuiver u v, Fintype.card (y ⟶ x) * d y.val) =
        ∑ a : Q, Fintype.card (a ⟶ x.val) * d a := by
      have hrw : ∀ y : ContractedQuiver u v, Fintype.card (y ⟶ x) * d y.val =
          (if y.val = u then Fintype.card (v ⟶ x.val) else Fintype.card (y.val ⟶ x.val)) *
            d y.val := fun y ↦ by rw [card_hom]
      simp_rw [hrw]
      rw [sum_eq_erase u v (fun a ↦
          (if a = u then Fintype.card (v ⟶ x.val) else Fintype.card (a ⟶ x.val)) * d a),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huv, Finset.mem_univ u⟩),
        ite_eq_left rfl, hduv]
      have hrest : ∑ a ∈ (Finset.univ.erase v).erase u,
          (if a = u then Fintype.card (v ⟶ x.val) else Fintype.card (a ⟶ x.val)) * d a =
          ∑ a ∈ (Finset.univ.erase v).erase u, Fintype.card (a ⟶ x.val) * d a :=
        Finset.sum_congr rfl fun a ha ↦ by rw [ite_eq_right (Finset.ne_of_mem_erase ha)]
      rw [hrest, ← Finset.add_sum_erase _ _ (Finset.mem_univ v),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huv, Finset.mem_univ u⟩),
        hout_u x.val x.ne_tgt, zero_mul, zero_add]
    rw [hin_eq]
    exact heuler_in x.val
  · have hsum_sub : ∀ a : Q, a ≠ u →
        (∑ y : ContractedQuiver u v, Fintype.card (a ⟶ y.val) * d y.val) =
          ∑ b : Q, Fintype.card (a ⟶ b) * d b := fun a hau ↦ by
      rw [sum_eq_erase u v (fun b ↦ Fintype.card (a ⟶ b) * d b),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ v), hin_v a hau, zero_mul, zero_add]
    by_cases hxu : x.val = u
    · have hrw : ∀ y : ContractedQuiver u v,
          Fintype.card (x ⟶ y) * d y.val = Fintype.card (v ⟶ y.val) * d y.val :=
        fun y ↦ by rw [card_hom, ite_eq_left hxu]
      simp_rw [hrw]
      rw [hsum_sub v huv.symm, hxu, hduv]
      exact heuler_out v
    · have hrw : ∀ y : ContractedQuiver u v,
          Fintype.card (x ⟶ y) * d y.val = Fintype.card (x.val ⟶ y.val) * d y.val :=
        fun y ↦ by rw [card_hom, ite_eq_right hxu]
      simp_rw [hrw]
      rw [hsum_sub x.val hxu]
      exact heuler_out x.val

end ContractedQuiver

end ArrowContraction

end Quiver
