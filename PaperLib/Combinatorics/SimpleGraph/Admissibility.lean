module

public import PaperLib.Combinatorics.SimpleGraph.Degeneracy
public import PaperLib.Combinatorics.SimpleGraph.PathPacking
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generalized Coloring Numbers and $r$-Admissibility of Simple Graphs

This module develops generalized $r$-admissibility and generalized coloring numbers on simple
graphs (`SimpleGraph V`), following Kierstead–Yang, Dvořák, and Grohe–Kreutzer–Rabinovich–Siebertz.
Building on rooted $(r, X)$-path packings (`PaperLib.Combinatorics.SimpleGraph.PathPacking`),
we define strong and weak $r$-reachability sets (`strongReachableSet`, `weakReachableSet`), the
ordered and unordered invariants `orderedAdmissibility`, `orderedStrongColoringNumber`,
`orderedWeakColoringNumber`, `admissibility`, `strongColoringNumber`, and `weakColoringNumber`,
prove the hierarchy `adm_r ≤ scol_r ≤ wcol_r ≤ (r * adm_r)^r ≤ (r^2 * adm_r)^r`, radius
monotonicity, and collapse to `degeneracy` at `r = 1`, establish the edge-density bounds and
Dvořák's induced-subset elimination characterization (for both integer and real thresholds), and
verify concrete separation witnesses on `pathGraph 4`, `completeGraph (Fin 4)`, and a `6`-vertex
hierarchy witness.

## Main declarations

- `SimpleGraph.prefixSet`, `SimpleGraph.strongReachableSet`, `SimpleGraph.weakReachableSet`,
  `SimpleGraph.strongReachableSet_subset_weakReachableSet`,
  `SimpleGraph.strongReachableSet_mono_radius`, `SimpleGraph.weakReachableSet_mono_radius`,
  `SimpleGraph.orderedAdmissibility`, `SimpleGraph.orderedStrongColoringNumber`,
  `SimpleGraph.orderedWeakColoringNumber`,
  `SimpleGraph.orderedAdmissibility_le_orderedStrongColoringNumber`,
  `SimpleGraph.orderedStrongColoringNumber_le_orderedWeakColoringNumber`,
  `SimpleGraph.orderedWeakColoringNumber_le_pow`,
  `SimpleGraph.orderedWeakColoringNumber_le_sq_pow`,
  `SimpleGraph.orderedAdmissibility_one_eq_orderedStrongColoringNumber`,
  `SimpleGraph.orderedStrongColoringNumber_one_eq_orderedWeakColoringNumber`,
  `SimpleGraph.orderedAdmissibility_mono_radius`,
  `SimpleGraph.orderedStrongColoringNumber_mono_radius`,
  `SimpleGraph.orderedWeakColoringNumber_mono_radius`
- `SimpleGraph.IsAdmissibilityOrdering`, `SimpleGraph.IsAdmissible`,
  `SimpleGraph.admissibility`, `SimpleGraph.strongColoringNumber`,
  `SimpleGraph.weakColoringNumber`, `SimpleGraph.isAdmissible_iff_exists_equiv_fin`,
  `SimpleGraph.admissibility_le_iff`, `SimpleGraph.le_admissibility_iff`,
  `SimpleGraph.admissibility_le_strongColoringNumber`,
  `SimpleGraph.strongColoringNumber_le_weakColoringNumber`,
  `SimpleGraph.weakColoringNumber_le_pow`, `SimpleGraph.weakColoringNumber_le_sq_pow`,
  `SimpleGraph.isAdmissibilityOrdering_one_iff_isDegeneracyOrdering`,
  `SimpleGraph.admissibility_one_eq_degeneracy`,
  `SimpleGraph.strongColoringNumber_one_eq_degeneracy`,
  `SimpleGraph.weakColoringNumber_one_eq_degeneracy`,
  `SimpleGraph.admissibility_mono_radius`, `SimpleGraph.strongColoringNumber_mono_radius`,
  `SimpleGraph.weakColoringNumber_mono_radius`, `SimpleGraph.degeneracy_le_admissibility`,
  `SimpleGraph.degeneracy_le_strongColoringNumber`, `SimpleGraph.degeneracy_le_weakColoringNumber`
- `SimpleGraph.card_edgeFinset_le_admissibility_mul_card_sub_one`,
  `SimpleGraph.card_edgeFinset_le_admissibility_mul_card`,
  `SimpleGraph.admissibility_gt_of_card_edgeFinset_gt`,
  `SimpleGraph.admissibility_gt_of_card_edgeFinset_gt_real`,
  `SimpleGraph.isAdmissible_iff_forall_nonempty_finset`,
  `SimpleGraph.admissibility_le_iff_forall_nonempty_finset`,
  `SimpleGraph.admissibility_le_real_iff_forall_nonempty_finset`,
  `SimpleGraph.admissibility_witness_pathGraph_four`,
  `SimpleGraph.weakColoringNumber_pathGraph_four_two`,
  `SimpleGraph.admissibility_witness_completeGraph_four`,
  `SimpleGraph.admissibility_hierarchy_witness_fin_six`

## References

* Christine Awofeso, Patrick Greaves, Oded Lachish, Felix Reidl, *A practical algorithm for
  2-admissibility*, arXiv:2505.03419 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

private lemma exists_first_mem_support_of_not_of_mem {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {u w : V} (p : G.Walk u w) (P : V → Prop) (hu : ¬ P u) (hw : P w) :
    ∃ (z₀ : V) (hz₀ : z₀ ∈ p.support), P z₀ ∧
      ∀ z ∈ (p.takeUntil z₀ hz₀).support, z ≠ z₀ → ¬ P z := by
  classical
  induction p with
  | nil => exact (hu hw).elim
  | @cons u' v' w' hadj q ih =>
    by_cases hv' : P v'
    · have hz₀ : v' ∈ (Walk.cons hadj q).support :=
        List.mem_cons_of_mem u' q.start_mem_support
      refine ⟨v', hz₀, hv', fun z hz hzne ↦ ?_⟩
      rw [Walk.takeUntil_cons q.start_mem_support hadj.ne, Walk.takeUntil_first] at hz
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_nil_iff,
        or_false] at hz
      rcases hz with rfl | rfl
      · exact hu
      · exact (hzne rfl).elim
    · obtain ⟨z₀, hz₀', hPz₀, hfirst⟩ := ih hv' hw
      have hz₀ : z₀ ∈ (Walk.cons hadj q).support := List.mem_cons_of_mem u' hz₀'
      have huz₀ : u' ≠ z₀ := fun heq ↦ hu (heq ▸ hPz₀)
      refine ⟨z₀, hz₀, hPz₀, fun z hz hzne ↦ ?_⟩
      rw [Walk.takeUntil_cons hz₀' huz₀] at hz
      simp only [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz'
      · exact hu
      · exact hfirst z hz' hzne

/-! ### Reachable Sets and Ordered Generalized Coloring Measures -/

section OrderedMeasures

variable {V : Type*}

/-- The strict lower-set `{w : V | w < v}` of vertices strictly preceding `v` in a preorder. -/
def prefixSet [Preorder V] (v : V) : Set V := {w : V | w < v}

/-- Definitional expansion of `SimpleGraph.prefixSet`. -/
theorem prefixSet_def [Preorder V] (v : V) : prefixSet v = {w : V | w < v} := rfl

/-- Membership characterization of `SimpleGraph.prefixSet`. -/
@[simp, grind =]
theorem mem_prefixSet_iff [Preorder V] {v w : V} : w ∈ prefixSet v ↔ w < v := Iff.rfl

/-- The set of vertices `w < u` *strongly `r`-reachable* from `u`: those `w < u` joined to `u`
by a path in `G` of length at most `r` whose internal vertices all satisfy `u < x`. -/
def strongReachableSet [Preorder V] (G : SimpleGraph V) (r : ℕ) (u : V) : Set V :=
  {w : V | w < u ∧ ∃ p : G.Walk u w, p.IsPath ∧ p.length ≤ r ∧
    ∀ x ∈ p.support, x ≠ u → x ≠ w → u < x}

/-- Definitional expansion of `SimpleGraph.strongReachableSet`. -/
theorem strongReachableSet_def [Preorder V] (G : SimpleGraph V) (r : ℕ) (u : V) :
    G.strongReachableSet r u =
      {w : V | w < u ∧ ∃ p : G.Walk u w, p.IsPath ∧ p.length ≤ r ∧
        ∀ x ∈ p.support, x ≠ u → x ≠ w → u < x} := rfl

/-- Membership characterization of `SimpleGraph.strongReachableSet`. -/
@[simp, grind =]
theorem mem_strongReachableSet_iff [Preorder V] {G : SimpleGraph V} {r : ℕ} {u w : V} :
    w ∈ G.strongReachableSet r u ↔
      w < u ∧ ∃ p : G.Walk u w, p.IsPath ∧ p.length ≤ r ∧
        ∀ x ∈ p.support, x ≠ u → x ≠ w → u < x := Iff.rfl

/-- The set of vertices `w < u` *weakly `r`-reachable* from `u`: those `w < u` joined to `u`
by a path in `G` of length at most `r` in which `w ≤ x` for every vertex `x` of the path. -/
def weakReachableSet [Preorder V] (G : SimpleGraph V) (r : ℕ) (u : V) : Set V :=
  {w : V | w < u ∧ ∃ p : G.Walk u w, p.IsPath ∧ p.length ≤ r ∧ ∀ x ∈ p.support, w ≤ x}

/-- Definitional expansion of `SimpleGraph.weakReachableSet`. -/
theorem weakReachableSet_def [Preorder V] (G : SimpleGraph V) (r : ℕ) (u : V) :
    G.weakReachableSet r u =
      {w : V | w < u ∧ ∃ p : G.Walk u w, p.IsPath ∧ p.length ≤ r ∧ ∀ x ∈ p.support, w ≤ x} :=
  rfl

/-- Membership characterization of `SimpleGraph.weakReachableSet`. -/
@[simp, grind =]
theorem mem_weakReachableSet_iff [Preorder V] {G : SimpleGraph V} {r : ℕ} {u w : V} :
    w ∈ G.weakReachableSet r u ↔
      w < u ∧ ∃ p : G.Walk u w, p.IsPath ∧ p.length ≤ r ∧ ∀ x ∈ p.support, w ≤ x := Iff.rfl

/-- Every strongly `r`-reachable vertex is weakly `r`-reachable. -/
theorem strongReachableSet_subset_weakReachableSet [Preorder V] (G : SimpleGraph V)
    (r : ℕ) (u : V) : G.strongReachableSet r u ⊆ G.weakReachableSet r u := by
  rintro w ⟨hwu, p, hp, hlen, hint⟩
  refine ⟨hwu, p, hp, hlen, fun x hx ↦ ?_⟩
  by_cases hxw : x = w
  · subst hxw; exact le_rfl
  · by_cases hxu : x = u
    · subst hxu; exact le_of_lt hwu
    · exact le_of_lt (hwu.trans (hint x hx hxu hxw))

/-- Increasing the radius bound enlarges `SimpleGraph.strongReachableSet`. -/
theorem strongReachableSet_mono_radius [Preorder V] (G : SimpleGraph V) {r₁ r₂ : ℕ}
    (hr : r₁ ≤ r₂) (u : V) : G.strongReachableSet r₁ u ⊆ G.strongReachableSet r₂ u :=
  fun _ ⟨hwu, p, hp, hlen, hint⟩ ↦ ⟨hwu, p, hp, hlen.trans hr, hint⟩

/-- Increasing the radius bound enlarges `SimpleGraph.weakReachableSet`. -/
theorem weakReachableSet_mono_radius [Preorder V] (G : SimpleGraph V) {r₁ r₂ : ℕ}
    (hr : r₁ ≤ r₂) (u : V) : G.weakReachableSet r₁ u ⊆ G.weakReachableSet r₂ u :=
  fun _ ⟨hwu, p, hp, hlen, hmin⟩ ↦ ⟨hwu, p, hp, hlen.trans hr, hmin⟩

private lemma adj_of_walk_len_le_one {G : SimpleGraph V} {u w : V} (hne : u ≠ w)
    (p : G.Walk u w) (hlen : p.length ≤ 1) : G.Adj u w := by
  have hpos : 0 < p.length := Nat.pos_of_ne_zero fun h0 ↦ hne (Walk.eq_of_length_eq_zero h0)
  have hadj : G.Adj (p.getVert 0) (p.getVert 1) := p.adj_getVert_succ hpos
  have hlen1 : p.length = 1 := by omega
  rwa [Walk.getVert_zero, ← hlen1, Walk.getVert_length] at hadj

private lemma strongReachableSet_one_eq [Preorder V] (G : SimpleGraph V) (u : V) :
    G.strongReachableSet 1 u = G.neighborSet u ∩ prefixSet u := by
  ext w
  simp only [mem_strongReachableSet_iff, Set.mem_inter_iff, mem_neighborSet, mem_prefixSet_iff]
  refine ⟨fun ⟨hwu, p, _, hlen, _⟩ ↦ ⟨adj_of_walk_len_le_one hwu.ne' p hlen, hwu⟩,
    fun ⟨hadj, hwu⟩ ↦ ⟨hwu, Walk.cons hadj Walk.nil, Walk.IsPath.cons Walk.IsPath.nil
      (by simp [hwu.ne']), by simp, fun x hx hxu hxw ↦ ?_⟩⟩
  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_nil_iff,
    or_false] at hx
  rcases hx with rfl | rfl <;> contradiction

private lemma weakReachableSet_one_eq [Preorder V] (G : SimpleGraph V) (u : V) :
    G.weakReachableSet 1 u = G.neighborSet u ∩ prefixSet u := by
  ext w
  simp only [mem_weakReachableSet_iff, Set.mem_inter_iff, mem_neighborSet, mem_prefixSet_iff]
  refine ⟨fun ⟨hwu, p, _, hlen, _⟩ ↦ ⟨adj_of_walk_len_le_one hwu.ne' p hlen, hwu⟩,
    fun ⟨hadj, hwu⟩ ↦ ⟨hwu, Walk.cons hadj Walk.nil, Walk.IsPath.cons Walk.IsPath.nil
      (by simp [hwu.ne']), by simp, fun x hx ↦ ?_⟩⟩
  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_nil_iff,
    or_false] at hx
  rcases hx with rfl | rfl
  · exact le_of_lt hwu
  · exact le_rfl

private lemma exists_packing_hit_of_notMem [Preorder V] {G : SimpleGraph V} {r : ℕ} {u : V}
    (hfin : (prefixSet u).Finite) {P : Finset (G.RootedWalk u)}
    (hP : G.IsPathPacking r (prefixSet u) u P)
    (hPmax : #P = G.pathPackingNumber r (prefixSet u) u) {q₀ : G.RootedWalk u}
    (hq₀_not : q₀ ∉ P)
    (hq₀_unary : q₀.walk.IsPath ∧ 1 ≤ q₀.walk.length ∧ q₀.walk.length ≤ r ∧
      q₀.target ∈ prefixSet u ∧ q₀.walk.Avoids (prefixSet u)) :
    ∃ q ∈ P, ∃ y : V, y ∈ q₀.walk.support ∧ y ∈ q.walk.support ∧ y ≠ u := by
  classical
  have hnot_pack : ¬ G.IsPathPacking r (prefixSet u) u (insert q₀ P) := by
    intro hins
    have hle := le_pathPackingNumber (G := G) hfin hins
    rw [Finset.card_insert_of_notMem hq₀_not, hPmax] at hle
    omega
  rw [isPathPacking_iff] at hnot_pack
  by_contra hall
  push Not at hall
  refine hnot_pack ⟨fun q hq ↦ ?_, fun q₁ hq₁ q₂ hq₂ hne y hy₁ hy₂ ↦ ?_⟩
  · rcases Finset.mem_insert.mp hq with rfl | hqP
    · exact hq₀_unary
    · exact hP.1 q hqP
  · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hq₁) with rfl | hq₁P <;>
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hq₂) with rfl | hq₂P
    · exact (hne rfl).elim
    · exact hall q₂ hq₂P y hy₁ hy₂
    · exact hall q₁ hq₁P y hy₂ hy₁
    · exact hP.2 hq₁P hq₂P hne y hy₁ hy₂

private lemma length_dropUntil_lt [DecidableEq V] {G : SimpleGraph V} {u y w : V} (p : G.Walk u w)
    (hy : y ∈ p.support) (hyu : y ≠ u) {k : ℕ} (hlen : p.length ≤ k + 1) :
    (p.dropUntil y hy).length ≤ k := by
  have hpos : 1 ≤ (p.takeUntil y hy).length := by
    by_contra h0; exact hyu (Walk.eq_of_length_eq_zero (Nat.eq_zero_of_not_pos h0)).symm
  have hsum : (p.takeUntil y hy).length + (p.dropUntil y hy).length = p.length := by
    rw [← Walk.length_append, Walk.take_spec p hy]
  omega

section LinearOrdered

variable [Fintype V] [LinearOrder V]

/-- The ordered $r$-admissibility of `G` with respect to the ambient linear order on `V`. -/
noncomputable def orderedAdmissibility (G : SimpleGraph V) (r : ℕ) : ℕ :=
  Finset.univ.sup fun u : V ↦ G.pathPackingNumber r (prefixSet u) u

/-- Definitional expansion of `SimpleGraph.orderedAdmissibility`. -/
theorem orderedAdmissibility_def (G : SimpleGraph V) (r : ℕ) :
    G.orderedAdmissibility r =
      Finset.univ.sup fun u : V ↦ G.pathPackingNumber r (prefixSet u) u := rfl

/-- The ordered strong $r$-coloring number (minus one) of `G` with respect to the ambient linear
order on `V`. -/
noncomputable def orderedStrongColoringNumber (G : SimpleGraph V) (r : ℕ) : ℕ :=
  Finset.univ.sup fun u : V ↦ (G.strongReachableSet r u).ncard

/-- Definitional expansion of `SimpleGraph.orderedStrongColoringNumber`. -/
theorem orderedStrongColoringNumber_def (G : SimpleGraph V) (r : ℕ) :
    G.orderedStrongColoringNumber r =
      Finset.univ.sup fun u : V ↦ (G.strongReachableSet r u).ncard := rfl

/-- The ordered weak $r$-coloring number (minus one) of `G` with respect to the ambient linear
order on `V`. -/
noncomputable def orderedWeakColoringNumber (G : SimpleGraph V) (r : ℕ) : ℕ :=
  Finset.univ.sup fun u : V ↦ (G.weakReachableSet r u).ncard

/-- Definitional expansion of `SimpleGraph.orderedWeakColoringNumber`. -/
theorem orderedWeakColoringNumber_def (G : SimpleGraph V) (r : ℕ) :
    G.orderedWeakColoringNumber r =
      Finset.univ.sup fun u : V ↦ (G.weakReachableSet r u).ncard := rfl

/-- For any linear order on `V`, `orderedAdmissibility ≤ orderedStrongColoringNumber`. -/
theorem orderedAdmissibility_le_orderedStrongColoringNumber (G : SimpleGraph V) (r : ℕ) :
    G.orderedAdmissibility r ≤ G.orderedStrongColoringNumber r := by
  refine Finset.sup_mono_fun fun u _ ↦ ?_
  obtain ⟨P, hP, hcard⟩ := G.exists_isPathPacking_card_eq r (prefixSet u) u
  rw [← hcard]
  have himg : RootedWalk.target '' (P : Set (G.RootedWalk u)) ⊆ G.strongReachableSet r u := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨hpath, _, hlen, ht, hav⟩ := hP.1 p hp
    exact ⟨ht, p.walk, hpath, hlen, fun x hx hxu hxt ↦
      lt_of_le_of_ne (not_lt.mp (hav x hx hxu hxt)) (Ne.symm hxu)⟩
  calc #P = (P : Set (G.RootedWalk u)).ncard := (Set.ncard_coe_finset P).symm
    _ = (RootedWalk.target '' (P : Set (G.RootedWalk u))).ncard :=
        hP.target_injOn.ncard_image.symm
    _ ≤ (G.strongReachableSet r u).ncard := Set.ncard_le_ncard himg (Set.toFinite _)

/-- For any linear order on `V`, `orderedStrongColoringNumber ≤ orderedWeakColoringNumber`. -/
theorem orderedStrongColoringNumber_le_orderedWeakColoringNumber (G : SimpleGraph V) (r : ℕ) :
    G.orderedStrongColoringNumber r ≤ G.orderedWeakColoringNumber r :=
  Finset.sup_mono_fun fun u _ ↦
    Set.ncard_le_ncard (G.strongReachableSet_subset_weakReachableSet r u) (Set.toFinite _)

private def admBranchSeq (r a : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => a + r * a * admBranchSeq r a k

private lemma admBranchSeq_mul_add (r a k : ℕ) :
    r * a * admBranchSeq r a k + a = admBranchSeq r a k + a * (r * a) ^ k := by
  induction k with
  | zero => simp [admBranchSeq]
  | succ k ih =>
    calc r * a * admBranchSeq r a (k + 1) + a
        = r * a * (r * a * admBranchSeq r a k + a) + a := by rw [admBranchSeq]; ring
      _ = r * a * (admBranchSeq r a k + a * (r * a) ^ k) + a := by rw [ih]
      _ = admBranchSeq r a (k + 1) + a * (r * a) ^ (k + 1) := by
          rw [admBranchSeq, pow_succ]; ring

private lemma admBranchSeq_le_pow {r a k : ℕ} (hr : 1 ≤ r) (hk : k ≤ r) :
    admBranchSeq r a k ≤ (r * a) ^ k := by
  by_cases ha : a = 0
  · subst ha; induction k <;> simp [admBranchSeq]
  · have ha_pos : 1 ≤ a := Nat.pos_of_ne_zero ha
    rcases eq_or_lt_of_le hr with rfl | hr2
    · rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> simp [admBranchSeq]
    · have h2a : 2 * a ≤ r * a := Nat.mul_le_mul_right a hr2
      have hmul : (a + 1) * admBranchSeq r a k ≤ r * a * admBranchSeq r a k :=
        Nat.mul_le_mul_right _ (by omega)
      have hid := admBranchSeq_mul_add r a k
      exact Nat.le_of_mul_le_mul_left (by linarith) ha_pos

private def weakReachableWithin (G : SimpleGraph V) (k : ℕ) (u : V) : Set V :=
  {w : V | w < u ∧ ∃ p : G.Walk u w, p.IsPath ∧ p.length ≤ k ∧ ∀ z ∈ p.support, w ≤ z}

private lemma ncard_weakReachableWithin_le (G : SimpleGraph V) {r : ℕ} (k : ℕ) (hk : k ≤ r)
    (u : V) :
    (weakReachableWithin G k u).ncard ≤ admBranchSeq r (G.orderedAdmissibility r) k := by
  classical
  induction k generalizing u with
  | zero =>
    have hempty : weakReachableWithin G 0 u = ∅ := by
      ext w
      simp only [weakReachableWithin, Set.mem_ofPred_eq, nonpos_iff_eq_zero,
        Set.mem_empty_iff_false, iff_false, not_and, not_exists]
      exact fun hwu p _ hlen _ ↦ hwu.ne' (Walk.eq_of_length_eq_zero hlen)
    simp [hempty, admBranchSeq]
  | succ k ih =>
    set a : ℕ := G.orderedAdmissibility r
    have ha_u : G.pathPackingNumber r (prefixSet u) u ≤ a :=
      Finset.le_sup (f := fun w : V ↦ G.pathPackingNumber r (prefixSet w) w) (Finset.mem_univ u)
    obtain ⟨P, hP, hPcard⟩ := G.exists_isPathPacking_card_eq r (prefixSet u) u
    have hPa : #P ≤ a := hPcard ▸ ha_u
    let B : Finset V := P.biUnion fun q ↦ q.walk.support.toFinset.erase u
    let B_lt : Finset V := P.image RootedWalk.target
    have hB_card : #B ≤ r * a := by
      have hterm : ∀ q ∈ P, #(q.walk.support.toFinset.erase u) ≤ r := fun q hq ↦ by
        have herase := Finset.card_erase_add_one (List.mem_toFinset.mpr q.walk.start_mem_support)
        have hlist := List.toFinset_card_le q.walk.support
        have hsupp := q.walk.length_support
        have hlen := (hP.1 q hq).2.2.1
        omega
      calc #B ≤ ∑ q ∈ P, #(q.walk.support.toFinset.erase u) := Finset.card_biUnion_le
        _ ≤ ∑ _q ∈ P, r := Finset.sum_le_sum hterm
        _ = #P * r := by simp
        _ ≤ a * r := Nat.mul_le_mul_right r hPa
        _ = r * a := mul_comm a r
    have hBlt_card : #B_lt ≤ a := Finset.card_image_le.trans hPa
    have hsub : weakReachableWithin G (k + 1) u ⊆
        (B_lt : Set V) ∪ ⋃ y ∈ B, weakReachableWithin G k y := by
      rintro w ⟨hwu, p, hp, hlen, hmin⟩
      obtain ⟨z₀, hz₀, hz₀_lt, hfirst⟩ :=
        exists_first_mem_support_of_not_of_mem p (fun z ↦ z < u) (lt_irrefl u) hwu
      let p₀ : G.Walk u z₀ := p.takeUntil z₀ hz₀
      have hp₀_len_le : p₀.length ≤ p.length := by
        have hsum : p₀.length + (p.dropUntil z₀ hz₀).length = p.length := by
          rw [← Walk.length_append, Walk.take_spec p hz₀]
        omega
      have hp₀_pos : 1 ≤ p₀.length := by
        by_contra h0
        exact hz₀_lt.ne' (Walk.eq_of_length_eq_zero (Nat.eq_zero_of_not_pos h0))
      let q₀ : G.RootedWalk u := ⟨z₀, p₀⟩
      have hq₀_unary : q₀.walk.IsPath ∧ 1 ≤ q₀.walk.length ∧ q₀.walk.length ≤ r ∧
          q₀.target ∈ prefixSet u ∧ q₀.walk.Avoids (prefixSet u) :=
        ⟨hp.takeUntil hz₀, hp₀_pos, hp₀_len_le.trans (hlen.trans hk), hz₀_lt,
          fun x hx _ hxz hxlt ↦ hfirst x hx hxz hxlt⟩
      by_cases hq₀_mem : q₀ ∈ P
      · by_cases hwz₀ : w = z₀
        · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨q₀, hq₀_mem, hwz₀.symm⟩))
        · exact Or.inr (Set.mem_biUnion (Finset.mem_biUnion.mpr ⟨q₀, hq₀_mem,
            Finset.mem_erase.mpr ⟨hz₀_lt.ne, List.mem_toFinset.mpr q₀.walk.end_mem_support⟩⟩)
            ⟨lt_of_le_of_ne (hmin z₀ hz₀) hwz₀, p.dropUntil z₀ hz₀, hp.dropUntil hz₀,
              length_dropUntil_lt p hz₀ hz₀_lt.ne hlen,
              fun z hz ↦ hmin z (p.support_dropUntil_subset_support hz₀ hz)⟩)
      · obtain ⟨q, hqP, y, hyq₀, hyq, hyu⟩ :=
          exists_packing_hit_of_notMem (Set.toFinite _) hP hPcard hq₀_mem hq₀_unary
        have hy_supp : y ∈ p.support := p.support_takeUntil_subset_support hz₀ hyq₀
        by_cases hwy : w = y
        · have hy_target : y = q.target := by
            by_contra hyt
            exact (hP.1 q hqP).2.2.2.2 y hyq hyu hyt (hwy ▸ hwu)
          exact Or.inl (Finset.mem_coe.mpr
            (Finset.mem_image.mpr ⟨q, hqP, (hwy.trans hy_target).symm⟩))
        · exact Or.inr (Set.mem_biUnion (Finset.mem_biUnion.mpr ⟨q, hqP,
            Finset.mem_erase.mpr ⟨hyu, List.mem_toFinset.mpr hyq⟩⟩)
            ⟨lt_of_le_of_ne (hmin y hy_supp) hwy, p.dropUntil y hy_supp, hp.dropUntil hy_supp,
              length_dropUntil_lt p hy_supp hyu hlen,
              fun z hz ↦ hmin z (p.support_dropUntil_subset_support hy_supp hz)⟩)
    let W_fin : Finset V := B.biUnion fun y ↦ (Set.toFinite (weakReachableWithin G k y)).toFinset
    let U_fin : Finset V := B_lt ∪ W_fin
    have hsub_fin : weakReachableWithin G (k + 1) u ⊆ (U_fin : Set V) := by
      intro w hw
      rcases hsub hw with h1 | h2
      · exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_coe.mp h1))
      · rcases Set.mem_iUnion₂.mp h2 with ⟨y, hyB, hwy⟩
        exact Finset.mem_coe.mpr (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨y, hyB, (Set.Finite.mem_toFinset _).mpr hwy⟩))
    have hncard_le : (weakReachableWithin G (k + 1) u).ncard ≤ #U_fin := by
      simpa [Set.ncard_coe_finset] using Set.ncard_le_ncard hsub_fin U_fin.finite_toSet
    have hbi_le : #W_fin ≤ r * a * admBranchSeq r a k := by
      calc #W_fin ≤ ∑ y ∈ B, ((Set.toFinite (weakReachableWithin G k y)).toFinset).card :=
            Finset.card_biUnion_le
        _ = ∑ y ∈ B, (weakReachableWithin G k y).ncard :=
            Finset.sum_congr rfl fun y _ ↦ by rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
        _ ≤ ∑ _y ∈ B, admBranchSeq r a k := Finset.sum_le_sum fun y _ ↦ ih (by omega) y
        _ = #B * admBranchSeq r a k := by simp
        _ ≤ (r * a) * admBranchSeq r a k := Nat.mul_le_mul_right _ hB_card
    calc (weakReachableWithin G (k + 1) u).ncard
        ≤ #U_fin := hncard_le
      _ ≤ #B_lt + #W_fin := Finset.card_union_le _ _
      _ ≤ a + r * a * admBranchSeq r a k := Nat.add_le_add hBlt_card hbi_le
      _ = admBranchSeq r a (k + 1) := rfl

/-- Grohe–Kreutzer–Rabinovich–Siebertz upper bound: for every linear order on `V`,
`orderedWeakColoringNumber r ≤ (r * orderedAdmissibility r) ^ r`. -/
theorem orderedWeakColoringNumber_le_pow (G : SimpleGraph V) (r : ℕ) :
    G.orderedWeakColoringNumber r ≤ (r * G.orderedAdmissibility r) ^ r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · refine Finset.sup_le fun u _ ↦ ?_
    have hempty : G.weakReachableSet 0 u = ∅ := by
      ext w
      simp only [mem_weakReachableSet_iff, nonpos_iff_eq_zero, Set.mem_empty_iff_false, iff_false,
        not_and, not_exists]
      exact fun hwu p _ hlen _ ↦ hwu.ne' (Walk.eq_of_length_eq_zero hlen)
    simp [hempty]
  · refine Finset.sup_le fun u _ ↦ ?_
    exact (ncard_weakReachableWithin_le G r le_rfl u).trans (admBranchSeq_le_pow hr le_rfl)

/-- Quadratic-base corollary: for every linear order on `V`,
`orderedWeakColoringNumber r ≤ (r ^ 2 * orderedAdmissibility r) ^ r`. -/
theorem orderedWeakColoringNumber_le_sq_pow (G : SimpleGraph V) (r : ℕ) :
    G.orderedWeakColoringNumber r ≤ (r ^ 2 * G.orderedAdmissibility r) ^ r := by
  refine (G.orderedWeakColoringNumber_le_pow r).trans (Nat.pow_le_pow_left ?_ r)
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · have hrr2 : r ≤ r ^ 2 := by
      calc r = r * 1 := (mul_one r).symm
        _ ≤ r * r := Nat.mul_le_mul_left r hr
        _ = r ^ 2 := (sq r).symm
    exact Nat.mul_le_mul_right _ hrr2

/-- At radius `r = 1`, `orderedAdmissibility 1 = orderedStrongColoringNumber 1`. -/
theorem orderedAdmissibility_one_eq_orderedStrongColoringNumber (G : SimpleGraph V) :
    G.orderedAdmissibility 1 = G.orderedStrongColoringNumber 1 := by
  simp only [orderedAdmissibility_def, orderedStrongColoringNumber_def]
  refine Finset.sup_congr rfl fun u _ ↦ ?_
  rw [G.pathPackingNumber_one_eq_ncard (prefixSet u) u, G.strongReachableSet_one_eq u]

/-- At radius `r = 1`, `orderedStrongColoringNumber 1 = orderedWeakColoringNumber 1`. -/
theorem orderedStrongColoringNumber_one_eq_orderedWeakColoringNumber (G : SimpleGraph V) :
    G.orderedStrongColoringNumber 1 = G.orderedWeakColoringNumber 1 := by
  simp only [orderedStrongColoringNumber_def, orderedWeakColoringNumber_def]
  refine Finset.sup_congr rfl fun u _ ↦ ?_
  rw [G.strongReachableSet_one_eq u, G.weakReachableSet_one_eq u]

/-- For any linear order on `V`, `orderedAdmissibility` is nondecreasing in the radius `r`. -/
theorem orderedAdmissibility_mono_radius (G : SimpleGraph V) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    G.orderedAdmissibility r₁ ≤ G.orderedAdmissibility r₂ :=
  Finset.sup_mono_fun fun u _ ↦ G.pathPackingNumber_mono_radius hr (Set.toFinite _) u

/-- For any linear order on `V`, `orderedStrongColoringNumber` is nondecreasing in `r`. -/
theorem orderedStrongColoringNumber_mono_radius (G : SimpleGraph V) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    G.orderedStrongColoringNumber r₁ ≤ G.orderedStrongColoringNumber r₂ :=
  Finset.sup_mono_fun fun u _ ↦
    Set.ncard_le_ncard (G.strongReachableSet_mono_radius hr u) (Set.toFinite _)

/-- For any linear order on `V`, `orderedWeakColoringNumber` is nondecreasing in `r`. -/
theorem orderedWeakColoringNumber_mono_radius (G : SimpleGraph V) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    G.orderedWeakColoringNumber r₁ ≤ G.orderedWeakColoringNumber r₂ :=
  Finset.sup_mono_fun fun u _ ↦
    Set.ncard_le_ncard (G.weakReachableSet_mono_radius hr u) (Set.toFinite _)

end LinearOrdered

end OrderedMeasures

/-! ### Unordered Admissibility and Generalized Coloring Numbers -/

section UnorderedMeasures

variable {V : Type*}

/-- A bijection `ord : Fin n ≃ V` is an *$(r, p)$-admissibility ordering* of `G` if at every step
`i : Fin n`, the $(r, \{v \mid \mathrm{ord}^{-1}(v) < i\})$-path packing number at `ord i` is at
most `p`. -/
def IsAdmissibilityOrdering (G : SimpleGraph V) (r p : ℕ) {n : ℕ} (ord : Fin n ≃ V) : Prop :=
  ∀ i : Fin n, G.pathPackingNumber r {v : V | ord.symm v < i} (ord i) ≤ p

/-- Definitional expansion of `SimpleGraph.IsAdmissibilityOrdering`. -/
theorem isAdmissibilityOrdering_def (G : SimpleGraph V) (r p : ℕ) {n : ℕ} (ord : Fin n ≃ V) :
    G.IsAdmissibilityOrdering r p ord =
      ∀ i : Fin n, G.pathPackingNumber r {v : V | ord.symm v < i} (ord i) ≤ p := rfl

/-- Logical characterization of `SimpleGraph.IsAdmissibilityOrdering`. -/
@[simp, grind =]
theorem isAdmissibilityOrdering_iff {G : SimpleGraph V} {r p n : ℕ} {ord : Fin n ≃ V} :
    G.IsAdmissibilityOrdering r p ord ↔
      ∀ i : Fin n, G.pathPackingNumber r {v : V | ord.symm v < i} (ord i) ≤ p := Iff.rfl

/-- A graph `G` is *$(r, p)$-admissible* if it admits an $(r, p)$-admissibility ordering. -/
def IsAdmissible (G : SimpleGraph V) (r p : ℕ) : Prop :=
  ∃ (n : ℕ) (ord : Fin n ≃ V), G.IsAdmissibilityOrdering r p ord

/-- Definitional expansion of `SimpleGraph.IsAdmissible`. -/
theorem isAdmissible_def (G : SimpleGraph V) (r p : ℕ) :
    G.IsAdmissible r p = ∃ (n : ℕ) (ord : Fin n ≃ V), G.IsAdmissibilityOrdering r p ord := rfl

/-- Logical characterization of `SimpleGraph.IsAdmissible`. -/
theorem isAdmissible_iff {G : SimpleGraph V} {r p : ℕ} :
    G.IsAdmissible r p ↔ ∃ (n : ℕ) (ord : Fin n ≃ V), G.IsAdmissibilityOrdering r p ord := Iff.rfl

/-- Monotonicity of `IsAdmissibilityOrdering` in the bound `p`. -/
theorem IsAdmissibilityOrdering.mono {G : SimpleGraph V} {r p₁ p₂ n : ℕ} {ord : Fin n ≃ V}
    (h : G.IsAdmissibilityOrdering r p₁ ord) (hle : p₁ ≤ p₂) :
    G.IsAdmissibilityOrdering r p₂ ord :=
  fun i ↦ (h i).trans hle

/-- Monotonicity of `IsAdmissible` in the bound `p`. -/
theorem IsAdmissible.mono {G : SimpleGraph V} {r p₁ p₂ : ℕ}
    (h : G.IsAdmissible r p₁) (hle : p₁ ≤ p₂) : G.IsAdmissible r p₂ :=
  let ⟨n, ord, hord⟩ := h; ⟨n, ord, hord.mono hle⟩

private lemma ncard_earlier_adj_eq {G : SimpleGraph V} {n : ℕ} (ord : Fin n ≃ V) (i : Fin n) :
    ({j : Fin n | j < i ∧ G.Adj (ord j) (ord i)} : Set (Fin n)).ncard =
      (G.neighborSet (ord i) ∩ {v : V | ord.symm v < i}).ncard := by
  have himg : ord '' ({j : Fin n | j < i ∧ G.Adj (ord j) (ord i)} : Set (Fin n)) =
      G.neighborSet (ord i) ∩ {v : V | ord.symm v < i} := by
    ext v
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_inter_iff, mem_neighborSet]
    refine ⟨?_, ?_⟩
    · rintro ⟨j, ⟨hji, hadj⟩, rfl⟩
      exact ⟨hadj.symm, by simpa using hji⟩
    · rintro ⟨hadj, hlt⟩
      exact ⟨ord.symm v, ⟨hlt, by simpa using hadj.symm⟩, ord.apply_symm_apply v⟩
  rw [← himg, Set.ncard_image_of_injective _ ord.injective]

/-- At radius `r = 1`, $(1, p)$-admissibility orderings coincide with `p`-degeneracy orderings. -/
theorem isAdmissibilityOrdering_one_iff_isDegeneracyOrdering {G : SimpleGraph V} {p n : ℕ}
    {ord : Fin n ≃ V} :
    G.IsAdmissibilityOrdering 1 p ord ↔ G.IsDegeneracyOrdering p ord := by
  simp only [isAdmissibilityOrdering_iff, isDegeneracyOrdering_iff]
  refine forall_congr' fun i ↦ ?_
  rw [G.pathPackingNumber_one_eq_ncard {v : V | ord.symm v < i} (ord i), ncard_earlier_adj_eq]

/-- The *$r$-admissibility* $\mathrm{adm}_r(G)$ of a simple graph `G`: the minimum `p : ℕ`
such that `G` is $(r, p)$-admissible (defaulting to `0` if none exists). -/
noncomputable def admissibility (G : SimpleGraph V) (r : ℕ) : ℕ :=
  sInf {p : ℕ | G.IsAdmissible r p}

/-- Definitional expansion of `SimpleGraph.admissibility`. -/
theorem admissibility_def (G : SimpleGraph V) (r : ℕ) :
    G.admissibility r = sInf {p : ℕ | G.IsAdmissible r p} := rfl

section Finite

/-- The *strong $r$-coloring number* (minus one) of a finite simple graph `G`: the minimum of
`orderedStrongColoringNumber` over all linear orders on `V`. -/
noncomputable def strongColoringNumber [Fintype V] (G : SimpleGraph V) (r : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ _ : LinearOrder V, G.orderedStrongColoringNumber r ≤ k}

/-- Definitional expansion of `SimpleGraph.strongColoringNumber`. -/
theorem strongColoringNumber_def [Fintype V] (G : SimpleGraph V) (r : ℕ) :
    G.strongColoringNumber r =
      sInf {k : ℕ | ∃ _ : LinearOrder V, G.orderedStrongColoringNumber r ≤ k} := rfl

/-- The *weak $r$-coloring number* (minus one) of a finite simple graph `G`: the minimum of
`orderedWeakColoringNumber` over all linear orders on `V`. -/
noncomputable def weakColoringNumber [Fintype V] (G : SimpleGraph V) (r : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ _ : LinearOrder V, G.orderedWeakColoringNumber r ≤ k}

/-- Definitional expansion of `SimpleGraph.weakColoringNumber`. -/
theorem weakColoringNumber_def [Fintype V] (G : SimpleGraph V) (r : ℕ) :
    G.weakColoringNumber r =
      sInf {k : ℕ | ∃ _ : LinearOrder V, G.orderedWeakColoringNumber r ≤ k} := rfl

/-- On a finite vertex type `V`, `G.IsAdmissible r p` is equivalent to the existence of an
$(r, p)$-admissibility ordering indexed by `Fin (Fintype.card V)`. -/
theorem isAdmissible_iff_exists_equiv_fin [Fintype V] {G : SimpleGraph V} {r p : ℕ} :
    G.IsAdmissible r p ↔ ∃ ord : Fin (Fintype.card V) ≃ V, G.IsAdmissibilityOrdering r p ord := by
  refine ⟨?_, fun ⟨ord, hord⟩ ↦ ⟨Fintype.card V, ord, hord⟩⟩
  rintro ⟨n, ord, hord⟩
  have hcard : Fintype.card V = n := by simpa [Fintype.card_fin] using Fintype.card_congr ord.symm
  let e : Fin (Fintype.card V) ≃ V := (Fin.castOrderIso hcard).toEquiv.trans ord
  refine ⟨e, fun i ↦ ?_⟩
  have hset : {v : V | e.symm v < i} = {v : V | ord.symm v < Fin.castOrderIso hcard i} := by
    ext v
    simp only [Set.mem_ofPred_eq, e, Equiv.symm_trans_apply]
    exact ⟨fun h ↦ by simpa using (Fin.castOrderIso hcard).lt_iff_lt.mpr h,
      fun h ↦ by simpa using (Fin.castOrderIso hcard).lt_iff_lt.mp h⟩
  rw [hset]
  exact hord (Fin.castOrderIso hcard i)

private lemma isAdmissible_card [Fintype V] (G : SimpleGraph V) (r : ℕ) :
    G.IsAdmissible r (Fintype.card V) := by
  refine ⟨Fintype.card V, (Fintype.equivFin V).symm, fun i ↦ ?_⟩
  refine (G.pathPackingNumber_le_ncard r (Set.toFinite _) _).trans ?_
  calc ({v : V | ((Fintype.equivFin V).symm).symm v < i} : Set V).ncard
      ≤ (Set.univ : Set V).ncard := Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
    _ = Fintype.card V := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]

private lemma isAdmissible_iff_exists_linearOrder [Fintype V] {G : SimpleGraph V} {r p : ℕ} :
    G.IsAdmissible r p ↔ ∃ _ : LinearOrder V, G.orderedAdmissibility r ≤ p := by
  constructor
  · rintro ⟨n, ord, hord⟩
    let l : LinearOrder V := LinearOrder.lift' ord.symm ord.symm.injective
    refine ⟨l, Finset.sup_le fun u _ ↦ ?_⟩
    have hpre : @prefixSet V l.toPreorder u = {v : V | ord.symm v < ord.symm u} := rfl
    rw [hpre]
    simpa using hord (ord.symm u)
  · rintro ⟨l, hl⟩
    let e : V ≃o Fin (Fintype.card V) :=
      (@Fintype.orderIsoFinOfCardEq V l _ (Fintype.card V) rfl).symm
    let ord : Fin (Fintype.card V) ≃ V := e.symm.toEquiv
    refine ⟨Fintype.card V, ord, fun i ↦ ?_⟩
    have hpre : {v : V | ord.symm v < i} = @prefixSet V l.toPreorder (ord i) := by
      ext v; change e v < i ↔ @LT.lt V l.toLT v (e.symm i); rw [← e.lt_iff_lt, e.apply_symm_apply]
    rw [hpre]
    exact (Finset.le_sup (f := fun u : V ↦ G.pathPackingNumber r (@prefixSet V l.toPreorder u) u)
      (Finset.mem_univ (ord i))).trans hl

/-- Upper-bound characterization of `SimpleGraph.admissibility`. -/
theorem admissibility_le_iff [Finite V] {G : SimpleGraph V} {r p : ℕ} :
    G.admissibility r ≤ p ↔ G.IsAdmissible r p := by
  have : Fintype V := Fintype.ofFinite V
  exact ⟨fun h ↦ (Nat.sInf_mem (s := {p : ℕ | G.IsAdmissible r p})
    ⟨Fintype.card V, G.isAdmissible_card r⟩).mono h, fun h ↦ Nat.sInf_le h⟩

/-- Lower-bound characterization of `SimpleGraph.admissibility`. -/
theorem le_admissibility_iff [Finite V] {G : SimpleGraph V} {r p : ℕ} :
    p ≤ G.admissibility r ↔ ∀ q, G.IsAdmissible r q → p ≤ q := by
  have : Fintype V := Fintype.ofFinite V
  exact ⟨fun h _ hq ↦ h.trans (admissibility_le_iff.mpr hq),
    fun h ↦ le_csInf ⟨Fintype.card V, G.isAdmissible_card r⟩ h⟩

private lemma exists_linearOrder_strongColoringNumber [Fintype V] (G : SimpleGraph V) (r : ℕ) :
    ∃ l : LinearOrder V, @orderedStrongColoringNumber V _ l G r ≤ G.strongColoringNumber r := by
  let l₀ : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  exact Nat.sInf_mem (s := {k : ℕ | ∃ _ : LinearOrder V, G.orderedStrongColoringNumber r ≤ k})
    ⟨@orderedStrongColoringNumber V _ l₀ G r, l₀, le_rfl⟩

private lemma exists_linearOrder_weakColoringNumber [Fintype V] (G : SimpleGraph V) (r : ℕ) :
    ∃ l : LinearOrder V, @orderedWeakColoringNumber V _ l G r ≤ G.weakColoringNumber r := by
  let l₀ : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  exact Nat.sInf_mem (s := {k : ℕ | ∃ _ : LinearOrder V, G.orderedWeakColoringNumber r ≤ k})
    ⟨@orderedWeakColoringNumber V _ l₀ G r, l₀, le_rfl⟩

/-- For every finite graph `G` and radius `r`, `G.admissibility r ≤ G.strongColoringNumber r`. -/
theorem admissibility_le_strongColoringNumber [Fintype V] (G : SimpleGraph V) (r : ℕ) :
    G.admissibility r ≤ G.strongColoringNumber r := by
  obtain ⟨l, hl⟩ := G.exists_linearOrder_strongColoringNumber r
  exact admissibility_le_iff.mpr ((isAdmissible_iff_exists_linearOrder (G := G)).mpr
    ⟨l, (G.orderedAdmissibility_le_orderedStrongColoringNumber r).trans hl⟩)

/-- For every finite graph `G` and radius `r`,
`G.strongColoringNumber r ≤ G.weakColoringNumber r`. -/
theorem strongColoringNumber_le_weakColoringNumber [Fintype V] (G : SimpleGraph V) (r : ℕ) :
    G.strongColoringNumber r ≤ G.weakColoringNumber r := by
  obtain ⟨l, hl⟩ := G.exists_linearOrder_weakColoringNumber r
  exact Nat.sInf_le ⟨l, (G.orderedStrongColoringNumber_le_orderedWeakColoringNumber r).trans hl⟩

/-- For every finite graph `G` and radius `r`,
`G.weakColoringNumber r ≤ (r * G.admissibility r) ^ r`. -/
theorem weakColoringNumber_le_pow [Fintype V] (G : SimpleGraph V) (r : ℕ) :
    G.weakColoringNumber r ≤ (r * G.admissibility r) ^ r := by
  obtain ⟨l, hl⟩ := (isAdmissible_iff_exists_linearOrder (G := G)).mp
    (admissibility_le_iff.mp le_rfl)
  refine Nat.sInf_le ⟨l, (G.orderedWeakColoringNumber_le_pow r).trans ?_⟩
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_left r hl) r

/-- For every finite graph `G` and radius `r`,
`G.weakColoringNumber r ≤ (r ^ 2 * G.admissibility r) ^ r`. -/
theorem weakColoringNumber_le_sq_pow [Fintype V] (G : SimpleGraph V) (r : ℕ) :
    G.weakColoringNumber r ≤ (r ^ 2 * G.admissibility r) ^ r := by
  obtain ⟨l, hl⟩ := (isAdmissible_iff_exists_linearOrder (G := G)).mp
    (admissibility_le_iff.mp le_rfl)
  refine Nat.sInf_le ⟨l, (G.orderedWeakColoringNumber_le_sq_pow r).trans ?_⟩
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_left (r ^ 2) hl) r

/-- At radius `r = 1`, `G.admissibility 1 = G.degeneracy`. -/
theorem admissibility_one_eq_degeneracy [Finite V] (G : SimpleGraph V) :
    G.admissibility 1 = G.degeneracy := by
  have hiff : ∀ p : ℕ, G.admissibility 1 ≤ p ↔ G.degeneracy ≤ p := by
    intro p
    rw [admissibility_le_iff, degeneracy_le_iff_of_finite, isSubgraphDegenerate_iff_isDegenerate,
      isAdmissible_iff, isDegenerate_iff_exists_equiv_fin]
    simp only [isAdmissibilityOrdering_one_iff_isDegeneracyOrdering]
  exact le_antisymm ((hiff G.degeneracy).mpr le_rfl) ((hiff (G.admissibility 1)).mp le_rfl)

/-- At radius `r = 1`, `G.strongColoringNumber 1 = G.degeneracy`. -/
theorem strongColoringNumber_one_eq_degeneracy [Fintype V] (G : SimpleGraph V) :
    G.strongColoringNumber 1 = G.degeneracy := by
  rw [← G.admissibility_one_eq_degeneracy]
  refine le_antisymm ?_ (G.admissibility_le_strongColoringNumber 1)
  obtain ⟨l, hl⟩ := (isAdmissible_iff_exists_linearOrder (G := G)).mp
    (admissibility_le_iff.mp le_rfl)
  exact Nat.sInf_le ⟨l,
    (G.orderedAdmissibility_one_eq_orderedStrongColoringNumber).symm.trans_le hl⟩

/-- At radius `r = 1`, `G.weakColoringNumber 1 = G.degeneracy`. -/
theorem weakColoringNumber_one_eq_degeneracy [Fintype V] (G : SimpleGraph V) :
    G.weakColoringNumber 1 = G.degeneracy := by
  rw [← G.strongColoringNumber_one_eq_degeneracy]
  refine le_antisymm ?_ (G.strongColoringNumber_le_weakColoringNumber 1)
  obtain ⟨l, hl⟩ := G.exists_linearOrder_strongColoringNumber 1
  exact Nat.sInf_le ⟨l,
    (G.orderedStrongColoringNumber_one_eq_orderedWeakColoringNumber).symm.trans_le hl⟩

/-- For every finite graph `G`, `G.admissibility` is nondecreasing in the radius `r`. -/
theorem admissibility_mono_radius [Finite V] (G : SimpleGraph V) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    G.admissibility r₁ ≤ G.admissibility r₂ := by
  obtain ⟨n, ord, hord⟩ := admissibility_le_iff.mp (le_rfl : G.admissibility r₂ ≤ _)
  exact admissibility_le_iff.mpr ⟨n, ord, fun i ↦
    (G.pathPackingNumber_mono_radius hr (Set.toFinite _) (ord i)).trans (hord i)⟩

/-- For every finite graph `G`, `G.strongColoringNumber` is nondecreasing in the radius `r`. -/
theorem strongColoringNumber_mono_radius [Fintype V] (G : SimpleGraph V) {r₁ r₂ : ℕ}
    (hr : r₁ ≤ r₂) : G.strongColoringNumber r₁ ≤ G.strongColoringNumber r₂ := by
  obtain ⟨l, hl⟩ := G.exists_linearOrder_strongColoringNumber r₂
  exact Nat.sInf_le ⟨l, (G.orderedStrongColoringNumber_mono_radius hr).trans hl⟩

/-- For every finite graph `G`, `G.weakColoringNumber` is nondecreasing in the radius `r`. -/
theorem weakColoringNumber_mono_radius [Fintype V] (G : SimpleGraph V) {r₁ r₂ : ℕ}
    (hr : r₁ ≤ r₂) : G.weakColoringNumber r₁ ≤ G.weakColoringNumber r₂ := by
  obtain ⟨l, hl⟩ := G.exists_linearOrder_weakColoringNumber r₂
  exact Nat.sInf_le ⟨l, (G.orderedWeakColoringNumber_mono_radius hr).trans hl⟩

/-- For every finite graph `G` and `1 ≤ r`, `G.degeneracy ≤ G.admissibility r`. -/
theorem degeneracy_le_admissibility [Finite V] (G : SimpleGraph V) {r : ℕ} (hr : 1 ≤ r) :
    G.degeneracy ≤ G.admissibility r :=
  G.admissibility_one_eq_degeneracy ▸ G.admissibility_mono_radius hr

/-- For every finite graph `G` and `1 ≤ r`, `G.degeneracy ≤ G.strongColoringNumber r`. -/
theorem degeneracy_le_strongColoringNumber [Fintype V] (G : SimpleGraph V) {r : ℕ} (hr : 1 ≤ r) :
    G.degeneracy ≤ G.strongColoringNumber r :=
  G.strongColoringNumber_one_eq_degeneracy ▸ G.strongColoringNumber_mono_radius hr

/-- For every finite graph `G` and `1 ≤ r`, `G.degeneracy ≤ G.weakColoringNumber r`. -/
theorem degeneracy_le_weakColoringNumber [Fintype V] (G : SimpleGraph V) {r : ℕ} (hr : 1 ≤ r) :
    G.degeneracy ≤ G.weakColoringNumber r :=
  G.weakColoringNumber_one_eq_degeneracy ▸ G.weakColoringNumber_mono_radius hr

end Finite

end UnorderedMeasures

/-! ### Edge-Density Lower Bound, Elimination Characterization, and Witnesses -/

section EliminationAndWitnesses

variable {V : Type*} {G : SimpleGraph V}

/-- Edge-count upper bound: if `1 ≤ r`, then
`#G.edgeFinset ≤ G.admissibility r * (Fintype.card V - 1)`. -/
theorem card_edgeFinset_le_admissibility_mul_card_sub_one [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] {r : ℕ} (hr : 1 ≤ r) :
    #G.edgeFinset ≤ G.admissibility r * (Fintype.card V - 1) := by
  obtain ⟨ord, hord⟩ :=
    G.isDegenerate_degeneracy_of_finite.mono (G.degeneracy_le_admissibility hr)
  exact hord.card_edgeFinset_le_mul_sub_one

/-- Edge-count upper bound: if `1 ≤ r`, then
`#G.edgeFinset ≤ G.admissibility r * Fintype.card V`. -/
theorem card_edgeFinset_le_admissibility_mul_card [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] {r : ℕ} (hr : 1 ≤ r) :
    #G.edgeFinset ≤ G.admissibility r * Fintype.card V :=
  (G.card_edgeFinset_le_admissibility_mul_card_sub_one hr).trans
    (Nat.mul_le_mul_left _ (Nat.sub_le _ _))

/-- Edge-density lower bound: if `1 ≤ r` and `p * Fintype.card V < #G.edgeFinset`, then
`p < G.admissibility r`. -/
theorem admissibility_gt_of_card_edgeFinset_gt [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    {p r : ℕ} (hr : 1 ≤ r) (hedge : p * Fintype.card V < #G.edgeFinset) :
    p < G.admissibility r := by
  have hle := G.card_edgeFinset_le_admissibility_mul_card hr
  by_contra hnot
  have hmul : G.admissibility r * Fintype.card V ≤ p * Fintype.card V :=
    Nat.mul_le_mul_right _ (not_lt.mp hnot)
  omega

/-- Real-threshold edge-density lower bound: if `1 ≤ r` and
`p * (Fintype.card V : ℝ) < (#G.edgeFinset : ℝ)`, then `p < (G.admissibility r : ℝ)`. -/
theorem admissibility_gt_of_card_edgeFinset_gt_real [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] {p : ℝ} {r : ℕ} (hr : 1 ≤ r)
    (hedge : p * (Fintype.card V : ℝ) < (#G.edgeFinset : ℝ)) :
    p < (G.admissibility r : ℝ) := by
  by_contra hnot
  have hle_edge : (#G.edgeFinset : ℝ) ≤ (G.admissibility r : ℝ) * (Fintype.card V : ℝ) := by
    exact_mod_cast G.card_edgeFinset_le_admissibility_mul_card hr
  have hmul : (G.admissibility r : ℝ) * (Fintype.card V : ℝ) ≤ p * (Fintype.card V : ℝ) :=
    mul_le_mul_of_nonneg_right (not_lt.mp hnot) (Nat.cast_nonneg _)
  linarith

private lemma exists_isAdmissibilityOrdering_finset {G : SimpleGraph V} {r p : ℕ}
    (h : ∀ U : Finset V, U.Nonempty → ∃ u ∈ U, G.pathPackingNumber r (U : Set V) u ≤ p) :
    ∀ (m : ℕ) (U : Finset V), #U = m →
      ∃ f : Fin m → V, Function.Injective f ∧ Set.range f = (U : Set V) ∧
        ∀ i : Fin m, G.pathPackingNumber r {v : V | ∃ j < i, f j = v} (f i) ≤ p := by
  intro m
  induction m with
  | zero =>
    intro U hU; obtain rfl : U = ∅ := Finset.card_eq_zero.mp hU
    exact ⟨Fin.elim0, fun i ↦ i.elim0, by ext x; simp, fun i ↦ i.elim0⟩
  | succ m ih =>
    intro U hU; classical
    obtain ⟨u, huU, hu_pack⟩ := h U (Finset.card_pos.mp (by omega))
    obtain ⟨f', hf'_inj, hf'_range, hf'_ord⟩ :=
      ih (U.erase u) (by rw [Finset.card_erase_of_mem huU, hU]; omega)
    let f : Fin (m + 1) → V := Fin.lastCases u f'
    have hf_last : f (Fin.last m) = u := Fin.lastCases_last
    have hf_cast : ∀ k : Fin m, f k.castSucc = f' k := fun k ↦ by simp [f]
    have hf'_mem : ∀ k : Fin m, f' k ≠ u ∧ f' k ∈ U := fun k ↦
      Finset.mem_erase.mp (by rw [← Finset.mem_coe, ← hf'_range]; exact Set.mem_range_self k)
    have hf_inj : Function.Injective f := by
      refine Fin.lastCases ?_ (fun k₁ ↦ ?_)
      · refine Fin.lastCases (fun _ ↦ rfl) fun k₂ heq ↦
          ((hf'_mem k₂).1 (by simpa [hf_last, hf_cast] using heq.symm)).elim
      · refine Fin.lastCases (fun heq ↦
          ((hf'_mem k₁).1 (by simpa [hf_last, hf_cast] using heq)).elim) fun k₂ heq ↦
          congrArg Fin.castSucc (hf'_inj (by simpa [hf_cast] using heq))
    have hf_range : Set.range f = (U : Set V) := by
      ext x; simp only [Set.mem_range, Finset.mem_coe]
      refine ⟨?_, fun hxU ↦ ?_⟩
      · rintro ⟨i, rfl⟩
        refine Fin.lastCases (by simpa [hf_last] using huU) (fun k ↦ ?_) i
        rw [hf_cast]; exact (hf'_mem k).2
      · by_cases hxu : x = u
        · exact ⟨Fin.last m, by rw [hf_last, hxu]⟩
        · have hxU' : x ∈ ((U.erase u : Finset V) : Set V) :=
            Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hxu, hxU⟩)
          rw [← hf'_range] at hxU'; obtain ⟨k, rfl⟩ := hxU'; exact ⟨k.castSucc, hf_cast k⟩
    refine ⟨f, hf_inj, hf_range, Fin.lastCases ?_ (fun k ↦ ?_)⟩
    · rw [hf_last]
      have hset : {v : V | ∃ j < Fin.last m, f j = v} ⊆ (U : Set V) := by
        rintro v ⟨j, hjlt, rfl⟩
        obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr hjlt.ne
        rw [hf_cast]; exact (hf'_mem k).2
      exact (G.pathPackingNumber_mono_set r U.finite_toSet hset u).trans hu_pack
    · rw [hf_cast]
      have hset : {v : V | ∃ j < k.castSucc, f j = v} = {v : V | ∃ j < k, f' j = v} := by
        ext v; simp only [Set.mem_ofPred_eq]
        refine ⟨?_, fun ⟨j', hjlt, heq⟩ ↦ ⟨j'.castSucc, Fin.castSucc_lt_castSucc_iff.mpr hjlt,
          (hf_cast j').trans heq⟩⟩
        rintro ⟨j, hjlt, rfl⟩
        obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr
          (ne_of_lt (hjlt.trans (Fin.castSucc_lt_last k)))
        exact ⟨j', Fin.castSucc_lt_castSucc_iff.mp hjlt, (hf_cast j').symm⟩
      rw [hset]; exact hf'_ord k

/-- Dvořák's elimination characterization for `SimpleGraph.IsAdmissible`: for `1 ≤ r`, a finite
graph `G` is $(r, p)$-admissible if and only if every nonempty `U : Finset V` contains a vertex
`u ∈ U` with `G.pathPackingNumber r (U : Set V) u ≤ p`. -/
theorem isAdmissible_iff_forall_nonempty_finset [Finite V] (G : SimpleGraph V) {r p : ℕ}
    (hr : 1 ≤ r) :
    G.IsAdmissible r p ↔
      ∀ U : Finset V, U.Nonempty → ∃ u ∈ U, G.pathPackingNumber r (U : Set V) u ≤ p := by
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  classical
  constructor
  · rintro ⟨n, ord, hord⟩ U hU
    let T : Finset (Fin n) := U.image ord.symm
    obtain ⟨u, huU, hu_eq⟩ := Finset.mem_image.mp (Finset.max'_mem T (hU.image ord.symm))
    have hord_imax : ord (T.max' (hU.image ord.symm)) = u := by
      have : ord (ord.symm u) = u := ord.apply_symm_apply u
      rwa [hu_eq] at this
    refine ⟨u, huU, ?_⟩
    rw [← G.pathPackingNumber_sdiff_singleton_self (r' + 1) (U : Set V) u]
    have hsub : (U : Set V) \ {u} ⊆ {v : V | ord.symm v < T.max' (hU.image ord.symm)} := by
      rintro v ⟨hvU, hvu⟩
      exact lt_of_le_of_ne (Finset.le_max' T _ (Finset.mem_image_of_mem ord.symm hvU))
        fun heq ↦ hvu (by simpa [hord_imax] using congrArg ord heq)
    have hstep := hord (T.max' (hU.image ord.symm))
    rw [hord_imax] at hstep
    exact (G.pathPackingNumber_mono_set (r' + 1) (Set.toFinite _) hsub u).trans hstep
  · intro h
    obtain ⟨f, hf_inj, hf_range, hf_ord⟩ :=
      exists_isAdmissibilityOrdering_finset h (Fintype.card V) Finset.univ Finset.card_univ
    let ord : Fin (Fintype.card V) ≃ V :=
      Equiv.ofBijective f ⟨hf_inj, fun v ↦ by change v ∈ Set.range f; rw [hf_range]; simp⟩
    refine ⟨Fintype.card V, ord, fun i ↦ ?_⟩
    have hset : {v : V | ord.symm v < i} = {v : V | ∃ j < i, f j = v} := by
      ext v; simp only [Set.mem_ofPred_eq]
      refine ⟨fun hlt ↦ ⟨ord.symm v, hlt, ord.apply_symm_apply v⟩, ?_⟩
      rintro ⟨j, hjlt, rfl⟩
      have heq : ord.symm (f j) = j := ord.symm_apply_eq.mpr rfl
      rwa [heq]
    rw [hset]; exact hf_ord i

/-- Dvořák's elimination characterization for `SimpleGraph.admissibility`: for `1 ≤ r`,
`G.admissibility r ≤ p` if and only if every nonempty `U : Finset V` contains a vertex `u ∈ U`
with `G.pathPackingNumber r (U : Set V) u ≤ p`. -/
theorem admissibility_le_iff_forall_nonempty_finset [Finite V] (G : SimpleGraph V) {r p : ℕ}
    (hr : 1 ≤ r) :
    G.admissibility r ≤ p ↔
      ∀ U : Finset V, U.Nonempty → ∃ u ∈ U, G.pathPackingNumber r (U : Set V) u ≤ p :=
  admissibility_le_iff.trans (G.isAdmissible_iff_forall_nonempty_finset hr)

/-- Real-threshold elimination characterization for `SimpleGraph.admissibility`: for `1 ≤ r` and
`0 ≤ p`, `(G.admissibility r : ℝ) ≤ p` if and only if every nonempty `U : Finset V` contains a
vertex `u ∈ U` with `(G.pathPackingNumber r (U : Set V) u : ℝ) ≤ p`. -/
theorem admissibility_le_real_iff_forall_nonempty_finset [Finite V] (G : SimpleGraph V) {r : ℕ}
    (hr : 1 ≤ r) {p : ℝ} (hp : 0 ≤ p) :
    (G.admissibility r : ℝ) ≤ p ↔
      ∀ U : Finset V, U.Nonempty → ∃ u ∈ U, (G.pathPackingNumber r (U : Set V) u : ℝ) ≤ p := by
  have hiff : ∀ n : ℕ, (n : ℝ) ≤ p ↔ n ≤ ⌊p⌋₊ := fun n ↦ (Nat.le_floor_iff hp).symm
  simp only [hiff]
  exact G.admissibility_le_iff_forall_nonempty_finset hr

private lemma isPath_cons_nil {u v : V} (h : G.Adj u v) : (Walk.cons h Walk.nil).IsPath :=
  Walk.IsPath.cons Walk.IsPath.nil (by simp [h.ne])

private lemma isPath_cons_cons_nil {u y w : V} (h₁ : G.Adj u y) (h₂ : G.Adj y w) (huw : u ≠ w) :
    (Walk.cons h₁ (Walk.cons h₂ Walk.nil)).IsPath :=
  Walk.IsPath.cons (isPath_cons_nil h₂) (by simp [h₁.ne, huw])

private lemma walk_len_le_two_eq {u w : V} (huw : u ≠ w) (p : G.Walk u w) (hlen : p.length ≤ 2) :
    (∃ h : G.Adj u w, p = Walk.cons h Walk.nil) ∨
    (∃ (y : V) (h₁ : G.Adj u y) (h₂ : G.Adj y w), p = Walk.cons h₁ (Walk.cons h₂ Walk.nil)) := by
  cases p with
  | nil => exact (huw rfl).elim
  | @cons _ y _ h₁ q =>
    cases q with
    | nil => exact Or.inl ⟨h₁, rfl⟩
    | @cons _ z _ h₂ q' =>
      cases q' with
      | nil => exact Or.inr ⟨y, h₁, h₂, rfl⟩
      | cons _ _ => simp at hlen

private lemma mem_strongReachableSet_two_of_adj [Preorder V] {u y w : V}
    (hwu : w < u) (huy : u < y) (huw : u ≠ w) (h₁ : G.Adj u y) (h₂ : G.Adj y w) :
    w ∈ G.strongReachableSet 2 u := by
  refine ⟨hwu, Walk.cons h₁ (Walk.cons h₂ Walk.nil), isPath_cons_cons_nil h₁ h₂ huw,
    by simp, fun x hx hxu hxw ↦ ?_⟩
  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_nil_iff,
    or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact (hxu rfl).elim
  · exact huy
  · exact (hxw rfl).elim

private lemma mem_weakReachableSet_two_of_adj [Preorder V] {u y w : V}
    (hwu : w < u) (hwy : w ≤ y) (huw : u ≠ w) (h₁ : G.Adj u y) (h₂ : G.Adj y w) :
    w ∈ G.weakReachableSet 2 u := by
  refine ⟨hwu, Walk.cons h₁ (Walk.cons h₂ Walk.nil), isPath_cons_cons_nil h₁ h₂ huw,
    by simp, fun x hx ↦ ?_⟩
  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_nil_iff,
    or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact le_of_lt hwu
  · exact hwy
  · exact le_rfl

/-- Path graph witness `pathGraph 4` ($P_4$): has $r$-admissibility `1` at `r = 1` and `r = 2`,
strong $2$-coloring number `1`, and is $(2, 1)$-admissible but not $(2, 0)$-admissible. -/
theorem admissibility_witness_pathGraph_four :
    (pathGraph 4).admissibility 1 = 1 ∧
    (pathGraph 4).admissibility 2 = 1 ∧
    (pathGraph 4).strongColoringNumber 2 = 1 ∧
    (pathGraph 4).IsAdmissible 2 1 ∧
    ¬ (pathGraph 4).IsAdmissible 2 0 := by
  have hadm1 : (pathGraph 4).admissibility 1 = 1 := by
    rw [(pathGraph 4).admissibility_one_eq_degeneracy]
    exact degeneracy_witness_pathGraph_four.2.1
  have hgt0 : 0 < (pathGraph 4).admissibility 2 := by
    refine admissibility_gt_of_card_edgeFinset_gt (pathGraph 4) (p := 0) (r := 2) (by omega) ?_
    rw [zero_mul, Finset.card_pos]
    exact ⟨s(0, 1), mem_edgeFinset.mpr (by simp [pathGraph_adj])⟩
  have hscol_le : (pathGraph 4).strongColoringNumber 2 ≤ 1 := by
    refine Nat.sInf_le ⟨inferInstance, Finset.sup_le fun u _ ↦ ?_⟩
    fin_cases u
    · have hempty : (pathGraph 4).strongReachableSet 2 0 = ∅ := by ext w; simp
      simp [hempty]
    · have hsub : (pathGraph 4).strongReachableSet 2 1 ⊆ ({0} : Set (Fin 4)) := fun w hw ↦ by
        have := hw.1; fin_cases w <;> simp_all
      exact (Set.ncard_le_ncard hsub (Set.finite_singleton 0)).trans (by simp)
    · have hsub : (pathGraph 4).strongReachableSet 2 2 ⊆ ({1} : Set (Fin 4)) := by
        rintro w ⟨hwlt, p, _, hlen, hint⟩
        fin_cases w
        · exfalso
          rcases walk_len_le_two_eq (by decide) p hlen with ⟨h₁, -⟩ | ⟨y, h₁, h₂, rfl⟩
          · revert h₁; decide
          · have hpair : (pathGraph 4).Adj 2 y ∧ (pathGraph 4).Adj y 0 := ⟨h₁, h₂⟩
            have hy1 : y = 1 := by fin_cases y <;> first | rfl | exact absurd hpair (by decide)
            subst hy1
            exact absurd (hint 1 (by simp) (by decide) (by decide)) (by decide)
        · simp
        · exact absurd hwlt (lt_irrefl 2)
        · exact absurd hwlt (by decide)
      exact (Set.ncard_le_ncard hsub (Set.finite_singleton 1)).trans (by simp)
    · have hsub : (pathGraph 4).strongReachableSet 2 3 ⊆ ({2} : Set (Fin 4)) := by
        rintro w ⟨hwlt, p, _, hlen, hint⟩
        rcases walk_len_le_two_eq hwlt.ne' p hlen with ⟨h₁, -⟩ | ⟨y, h₁, h₂, rfl⟩
        · fin_cases w <;>
            first | exact absurd hwlt (by decide) | exact absurd h₁ (by decide) | simp
        · have hy2 : y = 2 := by fin_cases y <;> first | rfl | exact absurd h₁ (by decide)
          subst hy2
          exact absurd (hint 2 (by simp) (by decide) h₂.ne) (by decide)
      exact (Set.ncard_le_ncard hsub (Set.finite_singleton 2)).trans (by simp)
  have hadm2_le : (pathGraph 4).admissibility 2 ≤ 1 :=
    ((pathGraph 4).admissibility_le_strongColoringNumber 2).trans hscol_le
  have hadm2 : (pathGraph 4).admissibility 2 = 1 := by omega
  have hscol2 : (pathGraph 4).strongColoringNumber 2 = 1 := by
    have := (pathGraph 4).admissibility_le_strongColoringNumber 2; omega
  exact ⟨hadm1, hadm2, hscol2, admissibility_le_iff.mp hadm2.le,
    fun h0 ↦ by have := admissibility_le_iff.mpr h0; omega⟩

private lemma orderedWeakColoringNumber_ge_two_of_path_four {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) {v₀ v₁ v₂ v₃ : V} (hv₀₂ : v₀ ≠ v₂) (hv₁₃ : v₁ ≠ v₃)
    (h₀₁ : G.Adj v₀ v₁) (h₁₂ : G.Adj v₁ v₂) (h₂₃ : G.Adj v₂ v₃) :
    2 ≤ G.orderedWeakColoringNumber 2 := by
  have hmem1 : ∀ {u w : V}, w < u → G.Adj u w → w ∈ G.weakReachableSet 2 u := by
    intro u w hlt hadj
    refine ⟨hlt, Walk.cons hadj Walk.nil, isPath_cons_nil hadj, by simp, fun z hz ↦ ?_⟩
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_nil_iff,
      or_false] at hz
    rcases hz with rfl | rfl
    · exact le_of_lt hlt
    · exact le_rfl
  have hpair : ∀ {u a b : V}, a ≠ b → a ∈ G.weakReachableSet 2 u → b ∈ G.weakReachableSet 2 u →
      2 ≤ G.orderedWeakColoringNumber 2 := by
    intro u a b hab ha hb
    have hsub : ({a, b} : Set V) ⊆ G.weakReachableSet 2 u := Set.pair_subset ha hb
    have hcard : 2 ≤ (G.weakReachableSet 2 u).ncard :=
      (Set.ncard_pair hab).symm.trans_le (Set.ncard_le_ncard hsub (Set.toFinite _))
    exact hcard.trans (Finset.le_sup (f := fun x : V ↦ (G.weakReachableSet 2 x).ncard)
      (Finset.mem_univ u))
  rcases lt_or_gt_of_ne h₁₂.ne with h₁₂_lt | h₂₁_lt
  · rcases lt_or_gt_of_ne h₂₃.ne with h₂₃_lt | h₃₂_lt
    · exact hpair h₁₂.ne.symm (hmem1 h₂₃_lt h₂₃.symm)
        (mem_weakReachableSet_two_of_adj (u := v₃) (y := v₂) (w := v₁)
          (lt_trans h₁₂_lt h₂₃_lt) (le_of_lt h₁₂_lt) hv₁₃.symm h₂₃.symm h₁₂.symm)
    · exact hpair hv₁₃ (hmem1 h₁₂_lt h₁₂.symm) (hmem1 h₃₂_lt h₂₃)
  · rcases lt_or_gt_of_ne h₀₁.ne with h₀₁_lt | h₁₀_lt
    · exact hpair hv₀₂ (hmem1 h₀₁_lt h₀₁.symm) (hmem1 h₂₁_lt h₁₂)
    · exact hpair h₁₂.ne (hmem1 h₁₀_lt h₀₁)
        (mem_weakReachableSet_two_of_adj (u := v₀) (y := v₁) (w := v₂)
          (lt_trans h₂₁_lt h₁₀_lt) (le_of_lt h₂₁_lt) hv₀₂ h₀₁ h₁₂)

/-- Weak $2$-coloring number of `pathGraph 4` ($P_4$): `(pathGraph 4).weakColoringNumber 2 = 2`. -/
theorem weakColoringNumber_pathGraph_four_two :
    (pathGraph 4).weakColoringNumber 2 = 2 := by
  apply le_antisymm
  · refine Nat.sInf_le ⟨inferInstance, Finset.sup_le fun u _ ↦ ?_⟩
    fin_cases u
    · have hempty : (pathGraph 4).weakReachableSet 2 0 = ∅ := by ext w; simp
      simp [hempty]
    · have hsub : (pathGraph 4).weakReachableSet 2 1 ⊆ ({0} : Set (Fin 4)) := fun w hw ↦ by
        have := hw.1; fin_cases w <;> simp_all
      exact (Set.ncard_le_ncard hsub (Set.finite_singleton 0)).trans (by simp)
    · have hsub : (pathGraph 4).weakReachableSet 2 2 ⊆ ({0, 1} : Set (Fin 4)) := fun w hw ↦ by
        have := hw.1; fin_cases w <;> simp_all
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by simp)
    · have hsub : (pathGraph 4).weakReachableSet 2 3 ⊆ ({1, 2} : Set (Fin 4)) := by
        rintro w ⟨hwlt, p, _, hlen, _⟩
        fin_cases w
        · exfalso
          rcases walk_len_le_two_eq (by decide) p hlen with ⟨h₁, -⟩ | ⟨y, h₁, h₂, -⟩
          · revert h₁; decide
          · have hpair : (pathGraph 4).Adj 3 y ∧ (pathGraph 4).Adj y 0 := ⟨h₁, h₂⟩
            fin_cases y <;> exact absurd hpair (by decide)
        · simp
        · simp
        · exact absurd hwlt (lt_irrefl 3)
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by simp)
  · refine le_csInf ⟨@orderedWeakColoringNumber (Fin 4) _ inferInstance (pathGraph 4) 2,
        inferInstance, le_rfl⟩ ?_
    rintro k ⟨l, hl⟩
    exact (@orderedWeakColoringNumber_ge_two_of_path_four (Fin 4) _ l (pathGraph 4)
      0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hl

/-- Complete graph witness `completeGraph (Fin 4)` ($K_4$): has $r$-admissibility `3` at `r = 1`
and `r = 2`, strong and weak $2$-coloring numbers `3`, and is $(2, 3)$-admissible but not
$(2, 2)$-admissible. -/
theorem admissibility_witness_completeGraph_four :
    (completeGraph (Fin 4)).admissibility 1 = 3 ∧
    (completeGraph (Fin 4)).admissibility 2 = 3 ∧
    (completeGraph (Fin 4)).strongColoringNumber 2 = 3 ∧
    (completeGraph (Fin 4)).weakColoringNumber 2 = 3 ∧
    (completeGraph (Fin 4)).IsAdmissible 2 3 ∧
    ¬ (completeGraph (Fin 4)).IsAdmissible 2 2 := by
  have hadm1 : (completeGraph (Fin 4)).admissibility 1 = 3 := by
    rw [(completeGraph (Fin 4)).admissibility_one_eq_degeneracy]
    simpa [completeGraph] using degeneracy_witness_completeGraph_fin_four.1
  have hadm2_ge : 3 ≤ (completeGraph (Fin 4)).admissibility 2 := by
    by_contra hlt
    obtain ⟨u, -, hu⟩ := ((completeGraph (Fin 4)).admissibility_le_iff_forall_nonempty_finset
      (by omega : 1 ≤ 2)).mp (by omega : (completeGraph (Fin 4)).admissibility 2 ≤ 2)
      Finset.univ Finset.univ_nonempty
    have h3 : 3 ≤ #((completeGraph (Fin 4)).neighborFinset u ∩ Finset.univ) := by
      fin_cases u <;> decide
    have hle := (completeGraph (Fin 4)).card_neighborFinset_inter_le_pathPackingNumber
      (by omega : 1 ≤ 2) Finset.univ u
    omega
  have hwcol2_le : (completeGraph (Fin 4)).weakColoringNumber 2 ≤ 3 := by
    refine Nat.sInf_le ⟨inferInstance, Finset.sup_le fun u _ ↦ ?_⟩
    have hsub : (completeGraph (Fin 4)).weakReachableSet 2 u ⊆
        (Finset.univ.erase u : Set (Fin 4)) :=
      fun w hw ↦ Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hw.1.ne, Finset.mem_univ w⟩)
    calc ((completeGraph (Fin 4)).weakReachableSet 2 u).ncard
        ≤ (Finset.univ.erase u : Set (Fin 4)).ncard :=
          Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = #(Finset.univ.erase u) := Set.ncard_coe_finset _
      _ ≤ 3 := by fin_cases u <;> decide
  have h1 := (completeGraph (Fin 4)).admissibility_le_strongColoringNumber 2
  have h2 := (completeGraph (Fin 4)).strongColoringNumber_le_weakColoringNumber 2
  have hadm2 : (completeGraph (Fin 4)).admissibility 2 = 3 := by omega
  have hscol2 : (completeGraph (Fin 4)).strongColoringNumber 2 = 3 := by omega
  have hwcol2 : (completeGraph (Fin 4)).weakColoringNumber 2 = 3 := by omega
  exact ⟨hadm1, hadm2, hscol2, hwcol2, admissibility_le_iff.mp hadm2.le,
    fun hbad ↦ by have := admissibility_le_iff.mpr hbad; omega⟩

/-- Strict hierarchy witness on `Fin 6` with edges `{03, 15, 25, 34, 45}` at `u = 4` and `r = 2`,
strictly separating earlier degree (`1`), $2$-admissibility packing (`2`), strong $2$-reachability
(`3`), and weak $2$-reachability (`4`). -/
theorem admissibility_hierarchy_witness_fin_six :
    let E : Finset (Sym2 (Fin 6)) := {s(0, 3), s(1, 5), s(2, 5), s(3, 4), s(4, 5)}
    let G : SimpleGraph (Fin 6) := SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin 6)))
    #(G.neighborFinset 4 ∩ Finset.univ.filter (· < 4)) = 1 ∧
      G.pathPackingNumber 2 {w : Fin 6 | w < 4} 4 = 2 ∧
      (G.strongReachableSet 2 4).ncard = 3 ∧
      (G.weakReachableSet 2 4).ncard = 4 := by
  intro E G
  have hnbr : #(G.neighborFinset 4 ∩ Finset.univ.filter (· < 4)) = 1 := by decide
  have hadj43 : G.Adj 4 3 := by decide
  have hadj45 : G.Adj 4 5 := by decide
  have hadj51 : G.Adj 5 1 := by decide
  have hadj52 : G.Adj 5 2 := by decide
  have hadj30 : G.Adj 3 0 := by decide
  have hadj4_cases : ∀ y : Fin 6, G.Adj 4 y → y = 3 ∨ y = 5 := fun y ↦ by fin_cases y <;> decide
  have hpack : G.pathPackingNumber 2 {w : Fin 6 | w < 4} 4 = 2 := by
    apply le_antisymm
    · refine G.pathPackingNumber_le_of_forall 2 {w : Fin 6 | w < 4} 4 2 fun P hP ↦ ?_
      have hcard2 : #({3, 5} : Finset (Fin 6)) = 2 := by decide
      rw [← hcard2]
      refine Finset.card_le_card_of_injOn (fun p : G.RootedWalk 4 ↦ p.walk.getVert 1)
        (fun p hp ↦ ?_) (fun p hp q hq heq ↦ ?_)
      · have hadj := p.walk.adj_getVert_succ (hP.1 p hp).2.1
        rw [Walk.getVert_zero] at hadj
        rcases hadj4_cases _ hadj with h | h <;> simp [h]
      · by_contra hpq
        have hadj := p.walk.adj_getVert_succ (hP.1 p hp).2.1
        rw [Walk.getVert_zero] at hadj
        have hy_mem_q : p.walk.getVert 1 ∈ q.walk.support := by
          have h := q.walk.getVert_mem_support 1; dsimp at heq; rwa [← heq] at h
        exact hadj.ne' (hP.2 hp hq hpq _ (p.walk.getVert_mem_support 1) hy_mem_q)
    · let w₁ : G.RootedWalk 4 := ⟨3, Walk.cons hadj43 Walk.nil⟩
      let w₂ : G.RootedWalk 4 := ⟨1, Walk.cons hadj45 (Walk.cons hadj51 Walk.nil)⟩
      have hw₁₂ : w₁ ≠ w₂ := fun h ↦ by
        have := congrArg RootedWalk.target h; simp [w₁, w₂] at this
      have hdisj : ∀ x ∈ w₁.walk.support, x ∈ w₂.walk.support → x = 4 := by
        intro x hxp hxq
        dsimp only [w₁, w₂] at hxp hxq
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
          List.mem_nil_iff, or_false] at hxp hxq
        rcases hxp with h1 | h1 <;> rcases hxq with h2 | h2 | h2 <;>
          first | exact h1 | exact h2 | exact absurd (h1.symm.trans h2) (by decide)
      have hP_pack : G.IsPathPacking 2 {w : Fin 6 | w < 4} 4 {w₁, w₂} := by
        refine ⟨fun p hp ↦ ?_, fun p hp q hq hpq x hxp hxq ↦ ?_⟩
        · rcases Finset.mem_insert.mp hp with rfl | hp'
          · exact ⟨isPath_cons_nil hadj43, by simp [w₁], by simp [w₁],
              by dsimp [w₁]; decide, walk_avoids_cons_nil hadj43 _⟩
          · obtain rfl : p = w₂ := Finset.mem_singleton.mp hp'
            exact ⟨isPath_cons_cons_nil hadj45 hadj51 (by decide), by simp [w₂], by simp [w₂],
              by dsimp [w₂]; decide, (walk_avoids_cons_cons_nil hadj45 hadj51 _).mpr (by decide)⟩
        · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hp) with rfl | hp' <;>
            rcases Finset.mem_insert.mp (Finset.mem_coe.mp hq) with rfl | hq'
          · exact (hpq rfl).elim
          · obtain rfl : q = w₂ := Finset.mem_singleton.mp hq'
            exact hdisj x hxp hxq
          · obtain rfl : p = w₂ := Finset.mem_singleton.mp hp'
            exact hdisj x hxq hxp
          · obtain rfl : p = w₂ := Finset.mem_singleton.mp hp'
            obtain rfl : q = w₂ := Finset.mem_singleton.mp hq'
            exact (hpq rfl).elim
      rw [← Finset.card_pair hw₁₂]
      exact le_pathPackingNumber (Set.toFinite _) hP_pack
  have hscol : (G.strongReachableSet 2 4).ncard = 3 := by
    have heq : G.strongReachableSet 2 4 = (({1, 2, 3} : Finset (Fin 6)) : Set (Fin 6)) := by
      ext w
      simp only [mem_strongReachableSet_iff, Finset.coe_insert, Finset.coe_singleton,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨hwlt, p, _, hlen, hint⟩
        have hw0 : w ≠ 0 := by
          intro hw0; subst hw0
          rcases walk_len_le_two_eq (by decide) p hlen with ⟨h₁, -⟩ | ⟨y, h₁, h₂, rfl⟩
          · revert h₁; decide
          · have hpair : G.Adj 4 y ∧ G.Adj y 0 := ⟨h₁, h₂⟩
            have hy3 : y = 3 := by fin_cases y <;> first | rfl | exact absurd hpair (by decide)
            subst hy3
            exact absurd (hint 3 (by simp) (by decide) (by decide)) (by decide)
        fin_cases w <;> simp_all
      · rintro (rfl | rfl | rfl)
        · exact mem_strongReachableSet_two_of_adj (by decide) (by decide) (by decide) hadj45 hadj51
        · exact mem_strongReachableSet_two_of_adj (by decide) (by decide) (by decide) hadj45 hadj52
        · refine ⟨by decide, Walk.cons hadj43 Walk.nil, isPath_cons_nil hadj43,
            by simp, fun x hx hx4 hx3 ↦ ?_⟩
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_nil_iff,
            or_false] at hx
          rcases hx with rfl | rfl <;> contradiction
    rw [heq, Set.ncard_coe_finset]; decide
  have hwcol : (G.weakReachableSet 2 4).ncard = 4 := by
    have heq : G.weakReachableSet 2 4 = (({0, 1, 2, 3} : Finset (Fin 6)) : Set (Fin 6)) := by
      ext w
      simp only [mem_weakReachableSet_iff, Finset.coe_insert, Finset.coe_singleton,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨hwlt, _⟩ ↦ by fin_cases w <;> simp_all, ?_⟩
      rintro (rfl | rfl | rfl | rfl)
      · exact mem_weakReachableSet_two_of_adj (by decide) (by decide) (by decide) hadj43 hadj30
      · exact mem_weakReachableSet_two_of_adj (by decide) (by decide) (by decide) hadj45 hadj51
      · exact mem_weakReachableSet_two_of_adj (by decide) (by decide) (by decide) hadj45 hadj52
      · refine ⟨by decide, Walk.cons hadj43 Walk.nil, isPath_cons_nil hadj43,
          by simp, fun x hx ↦ ?_⟩
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_nil_iff,
          or_false] at hx
        rcases hx with rfl | rfl <;> decide
    rw [heq, Set.ncard_coe_finset]; decide
  exact ⟨hnbr, hpack, hscol, hwcol⟩

end EliminationAndWitnesses

end SimpleGraph
