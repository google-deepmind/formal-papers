module

public import PaperLib.Combinatorics.SetFamily.PowerfulInterval
public import PaperLib.Combinatorics.SimpleGraph.CoarseMenger.Basic

import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Data.Finset.Max

/-!
# Walk Projections and Powerful Off-Walk Interval Families

This module develops shortest-walk projection coordinates and off-walk component interval bounds
relative to a shortest `S`–`T` walk `R` in a simple graph `G`:

1. **First/last crossings and subwalk metric bounds**: `SimpleGraph.exists_first_crossing`,
   `SimpleGraph.exists_last_crossing`, `SimpleGraph.walk_dist_getVert`, and the path-length lower
   bound `SimpleGraph.walkLength_add_two_ge` under the absence of single-ball separators.
2. **Walk projection distance and extremal coordinates**: `SimpleGraph.walkDist`,
   `SimpleGraph.walkMinIdx`, `SimpleGraph.walkMaxIdx`, `SimpleGraph.walkVertex`,
   `SimpleGraph.walkLeftCoord`, `SimpleGraph.walkRightCoord`, `SimpleGraph.walkIntervalMin`, and
   `SimpleGraph.walkIntervalMax`, together with endpoint-guard lemmas avoiding `Int.toNat`
   clamping hazards.
3. **Powerful interval theorem for off-walk components**:
   `SimpleGraph.offWalkBall_isPowerfulIntervalSet`, proving that the `(a, b)` intervals of
   connected components outside `{x | G.walkDist R x ≤ c}` form a `(16 * ℓ)`-powerful interval
   family in `(0, R.length + 2)`.

## Main declarations

* `SimpleGraph.exists_first_crossing`, `SimpleGraph.exists_last_crossing`,
  `SimpleGraph.walk_dist_getVert`, `SimpleGraph.walkLength_add_two_ge`,
  `SimpleGraph.offWalkSurface_adj`.
* `SimpleGraph.walkDist`, `SimpleGraph.walkDist_def`, `SimpleGraph.walkDist_start`,
  `SimpleGraph.walkDist_end`, `SimpleGraph.walkDist_eq_zero_of_mem_support`,
  `SimpleGraph.walkDist_le_dist`, `SimpleGraph.walkDist_le_dist_of_mem_support`,
  `SimpleGraph.exists_idx_dist_eq_walkDist`, `SimpleGraph.walkDist_le_add_dist`,
  `SimpleGraph.walkDist_le_succ_of_adj`.
* `SimpleGraph.walkIdxFinset`, `SimpleGraph.walkIdxFinset_def`, `SimpleGraph.walkMinIdx`,
  `SimpleGraph.walkMinIdx_def`, `SimpleGraph.walkMaxIdx`, `SimpleGraph.walkMaxIdx_def`,
  `SimpleGraph.walkVertex`, `SimpleGraph.walkVertex_def`, `SimpleGraph.walkLeftCoord`,
  `SimpleGraph.walkLeftCoord_def`, `SimpleGraph.walkRightCoord`, `SimpleGraph.walkRightCoord_def`,
  `SimpleGraph.walkIntervalMin`, `SimpleGraph.walkIntervalMin_def`,
  `SimpleGraph.walkIntervalMax`, `SimpleGraph.walkIntervalMax_def`, and their evaluation and
  monotonicity API.
* `SimpleGraph.offWalkBall_isPowerfulIntervalSet`.

## References

* Tung Nguyen, Alex Scott, Paul Seymour, *A counterexample to the coarse Menger conjecture*,
  arXiv:2401.06685 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

section WalkCrossings

/-- Decomposes a walk `p : G.Walk u v` starting at a vertex satisfying `P` and ending at a vertex
violating `P` at its first crossing step `hadj : G.Adj a b`. -/
lemma exists_first_crossing {V : Type*} {G : SimpleGraph V} (P : V → Prop) :
    ∀ {u v : V} (p : G.Walk u v), P u → ¬ P v →
      ∃ (a b : V) (q₁ : G.Walk u a) (hadj : G.Adj a b) (q₂ : G.Walk b v),
        p = q₁.append (Walk.cons hadj q₂) ∧ P a ∧ ¬ P b ∧ ∀ z ∈ q₁.support, P z
  | u, _, Walk.nil, hu, hv => False.elim (hv hu)
  | u, _, @Walk.cons _ _ _ w _ h p', hu, hv => by
    classical
    by_cases hx : P w
    · obtain ⟨a, b, q₁, hadj, q₂, hde, ha, hb, hq₁⟩ := exists_first_crossing P p' hx hv
      refine ⟨a, b, Walk.cons h q₁, hadj, q₂, ?_, ha, hb, fun z hz ↦ ?_⟩
      · rw [hde, Walk.cons_append]
      · simp only [Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz'
        · exact hu
        · exact hq₁ z hz'
    · exact ⟨u, w, Walk.nil, h, p', rfl, hu, hx, fun z hz ↦ by
        have hzu : z = u := by simpa using hz
        exact hzu ▸ hu⟩

/-- Dual decomposition of a walk starting outside `P` and ending inside `P` at its last crossing
step into `P`. -/
lemma exists_last_crossing {V : Type*} {G : SimpleGraph V} (P : V → Prop) {u v : V}
    (p : G.Walk u v) (hu : ¬ P u) (hv : P v) :
    ∃ (a b : V) (q₁ : G.Walk u a) (hadj : G.Adj a b) (q₂ : G.Walk b v),
      p = q₁.append (Walk.cons hadj q₂) ∧ ¬ P a ∧ P b ∧ ∀ z ∈ q₂.support, P z := by
  obtain ⟨b, a, r₁, hadj, r₂, hde, hb, ha, hr₁⟩ := exists_first_crossing P p.reverse hv hu
  refine ⟨a, b, r₂.reverse, hadj.symm, r₁.reverse, ?_, ha, hb, fun z hz ↦ ?_⟩
  · have hrev := congrArg Walk.reverse hde
    simp only [Walk.reverse_reverse, Walk.reverse_append, Walk.reverse_cons] at hrev
    rw [← Walk.append_assoc, Walk.cons_append, Walk.nil_append] at hrev
    exact hrev
  · rw [Walk.support_reverse, List.mem_reverse] at hz
    exact hr₁ z hz

end WalkCrossings

section WalkDistProjection

variable {V : Type*} {G : SimpleGraph V} {S T : Set V}

/-- Along a shortest `S`–`T` walk `R`, distance between `R.getVert i` and `R.getVert j` equals
`|j - i|`. -/
lemma walk_dist_getVert {u v : V} (R : G.Walk u v)
    (hRdist : ∀ x ∈ S, ∀ y ∈ T, ∀ p : G.Walk x y, R.length ≤ p.length)
    (hu : u ∈ S) (hv : v ∈ T) {i j : ℕ} (hi : i ≤ R.length) (hj : j ≤ R.length) :
    G.dist (R.getVert i) (R.getVert j) = Int.natAbs ((j : ℤ) - i) := by
  wlog hij : i ≤ j generalizing i j
  · rw [dist_comm, this hj hi (le_of_not_ge hij)]; omega
  have hRlen : R.length = G.dist u v := by
    refine le_antisymm ?_ (G.dist_le R)
    obtain ⟨q, hq⟩ := (Walk.reachable R).exists_walk_length_eq_dist
    rw [← hq]; exact hRdist u hu v hv q
  let sub := (R.drop i).take (j - i)
  have hsub : sub.IsSubwalk R :=
    (Walk.isSubwalk_take (R.drop i) (j - i)).trans (Walk.isSubwalk_drop R i)
  have hsub_len : sub.length = G.dist (R.getVert i) ((R.drop i).getVert (j - i)) :=
    length_eq_dist_of_subwalk hRlen hsub
  have hend : (R.drop i).getVert (j - i) = R.getVert j := by
    rw [Walk.drop_getVert, Nat.add_sub_of_le hij]
  have hdist_eq : G.dist (R.getVert i) (R.getVert j) = sub.length := by
    rw [← hend, hsub_len]
  rw [hdist_eq, Walk.take_length, Walk.drop_length]
  have hmin : (j - i) ⊓ (R.length - i) = j - i := Nat.min_eq_left (Nat.sub_le_sub_right hj i)
  rw [hmin]; omega

/-- If a shortest `S`–`T` walk `R` is in a connected graph `G` with neither two `3`-separated
`S`–`T` paths nor a single `(8 * ℓ + c + 2)`-ball separator, then `16 * ℓ ≤ R.length + 2`. -/
lemma walkLength_add_two_ge {u v : V} (R : G.Walk u v) (hconn : G.Connected)
    (hRdist : ∀ x ∈ S, ∀ y ∈ T, ∀ p : G.Walk x y, R.length ≤ p.length)
    (hu : u ∈ S) (hv : v ∈ T)
    (hno2 : ¬ G.HasDistSeparatedPaths S T 2 3) {c ℓ : ℕ}
    (hnoSep : ∀ x : V, ¬ G.IsCoarseSeparator S T (8 * ℓ + c + 2) {x}) :
    16 * ℓ ≤ R.length + 2 := by
  by_contra hlt
  push Not at hlt
  let rMid := R.getVert (R.length / 2)
  have hnx := hnoSep rMid
  rw [isCoarseSeparator_iff] at hnx
  push Not at hnx
  obtain ⟨u', hu', v', hv', p, _, hfar⟩ := hnx
  refine hno2 (hasDistSeparatedPaths_iff_exists_walks.mpr ?_)
  let a : Fin 2 → V := fun i ↦ if i = 0 then u else u'
  let b : Fin 2 → V := fun i ↦ if i = 0 then v else v'
  let P : ∀ i : Fin 2, G.Walk (a i) (b i)
    | ⟨0, _⟩ => R
    | ⟨1, _⟩ => p
  refine ⟨a, b, P, fun i ↦ by fin_cases i <;> simp [a, hu, hu'],
    fun i ↦ by fin_cases i <;> simp [b, hv, hv'], fun i j hij ↦ ?_⟩
  wlog hij0 : (i : ℕ) < (j : ℕ) generalizing i j
  · have hji : (j : ℕ) < (i : ℕ) := lt_of_le_of_ne (le_of_not_gt hij0) (Fin.val_ne_of_ne hij).symm
    have hres := this j i hij.symm hji
    dsimp only at hres ⊢
    rw [le_edistSets_iff] at hres ⊢
    intro x hx y hy; rw [edist_comm]; exact hres y hy x hx
  have hi0 : i = 0 := Fin.ext (by omega)
  have hj1 : j = 1 := Fin.ext (by omega)
  subst hi0; subst hj1
  rw [le_edistSets_iff]; intro y hy w hw
  have hyR : y ∈ R.support := by simpa [P] using hy
  have hwP : w ∈ p.support := by simpa [P] using hw
  obtain ⟨k, rfl, hk_le⟩ := Walk.mem_support_iff_exists_getVert.mp hyR
  have hmid_y : G.dist rMid (R.getVert k) ≤ 8 * ℓ - 1 := by
    rw [walk_dist_getVert R hRdist hu hv (Nat.div_le_self _ _) hk_le]
    omega
  have hmid_w : 8 * ℓ + c + 3 ≤ G.dist rMid w := by
    have he := hfar rMid rfl w hwP
    rw [← (hconn rMid w).coe_dist_eq_edist] at he
    have : 8 * ℓ + c + 2 < G.dist rMid w := Nat.cast_lt.mp he
    omega
  have htri : G.dist rMid w ≤ G.dist rMid (R.getVert k) + G.dist (R.getVert k) w :=
    hconn.dist_triangle
  have h3 : 3 ≤ G.dist (R.getVert k) w := by omega
  change (3 : ℕ∞) ≤ G.edist (R.getVert k) w
  rw [← (hconn (R.getVert k) w).coe_dist_eq_edist]
  exact Nat.cast_le.mpr h3

/-- Combinatorial distance in `G` from a vertex `x` to the vertex set of a walk `R`. -/
noncomputable def walkDist (G : SimpleGraph V) {u v : V} (R : G.Walk u v) (x : V) : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i : Fin (R.length + 1) ↦ G.dist x (R.getVert i.val))

lemma walkDist_def (G : SimpleGraph V) {u v : V} (R : G.Walk u v) (x : V) :
    G.walkDist R x =
      Finset.univ.inf' Finset.univ_nonempty
        (fun i : Fin (R.length + 1) ↦ G.dist x (R.getVert i.val)) := rfl

lemma walkDist_le_dist {u v : V} (R : G.Walk u v) (x : V) {i : ℕ} (hi : i ≤ R.length) :
    G.walkDist R x ≤ G.dist x (R.getVert i) := by
  rw [walkDist_def]
  exact Finset.inf'_le (f := fun j : Fin (R.length + 1) ↦ G.dist x (R.getVert j.val))
    (Finset.mem_univ ⟨i, Nat.lt_succ_of_le hi⟩)

lemma exists_idx_dist_eq_walkDist {u v : V} (R : G.Walk u v) (x : V) :
    ∃ i : ℕ, i ≤ R.length ∧ G.dist x (R.getVert i) = G.walkDist R x := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun i : Fin (R.length + 1) ↦ G.dist x (R.getVert i.val))
  exact ⟨i.val, Nat.le_of_lt_succ i.isLt, hi.symm⟩

lemma walkDist_le_add_dist {u v : V} (R : G.Walk u v) (hconn : G.Connected) (x y : V) :
    G.walkDist R x ≤ G.walkDist R y + G.dist x y := by
  obtain ⟨i, hi, hid⟩ := exists_idx_dist_eq_walkDist R y
  calc G.walkDist R x ≤ G.dist x (R.getVert i) := walkDist_le_dist R x hi
    _ ≤ G.dist x y + G.dist y (R.getVert i) := hconn.dist_triangle
    _ = G.walkDist R y + G.dist x y := by rw [hid, Nat.add_comm]

lemma walkDist_le_succ_of_adj {u v : V} (R : G.Walk u v) (hconn : G.Connected) {x y : V}
    (hadj : G.Adj x y) : G.walkDist R x ≤ G.walkDist R y + 1 := by
  have h1 : G.dist x y = 1 := dist_eq_one_iff_adj.mpr hadj
  simpa [h1] using walkDist_le_add_dist R hconn x y

lemma walkDist_eq_zero_of_mem_support {u v : V} (R : G.Walk u v) {x : V}
    (hx : x ∈ R.support) : G.walkDist R x = 0 := by
  obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  have hle := walkDist_le_dist R (R.getVert i) hi
  rw [dist_self] at hle
  exact Nat.eq_zero_of_le_zero hle

@[simp] lemma walkDist_start {u v : V} (R : G.Walk u v) : G.walkDist R u = 0 :=
  walkDist_eq_zero_of_mem_support R R.start_mem_support

@[simp] lemma walkDist_end {u v : V} (R : G.Walk u v) : G.walkDist R v = 0 :=
  walkDist_eq_zero_of_mem_support R R.end_mem_support

lemma walkDist_le_dist_of_mem_support {u v : V} (R : G.Walk u v) (x : V) {r : V}
    (hr : r ∈ R.support) : G.walkDist R x ≤ G.dist x r := by
  obtain ⟨k, rfl, hk⟩ := Walk.mem_support_iff_exists_getVert.mp hr
  exact walkDist_le_dist R x hk

/-- Boundary-crossing surface relation: if `w` lies in `{z | G.walkDist R z ≤ c}` and its
neighbor `x` lies outside it, then `G.walkDist R w = c` and `G.walkDist R x = c + 1`. -/
lemma offWalkSurface_adj {u v : V} (R : G.Walk u v) (hconn : G.Connected) {c : ℕ}
    {w x : V} (hw : G.walkDist R w ≤ c) (hx : ¬ G.walkDist R x ≤ c) (hadj : G.Adj w x) :
    G.walkDist R w = c ∧ G.walkDist R x = c + 1 := by
  have h1 := walkDist_le_succ_of_adj R hconn hadj.symm
  have h2 := walkDist_le_succ_of_adj R hconn hadj
  omega

/-- Finset of indices along `R` attaining `G.walkDist R x`. -/
noncomputable def walkIdxFinset (G : SimpleGraph V) {u v : V} (R : G.Walk u v) (x : V) :
    Finset (Fin (R.length + 1)) := by
  classical
  exact Finset.univ.filter fun i : Fin (R.length + 1) ↦ G.dist x (R.getVert i.val) = G.walkDist R x

lemma walkIdxFinset_def (G : SimpleGraph V) {u v : V} (R : G.Walk u v) (x : V) :
    G.walkIdxFinset R x = by
      classical
      exact Finset.univ.filter fun i : Fin (R.length + 1) ↦
        G.dist x (R.getVert i.val) = G.walkDist R x := rfl

lemma walkIdxFinset_nonempty {u v : V} (R : G.Walk u v) (x : V) :
    (G.walkIdxFinset R x).Nonempty := by
  obtain ⟨i, hi, hid⟩ := exists_idx_dist_eq_walkDist R x
  refine ⟨⟨i, Nat.lt_succ_of_le hi⟩, ?_⟩
  classical
  simp only [walkIdxFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  exact hid

/-- Minimum walk index on `R` realizing `G.walkDist R x`. -/
noncomputable def walkMinIdx (G : SimpleGraph V) {u v : V} (R : G.Walk u v) (x : V) : ℕ :=
  ((G.walkIdxFinset R x).min' (walkIdxFinset_nonempty R x)).val

lemma walkMinIdx_def (G : SimpleGraph V) {u v : V} (R : G.Walk u v) (x : V) :
    G.walkMinIdx R x = ((G.walkIdxFinset R x).min' (walkIdxFinset_nonempty R x)).val := rfl

/-- Maximum walk index on `R` realizing `G.walkDist R x`. -/
noncomputable def walkMaxIdx (G : SimpleGraph V) {u v : V} (R : G.Walk u v) (x : V) : ℕ :=
  ((G.walkIdxFinset R x).max' (walkIdxFinset_nonempty R x)).val

lemma walkMaxIdx_def (G : SimpleGraph V) {u v : V} (R : G.Walk u v) (x : V) :
    G.walkMaxIdx R x = ((G.walkIdxFinset R x).max' (walkIdxFinset_nonempty R x)).val := rfl

lemma walkMinIdx_le {u v : V} (R : G.Walk u v) (x : V) : G.walkMinIdx R x ≤ R.length :=
  Nat.le_of_lt_succ ((G.walkIdxFinset R x).min' (walkIdxFinset_nonempty R x)).isLt

lemma walkMaxIdx_le {u v : V} (R : G.Walk u v) (x : V) : G.walkMaxIdx R x ≤ R.length :=
  Nat.le_of_lt_succ ((G.walkIdxFinset R x).max' (walkIdxFinset_nonempty R x)).isLt

lemma dist_walkMinIdx {u v : V} (R : G.Walk u v) (x : V) :
    G.dist x (R.getVert (G.walkMinIdx R x)) = G.walkDist R x := by
  classical
  have hm := (G.walkIdxFinset R x).min'_mem (walkIdxFinset_nonempty R x)
  simp only [walkIdxFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hm
  exact hm

lemma dist_walkMaxIdx {u v : V} (R : G.Walk u v) (x : V) :
    G.dist x (R.getVert (G.walkMaxIdx R x)) = G.walkDist R x := by
  classical
  have hm := (G.walkIdxFinset R x).max'_mem (walkIdxFinset_nonempty R x)
  simp only [walkIdxFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hm
  exact hm

lemma walkMinIdx_le_of_eq {u v : V} (R : G.Walk u v) {x : V} {i : ℕ} (hi : i ≤ R.length)
    (hdist : G.dist x (R.getVert i) = G.walkDist R x) : G.walkMinIdx R x ≤ i := by
  classical
  have hm : (⟨i, Nat.lt_succ_of_le hi⟩ : Fin (R.length + 1)) ∈ G.walkIdxFinset R x := by
    simp only [walkIdxFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hdist
  exact (G.walkIdxFinset R x).min'_le ⟨i, Nat.lt_succ_of_le hi⟩ hm

lemma le_walkMaxIdx_of_eq {u v : V} (R : G.Walk u v) {x : V} {i : ℕ} (hi : i ≤ R.length)
    (hdist : G.dist x (R.getVert i) = G.walkDist R x) : i ≤ G.walkMaxIdx R x := by
  classical
  have hm : (⟨i, Nat.lt_succ_of_le hi⟩ : Fin (R.length + 1)) ∈ G.walkIdxFinset R x := by
    simp only [walkIdxFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hdist
  exact (G.walkIdxFinset R x).le_max' ⟨i, Nat.lt_succ_of_le hi⟩ hm

lemma walkMinIdx_le_walkMaxIdx {u v : V} (R : G.Walk u v) (x : V) :
    G.walkMinIdx R x ≤ G.walkMaxIdx R x :=
  (G.walkIdxFinset R x).min'_le _ ((G.walkIdxFinset R x).max'_mem (walkIdxFinset_nonempty R x))

/-- The `1`-based vertex along `R` (`k ↦ R.getVert (k - 1).toNat`), for `1 ≤ k ≤ R.length + 1`. -/
def walkVertex (G : SimpleGraph V) {u v : V} (R : G.Walk u v) (k : ℤ) : V :=
  R.getVert (k - 1).toNat

lemma walkVertex_def (G : SimpleGraph V) {u v : V} (R : G.Walk u v) (k : ℤ) :
    G.walkVertex R k = R.getVert (k - 1).toNat := rfl

@[simp] lemma walkVertex_one {u v : V} (R : G.Walk u v) : G.walkVertex R 1 = u := by
  simp [walkVertex]

lemma walkVertex_length_add_one {u v : V} (R : G.Walk u v) :
    G.walkVertex R ((R.length : ℤ) + 1) = v := by
  simp [walkVertex]

lemma walkVertex_eq_getVert {u v : V} (R : G.Walk u v) (i : ℕ) :
    G.walkVertex R ((i : ℤ) + 1) = R.getVert i := by
  simp [walkVertex]

lemma walkVertex_mem_support {u v : V} (R : G.Walk u v) (k : ℤ) :
    G.walkVertex R k ∈ R.support :=
  Walk.getVert_mem_support R _

lemma dist_walkVertex_walkVertex {u v : V} (R : G.Walk u v)
    (hRdist : ∀ x ∈ S, ∀ y ∈ T, ∀ p : G.Walk x y, R.length ≤ p.length)
    (hu : u ∈ S) (hv : v ∈ T) {k₁ k₂ : ℤ}
    (h1a : 1 ≤ k₁) (h1b : k₁ ≤ (R.length : ℤ) + 1)
    (h2a : 1 ≤ k₂) (h2b : k₂ ≤ (R.length : ℤ) + 1) :
    G.dist (G.walkVertex R k₁) (G.walkVertex R k₂) = Int.natAbs (k₂ - k₁) := by
  have hle1 : (k₁ - 1).toNat ≤ R.length := by omega
  have hle2 : (k₂ - 1).toNat ≤ R.length := by omega
  rw [walkVertex, walkVertex, walk_dist_getVert R hRdist hu hv hle1 hle2]
  omega

/-- Left endpoint coordinate `a(x) ∈ [0, R.length + 1]` relative to `(R, S, c)`: `0` when
`x ∈ S` and `c + 4 ≤ G.walkDist R x`, and `(G.walkMinIdx R x : ℤ) + 1` otherwise. -/
noncomputable def walkLeftCoord (G : SimpleGraph V) {u v : V} (R : G.Walk u v)
    (S : Set V) (c : ℕ) (x : V) : ℤ := by
  classical
  exact if x ∈ S ∧ c + 4 ≤ G.walkDist R x then 0 else (G.walkMinIdx R x : ℤ) + 1

lemma walkLeftCoord_def (G : SimpleGraph V) {u v : V} (R : G.Walk u v)
    (S : Set V) (c : ℕ) (x : V) :
    G.walkLeftCoord R S c x = by
      classical
      exact if x ∈ S ∧ c + 4 ≤ G.walkDist R x then 0 else (G.walkMinIdx R x : ℤ) + 1 := rfl

/-- Right endpoint coordinate `b(x) ∈ [1, R.length + 2]` relative to `(R, T, c)`: `R.length + 2`
when `x ∈ T` and `c + 4 ≤ G.walkDist R x`, and `(G.walkMaxIdx R x : ℤ) + 1` otherwise. -/
noncomputable def walkRightCoord (G : SimpleGraph V) {u v : V} (R : G.Walk u v)
    (T : Set V) (c : ℕ) (x : V) : ℤ := by
  classical
  exact if x ∈ T ∧ c + 4 ≤ G.walkDist R x then (R.length : ℤ) + 2 else (G.walkMaxIdx R x : ℤ) + 1

lemma walkRightCoord_def (G : SimpleGraph V) {u v : V} (R : G.Walk u v)
    (T : Set V) (c : ℕ) (x : V) :
    G.walkRightCoord R T c x = by
      classical
      exact if x ∈ T ∧ c + 4 ≤ G.walkDist R x then (R.length : ℤ) + 2
        else (G.walkMaxIdx R x : ℤ) + 1 := rfl

lemma walkLeftCoord_eq_succ_of_not {u v : V} (R : G.Walk u v) (c : ℕ) {x : V}
    (hx : ¬ (x ∈ S ∧ c + 4 ≤ G.walkDist R x)) :
    G.walkLeftCoord R S c x = (G.walkMinIdx R x : ℤ) + 1 := by
  classical simp [walkLeftCoord, hx]

lemma walkRightCoord_eq_succ_of_not {u v : V} (R : G.Walk u v) (c : ℕ) {x : V}
    (hx : ¬ (x ∈ T ∧ c + 4 ≤ G.walkDist R x)) :
    G.walkRightCoord R T c x = (G.walkMaxIdx R x : ℤ) + 1 := by
  classical simp [walkRightCoord, hx]

lemma walkLeftCoord_eq_zero_imp {u v : V} (R : G.Walk u v) (c : ℕ) {x : V}
    (hx : G.walkLeftCoord R S c x = 0) : x ∈ S ∧ c + 4 ≤ G.walkDist R x := by
  classical
  by_contra hnot
  have heq := walkLeftCoord_eq_succ_of_not R c hnot
  omega

lemma walkRightCoord_eq_top_imp {u v : V} (R : G.Walk u v) (c : ℕ) {x : V}
    (hx : G.walkRightCoord R T c x = (R.length : ℤ) + 2) : x ∈ T ∧ c + 4 ≤ G.walkDist R x := by
  classical
  by_contra hnot
  have heq := walkRightCoord_eq_succ_of_not R c hnot
  have hle := walkMaxIdx_le R x
  omega

lemma walkLeftCoord_pos_imp {u v : V} (R : G.Walk u v) (c : ℕ) {x : V}
    (hx : 1 ≤ G.walkLeftCoord R S c x) :
    ¬ (x ∈ S ∧ c + 4 ≤ G.walkDist R x) ∧
      G.walkLeftCoord R S c x ≤ (R.length : ℤ) + 1 ∧
      G.dist x (G.walkVertex R (G.walkLeftCoord R S c x)) = G.walkDist R x := by
  classical
  have hn : ¬ (x ∈ S ∧ c + 4 ≤ G.walkDist R x) := fun hs ↦ by
    have : G.walkLeftCoord R S c x = 0 := by simp [walkLeftCoord, hs]
    omega
  have heq := walkLeftCoord_eq_succ_of_not R c hn
  have hle := walkMinIdx_le R x
  refine ⟨hn, by omega, ?_⟩
  rw [heq, walkVertex_eq_getVert]
  exact dist_walkMinIdx R x

lemma walkRightCoord_lt_top_imp {u v : V} (R : G.Walk u v) (c : ℕ) {x : V}
    (hx : G.walkRightCoord R T c x ≤ (R.length : ℤ) + 1) :
    ¬ (x ∈ T ∧ c + 4 ≤ G.walkDist R x) ∧
      1 ≤ G.walkRightCoord R T c x ∧
      G.dist x (G.walkVertex R (G.walkRightCoord R T c x)) = G.walkDist R x := by
  classical
  have hn : ¬ (x ∈ T ∧ c + 4 ≤ G.walkDist R x) := fun ht ↦ by
    have : G.walkRightCoord R T c x = (R.length : ℤ) + 2 := by simp [walkRightCoord, ht]
    omega
  have heq := walkRightCoord_eq_succ_of_not R c hn
  refine ⟨hn, by omega, ?_⟩
  rw [heq, walkVertex_eq_getVert]
  exact dist_walkMaxIdx R x

lemma walkLeftCoord_bounds {u v : V} (R : G.Walk u v) (c : ℕ) (hST : Disjoint S T) (x : V) :
    0 ≤ G.walkLeftCoord R S c x ∧ G.walkLeftCoord R S c x ≤ G.walkRightCoord R T c x ∧
      G.walkRightCoord R T c x ≤ (R.length : ℤ) + 2 := by
  classical
  have ha := walkMinIdx_le R x
  have hb := walkMaxIdx_le R x
  have hab := walkMinIdx_le_walkMaxIdx R x
  by_cases hxS : x ∈ S ∧ c + 4 ≤ G.walkDist R x
  · have hxT : ¬ (x ∈ T ∧ c + 4 ≤ G.walkDist R x) := fun ⟨ht, _⟩ ↦ Set.disjoint_left.mp hST hxS.1 ht
    simp only [walkLeftCoord, walkRightCoord, hxS]
    split_ifs <;> omega
  · simp only [walkLeftCoord, walkRightCoord, hxS]
    split_ifs <;> omega

/-- Minimum left endpoint `a(U)` of a vertex set `U ⊆ V`. -/
noncomputable def walkIntervalMin (G : SimpleGraph V) {u v : V} (R : G.Walk u v)
    (S : Set V) (c : ℕ) (U : Set V) : ℤ :=
  ((sInf ((fun x ↦ (G.walkLeftCoord R S c x).toNat) '' U) : ℕ) : ℤ)

lemma walkIntervalMin_def (G : SimpleGraph V) {u v : V} (R : G.Walk u v)
    (S : Set V) (c : ℕ) (U : Set V) :
    G.walkIntervalMin R S c U =
      ((sInf ((fun x ↦ (G.walkLeftCoord R S c x).toNat) '' U) : ℕ) : ℤ) := rfl

/-- Maximum right endpoint `b(U)` of a vertex set `U ⊆ V`. -/
noncomputable def walkIntervalMax (G : SimpleGraph V) {u v : V} (R : G.Walk u v)
    (T : Set V) (c : ℕ) (U : Set V) : ℤ :=
  ((sSup ((fun x ↦ (G.walkRightCoord R T c x).toNat) '' U) : ℕ) : ℤ)

lemma walkIntervalMax_def (G : SimpleGraph V) {u v : V} (R : G.Walk u v)
    (T : Set V) (c : ℕ) (U : Set V) :
    G.walkIntervalMax R T c U =
      ((sSup ((fun x ↦ (G.walkRightCoord R T c x).toNat) '' U) : ℕ) : ℤ) := rfl

lemma walkIntervalMin_le_of_mem {u v : V} (R : G.Walk u v) (c : ℕ) (hST : Disjoint S T)
    {U : Set V} {x : V} (hx : x ∈ U) :
    G.walkIntervalMin R S c U ≤ G.walkLeftCoord R S c x := by
  have hbnd := (walkLeftCoord_bounds R c hST x).1
  have hle : ((sInf ((fun y ↦ (G.walkLeftCoord R S c y).toNat) '' U) : ℕ) : ℤ) ≤
      ((G.walkLeftCoord R S c x).toNat : ℤ) :=
    Int.ofNat_le.mpr (Nat.sInf_le ⟨x, hx, rfl⟩)
  dsimp [walkIntervalMin]; omega

lemma exists_mem_eq_walkIntervalMin {u v : V} (R : G.Walk u v) (c : ℕ) (hST : Disjoint S T)
    {U : Set V} (hU : U.Nonempty) :
    ∃ x ∈ U, G.walkLeftCoord R S c x = G.walkIntervalMin R S c U := by
  have hne : ((fun y ↦ (G.walkLeftCoord R S c y).toNat) '' U).Nonempty := hU.image _
  obtain ⟨x, hx, hxeq⟩ := Nat.sInf_mem hne
  have hbnd := (walkLeftCoord_bounds R c hST x).1
  have hcast : ((sInf ((fun y ↦ (G.walkLeftCoord R S c y).toNat) '' U) : ℕ) : ℤ) =
      ((G.walkLeftCoord R S c x).toNat : ℤ) := congrArg Nat.cast hxeq.symm
  exact ⟨x, hx, by dsimp [walkIntervalMin]; omega⟩

lemma le_walkIntervalMax_of_mem {u v : V} (R : G.Walk u v) (c : ℕ) (hST : Disjoint S T)
    {U : Set V} {x : V} (hx : x ∈ U) :
    G.walkRightCoord R T c x ≤ G.walkIntervalMax R T c U := by
  have hbnd := walkLeftCoord_bounds R c hST x
  have hbdd : BddAbove ((fun y ↦ (G.walkRightCoord R T c y).toNat) '' U) :=
    ⟨R.length + 2, by
      rintro _ ⟨y, _, rfl⟩
      dsimp only
      have hy := (walkLeftCoord_bounds R c hST y).2.2
      omega⟩
  have hle : ((G.walkRightCoord R T c x).toNat : ℤ) ≤
      ((sSup ((fun y ↦ (G.walkRightCoord R T c y).toNat) '' U) : ℕ) : ℤ) :=
    Int.ofNat_le.mpr (le_csSup hbdd ⟨x, hx, rfl⟩)
  dsimp [walkIntervalMax]; omega

lemma exists_mem_eq_walkIntervalMax {u v : V} (R : G.Walk u v) (c : ℕ) (hST : Disjoint S T)
    {U : Set V} (hU : U.Nonempty) :
    ∃ x ∈ U, G.walkRightCoord R T c x = G.walkIntervalMax R T c U := by
  have hne : ((fun y ↦ (G.walkRightCoord R T c y).toNat) '' U).Nonempty := hU.image _
  have hbdd : BddAbove ((fun y ↦ (G.walkRightCoord R T c y).toNat) '' U) :=
    ⟨R.length + 2, by
      rintro _ ⟨y, _, rfl⟩
      dsimp only
      have hy := (walkLeftCoord_bounds R c hST y).2.2
      omega⟩
  obtain ⟨x, hx, hxeq⟩ := Nat.sSup_mem hne hbdd
  have hbnd := walkLeftCoord_bounds R c hST x
  have hcast : ((sSup ((fun y ↦ (G.walkRightCoord R T c y).toNat) '' U) : ℕ) : ℤ) =
      ((G.walkRightCoord R T c x).toNat : ℤ) := congrArg Nat.cast hxeq.symm
  exact ⟨x, hx, by dsimp [walkIntervalMax]; omega⟩

lemma walkIntervalMin_le_walkIntervalMax {u v : V} (R : G.Walk u v) (c : ℕ) (hST : Disjoint S T)
    {U : Set V} (hU : U.Nonempty) :
    0 ≤ G.walkIntervalMin R S c U ∧ G.walkIntervalMin R S c U ≤ G.walkIntervalMax R T c U ∧
      G.walkIntervalMax R T c U ≤ (R.length : ℤ) + 2 := by
  obtain ⟨x, _, hax⟩ := exists_mem_eq_walkIntervalMin R c hST hU
  obtain ⟨y, hy, hby⟩ := exists_mem_eq_walkIntervalMax R c hST hU
  have hx := walkLeftCoord_bounds R c hST x
  have hyb := walkLeftCoord_bounds R c hST y
  have hmin : G.walkIntervalMin R S c U ≤ G.walkLeftCoord R S c y :=
    walkIntervalMin_le_of_mem R c hST hy
  exact ⟨hax ▸ hx.1, hby ▸ (hmin.trans hyb.2.1), hby ▸ hyb.2.2⟩

lemma walkInterval_bounds_mono {u v : V} (R : G.Walk u v) (c : ℕ) (hST : Disjoint S T)
    {U₁ U₂ : Set V} (hU₁ : U₁.Nonempty) (hsub : U₁ ⊆ U₂) :
    G.walkIntervalMin R S c U₂ ≤ G.walkIntervalMin R S c U₁ ∧
      G.walkIntervalMax R T c U₁ ≤ G.walkIntervalMax R T c U₂ := by
  obtain ⟨x, hx, hax⟩ := exists_mem_eq_walkIntervalMin R c hST hU₁
  obtain ⟨y, hy, hby⟩ := exists_mem_eq_walkIntervalMax R c hST hU₁
  exact ⟨hax ▸ walkIntervalMin_le_of_mem R c hST (hsub hx),
    hby ▸ le_walkIntervalMax_of_mem R c hST (hsub hy)⟩

lemma exists_mem_source_of_walkIntervalMin_eq_zero {u v : V} (R : G.Walk u v) (c : ℕ)
    (hST : Disjoint S T) {U : Set V} (hU : U.Nonempty)
    (h0 : G.walkIntervalMin R S c U = 0) :
    ∃ x ∈ U, x ∈ S ∧ c + 4 ≤ G.walkDist R x := by
  obtain ⟨x, hxU, hax⟩ := exists_mem_eq_walkIntervalMin R c hST hU
  have hx0 : G.walkLeftCoord R S c x = 0 := hax.trans h0
  exact ⟨x, hxU, walkLeftCoord_eq_zero_imp R c hx0⟩

lemma exists_mem_target_of_walkIntervalMax_eq_add_two {u v : V} (R : G.Walk u v) (c : ℕ)
    (hST : Disjoint S T) {U : Set V} (hU : U.Nonempty)
    (htop : G.walkIntervalMax R T c U = (R.length : ℤ) + 2) :
    ∃ x ∈ U, x ∈ T ∧ c + 4 ≤ G.walkDist R x := by
  obtain ⟨x, hxU, hbx⟩ := exists_mem_eq_walkIntervalMax R c hST hU
  have hxtop : G.walkRightCoord R T c x = (R.length : ℤ) + 2 := hbx.trans htop
  exact ⟨x, hxU, walkRightCoord_eq_top_imp R c hxtop⟩

private lemma dist_m_vertex_ge_of_not_mem_ball {u v : V} (R : G.Walk u v) (hconn : G.Connected)
    (hRdist : ∀ x ∈ S, ∀ y ∈ T, ∀ p : G.Walk x y, R.length ≤ p.length)
    (hu : u ∈ S) (hv : v ∈ T) {m : ℤ} {c ℓ : ℕ}
    (hm1 : 1 ≤ m) (hm2 : m ≤ (R.length : ℤ) + 1) {w : V}
    (hwB : w ∉ G.metricBall (G.walkVertex R m) (8 * ℓ + c + 2)) {k : ℕ} (hk : k ≤ R.length)
    (hdk : G.dist w (R.getVert k) = G.walkDist R w) :
    8 * ℓ + c + 3 ≤ Int.natAbs ((k : ℤ) + 1 - m) + G.walkDist R w := by
  rw [mem_metricBall_iff, ← (hconn (G.walkVertex R m) w).coe_dist_eq_edist] at hwB
  have hfar : 8 * ℓ + c + 3 ≤ G.dist (G.walkVertex R m) w := by
    have : ¬ G.dist (G.walkVertex R m) w ≤ 8 * ℓ + c + 2 := fun hle ↦ hwB (Nat.cast_le.mpr hle)
    omega
  have htri : G.dist (G.walkVertex R m) w ≤
      G.dist (G.walkVertex R m) (G.walkVertex R ((k : ℤ) + 1)) +
        G.dist (G.walkVertex R ((k : ℤ) + 1)) w := hconn.dist_triangle
  have hdist_r := dist_walkVertex_walkVertex R hRdist hu hv hm1 hm2
    (by omega : (1 : ℤ) ≤ (k : ℤ) + 1) (by omega : (k : ℤ) + 1 ≤ (R.length : ℤ) + 1)
  have hdist_w : G.dist (G.walkVertex R ((k : ℤ) + 1)) w = G.walkDist R w := by
    rw [dist_comm, walkVertex_eq_getVert, hdk]
  rw [hdist_r, hdist_w] at htri
  omega

private lemma offWalkBall_sep_two {u v : V} (R : G.Walk u v) (hconn : G.Connected)
    (hRdist : ∀ x ∈ S, ∀ y ∈ T, ∀ p : G.Walk x y, R.length ≤ p.length)
    (hu : u ∈ S) (hv : v ∈ T) {c ℓ : ℕ} (hc : 7 ≤ c) (hℓ : 2 * c + 5 ≤ ℓ)
    {m : ℤ} {W₁ W₂ : Set V}
    (hW₁_dist : ∀ w ∈ W₁, G.walkDist R w ≤ c)
    (hW₂_dist : ∀ w ∈ W₂, G.walkDist R w ≤ c)
    (ha_W1 : ∀ w ∈ W₁, G.walkLeftCoord R S c w ≤ m - 8 * (ℓ : ℤ) - 3)
    (hb_W2 : ∀ w ∈ W₂, m + 8 * (ℓ : ℤ) + 3 ≤ G.walkRightCoord R T c w)
    (hh0 : 0 ≤ m - 8 * (ℓ : ℤ))
    (hhn : m + 8 * (ℓ : ℤ) ≤ (R.length : ℤ) + 2) :
    ∀ x ∈ W₁ ∪ S, ∀ y ∈ W₂ ∪ T, 2 ≤ G.dist x y := by
  classical
  intro x hx y hy
  have hfromS : ∃ s₀ ∈ S, ∃ q₁ : G.Walk s₀ x,
      (q₁.length : ℤ) ≤ if x ∈ W₁ then m - 8 * (ℓ : ℤ) - 4 + (c : ℤ) else 0 := by
    rcases hx with hxW | hxS
    · have hdw : G.walkDist R x ≤ c := hW₁_dist x hxW
      have hxSn : ¬ (x ∈ S ∧ c + 4 ≤ G.walkDist R x) := fun ⟨_, hd⟩ ↦ by omega
      have hcoord := walkLeftCoord_eq_succ_of_not R c hxSn
      have hsub : (R.take (G.walkMinIdx R x)).length = G.walkMinIdx R x := by
        rw [Walk.take_length]; exact Nat.min_eq_left (walkMinIdx_le R x)
      obtain ⟨q, hqlen⟩ :=
        (hconn (R.getVert (G.walkMinIdx R x)) x).exists_walk_length_eq_dist
      rw [dist_comm, dist_walkMinIdx] at hqlen
      refine ⟨u, hu, (R.take (G.walkMinIdx R x)).append q, ?_⟩
      simp only [hxW, ↓reduceIte, Walk.length_append, hsub, hqlen]
      have hax := ha_W1 x hxW
      omega
    · refine ⟨x, hxS, Walk.nil, ?_⟩
      by_cases hxW : x ∈ W₁
      · simp only [hxW, ↓reduceIte, Walk.length_nil, Nat.cast_zero]; omega
      · simp only [hxW, ↓reduceIte, Walk.length_nil, Nat.cast_zero, le_refl]
  have htoT : ∃ t₀ ∈ T, ∃ q₂ : G.Walk y t₀,
      (q₂.length : ℤ) ≤ if y ∈ W₂ then
        (c : ℤ) + ((R.length : ℤ) + 2) - m - 8 * (ℓ : ℤ) - 4 else 0 := by
    rcases hy with hyW | hyT
    · have hdw : G.walkDist R y ≤ c := hW₂_dist y hyW
      have hyTn : ¬ (y ∈ T ∧ c + 4 ≤ G.walkDist R y) := fun ⟨_, hd⟩ ↦ by omega
      have hcoord := walkRightCoord_eq_succ_of_not R c hyTn
      have hsub : (R.drop (G.walkMaxIdx R y)).length = R.length - G.walkMaxIdx R y :=
        Walk.drop_length _ _
      obtain ⟨q, hqlen⟩ :=
        (hconn y (R.getVert (G.walkMaxIdx R y))).exists_walk_length_eq_dist
      rw [dist_walkMaxIdx] at hqlen
      refine ⟨v, hv, q.append (R.drop (G.walkMaxIdx R y)), ?_⟩
      simp only [hyW, ↓reduceIte, Walk.length_append, hsub, hqlen]
      have hby := hb_W2 y hyW
      have hbl := walkMaxIdx_le R y
      omega
    · refine ⟨y, hyT, Walk.nil, ?_⟩
      by_cases hyW : y ∈ W₂
      · simp only [hyW, ↓reduceIte, Walk.length_nil, Nat.cast_zero]; omega
      · simp only [hyW, ↓reduceIte, Walk.length_nil, Nat.cast_zero, le_refl]
  obtain ⟨s₀, hs₀, q₁, hq₁⟩ := hfromS
  obtain ⟨t₀, ht₀, q₂, hq₂⟩ := htoT
  obtain ⟨qmid, hqmid⟩ := (hconn x y).exists_walk_length_eq_dist
  have htot := hRdist s₀ hs₀ t₀ ht₀ (q₁.append (qmid.append q₂))
  simp only [Walk.length_append, hqmid] at htot
  by_cases hxW : x ∈ W₁ <;> by_cases hyW : y ∈ W₂
  · simp only [hxW, ↓reduceIte] at hq₁; simp only [hyW, ↓reduceIte] at hq₂; omega
  · simp only [hxW, ↓reduceIte] at hq₁; simp only [hyW, ↓reduceIte] at hq₂; omega
  · simp only [hxW, ↓reduceIte] at hq₁; simp only [hyW, ↓reduceIte] at hq₂; omega
  · simp only [hxW, ↓reduceIte] at hq₁; simp only [hyW, ↓reduceIte] at hq₂; omega

private lemma offWalkBall_leftInterval_le {u v : V} (R : G.Walk u v) (hconn : G.Connected)
    (hRdist : ∀ x ∈ S, ∀ y ∈ T, ∀ p : G.Walk x y, R.length ≤ p.length)
    (hu : u ∈ S) (hv : v ∈ T) (hST : Disjoint S T) {c ℓ : ℕ} (hℓ : 2 * c + 5 ≤ ℓ)
    {m : ℤ} (hm1 : 1 ≤ m) (hm2 : m ≤ (R.length : ℤ) + 1) (hh0 : 0 ≤ m - 8 * (ℓ : ℤ))
    {C : (G.induce {x : V | G.walkDist R x ≤ c}ᶜ).ConnectedComponent}
    {c₁ wStart : V} (hc₁_out : c₁ ∉ {x : V | G.walkDist R x ≤ c})
    (hc₁_comp : (⟨c₁, hc₁_out⟩ : ↥({x : V | G.walkDist R x ≤ c}ᶜ)) ∈ C.supp)
    (hadj : G.Adj c₁ wStart)
    (hwStart : wStart ∈ {w : V | w ∈ {x : V | G.walkDist R x ≤ c} \
      G.metricBall (G.walkVertex R m) (8 * ℓ + c + 2) ∧ G.walkLeftCoord R S c w ≤ m} ∪ S)
    (hw_notB : wStart ∉ G.metricBall (G.walkVertex R m) (8 * ℓ + c + 2))
    (hw_n2 : wStart ∉ {w : V | w ∈ {x : V | G.walkDist R x ≤ c} \
      G.metricBall (G.walkVertex R m) (8 * ℓ + c + 2) ∧ m ≤ G.walkRightCoord R T c w} ∪ T)
    (ha_W1 : ∀ w ∈ {w : V | w ∈ {x : V | G.walkDist R x ≤ c} \
      G.metricBall (G.walkVertex R m) (8 * ℓ + c + 2) ∧ G.walkLeftCoord R S c w ≤ m},
      G.walkLeftCoord R S c w ≤ m - 8 * (ℓ : ℤ) - 3) :
    G.walkIntervalMin R S c (Subtype.val '' C.supp) ≤ m - 8 * (ℓ : ℤ) := by
  let Wset : Set V := {x : V | G.walkDist R x ≤ c}
  let B := G.metricBall (G.walkVertex R m) (8 * ℓ + c + 2)
  let Cverts : Set V := Subtype.val '' C.supp
  by_cases hwW : wStart ∈ Wset
  · have hwW₁ : wStart ∈ {w : V | w ∈ Wset \ B ∧ G.walkLeftCoord R S c w ≤ m} := by
      refine ⟨⟨hwW, hw_notB⟩, ?_⟩
      by_contra hgt; push Not at hgt
      have hle := (walkLeftCoord_bounds R c hST wStart).2.1
      exact hw_n2 (Or.inl ⟨⟨hwW, hw_notB⟩, by omega⟩)
    obtain ⟨hdwStart, hdc₁⟩ := offWalkSurface_adj R hconn hwW hc₁_out hadj.symm
    have hwSn : ¬ (wStart ∈ S ∧ c + 4 ≤ G.walkDist R wStart) := fun ⟨_, hd⟩ ↦ by omega
    have hc₁S : ¬ (c₁ ∈ S ∧ c + 4 ≤ G.walkDist R c₁) := fun ⟨_, hd⟩ ↦ by omega
    have haIdx_le_c1 : G.walkMinIdx R c₁ ≤ G.walkMinIdx R wStart := by
      apply walkMinIdx_le_of_eq R (walkMinIdx_le R wStart)
      have htri : G.dist c₁ (R.getVert (G.walkMinIdx R wStart)) ≤
          G.dist c₁ wStart + G.dist wStart (R.getVert (G.walkMinIdx R wStart)) :=
        hconn.dist_triangle
      have hadj_c1w : G.dist c₁ wStart = 1 := dist_eq_one_iff_adj.mpr hadj
      rw [hadj_c1w, dist_walkMinIdx, hdwStart] at htri
      have hge := walkDist_le_dist R c₁ (walkMinIdx_le R wStart)
      omega
    have hcoord_w := walkLeftCoord_eq_succ_of_not R c hwSn
    have hcoord_c1 := walkLeftCoord_eq_succ_of_not R c hc₁S
    have hc1_mem : c₁ ∈ Cverts := ⟨⟨c₁, hc₁_out⟩, hc₁_comp, rfl⟩
    exact le_trans (walkIntervalMin_le_of_mem R c hST hc1_mem)
      (le_trans (by omega) (le_trans (ha_W1 wStart hwW₁) (by omega)))
  · have hwS : wStart ∈ S := hwStart.elim (fun hwW₁ ↦ False.elim (hwW hwW₁.1.1)) id
    have hw_mem_C : wStart ∈ Cverts := by
      have hadj_C : (G.induce Wsetᶜ).Adj ⟨c₁, hc₁_out⟩ ⟨wStart, hwW⟩ := hadj
      exact ⟨⟨wStart, hwW⟩, ConnectedComponent.mem_supp_of_adj_mem_supp C hc₁_comp hadj_C, rfl⟩
    have hcoord_w : G.walkLeftCoord R S c wStart ≤ m - 8 * (ℓ : ℤ) := by
      by_cases hdc : c + 4 ≤ G.walkDist R wStart
      · have : G.walkLeftCoord R S c wStart = 0 := by classical simp [walkLeftCoord, hwS, hdc]
        omega
      · push Not at hdc
        have hwSn : ¬ (wStart ∈ S ∧ c + 4 ≤ G.walkDist R wStart) := fun ⟨_, hd⟩ ↦ by omega
        have hcoord := walkLeftCoord_eq_succ_of_not R c hwSn
        have ha_le_dr : G.walkMinIdx R wStart ≤ G.walkDist R wStart := by
          obtain ⟨q, hq⟩ :=
            (hconn wStart (R.getVert (G.walkMinIdx R wStart))).exists_walk_length_eq_dist
          rw [dist_walkMinIdx] at hq
          have htot := hRdist wStart hwS v hv (q.append (R.drop (G.walkMinIdx R wStart)))
          simp only [Walk.length_append, Walk.drop_length, hq] at htot
          have ha_le := walkMinIdx_le R wStart
          omega
        have htri := dist_m_vertex_ge_of_not_mem_ball R hconn hRdist hu hv hm1 hm2
          hw_notB (walkMinIdx_le R wStart) (dist_walkMinIdx R wStart)
        omega
    exact le_trans (walkIntervalMin_le_of_mem R c hST hw_mem_C) hcoord_w

private lemma offWalkBall_rightInterval_ge {u v : V} (R : G.Walk u v) (hconn : G.Connected)
    (hRdist : ∀ x ∈ S, ∀ y ∈ T, ∀ p : G.Walk x y, R.length ≤ p.length)
    (hu : u ∈ S) (hv : v ∈ T) (hST : Disjoint S T) {c ℓ : ℕ} (hℓ : 2 * c + 5 ≤ ℓ)
    {m : ℤ} (hm1 : 1 ≤ m) (hm2 : m ≤ (R.length : ℤ) + 1)
    (hhn : m + 8 * (ℓ : ℤ) ≤ (R.length : ℤ) + 2)
    {C : (G.induce {x : V | G.walkDist R x ≤ c}ᶜ).ConnectedComponent}
    {a₁ wEnd : V} (ha₁_out : a₁ ∉ {x : V | G.walkDist R x ≤ c})
    (ha₁_comp : (⟨a₁, ha₁_out⟩ : ↥({x : V | G.walkDist R x ≤ c}ᶜ)) ∈ C.supp)
    (hadj : G.Adj a₁ wEnd)
    (hwEnd : wEnd ∈ {w : V | w ∈ {x : V | G.walkDist R x ≤ c} \
      G.metricBall (G.walkVertex R m) (8 * ℓ + c + 2) ∧ m ≤ G.walkRightCoord R T c w} ∪ T)
    (hw_notB : wEnd ∉ G.metricBall (G.walkVertex R m) (8 * ℓ + c + 2))
    (hw_n1 : wEnd ∉ {w : V | w ∈ {x : V | G.walkDist R x ≤ c} \
      G.metricBall (G.walkVertex R m) (8 * ℓ + c + 2) ∧ G.walkLeftCoord R S c w ≤ m} ∪ S)
    (hb_W2 : ∀ w ∈ {w : V | w ∈ {x : V | G.walkDist R x ≤ c} \
      G.metricBall (G.walkVertex R m) (8 * ℓ + c + 2) ∧ m ≤ G.walkRightCoord R T c w},
      m + 8 * (ℓ : ℤ) + 3 ≤ G.walkRightCoord R T c w) :
    m + 8 * (ℓ : ℤ) ≤ G.walkIntervalMax R T c (Subtype.val '' C.supp) := by
  let Wset : Set V := {x : V | G.walkDist R x ≤ c}
  let B := G.metricBall (G.walkVertex R m) (8 * ℓ + c + 2)
  let Cverts : Set V := Subtype.val '' C.supp
  by_cases hwW : wEnd ∈ Wset
  · have hwW₂ : wEnd ∈ {w : V | w ∈ Wset \ B ∧ m ≤ G.walkRightCoord R T c w} := by
      refine ⟨⟨hwW, hw_notB⟩, ?_⟩
      by_contra hlt; push Not at hlt
      have hle := (walkLeftCoord_bounds R c hST wEnd).2.1
      exact hw_n1 (Or.inl ⟨⟨hwW, hw_notB⟩, by omega⟩)
    obtain ⟨hdwEnd, hda₁⟩ := offWalkSurface_adj R hconn hwW ha₁_out hadj.symm
    have hwTn : ¬ (wEnd ∈ T ∧ c + 4 ≤ G.walkDist R wEnd) := fun ⟨_, hd⟩ ↦ by omega
    have ha₁T : ¬ (a₁ ∈ T ∧ c + 4 ≤ G.walkDist R a₁) := fun ⟨_, hd⟩ ↦ by omega
    have hbIdx_ge_a1 : G.walkMaxIdx R wEnd ≤ G.walkMaxIdx R a₁ := by
      apply le_walkMaxIdx_of_eq R (walkMaxIdx_le R wEnd)
      have htri : G.dist a₁ (R.getVert (G.walkMaxIdx R wEnd)) ≤
          G.dist a₁ wEnd + G.dist wEnd (R.getVert (G.walkMaxIdx R wEnd)) :=
        hconn.dist_triangle
      have hadj_a1w : G.dist a₁ wEnd = 1 := dist_eq_one_iff_adj.mpr hadj
      rw [hadj_a1w, dist_walkMaxIdx, hdwEnd] at htri
      have hge := walkDist_le_dist R a₁ (walkMaxIdx_le R wEnd)
      omega
    have hcoord_w := walkRightCoord_eq_succ_of_not R c hwTn
    have hcoord_a1 := walkRightCoord_eq_succ_of_not R c ha₁T
    have hbw := hb_W2 wEnd hwW₂
    have ha1_mem : a₁ ∈ Cverts := ⟨⟨a₁, ha₁_out⟩, ha₁_comp, rfl⟩
    have hstep : G.walkRightCoord R T c wEnd ≤ G.walkRightCoord R T c a₁ := by omega
    exact le_trans (by omega : m + 8 * (ℓ : ℤ) ≤ G.walkRightCoord R T c wEnd)
      (le_trans hstep (le_walkIntervalMax_of_mem R c hST ha1_mem))
  · have hwT : wEnd ∈ T := hwEnd.elim (fun hwW₂ ↦ False.elim (hwW hwW₂.1.1)) id
    have hw_mem_C : wEnd ∈ Cverts := by
      have hadj_C : (G.induce Wsetᶜ).Adj ⟨a₁, ha₁_out⟩ ⟨wEnd, hwW⟩ := hadj
      exact ⟨⟨wEnd, hwW⟩, ConnectedComponent.mem_supp_of_adj_mem_supp C ha₁_comp hadj_C, rfl⟩
    have hcoord_w : m + 8 * (ℓ : ℤ) ≤ G.walkRightCoord R T c wEnd := by
      by_cases hdc : c + 4 ≤ G.walkDist R wEnd
      · have : G.walkRightCoord R T c wEnd = (R.length : ℤ) + 2 := by
          classical simp [walkRightCoord, hwT, hdc]
        omega
      · push Not at hdc
        have hwTn : ¬ (wEnd ∈ T ∧ c + 4 ≤ G.walkDist R wEnd) := fun ⟨_, hd⟩ ↦ by omega
        have hcoord := walkRightCoord_eq_succ_of_not R c hwTn
        have hsub_le_dr : R.length - G.walkMaxIdx R wEnd ≤ G.walkDist R wEnd := by
          obtain ⟨q, hq⟩ :=
            (hconn wEnd (R.getVert (G.walkMaxIdx R wEnd))).exists_walk_length_eq_dist
          rw [dist_walkMaxIdx] at hq
          have htot := hRdist u hu wEnd hwT ((R.take (G.walkMaxIdx R wEnd)).append q.reverse)
          have htk : (R.take (G.walkMaxIdx R wEnd)).length = G.walkMaxIdx R wEnd := by
            rw [Walk.take_length]; exact Nat.min_eq_left (walkMaxIdx_le R wEnd)
          simp only [Walk.length_append, Walk.length_reverse, htk, hq] at htot
          have hb_le := walkMaxIdx_le R wEnd
          omega
        have htri := dist_m_vertex_ge_of_not_mem_ball R hconn hRdist hu hv hm1 hm2
          hw_notB (walkMaxIdx_le R wEnd) (dist_walkMaxIdx R wEnd)
        omega
    exact le_trans hcoord_w (le_walkIntervalMax_of_mem R c hST hw_mem_C)

/-- In a connected graph `G` with shortest `S`–`T` walk `R` (`16 * ℓ ≤ R.length + 2`), if no single
closed ball of radius `8 * ℓ + c + 2` separates `S` from `T`, then the interval family
`{(a(C), b(C))}` indexed by connected components `C` of `G - {x | G.walkDist R x ≤ c}` is
`(16 * ℓ)`-powerful in `(0, R.length + 2)`. -/
theorem offWalkBall_isPowerfulIntervalSet {u v : V} (R : G.Walk u v) (hconn : G.Connected)
    (hRdist : ∀ x ∈ S, ∀ y ∈ T, ∀ p : G.Walk x y, R.length ≤ p.length)
    (hu : u ∈ S) (hv : v ∈ T) {c ℓ : ℕ} (hc : 7 ≤ c) (hℓ : 2 * c + 5 ≤ ℓ)
    (hL : 16 * ℓ ≤ R.length + 2)
    (hnoSep : ∀ x : V, ¬ G.IsCoarseSeparator S T (8 * ℓ + c + 2) {x}) :
    let Wset : Set V := {x : V | G.walkDist R x ≤ c}
    let ℋ₀ := (fun C : (G.induce Wsetᶜ).ConnectedComponent ↦
      (G.walkIntervalMin R S c (Subtype.val '' C.supp),
        G.walkIntervalMax R T c (Subtype.val '' C.supp))) '' Set.univ
    ℋ₀.IsPowerfulIntervalSet (16 * (ℓ : ℤ)) ((R.length : ℤ) + 2) := by
  have hST : Disjoint S T := Set.disjoint_left.mpr fun x hxS hxT ↦ by
    have h0 := hRdist x hxS x hxT Walk.nil
    simp only [Walk.length_nil] at h0; omega
  intro Wset ℋ₀
  refine ⟨by omega, by omega, ?_, fun h hh0 hhn ↦ ?_⟩
  · rintro _ ⟨C, _, rfl⟩
    exact walkIntervalMin_le_walkIntervalMax R c hST (C.nonempty_supp.image Subtype.val)
  · classical
    let m : ℤ := h + 8 * (ℓ : ℤ)
    have hm_idx1 : 1 ≤ m := by omega
    have hm_idx2 : m ≤ (R.length : ℤ) + 1 := by omega
    let rm := G.walkVertex R m
    let B := G.metricBall rm (8 * ℓ + c + 2)
    let W₁ := {w : V | w ∈ Wset \ B ∧ G.walkLeftCoord R S c w ≤ m}
    let W₂ := {w : V | w ∈ Wset \ B ∧ m ≤ G.walkRightCoord R T c w}
    have ha_W1 : ∀ w ∈ W₁, G.walkLeftCoord R S c w ≤ m - 8 * (ℓ : ℤ) - 3 := by
      intro w ⟨⟨hwW, hwB⟩, hw_le⟩
      have hdw : G.walkDist R w ≤ c := hwW
      have hwS : ¬ (w ∈ S ∧ c + 4 ≤ G.walkDist R w) := fun ⟨_, hd⟩ ↦ by omega
      have hcoord := walkLeftCoord_eq_succ_of_not R c hwS
      have htri := dist_m_vertex_ge_of_not_mem_ball R hconn hRdist hu hv hm_idx1 hm_idx2
        hwB (walkMinIdx_le R w) (dist_walkMinIdx R w)
      omega
    have hb_W2 : ∀ w ∈ W₂, m + 8 * (ℓ : ℤ) + 3 ≤ G.walkRightCoord R T c w := by
      intro w ⟨⟨hwW, hwB⟩, hw_ge⟩
      have hdw : G.walkDist R w ≤ c := hwW
      have hwT : ¬ (w ∈ T ∧ c + 4 ≤ G.walkDist R w) := fun ⟨_, hd⟩ ↦ by omega
      have hcoord := walkRightCoord_eq_succ_of_not R c hwT
      have htri := dist_m_vertex_ge_of_not_mem_ball R hconn hRdist hu hv hm_idx1 hm_idx2
        hwB (walkMaxIdx_le R w) (dist_walkMaxIdx R w)
      omega
    have hsep12 : ∀ x ∈ W₁ ∪ S, ∀ y ∈ W₂ ∪ T, 2 ≤ G.dist x y :=
      offWalkBall_sep_two R hconn hRdist hu hv hc hℓ
        (fun _ hw ↦ hw.1.1) (fun _ hw ↦ hw.1.1) ha_W1 hb_W2 (by omega) (by omega)
    have hdisj12 : Disjoint (W₁ ∪ S) (W₂ ∪ T) := Set.disjoint_left.mpr fun x hx hy ↦ by
      have h2 := hsep12 x hx x hy; simp at h2
    have hnx := hnoSep rm
    rw [isCoarseSeparator_iff] at hnx
    push Not at hnx
    obtain ⟨s₁, hs₁, t₁, ht₁, P, _, hPfar⟩ := hnx
    have hP_avoidB : ∀ z ∈ P.support, z ∉ B := fun z hzP hzB ↦
      (hPfar rm rfl z hzP).not_ge hzB
    obtain ⟨a₁, b₁, q₁, hadj₁, q₁', hde₁, _, hb₁, hq₁⟩ :=
      exists_first_crossing (fun z ↦ z ∉ W₂ ∪ T) P
        (fun hbad ↦ Set.disjoint_left.mp hdisj12 (Or.inr hs₁) hbad)
        (not_not.mpr (Or.inr ht₁))
    have hb₁_mem : b₁ ∈ W₂ ∪ T := not_not.mp hb₁
    have hq₁_sub : q₁.support ⊆ P.support :=
      (Walk.isSubwalk_of_append_left hde₁).support_subset
    have ha₁_not1 : a₁ ∉ W₁ ∪ S := fun ha₁ ↦ by
      have h2 := hsep12 a₁ ha₁ b₁ hb₁_mem
      rw [dist_eq_one_iff_adj.mpr hadj₁] at h2; omega
    obtain ⟨c₁, d₁, r₁, hadj₂, r₁', hde₂, _, hd₁, hr₁⟩ :=
      exists_first_crossing (fun z ↦ z ∉ W₁ ∪ S) q₁.reverse ha₁_not1
        (not_not.mpr (Or.inr hs₁))
    have hwStart : d₁ ∈ W₁ ∪ S := not_not.mp hd₁
    have hwStart_P : d₁ ∈ P.support := by
      have h1 : d₁ ∈ q₁.reverse.support := (Walk.isSubwalk_of_append_right hde₂).support_subset
        (Walk.support_cons hadj₂ r₁' ▸ List.mem_cons_of_mem _ r₁'.start_mem_support)
      rw [Walk.support_reverse, List.mem_reverse] at h1
      exact hq₁_sub h1
    have hwEnd_P : b₁ ∈ P.support := (Walk.isSubwalk_of_append_right hde₁).support_subset
      (Walk.support_cons hadj₁ q₁' ▸ List.mem_cons_of_mem _ q₁'.start_mem_support)
    let mid : G.Walk c₁ a₁ := r₁.reverse
    have hmid_sup : mid.support ⊆ q₁.support := fun z hz ↦ by
      rw [Walk.support_reverse, List.mem_reverse] at hz
      have hz' : z ∈ q₁.reverse.support := (Walk.isSubwalk_of_append_left hde₂).support_subset hz
      rwa [Walk.support_reverse, List.mem_reverse] at hz'
    have hmid_out : ∀ z ∈ mid.support, z ∉ Wset := fun z hz hzW ↦ by
      have hzq : z ∈ q₁.support := hmid_sup hz
      have hznB : z ∉ B := hP_avoidB z (hq₁_sub hzq)
      have hzn1 : z ∉ W₁ ∪ S := by
        rw [Walk.support_reverse, List.mem_reverse] at hz; exact hr₁ z hz
      have hzn2 : z ∉ W₂ ∪ T := hq₁ z hzq
      have hca := walkLeftCoord_bounds R c hST z
      by_cases hzm : G.walkLeftCoord R S c z ≤ m
      · exact hzn1 (Or.inl ⟨⟨hzW, hznB⟩, hzm⟩)
      · exact hzn2 (Or.inl ⟨⟨hzW, hznB⟩, by omega⟩)
    let C : (G.induce Wsetᶜ).ConnectedComponent :=
      (G.induce Wsetᶜ).connectedComponentMk ⟨c₁, hmid_out c₁ mid.start_mem_support⟩
    have hc₁_comp : (⟨c₁, hmid_out c₁ mid.start_mem_support⟩ : ↥(Wsetᶜ)) ∈ C.supp := rfl
    have ha₁_comp : (⟨a₁, hmid_out a₁ mid.end_mem_support⟩ : ↥(Wsetᶜ)) ∈ C.supp := by
      rw [ConnectedComponent.mem_supp_iff]
      exact ConnectedComponent.sound (Walk.reachable (mid.induce Wsetᶜ hmid_out)).symm
    have ha_C := offWalkBall_leftInterval_le R hconn hRdist hu hv hST hℓ hm_idx1 hm_idx2
      (by omega) (hmid_out c₁ mid.start_mem_support) hc₁_comp hadj₂ hwStart (hP_avoidB d₁ hwStart_P)
      (fun h2 ↦ Set.disjoint_left.mp hdisj12 hwStart h2) ha_W1
    have hb_C := offWalkBall_rightInterval_ge R hconn hRdist hu hv hST hℓ hm_idx1 hm_idx2
      (by omega) (hmid_out a₁ mid.end_mem_support) ha₁_comp hadj₁ hb₁_mem (hP_avoidB b₁ hwEnd_P)
      (fun h1 ↦ Set.disjoint_left.mp hdisj12 h1 hb₁_mem) hb_W2
    refine ⟨(G.walkIntervalMin R S c (Subtype.val '' C.supp),
      G.walkIntervalMax R T c (Subtype.val '' C.supp)), ⟨C, Set.mem_univ _, rfl⟩, ?_⟩
    rw [Set.intervalCaptures_mk]
    exact ⟨by omega, by omega, by omega⟩

end WalkDistProjection

end SimpleGraph
