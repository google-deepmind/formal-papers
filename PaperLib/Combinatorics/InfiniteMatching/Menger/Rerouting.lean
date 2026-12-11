/-
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Modifications copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from Ali Uyar (aliuyar1234), lefttosolve2/open-math-agents, PR 88555,
with contributions by yuka30240 (compactness), dk8827 (waves and concatenation)
and AttaQ (source trimming). See README.md for the pinned sources and license notices.
Changes include generalization to arbitrary universes, modularization and the Lean 4.36 port.
Authors: Chunqing Liu, Chuyu Liu (adaptation)
-/
module

public import PaperLib.Combinatorics.InfiniteMatching.Menger.Stability
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Choose

/-!
# Rerouting paths through deleted intervals

The two sheets of a lifted walk distinguish successive pieces at a cut. The
projection recovers the original vertices. A run of single-source switches
splits into blocks with controlled intersections.

## Main definitions

* `RunBlocks`
* `sheet`

## Main results

* `exists_initial_blueprint`
* `nonempty_runBlocks`

## References

* R. Aharoni and E. Berger, *Menger's theorem for infinite graphs*,
  Invent. Math. 176 (2009), no. 1, 1–62. DOI 10.1007/s00222-008-0157-3.
  For the undirected conclusion see `PaperLib.SimpleGraph.infiniteMenger`.
-/

universe z

public section

noncomputable section
open Function (Injective Surjective)
open Subtype (val val_injective)
open SimpleGraph

namespace PaperLib.Menger
variable {V : Type z} {G : SimpleGraph V} {A B : Set V}

namespace Web.CardinalInduction

namespace Diagram
open Set

/-- Retain selected edges and add marked edges and unmarked connections. -/
@[expose] def splice (D : Diagram V) (b : Set V) (keep add a : VertexRelation V) : Diagram V :=
  ⟨b, fun x => {y | (D.edge x y ∧ keep x y) ∨ add x y ∨ a x y},
    fun x => {y | (D.edge x y ∧ keep x y ∧ D.real x y) ∨ add x y}⟩

lemma realPart_splice_edge_iff {D : Diagram V} {verts keep add bridge real} {x y : V}
    (b : add ≤ real) :
    ((D.splice verts keep add bridge).realPart real).edge x y ↔
      ((D.realPart real).edge x y ∧ keep x y) ∨ add x y := by
  constructor
  · rintro ⟨_, ⟨old, k, mark⟩ | a, r⟩
    · exact Or.inl ⟨⟨old, mark, r⟩, k⟩
    · exact Or.inr a
  · rintro (⟨⟨e, m, r⟩, k⟩ | a)
    · exact ⟨Or.inl ⟨e, k⟩, Or.inl ⟨e, k, m⟩, r⟩
    · exact ⟨Or.inr (Or.inl a), Or.inr a, b _ _ a⟩

lemma splice_ambient {D : Diagram V} {verts keep add bridge real zcm}
    (d : ∀ {x y}, D.edge x y → (D.real x y → real x y) ∧ (¬D.real x y → zcm x y))
    (c : add ≤ real) (f : bridge ≤ zcm) {x y}
    (e : (D.splice verts keep add bridge).edge x y) :
    ((D.splice verts keep add bridge).real x y → real x y) ∧
      (¬(D.splice verts keep add bridge).real x y → zcm x y) := by
  refine ⟨fun h => ?_, fun no => ?_⟩
  · rcases h with ⟨edge, _, tag⟩ | a
    · exact (d edge).left tag
    · exact c _ _ a
  · rcases e with ⟨edge, k⟩ | a | b
    · exact (d edge).right (fun m => no (Or.inl ⟨edge, k, m⟩))
    · exact (no (Or.inr a)).elim
    · exact f _ _ b
end Diagram

namespace Warp
open Set
variable {Z Y : Warp G} {u : V} (r : ℕ → SingleSourceState Z Y u)

/-- A path index has a strictly larger upper bound at the next step. -/
@[expose] def Raised (j : ℕ) :=
  ∃ i, (r j).positionIndex i < (r (j + 1)).positionIndex i

open scoped Classical in
private lemma exists_cuts_at_raised_steps (n : ℕ) :
    ∃ m,
      ∃ b : Fin (m + 1) ↪o ℕ,
        b 0 = 0 ∧
          b (Fin.last m) = n ∧
            ∀ k, k ∈ Set.range b ↔ k = 0 ∨ k = n ∨ ∃ j < n, k = j + 1 ∧ Raised r j := by
  let cuts := (Finset.range (n + 1)).filter fun k => k = 0 ∨ k = n ∨ Raised r (k - 1)
  have zero : 0 ∈ cuts := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Or.inl rfl⟩
  have c : n ∈ cuts :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Or.inr (Or.inl rfl)⟩
  have f := Finset.card_pos.mpr ⟨0, zero⟩
  let m := cuts.card - 1
  have size : cuts.card = m + 1 := by
    dsimp [m]
    omega
  let b := cuts.orderEmbOfFin size
  have a (k : ℕ) : k ∈ Set.range b ↔ k ∈ cuts := by
    constructor
    · rintro ⟨i, rfl⟩
      exact (cuts.orderIsoOfFin size i).property
    · intro h
      exact ⟨_, congrArg val ((cuts.orderIsoOfFin size).apply_symm_apply ⟨k, h⟩)⟩
  have ⟨i, eq⟩ := (a 0).mpr zero
  have lo := Nat.eq_zero_of_le_zero ((b.monotone (Fin.zero_le i)).trans_eq eq)
  have ⟨j, eq⟩ := (a n).mpr c
  have d := Finset.mem_range.mp (Finset.mem_filter.mp ((a _).mp ⟨Fin.last m, rfl⟩)).left
  have hi := le_antisymm (by omega) (eq.ge.trans (b.monotone (Fin.le_last j)))
  refine ⟨m, b, lo, hi, fun k => (a k).trans ?_⟩
  rw [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨h, z | e | jump⟩
    · exact Or.inl z
    · exact Or.inr (Or.inl e)
    · by_cases e : k = 0
      · exact Or.inl e
      exact Or.inr (Or.inr ⟨k - 1, by omega, by omega, jump⟩)
  · rintro (rfl | rfl | ⟨j, hj, rfl, jump⟩)
    · exact ⟨by omega, Or.inl rfl⟩
    · exact ⟨by omega, Or.inr (Or.inl rfl)⟩
    · exact ⟨by omega, Or.inr (Or.inr (by simpa using jump))⟩

private lemma edge_of_not_raised {j} (step : (r j).Step (r (j + 1))) (a : ¬Raised r j) :
    Z.edge (r j).current (r (j + 1)).current := by
  obtain ⟨w, e, _, ⟨Aa, _, _⟩ | ⟨i, _, _, lt, _, eq, _⟩⟩ := step
  · exact Aa.symm ▸ e
  · exact (a ⟨i, eq ▸ lt⟩).elim

private lemma exists_forward_block_walk {a b : ℕ} (lt : a < b)
    (steps : ∀ j, a ≤ j → j < b → (r j).Step (r (j + 1)))
    (f : ∀ j, a ≤ j → j + 1 < b → ¬Raised r j) {w : V}
    (last : Z.edge (r (b - 1)).current w) :
    ∃ p : SimpleGraph.Walk G (r a).current w,
      SimpleGraph.Walk.support p =
          List.ofFn
            (fun j : Fin (b - a + 1) => if j.val < b - a then (r (a + j.val)).current else w) ∧
        ∃ i,
          List.IsInfix (SimpleGraph.Walk.support p) (SimpleGraph.Walk.support (Z.walk i)) := by
  let v (j : ℕ) := if j < b - a then (r (a + j)).current else w
  have chain (j) (e : j < b - a) : Z.edge (v j) (v (j + 1)) := by
    by_cases before : j + 1 < b - a
    · grind [edge_of_not_raised]
    · grind
  have ⟨p, c, d⟩ := AlternatingPath.exists_walk_of_edge_chain v (by omega) chain
  have sx : v 0 = (r a).current := by simp [v, Nat.sub_pos_of_lt lt]
  have AF : v (b - a) = w := by simp [v]
  exact
    ⟨p.copy sx AF, (SimpleGraph.Walk.support_copy ..).trans c, by
      simpa only [SimpleGraph.Walk.support_copy] using d⟩

private lemma exists_reverse_block_walk {j} (s : (r j).Step (r (j + 1))) (d : Raised r j) {w}
    (g : Z.edge (r j).current w) :
    ∃ i,
      (r j).positionIndex i < (r (j + 1)).positionIndex i ∧
        ∃ p : SimpleGraph.Walk G (r (j + 1)).current w,
          SimpleGraph.Walk.support p =
              List.ofFn
                (fun k : Fin ((r (j + 1)).positionIndex i - (r j).positionIndex i + 1) =>
                  (Y.walk i).getVert ((r j).positionIndex i + k.val)) ∧
            List.IsInfix (SimpleGraph.Walk.support p)
              (SimpleGraph.Walk.support (Y.walk i)) := by
  -- A raised step must move a held position, so the ordinary step is impossible.
  obtain ⟨v, e, _, ⟨_, eq, _⟩ | ⟨i, k, atV, lt, Aa, eq, _⟩⟩ := s
  · have ⟨i, hi⟩ := d
    exact (lt_irrefl _ (eq ▸ hi)).elim
  · rw [(edge_right_unique e g)] at atV
    obtain ⟨valid, _⟩ := List.getElem?_eq_some_iff.mp atV
    rw [SimpleGraph.Walk.length_support] at valid
    -- Read the intervening segment of the second walk from the old position onward.
    let a := (r j).positionIndex i
    let f (t : ℕ) := (Y.walk i).getVert (a + t)
    have ⟨p, b, _, _⟩ :=
      AlternatingPath.exists_walk_of_edge_chain f (by omega)
        (fun (t) (h : t < k - a) => edge_iff_getVert.mpr ⟨i, a + t, by omega, rfl, rfl⟩)
    refine
      ⟨i, eq ▸ lt,
        p.copy
          (by
            rw [Aa]
            exact
              Option.some.inj
                (((Y.walk i).getVert_eq_support_getElem? (by omega)).trans
                  (by simpa only [a, Nat.add_zero, vertexAt] using (r j).position i)))
          (by
            -- The final offset restores the new held index k.
            change (Y.walk i).getVert (a + (k - a)) = w
            rw [Nat.add_sub_of_le lt.le]
            exact
              Option.some.inj
                (((Y.walk i).getVert_eq_support_getElem? (by omega)).trans atV)),
        ?_, ?_⟩
    · rw [SimpleGraph.Walk.support_copy, b]
      subst k
      rfl
    · rw [SimpleGraph.Walk.support_copy, b]
      apply List.infix_iff_getElem?.mpr
      refine
        ⟨a, by
          simp
          omega, ?_⟩
      intro n m
      have bound : n < k - a + 1 := by simpa using m
      simpa only [List.getElem_ofFn, Nat.add_comm n a] using
        ((Y.walk i).getVert_eq_support_getElem? (by omega)).symm

/-- A forward segment ends the run or meets a segment of a path traversed in reverse. -/
abbrev HasBlock (n a c : ℕ) (w : V) : Prop :=
  ∃ p : SimpleGraph.Walk G (r a).current w,
    (∃ z, List.IsInfix (SimpleGraph.Walk.support p) (SimpleGraph.Walk.support (Z.walk z))) ∧
      (SimpleGraph.Walk.support p) =
          List.ofFn
            (fun k : Fin (c - a + 1) => if k.val < c - a then (r (a + k.val)).current else w) ∧
        ((c = n ∧ w = (r c).current) ∨
          (c < n ∧
            ∃ i,
              (r (c - 1)).positionIndex i < (r c).positionIndex i ∧
                ∃ q : SimpleGraph.Walk G (r c).current w,
                  List.IsInfix (SimpleGraph.Walk.support q)
                      (SimpleGraph.Walk.support (Y.walk i)) ∧
                    (SimpleGraph.Walk.support q) =
                      List.ofFn
                        (fun k :
                            Fin ((r c).positionIndex i - (r (c - 1)).positionIndex i + 1) =>
                          (Y.walk i).getVert ((r (c - 1)).positionIndex i + k.val))))

private lemma exists_certified_blocks {n : ℕ} (steps : Warp.RoutingState.Run r n)
    (B : (r n).current ∉ Y.vertices) :
    ∃ m,
      ∃ b : Fin (m + 1) ↪o ℕ,
        b 0 = 0 ∧
          b (Fin.last m) = n ∧
            (∀ k, k ∈ Set.range b ↔ k = 0 ∨ k = n ∨ ∃ j < n, k = j + 1 ∧ Raised r j) ∧
              ∀ t : Fin m,
                let a := b t.castSucc;
                let c := b t.succ
                (∀ j, a ≤ j → j + 1 < c → ¬Raised r j) ∧
                  ∃ w, Z.edge (r (c - 1)).current w ∧ HasBlock r n a c w := by
  -- Cut just after each raised step so the interior of a block moves forward.
  have ⟨m, b, lo, hi, cuts⟩ := exists_cuts_at_raised_steps r n
  refine ⟨m, b, lo, hi, cuts, ?_⟩
  intro t
  dsimp only
  let a := b t.castSucc
  let c := b t.succ
  have G : a < c := b.strictMono Fin.castSucc_lt_succ
  have D : c ≤ n := (b.monotone (Fin.le_last _)).trans_eq hi
  -- An interior rise would give a cut strictly between consecutive cuts.
  have d (j) (H : a ≤ j) (F : j + 1 < c) : ¬Raised r j := by
    intro h
    have ⟨v, eq⟩ := (cuts (j + 1)).mpr (Or.inr (Or.inr ⟨j, by omega, rfl, h⟩))
    have l : t.castSucc < v := b.lt_iff_lt.mp (eq ▸ (by omega : a < j + 1))
    have k := b.lt_iff_lt.mp (eq ▸ F)
    grind (splits := 3)
  have C := steps (c - 1) (by omega)
  have ⟨w, e, _⟩ := steps (c - 1) (by omega)
  have ⟨p, x, A⟩ :=
    exists_forward_block_walk r G (fun j _ hj => steps j (hj.trans_le D)) d e
  refine ⟨d, w, e, p, A, x, ?_⟩
  have pred : c - 1 + 1 = c := by omega
  -- Only the last block can finish without a reverse segment.
  by_cases g : c = n
  · left
    refine ⟨g, ?_⟩
    obtain ⟨v, f, _, ⟨Aa, _, _⟩ | ⟨i, _, _, _, Aa, _, _⟩⟩ := C
    · grind
    · rw [pred, g] at Aa
      exact (B ⟨i, Aa ▸ List.mem_of_getElem? ((r (n - 1)).position i)⟩).elim
  · right
    have u :=
      exists_reverse_block_walk r C
        (by
          rcases (cuts c).mp ⟨_, rfl⟩ with z | h | ⟨j, _, eq, raised⟩
          · omega
          · contradiction
          · simpa [eq] using raised)
        e
    rw [pred] at u
    have ⟨i, lt, q, s, inf⟩ := u
    exact ⟨lt_of_le_of_ne D g, i, lt, q, inf, s⟩
end Warp

namespace Warp
open Set
variable {Z Y : Warp G} {u : V} {r : ℕ → SingleSourceState Z Y u} {n : ℕ}

/-- List the current vertices over a half-open interval followed by the given vertex. -/
@[expose] def blockVertices (r : ℕ → SingleSourceState Z Y u) (a b : ℕ) (w : V) :=
  List.ofFn (fun k : Fin (b - a + 1) => if k.val < b - a then (r (a + k.val)).current else w)

lemma mem_blockVertices {a b : ℕ} {w x : V} (h : x ∈ blockVertices r a b w) :
    (∃ k, a ≤ k ∧ k < b ∧ (r k).current = x) ∨ w = x := by
  have ⟨k, eq⟩ := List.mem_ofFn.mp h
  by_cases before : k.val < b - a
  · grind
  · grind

lemma SingleSourceState.forward_overlap (steps : Warp.RoutingState.Run r n)
    (sx : u ∈ Set.range Z.start) (g : Set.range Y.start ⊆ Set.range Z.start) {a b c d : ℕ}
    (q : a < b) (p : b ≤ c) (o : c < d) (m : d ≤ n) {v w x : V}
    (left : Z.edge (r (b - 1)).current v) (right : Z.edge (r (d - 1)).current w)
    (l : ∀ j, c ≤ j → j + 1 < d → ¬Raised r j) (h : x ∈ blockVertices r a b v)
    (k : x ∈ blockVertices r c d w) : x = v ∧ x = (r c).current := by
  rcases mem_blockVertices h with ⟨i, _, ib, ei⟩ | lv <;>
    rcases mem_blockVertices k with ⟨j, cj, jd, ej⟩ | rw'
  · exact (current_ne_of_lt steps (by omega) (by omega) (ei.trans ej.symm)).elim
  · subst x
    have ⟨_, _, used, _⟩ := steps i (by omega)
    exact
      ((r (d - 1)).successor_notMem_current_held_used (Set.singleton_subset_iff.mpr sx) g
          right
          (Or.inr
            (Or.inr
              (rw'.symm ▸
                RoutingState.used_subset_of_run steps (by omega) (by omega)
                  (used ▸ Set.mem_insert ..))))).elim
  · refine ⟨lv.symm, ?_⟩
    by_cases eq : j = c
    · exact eq ▸ ej.symm
    · have f :=
        edge_of_not_raised r (steps (j - 1) (by omega)) (l (j - 1) (by omega) (by omega))
      rw [show j - 1 + 1 = j by omega, ej, ← lv] at f
      exact (current_ne_of_lt steps (by omega) (by omega) (edge_left_unique left f)).elim
  · exact
      (current_ne_of_lt steps (by omega) (by omega)
          (edge_left_unique left (rw'.trans lv.symm ▸ right))).elim

lemma SingleSourceState.forward_interior (steps : Warp.RoutingState.Run r n)
    (sx : u ∈ Set.range Z.start) (m : Set.range Y.start ⊆ Set.range Z.start)
    (zero : ∀ i, (r 0).positionIndex i = 0) {a j} (t : a ≤ j) (live : j < n)
    (c : ∀ s, a ≤ s → s ≤ j → ¬Raised r s) {i k} (f : Y.vertexAt i k (r (j + 1)).current) :
    ∃ l < a,
      (r l).positionIndex i < k ∧
        k < (r (l + 1)).positionIndex i ∧
          ∀ b < n, (r b).positionIndex i ≤ k → k ≤ (r (b + 1)).positionIndex i → b = l := by
  obtain ⟨w, e, _, ⟨Aa, _, pass⟩ | ⟨s, _, _, lt, _, eq, _⟩⟩ := steps j live
  · rw [Aa] at f
    have ⟨l, o, lo, hi⟩ :=
      exists_step_straddling_position sx m (fun s hs => steps s (hs.trans live)) zero e f
        (pass i k f).le
    refine ⟨l, lt_of_not_ge fun al => c l al o.le ⟨i, lo.trans hi⟩, lo, hi, ?_⟩
    intro b q h g
    rcases lt_trichotomy b l with lt | eq | gt
    · exact
        (lo.not_ge (g.trans (positionIndex_le_of_run steps lt (o.trans live).le i))).elim
    · exact eq
    · exact (hi.not_ge ((positionIndex_le_of_run steps gt q.le i).trans h)).elim
  · exact (c j t le_rfl ⟨s, eq ▸ lt⟩).elim

lemma SingleSourceState.forward_end_meeting (steps : Warp.RoutingState.Run r n)
    {i : Y.Index} {j b k} (d : j < n) (e : b < n) (c : (r j).positionIndex i < k)
    (a : (r (j + 1)).positionIndex i = k) (left : (r b).positionIndex i ≤ k)
    (right : k ≤ (r (b + 1)).positionIndex i) :
    b = j ∨ (j < b ∧ k = (r b).positionIndex i) := by
  rcases lt_trichotomy b j with lt | eq | gt
  · exact (c.not_ge (right.trans (positionIndex_le_of_run steps lt d.le i))).elim
  · exact Or.inl eq
  · exact Or.inr ⟨gt, le_antisymm (a ▸ positionIndex_le_of_run steps gt e.le i) left⟩

lemma SingleSourceState.forward_start_meeting (steps : Warp.RoutingState.Run r n)
    {i : Y.Index} {j b k} (d : j < n) (e : b < n) (c : (r j).positionIndex i = k)
    (a : k < (r (j + 1)).positionIndex i) (left : (r b).positionIndex i ≤ k)
    (right : k ≤ (r (b + 1)).positionIndex i) :
    b = j ∨ (b < j ∧ k = (r (b + 1)).positionIndex i) := by
  rcases lt_trichotomy b j with lt | eq | gt
  · exact
      Or.inr ⟨lt, le_antisymm right ((positionIndex_le_of_run steps lt d.le i).trans_eq c)⟩
  · exact Or.inl eq
  · exact (a.not_ge ((positionIndex_le_of_run steps gt e.le i).trans left)).elim
end Warp

namespace AlternatingPath
open Set
variable {W Y : Warp G}

/-- Truncate a finite alternating trace at an admissible cut. -/
@[expose] def pathPrefix (Q : AlternatingPath W Y) {m : ℕ} (size : Q.size = some m) (k : ℕ)
    (bound : k ≤ m)
    (a : ∀ j, k = j + 1 → Q.backward j = false → Q.junction (j + 1) ∉ Y.vertices) :
    AlternatingPath W Y := by
  have live {j} (lt : ∀ s, some k = some s → j < s) : Q.liveAt j := by grind (splits := 4)
  exact
    { Q with
      size := some k
      ne_next := fun j h => Q.ne_next j (live h)
      alternates := fun j h => Q.alternates j (live h)
      forward_infix := fun j h => Q.forward_infix j (live h)
      reverse_infix := fun j h => Q.reverse_infix j (live h)
      first := fun h => Q.first (live h)
      last := fun j eq => a j (Option.some.inj eq)
      overlap := fun i j hi hj => Q.overlap i j (live hi) (live hj)
      cross := fun f r hf hr => Q.cross f r (live hf) (live hr) }

lemma safe_prefix_of_reverse_cuts (Q : AlternatingPath W Y) {m : ℕ} (size : Q.size = some m)
    (c : Nonempty Q.SafeIntervals)
    (cuts :
      ∀ j (lt : j < m) (back : Q.backward j = true),
        Nonempty
          (Q.pathPrefix size _ lt
              (fun i eq h => by
                obtain rfl := Nat.succ.inj eq
                simp [back] at h)).SafeIntervals) :
    Q.frequentSafePrefixes m := by
  intro j f
  by_cases b : m ≤ j + 2
  · exact ⟨Q, m, f, b, le_rfl, size, fun _ _ => ⟨rfl, rfl⟩, c⟩
  have a (i : ℕ) (hi : i < m) (lo : j ≤ i) (d : i ≤ j + 1) (back : Q.backward i = true) :
    ∃ (R : AlternatingPath W Y) (k : ℕ),
      j < k ∧
        k ≤ j + 2 ∧
          k ≤ m ∧ R.size = some k ∧ R.agreesOnPrefix Q k ∧ Nonempty R.SafeIntervals := by
    exact
      ⟨(Q.pathPrefix size _ hi
          (fun j eq h => by
            obtain rfl := Nat.succ.inj eq
            simp [back] at h)),
        i + 1, by omega, by omega, hi, rfl, fun _ _ => ⟨rfl, rfl⟩, cuts i hi back⟩
  cases h : Q.backward j with
  | true => exact a j f le_rfl (Nat.le_succ _) h
  |
    false =>
    have alt :=
      Q.alternates j
        (fun k eq => by
          obtain rfl := Option.some.inj (size.symm.trans eq)
          omega)
    exact
      a _ (by omega) (Nat.le_succ _) le_rfl (by cases e : Q.backward (j + 1) <;> simp_all)
end AlternatingPath

namespace Warp
open Set
variable {W Y : Warp G} {X : Set V}

private lemma Hole.getVert_drop_lo (r : W.Hole X) :
    ((W.walk r.index).drop r.lo).getVert (r.hi - r.lo) = (W.walk r.index).getVert r.hi := by
  rw [SimpleGraph.Walk.drop_getVert, Nat.add_sub_of_le r.order]

open scoped Classical in
lemma splitAtHoles_finish (r : W.Hole X) :
    (W.splitAtHoles X).finish r = ((W.walk r.index).getVert r.hi, false) := by
  -- Evaluate the tag at the original walk's right endpoint.
  change r.tag _ = _
  rw [r.getVert_drop_lo]
  apply Prod.ext
  · rfl
  -- A true tag would force the hole to be a single vertex inside the set.
  change decide (_ ∧ _) = false
  apply decide_eq_false
  rintro ⟨hit, eq⟩
  have a {k} (d : k ≤ (W.walk r.index).length) :=
    ((W.walk r.index).getVert_eq_support_getElem? d).symm
  have c := (W.vertexAt_unique (a r.bound) (eq ▸ a (r.order.trans r.bound))).right
  have ⟨k, lo, hi, b⟩ := r.outside
  exact b ((show r.hi = k by omega) ▸ hit)

open scoped Classical in
lemma splitAtHoles_start_outside {s : V × Bool} (h : s ∈ Set.range (W.splitAtHoles X).start)
    (a : s.fst ∉ X) : s.fst ∈ Set.range W.start ∧ s.snd = false := by
  obtain ⟨r, rfl⟩ := h
  -- Project the tagged start to the left endpoint of its hole.
  change (W.walk r.index).getVert r.lo ∉ X at a
  exact
    ⟨⟨r.index, by
        change _ = (W.walk r.index).getVert r.lo
        simp [r.left.resolve_right a]⟩,
      decide_eq_false (fun h => a h.left)⟩

lemma splitAtHoles_finish_outside {s : V × Bool}
    (h : s ∈ Set.range (W.splitAtHoles X).finish) (a : s.fst ∉ X) :
    s.fst ∈ Set.range W.finish := by
  obtain ⟨r, rfl⟩ := h
  rw [splitAtHoles_finish (W := W) (X := X) r] at a ⊢
  exact ⟨r.index, by simp [r.right.resolve_right a]⟩

open scoped Classical in
private lemma mem_splitAtHoles_starts {x : V} (s : x ∈ Set.range W.start) (b : x ∉ X) :
    (x, false) ∈ Set.range (W.splitAtHoles X).start := by
  obtain ⟨i, rfl⟩ := s
  have a : ∃ r : W.Hole X, r.index = i ∧ r.lo = 0 := by
    by_cases c : (W.walk i).length = 0
    · have ⟨r, eq, lo, _⟩ := Hole.exists_of_length_eq_zero c b
      exact ⟨r, eq, lo⟩
    · have ⟨r, eq, lo, _⟩ :=
        Hole.exists_of_edge_outside (k := 0) (Nat.pos_of_ne_zero c)
          (Or.inl (by simpa using b) : (W.walk i).getVert 0 ∉ X ∨ _)
      exact ⟨r, eq, Nat.eq_zero_of_le_zero lo⟩
  have ⟨r, eq, lo⟩ := a
  refine ⟨r, ?_⟩
  -- At index zero the original start is outside the set and has the false tag.
  change (_, decide (_ ∧ _)) = _
  simp [lo, eq, b]

/-- Lift each vertex to the copy carrying the false tag. -/
@[expose] def liftFalse (G : SimpleGraph V) : G →g G.comap (Prod.fst : V × Bool → V) :=
  ⟨fun x => (x, false), fun h => h⟩

/-- Lift all paths in the family to the copy carrying the false tag. -/
@[expose] def sheet (Y : Warp G) : Warp (G.comap (Prod.fst : V × Bool → V))
    where
  Index := Y.Index
  start i := (Y.start i, false)
  finish i := (Y.finish i, false)
  walk i := (Y.walk i).map (liftFalse G)
  isPath i := (Y.isPath i).map (fun _ _ e => congrArg Prod.fst e)
  disjoint := by
    intro i j ne
    apply Set.disjoint_left.mpr
    intro v h k
    -- Project a common vertex of the lifted walks to a common vertex downstairs.
    change v ∈ SimpleGraph.Walk.support ((Y.walk i).map _) at h
    change v ∈ SimpleGraph.Walk.support ((Y.walk j).map _) at k
    rw [SimpleGraph.Walk.support_map, List.mem_map] at h k
    obtain ⟨x, h, rfl⟩ := h
    obtain ⟨z, k, eq⟩ := k
    obtain rfl : z = x := congrArg Prod.fst eq
    exact Set.disjoint_left.mp (Y.disjoint ne) h k

lemma mem_support_sheet {x : V × Bool} {i : Y.Index}
    (h : x ∈ SimpleGraph.Walk.support (Y.sheet.walk i)) :
    x.fst ∈ SimpleGraph.Walk.support (Y.walk i) ∧ x.snd = false := by
  -- A sheet walk is the image of the original walk under the false-tag embedding.
  change x ∈ SimpleGraph.Walk.support ((Y.walk i).map _) at h
  rw [SimpleGraph.Walk.support_map, List.mem_map] at h
  obtain ⟨v, h, rfl⟩ := h
  exact ⟨h, rfl⟩

lemma splitAtHoles_compatible {T : Set V} (f : Set.range Y.start ⊆ A)
    (c : A \ X ⊆ Set.range W.start) (b : Set.range W.start ⊆ X ∪ A)
    (d : Set.range W.finish ⊆ X ∪ T)
    (first : ∀ i, ∀ x ∈ SimpleGraph.Walk.support (Y.walk i), x ∈ A → x = Y.start i)
    (last : ∀ i, ∀ x ∈ SimpleGraph.Walk.support (Y.walk i), x ∈ T → x = Y.finish i) :
    let Z := W.splitAtHoles X;
    let R := (Y.away X).sheet
    Set.range R.start ⊆ Set.range Z.start ∧
      Disjoint (Set.range Z.start \ Set.range R.start) R.vertices ∧
        Z.terminalCompatible R := by
  dsimp only
  constructor
  · rintro _ ⟨i, rfl⟩
    have a := i.property _ (Y.walk i.val).start_mem_support
    exact mem_splitAtHoles_starts (c ⟨f ⟨i.val, rfl⟩, a⟩) a
  constructor
  · apply Set.disjoint_left.mpr
    rintro x ⟨src, ne⟩ ⟨i, h⟩
    have ⟨mem, tag⟩ := mem_support_sheet h
    have a := i.property x.fst mem
    exact
      ne
        ⟨i,
          Prod.ext
            (first i.val _ mem ((b (splitAtHoles_start_outside src a).left).resolve_left a)).symm
            tag.symm⟩
  · rintro x fin ⟨i, h⟩
    have ⟨mem, tag⟩ := mem_support_sheet h
    have a := i.property x.fst mem
    exact
      ⟨i,
        Prod.ext
          (last i.val _ mem ((d (splitAtHoles_finish_outside fin a)).resolve_left a)).symm
          tag.symm⟩
end Warp

namespace Warp
open Set
variable (W : Warp G)

/-- The path family defines a directed diagram with every edge marked. -/
@[expose] def toDiagram : Diagram V :=
  ⟨W.vertices, fun x => {y | W.edge x y}, fun _ => Set.univ⟩

lemma toDiagram_isWarp : W.toDiagram.IsWarp := by
  refine ⟨?_, fun e f => edge_right_unique e f, fun e f => edge_left_unique e f, ?_⟩
  · intro x y e
    have ⟨i, h, k⟩ := W.sharePath_of_edge e
    exact ⟨⟨i, h⟩, ⟨i, k⟩⟩
  · apply wellFounded_iff_isEmpty_descending_chain.mpr
    exact ⟨fun ⟨p, h⟩ => no_infinite_reverse_edge_chain W p h⟩

lemma toDiagram_sources : W.toDiagram.sources = Set.range W.start := by
  ext x
  rw [mem_range_start_iff]
  -- Read the source condition as the absence of incoming edges.
  change (_ ∧ ∀ y, ¬W.edge y x) ↔ (_ ∧ ¬∃ y, W.edge y x)
  simp only [not_exists, toDiagram]

lemma toDiagram_terminals : W.toDiagram.terminals = Set.range W.finish := by
  ext x
  rw [mem_range_finish_iff]
  -- Read the terminal condition as the absence of outgoing edges.
  change (_ ∧ ∀ y, ¬W.edge x y) ↔ (_ ∧ ¬∃ y, W.edge x y)
  simp only [not_exists, toDiagram]
end Warp

namespace Ladder
open Set Cardinal
variable {I : Type z} [LinearOrder I] {y : I → V} (L : Ladder G A B y)

/-- Collect the disjoint paths at a given stage of the ladder. -/
@[expose] def stagePaths (i : I) : Warp G :=
  ⟨L.ends i, L.start i, val, L.path i, L.simple i, L.disjoint i⟩

lemma exists_initial_blueprint [OrderBot I] (free : IsFree G A B) (S Z : Set V)
    (src : S ⊆ A) (inside : ∀ a ∈ S, L.track a ⊆ Z) (e n c : VertexRelation V)
    (d : (L.stagePaths ⊥).edge ≤ e) (b : Set V) (κ : Cardinal.{z}) (size : #S ≤ κ) :
    ∃ D : Diagram V,
      D.sources = S ∧
        D.terminals ⊆ L.ends ⊥ ∧
          (∀ x y, D.edge x y → D.real x y) ∧
            (∀ x ∈ B, ∀ y, ¬D.edge x y) ∧
              D.IsBlueprint L.trackDiagram e n c A B (L.ends ⊥) Z b G κ := by
  -- Take precisely the bottom-rung paths whose starts belong to the chosen set.
  let W := (L.stagePaths ⊥).subfamily {t | L.start ⊥ t ∈ S}
  have starts : W.toDiagram.sources = S := by
    rw [W.toDiagram_sources]
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact i.property
    · intro h
      have ⟨t, eq⟩ := L.sources_subset_range_start_bot free (src h)
      exact ⟨⟨t, show L.start ⊥ t ∈ S from eq.symm ▸ h⟩, eq⟩
  have CT : W.toDiagram.terminals ⊆ L.ends ⊥ := by
    rw [W.toDiagram_terminals]
    rintro _ ⟨i, rfl⟩
    exact i.val.property
  refine
    ⟨W.toDiagram, starts, CT, fun _ _ _ => trivial,
      (by
        rintro x hb y ⟨t, h⟩
        have de :=
          L.fst_mem_roof_sdiff_of_snd_mem_roof t.val
            (show ⟨(x, y), SimpleGraph.Walk.adj_of_infix_support h⟩ ∈ (L.path ⊥ t.val).darts
              from Walk.mem_darts_iff_fst_snd_infix_support.mpr h)
            (L.mem_roof_of_mem_path ⊥ t.val (h.subset (show y ∈ [x, y] by simp)))
        have ⟨b, m, top⟩ := de.left x hb .nil
        exact de.right (List.mem_singleton.mp m ▸ top)),
      W.toDiagram_isWarp, ?_, ?_, ?_, ?_, starts ▸ size, ?_,
      CT.trans Set.subset_union_right⟩
  · rintro x z ⟨t, h⟩
    exact ⟨fun _ => d _ _ ⟨t.val, h⟩, fun no => (no trivial).elim⟩
  · rintro z ⟨t, h⟩
    exact L.mem_roof_of_mem_path ⊥ t.val h
  -- Every omitted source lies in a component untouched by the chosen paths.
  · intro x u
    by_cases f : x ∈ S
    · exact Or.inl (starts ▸ f)
    right
    have ⟨t, eq⟩ := L.sources_subset_range_start_bot free u
    have m : x ∈ L.track x := ⟨⊥, t, eq, eq ▸ (L.path ⊥ t).start_mem_support⟩
    refine
      ⟨⟨Set.mem_iUnion.mpr ⟨x, m⟩, ?_⟩,
        (L.mem_componentsMeeting_iff_exists_mem_track m _).mpr
          ⟨t, ⟨⊥, t, eq, (L.path ⊥ t).end_mem_support⟩, t.property⟩,
        ?_⟩
    · rintro z ⟨i, k, h⟩
      exact
        Warp.notMem_range_start_of_edge (Z := L.stagePaths i) ⟨k, h⟩
          ⟨k,
            Classical.byContradiction fun ne =>
              Set.disjoint_left.mp (L.pairwise_disjoint_track ne)
                ⟨i, k, rfl, h.subset (by simp)⟩ m⟩
    · intro g
      have ⟨z, q, ⟨i, h⟩⟩ := (L.mem_componentsMeeting_iff_exists_mem_track m _).mp g
      have j : z ∈ L.track (L.start ⊥ i.val) := ⟨⊥, i.val, rfl, h⟩
      have ne : L.start ⊥ i.val ≠ x := fun eq => f (eq ▸ i.property)
      exact Set.disjoint_left.mp (L.pairwise_disjoint_track ne) j q
  · rintro z ⟨i, h⟩
    exact inside _ i.property ⟨⊥, i.val, rfl, h⟩
  · intro r px
    exact (W.no_infinite_edge_chain r px).elim
end Ladder

namespace Warp
open Set
variable {Z Y : Warp G} {u : V} {r : ℕ → SingleSourceState Z Y u}

private lemma pair_infix_ofFn_iff {m : ℕ} {f : Fin (m + 1) → V} {x y : V} :
    List.IsInfix [x, y] (List.ofFn f) ↔ ∃ j : Fin m, f j.castSucc = x ∧ f j.succ = y := by
  constructor
  · intro e
    have ⟨k, b, a⟩ := List.infix_iff_getElem?.mp e
    have bound : k < m := by
      simp at b
      omega
    refine ⟨⟨k, bound⟩, ?_, ?_⟩
    · have h := a 0 (by simp)
      -- The first entry of the pair has offset zero in the ambient list.
      change (List.ofFn f)[0 + k]? = some x at h
      rw [Nat.zero_add, List.getElem?_ofFn, dite_eq_left (by omega)] at h
      exact Option.some.inj h
    · have h := a 1 (by simp)
      grind (splits := 3)
  · rintro ⟨j, rfl, rfl⟩
    have h : j.val + 1 < (List.ofFn f).length := by simp
    have p := AlternatingPath.pair_getElem_isInfix h
    have firstEntry : (List.ofFn f)[j.val] = f j.castSucc := List.getElem_ofFn ..
    grind (splits := 3)

lemma SingleSourceState.block_departure {a b c} (steps : ∀ j < c, (r j).Step (r (j + 1)))
    (e : b ≤ c) {w x y : V} (edge : List.IsInfix [x, y] (blockVertices r a b w)) :
    x ∈ (r c).used := by
  have ⟨j, first, _⟩ := pair_infix_ofFn_iff.mp edge
  have eq : (r (a + j.val)).current = x := by
    simpa only [Fin.val_castSucc, ite_eq_left j.isLt] using first
  have ⟨_, _, used, _⟩ := steps (a + j.val) (by omega)
  apply RoutingState.used_subset_of_run steps (i := a + j.val + 1) (j := c) (by omega) le_rfl
  rw [used, eq]
  exact Set.mem_insert ..

lemma SingleSourceState.block_removed_iff {i h : Y.Index} {a b k : ℕ}
    (bound : b ≤ (Y.walk i).length) :
    (∃ x y,
        Y.vertexAt h k x ∧
          Y.vertexAt h (k + 1) y ∧
            List.IsInfix [x, y]
              (List.ofFn (fun j : Fin (b - a + 1) => (Y.walk i).getVert (a + j.val)))) ↔
      i = h ∧ a ≤ k ∧ k < b := by
  constructor
  · rintro ⟨x, y, ox, _, edge⟩
    have ⟨j, first, _⟩ := pair_infix_ofFn_iff.mp edge
    have ⟨eq, d⟩ :=
      Y.vertexAt_unique
        (((Y.walk i).getVert_eq_support_getElem?
              (show a + j.val ≤ (Y.walk i).length by omega)).symm.trans
          (congrArg some first))
        ox
    exact ⟨eq, by omega, by omega⟩
  · rintro ⟨rfl, lo, hi⟩
    refine
      ⟨_, _, ((Y.walk i).getVert_eq_support_getElem? (hi.le.trans bound)).symm,
        ((Y.walk i).getVert_eq_support_getElem? (hi.trans_le bound)).symm,
        pair_infix_ofFn_iff.mpr ⟨(⟨k - a, by omega⟩), ?_, ?_⟩⟩
    · exact congrArg _ (Nat.add_sub_of_le lo)
    · grind
end Warp

namespace Diagram
open Set Relation

lemma splice_preservesAccess {D : Diagram V} {c : Set V} {b keep : VertexRelation V}
    (W : Warp G) (e : W.edge ≤ b)
    (entry :
      ∀ i k,
        k < (W.walk i).length →
          (W.walk i).getVert (k + 1) ∈ D.vertices →
            W.start i ∈ A ∨ D.edge (W.start i) ((W.walk i).getVert (k + 1))) :
    preservesAccess b A D (D.splice c keep W.edge (fun _ _ => False)) := by
  let E := D.splice c keep W.edge (fun _ _ => False)
  have d {x y} (h : W.edge x y) : (E.realPart b).edge x y :=
    (realPart_splice_edge_iff e).mpr (Or.inr h)
  have a (i : W.Index) (k : ℕ) (lt : k < (W.walk i).length) :
    TransGen (E.realPart b).edge (W.start i) ((W.walk i).getVert (k + 1)) := by
    induction k with
    | zero =>
      exact .single (d (Warp.edge_iff_getVert.mpr ⟨i, 0, lt, Walk.getVert_zero _, rfl⟩))
    | succ k ih =>
      exact (ih (by omega)).tail (d (Warp.edge_iff_getVert.mpr ⟨i, k + 1, lt, rfl, rfl⟩))
  intro y f x edge
  rcases edge with h | new | bad
  · exact Or.inl ⟨x, h.left, Or.inl (Or.inl h)⟩
  · obtain ⟨i, k, lt, _, rfl⟩ := Warp.edge_iff_getVert.mp new
    rcases entry i k lt f with root | retained
    · grind
    · grind
  · exact bad.elim
end Diagram

namespace Warp
open Set
variable {W : Warp G} {X : Set V}

lemma injOn_fst_splitAtHoles_finishes :
    Set.InjOn Prod.fst (Set.range (W.splitAtHoles X).finish) := by
  rintro _ ⟨r, rfl⟩ _ ⟨s, rfl⟩ h
  rw [splitAtHoles_finish (W := W) (X := X) r,
    splitAtHoles_finish (W := W) (X := X) s] at h ⊢
  exact Prod.ext h rfl
end Warp

namespace Warp
variable {W Y : Warp G} {X : Set V}

lemma infix_map_fst {s t : List (V × Bool)} (h : List.IsInfix s t) :
    List.IsInfix (s.map Prod.fst) (t.map Prod.fst) := by grind (splits := 4)

lemma splitAtHoles_forward_fragment {s : List (V × Bool)} {r : W.Hole X}
    (h : List.IsInfix s (SimpleGraph.Walk.support ((W.splitAtHoles X).walk r))) :
    List.IsInfix (s.map Prod.fst) (SimpleGraph.Walk.support (W.walk r.index)) := by
  have inf := infix_map_fst h
  rw [map_fst_support_splitAtHoles W X r] at inf
  apply inf.trans
  rw [Hole.walk, SimpleGraph.Walk.support_take, Walk.drop_support_eq_support_drop_min]
  exact (List.take_prefix ..).isInfix.trans (List.drop_suffix ..).isInfix
end Warp

namespace Warp
open Set
variable {W : Warp G} {X : Set V}

open scoped Classical in
lemma injOn_fst_splitAtHoles_starts :
    Set.InjOn Prod.fst (Set.range (W.splitAtHoles X).start) := by
  rintro _ ⟨r, rfl⟩ _ ⟨s, rfl⟩ same
  -- The tag of a start depends only on the underlying vertex.
  change (W.walk r.index).getVert r.lo = (W.walk s.index).getVert s.lo at same
  apply Prod.ext same
  change decide (_ ∧ _ = _) = decide (_ ∧ _ = _)
  simp only [eq_self, and_true, same]
end Warp

namespace Warp
variable {Z Y : Warp G} {u : V} {r : ℕ → SingleSourceState Z Y u}

lemma SingleSourceState.reverse_block_union {n m : ℕ} (h : Warp.RoutingState.Run r n)
    (u : (r n).current ∉ Y.vertices) (b : Fin (m + 1) ↪o ℕ) (zero : b 0 = 0)
    (last : b (Fin.last m) = n) (p : ∀ j < n, Raised r j → j + 1 ∈ Set.range b)
    (a : ∀ t : Fin m, b t.succ < n → Y.Index)
    (f :
      ∀ t l,
        (r (b t.succ - 1)).positionIndex (a t l) < (r (b t.succ)).positionIndex (a t l))
    (d : Fin (m + 1)) (i : Y.Index) (k : ℕ) :
    (∃ t : Fin m,
        t.succ ≤ d ∧
          ∃ l : b t.succ < n,
            a t l = i ∧
              (r (b t.succ - 1)).positionIndex i ≤ k ∧ k < (r (b t.succ)).positionIndex i) ↔
      ∃ j < b d, (r j).positionIndex i ≤ k ∧ k < (r (j + 1)).positionIndex i := by
  constructor
  · rintro ⟨t, td, _, _, lo, hi⟩
    have q : 0 < b t.succ :=
      zero ▸ b.strictMono (show (0 : Fin (m + 1)) < t.succ by exact Nat.zero_lt_succ _)
    have le := b.monotone td
    exact ⟨_, by omega, lo, by simpa only [Nat.sub_add_cancel q] using hi⟩
  · rintro ⟨j, jd, lo, hi⟩
    have bound := (b.monotone (Fin.le_last d)).trans_eq last
    have v : j < n := jd.trans_le bound
    have ⟨on, unique⟩ :=
      (show
        (r (j + 1)).current ∈ Y.vertices ∧
          ∀ h, (r j).positionIndex h < (r (j + 1)).positionIndex h → h = i
        from by
        obtain ⟨_, _, _, ⟨_, eq, _⟩ | ⟨c, _, _, _, tip, _, other⟩⟩ := (h j v)
        · grind
        · have a {h} (lt : (r j).positionIndex h < (r (j + 1)).positionIndex h) : h = c :=
            by grind (splits := 4)
          exact
            ⟨⟨c, tip ▸ List.mem_of_getElem? ((r j).position c)⟩, fun _ lt =>
              (a lt).trans (a (lo.trans_lt hi)).symm⟩)
    have e : j + 1 < n := lt_of_le_of_ne v (fun eq => u (eq ▸ on))
    have ⟨s, es⟩ := p j v ⟨i, lo.trans_lt hi⟩
    have w : s ≠ 0 := fun eq => by
      rw [eq, zero] at es
      omega
    obtain ⟨t, rfl⟩ := Fin.exists_succ_eq_of_ne_zero w
    have l := es ▸ e
    have g : b t.succ - 1 = j := by omega
    have c := f t l
    rw [g, es] at c
    exact ⟨t, b.le_iff_le.mp (es ▸ jd), l, unique _ c, g ▸ lo, es ▸ hi⟩
end Warp

namespace Warp

private lemma interleave_walks {m : ℕ} (a : Fin (m + 1) → V) (w : Fin m → V)
    (p : ∀ t, G.Walk (a t.castSucc) (w t)) (q : ∀ t, G.Walk (w t) (a t.succ)) :
    ∃ (v : ℕ → V) (l : ∀ j, G.Walk (v j) (v (j + 1))),
      (∀ t : Fin (m + 1), v (2 * t.val) = a t) ∧
        ∀ t : Fin m,
          v (2 * t.val + 1) = w t ∧
            (SimpleGraph.Walk.support (l (2 * t.val))) = SimpleGraph.Walk.support (p t) ∧
              (SimpleGraph.Walk.support (l (2 * t.val + 1))) =
                SimpleGraph.Walk.support (q t) := by
  -- Even indices mark block boundaries and odd indices mark the intermediate vertices.
  let v (j : ℕ) :=
    if h : _ then if j % 2 = 0 then a ⟨j / 2, by omega⟩ else w ⟨j / 2, h⟩
    else a (Fin.last m)
  have c (t : Fin (m + 1)) : v (2 * t.val) = a t := by
    by_cases h : t.val < m
    · simp [v, h]
    · grind
  have f (t) : v (2 * t.val + 1) = w t := by grind (splits := 4)
  have i (j : ℕ) :
    ∃ l : G.Walk (v j) (v (j + 1)),
      (∀ t : Fin m,
          j = 2 * t.val → (SimpleGraph.Walk.support l) = SimpleGraph.Walk.support (p t)) ∧
        ∀ t : Fin m,
          j = 2 * t.val + 1 → (SimpleGraph.Walk.support l) = SimpleGraph.Walk.support (q t) := by
    -- Copy the two walks of each block to their respective parity classes.
    by_cases e : ∃ t : Fin m, j = 2 * t.val
    · obtain ⟨t, rfl⟩ := e
      refine ⟨(p t).copy (c t.castSucc).symm (f t).symm, ?_, ?_⟩
      · intro s eq
        obtain rfl : s = t := Fin.ext (by omega)
        simp
      · intro s eq
        omega
    by_cases o : ∃ t : Fin m, j = 2 * t.val + 1
    · obtain ⟨t, rfl⟩ := o
      have g : v (2 * t.val + 1 + 1) = a t.succ := by
        rw [show 2 * t.val + 1 + 1 = 2 * t.succ.val
            by
            -- The odd link ends at the next even index.
            change _ = 2 * (t.val + 1)
            omega]
        exact c _
      refine ⟨(q t).copy (f t).symm g.symm, ?_, ?_⟩
      · intro s eq
        omega
      · intro s eq
        obtain rfl : s = t := Fin.ext (by omega)
        simp
    -- Past the last boundary, use a constant vertex and a trivial walk.
    have k : m ≤ j / 2 := by
      by_contra! lt
      let t : Fin m := ⟨j / 2, lt⟩
      have alt : j = 2 * t.val ∨ j = 2 * t.val + 1 := by
        dsimp [t]
        omega
      exact alt.elim (fun h => e ⟨t, h⟩) (fun h => o ⟨t, h⟩)
    have eq : v (j + 1) = v j := by grind (splits := 4)
    exact
      ⟨SimpleGraph.Walk.nil.copy rfl eq.symm, fun t h => (e ⟨t, h⟩).elim, fun t h =>
        (o ⟨t, h⟩).elim⟩
  choose l h using i
  exact ⟨v, l, c, fun t => ⟨f t, (h _).left t rfl, (h _).right t rfl⟩⟩
variable {Z Y : Warp G} {u : V}

/-- Cut a finite run into forward blocks joined by reverse path segments. -/
structure RunBlocks (r : ℕ → SingleSourceState Z Y u) (n : ℕ) where
  /-- This number counts the forward blocks of the run. -/
  blockCount : ℕ
  /-- The increasing cut positions delimit successive blocks. -/
  cut : Fin (blockCount + 1) ↪o ℕ
  cut_zero : cut 0 = 0
  cut_last : cut (Fin.last blockCount) = n
  mem_range_cut : ∀ k, k ∈ Set.range cut ↔ k = 0 ∨ k = n ∨ ∃ j < n, k = j + 1 ∧ Raised r j
  /-- The vertex sequence records the endpoints of successive links. -/
  vertex : ℕ → V
  /-- Each walk joins consecutive vertices of the alternating trace. -/
  link : ∀ j, G.Walk (vertex j) (vertex (j + 1))
  even_vertex : ∀ t, vertex (2 * t.val) = (r (cut t)).current
  finish : vertex (2 * blockCount - 1) = (r n).current
  forward_link :
    ∀ t : Fin blockCount,
      let a := cut t.castSucc;
      let c := cut t.succ
      let w := vertex (2 * t.val + 1)
      (∀ j, a ≤ j → j + 1 < c → ¬Raised r j) ∧
        Z.edge (r (c - 1)).current w ∧
          (∃ i,
              SimpleGraph.Walk.support (link (2 * t.val)) <:+:
                (SimpleGraph.Walk.support (Z.walk i))) ∧
            (SimpleGraph.Walk.support (link (2 * t.val))) =
              List.ofFn
                (fun k : Fin (c - a + 1) =>
                  if k.val < c - a then (r (a + k.val)).current else w)
  reverse_link :
    ∀ t : Fin blockCount,
      let c := cut t.succ
      (c = n ∧ vertex (2 * t.val + 1) = (r c).current) ∨
        (c < n ∧
          ∃ i,
            (r (c - 1)).positionIndex i < (r c).positionIndex i ∧
              (SimpleGraph.Walk.support (link (2 * t.val + 1)).reverse) <:+:
                  (SimpleGraph.Walk.support (Y.walk i)) ∧
                (SimpleGraph.Walk.support (link (2 * t.val + 1)).reverse) =
                  List.ofFn
                    (fun k :
                        Fin ((r c).positionIndex i - (r (c - 1)).positionIndex i + 1) =>
                      (Y.walk i).getVert ((r (c - 1)).positionIndex i + k.val)))

lemma nonempty_runBlocks (r : ℕ → SingleSourceState Z Y u) {n}
    (f : Warp.RoutingState.Run r n) (o : (r n).current ∉ Y.vertices) :
    Nonempty (RunBlocks r n) := by
  classical
  -- Extract the forward walks from the consecutive certified blocks.
  have ⟨m, b, lo, hi, cuts, rows⟩ := exists_certified_blocks r f o
  let a (t : Fin (m + 1)) := (r (b t)).current
  let w (t) := (rows t).right.choose
  have e (t) := (rows t).right.choose_spec
  let p (t) := (e t).right.choose
  have d (t) := (e t).right.choose_spec
  -- Reverse each return segment and use a trivial walk at the final boundary.
  have back (t) :
    ∃ q : G.Walk (w t) (a t.succ),
      let c := b t.succ
      (c = n ∧ w t = (r c).current) ∨
        (c < n ∧
          ∃ i,
            (r (c - 1)).positionIndex i < (r c).positionIndex i ∧
              (SimpleGraph.Walk.support q.reverse) <:+:
                  (SimpleGraph.Walk.support (Y.walk i)) ∧
                (SimpleGraph.Walk.support q.reverse) =
                  List.ofFn
                    (fun k :
                        Fin ((r c).positionIndex i - (r (c - 1)).positionIndex i + 1) =>
                      (Y.walk i).getVert ((r (c - 1)).positionIndex i + k.val))) := by
    rcases (d t).right.right with h | ⟨lt, i, up, q, frag, supp⟩
    · exact ⟨SimpleGraph.Walk.nil.copy rfl h.right, Or.inl h⟩
    · exact ⟨q.reverse, Or.inr ⟨lt, i, up, by simpa using frag, by simpa using supp⟩⟩
  choose q hq using back
  -- Interleave the walks so each block contributes exactly two links.
  have ⟨v, l, ev, odd⟩ := interleave_walks a w p q
  refine ⟨⟨m, b, lo, hi, cuts, v, l, ev, ?_, ?_, ?_⟩⟩
  · by_cases s : 0 < m
    · let t : Fin m := ⟨m - 1, by omega⟩
      have last : t.succ = Fin.last m :=
        Fin.ext
          (by
            -- The successor of the last block index is the final cut.
            change m - 1 + 1 = m
            omega)
      have eq := last ▸ hi
      have g := (hq t).resolve_right (fun h => h.left.ne eq)
      rw [show 2 * m - 1 = 2 * t.val + 1 by
          dsimp [t]
          omega,
        (odd t).left, g.right, eq]
    · grind
  · intro t
    dsimp only
    rw [(odd t).right.left, (odd t).left]
    exact ⟨(rows t).left, (e t).left, (d t).left, (d t).right.left⟩
  · intro t
    dsimp only
    rw [SimpleGraph.Walk.support_reverse, (odd t).right.right, ← SimpleGraph.Walk.support_reverse,
      (odd t).left]
    exact hq t
end Warp
end Web.CardinalInduction
end PaperLib.Menger
end

end
