module

public import PaperLib.Computability.Complexity.PolynomialTime.CslibBridge
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.List.GetD
import PaperLib.Computability.Complexity.BinaryArith.Basic
import PaperLib.Computability.Complexity.BinaryArith.PolyTime
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Combinators
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Polynomial-Time Connected-Component Representatives

This module provides a self-contained polynomial-time connected-component representative table
`repList` on vertex sets `0, …, V - 1` with undirected pair lists, together with its exact
equivalence characterization via `Relation.EqvGen`, proved under standard Lean axioms.

## Main definitions

- `PaperLib.Computability.PCSP.repStep`: one relaxation step of minimum-neighbor propagation.
- `PaperLib.Computability.PCSP.repList`: connected-component representative table obtained by
  iterating `repStep` `V` times from `List.range V`.
- `PaperLib.Computability.PCSP.EdgeAdj`: symmetric adjacency relation on `0, …, V - 1` induced
  by a pair list.

## Main results

- `PaperLib.Computability.PCSP.repList_length`: `(repList V pairs).length = V`.
- `PaperLib.Computability.PCSP.repList_getD_lt`: every vertex `< V` has representative `< V`.
- `PaperLib.Computability.PCSP.repList_getD_eq_iff`: two vertices `< V` have equal
  representatives in `repList V pairs` if and only if they lie in the same connected component of
  `EdgeAdj V pairs`.
- `PaperLib.Computability.PCSP.computableInPolyTime_repList`: `repList` is computable in
  polynomial time.

## References

- L. Barto, J. Bulín, A. Krokhin, and J. Opršal, *Algebraic approach to promise constraint
  satisfaction*, J. ACM 68(4), Article 28, 2021, doi:10.1145/3457606.
-/

public section

namespace PaperLib

namespace Computability

namespace PCSP

open _root_.Computability PaperLib.Computability.PolyCombinators

/-- One relaxation step of connected-component representatives on vertices `0, …, V - 1` along
undirected `pairs`. -/
@[expose] def repStep (V : ℕ) (pairs : List (ℕ × ℕ)) (rep : List ℕ) : List ℕ :=
  (List.range V).map fun u =>
    min (rep.getD u V)
      (pairs.foldl (fun acc e =>
        if e.1 == u then min acc (rep.getD e.2 V)
        else if e.2 == u then min acc (rep.getD e.1 V)
        else acc) V)

/-- Connected-component representative table on vertices `0, …, V - 1` computed by iterating
`repStep` `V` times from `List.range V`. -/
@[expose] def repList (V : ℕ) (pairs : List (ℕ × ℕ)) : List ℕ :=
  (repStep V pairs)^[V] (List.range V)

/-- Symmetric adjacency relation on `0, …, V - 1` induced by `pairs`. -/
@[expose]
def EdgeAdj (V : ℕ) (pairs : List (ℕ × ℕ)) (u w : ℕ) : Prop :=
  u < V ∧ w < V ∧ ((u, w) ∈ pairs ∨ (w, u) ∈ pairs)

/-- Minimum-neighbor propagation fold over undirected `pairs` for vertex `u`. -/
@[expose] def foldMin (V : ℕ) (rep : List ℕ) (u : ℕ) (pairs : List (ℕ × ℕ)) (init : ℕ) : ℕ :=
  pairs.foldl (fun acc e =>
    if e.1 == u then min acc (rep.getD e.2 V)
    else if e.2 == u then min acc (rep.getD e.1 V)
    else acc) init

private theorem foldMin_le_init (V : ℕ) (rep : List ℕ) (u : ℕ) (pairs : List (ℕ × ℕ)) (init : ℕ) :
    foldMin V rep u pairs init ≤ init := by
  unfold foldMin
  induction pairs generalizing init with
  | nil => exact le_rfl
  | cons e es ih =>
    simp only [List.foldl_cons]
    refine (ih _).trans ?_
    split_ifs <;> simp

private theorem foldMin_le_of_mem (V : ℕ) (rep : List ℕ) (u : ℕ) (pairs : List (ℕ × ℕ))
    (init : ℕ) {w : ℕ} (hw : (u, w) ∈ pairs ∨ (w, u) ∈ pairs) :
    foldMin V rep u pairs init ≤ rep.getD w V := by
  unfold foldMin
  induction pairs generalizing init with
  | nil => simp at hw
  | cons e es ih =>
    simp only [List.foldl_cons]
    have hmem : ((u, w) = e ∨ (w, u) = e) ∨ ((u, w) ∈ es ∨ (w, u) ∈ es) := by
      rcases hw with h | h <;> simp only [List.mem_cons] at h <;> tauto
    rcases hmem with (h1 | h2) | htail
    · subst h1
      refine (foldMin_le_init V rep u es _).trans ?_
      simp
    · subst h2
      refine (foldMin_le_init V rep u es _).trans ?_
      by_cases hwu : w = u
      · subst hwu; simp
      · simp [hwu]
    · exact ih _ htail

private theorem foldMin_eq_or_exists (V : ℕ) (rep : List ℕ) (u : ℕ) (pairs : List (ℕ × ℕ))
    (init : ℕ) :
    foldMin V rep u pairs init = init ∨
      ∃ w : ℕ, ((u, w) ∈ pairs ∨ (w, u) ∈ pairs) ∧ foldMin V rep u pairs init = rep.getD w V := by
  unfold foldMin
  induction pairs generalizing init with
  | nil => exact Or.inl rfl
  | cons e es ih =>
    simp only [List.foldl_cons]
    let next :=
      if e.1 == u then min init (rep.getD e.2 V)
      else if e.2 == u then min init (rep.getD e.1 V)
      else init
    rcases ih next with h | ⟨w, hw, hEq⟩
    · dsimp [next] at h
      by_cases h1 : e.1 = u
      · simp only [h1, beq_self_eq_true, ↓reduceIte] at h ⊢
        rcases min_choice init (rep.getD e.2 V) with hm | hm
        · exact Or.inl (h.trans hm)
        · refine Or.inr ⟨e.2, Or.inl ?_, h.trans hm⟩
          rw [← h1]; exact List.mem_cons_self
      · simp only [beq_eq_false_iff_ne.mpr h1, Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases h2 : e.2 = u
        · simp only [h2, beq_self_eq_true, ↓reduceIte] at h ⊢
          rcases min_choice init (rep.getD e.1 V) with hm | hm
          · exact Or.inl (h.trans hm)
          · refine Or.inr ⟨e.1, Or.inr ?_, h.trans hm⟩
            rw [← h2]; exact List.mem_cons_self
        · simp only [beq_eq_false_iff_ne.mpr h2, Bool.false_eq_true, ↓reduceIte] at h ⊢
          exact Or.inl h
    · exact Or.inr ⟨w, hw.imp (List.mem_cons_of_mem e) (List.mem_cons_of_mem e), hEq⟩

private theorem repStep_length (V : ℕ) (pairs : List (ℕ × ℕ)) (rep : List ℕ) :
    (repStep V pairs rep).length = V := by
  simp [repStep]

@[simp] theorem repList_length (V : ℕ) (pairs : List (ℕ × ℕ)) :
    (repList V pairs).length = V := by
  unfold repList
  cases V with
  | zero => simp
  | succ n =>
    rw [Function.iterate_succ_apply']
    exact repStep_length _ _ _

private theorem repStep_getD {V : ℕ} {pairs : List (ℕ × ℕ)} {rep : List ℕ} {u : ℕ} (hu : u < V) :
    (repStep V pairs rep).getD u V = min (rep.getD u V) (foldMin V rep u pairs V) := by
  unfold repStep foldMin
  rw [List.getD_eq_getElem _ _ (by simp [hu]), List.getElem_map, List.getElem_range]

private theorem repIter_length (V : ℕ) (pairs : List (ℕ × ℕ)) (t : ℕ) :
    ((repStep V pairs)^[t] (List.range V)).length = V := by
  induction t with
  | zero => simp
  | succ t _ =>
    rw [Function.iterate_succ_apply']
    exact repStep_length _ _ _

private theorem repIter_getD_le_self (V : ℕ) (pairs : List (ℕ × ℕ)) (t : ℕ) {u : ℕ} (hu : u < V) :
    ((repStep V pairs)^[t] (List.range V)).getD u V ≤ u := by
  induction t with
  | zero =>
    simp only [Function.iterate_zero, id_eq]
    rw [List.getD_eq_getElem _ _ (by simp [hu]), List.getElem_range]
  | succ t ih =>
    rw [Function.iterate_succ_apply', repStep_getD hu]
    exact (min_le_left _ _).trans ih

theorem repList_getD_lt {V : ℕ} {pairs : List (ℕ × ℕ)} {u : ℕ} (hu : u < V) :
    (repList V pairs).getD u V < V :=
  (repIter_getD_le_self V pairs V hu).trans_lt hu

theorem repList_getD_eqvGen {V : ℕ} {pairs : List (ℕ × ℕ)} {u : ℕ} (hu : u < V) :
    Relation.EqvGen (EdgeAdj V pairs) u ((repList V pairs).getD u V) := by
  suffices h : ∀ t : ℕ, ∀ {u : ℕ}, u < V →
      Relation.EqvGen (EdgeAdj V pairs) u (((repStep V pairs)^[t] (List.range V)).getD u V) from
    h V hu
  intro t
  induction t with
  | zero =>
    intro u hu
    simp only [Function.iterate_zero, id_eq]
    rw [List.getD_eq_getElem _ _ (by simp [hu]), List.getElem_range]
    exact Relation.EqvGen.refl u
  | succ t ih =>
    intro u hu
    rw [Function.iterate_succ_apply', repStep_getD hu]
    rcases min_choice (((repStep V pairs)^[t] (List.range V)).getD u V)
        (foldMin V ((repStep V pairs)^[t] (List.range V)) u pairs V) with hm | hm
    · rw [hm]; exact ih hu
    · rw [hm]
      rcases foldMin_eq_or_exists V ((repStep V pairs)^[t] (List.range V)) u pairs V with
          hV | ⟨w, hw, hEq⟩
      · exfalso
        have hle : min (((repStep V pairs)^[t] (List.range V)).getD u V) V ≤ u :=
          (min_le_left _ _).trans (repIter_getD_le_self V pairs t hu)
        omega
      · rw [hEq]
        by_cases hwV : w < V
        · exact Relation.EqvGen.trans u w _ (Relation.EqvGen.rel u w ⟨hu, hwV, hw⟩) (ih hwV)
        · exfalso
          have hget : ((repStep V pairs)^[t] (List.range V)).getD w V = V := by
            apply List.getD_eq_default
            rw [repIter_length]
            omega
          have hle : min (((repStep V pairs)^[t] (List.range V)).getD u V) V ≤ u :=
            (min_le_left _ _).trans (repIter_getD_le_self V pairs t hu)
          rw [hget] at hEq
          omega

private inductive ReachIn (V : ℕ) (pairs : List (ℕ × ℕ)) : ℕ → ℕ → ℕ → Prop
  | zero {u : ℕ} (hu : u < V) : ReachIn V pairs 0 u u
  | succ {d u z w : ℕ} (hadj : EdgeAdj V pairs u z) (h : ReachIn V pairs d z w) :
      ReachIn V pairs (d + 1) u w

private theorem reachIn_lt_right {V : ℕ} {pairs : List (ℕ × ℕ)} {d u w : ℕ}
    (h : ReachIn V pairs d u w) : w < V := by
  induction h with
  | zero hu => exact hu
  | succ _ _ ih => exact ih

private theorem reachIn_trans {V : ℕ} {pairs : List (ℕ × ℕ)} {d₁ d₂ u z w : ℕ}
    (h1 : ReachIn V pairs d₁ u z) (h2 : ReachIn V pairs d₂ z w) :
    ReachIn V pairs (d₁ + d₂) u w := by
  induction h1 with
  | zero _ => simpa using h2
  | succ hadj _ ih =>
    simpa [Nat.succ_add] using ReachIn.succ hadj (ih h2)

private theorem reachIn_of_eqvGen {V : ℕ} {pairs : List (ℕ × ℕ)} {u w : ℕ}
    (h : Relation.EqvGen (EdgeAdj V pairs) u w) :
    (u < V → ∃ d, ReachIn V pairs d u w) ∧ (w < V → ∃ d, ReachIn V pairs d w u) := by
  induction h with
  | rel x y hxy =>
    exact ⟨fun _ => ⟨1, ReachIn.succ hxy (ReachIn.zero hxy.2.1)⟩,
      fun _ => ⟨1, ReachIn.succ ⟨hxy.2.1, hxy.1, hxy.2.2.symm⟩ (ReachIn.zero hxy.1)⟩⟩
  | refl x => exact ⟨fun hx => ⟨0, ReachIn.zero hx⟩, fun hx => ⟨0, ReachIn.zero hx⟩⟩
  | symm x y _ ih => exact ⟨ih.2, ih.1⟩
  | trans x y z _ _ ih1 ih2 =>
    refine ⟨fun hx => ?_, fun hz => ?_⟩
    · rcases ih1.1 hx with ⟨d1, hd1⟩
      rcases ih2.1 (reachIn_lt_right hd1) with ⟨d2, hd2⟩
      exact ⟨d1 + d2, reachIn_trans hd1 hd2⟩
    · rcases ih2.2 hz with ⟨d2, hd2⟩
      rcases ih1.2 (reachIn_lt_right hd2) with ⟨d1, hd1⟩
      exact ⟨d2 + d1, reachIn_trans hd2 hd1⟩

private theorem reachIn_to_path {V : ℕ} {pairs : List (ℕ × ℕ)} {d u w : ℕ}
    (h : ReachIn V pairs d u w) :
    ∃ p : Fin (d + 1) → Fin V,
      (p 0).val = u ∧ (p ⟨d, Nat.lt_succ_self d⟩).val = w ∧
      ∀ i : Fin d, EdgeAdj V pairs (p i.castSucc).val (p i.succ).val := by
  induction h with
  | zero hu =>
    exact ⟨fun _ => ⟨_, hu⟩, rfl, rfl, fun i => Fin.elim0 i⟩
  | @succ d u z w hadj _ ih =>
    rcases ih with ⟨p, hp0, hplast, hstep⟩
    refine ⟨Fin.cons ⟨u, hadj.1⟩ p, rfl, ?_, fun i => ?_⟩
    · have hlast : (⟨d + 1, Nat.lt_succ_self (d + 1)⟩ : Fin (d + 2)) =
          Fin.succ ⟨d, Nat.lt_succ_self d⟩ := rfl
      rw [hlast, Fin.cons_succ]; exact hplast
    · refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.cons_zero, Fin.cons_one]
        rw [hp0]; exact hadj
      · simpa using hstep j

private theorem reachIn_of_path {V : ℕ} {pairs : List (ℕ × ℕ)} {d : ℕ}
    (p : Fin (d + 1) → Fin V)
    (hstep : ∀ i : Fin d, EdgeAdj V pairs (p i.castSucc).val (p i.succ).val) :
    ReachIn V pairs d (p 0).val (p ⟨d, Nat.lt_succ_self d⟩).val := by
  induction d with
  | zero => exact ReachIn.zero (p 0).isLt
  | succ d ih =>
    have h0 : EdgeAdj V pairs (p 0).val (p 1).val := by
      simpa using hstep 0
    have htail := ih (fun j => p j.succ) (fun j => by simpa using hstep j.succ)
    exact ReachIn.succ h0 htail

private theorem exists_short_reachIn {V : ℕ} {pairs : List (ℕ × ℕ)} {u w : ℕ}
    (h : ∃ d, ReachIn V pairs d u w) : ∃ d ≤ V, ReachIn V pairs d u w := by
  classical
  let d := Nat.find h
  have hd : ReachIn V pairs d u w := Nat.find_spec h
  by_cases hle : d ≤ V
  · exact ⟨d, hle, hd⟩
  · exfalso
    rcases reachIn_to_path hd with ⟨p, hp0, hplast, hstep⟩
    have hcard : Fintype.card (Fin V) < Fintype.card (Fin (d + 1)) := by
      simp; omega
    rcases Fintype.exists_ne_map_eq_of_card_lt p hcard with ⟨i, j, hne, hpij⟩
    wlog hlt : i < j generalizing i j
    · exact this j i hne.symm hpij.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
    let d' : ℕ := i.val + (d - j.val)
    have hd'_lt : d' < d := by omega
    let q : Fin (d' + 1) → Fin V := fun k =>
      if hk : k.val ≤ i.val then p ⟨k.val, by omega⟩
      else p ⟨j.val + (k.val - i.val), by omega⟩
    have hqstep : ∀ k : Fin d', EdgeAdj V pairs (q k.castSucc).val (q k.succ).val := fun k => by
      dsimp [q]
      by_cases hk : k.val < i.val
      · have h1 : k.val ≤ i.val := by omega
        have h2 : k.val + 1 ≤ i.val := by omega
        simp only [h1, h2, dite_true]
        exact hstep ⟨k.val, by omega⟩
      · by_cases hkeq : k.val = i.val
        · have h1 : k.val ≤ i.val := by omega
          have h2 : ¬ (k.val + 1 ≤ i.val) := by omega
          simp only [h1, h2, dite_true, dite_false]
          have hpi : (⟨k.val, by omega⟩ : Fin (d + 1)) = i := Fin.ext hkeq
          rw [hpi, hpij]
          have hj1 : (⟨j.val + (k.val + 1 - i.val), by omega⟩ : Fin (d + 1)) =
              (⟨j.val, by omega⟩ : Fin d).succ := Fin.ext (by dsimp; omega)
          rw [hj1]
          exact hstep ⟨j.val, by omega⟩
        · have h1 : ¬ (k.val ≤ i.val) := by omega
          have h2 : ¬ (k.val + 1 ≤ i.val) := by omega
          simp only [h1, h2, dite_false]
          have hj0 : (⟨j.val + (k.val - i.val), by omega⟩ : Fin (d + 1)) =
              (⟨j.val + (k.val - i.val), by omega⟩ : Fin d).castSucc := rfl
          have hj1 : (⟨j.val + (k.val + 1 - i.val), by omega⟩ : Fin (d + 1)) =
              (⟨j.val + (k.val - i.val), by omega⟩ : Fin d).succ := Fin.ext (by dsimp; omega)
          rw [hj0, hj1]
          exact hstep ⟨j.val + (k.val - i.val), by omega⟩
    have hreach := reachIn_of_path q hqstep
    have hq0 : (q 0).val = u := by
      dsimp [q]; simp [hp0]
    have hqlast : (q ⟨d', Nat.lt_succ_self d'⟩).val = w := by
      dsimp [q]
      by_cases h1 : d' ≤ i.val
      · have hji : j.val = d := by omega
        have hjf : j = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext hji
        have hid : (⟨d', by omega⟩ : Fin (d + 1)) = i := Fin.ext (by dsimp [d']; omega)
        simp only [h1, dite_true, hid, hpij, hjf, hplast]
      · simp only [h1, dite_false]
        have hjd : (⟨j.val + (d' - i.val), by omega⟩ : Fin (d + 1)) = ⟨d, Nat.lt_succ_self d⟩ :=
          Fin.ext (by dsimp [d']; omega)
        rw [hjd, hplast]
    rw [hq0, hqlast] at hreach
    exact Nat.find_min h hd'_lt hreach

private theorem repIter_le_of_reachIn {V : ℕ} {pairs : List (ℕ × ℕ)} {d t u w : ℕ}
    (h : ReachIn V pairs d u w) :
    ((repStep V pairs)^[t + d] (List.range V)).getD u V ≤
      ((repStep V pairs)^[t] (List.range V)).getD w V := by
  induction h generalizing t with
  | zero _ => simp
  | @succ d u z w hadj _ ih =>
    have h1 : ((repStep V pairs)^[t + (d + 1)] (List.range V)).getD u V ≤
        ((repStep V pairs)^[t + d] (List.range V)).getD z V := by
      rw [show t + (d + 1) = (t + d) + 1 by omega, Function.iterate_succ_apply',
        repStep_getD hadj.1]
      exact (min_le_right _ _).trans (foldMin_le_of_mem V _ u pairs V hadj.2.2)
    exact h1.trans (ih (t := t))

theorem repList_getD_eq_iff {V : ℕ} {pairs : List (ℕ × ℕ)} {u w : ℕ} (hu : u < V) (hw : w < V) :
    (repList V pairs).getD u V = (repList V pairs).getD w V ↔
      Relation.EqvGen (EdgeAdj V pairs) u w := by
  constructor
  · intro h
    have h1 := repList_getD_eqvGen (V := V) (pairs := pairs) hu
    have h2 := repList_getD_eqvGen (V := V) (pairs := pairs) hw
    rw [h] at h1
    exact Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.symm _ _ h2)
  · intro h
    have hle : ∀ x y : ℕ, x < V → y < V → Relation.EqvGen (EdgeAdj V pairs) x y →
        (repList V pairs).getD x V ≤ (repList V pairs).getD y V := fun x y hx hy hxy => by
      let r := (repList V pairs).getD y V
      have hr_lt : r < V := repList_getD_lt hy
      have hr_eqv : Relation.EqvGen (EdgeAdj V pairs) x r :=
        Relation.EqvGen.trans x y r hxy (repList_getD_eqvGen hy)
      rcases exists_short_reachIn ((reachIn_of_eqvGen hr_eqv).1 hx) with ⟨d, hdV, hreach⟩
      have hstep := repIter_le_of_reachIn (t := V - d) hreach
      rw [show V - d + d = V by omega] at hstep
      have hbase : ((repStep V pairs)^[V - d] (List.range V)).getD r V ≤ r :=
        repIter_getD_le_self V pairs (V - d) hr_lt
      exact hstep.trans hbase
    exact le_antisymm (hle u w hu hw h) (hle w u hw hu (Relation.EqvGen.symm _ _ h))

/-- Helper rewriting `l.getD i d` with a computed fallback `d` into a branch with fixed fallback
`0`, enabling polynomial-time certificates. -/
theorem getD_nat_eq_ite (l : List ℕ) (i d : ℕ) :
    l.getD i d = if decide (i < l.length) then l.getD i 0 else d := by
  by_cases h : i < l.length <;> simp [h]

/-- Self-delimiting unary encoding of a list of natural numbers (each `d` as `d` `true` bits
followed by `false`). -/
@[expose] def uList (l : List ℕ) : List Bool :=
  l.flatMap fun d => List.replicate d true ++ [false]

private theorem uList_nil : uList [] = [] := rfl

private theorem uList_cons (d : ℕ) (l : List ℕ) :
    uList (d :: l) = List.replicate d true ++ [false] ++ uList l := by
  simp [uList, List.append_assoc]

private theorem length_uList_le (l : List ℕ) {B : ℕ} (h : ∀ y ∈ l, y ≤ B) :
    (uList l).length ≤ l.length * (B + 1) := by
  induction l with
  | nil => simp [uList]
  | cons a as ih =>
    have ha : a ≤ B := h a (by simp)
    have has := ih fun y hy => h y (by simp [hy])
    simp only [uList_cons, List.length_append, List.length_replicate, List.length_cons,
      List.length_nil, Nat.add_one_mul]
    omega

private def falseCountBefore (bs : List Bool) (j : ℕ) : ℕ :=
  ((List.range j).filter fun i => !bs.getD i false).length

private theorem falseCountBefore_append_left (u v : List Bool) {j : ℕ} (hj : j ≤ u.length) :
    falseCountBefore (u ++ v) j = falseCountBefore u j := by
  unfold falseCountBefore
  congr 1
  refine List.filter_congr fun i hi => ?_
  have hi' : i < u.length := lt_of_lt_of_le (List.mem_range.mp hi) hj
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi']

private theorem falseCountBefore_append_right (u v : List Bool) (k : ℕ) :
    falseCountBefore (u ++ v) (u.length + k) =
      falseCountBefore u u.length + falseCountBefore v k := by
  unfold falseCountBefore
  rw [List.range_add, List.filter_append, List.length_append, List.filter_map, List.length_map]
  congr 1
  · exact falseCountBefore_append_left u v le_rfl
  · congr 1
    refine List.filter_congr fun i _ => ?_
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right u.length i)]

private theorem falseCountBefore_block (d : ℕ) :
    falseCountBefore (List.replicate d true ++ [false]) (d + 1) = 1 := by
  have hlen : (List.replicate d true).length = d := List.length_replicate
  have h1 : falseCountBefore (List.replicate d true) d = 0 := by
    unfold falseCountBefore
    rw [List.filter_eq_nil_iff.mpr]
    · rfl
    · intro i hi
      have hi' : i < d := List.mem_range.mp hi
      simp [List.getD_eq_getElem?_getD, hi']
  have h2 := falseCountBefore_append_right (List.replicate d true) [false] 1
  rw [hlen, h1, Nat.zero_add] at h2
  rw [h2]
  rfl

private theorem falseCountBefore_block_lt (d : ℕ) {j : ℕ} (hj : j ≤ d) :
    falseCountBefore (List.replicate d true ++ [false]) j = 0 := by
  rw [falseCountBefore_append_left (List.replicate d true) [false] (by simpa using hj)]
  unfold falseCountBefore
  rw [List.filter_eq_nil_iff.mpr]
  · rfl
  · intro i hi
    have hi' : i < d := lt_of_lt_of_le (List.mem_range.mp hi) hj
    simp [List.getD_eq_getElem?_getD, hi']

private theorem falseCountBefore_uList (l : List ℕ) :
    falseCountBefore (uList l) (uList l).length = l.length := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    rw [uList_cons, List.length_append, falseCountBefore_append_right]
    have hlen : (List.replicate d true ++ [false]).length = d + 1 := by simp
    rw [hlen, falseCountBefore_block, ih]
    simp [Nat.add_comm]

private theorem uList_getD_filter_eq (l : List ℕ) (k : ℕ) :
    ((List.range (uList l).length).filter fun j =>
        (uList l).getD j false && decide (falseCountBefore (uList l) j = k)).length =
      l.getD k 0 := by
  induction l generalizing k with
  | nil => simp [uList]
  | cons d l ih =>
    rw [uList_cons, List.length_append, List.range_add, List.filter_append, List.length_append,
      List.filter_map, List.length_map]
    simp only [Function.comp_def]
    set blk := List.replicate d true ++ [false]
    have hblk_len : blk.length = d + 1 := by simp [blk]
    have hleft :
        ((List.range blk.length).filter fun j =>
            (blk ++ uList l).getD j false &&
              decide (falseCountBefore (blk ++ uList l) j = k)).length =
          if k = 0 then d else 0 := by
      have hcongr :
          (List.range blk.length).filter (fun j =>
              (blk ++ uList l).getD j false &&
                decide (falseCountBefore (blk ++ uList l) j = k)) =
            (List.range (d + 1)).filter fun j => decide (j < d) && decide (0 = k) := by
        rw [hblk_len]
        refine List.filter_congr fun j hj => ?_
        have hj' : j < d + 1 := List.mem_range.mp hj
        have hfb : falseCountBefore (blk ++ uList l) j = 0 := by
          rw [falseCountBefore_append_left blk (uList l) (by omega)]
          exact falseCountBefore_block_lt d (by omega)
        have hget : (blk ++ uList l).getD j false = decide (j < d) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
          by_cases hjd : j < d
          · rw [List.getElem?_append_left (by simp [hjd])]
            simp [hjd]
          · have hjeq : j = d := by omega
            subst hjeq
            rw [List.getElem?_append_right (by simp)]
            simp
        rw [hfb, hget]
      rw [hcongr]
      by_cases hk : k = 0
      · subst hk
        have hfilt :
            (List.range (d + 1)).filter (fun j => decide (j < d) && decide (0 = 0)) =
              List.range d := by
          rw [List.range_succ, List.filter_append]
          have h1 : (List.range d).filter (fun j => decide (j < d) && decide (0 = 0)) =
              List.range d :=
            List.filter_eq_self.mpr fun j hj => by simp [List.mem_range.mp hj]
          rw [h1]
          simp
        rw [hfilt]
        simp
      · have hne : (0 = k) ↔ False := by simp [Ne.symm hk]
        simp [hk, hne]
    have hright :
        ((List.range (uList l).length).filter fun i =>
            (blk ++ uList l).getD (blk.length + i) false &&
              decide (falseCountBefore (blk ++ uList l) (blk.length + i) = k)).length =
          if k = 0 then 0 else l.getD (k - 1) 0 := by
      have hcongr :
          (List.range (uList l).length).filter (fun i =>
              (blk ++ uList l).getD (blk.length + i) false &&
                decide (falseCountBefore (blk ++ uList l) (blk.length + i) = k)) =
            (List.range (uList l).length).filter fun i =>
              (uList l).getD i false && decide (1 + falseCountBefore (uList l) i = k) := by
        refine List.filter_congr fun i _ => ?_
        rw [falseCountBefore_append_right, hblk_len, falseCountBefore_block]
        have hget : (blk ++ uList l).getD (d + 1 + i) false = (uList l).getD i false := by
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, ← hblk_len,
            List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
        rw [hget]
      rw [hcongr]
      cases k with
      | zero => simp
      | succ k' =>
        have hpred : ∀ n, (1 + n = k' + 1) ↔ (n = k') := fun _ => by omega
        simpa [hpred] using ih k'
    rw [hleft, hright]
    cases k <;> simp

private theorem computableInPolyTime_falseCountBefore :
    _root_.Computability.ComputableInPolyTime
      (encodeProdList (id : List Bool → List Bool) unaryUnit) unaryUnit
      (fun p : List Bool × ℕ => falseCountBefore p.1 p.2) := by
  have hP : _root_.Computability.ComputableInPolyTime
      (encodeProdList (encodeProdList (id : List Bool → List Bool) unaryUnit) unaryUnit)
      encodeBool (fun q : (List Bool × ℕ) × ℕ => !q.1.1.getD q.2 false) :=
    (pget_d (pfst.comp pfst) psnd).not
  exact psnd.count_lt hP

/-- Self-delimiting unary encoding of a list of natural-number pairs `List (ℕ × ℕ)`. -/
@[expose] def encUnaryPairList : List (ℕ × ℕ) ↪ List Bool where
  toFun ps := uList (ps.flatMap fun e => [e.1, e.2])
  inj' ps₁ ps₂ h := by
    have hflat : ∀ (xs ys : List ℕ), uList xs = uList ys → xs = ys := by
      intro xs
      induction xs with
      | nil =>
        intro ys hy
        cases ys with
        | nil => rfl
        | cons y ys =>
          have h0 : 0 < (uList (y :: ys)).length := by simp [uList_cons]
          rw [← hy] at h0; simp [uList] at h0
      | cons x xs ih =>
        intro ys hy
        cases ys with
        | nil =>
          have h0 : 0 < (uList (x :: xs)).length := by simp [uList_cons]
          rw [hy] at h0; simp [uList] at h0
        | cons y ys =>
          have hget0 := congrArg (fun bs => ((List.range bs.length).filter fun j =>
            bs.getD j false && decide (falseCountBefore bs j = 0)).length) hy
          simp only [uList_getD_filter_eq, List.getD_cons_zero] at hget0
          subst hget0
          rw [uList_cons, uList_cons] at hy
          exact congrArg (x :: ·) (ih ys (List.append_cancel_left hy))
    have h1 := hflat _ _ h
    clear hflat h
    induction ps₁ generalizing ps₂ with
    | nil => cases ps₂ <;> simp at h1 ⊢
    | cons p₁ ps₁ ih =>
      cases ps₂ with
      | nil => simp at h1
      | cons p₂ ps₂ =>
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq] at h1
        exact congrArg₂ List.cons (Prod.ext h1.1 h1.2.1) (ih ps₂ h1.2.2)

private theorem uList_flatMap_pairs_getD (ps : List (ℕ × ℕ)) {i : ℕ} (hi : i < ps.length) :
    (ps.flatMap fun e => [e.1, e.2]).getD (2 * i) 0 = (ps[i]'hi).1 ∧
    (ps.flatMap fun e => [e.1, e.2]).getD (2 * i + 1) 0 = (ps[i]'hi).2 := by
  have h2 : ∀ e : ℕ × ℕ, ([e.1, e.2] : List ℕ).length = 2 := fun _ => rfl
  have h1 := PaperLib.Computability.getD_flatMap_const h2 ps 0 hi (j := 0) (by omega)
  have h3 := PaperLib.Computability.getD_flatMap_const h2 ps 0 hi (j := 1) (by omega)
  simpa [Nat.mul_comm] using And.intro h1 h3

private def uListGetRaw (bs : List Bool) (k : ℕ) : ℕ :=
  ((List.range bs.length).filter fun j =>
    bs.getD j false && decide (falseCountBefore bs j = k)).length

private def decodeUList (bs : List Bool) : List ℕ :=
  (List.range (falseCountBefore bs bs.length)).map fun k => uListGetRaw bs k

private def foldMinStep :
    ((((ℕ × List (ℕ × ℕ)) × List Bool) × ℕ) × ℕ) × List Bool → List Bool := fun q =>
  let acc := q.2.length
  let idx := q.1.2
  let e1 := (q.1.1.1.1.2.flatMap fun e => [e.1, e.2]).getD (2 * idx) 0
  let e2 := (q.1.1.1.1.2.flatMap fun e => [e.1, e.2]).getD (2 * idx + 1) 0
  let next :=
    if decide (e1 = q.1.1.2) then min acc ((decodeUList q.1.1.1.2).getD e2 q.1.1.1.1.1)
    else if decide (e2 = q.1.1.2) then min acc ((decodeUList q.1.1.1.2).getD e1 q.1.1.1.1.1)
    else acc
  List.replicate next true

private theorem foldMin_eq_iterUnary (V : ℕ) (rep : List Bool) (u : ℕ) (ps : List (ℕ × ℕ)) :
    ∀ k ≤ ps.length,
      (iterUnary foldMinStep (fun x => List.replicate x.1.1.1 true)
        (((V, ps), rep), u) k).length = foldMin V (decodeUList rep) u (ps.take k) V := by
  intro k hk
  induction k with
  | zero => simp [iterUnary_zero, foldMin]
  | succ k ih =>
    rw [iterUnary_succ]
    have hlt : k < ps.length := hk
    have htake : ps.take (k + 1) = ps.take k ++ [ps[k]'hlt] := List.take_succ_eq_append_getElem hlt
    rw [htake, foldMin, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hprev := ih (Nat.le_of_lt hlt)
    rcases uList_flatMap_pairs_getD ps hlt with ⟨he1, he2⟩
    simp only [foldMinStep, List.length_replicate, he1, he2, hprev, foldMin]
    by_cases h1 : (ps[k]'hlt).1 = u
    · simp [h1]
    · by_cases h2 : (ps[k]'hlt).2 = u
      · simp [h1, h2]
      · simp [h1, h2]

private theorem decodeUList_uList (l : List ℕ) : decodeUList (uList l) = l := by
  refine List.ext_getElem (by simp [decodeUList, falseCountBefore_uList]) fun i hi₁ hi₂ => ?_
  simp only [decodeUList, List.getElem_map, List.getElem_range]
  have hget := uList_getD_filter_eq l i
  simpa only [uListGetRaw, List.getD_eq_getElem _ _ hi₂] using hget

private theorem decodeUList_getD (bs : List Bool) (k d : ℕ) :
    (decodeUList bs).getD k d =
      if decide (k < falseCountBefore bs bs.length) then uListGetRaw bs k else d := by
  by_cases hk : k < falseCountBefore bs bs.length
  · simp [hk, decodeUList]
  · simp only [hk, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact List.getD_eq_default _ _ (by simp [decodeUList]; omega)

private theorem computableInPolyTime_uListGetRaw :
    _root_.Computability.ComputableInPolyTime
      (encodeProdList (id : List Bool → List Bool) unaryUnit) unaryUnit
      (fun p : List Bool × ℕ => uListGetRaw p.1 p.2) := by
  let eIn := encodeProdList (id : List Bool → List Bool) unaryUnit
  have hbound : _root_.Computability.ComputableInPolyTime eIn unaryUnit
      (fun p : List Bool × ℕ => p.1.length) := plen pfst
  have hP : _root_.Computability.ComputableInPolyTime (encodeProdList eIn unaryUnit) encodeBool
      (fun q : (List Bool × ℕ) × ℕ =>
        q.1.1.getD q.2 false && decide (falseCountBefore q.1.1 q.2 = q.1.2)) :=
    (pget_d (pfst.comp pfst) psnd).and
      (peq (((pfst.comp pfst).prodMk psnd).comp computableInPolyTime_falseCountBefore)
        (pfst.comp psnd))
  exact hbound.count_lt hP

private theorem uList_repIter_inv (V : ℕ) (ps : List (ℕ × ℕ)) (k : ℕ) :
    ((repStep V ps)^[k] (List.range V)).length = V ∧
      ∀ y ∈ (repStep V ps)^[k] (List.range V), y ≤ V := by
  induction k with
  | zero => exact ⟨by simp, fun y hy => Nat.le_of_lt (List.mem_range.mp hy)⟩
  | succ k ih =>
    rcases ih with ⟨hlen, hle⟩
    rw [Function.iterate_succ_apply']
    refine ⟨repStep_length V ps _, fun y hy => ?_⟩
    rcases List.mem_iff_getElem.mp hy with ⟨u, hu, rfl⟩
    have huV : u < V := by simpa [repStep_length] using hu
    rw [← List.getD_eq_getElem _ V hu, repStep_getD huV]
    refine (min_le_left _ _).trans ?_
    by_cases hus : u < ((repStep V ps)^[k] (List.range V)).length
    · rw [List.getD_eq_getElem _ _ hus]; exact hle _ (List.getElem_mem hus)
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hus)]

/-- `repList` is computable in polynomial time. -/
theorem computableInPolyTime_repList :
    _root_.Computability.ComputableInPolyTime
      (encodeProdList unaryUnit encUnaryPairList) (encList encUnary)
      (fun p : ℕ × List (ℕ × ℕ) => repList p.1 p.2) := by
  let eP := encodeProdList unaryUnit encUnaryPairList
  let eStep := encodeProdList eP (id : List Bool → List Bool)
  let eArg := encodeProdList eStep unaryUnit
  have hmin : ∀ {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ},
      _root_.Computability.ComputableInPolyTime ea unaryUnit f →
      _root_.Computability.ComputableInPolyTime ea unaryUnit g →
      _root_.Computability.ComputableInPolyTime ea unaryUnit (fun x => min (f x) (g x)) := by
    intro α αΓ ea f g hf hg
    exact (ComputableInPolyTime.ite (ple hf hg) hf hg).of_eq fun x => by
      simp [min_def]
  have hgetDRaw : ∀ {α αΓ : Type} {ea : α → List αΓ} {bs : α → List Bool} {i d : α → ℕ},
      _root_.Computability.ComputableInPolyTime ea (id : List Bool → List Bool) bs →
      _root_.Computability.ComputableInPolyTime ea unaryUnit i →
      _root_.Computability.ComputableInPolyTime ea unaryUnit d →
      _root_.Computability.ComputableInPolyTime ea unaryUnit
        (fun x => (decodeUList (bs x)).getD (i x) (d x)) := by
    intro α αΓ ea bs i d hbs hi hd
    have hlen : _root_.Computability.ComputableInPolyTime ea unaryUnit
        (fun x => falseCountBefore (bs x) (bs x).length) :=
      (hbs.prodMk (plen hbs)).comp computableInPolyTime_falseCountBefore
    exact (ComputableInPolyTime.ite (plt hi hlen)
      ((hbs.prodMk hi).comp computableInPolyTime_uListGetRaw) hd).of_eq fun x =>
        (decodeUList_getD (bs x) (i x) (d x)).symm
  have hflat : _root_.Computability.ComputableInPolyTime encUnaryPairList
      (id : List Bool → List Bool)
      (fun ps : List (ℕ × ℕ) => uList (ps.flatMap fun e => [e.1, e.2])) :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ => rfl
  have hpsLen : _root_.Computability.ComputableInPolyTime encUnaryPairList unaryUnit
      List.length := by
    have hfc : _root_.Computability.ComputableInPolyTime encUnaryPairList unaryUnit
        (fun ps : List (ℕ × ℕ) =>
          falseCountBefore (uList (ps.flatMap fun e => [e.1, e.2]))
            (uList (ps.flatMap fun e => [e.1, e.2])).length) :=
      (hflat.prodMk (plen hflat)).comp computableInPolyTime_falseCountBefore
    exact (pdiv hfc (pconst 2)).of_eq fun ps => by
      rw [falseCountBefore_uList]
      have hlen : (ps.flatMap fun e => [e.1, e.2]).length = ps.length * 2 :=
        PaperLib.Computability.length_flatMap_const (f := fun e : ℕ × ℕ => [e.1, e.2]) (m := 2)
          (fun _ => rfl) ps
      simp [hlen]
  have hfold : _root_.Computability.ComputableInPolyTime eArg unaryUnit
      (fun r : ((ℕ × List (ℕ × ℕ)) × List Bool) × ℕ =>
        foldMin r.1.1.1 (decodeUList r.1.2) r.2 r.1.1.2 r.1.1.1) := by
    let eLoop := encodeProdList (encodeProdList eArg unaryUnit) (id : List Bool → List Bool)
    let hV : _root_.Computability.ComputableInPolyTime eLoop unaryUnit
        (fun q => q.1.1.1.1.1) := pfst.comp (pfst.comp (pfst.comp (pfst.comp pfst)))
    let hps : _root_.Computability.ComputableInPolyTime eLoop encUnaryPairList
        (fun q => q.1.1.1.1.2) := pfst.comp (pfst.comp (pfst.comp (pfst.comp psnd)))
    let hrep : _root_.Computability.ComputableInPolyTime eLoop (id : List Bool → List Bool)
        (fun q => q.1.1.1.2) := pfst.comp (pfst.comp (pfst.comp psnd))
    let hu : _root_.Computability.ComputableInPolyTime eLoop unaryUnit
        (fun q => q.1.1.2) := pfst.comp (pfst.comp psnd)
    let hidx : _root_.Computability.ComputableInPolyTime eLoop unaryUnit
        (fun q => q.1.2) := pfst.comp psnd
    let hacc : _root_.Computability.ComputableInPolyTime eLoop unaryUnit
        (fun q => q.2.length) := plen psnd
    let he1 : _root_.Computability.ComputableInPolyTime eLoop unaryUnit
        (fun q => (q.1.1.1.1.2.flatMap fun e => [e.1, e.2]).getD (2 * q.1.2) 0) :=
      (((hps.comp hflat).prodMk (pmul (pconst 2) hidx)).comp computableInPolyTime_uListGetRaw).of_eq
        fun q => uList_getD_filter_eq (q.1.1.1.1.2.flatMap fun e => [e.1, e.2]) (2 * q.1.2)
    let he2 : _root_.Computability.ComputableInPolyTime eLoop unaryUnit
        (fun q => (q.1.1.1.1.2.flatMap fun e => [e.1, e.2]).getD (2 * q.1.2 + 1) 0) :=
      (((hps.comp hflat).prodMk (padd (pmul (pconst 2) hidx) (pconst 1))).comp
        computableInPolyTime_uListGetRaw).of_eq
        fun q => uList_getD_filter_eq (q.1.1.1.1.2.flatMap fun e => [e.1, e.2]) (2 * q.1.2 + 1)
    let hnext := ComputableInPolyTime.ite (peq he1 hu)
      (hmin hacc (hgetDRaw hrep he2 hV))
      (ComputableInPolyTime.ite (peq he2 hu) (hmin hacc (hgetDRaw hrep he1 hV)) hacc)
    have hstep : _root_.Computability.ComputableInPolyTime eLoop (id : List Bool → List Bool)
        foldMinStep :=
      polyTime_list_replicate hnext (pconst true)
    have hbound : _root_.Computability.ComputableInPolyTime eArg unaryUnit
        (fun r : ((ℕ × List (ℕ × ℕ)) × List Bool) × ℕ => r.1.1.2.length) :=
      (pfst.comp (pfst.comp psnd)).comp hpsLen
    have hinit : _root_.Computability.ComputableInPolyTime eArg (id : List Bool → List Bool)
        (fun r : ((ℕ × List (ℕ × ℕ)) × List Bool) × ℕ => List.replicate r.1.1.1 true) :=
      polyTime_list_replicate (pfst.comp (pfst.comp pfst)) (pconst true)
    have hiter := hbound.iterate_unary hinit hstep Polynomial.X fun r j hj => by
      have hlen := foldMin_eq_iterUnary r.1.1.1 r.1.2 r.2 r.1.1.2 j hj
      have hle := foldMin_le_init r.1.1.1 (decodeUList r.1.2) r.2 (r.1.1.2.take j) r.1.1.1
      have hr : r.1.1.1 ≤ (eArg r).length := by
        simp [eArg, eStep, eP, unaryUnit_def]; omega
      simpa only [Polynomial.eval_X, hlen] using hle.trans hr
    exact (plen hiter).of_eq fun r => by
      have hlen := foldMin_eq_iterUnary r.1.1.1 r.1.2 r.2 r.1.1.2 r.1.1.2.length le_rfl
      simpa [List.take_length] using hlen
  have hrepStepRaw : _root_.Computability.ComputableInPolyTime eStep (id : List Bool → List Bool)
      (fun q : (ℕ × List (ℕ × ℕ)) × List Bool => uList (repStep q.1.1 q.1.2 (decodeUList q.2)))
        := by
    have hval : _root_.Computability.ComputableInPolyTime eArg unaryUnit
        (fun r : ((ℕ × List (ℕ × ℕ)) × List Bool) × ℕ =>
          min ((decodeUList r.1.2).getD r.2 r.1.1.1)
            (foldMin r.1.1.1 (decodeUList r.1.2) r.2 r.1.1.2 r.1.1.1)) :=
      hmin (hgetDRaw (pfst.comp psnd) psnd (pfst.comp (pfst.comp pfst))) hfold
    have hblk : _root_.Computability.ComputableInPolyTime eArg (id : List Bool → List Bool)
        (fun r : ((ℕ × List (ℕ × ℕ)) × List Bool) × ℕ =>
          List.replicate
            (min ((decodeUList r.1.2).getD r.2 r.1.1.1)
              (foldMin r.1.1.1 (decodeUList r.1.2) r.2 r.1.1.2 r.1.1.1)) true ++ [false]) :=
      papp (polyTime_list_replicate hval (pconst true)) (pconst [false])
    exact ((pfst.comp pfst).build_flatMap_bool hblk).of_eq fun q => by
      simp [uList, repStep, foldMin, List.flatMap_map]
  have hinitRange : _root_.Computability.ComputableInPolyTime eP (id : List Bool → List Bool)
      (fun p : ℕ × List (ℕ × ℕ) => uList (List.range p.1)) := by
    have hblk : _root_.Computability.ComputableInPolyTime (encodeProdList eP unaryUnit)
        (id : List Bool → List Bool) (fun q : (ℕ × List (ℕ × ℕ)) × ℕ =>
          List.replicate q.2 true ++ [false]) :=
      papp (polyTime_list_replicate psnd (pconst true)) (pconst [false])
    exact (pfst.build_flatMap_bool hblk).of_eq fun p => by
      simp [uList]
  let outerStep : ((ℕ × List (ℕ × ℕ)) × ℕ) × List Bool → List Bool :=
    fun q => uList (repStep q.1.1.1 q.1.1.2 (decodeUList q.2))
  have houter_inv : ∀ (p : ℕ × List (ℕ × ℕ)) (k : ℕ),
      iterUnary outerStep (fun x => uList (List.range x.1)) p k =
        uList ((repStep p.1 p.2)^[k] (List.range p.1)) := by
    intro p k
    induction k with
    | zero => simp [iterUnary_zero]
    | succ k ih =>
      rw [iterUnary_succ, ih, Function.iterate_succ_apply']
      simp [outerStep, decodeUList_uList]
  have houterStep : _root_.Computability.ComputableInPolyTime
      (encodeProdList (encodeProdList eP unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool) outerStep :=
    ((pfst.comp pfst).prodMk psnd).comp hrepStepRaw
  have hiter := pfst.iterate_unary hinitRange houterStep (Polynomial.X * (Polynomial.X +
    Polynomial.C 1))
    fun p j _ => by
      rw [houter_inv p j]
      rcases uList_repIter_inv p.1 p.2 j with ⟨hlen, hle⟩
      have hp : p.1 ≤ (eP p).length := by
        simp [eP, unaryUnit_def]
      refine le_trans (length_uList_le _ hle) ?_
      rw [hlen]
      simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      exact Nat.mul_le_mul hp (Nat.add_le_add_right hp 1)
  have huListRes : _root_.Computability.ComputableInPolyTime eP uList
      (fun p : ℕ × List (ℕ × ℕ) => repList p.1 p.2) :=
    computableInPolyTime_of_encode_eq hiter fun p => by
      rw [houter_inv p p.1]; rfl
  have hbridge : PaperLib.Computability.HasCslibEncoding uList (encList encUnary) :=
    PaperLib.Computability.HasCslibEncoding.of_unaryTokenList fun _ => rfl
  exact huListRes.comp hbridge.to_cslib

/-- Polynomial-time computability of `repList` from the framed-list pair encoding
`encPair encUnary (encList (encPair encUnary encUnary))` to `encList encUnary`. -/
theorem computableInPolyTime_repList_encPair :
    MultiTapePolyTime (fun p : ℕ × List (ℕ × ℕ) => repList p.1 p.2)
      (encPair encUnary (encList (encPair encUnary encUnary))) (encList encUnary) := by
  let encE := encPair encUnary encUnary
  let encEL := encList encE
  have hBrEL : HasCslibEncoding (fun ps : List (ℕ × ℕ) => encodeFramedBoolLists (ps.map encE))
      encEL :=
    HasCslibEncoding.of_framedList fun ps => by simp [encodeFramedBoolLists_def, List.flatMap_map]
  have hBrE : HasCslibEncoding (encodeProdList unaryUnit unaryUnit) encE :=
    instHasCslibEncodingProd
  have hF : ComputableInPolyTime encEL encodeFramedBoolLists
      (fun ps : List (ℕ × ℕ) => ps.map encE) :=
    computableInPolyTime_of_encode_eq hBrEL.of_cslib fun _ => rfl
  have hLen : ComputableInPolyTime encEL unaryUnit (fun ps : List (ℕ × ℕ) => ps.length) :=
    (hF.comp computableInPolyTime_framedBoolLists_length).of_eq fun ps => by simp
  have hGet : ComputableInPolyTime (encodeProdList encEL unaryUnit) encE
      (fun q : List (ℕ × ℕ) × ℕ => q.1.getD q.2 (0, 0)) :=
    computableInPolyTime_of_encode_eq
      (ComputableInPolyTime.ite (plt psnd (pfst.comp hLen))
        (((pfst.comp hF).prodMk psnd).comp computableInPolyTime_framedBoolLists_getD)
        (pconst (encE (0, 0)))) fun q => by
      dsimp only [Function.comp_apply, id_eq]
      by_cases h : q.2 < q.1.length
      · simp only [h, decide_true, ↓reduceIte]
        rw [List.getD_eq_getElem _ _ h, List.getD_eq_getElem _ _ (by simp [h]), List.getElem_map]
      · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [List.getD_eq_default _ _ (Nat.le_of_not_lt h)]
  have hE1 : ComputableInPolyTime (encodeProdList encEL unaryUnit) unaryUnit
      (fun q : List (ℕ × ℕ) × ℕ => (q.1.getD q.2 (0, 0)).1) := hGet.comp (hBrE.of_cslib.comp pfst)
  have hE2 : ComputableInPolyTime (encodeProdList encEL unaryUnit) unaryUnit
      (fun q : List (ℕ × ℕ) × ℕ => (q.1.getD q.2 (0, 0)).2) := hGet.comp (hBrE.of_cslib.comp psnd)
  have hBlk : ComputableInPolyTime (encodeProdList encEL unaryUnit) (id : List Bool → List Bool)
      (fun q : List (ℕ × ℕ) × ℕ =>
        List.replicate (q.1.getD q.2 (0, 0)).1 true ++ [false] ++
          List.replicate (q.1.getD q.2 (0, 0)).2 true ++ [false]) :=
    papp (papp (papp (polyTime_list_replicate hE1 (pconst true)) (pconst [false]))
      (polyTime_list_replicate hE2 (pconst true))) (pconst [false])
  have hConv : ComputableInPolyTime encEL encUnaryPairList (id : List (ℕ × ℕ) → List (ℕ × ℕ)) :=
    computableInPolyTime_of_encode_eq (hLen.build_flatMap_bool hBlk) fun ps => by
      change uList (ps.flatMap fun e => [e.1, e.2]) =
        (List.range ps.length).flatMap fun i =>
          List.replicate (ps.getD i (0, 0)).1 true ++ [false] ++
            List.replicate (ps.getD i (0, 0)).2 true ++ [false]
      induction ps with
      | nil => simp [uList]
      | cons e es ih =>
        simp only [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
          List.cons_append, List.nil_append, uList_cons, List.getD_cons_zero, List.getD_cons_succ,
          List.append_assoc] at ih ⊢
        rw [← ih]
  have hBrIn : HasCslibEncoding (encodeProdList unaryUnit encEL) (encPair encUnary encEL) :=
    @instHasCslibEncodingProd _ _ _ _ _ _ _ _ _ _ instHasCslibEncodingUnary
      (instHasCslibEncodingEmb encEL)
  exact (hBrIn.of_cslib.comp (pfst.prodMk (psnd.comp hConv))).comp computableInPolyTime_repList

/-! ### Reusable `MultiTapePolyTime` combinators over `encPair`/`encList`/`encUnary`/`encBits` -/

namespace PolyEnc

private theorem frameBits_raw :
    ComputableInPolyTime (id : List Bool → List Bool) id frameBits := by
  have hblk : ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit)
      (id : List Bool → List Bool) (fun q : List Bool × ℕ => [true, q.1.getD q.2 false]) :=
    polyTime_list_cons (pconst true) (polyTime_list_cons (pget_d pfst psnd) (pconst []))
  exact (papp ((plen (computableInPolyTime_id _)).build_flatMap_bool hblk)
    (pconst [false])).of_eq fun w => by
      simp only [frameBits, id_eq]; congr 1
      induction w with
      | nil => simp
      | cons b bs ih =>
        rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
          List.flatMap_cons]; simpa using congrArg ([true, b] ++ ·) ih

private theorem listBridge {α : Type} (eA : α ↪ List Bool) :
    HasCslibEncoding (fun xs : List α => encodeFramedBoolLists (xs.map eA)) (encList eA) :=
  HasCslibEncoding.of_framedList fun xs => by simp [encodeFramedBoolLists_def, List.flatMap_map]

/-- Re-encode a `MultiTapePolyTime` map into its raw `List Bool` encoding. -/
theorem toRaw {α β : Type} {eA : α ↪ List Bool} {eB : β ↪ List Bool} {f : α → β}
    (hf : MultiTapePolyTime f eA eB) :
    ComputableInPolyTime eA (id : List Bool → List Bool) (fun x => eB (f x)) :=
  computableInPolyTime_of_encode_eq hf fun _ => rfl

/-- Identity function is `MultiTapePolyTime`. -/
theorem id {α : Type} (eA : α ↪ List Bool) :
    MultiTapePolyTime (_root_.id : α → α) eA eA := computableInPolyTime_id eA

/-- First projection from `encPair` is `MultiTapePolyTime`. -/
theorem fst {α β : Type} (eA : α ↪ List Bool) (eB : β ↪ List Bool) :
    MultiTapePolyTime (Prod.fst : α × β → α) (encPair eA eB) eA :=
  (instHasCslibEncodingProd (ea := fun a => eA a) (eb := fun b => eB b)).of_cslib.comp pfst

/-- Second projection from `encPair` is `MultiTapePolyTime`. -/
theorem snd {α β : Type} (eA : α ↪ List Bool) (eB : β ↪ List Bool) :
    MultiTapePolyTime (Prod.snd : α × β → β) (encPair eA eB) eB :=
  (instHasCslibEncodingProd (ea := fun a => eA a) (eb := fun b => eB b)).of_cslib.comp psnd

/-- Pairing into `encPair` is `MultiTapePolyTime`. -/
theorem prod {α β γ : Type} {eA : α ↪ List Bool} {eB : β ↪ List Bool}
    {eC : γ ↪ List Bool} {f : α → β} {g : α → γ}
    (hf : MultiTapePolyTime f eA eB) (hg : MultiTapePolyTime g eA eC) :
    MultiTapePolyTime (fun x => (f x, g x)) eA (encPair eB eC) :=
  (hf.prodMk hg).comp
    (instHasCslibEncodingProd (ea := fun b => eB b) (eb := fun c => eC c)).to_cslib

/-- Constant functions are `MultiTapePolyTime`. -/
theorem const {α β : Type} {eA : α ↪ List Bool} {eB : β ↪ List Bool} (b : β) :
    MultiTapePolyTime (fun _ : α => b) eA eB := pconst b

/-- Boolean branching preserves `MultiTapePolyTime`. -/
theorem ite {α β : Type} {eA : α ↪ List Bool} {eB : β ↪ List Bool}
    {c : α → Bool} {t e : α → β} (hc : MultiTapePolyTime c eA encBool)
    (ht : MultiTapePolyTime t eA eB) (he : MultiTapePolyTime e eA eB) :
    MultiTapePolyTime (fun x => if c x then t x else e x) eA eB :=
  ComputableInPolyTime.ite (hc.comp instHasCslibEncodingBool.of_cslib) ht he

/-- Boolean negation preserves `MultiTapePolyTime`. -/
theorem bnot {α : Type} {eA : α ↪ List Bool} {f : α → Bool}
    (hf : MultiTapePolyTime f eA encBool) : MultiTapePolyTime (fun x => !f x) eA encBool :=
  (hf.comp instHasCslibEncodingBool.of_cslib).not.comp instHasCslibEncodingBool.to_cslib

/-- Boolean conjunction preserves `MultiTapePolyTime`. -/
theorem band {α : Type} {eA : α ↪ List Bool} {f g : α → Bool}
    (hf : MultiTapePolyTime f eA encBool) (hg : MultiTapePolyTime g eA encBool) :
    MultiTapePolyTime (fun x => f x && g x) eA encBool :=
  ((hf.comp instHasCslibEncodingBool.of_cslib).and
    (hg.comp instHasCslibEncodingBool.of_cslib)).comp instHasCslibEncodingBool.to_cslib

/-- Boolean disjunction preserves `MultiTapePolyTime`. -/
theorem bor {α : Type} {eA : α ↪ List Bool} {f g : α → Bool}
    (hf : MultiTapePolyTime f eA encBool) (hg : MultiTapePolyTime g eA encBool) :
    MultiTapePolyTime (fun x => f x || g x) eA encBool :=
  ((hf.comp instHasCslibEncodingBool.of_cslib).or
    (hg.comp instHasCslibEncodingBool.of_cslib)).comp instHasCslibEncodingBool.to_cslib

/-- Unary addition preserves `MultiTapePolyTime`. -/
theorem uadd {α : Type} {eA : α ↪ List Bool} {f g : α → ℕ}
    (hf : MultiTapePolyTime f eA encUnary) (hg : MultiTapePolyTime g eA encUnary) :
    MultiTapePolyTime (fun x => f x + g x) eA encUnary :=
  (padd (hf.comp instHasCslibEncodingUnary.of_cslib)
    (hg.comp instHasCslibEncodingUnary.of_cslib)).comp instHasCslibEncodingUnary.to_cslib

/-- Unary multiplication preserves `MultiTapePolyTime`. -/
theorem umul {α : Type} {eA : α ↪ List Bool} {f g : α → ℕ}
    (hf : MultiTapePolyTime f eA encUnary) (hg : MultiTapePolyTime g eA encUnary) :
    MultiTapePolyTime (fun x => f x * g x) eA encUnary :=
  (pmul (hf.comp instHasCslibEncodingUnary.of_cslib)
    (hg.comp instHasCslibEncodingUnary.of_cslib)).comp instHasCslibEncodingUnary.to_cslib

/-- Constant-exponent unary powering preserves `MultiTapePolyTime`. -/
theorem upow {α : Type} {eA : α ↪ List Bool} {f : α → ℕ}
    (hf : MultiTapePolyTime f eA encUnary) :
    ∀ k : ℕ, MultiTapePolyTime (fun x => f x ^ k) eA encUnary
  | 0 => (const 1).of_eq fun _ => by simp
  | k + 1 => (umul (upow hf k) hf).of_eq fun _ => (pow_succ _ _).symm

/-- Unary `<` comparison is `MultiTapePolyTime`. -/
theorem ult {α : Type} {eA : α ↪ List Bool} {f g : α → ℕ}
    (hf : MultiTapePolyTime f eA encUnary) (hg : MultiTapePolyTime g eA encUnary) :
    MultiTapePolyTime (fun x => decide (f x < g x)) eA encBool :=
  (plt (hf.comp instHasCslibEncodingUnary.of_cslib)
    (hg.comp instHasCslibEncodingUnary.of_cslib)).comp instHasCslibEncodingBool.to_cslib

/-- Unary `≤` comparison is `MultiTapePolyTime`. -/
theorem ule {α : Type} {eA : α ↪ List Bool} {f g : α → ℕ}
    (hf : MultiTapePolyTime f eA encUnary) (hg : MultiTapePolyTime g eA encUnary) :
    MultiTapePolyTime (fun x => decide (f x ≤ g x)) eA encBool :=
  (ple (hf.comp instHasCslibEncodingUnary.of_cslib)
    (hg.comp instHasCslibEncodingUnary.of_cslib)).comp instHasCslibEncodingBool.to_cslib

/-- Unary `=` comparison is `MultiTapePolyTime`. -/
theorem ueq {α : Type} {eA : α ↪ List Bool} {f g : α → ℕ}
    (hf : MultiTapePolyTime f eA encUnary) (hg : MultiTapePolyTime g eA encUnary) :
    MultiTapePolyTime (fun x => decide (f x = g x)) eA encBool :=
  (peq (hf.comp instHasCslibEncodingUnary.of_cslib)
    (hg.comp instHasCslibEncodingUnary.of_cslib)).comp instHasCslibEncodingBool.to_cslib

/-- Indexing into a bit-vector (`encBits`) at a unary index is `MultiTapePolyTime`. -/
theorem bitsGetD {α : Type} {eA : α ↪ List Bool} {f : α → List Bool} {i : α → ℕ}
    (hf : MultiTapePolyTime f eA encBits) (hi : MultiTapePolyTime i eA encUnary) :
    MultiTapePolyTime (fun x => (f x).getD (i x) false) eA encBool :=
  (pget_d (toRaw hf) (hi.comp instHasCslibEncodingUnary.of_cslib)).comp
    instHasCslibEncodingBool.to_cslib

/-- Length of a framed list (`encList`) is `MultiTapePolyTime`. -/
theorem listLen {α : Type} (eA : α ↪ List Bool) :
    MultiTapePolyTime (List.length : List α → ℕ) (encList eA) encUnary :=
  ((listBridge eA).of_cslib.comp
    (computableInPolyTime_reencode_along computableInPolyTime_framedBoolLists_length
      (List.map eA) (fun _ => rfl) fun xs => by simp)).comp instHasCslibEncodingUnary.to_cslib

/-- Indexed access `getD` into a framed list (`encList`) is `MultiTapePolyTime`. -/
theorem listGetD {γ α : Type} {eIn : γ ↪ List Bool} {eA : α ↪ List Bool}
    {L : γ → List α} {i : γ → ℕ}
    (hL : MultiTapePolyTime L eIn (encList eA)) (hi : MultiTapePolyTime i eIn encUnary) (d : α) :
    MultiTapePolyTime (fun x => (L x).getD (i x) d) eIn eA := by
  have hF : ComputableInPolyTime eIn encodeFramedBoolLists (fun x => (L x).map eA) :=
    computableInPolyTime_of_encode_eq (hL.comp (listBridge eA).of_cslib) fun _ => rfl
  exact computableInPolyTime_of_encode_eq
    (ComputableInPolyTime.ite (plt (hi.comp instHasCslibEncodingUnary.of_cslib)
        ((hL.comp (listLen eA)).comp instHasCslibEncodingUnary.of_cslib))
      ((hF.prodMk (hi.comp instHasCslibEncodingUnary.of_cslib)).comp
        computableInPolyTime_framedBoolLists_getD) (pconst (eA d))) fun x => by
      dsimp only [Function.comp_apply, id_eq]
      by_cases h : i x < (L x).length <;> simp [h, List.getD_eq_getElem?_getD]

/-- Indexed access `getD` into `List ℕ` with a computed fallback is `MultiTapePolyTime`. -/
theorem listGetDVar {γ : Type} {eIn : γ ↪ List Bool} {L : γ → List ℕ} {i d : γ → ℕ}
    (hL : MultiTapePolyTime L eIn (encList encUnary))
    (hi : MultiTapePolyTime i eIn encUnary) (hd : MultiTapePolyTime d eIn encUnary) :
    MultiTapePolyTime (fun x => (L x).getD (i x) (d x)) eIn encUnary :=
  (ite (ult hi (hL.comp (listLen encUnary))) (listGetD hL hi 0) hd).of_eq fun _ =>
    (getD_nat_eq_ite _ _ _).symm

/-- `List.headD` on a framed list is `MultiTapePolyTime`. -/
theorem listHeadD {γ α : Type} {eIn : γ ↪ List Bool} {eA : α ↪ List Bool}
    {L : γ → List α} (hL : MultiTapePolyTime L eIn (encList eA)) (d : α) :
    MultiTapePolyTime (fun x => (L x).headD d) eIn eA :=
  (listGetD hL (const 0) d).of_eq fun x => by cases L x <;> rfl

/-- `List.isEmpty` on a framed list is `MultiTapePolyTime`. -/
theorem listIsEmpty {γ α : Type} {eIn : γ ↪ List Bool} {eA : α ↪ List Bool}
    {L : γ → List α} (hL : MultiTapePolyTime L eIn (encList eA)) :
    MultiTapePolyTime (fun x => (L x).isEmpty) eIn encBool :=
  (ueq (hL.comp (listLen eA)) (const 0)).of_eq fun x => by cases h : L x <;> simp [h]

/-- `List.range` in unary is `MultiTapePolyTime`. -/
theorem listRange {γ : Type} {eIn : γ ↪ List Bool} {n : γ → ℕ}
    (hn : MultiTapePolyTime n eIn encUnary) :
    MultiTapePolyTime (fun x => List.range (n x)) eIn (encList encUnary) :=
  (computableInPolyTime_of_encode_eq
    (computableInPolyTime_framedBoolLists_build (hn.comp instHasCslibEncodingUnary.of_cslib)
      (psnd.comp
        (computableInPolyTime_of_encode_eq instHasCslibEncodingUnary.to_cslib fun _ => rfl)))
    (ec := fun xs : List ℕ => encodeFramedBoolLists (xs.map encUnary)) fun _ => rfl).comp
    (listBridge encUnary).to_cslib

/-- `List.map` over a framed list with an ambient input context is `MultiTapePolyTime`. -/
theorem listMap {γ α β : Type} {eIn : γ ↪ List Bool} {eA : α ↪ List Bool}
    {eB : β ↪ List Bool} {L : γ → List α} {f : γ × α → β}
    (hL : MultiTapePolyTime L eIn (encList eA))
    (hf : MultiTapePolyTime f (encPair eIn eA) eB) :
    MultiTapePolyTime (fun x => (L x).map fun a => f (x, a)) eIn (encList eB) := by
  by_cases hα : Nonempty α
  · obtain ⟨d⟩ := hα
    have hLen := (hL.comp (listLen eA)).comp instHasCslibEncodingUnary.of_cslib
    have hGet := listGetD ((fst eIn encUnary).comp hL) (snd eIn encUnary) d
    have hFrm := (((instHasCslibEncodingProd (ea := fun x => eIn x) (eb := unaryUnit)).to_cslib.comp
      (prod (fst eIn encUnary) hGet)).comp (toRaw hf)).comp frameBits_raw
    exact computableInPolyTime_of_encode_eq (hLen.build_flatMap_bool hFrm) fun x => by
      dsimp only [Function.comp_apply, id_eq]
      have hAux : ∀ (l : List α) (g : α → β), encList eB (l.map g) =
          (List.range l.length).flatMap fun i => frameBits (eB (g (l.getD i d))) := fun l g => by
        induction l with
        | nil => simp [encList_nil]
        | cons a as ih =>
          rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
          simp [encList_cons, ih]
      exact hAux (L x) (fun a => f (x, a))
  · exact (const []).of_eq fun x => by
      cases h : L x with
      | nil => rfl
      | cons a _ => exact False.elim (hα ⟨a⟩)

/-- `List.filter` over a framed list with an ambient input context is `MultiTapePolyTime`. -/
theorem listFilter {γ α : Type} {eIn : γ ↪ List Bool} {eA : α ↪ List Bool}
    {L : γ → List α} {p : γ × α → Bool}
    (hL : MultiTapePolyTime L eIn (encList eA))
    (hp : MultiTapePolyTime p (encPair eIn eA) encBool) :
    MultiTapePolyTime (fun x => (L x).filter fun a => p (x, a)) eIn (encList eA) := by
  by_cases hα : Nonempty α
  · obtain ⟨d⟩ := hα
    have hLen := (hL.comp (listLen eA)).comp instHasCslibEncodingUnary.of_cslib
    have hGet := listGetD ((fst eIn encUnary).comp hL) (snd eIn encUnary) d
    have hIdx := (instHasCslibEncodingProd (ea := fun x => eIn x) (eb := unaryUnit)).to_cslib.comp
      (prod (fst eIn encUnary) hGet)
    have hCond := (hIdx.comp hp).comp instHasCslibEncodingBool.of_cslib
    have hFrm := ((instHasCslibEncodingProd (ea := fun x => eIn x) (eb := unaryUnit)).to_cslib.comp
      (toRaw hGet)).comp frameBits_raw
    exact computableInPolyTime_of_encode_eq
      (hLen.build_flatMap_bool (ComputableInPolyTime.ite hCond hFrm (pconst []))) fun x => by
        dsimp only [Function.comp_apply, id_eq]
        have hAux : ∀ (l : List α) (q : α → Bool), encList eA (l.filter q) =
            (List.range l.length).flatMap fun i =>
              if q (l.getD i d) then frameBits (eA (l.getD i d)) else [] := fun l q => by
          induction l with
          | nil => simp [encList_nil]
          | cons a as ih =>
            rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
            simp only [List.filter_cons, List.getD_cons_zero, List.getD_cons_succ]
            cases q a <;> simp [encList_cons, ih]
        exact hAux (L x) (fun a => p (x, a))
  · exact (const []).of_eq fun x => by
      cases h : L x with
      | nil => rfl
      | cons a _ => exact False.elim (hα ⟨a⟩)

/-- `List.any` over a framed list with an ambient input context is `MultiTapePolyTime`. -/
theorem listAny {γ α : Type} {eIn : γ ↪ List Bool} {eA : α ↪ List Bool}
    {L : γ → List α} {p : γ × α → Bool}
    (hL : MultiTapePolyTime L eIn (encList eA))
    (hp : MultiTapePolyTime p (encPair eIn eA) encBool) :
    MultiTapePolyTime (fun x => (L x).any fun a => p (x, a)) eIn encBool := by
  by_cases hα : Nonempty α
  · obtain ⟨d⟩ := hα
    have hLen := (hL.comp (listLen eA)).comp instHasCslibEncodingUnary.of_cslib
    have hGet := listGetD ((fst eIn encUnary).comp hL) (snd eIn encUnary) d
    have hPred := (((instHasCslibEncodingProd (ea := fun x => eIn x)
      (eb := unaryUnit)).to_cslib.comp (prod (fst eIn encUnary) hGet)).comp hp).comp
      instHasCslibEncodingBool.of_cslib
    exact ((hLen.exists_lt hPred).of_eq fun x => by
      dsimp only [Function.comp_apply]
      have hAux : ∀ (l : List α) (q : α → Bool),
          (List.range l.length).any (fun i => q (l.getD i d)) = l.any q := fun l q => by
        induction l with
        | nil => rfl
        | cons a as ih =>
          rw [List.length_cons, List.range_succ_eq_map, List.any_cons, List.any_map]
          simpa [Function.comp_def] using congrArg (q a || ·) ih
      exact hAux (L x) (fun a => p (x, a))).comp instHasCslibEncodingBool.to_cslib
  · exact (const false).of_eq fun x => by
      cases h : L x with
      | nil => rfl
      | cons a _ => exact False.elim (hα ⟨a⟩)

/-- `List.all` over a framed list with an ambient input context is `MultiTapePolyTime`. -/
theorem listAll {γ α : Type} {eIn : γ ↪ List Bool} {eA : α ↪ List Bool}
    {L : γ → List α} {p : γ × α → Bool}
    (hL : MultiTapePolyTime L eIn (encList eA))
    (hp : MultiTapePolyTime p (encPair eIn eA) encBool) :
    MultiTapePolyTime (fun x => (L x).all fun a => p (x, a)) eIn encBool :=
  (bnot (listAny hL (bnot hp))).of_eq fun x => by
    induction L x with
    | nil => rfl
    | cons a as ih => cases p (x, a) <;> simp [ih]

/-- Building a bit-vector (`encBits`) by mapping a predicate over `List.range` is
`MultiTapePolyTime`. -/
theorem rangeBits {γ : Type} {eIn : γ ↪ List Bool} {n : γ → ℕ} {p : γ × ℕ → Bool}
    (hn : MultiTapePolyTime n eIn encUnary)
    (hp : MultiTapePolyTime p (encPair eIn encUnary) encBool) :
    MultiTapePolyTime (fun x => (List.range (n x)).map fun i => p (x, i)) eIn encBits := by
  have hN := hn.comp instHasCslibEncodingUnary.of_cslib
  have hP := ((instHasCslibEncodingProd (ea := fun x => eIn x) (eb := unaryUnit)).to_cslib.comp
    hp).comp instHasCslibEncodingBool.of_cslib
  have hBlk : ComputableInPolyTime (encodeProdList eIn unaryUnit)
      (_root_.id : List Bool → List Bool) (fun q => [p q]) := polyTime_list_cons hP (pconst [])
  exact computableInPolyTime_of_encode_eq (hN.build_flatMap_bool hBlk) fun x => by
    change (List.range (n x)).map (fun i => p (x, i)) =
      (List.range (n x)).flatMap fun i => [p (x, i)]
    induction List.range (n x) with
    | nil => rfl
    | cons a as ih => simp [ih]

/-- Mapping a fixed finite list of `MultiTapePolyTime` functions into `encList` is
`MultiTapePolyTime`. -/
theorem mapConst {γ ι β : Type} {eIn : γ ↪ List Bool} {eB : β ↪ List Bool}
    (l : List ι) {f : ι → γ → β} (hf : ∀ a ∈ l, MultiTapePolyTime (f a) eIn eB) :
    MultiTapePolyTime (fun x => l.map fun a => f a x) eIn (encList eB) := by
  induction l with
  | nil => exact const []
  | cons a as ih =>
    have ha := (toRaw (hf a List.mem_cons_self)).comp frameBits_raw
    have htl := toRaw (ih fun b hb => hf b (List.mem_cons_of_mem _ hb))
    exact computableInPolyTime_of_encode_eq (papp ha htl) fun _ => by simp [encList_cons]

/-- Flattening a fixed finite list of `MultiTapePolyTime` list-valued functions is
`MultiTapePolyTime`. -/
theorem flattenConst {γ ι β : Type} {eIn : γ ↪ List Bool} {eB : β ↪ List Bool}
    (l : List ι) {f : ι → γ → List β} (hf : ∀ a ∈ l, MultiTapePolyTime (f a) eIn (encList eB)) :
    MultiTapePolyTime (fun x => (l.map fun a => f a x).flatten) eIn (encList eB) := by
  induction l with
  | nil => exact const []
  | cons a as ih =>
    have hApp : ∀ l₁ l₂ : List β, encList eB (l₁ ++ l₂) = encList eB l₁ ++ encList eB l₂ := by
      intro l₁ l₂; induction l₁ with
      | nil => simp [encList_nil] | cons b bs ihb => simp [encList_cons, ihb, List.append_assoc]
    exact computableInPolyTime_of_encode_eq
      (papp (toRaw (hf a List.mem_cons_self))
        (toRaw (ih fun b hb => hf b (List.mem_cons_of_mem _ hb)))) fun _ => by
          dsimp only [id_eq]; simp [hApp]

/-- Summing a fixed finite list of `MultiTapePolyTime` unary functions is `MultiTapePolyTime`. -/
theorem sumConst {γ ι : Type} {eIn : γ ↪ List Bool} (l : List ι) {f : ι → γ → ℕ}
    (hf : ∀ a ∈ l, MultiTapePolyTime (f a) eIn encUnary) :
    MultiTapePolyTime (fun x => (l.map fun a => f a x).sum) eIn encUnary := by
  induction l with
  | nil => exact const 0
  | cons a as ih =>
    exact (uadd (hf a List.mem_cons_self)
      (ih fun b hb => hf b (List.mem_cons_of_mem _ hb))).of_eq fun _ => by simp

/-- Disjunction (`List.any`) over a fixed finite list of `MultiTapePolyTime` predicates is
`MultiTapePolyTime`. -/
theorem anyConst {γ ι : Type} {eIn : γ ↪ List Bool} (l : List ι)
    {f : ι → γ → Bool} (hf : ∀ a ∈ l, MultiTapePolyTime (f a) eIn encBool) :
    MultiTapePolyTime (fun x => l.any fun a => f a x) eIn encBool := by
  induction l with
  | nil => exact const false
  | cons a as ih =>
    exact bor (hf a List.mem_cons_self) (ih fun b hb => hf b (List.mem_cons_of_mem _ hb))

/-- Conjunction (`List.all`) over a fixed finite list of `MultiTapePolyTime` predicates is
`MultiTapePolyTime`. -/
theorem allConst {γ ι : Type} {eIn : γ ↪ List Bool} (l : List ι)
    {f : ι → γ → Bool} (hf : ∀ a ∈ l, MultiTapePolyTime (f a) eIn encBool) :
    MultiTapePolyTime (fun x => l.all fun a => f a x) eIn encBool := by
  induction l with
  | nil => exact const true
  | cons a as ih =>
    exact band (hf a List.mem_cons_self) (ih fun b hb => hf b (List.mem_cons_of_mem _ hb))

end PolyEnc

end PCSP

end Computability

end PaperLib
