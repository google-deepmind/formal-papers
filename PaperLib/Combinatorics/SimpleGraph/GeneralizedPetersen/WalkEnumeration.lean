module

public import PaperLib.Combinatorics.SimpleGraph.GeneralizedPetersen.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Simple-Path and Planar-Lift Walk Enumeration for Generalized Petersen Graphs

Fixed-length simple-path counting and $7$-step planar-lift literal factoring for
`SimpleGraph.generalizedPetersenGraph n k`: `SimpleGraph.SimplePathTuple` (isomorphism and
reversal invariance), planar-lift traces and `SimpleGraph.GPValidDirs`, pruned/unpruned path
counting (`SimpleGraph.gpCountPathsAux`, `SimpleGraph.card_simplePathTuple_eq_gpCountPathsAux`),
and $7$-step symbolic literal evaluation (`SimpleGraph.gpEvalLit_eq_countPathsAux_7`).

## References

* Yousef Bagheri, Alireza Moghadamfar, Farzaneh Ramezani, *Concerning Some Properties of Signed
  Graphs Associated With Specific Graphs*, arXiv:1909.06819 (2019) (source licensed under CC BY
  4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Injective Simple-Path Tuples -/

section SimplePathTuples

/-- Injective `m`-step walks (simple paths) from `u` to `v` in `G` as maps `Fin (m + 1) → V`. -/
@[expose]
def SimplePathTuple {V : Type*} (G : SimpleGraph V) (u v : V) (m : ℕ) : Type _ :=
  {xs : Fin (m + 1) → V //
    xs 0 = u ∧ xs (Fin.last m) = v ∧ Function.Injective xs ∧
      ∀ i : Fin m, G.Adj (xs i.castSucc) (xs i.succ)}

/-- Fintype instance for `SimpleGraph.SimplePathTuple` over any finite vertex type. -/
noncomputable instance instFintypeSimplePathTuple {V : Type*} (G : SimpleGraph V)
    [Fintype V] (u v : V) (m : ℕ) : Fintype (SimplePathTuple G u v m) := by
  classical exact Subtype.fintype _

private def simplePathTupleMapIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (u v : V) (m : ℕ) :
    SimplePathTuple G u v m ≃ SimplePathTuple H (φ u) (φ v) m where
  toFun xs := ⟨φ ∘ xs.val, congrArg φ xs.property.1, congrArg φ xs.property.2.1,
    φ.injective.comp xs.property.2.2.1, fun i ↦ φ.map_adj_iff.mpr (xs.property.2.2.2 i)⟩
  invFun ys := ⟨φ.symm ∘ ys.val, (congrArg φ.symm ys.property.1).trans (φ.symm_apply_apply u),
    (congrArg φ.symm ys.property.2.1).trans (φ.symm_apply_apply v),
    φ.symm.injective.comp ys.property.2.2.1, fun i ↦ φ.symm.map_adj_iff.mpr (ys.property.2.2.2 i)⟩
  left_inv xs := Subtype.ext (funext fun i ↦ φ.symm_apply_apply (xs.val i))
  right_inv ys := Subtype.ext (funext fun i ↦ φ.apply_symm_apply (ys.val i))

private def simplePathTupleRev {V : Type*} (G : SimpleGraph V) (u v : V) (m : ℕ) :
    SimplePathTuple G u v m ≃ SimplePathTuple G v u m where
  toFun xs := ⟨xs.val ∘ Fin.rev, by simpa using xs.property.2.1, by simpa using xs.property.1,
    xs.property.2.2.1.comp Fin.rev_injective, fun i ↦ by
      simpa [Fin.rev_castSucc, Fin.rev_succ] using (xs.property.2.2.2 i.rev).symm⟩
  invFun ys := ⟨ys.val ∘ Fin.rev, by simpa using ys.property.2.1, by simpa using ys.property.1,
    ys.property.2.2.1.comp Fin.rev_injective, fun i ↦ by
      simpa [Fin.rev_castSucc, Fin.rev_succ] using (ys.property.2.2.2 i.rev).symm⟩
  left_inv xs := Subtype.ext (funext fun i ↦ congrArg xs.val (Fin.rev_rev i))
  right_inv ys := Subtype.ext (funext fun i ↦ congrArg ys.val (Fin.rev_rev i))

/-- A graph isomorphism `φ : G ≃g H` preserves simple-path tuple cardinalities. -/
theorem card_simplePathTuple_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [Fintype V] [Fintype W] (φ : G ≃g H) (u v : V) (m : ℕ) :
    Fintype.card (SimplePathTuple H (φ u) (φ v) m) = Fintype.card (SimplePathTuple G u v m) :=
  Fintype.card_congr (simplePathTupleMapIso φ u v m).symm

/-- Endpoint reversal preserves simple-path tuple cardinalities. -/
theorem card_simplePathTuple_comm {V : Type*} (G : SimpleGraph V) [Fintype V] (u v : V) (m : ℕ) :
    Fintype.card (SimplePathTuple G u v m) = Fintype.card (SimplePathTuple G v u m) :=
  Fintype.card_congr (simplePathTupleRev G u v m)

end SimplePathTuples

/-! ### 2. Planar-Lift Coordinates, Traces, and Valid Direction Sequences -/

section PlanarLift

/-- Single-step planar-lift transition on `(a, b, r) : ℤ × ℤ × Bool`. -/
@[expose]
def gpMove (st : ℤ × ℤ × Bool) (d : Fin 3) : ℤ × ℤ × Bool :=
  if d = 0 then (if st.2.2 then (st.1, st.2.1 + 1, true) else (st.1 + 1, st.2.1, false))
  else if d = 1 then (if st.2.2 then (st.1, st.2.1 - 1, true) else (st.1 - 1, st.2.1, false))
  else (st.1, st.2.1, !st.2.2)

/-- Returns `true` iff direction `d` immediately reverses direction `p`. -/
@[expose]
def gpIsBackDir (p d : Fin 3) : Bool :=
  (p == 0 && d == 1) || (p == 1 && d == 0) || (p == 2 && d == 2)

private lemma gpMove_isBackDir (st : ℤ × ℤ × Bool) (p d : Fin 3)
    (h : gpIsBackDir p d = true) : gpMove (gpMove st p) d = st := by
  rcases st with ⟨a, b, r⟩
  fin_cases p <;> fin_cases d <;> cases r <;> simp [gpMove, gpIsBackDir] at h ⊢

/-- Projection of a planar-lift state `(a, b, r)` to a vertex of `GP(n, k)`. -/
@[expose]
def gpEvalState (n k : ℕ) (st : ℤ × ℤ × Bool) : ZMod n ⊕ ZMod n :=
  if st.2.2 then .inr ((st.1 : ZMod n) + (st.2.1 : ZMod n) * (k : ZMod n))
  else .inl ((st.1 : ZMod n) + (st.2.1 : ZMod n) * (k : ZMod n))

/-- Outer-ring evaluation of `gpEvalState` at `(a, b, false)`. -/
@[simp]
theorem gpEvalState_false (n k : ℕ) (a b : ℤ) :
    gpEvalState n k (a, b, false) = .inl ((a : ZMod n) + (b : ZMod n) * (k : ZMod n)) := rfl

/-- Inner-ring evaluation of `gpEvalState` at `(a, b, true)`. -/
@[simp]
theorem gpEvalState_true (n k : ℕ) (a b : ℤ) :
    gpEvalState n k (a, b, true) = .inr ((a : ZMod n) + (b : ZMod n) * (k : ZMod n)) := rfl

/-- Single-step transition in direction `d : Fin 3` on vertices of `GP(n, k)`. -/
@[expose]
def gpStep (n k : ℕ) (d : Fin 3) (x : ZMod n ⊕ ZMod n) : ZMod n ⊕ ZMod n :=
  if d = 0 then
    match x with
    | .inl j => .inl (j + 1)
    | .inr j => .inr (j + (k : ZMod n))
  else if d = 1 then
    match x with
    | .inl j => .inl (j - 1)
    | .inr j => .inr (j - (k : ZMod n))
  else
    match x with
    | .inl j => .inr j
    | .inr j => .inl j

private lemma gpEvalState_gpMove (n k : ℕ) (st : ℤ × ℤ × Bool) (d : Fin 3) :
    gpEvalState n k (gpMove st d) = gpStep n k d (gpEvalState n k st) := by
  rcases st with ⟨a, b, r⟩
  fin_cases d <;> cases r <;> simp [gpMove, gpStep, gpEvalState] <;> ring

private lemma gp_adj_gpStep {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) (hnk : 2 * k < n)
    (d : Fin 3) (x : ZMod n ⊕ ZMod n) :
    (generalizedPetersenGraph n k).Adj x (gpStep n k d x) := by
  rcases x with a | a <;> fin_cases d <;>
    simp [gpStep, generalizedPetersenGraph_adj_outer_add hn,
      generalizedPetersenGraph_adj_outer_sub hn,
      generalizedPetersenGraph_adj_inner_add hk hnk,
      generalizedPetersenGraph_adj_inner_sub hk hnk]

private lemma gp_adj_iff_existsUnique_gpStep {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k)
    (hnk : 2 * k < n) (x y : ZMod n ⊕ ZMod n) :
    (generalizedPetersenGraph n k).Adj x y ↔ ∃! d : Fin 3, gpStep n k d x = y := by
  refine ⟨fun hadj ↦ ?_, fun ⟨d, hd, _⟩ ↦ hd ▸ gp_adj_gpStep hn hk hnk d x⟩
  rcases x with j | j
  · rw [← mem_neighborSet, neighborSet_generalizedPetersenGraph_inl hn j] at hadj
    rcases hadj with rfl | rfl | rfl
    · refine ⟨0, rfl, fun d hd ↦ ?_⟩; fin_cases d
      · rfl
      · have hd' : j - 1 = j + 1 := by simpa [gpStep] using hd
        exact absurd hd'.symm (zmod_add_one_ne_sub_one hn j)
      · simp [gpStep] at hd
    · refine ⟨1, rfl, fun d hd ↦ ?_⟩; fin_cases d
      · have hd' : j + 1 = j - 1 := by simpa [gpStep] using hd
        exact absurd hd' (zmod_add_one_ne_sub_one hn j)
      · rfl
      · simp [gpStep] at hd
    · refine ⟨2, rfl, fun d hd ↦ ?_⟩; fin_cases d <;> simp [gpStep] at hd ⊢
  · rw [← mem_neighborSet, neighborSet_generalizedPetersenGraph_inr hk hnk j] at hadj
    rcases hadj with rfl | rfl | rfl
    · refine ⟨0, rfl, fun d hd ↦ ?_⟩; fin_cases d
      · rfl
      · have hd' : j - (k : ZMod n) = j + (k : ZMod n) := by simpa [gpStep] using hd
        exact absurd hd'.symm (zmod_add_natCast_ne_sub_natCast hk hnk j)
      · simp [gpStep] at hd
    · refine ⟨1, rfl, fun d hd ↦ ?_⟩; fin_cases d
      · have hd' : j + (k : ZMod n) = j - (k : ZMod n) := by simpa [gpStep] using hd
        exact absurd hd' (zmod_add_natCast_ne_sub_natCast hk hnk j)
      · rfl
      · simp [gpStep] at hd
    · refine ⟨2, rfl, fun d hd ↦ ?_⟩; fin_cases d <;> simp [gpStep] at hd ⊢

/-- Planar-lift walk trace starting at `curr` along a length-`m` direction sequence `dirs`. -/
@[expose]
def gpTraceFrom (curr : ℤ × ℤ × Bool) :
    {m : ℕ} → (Fin m → Fin 3) → Fin (m + 1) → ℤ × ℤ × Bool
  | 0, _, _ => curr
  | _ + 1, dirs, i => Fin.cases curr
      (fun j ↦ gpTraceFrom (gpMove curr (dirs 0)) (fun t ↦ dirs t.succ) j) i

/-- Initial value of `gpTraceFrom` at index `0`. -/
@[simp]
theorem gpTraceFrom_zero (curr : ℤ × ℤ × Bool) {m : ℕ} (dirs : Fin m → Fin 3) :
    gpTraceFrom curr dirs 0 = curr := by
  cases m <;> rfl

private lemma gpTraceFrom_succ_head (curr : ℤ × ℤ × Bool) {m : ℕ} (dirs : Fin (m + 1) → Fin 3)
    (i : Fin (m + 1)) :
    gpTraceFrom curr dirs i.succ =
      gpTraceFrom (gpMove curr (dirs 0)) (fun t ↦ dirs t.succ) i := rfl

private lemma gpTraceFrom_succ_step :
    ∀ (m : ℕ) (curr : ℤ × ℤ × Bool) (dirs : Fin m → Fin 3) (i : Fin m),
      gpTraceFrom curr dirs i.succ = gpMove (gpTraceFrom curr dirs i.castSucc) (dirs i)
  | 0, _, _, i => i.elim0
  | m + 1, curr, dirs, i => by
    induction i using Fin.induction with
    | zero => rw [gpTraceFrom_succ_head, Fin.castSucc_zero, gpTraceFrom_zero, gpTraceFrom_zero]
    | succ j _ =>
      rw [gpTraceFrom_succ_head,
        gpTraceFrom_succ_step m (gpMove curr (dirs 0)) (fun t ↦ dirs t.succ) j]; rfl

private lemma gpTraceFrom_diff_bound :
    ∀ (m : ℕ) (curr : ℤ × ℤ × Bool) (dirs : Fin m → Fin 3) (i j : Fin (m + 1)), i ≤ j →
      ((gpTraceFrom curr dirs j).1 - (gpTraceFrom curr dirs i).1).natAbs +
      ((gpTraceFrom curr dirs j).2.1 - (gpTraceFrom curr dirs i).2.1).natAbs ≤
        (j : ℕ) - (i : ℕ)
  | 0, curr, dirs, i, j, _ => by
    rw [Fin.eq_zero i, Fin.eq_zero j]; simp
  | m + 1, curr, dirs, i, j, hij => by
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
    · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · simp
      · have ih := gpTraceFrom_diff_bound m (gpMove curr (dirs 0)) (fun t ↦ dirs t.succ) 0 j'
          (Fin.zero_le j')
        rw [gpTraceFrom_zero] at ih; rw [gpTraceFrom_zero, gpTraceFrom_succ_head]
        set st1 := gpMove curr (dirs 0)
        have hd3 : ∀ d : Fin 3, d = 0 ∨ d = 1 ∨ d = 2 := by decide
        have hstep : (st1.1 - curr.1).natAbs + (st1.2.1 - curr.2.1).natAbs ≤ 1 := by
          rcases curr with ⟨a, b, r⟩
          rcases hd3 (dirs 0) with h0 | h0 | h0 <;> cases r <;> simp [st1, gpMove, h0]
        have htri : ∀ x y z : ℤ, (x - z).natAbs ≤ (x - y).natAbs + (y - z).natAbs :=
          fun x y z ↦ by have hs := Int.natAbs_sub_le (x - y) (z - y); omega
        have htri1 := htri (gpTraceFrom st1 (fun t ↦ dirs t.succ) j').1 st1.1 curr.1
        have htri2 := htri (gpTraceFrom st1 (fun t ↦ dirs t.succ) j').2.1 st1.2.1 curr.2.1
        simp only [Fin.val_succ, Fin.val_zero, Nat.sub_zero] at ih ⊢; omega
    · obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr
        (Fin.ne_zero_of_lt (lt_of_lt_of_le (Fin.succ_pos i') hij))
      rw [gpTraceFrom_succ_head, gpTraceFrom_succ_head]
      have ih := gpTraceFrom_diff_bound m (gpMove curr (dirs 0)) (fun t ↦ dirs t.succ) i' j'
        (Fin.succ_le_succ_iff.mp hij)
      simpa only [Fin.val_succ, Nat.succ_sub_succ_eq_sub] using ih

/-- Planar-lift congruence predicate modulo `n`: `true` iff `n ∣ a + b * k`. -/
@[expose]
def gpRelMod (n k : ℕ) (a b : ℤ) : Bool :=
  (a + b * (k : ℤ)) % (n : ℤ) == 0

/-- The origin `(0, 0)` always satisfies `gpRelMod n k`. -/
@[simp]
theorem gpRelMod_zero (n k : ℕ) : gpRelMod n k 0 0 = true := by
  simp [gpRelMod]

/-- Sign symmetry `gpRelMod n k (-a) (-b) = gpRelMod n k a b`. -/
theorem gpRelMod_symm (n k : ℕ) (a b : ℤ) : gpRelMod n k (-a) (-b) = gpRelMod n k a b := by
  rw [Bool.eq_iff_iff]
  simp only [gpRelMod, beq_iff_eq, ← Int.dvd_iff_emod_eq_zero]
  rw [show -a + -b * (k : ℤ) = -(a + b * (k : ℤ)) by ring]
  exact dvd_neg

private lemma gpEvalState_eq_iff {n k : ℕ} (hn : 1 ≤ n) (st₁ st₂ : ℤ × ℤ × Bool) :
    gpEvalState n k st₁ = gpEvalState n k st₂ ↔
      st₁.2.2 = st₂.2.2 ∧ gpRelMod n k (st₂.1 - st₁.1) (st₂.2.1 - st₁.2.1) = true := by
  have : NeZero n := ⟨by omega⟩
  rcases st₁ with ⟨a₁, b₁, r₁⟩
  rcases st₂ with ⟨a₂, b₂, r₂⟩
  have hcast : ((a₂ - a₁ + (b₂ - b₁) * (k : ℤ) : ℤ) : ZMod n) =
      ((a₂ : ZMod n) + (b₂ : ZMod n) * (k : ZMod n)) -
        ((a₁ : ZMod n) + (b₁ : ZMod n) * (k : ZMod n)) := by
    push_cast; ring
  have hdiff : ((a₁ : ZMod n) + (b₁ : ZMod n) * (k : ZMod n) =
        (a₂ : ZMod n) + (b₂ : ZMod n) * (k : ZMod n)) ↔
      (a₂ - a₁ + (b₂ - b₁) * (k : ℤ)) % (n : ℤ) = 0 := by
    rw [eq_comm, ← sub_eq_zero, ← hcast, ZMod.intCast_zmod_eq_zero_iff_dvd,
      Int.dvd_iff_emod_eq_zero]
  cases r₁ <;> cases r₂
  · simpa [gpEvalState, gpRelMod] using hdiff
  · simp [gpEvalState]
  · simp [gpEvalState]
  · simpa [gpEvalState, gpRelMod] using hdiff

/-- Validity predicate on `m`-step direction sequences `dirs` relative to `rel`. -/
@[expose]
def GPValidDirs (rel : ℤ → ℤ → Bool) (startRing endRing : Bool) (endA endB : ℤ)
    {m : ℕ} (dirs : Fin m → Fin 3) : Prop :=
  (gpTraceFrom (0, 0, startRing) dirs (Fin.last m)).2.2 = endRing ∧
  rel ((gpTraceFrom (0, 0, startRing) dirs (Fin.last m)).1 - endA)
      ((gpTraceFrom (0, 0, startRing) dirs (Fin.last m)).2.1 - endB) = true ∧
  ∀ i j : Fin (m + 1), i < j →
    (gpTraceFrom (0, 0, startRing) dirs i).2.2 = (gpTraceFrom (0, 0, startRing) dirs j).2.2 →
    rel ((gpTraceFrom (0, 0, startRing) dirs j).1 - (gpTraceFrom (0, 0, startRing) dirs i).1)
        ((gpTraceFrom (0, 0, startRing) dirs j).2.1 -
          (gpTraceFrom (0, 0, startRing) dirs i).2.1) = false

/-- Fintype instance for valid `m`-step direction sequences. -/
noncomputable instance instFintypeGPValidDirs (rel : ℤ → ℤ → Bool)
    (startRing endRing : Bool) (endA endB : ℤ) (m : ℕ) :
    Fintype {dirs : Fin m → Fin 3 // GPValidDirs rel startRing endRing endA endB dirs} := by
  classical exact Subtype.fintype _

/-- Congruence invariance of `GPValidDirs` on relations agreeing within `m + |endA| + |endB|`. -/
theorem gpValidDirs_congr (rel₁ rel₂ : ℤ → ℤ → Bool) (startRing endRing : Bool)
    (endA endB : ℤ) {m : ℕ}
    (hagree : ∀ a b : ℤ, a.natAbs + b.natAbs ≤ m + (endA.natAbs + endB.natAbs) →
      rel₁ a b = rel₂ a b)
    (dirs : Fin m → Fin 3) :
    GPValidDirs rel₁ startRing endRing endA endB dirs ↔
      GPValidDirs rel₂ startRing endRing endA endB dirs := by
  have hlast_b := gpTraceFrom_diff_bound m (0, 0, startRing) dirs 0 (Fin.last m) (Fin.zero_le _)
  rw [gpTraceFrom_zero] at hlast_b
  have hlast_le : ((gpTraceFrom (0, 0, startRing) dirs (Fin.last m)).1 - endA).natAbs +
      ((gpTraceFrom (0, 0, startRing) dirs (Fin.last m)).2.1 - endB).natAbs ≤
      m + (endA.natAbs + endB.natAbs) := by
    simp only [sub_zero, Fin.val_last, Fin.val_zero, Nat.sub_zero] at hlast_b; omega
  simp only [GPValidDirs, hagree _ _ hlast_le]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun i j ↦ forall₂_congr fun hij _ ↦ ?_
  have hij_b := gpTraceFrom_diff_bound m (0, 0, startRing) dirs i j (Fin.le_of_lt hij)
  have hj_lt : (j : ℕ) ≤ m := Fin.is_le j
  rw [hagree _ _ (by omega)]

private lemma gpTraceFrom_eval_of_adj {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) (hnk : 2 * k < n)
    {u v : ZMod n ⊕ ZMod n} {m : ℕ} (xs : SimplePathTuple (generalizedPetersenGraph n k) u v m)
    {startRing : Bool} (hu : gpEvalState n k (0, 0, startRing) = u) :
    let dirs : Fin m → Fin 3 := fun i ↦
      Classical.choose ((gp_adj_iff_existsUnique_gpStep hn hk hnk
        (xs.val i.castSucc) (xs.val i.succ)).mp (xs.property.2.2.2 i))
    ∀ i : Fin (m + 1), gpEvalState n k (gpTraceFrom (0, 0, startRing) dirs i) = xs.val i := by
  intro dirs i
  induction i using Fin.induction with
  | zero => rw [gpTraceFrom_zero, hu]; exact xs.property.1.symm
  | succ i ih =>
    have hadj := (gp_adj_iff_existsUnique_gpStep hn hk hnk
      (xs.val i.castSucc) (xs.val i.succ)).mp (xs.property.2.2.2 i)
    rw [gpTraceFrom_succ_step, gpEvalState_gpMove, ih]
    exact (Classical.choose_spec hadj).1

private noncomputable def simplePathTupleEquivGPValidDirs {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k)
    (hnk : 2 * k < n) (startRing endRing : Bool) (endA endB : ℤ) (m : ℕ) :
    SimplePathTuple (generalizedPetersenGraph n k)
      (gpEvalState n k (0, 0, startRing)) (gpEvalState n k (endA, endB, endRing)) m ≃
      {dirs : Fin m → Fin 3 // GPValidDirs (gpRelMod n k) startRing endRing endA endB dirs} where
  toFun xs :=
    let dirs : Fin m → Fin 3 := fun i ↦ Classical.choose ((gp_adj_iff_existsUnique_gpStep hn hk
      hnk (xs.val i.castSucc) (xs.val i.succ)).mp (xs.property.2.2.2 i))
    have htrace := gpTraceFrom_eval_of_adj hn hk hnk xs rfl
    ⟨dirs, by
      have hend : gpEvalState n k (endA, endB, endRing) =
          gpEvalState n k (gpTraceFrom (0, 0, startRing) dirs (Fin.last m)) :=
        ((htrace (Fin.last m)).trans xs.property.2.1).symm
      rw [gpEvalState_eq_iff (by omega)] at hend
      refine ⟨hend.1.symm, hend.2, fun i j hij hr ↦ ?_⟩
      by_contra hfalse
      have heq := (gpEvalState_eq_iff (by omega) (gpTraceFrom (0, 0, startRing) dirs i)
        (gpTraceFrom (0, 0, startRing) dirs j)).mpr
        ⟨hr, Bool.eq_true_of_not_eq_false hfalse⟩
      rw [htrace i, htrace j] at heq
      exact Fin.ne_of_lt hij (xs.property.2.2.1 heq)⟩
  invFun dirs :=
    ⟨fun i ↦ gpEvalState n k (gpTraceFrom (0, 0, startRing) dirs.val i),
      by simp [gpTraceFrom_zero],
      ((gpEvalState_eq_iff (by omega) (endA, endB, endRing) _).mpr
        ⟨dirs.property.1.symm, dirs.property.2.1⟩).symm,
      fun i j hij ↦ by
        by_contra hne
        have hinj : ∀ a b : Fin (m + 1), a < b →
            gpEvalState n k (gpTraceFrom (0, 0, startRing) dirs.val a) =
              gpEvalState n k (gpTraceFrom (0, 0, startRing) dirs.val b) → False := by
          intro a b hab heq
          rw [gpEvalState_eq_iff (by omega)] at heq
          have hf := dirs.property.2.2 a b hab heq.1; rw [heq.2] at hf; exact absurd hf (by decide)
        rcases lt_or_gt_of_ne hne with hlt | hlt <;>
          [exact hinj i j hlt hij; exact hinj j i hlt hij.symm],
      fun i ↦ by
        dsimp only; rw [gpTraceFrom_succ_step, gpEvalState_gpMove]
        exact gp_adj_gpStep hn hk hnk (dirs.val i) _⟩
  left_inv xs := Subtype.ext (funext (gpTraceFrom_eval_of_adj hn hk hnk xs rfl))
  right_inv dirs := by
    refine Subtype.ext (funext fun i ↦ ?_)
    have hadj := (gp_adj_iff_existsUnique_gpStep hn hk hnk
      (gpEvalState n k (gpTraceFrom (0, 0, startRing) dirs.val i.castSucc))
      (gpEvalState n k (gpTraceFrom (0, 0, startRing) dirs.val i.succ))).mp
      (by rw [gpTraceFrom_succ_step, gpEvalState_gpMove]; exact gp_adj_gpStep hn hk hnk _ _)
    exact ((Classical.choose_spec hadj).2 (dirs.val i)
      (by rw [gpTraceFrom_succ_step, gpEvalState_gpMove])).symm

end PlanarLift

/-! ### 3. Pruned and Unpruned Walk Counting -/

section WalkCounting

/-- Unpruned depth-first count of `rem`-step valid planar-lift paths under `rel`. -/
@[expose]
def gpCountPathsUnpruned (rel : ℤ → ℤ → Bool) (endRing : Bool) (endA endB : ℤ) :
    ℕ → ℤ × ℤ × Bool → List (ℤ × ℤ × Bool) → ℕ
  | 0, curr, _ =>
    if curr.2.2 == endRing && rel (curr.1 - endA) (curr.2.1 - endB) then 1 else 0
  | rem + 1, curr, visited =>
    ([0, 1, 2] : List (Fin 3)).foldl (fun acc d ↦
      let nxt := gpMove curr d
      if visited.any (fun v ↦ v.2.2 == nxt.2.2 && rel (nxt.1 - v.1) (nxt.2.1 - v.2.1))
      then acc
      else acc + gpCountPathsUnpruned rel endRing endA endB rem nxt (nxt :: visited)) 0

/-- Backtrack-pruned depth-first count of `rem`-step valid planar-lift paths under `rel`. -/
@[expose]
def gpCountPathsAux (rel : ℤ → ℤ → Bool) (endRing : Bool) (endA endB : ℤ) :
    ℕ → ℤ × ℤ × Bool → Option (Fin 3) → List (ℤ × ℤ × Bool) → ℕ
  | 0, curr, _, _ =>
    if curr.2.2 == endRing && rel (curr.1 - endA) (curr.2.1 - endB) then 1 else 0
  | rem + 1, curr, prevDir, visited =>
    ([0, 1, 2] : List (Fin 3)).foldl (fun acc d ↦
      if prevDir.any (fun p ↦ gpIsBackDir p d) then acc
      else
        let nxt := gpMove curr d
        if visited.any (fun v ↦ v.2.2 == nxt.2.2 && rel (nxt.1 - v.1) (nxt.2.1 - v.2.1))
        then acc
        else acc +
          gpCountPathsAux rel endRing endA endB rem nxt (some d) (nxt :: visited)) 0

/-- Equivalence between backtrack-pruned (`gpCountPathsAux`) and unpruned (`gpCountPathsUnpruned`)
enumeration when `rel 0 0 = true`. -/
theorem gpCountPathsAux_eq_unpruned (rel : ℤ → ℤ → Bool) (hrel0 : rel 0 0 = true)
    (endRing : Bool) (endA endB : ℤ) :
    ∀ (rem : ℕ) (curr : ℤ × ℤ × Bool) (prevDir : Option (Fin 3))
      (visited : List (ℤ × ℤ × Bool)),
      curr ∈ visited →
      (∀ p : Fin 3, prevDir = some p → ∃ prev ∈ visited, gpMove prev p = curr) →
      gpCountPathsAux rel endRing endA endB rem curr prevDir visited =
        gpCountPathsUnpruned rel endRing endA endB rem curr visited
  | 0, _, _, _, _, _ => rfl
  | rem + 1, curr, prevDir, visited, hcurr, hprev => by
    simp only [gpCountPathsAux, gpCountPathsUnpruned]
    have hstep : ∀ d : Fin 3, ∀ acc : ℕ,
        (if Option.any (fun p ↦ gpIsBackDir p d) prevDir = true then acc
         else let nxt := gpMove curr d
           if visited.any (fun v ↦ v.2.2 == nxt.2.2 && rel (nxt.1 - v.1) (nxt.2.1 - v.2.1))
           then acc else acc +
             gpCountPathsAux rel endRing endA endB rem nxt (some d) (nxt :: visited)) =
        (let nxt := gpMove curr d
         if visited.any (fun v ↦ v.2.2 == nxt.2.2 && rel (nxt.1 - v.1) (nxt.2.1 - v.2.1))
         then acc
         else acc + gpCountPathsUnpruned rel endRing endA endB rem nxt (nxt :: visited)) := by
      intro d acc
      by_cases hback : Option.any (fun p ↦ gpIsBackDir p d) prevDir = true
      · simp only [hback, ↓reduceIte]
        cases prevDir with
        | none => simp at hback
        | some p =>
          simp only [Option.any_some] at hback
          obtain ⟨prev, hprev_mem, rfl⟩ := hprev p rfl
          have hmove := gpMove_isBackDir prev p d hback
          have hany : visited.any (fun v ↦ v.2.2 == (gpMove (gpMove prev p) d).2.2 &&
              rel ((gpMove (gpMove prev p) d).1 - v.1)
                ((gpMove (gpMove prev p) d).2.1 - v.2.1)) = true :=
            List.any_eq_true.mpr ⟨prev, hprev_mem, by rw [hmove]; simp [hrel0]⟩
          simp [hany]
      · simp only [Bool.eq_false_iff.mpr hback, Bool.false_eq_true, ↓reduceIte]
        split_ifs
        · rfl
        · congr 1
          exact gpCountPathsAux_eq_unpruned rel hrel0 endRing endA endB rem (gpMove curr d)
            (some d) (gpMove curr d :: visited) List.mem_cons_self
            (fun q hq ↦ ⟨curr, List.mem_cons_of_mem _ hcurr, Option.some.inj hq ▸ rfl⟩)
    simp only [List.foldl_cons, List.foldl_nil, hstep]

private def finSuccEquivProd (m : ℕ) : (Fin (m + 1) → Fin 3) ≃ Fin 3 × (Fin m → Fin 3) where
  toFun f := (f 0, fun i ↦ f i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv _ := funext (Fin.cases rfl fun _ ↦ rfl)
  right_inv _ := Prod.ext rfl rfl

private def GPValidFrom (rel : ℤ → ℤ → Bool) (endRing : Bool) (endA endB : ℤ)
    (curr : ℤ × ℤ × Bool) (visited : List (ℤ × ℤ × Bool)) {rem : ℕ}
    (dirs : Fin rem → Fin 3) : Prop :=
  (gpTraceFrom curr dirs (Fin.last rem)).2.2 = endRing ∧
  rel ((gpTraceFrom curr dirs (Fin.last rem)).1 - endA)
      ((gpTraceFrom curr dirs (Fin.last rem)).2.1 - endB) = true ∧
  (∀ (i : Fin (rem + 1)) (v : ℤ × ℤ × Bool), v ∈ visited → i ≠ 0 →
    v.2.2 = (gpTraceFrom curr dirs i).2.2 →
    rel ((gpTraceFrom curr dirs i).1 - v.1) ((gpTraceFrom curr dirs i).2.1 - v.2.1) = false) ∧
  (∀ i j : Fin (rem + 1), i < j →
    (gpTraceFrom curr dirs i).2.2 = (gpTraceFrom curr dirs j).2.2 →
    rel ((gpTraceFrom curr dirs j).1 - (gpTraceFrom curr dirs i).1)
        ((gpTraceFrom curr dirs j).2.1 - (gpTraceFrom curr dirs i).2.1) = false)

private noncomputable instance instFintypeGPValidFrom (rel : ℤ → ℤ → Bool) (endRing : Bool)
    (endA endB : ℤ) (curr : ℤ × ℤ × Bool) (visited : List (ℤ × ℤ × Bool)) (rem : ℕ) :
    Fintype {dirs : Fin rem → Fin 3 // GPValidFrom rel endRing endA endB curr visited dirs} := by
  classical exact Subtype.fintype _

private lemma gpCountPathsUnpruned_eq_card (rel : ℤ → ℤ → Bool) (endRing : Bool)
    (endA endB : ℤ) :
    ∀ (rem : ℕ) (curr : ℤ × ℤ × Bool) (visited : List (ℤ × ℤ × Bool)), curr ∈ visited →
      gpCountPathsUnpruned rel endRing endA endB rem curr visited =
        Fintype.card {dirs : Fin rem → Fin 3 //
          GPValidFrom rel endRing endA endB curr visited dirs}
  | 0, curr, visited, _ => by
    classical
    simp only [gpCountPathsUnpruned]; split_ifs with h
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      rw [eq_comm, Fintype.card_eq_one_iff]
      refine ⟨⟨Fin.elim0, h.1, h.2, fun i _ _ hi ↦ absurd (Fin.eq_zero i) hi,
        fun i j hij ↦ absurd hij (by omega)⟩, fun ⟨g, _⟩ ↦ Subtype.ext (funext fun x ↦ x.elim0)⟩
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      rw [eq_comm, Fintype.card_eq_zero_iff]; exact ⟨fun ⟨_, h1, h2, _⟩ ↦ h ⟨h1, h2⟩⟩
  | rem + 1, curr, visited, hcurr => by
    classical
    let P (d : Fin 3) (tail : Fin rem → Fin 3) : Prop :=
      GPValidFrom rel endRing endA endB curr visited (Fin.cons d tail)
    let Q (d : Fin 3) (tail : Fin rem → Fin 3) : Prop :=
      ¬ (visited.any (fun v ↦ v.2.2 == (gpMove curr d).2.2 &&
          rel ((gpMove curr d).1 - v.1) ((gpMove curr d).2.1 - v.2.1)) = true) ∧
      GPValidFrom rel endRing endA endB (gpMove curr d) (gpMove curr d :: visited) tail
    have hPQ : ∀ d tail, P d tail ↔ Q d tail := by
      intro d tail
      let dirs : Fin (rem + 1) → Fin 3 := Fin.cons d tail
      have hsucc : ∀ i : Fin (rem + 1),
          gpTraceFrom curr dirs i.succ = gpTraceFrom (gpMove curr d) tail i := fun i ↦ by
        rw [gpTraceFrom_succ_head]; rfl
      have hlast : gpTraceFrom curr dirs (Fin.last (rem + 1)) =
          gpTraceFrom (gpMove curr d) tail (Fin.last rem) := hsucc (Fin.last rem)
      dsimp only [P, Q, GPValidFrom]; rw [hlast]
      simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, not_exists, not_and,
        Bool.not_eq_true]
      constructor
      · rintro ⟨h1, h2, hvis, hinj⟩
        refine ⟨fun v hv hr ↦ ?_, h1, h2, fun i v hv hi hr ↦ ?_, fun i j hij hr ↦ ?_⟩
        · have h1v := hvis 1 v hv (Fin.succ_ne_zero (0 : Fin (rem + 1)))
          rw [← Fin.succ_zero_eq_one, hsucc 0, gpTraceFrom_zero] at h1v; exact h1v hr
        · rw [List.mem_cons] at hv
          rcases hv with rfl | hv
          · have h0i := hinj 1 i.succ (Fin.succ_lt_succ_iff.mpr (Fin.pos_of_ne_zero hi))
            rw [← Fin.succ_zero_eq_one, hsucc 0, gpTraceFrom_zero, hsucc i] at h0i; exact h0i hr
          · rw [← hsucc i]; exact hvis i.succ v hv (Fin.succ_ne_zero i) hr
        · rw [← hsucc i, ← hsucc j]; exact hinj i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij) hr
      · rintro ⟨hno, h1, h2, hvis, hinj⟩
        refine ⟨h1, h2, fun i v hv hi hr ↦ ?_, fun i j hij hr ↦ ?_⟩
        · obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.mpr hi; rw [hsucc i'] at hr ⊢
          rcases eq_or_ne i' 0 with rfl | hi'
          · rw [gpTraceFrom_zero] at hr ⊢; exact hno v hv hr
          · exact hvis i' v (List.mem_cons_of_mem _ hv) hi' hr
        · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
          · obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr (Fin.ne_zero_of_lt hij)
            rw [gpTraceFrom_zero, hsucc j'] at hr ⊢
            rcases eq_or_ne j' 0 with rfl | hj'
            · rw [gpTraceFrom_zero] at hr ⊢; exact hno curr hcurr hr
            · exact hvis j' curr (List.mem_cons_of_mem _ hcurr) hj' hr
          · obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr
              (Fin.ne_zero_of_lt (lt_trans (Fin.succ_pos i') hij))
            rw [hsucc i', hsucc j'] at hr ⊢; exact hinj i' j' (Fin.succ_lt_succ_iff.mp hij) hr
    have heq_sub : {dirs : Fin (rem + 1) → Fin 3 // P (dirs 0) (fun t ↦ dirs t.succ)} ≃
        Σ d : Fin 3, {tail : Fin rem → Fin 3 // Q d tail} :=
      { toFun := fun dirs ↦ ⟨dirs.val 0, fun t ↦ dirs.val t.succ, (hPQ _ _).mp dirs.property⟩
        invFun := fun p ↦ ⟨Fin.cons p.1 p.2.val, (hPQ _ _).mpr p.2.property⟩
        left_inv := fun dirs ↦ Subtype.ext ((finSuccEquivProd rem).left_inv dirs.val)
        right_inv := fun p ↦ Sigma.ext rfl (heq_of_eq (Subtype.ext rfl)) }
    have hP : {dirs : Fin (rem + 1) → Fin 3 //
        GPValidFrom rel endRing endA endB curr visited dirs} ≃
        {dirs : Fin (rem + 1) → Fin 3 // P (dirs 0) (fun t ↦ dirs t.succ)} :=
      Equiv.subtypeEquivRight fun dirs ↦
        Eq.to_iff (congrArg _ ((finSuccEquivProd rem).left_inv dirs).symm)
    have hcard_goal : Fintype.card {dirs : Fin (rem + 1) → Fin 3 //
        GPValidFrom rel endRing endA endB curr visited dirs} =
        Fintype.card {tail : Fin rem → Fin 3 // Q 0 tail} +
        Fintype.card {tail : Fin rem → Fin 3 // Q 1 tail} +
        Fintype.card {tail : Fin rem → Fin 3 // Q 2 tail} := by
      rw [Fintype.card_congr hP, Fintype.card_congr heq_sub, Fintype.card_sigma,
        Fin.sum_univ_three, add_assoc]
    have hbranch : ∀ d : Fin 3,
        (if visited.any (fun v ↦ v.2.2 == (gpMove curr d).2.2 &&
            rel ((gpMove curr d).1 - v.1) ((gpMove curr d).2.1 - v.2.1)) then 0
          else gpCountPathsUnpruned rel endRing endA endB rem (gpMove curr d)
            (gpMove curr d :: visited)) =
        Fintype.card {tail : Fin rem → Fin 3 // Q d tail} := by
      intro d; split_ifs with hany
      · rw [eq_comm, Fintype.card_eq_zero_iff]; exact ⟨fun ⟨_, h⟩ ↦ h.1 hany⟩
      · rw [gpCountPathsUnpruned_eq_card rel endRing endA endB rem (gpMove curr d)
          (gpMove curr d :: visited) List.mem_cons_self]
        exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ ⟨fun h ↦ ⟨hany, h⟩, And.right⟩)
    rw [hcard_goal, ← hbranch 0, ← hbranch 1, ← hbranch 2]
    simp only [gpCountPathsUnpruned, List.foldl_cons, List.foldl_nil]; split_ifs <;> omega

/-- Root call of `gpCountPathsAux` equals the cardinality of valid `m`-step direction lists. -/
theorem gpCountPathsAux_root_eq_card (rel : ℤ → ℤ → Bool) (hrel0 : rel 0 0 = true)
    (startRing endRing : Bool) (endA endB : ℤ) (m : ℕ) :
    gpCountPathsAux rel endRing endA endB m (0, 0, startRing) none [(0, 0, startRing)] =
      Fintype.card
        {dirs : Fin m → Fin 3 // GPValidDirs rel startRing endRing endA endB dirs} := by
  rw [gpCountPathsAux_eq_unpruned rel hrel0 endRing endA endB m (0, 0, startRing) none
      [(0, 0, startRing)] List.mem_cons_self (fun _ h ↦ by cases h),
    gpCountPathsUnpruned_eq_card rel endRing endA endB m (0, 0, startRing)
      [(0, 0, startRing)] List.mem_cons_self]
  refine Fintype.card_congr (Equiv.subtypeEquivRight fun dirs ↦ ?_)
  simp only [GPValidFrom, GPValidDirs, List.mem_singleton, forall_eq]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨?_, h⟩⟩
  intro i hi hr
  have h0 := h 0 i (Fin.pos_of_ne_zero hi) (by simpa [gpTraceFrom_zero] using hr)
  rwa [gpTraceFrom_zero] at h0

/-- Exact equality between `SimplePathTuple` counts in `GP(n, k)` and `gpCountPathsAux`. -/
theorem card_simplePathTuple_eq_gpCountPathsAux {n k : ℕ} [NeZero n] (hn : 3 ≤ n)
    (hk : 1 ≤ k) (hnk : 2 * k < n) (startRing endRing : Bool) (endA endB : ℤ) (m : ℕ) :
    Fintype.card (SimplePathTuple (generalizedPetersenGraph n k)
      (gpEvalState n k (0, 0, startRing)) (gpEvalState n k (endA, endB, endRing)) m) =
      gpCountPathsAux (gpRelMod n k) endRing endA endB m
        (0, 0, startRing) none [(0, 0, startRing)] := by
  classical
  rw [Fintype.card_congr
      (simplePathTupleEquivGPValidDirs hn hk hnk startRing endRing endA endB m),
    gpCountPathsAux_root_eq_card (gpRelMod n k) (gpRelMod_zero n k)]

end WalkCounting

/-! ### 4. Seven-Step Symbolic Walk Factoring -/

section LiteralFactoring

/-- Direction-indexed transition on raw planar-lift coordinates `(a, b, r)`. -/
@[expose]
def gpMoveNat (a b : ℤ) (r : Bool) (d : ℕ) : ℤ × ℤ × Bool :=
  match d with
  | 0 => if r then (a, b + 1, true) else (a + 1, b, false)
  | 1 => if r then (a, b - 1, true) else (a - 1, b, false)
  | _ => (a, b, !r)

private lemma gpMove_eq_gpMoveNat (curr : ℤ × ℤ × Bool) (d : Fin 3) :
    gpMove curr d = gpMoveNat curr.1 curr.2.1 curr.2.2 d.val := by
  rcases curr with ⟨a, b, r⟩
  fin_cases d <;> cases r <;> rfl

/-- Relative difference pairs `(nxt - v)` against visited states `v` on the same ring. -/
@[expose]
def gpStepPairs (vis : List (ℤ × ℤ × Bool)) (nxt : ℤ × ℤ × Bool) : List (ℤ × ℤ) :=
  vis.filterMap fun v ↦
    if v.2.2 == nxt.2.2 then some (nxt.1 - v.1, nxt.2.1 - v.2.1) else none

private lemma gpStepPairs_any_iff (rel : ℤ → ℤ → Bool) (vis : List (ℤ × ℤ × Bool))
    (nxt : ℤ × ℤ × Bool) :
    (gpStepPairs vis nxt).any (fun p ↦ rel p.1 p.2) =
      vis.any (fun v ↦ v.2.2 == nxt.2.2 && rel (nxt.1 - v.1) (nxt.2.1 - v.2.1)) := by
  induction vis with
  | nil => rfl
  | cons v vs ih =>
    simp only [gpStepPairs, List.filterMap_cons, List.any_cons]
    cases hring : v.2.2 == nxt.2.2
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.false_or]; exact ih
    · simp only [↓reduceIte, List.any_cons, Bool.true_and]
      exact congrArg (rel (nxt.1 - v.1) (nxt.2.1 - v.2.1) || ·) ih

/-- Symbolic unpruned enumeration of planar-lift walks in `ℤ × ℤ × Bool`. -/
@[expose]
def gpRawUnpruned (er : Bool) (ea eb : ℤ) :
    ℕ → ℤ → ℤ → Bool → List (ℤ × ℤ × Bool) → List ((ℤ × ℤ) × List (ℤ × ℤ))
  | 0, a, b, r, _ => if r == er then [((a - ea, b - eb), [])] else []
  | rem + 1, a, b, r, vis =>
    let br (d : ℕ) : List ((ℤ × ℤ) × List (ℤ × ℤ)) :=
      let nxt := gpMoveNat a b r d
      if vis.any (fun v ↦ v.1 == nxt.1 && v.2.1 == nxt.2.1 && v.2.2 == nxt.2.2) then []
      else
        let sp := gpStepPairs vis nxt
        (gpRawUnpruned er ea eb rem nxt.1 nxt.2.1 nxt.2.2 (nxt :: vis)).map
          (fun (e, f) ↦ (e, sp ++ f))
    br 0 ++ br 1 ++ br 2

private lemma gpCountPathsUnpruned_eq_rawUnpruned (rel : ℤ → ℤ → Bool) (hrel0 : rel 0 0 = true)
    (er : Bool) (ea eb : ℤ) :
    ∀ (rem : ℕ) (curr : ℤ × ℤ × Bool) (vis : List (ℤ × ℤ × Bool)),
      gpCountPathsUnpruned rel er ea eb rem curr vis =
        (gpRawUnpruned er ea eb rem curr.1 curr.2.1 curr.2.2 vis).countP
          (fun w ↦ rel w.1.1 w.1.2 && !(w.2.any fun p ↦ rel p.1 p.2))
  | 0, curr, _ => by
    simp only [gpCountPathsUnpruned, gpRawUnpruned]
    cases hr : curr.2.2 == er <;> cases hrel : rel (curr.1 - ea) (curr.2.1 - eb) <;>
      simp [hrel]
  | rem + 1, curr, vis => by
    have hbr : ∀ d : Fin 3,
        (let nxt := gpMove curr d
         if (vis.any fun v ↦ v.2.2 == nxt.2.2 && rel (nxt.1 - v.1) (nxt.2.1 - v.2.1)) = true
         then 0 else gpCountPathsUnpruned rel er ea eb rem nxt (nxt :: vis)) =
        ((let nxt := gpMoveNat curr.1 curr.2.1 curr.2.2 d.val
          if (vis.any fun v ↦ v.1 == nxt.1 && v.2.1 == nxt.2.1 && v.2.2 == nxt.2.2) = true
          then [] else let sp := gpStepPairs vis nxt
            (gpRawUnpruned er ea eb rem nxt.1 nxt.2.1 nxt.2.2 (nxt :: vis)).map
              (fun (e, f) ↦ (e, sp ++ f))).countP
          (fun w ↦ rel w.1.1 w.1.2 && !(w.2.any fun p ↦ rel p.1 p.2))) := by
      intro d; rw [← gpMove_eq_gpMoveNat]; set nxt := gpMove curr d
      by_cases hexact :
          (vis.any fun v ↦ v.1 == nxt.1 && v.2.1 == nxt.2.1 && v.2.2 == nxt.2.2) = true
      · have hany : (vis.any fun v ↦ v.2.2 == nxt.2.2 &&
            rel (nxt.1 - v.1) (nxt.2.1 - v.2.1)) = true := by
          rw [List.any_eq_true] at hexact ⊢
          obtain ⟨v, hv, hveq⟩ := hexact; simp only [Bool.and_eq_true, beq_iff_eq] at hveq
          exact ⟨v, hv, by simp [hveq.1.1, hveq.1.2, hveq.2, hrel0]⟩
        simp only [hexact, hany, ↓reduceIte, List.countP_nil]
      · simp only [Bool.eq_false_iff.mpr hexact, Bool.false_eq_true, ↓reduceIte, List.countP_map]
        rw [← gpStepPairs_any_iff rel vis nxt]
        by_cases hsp : (gpStepPairs vis nxt).any (fun p ↦ rel p.1 p.2) = true
        · simp only [hsp, ↓reduceIte]; symm; rw [List.countP_eq_zero]
          intro ⟨e, f⟩ _; simp [List.any_append, hsp]
        · have hsp' := Bool.eq_false_iff.mpr hsp
          simp only [hsp', Bool.false_eq_true, ↓reduceIte,
            gpCountPathsUnpruned_eq_rawUnpruned rel hrel0 er ea eb rem nxt (nxt :: vis)]
          congr 1; funext ⟨e, f⟩; simp [Function.comp_apply, List.any_append, hsp']
    have hbr0 := hbr 0; have hbr1 := hbr 1; have hbr2 := hbr 2
    dsimp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two] at hbr0 hbr1 hbr2
    simp only [gpCountPathsUnpruned, List.foldl_cons, List.foldl_nil, gpRawUnpruned,
      List.countP_append]
    rw [← hbr0, ← hbr1, ← hbr2]; split_ifs <;> omega

/-- The `47` canonical planar-lift difference representatives appearing in `7`-step literals. -/
@[expose]
def gpPts47 : List (ℤ × ℤ) :=
  [(0, 0), (-5, 1), (-4, 1), (-4, 2), (-3, 1), (-3, 2), (-3, 3), (-2, 1), (-2, 2), (-2, 3),
   (-2, 4), (-1, 1), (-1, 2), (-1, 3), (-1, 4), (-1, 5), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5),
   (0, 6), (0, 7), (0, 8), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (2, 0), (2, 1), (2, 2),
   (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0),
   (7, 0), (8, 0)]

/-- The `46` nonzero canonical difference points paired with their `1`-based indices. -/
@[expose]
def gpPts46Idx : List ((ℤ × ℤ) × ℕ) := (gpPts47.zipIdx).drop 1

/-- Sign-canonical representative of `p : ℤ × ℤ` modulo negation `(a, b) ↦ (-a, -b)`. -/
@[expose]
def gpCanonPair (p : ℤ × ℤ) : ℤ × ℤ :=
  if p.2 > 0 ∨ (p.2 == 0 ∧ p.1 ≥ 0) then p else (-p.1, -p.2)

/-- Index of `gpCanonPair p` inside `gpPts47`. -/
@[expose]
def gpFindIdx47 (p : ℤ × ℤ) : ℕ := gpPts47.idxOf (gpCanonPair p)

/-- Sorted deduplicated insertion into an ascending list of natural numbers. -/
@[expose]
def gpInsertSortNat : ℕ → List ℕ → List ℕ
  | x, [] => [x]
  | x, y :: ys =>
    if x < y then x :: y :: ys else if x == y then y :: ys else y :: gpInsertSortNat x ys

/-- Canonical sorted list of `gpPts47` indices for forbidden difference pairs. -/
@[expose]
def gpNormForb (xs : List (ℤ × ℤ)) : List ℕ :=
  xs.foldl (fun acc p ↦ gpInsertSortNat (gpFindIdx47 p) acc) []

/-- Frequency-aggregating insertion of an `(endpointIdx, forbiddenIndices)` key. -/
@[expose]
def gpAddGroup (k : ℕ × List ℕ) : List (ℕ × List ℕ × ℕ) → List (ℕ × List ℕ × ℕ)
  | [] => [(k.1, k.2, 1)]
  | (e, f, c) :: rest =>
    if e == k.1 && f == k.2 then (e, f, c + 1) :: rest else (e, f, c) :: gpAddGroup k rest

/-- Factor symbolic walks into grouped `(endpointIdx, sortedForbIndices, count)` literals. -/
@[expose]
def gpGroupWalks (ws : List ((ℤ × ℤ) × List (ℤ × ℤ))) : List (ℕ × List ℕ × ℕ) :=
  ws.foldr (fun (e, f) acc ↦ gpAddGroup (gpFindIdx47 e, gpNormForb f) acc) []

/-- Evaluate a grouped walk-literal table against the list `nzPts` of satisfied indices. -/
@[expose]
def gpEvalLit (walks : List (ℕ × List ℕ × ℕ)) (nzPts : List ℕ) : ℕ :=
  walks.foldl (fun acc (e, forb, cnt) ↦
    if (e == 0 || nzPts.contains e) && !(forb.any nzPts.contains) then acc + cnt else acc) 0

private lemma gpInsertSortNat_any (f : ℕ → Bool) (x : ℕ) (xs : List ℕ) :
    (gpInsertSortNat x xs).any f = (f x || xs.any f) := by
  induction xs with
  | nil => simp [gpInsertSortNat]
  | cons y ys ih =>
    simp only [gpInsertSortNat]
    split_ifs with hlt heq
    · simp
    · have hyx : y = x := (beq_iff_eq.mp heq).symm
      subst hyx; cases hfy : f y <;> simp [hfy]
    · simp only [List.any_cons, ih]; ac_rfl

private lemma gpNormForb_any (f : ℕ → Bool) (xs : List (ℤ × ℤ)) :
    (gpNormForb xs).any f = xs.any (fun p ↦ f (gpFindIdx47 p)) := by
  suffices h : ∀ (acc : List ℕ) (xs : List (ℤ × ℤ)),
      (xs.foldl (fun a p ↦ gpInsertSortNat (gpFindIdx47 p) a) acc).any f =
        (acc.any f || xs.any (fun p ↦ f (gpFindIdx47 p))) by
    simpa [gpNormForb] using h [] xs
  intro acc xs
  induction xs generalizing acc with
  | nil => simp
  | cons p ps ih => simp only [List.foldl_cons, ih, gpInsertSortNat_any, List.any_cons]; ac_rfl

private def gpLitStep (nzPts : List ℕ) (acc : ℕ) (t : ℕ × List ℕ × ℕ) : ℕ :=
  if (t.1 == 0 || nzPts.contains t.1) && !(t.2.1.any nzPts.contains) then acc + t.2.2 else acc

private lemma gpLitStep_foldl_add (nzPts : List ℕ) (a b : ℕ) (l : List (ℕ × List ℕ × ℕ)) :
    l.foldl (gpLitStep nzPts) (a + b) = l.foldl (gpLitStep nzPts) a + b := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, gpLitStep]
    split_ifs
    · rw [Nat.add_right_comm]; exact ih (a + x.2.2)
    · exact ih a

private lemma gpEvalLit_addGroup (nzPts : List ℕ) (k : ℕ × List ℕ)
    (gs : List (ℕ × List ℕ × ℕ)) :
    gpEvalLit (gpAddGroup k gs) nzPts =
      gpEvalLit gs nzPts +
        (if (k.1 == 0 || nzPts.contains k.1) && !(k.2.any nzPts.contains) then 1 else 0) := by
  suffices h : ∀ (init : ℕ) (gs : List (ℕ × List ℕ × ℕ)),
      gs.foldl (gpLitStep nzPts) init +
        (if (k.1 == 0 || nzPts.contains k.1) && !(k.2.any nzPts.contains) then 1 else 0) =
      (gpAddGroup k gs).foldl (gpLitStep nzPts) init from (h 0 gs).symm
  intro init gs
  induction gs generalizing init with
  | nil =>
    simp only [gpAddGroup, List.foldl_cons, List.foldl_nil, gpLitStep]; split_ifs <;> omega
  | cons g gs ih =>
    rcases g with ⟨e, f, c⟩
    simp only [gpAddGroup]
    by_cases hk : (e == k.1 && f == k.2) = true
    · simp only [hk, ↓reduceIte, List.foldl_cons, gpLitStep]
      simp only [Bool.and_eq_true, beq_iff_eq] at hk
      rcases hk with ⟨rfl, rfl⟩
      split_ifs
      · conv_rhs => rw [show init + (c + 1) = (init + c) + 1 by omega, gpLitStep_foldl_add]
      · simp
    · have hkf : (e == k.1 && f == k.2) = false := Bool.eq_false_iff.mpr hk
      simp only [hkf, Bool.false_eq_true, ↓reduceIte, List.foldl_cons]; exact ih _

private lemma gpEvalLit_groupWalks (ws : List ((ℤ × ℤ) × List (ℤ × ℤ))) (nzPts : List ℕ) :
    gpEvalLit (gpGroupWalks ws) nzPts =
      ws.countP (fun (e, f) ↦
        (gpFindIdx47 e == 0 || nzPts.contains (gpFindIdx47 e)) &&
        !(f.any fun p ↦ nzPts.contains (gpFindIdx47 p))) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rcases w with ⟨e, f⟩
    simp only [gpGroupWalks, List.foldr_cons, gpEvalLit_addGroup, List.countP_cons]
    change gpEvalLit (gpGroupWalks ws) nzPts + _ = _
    rw [ih, ← gpNormForb_any (fun c ↦ nzPts.contains c) f]

private lemma gpPts47_drop_mem_gpPts46Idx :
    ((gpPts47.drop 1).all fun c ↦ gpPts46Idx.contains (c, gpPts47.idxOf c)) = true := by
  decide

private lemma gpPts46Idx_getElem? :
    (gpPts46Idx.all fun a ↦ gpPts47[a.2]? == some a.1) = true := by
  decide

private lemma codeRel_eq_mem_nzPts (rel : ℤ → ℤ → Bool) (hrel0 : rel 0 0 = true)
    (hsym : ∀ a b : ℤ, rel (-a) (-b) = rel a b) (nzPts : List ℕ)
    (hnz : ∀ i : ℕ, nzPts.contains i = true ↔
      ∃ p ∈ gpPts46Idx, p.2 = i ∧ rel p.1.1 p.1.2 = true)
    {q : ℤ × ℤ} (hq : gpPts47.contains (gpCanonPair q) = true) :
    rel q.1 q.2 = (gpFindIdx47 q == 0 || nzPts.contains (gpFindIdx47 q)) := by
  have hrel_canon : rel q.1 q.2 = rel (gpCanonPair q).1 (gpCanonPair q).2 := by
    simp only [gpCanonPair]; split_ifs
    · rfl
    · exact (hsym q.1 q.2).symm
  rw [hrel_canon]
  set c := gpCanonPair q
  have hmem : c ∈ gpPts47 := List.contains_iff_mem.mp hq
  have hidx_lt : gpPts47.idxOf c < gpPts47.length := List.idxOf_lt_length_of_mem hmem
  have hget? : gpPts47[gpPts47.idxOf c]? = some c :=
    List.getElem?_eq_some_iff.mpr ⟨hidx_lt, List.getElem_idxOf hidx_lt⟩
  change rel c.1 c.2 = (gpPts47.idxOf c == 0 || nzPts.contains (gpPts47.idxOf c))
  by_cases h0 : gpPts47.idxOf c = 0
  · rw [h0] at hget? ⊢
    have hc0 : c = (0, 0) := Option.some.inj (hget?.symm.trans rfl)
    rw [hc0]; simp [hrel0]
  · have hc_drop : c ∈ gpPts47.drop 1 := by
      have h47 : gpPts47 = (0, 0) :: gpPts47.drop 1 := rfl
      rw [h47, List.mem_cons] at hmem
      exact hmem.resolve_left (fun hc0 ↦ h0 (by rw [hc0]; decide))
    have hmem46 : (c, gpPts47.idxOf c) ∈ gpPts46Idx :=
      List.contains_iff_mem.mp (List.all_eq_true.mp gpPts47_drop_mem_gpPts46Idx c hc_drop)
    rw [beq_false_of_ne h0, Bool.false_or, Bool.eq_iff_iff, hnz (gpPts47.idxOf c)]
    refine ⟨fun h ↦ ⟨(c, gpPts47.idxOf c), hmem46, rfl, h⟩, ?_⟩
    rintro ⟨⟨p, j⟩, hp, hj, hr⟩; dsimp only at hj
    have hcp : c = p := by
      have h1 := List.all_eq_true.mp gpPts46Idx_getElem? (c, gpPts47.idxOf c) hmem46
      have h2 := List.all_eq_true.mp gpPts46Idx_getElem? (p, j) hp
      simp only [beq_iff_eq] at h1 h2; rw [← hj] at h1
      exact Option.some.inj (h1.symm.trans h2)
    rwa [hcp]

/-- Decidable check that all walks in `ws` have endpoint and nonzero forbidden differences
represented modulo negation in `gpPts47`. -/
@[expose]
def gpAllValidWalks47 (ws : List ((ℤ × ℤ) × List (ℤ × ℤ))) : Bool :=
  ws.all fun (e, f) ↦
    gpPts47.contains (gpCanonPair e) &&
    f.all fun p ↦ !(p.1 == 0 && p.2 == 0) && gpPts47.contains (gpCanonPair p)

/-- Equivalence between `gpCountPathsUnpruned rel` at `m = 7` and `gpEvalLit lit nzPts`. -/
theorem gpEvalLit_eq_countPathsAux_7 (rel : ℤ → ℤ → Bool) (hrel0 : rel 0 0 = true)
    (hsym : ∀ a b : ℤ, rel (-a) (-b) = rel a b) (nzPts : List ℕ)
    (hnz : ∀ i : ℕ, nzPts.contains i = true ↔
      ∃ p ∈ gpPts46Idx, p.2 = i ∧ rel p.1.1 p.1.2 = true)
    (sr er : Bool) (ea eb : ℤ) (lit : List (ℕ × List ℕ × ℕ))
    (hall : gpAllValidWalks47 (gpRawUnpruned er ea eb 7 0 0 sr [(0, 0, sr)]) = true)
    (hlit : gpGroupWalks (gpRawUnpruned er ea eb 7 0 0 sr [(0, 0, sr)]) = lit) :
    gpCountPathsUnpruned rel er ea eb 7 (0, 0, sr) [(0, 0, sr)] = gpEvalLit lit nzPts := by
  rw [← hlit, gpEvalLit_groupWalks, gpCountPathsUnpruned_eq_rawUnpruned rel hrel0 er ea eb 7
    (0, 0, sr) [(0, 0, sr)]]
  refine List.countP_congr ?_
  rintro ⟨e, f⟩ hmem
  simp only [gpAllValidWalks47, List.all_eq_true, Bool.and_eq_true] at hall
  obtain ⟨he', hf'⟩ := hall (e, f) hmem
  have hforb : ∀ p ∈ f, ¬ (p.1 = 0 ∧ p.2 = 0) ∧ gpPts47.contains (gpCanonPair p) = true := by
    intro p hp; have h1 := hf' p hp
    exact ⟨fun ⟨h01, h02⟩ ↦ by have hb := h1.1; simp [h01, h02] at hb, h1.2⟩
  clear hall hmem hf'
  have he := codeRel_eq_mem_nzPts rel hrel0 hsym nzPts hnz he'
  have hno0 : ∀ p ∈ f, (gpFindIdx47 p == 0) = false := fun p hp ↦ beq_false_of_ne fun h0 ↦ by
    have hmem_p : gpCanonPair p ∈ gpPts47 := List.contains_iff_mem.mp (hforb p hp).2
    have hidx_lt := List.idxOf_lt_length_of_mem hmem_p
    have hget? : gpPts47[gpPts47.idxOf (gpCanonPair p)]? = some (gpCanonPair p) :=
      List.getElem?_eq_some_iff.mpr ⟨hidx_lt, List.getElem_idxOf hidx_lt⟩
    change gpPts47.idxOf (gpCanonPair p) = 0 at h0; rw [h0] at hget?
    have hcp : gpCanonPair p = (0, 0) := Option.some.inj (hget?.symm.trans rfl)
    dsimp [gpCanonPair] at hcp
    split_ifs at hcp <;> simp only [Prod.ext_iff] at hcp <;> exact (hforb p hp).1 (by omega)
  have hf : f.any (fun p ↦ rel p.1 p.2) = f.any (fun p ↦ nzPts.contains (gpFindIdx47 p)) := by
    rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
    refine exists_congr fun p ↦ and_congr_right fun hp ↦ ?_
    rw [codeRel_eq_mem_nzPts rel hrel0 hsym nzPts hnz (hforb p hp).2, hno0 p hp, Bool.false_or]
  rw [he, hf]

end LiteralFactoring

end SimpleGraph
