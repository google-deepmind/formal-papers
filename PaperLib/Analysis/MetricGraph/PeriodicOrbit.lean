module

public import PaperLib.Analysis.MetricGraph.Walk

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Periodic Orbits and Primitive Decomposition on Metric Graphs

This module develops oriented bounded-edge steps and `MetricGraph.Walk.toStepList` on general
metric multigraphs `G : MetricGraph V BEdge Ray`, together with closed step lists, round-trip
bridges to `MetricGraph.Walk`, periodic orbits modulo cyclic rotation, and canonical
primitive-orbit decompositions on rayless metric multigraphs `G : MetricGraph V BEdge Empty`:

1. **Oriented steps and closed step lists**: `MetricGraph.stepSrc`, `MetricGraph.stepTgt`,
   `MetricGraph.stepEntryHalfEdge`, `MetricGraph.stepExitHalfEdge`, `MetricGraph.ClosedStepList`,
   `MetricGraph.Walk.toStepList`, `MetricGraph.Walk.toClosedStepList`, and
   `MetricGraph.ClosedStepList.toWalk`.
2. **Periodic orbits and primitive decomposition**: `MetricGraph.closedStepListSetoid`,
   `MetricGraph.PeriodicOrbit`, `MetricGraph.PeriodicOrbit.mk`, `MetricGraph.orbitStepCount`,
   `MetricGraph.orbitLength`, `MetricGraph.orbitIterate`, `MetricGraph.takePrim`,
   `MetricGraph.repetitionCount`, and `MetricGraph.primLength`.

## Main declarations

- `MetricGraph.stepSrc`, `MetricGraph.stepTgt`, `MetricGraph.stepEntryHalfEdge`,
  `MetricGraph.stepExitHalfEdge`, `MetricGraph.heq_stepExitHalfEdge_stepEntryHalfEdge_iff`
- `MetricGraph.ClosedStepList`, `MetricGraph.Walk.toStepList`,
  `MetricGraph.Walk.toClosedStepList`, `MetricGraph.ClosedStepList.toWalk`
- `MetricGraph.closedStepListSetoid`, `MetricGraph.PeriodicOrbit`, `MetricGraph.PeriodicOrbit.mk`,
  `MetricGraph.orbitStepCount`, `MetricGraph.orbitLength`, `MetricGraph.orbitIterate`,
  `MetricGraph.takePrim`, `MetricGraph.repetitionCount`, `MetricGraph.primLength`,
  `MetricGraph.orbitIterate_takePrim_repetitionCount`,
  `MetricGraph.orbitLength_eq_repetitionCount_mul_primLength`

## References

* Corentin Léna, Andrea Serio, *Concrete method for recovering the Euler characteristic of
  quantum graphs*, arXiv:2002.02911 (2020) (source licensed under CC BY 4.0).
-/

public section

namespace MetricGraph

/-! ### 1. Cyclic List and Primitive-Period Helpers -/

section ListHelpers

private lemma zip_rotate_one_distrib {α : Type*} (l : List α) (n : ℕ) :
    (l.rotate n).zip ((l.rotate n).rotate 1) = (l.zip (l.rotate 1)).rotate n := by
  rw [List.zip_eq_zipWith, List.zip_eq_zipWith, List.rotate_rotate, Nat.add_comm n 1,
    ← List.rotate_rotate]
  exact (List.zipWith_rotate_distrib Prod.mk l (l.rotate 1) n (List.length_rotate l 1).symm).symm

private lemma zip_append_rotate_one {α : Type*} (a : α) (ta tb : List α) :
    ((a :: ta) ++ (a :: tb)).zip (((a :: ta) ++ (a :: tb)).rotate 1) =
      (a :: ta).zip ((a :: ta).rotate 1) ++ (a :: tb).zip ((a :: tb).rotate 1) := by
  have h1 : ((a :: ta) ++ (a :: tb)).rotate 1 = (ta ++ [a]) ++ (tb ++ [a]) := by
    rw [List.cons_append, List.rotate_cons_succ, List.rotate_zero]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [h1, List.rotate_cons_succ, List.rotate_zero, List.rotate_cons_succ, List.rotate_zero]
  exact List.zip_append (by simp)

private lemma flatten_replicate_ne_nil {α : Type*} {l : List α} (hl : l ≠ []) :
    ∀ {m : ℕ}, 0 < m → (List.replicate m l).flatten ≠ []
  | 0, hm => absurd hm (Nat.lt_irrefl 0) | _ + 1, _ => by simp [hl]

private lemma flatten_replicate_cons_eq {α : Type*} (a : α) (ta : List α) :
    ∀ k : ℕ, ∃ tb : List α, (List.replicate (k + 1) (a :: ta)).flatten = a :: tb
  | 0 => ⟨ta, by simp⟩
  | k + 1 => ⟨ta ++ (List.replicate (k + 1) (a :: ta)).flatten, by simp [List.replicate_succ]⟩

private lemma zip_rotate_flatten_replicate {α : Type*} {l : List α} (hl : l ≠ []) :
    ∀ (k : ℕ), 0 < k →
      ((List.replicate k l).flatten).zip (((List.replicate k l).flatten).rotate 1) =
        (List.replicate k (l.zip (l.rotate 1))).flatten
  | 0, hk => absurd hk (Nat.lt_irrefl 0) | 1, _ => by simp
  | k + 2, _ => by
    have ih := zip_rotate_flatten_replicate hl (k + 1) (Nat.succ_pos k)
    rcases List.exists_cons_of_ne_nil hl with ⟨a, ta, rfl⟩
    obtain ⟨tb, htb⟩ := flatten_replicate_cons_eq a ta k
    rw [List.replicate_succ, List.flatten_cons, htb, zip_append_rotate_one, ← htb, ih]
    conv_rhs => rw [List.replicate_succ, List.flatten_cons]

private lemma cons_flatten_replicate_rotate_aux {α : Type*} (a : α) (tl : List α) :
    ∀ k : ℕ, tl ++ (List.replicate k (a :: tl)).flatten ++ [a] =
      (List.replicate (k + 1) (tl ++ [a])).flatten
  | 0 => by simp
  | k + 1 => by
    have ih := cons_flatten_replicate_rotate_aux a tl k
    simpa [List.replicate_succ, List.flatten_cons, List.append_assoc] using
      congrArg (fun x ↦ tl ++ a :: x) ih

private lemma flatten_replicate_rotate_one {α : Type*} (l : List α) (m : ℕ) :
    ((List.replicate m l).flatten).rotate 1 = (List.replicate m (l.rotate 1)).flatten := by
  cases l with
  | nil => simp
  | cons a tl => cases m with
    | zero => simp
    | succ k =>
      rw [List.replicate_succ, List.flatten_cons, List.cons_append, List.rotate_cons_succ,
        List.rotate_zero, List.rotate_cons_succ, List.rotate_zero]
      exact cons_flatten_replicate_rotate_aux a tl k

private lemma flatten_replicate_rotate {α : Type*} (l : List α) (m n : ℕ) :
    ((List.replicate m l).flatten).rotate n = (List.replicate m (l.rotate n)).flatten := by
  induction n with
  | zero => simp
  | succ _ ih =>
    rw [← List.rotate_rotate, ← List.rotate_rotate, ih, flatten_replicate_rotate_one]

private lemma length_flatten_replicate {α : Type*} (l : List α) (m : ℕ) :
    ((List.replicate m l).flatten).length = m * l.length := by
  induction m with
  | zero => simp
  | succ _ ih => simp [List.replicate_succ, ih, Nat.succ_mul, Nat.add_comm]

private lemma sum_map_flatten_replicate {α : Type*} (f : α → ℝ) (l : List α) (m : ℕ) :
    (((List.replicate m l).flatten).map f).sum = (m : ℝ) * (l.map f).sum := by
  induction m with
  | zero => simp
  | succ _ ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.map_append, List.sum_append, ih,
      Nat.cast_add, Nat.cast_one]; ring

private lemma eq_flatten_replicate_of_append_comm {α : Type*} (t : List α) :
    ∀ (m : ℕ) (d : List α), t ++ d = d ++ t → d.length = t.length * m →
      d = (List.replicate m t).flatten
  | 0, d, _, hd => by rw [Nat.mul_zero, List.length_eq_zero_iff] at hd; simp [hd]
  | m + 1, d, hcomm, hd => by
    have htle : t.length ≤ d.length := by rw [hd, Nat.mul_succ]; exact Nat.le_add_left _ _
    have htake : d.take t.length = t := by
      have h := congrArg (List.take t.length) hcomm
      rw [List.take_left' rfl, List.take_append_of_le_length htle] at h; exact h.symm
    have hd_eq : d = t ++ d.drop t.length := by
      conv_lhs => rw [← List.take_append_drop t.length d, htake]
    have hcomm' : t ++ d.drop t.length = d.drop t.length ++ t := by
      have h := hcomm; conv_lhs at h => rw [hd_eq]
      conv_rhs at h => rw [hd_eq]
      simp only [List.append_assoc] at h; exact List.append_cancel_left h
    have hlen' : (d.drop t.length).length = t.length * m := by
      rw [List.length_drop, hd, Nat.mul_succ, Nat.add_sub_cancel]
    rw [hd_eq, eq_flatten_replicate_of_append_comm t m _ hcomm' hlen', List.replicate_succ,
      List.flatten_cons]

private lemma exists_pos_rotate_eq {α : Type*} (l : List α) (hl : l ≠ []) :
    ∃ k : ℕ, 0 < k ∧ l.rotate k = l :=
  ⟨l.length, List.length_pos_of_ne_nil hl, List.rotate_length l⟩

private noncomputable def listPrimPeriod {α : Type*} (l : List α) (hl : l ≠ []) : ℕ := by
  classical exact Nat.find (exists_pos_rotate_eq l hl)

private lemma listPrimPeriod_pos {α : Type*} (l : List α) (hl : l ≠ []) :
    0 < listPrimPeriod l hl := by classical exact (Nat.find_spec (exists_pos_rotate_eq l hl)).1

private lemma rotate_listPrimPeriod {α : Type*} (l : List α) (hl : l ≠ []) :
    l.rotate (listPrimPeriod l hl) = l := by
  classical exact (Nat.find_spec (exists_pos_rotate_eq l hl)).2

private lemma listPrimPeriod_le_of_rotate_eq {α : Type*} {l : List α} (hl : l ≠ []) {m : ℕ}
    (hm_pos : 0 < m) (hm_rot : l.rotate m = l) : listPrimPeriod l hl ≤ m := by
  classical exact Nat.find_min' (exists_pos_rotate_eq l hl) ⟨hm_pos, hm_rot⟩

private lemma listPrimPeriod_le_length {α : Type*} (l : List α) (hl : l ≠ []) :
    listPrimPeriod l hl ≤ l.length :=
  listPrimPeriod_le_of_rotate_eq hl (List.length_pos_of_ne_nil hl) (List.rotate_length l)

private lemma rotate_mul_eq_self {α : Type*} {l : List α} {k : ℕ} (hk : l.rotate k = l) :
    ∀ q : ℕ, l.rotate (k * q) = l
  | 0 => by simp
  | q + 1 => by rw [Nat.mul_succ, ← List.rotate_rotate, rotate_mul_eq_self hk q, hk]

private lemma listPrimPeriod_dvd_of_rotate_eq {α : Type*} {l : List α} (hl : l ≠ []) {m : ℕ}
    (hm : l.rotate m = l) : listPrimPeriod l hl ∣ m := by
  let k₀ := listPrimPeriod l hl
  have hmod : l.rotate (m % k₀) = l := by
    have hr := congrArg l.rotate (Nat.div_add_mod m k₀)
    rwa [← List.rotate_rotate, rotate_mul_eq_self (rotate_listPrimPeriod l hl), hm] at hr
  refine Nat.dvd_of_mod_eq_zero (by_contra fun hne ↦ ?_)
  exact (Nat.lt_irrefl k₀) ((listPrimPeriod_le_of_rotate_eq hl (Nat.pos_of_ne_zero hne)
    hmod).trans_lt (Nat.mod_lt m (listPrimPeriod_pos l hl)))

private lemma listPrimPeriod_eq_of_isRotated {α : Type*} {l₁ l₂ : List α} (hl₁ : l₁ ≠ [])
    (hl₂ : l₂ ≠ []) (h : l₁ ~r l₂) : listPrimPeriod l₁ hl₁ = listPrimPeriod l₂ hl₂ := by
  obtain ⟨n, rfl⟩ := h
  have h_equiv : ∀ k : ℕ, (l₁.rotate n).rotate k = l₁.rotate n ↔ l₁.rotate k = l₁ := fun k ↦ by
    rw [List.rotate_rotate, Nat.add_comm n k, ← List.rotate_rotate]
    exact (List.rotate_injective n).eq_iff
  exact le_antisymm
    (listPrimPeriod_le_of_rotate_eq hl₁ (listPrimPeriod_pos _ hl₂)
      ((h_equiv _).mp (rotate_listPrimPeriod _ hl₂)))
    (listPrimPeriod_le_of_rotate_eq hl₂ (listPrimPeriod_pos _ hl₁)
      ((h_equiv _).mpr (rotate_listPrimPeriod l₁ hl₁)))

private lemma eq_flatten_replicate_take_listPrimPeriod {α : Type*} (l : List α) (hl : l ≠ []) :
    l = (List.replicate (l.length / listPrimPeriod l hl)
      (l.take (listPrimPeriod l hl))).flatten := by
  let k₀ := listPrimPeriod l hl; have hle := listPrimPeriod_le_length l hl
  have hcomm : l.take k₀ ++ l.drop k₀ = l.drop k₀ ++ l.take k₀ := by
    rw [List.take_append_drop, ← List.rotate_eq_drop_append_take hle, rotate_listPrimPeriod l hl]
  have hlen_drop : (l.drop k₀).length = (l.take k₀).length * (l.length / k₀ - 1) := by
    rw [List.length_drop, List.length_take_of_le hle, Nat.mul_sub_left_distrib, Nat.mul_one,
      Nat.mul_div_cancel' (listPrimPeriod_dvd_of_rotate_eq hl (List.rotate_length l))]
  have hd := eq_flatten_replicate_of_append_comm (l.take k₀) (l.length / k₀ - 1) (l.drop k₀)
    hcomm hlen_drop
  conv_lhs => rw [← List.take_append_drop k₀ l, hd]
  obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.div_pos hle (listPrimPeriod_pos l hl)).ne'
  rw [hr', Nat.succ_sub_one, List.replicate_succ, List.flatten_cons]

private lemma replicate_flatten_mul {α : Type*} (t : List α) (r : ℕ) :
    ∀ m : ℕ, (List.replicate m (List.replicate r t).flatten).flatten =
      (List.replicate (m * r) t).flatten
  | 0 => by simp
  | m + 1 => by
    rw [List.replicate_succ, List.flatten_cons, replicate_flatten_mul t r m,
      show (m + 1) * r = r + m * r by ring, List.replicate_add, List.flatten_append]

private lemma listPrimPeriod_flatten_replicate {α : Type*} {l : List α} (hl : l ≠ [])
    {m : ℕ} (hm : 0 < m) :
    listPrimPeriod ((List.replicate m l).flatten) (flatten_replicate_ne_nil hl hm) =
      listPrimPeriod l hl := by
  let L := (List.replicate m l).flatten; have hL := flatten_replicate_ne_nil hl hm
  let p := listPrimPeriod L hL; let k₀ := listPrimPeriod l hl; let t := l.take k₀
  have h_le : p ≤ k₀ := listPrimPeriod_le_of_rotate_eq hL (listPrimPeriod_pos l hl)
    (by rw [flatten_replicate_rotate, rotate_listPrimPeriod l hl])
  have hr_pos := Nat.div_pos (listPrimPeriod_le_length l hl) (listPrimPeriod_pos l hl)
  have hl_eq := eq_flatten_replicate_take_listPrimPeriod l hl
  have hL_eq : L = (List.replicate (m * (l.length / k₀)) t).flatten := by
    change (List.replicate m l).flatten = _
    conv_lhs => rw [hl_eq]
    exact replicate_flatten_mul t _ m
  have ht_len : t.length = k₀ := List.length_take_of_le (listPrimPeriod_le_length l hl)
  obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos hm hr_pos).ne'
  have hrot_L : (L.rotate p).take k₀ = L.take k₀ := by rw [rotate_listPrimPeriod L hL]
  have htake_L : L.take k₀ = t := by
    rw [hL_eq, hq, List.replicate_succ, List.flatten_cons, List.take_left' ht_len]
  have htake_rot : (L.rotate p).take k₀ = t.rotate p := by
    have hrot_eq : L.rotate p = (List.replicate (q + 1) (t.rotate p)).flatten := by
      conv_lhs => rw [hL_eq, hq, flatten_replicate_rotate]
    rw [hrot_eq, List.replicate_succ, List.flatten_cons,
      List.take_left' (by rw [List.length_rotate, ht_len])]
  rw [htake_L, htake_rot] at hrot_L
  have hl_rot : l.rotate p = l := by
    conv_lhs => rw [hl_eq, flatten_replicate_rotate, hrot_L, ← hl_eq]
  exact le_antisymm h_le (listPrimPeriod_le_of_rotate_eq hl (listPrimPeriod_pos L hL) hl_rot)

private def adjPairs {α : Type*} : α → List α → List (α × α)
  | _, [] => [] | first, [x] => [(x, first)]
  | first, x :: y :: rest => (x, y) :: adjPairs first (y :: rest)

private lemma zip_append_singleton_eq_adjPairs {α : Type*} (first x : α) (rest : List α) :
    (x :: rest).zip (rest ++ [first]) = adjPairs first (x :: rest) := by
  induction rest generalizing x with
  | nil => rfl | cons y rest' ih => rw [List.cons_append, List.zip_cons_cons, ih y]; rfl

private lemma zip_rotate_one_eq_adjPairs {α : Type*} (a : α) (tl : List α) :
    (a :: tl).zip ((a :: tl).rotate 1) = adjPairs a (a :: tl) := by
  rw [List.rotate_cons_succ, List.rotate_zero]; exact zip_append_singleton_eq_adjPairs a a tl

end ListHelpers

/-! ### 2. Oriented Steps and Closed Step Lists -/

section OrientedSteps

variable {V BEdge Ray : Type*}

/-- Starting vertex of an oriented bounded-edge step `(e, b)`: `G.src e` for `false`, `G.tgt e`
for `true`. -/
@[expose] def stepSrc (G : MetricGraph V BEdge Ray) (s : BEdge × Bool) : V :=
  match s.2 with | false => G.src s.1 | true => G.tgt s.1

lemma stepSrc_def (G : MetricGraph V BEdge Ray) (s : BEdge × Bool) :
    G.stepSrc s = match s.2 with | false => G.src s.1 | true => G.tgt s.1 := rfl

@[simp, grind =] lemma stepSrc_false (G : MetricGraph V BEdge Ray) (e : BEdge) :
    G.stepSrc (e, false) = G.src e := rfl

@[simp, grind =] lemma stepSrc_true (G : MetricGraph V BEdge Ray) (e : BEdge) :
    G.stepSrc (e, true) = G.tgt e := rfl

/-- Ending vertex of an oriented bounded-edge step `(e, b)`: `G.tgt e` for `false`, `G.src e`
for `true`. -/
@[expose] def stepTgt (G : MetricGraph V BEdge Ray) (s : BEdge × Bool) : V :=
  match s.2 with | false => G.tgt s.1 | true => G.src s.1

lemma stepTgt_def (G : MetricGraph V BEdge Ray) (s : BEdge × Bool) :
    G.stepTgt s = match s.2 with | false => G.tgt s.1 | true => G.src s.1 := rfl

@[simp, grind =] lemma stepTgt_false (G : MetricGraph V BEdge Ray) (e : BEdge) :
    G.stepTgt (e, false) = G.tgt e := rfl

@[simp, grind =] lemma stepTgt_true (G : MetricGraph V BEdge Ray) (e : BEdge) :
    G.stepTgt (e, true) = G.src e := rfl

@[simp, grind =] lemma stepSrc_not (G : MetricGraph V BEdge Ray) (e : BEdge) (b : Bool) :
    G.stepSrc (e, !b) = G.stepTgt (e, b) := by cases b <;> rfl

@[simp, grind =] lemma stepTgt_not (G : MetricGraph V BEdge Ray) (e : BEdge) (b : Bool) :
    G.stepTgt (e, !b) = G.stepSrc (e, b) := by cases b <;> rfl

/-- Incident half-edge along which step `s` leaves `G.stepSrc s`. -/
@[expose] def stepEntryHalfEdge (G : MetricGraph V BEdge Ray) :
    (s : BEdge × Bool) → G.IncidHalfEdge (G.stepSrc s)
  | (e, false) => .outEdge e rfl
  | (e, true) => .inEdge e rfl

@[simp, grind =] lemma stepEntryHalfEdge_false (G : MetricGraph V BEdge Ray) (e : BEdge) :
    G.stepEntryHalfEdge (e, false) = .outEdge e rfl := rfl

@[simp, grind =] lemma stepEntryHalfEdge_true (G : MetricGraph V BEdge Ray) (e : BEdge) :
    G.stepEntryHalfEdge (e, true) = .inEdge e rfl := rfl

/-- Incident half-edge along which step `s` arrives at `G.stepTgt s`. -/
@[expose] def stepExitHalfEdge (G : MetricGraph V BEdge Ray) :
    (s : BEdge × Bool) → G.IncidHalfEdge (G.stepTgt s)
  | (e, false) => .inEdge e rfl
  | (e, true) => .outEdge e rfl

@[simp, grind =] lemma stepExitHalfEdge_false (G : MetricGraph V BEdge Ray) (e : BEdge) :
    G.stepExitHalfEdge (e, false) = .inEdge e rfl := rfl

@[simp, grind =] lemma stepExitHalfEdge_true (G : MetricGraph V BEdge Ray) (e : BEdge) :
    G.stepExitHalfEdge (e, true) = .outEdge e rfl := rfl

lemma stepExitHalfEdge_not_heq (G : MetricGraph V BEdge Ray) (e : BEdge) (b : Bool) :
    HEq (G.stepExitHalfEdge (e, !b)) (G.stepEntryHalfEdge (e, b)) := by cases b <;> rfl

private lemma heq_in_out_false {G : MetricGraph V BEdge Ray} {u v : V} (h : u = v) (e₁ e₂ : BEdge)
    (h₁ : G.tgt e₁ = u) (h₂ : G.src e₂ = v) :
    ¬ HEq (IncidHalfEdge.inEdge (G := G) e₁ h₁) (IncidHalfEdge.outEdge (G := G) e₂ h₂) := by
  subst h; intro heq; cases eq_of_heq heq

private lemma heq_out_in_false {G : MetricGraph V BEdge Ray} {u v : V} (h : u = v) (e₁ e₂ : BEdge)
    (h₁ : G.src e₁ = u) (h₂ : G.tgt e₂ = v) :
    ¬ HEq (IncidHalfEdge.outEdge (G := G) e₁ h₁) (IncidHalfEdge.inEdge (G := G) e₂ h₂) := by
  subst h; intro heq; cases eq_of_heq heq

private lemma heq_in_in_eq {G : MetricGraph V BEdge Ray} {u v : V} (h : u = v) (e₁ e₂ : BEdge)
    (h₁ : G.tgt e₁ = u) (h₂ : G.tgt e₂ = v)
    (heq : HEq (IncidHalfEdge.inEdge (G := G) e₁ h₁) (IncidHalfEdge.inEdge (G := G) e₂ h₂)) :
    e₁ = e₂ := by subst h; cases eq_of_heq heq; rfl

private lemma heq_out_out_eq {G : MetricGraph V BEdge Ray} {u v : V} (h : u = v) (e₁ e₂ : BEdge)
    (h₁ : G.src e₁ = u) (h₂ : G.src e₂ = v)
    (heq : HEq (IncidHalfEdge.outEdge (G := G) e₁ h₁) (IncidHalfEdge.outEdge (G := G) e₂ h₂)) :
    e₁ = e₂ := by subst h; cases eq_of_heq heq; rfl

/-- For meeting steps (`G.stepTgt s₁ = G.stepSrc s₂`), arriving and leaving along the same
half-edge (`HEq (G.stepExitHalfEdge s₁) (G.stepEntryHalfEdge s₂)`) holds iff `s₂` immediately
reverses `s₁` (`s₁.1 = s₂.1 ∧ s₁.2 = !s₂.2`). -/
theorem heq_stepExitHalfEdge_stepEntryHalfEdge_iff (G : MetricGraph V BEdge Ray)
    {s₁ s₂ : BEdge × Bool} (h : G.stepTgt s₁ = G.stepSrc s₂) :
    HEq (G.stepExitHalfEdge s₁) (G.stepEntryHalfEdge s₂) ↔ s₁.1 = s₂.1 ∧ s₁.2 = !s₂.2 := by
  rcases s₁ with ⟨e₁, b₁⟩; rcases s₂ with ⟨e₂, b₂⟩; cases b₁ <;> cases b₂
  · exact ⟨fun hh ↦ absurd hh (heq_in_out_false h e₁ e₂ rfl rfl), by rintro ⟨_, hb⟩; cases hb⟩
  · exact ⟨fun hh ↦ ⟨heq_in_in_eq h e₁ e₂ rfl rfl hh, rfl⟩, by rintro ⟨rfl, _⟩; exact HEq.rfl⟩
  · exact ⟨fun hh ↦ ⟨heq_out_out_eq h e₁ e₂ rfl rfl hh, rfl⟩, by rintro ⟨rfl, _⟩; exact HEq.rfl⟩
  · exact ⟨fun hh ↦ absurd hh (heq_out_in_false h e₁ e₂ rfl rfl), by rintro ⟨_, hb⟩; cases hb⟩

end OrientedSteps

section ClosedStepLists

variable {V BEdge : Type*}

/-- Nonempty closed combinatorial sequence of oriented bounded-edge steps in a rayless metric
graph `G : MetricGraph V BEdge Empty`. -/
@[ext]
structure ClosedStepList (G : MetricGraph V BEdge Empty) where
  /-- List of oriented bounded-edge steps `(e, rev)`. -/
  steps : List (BEdge × Bool)
  nonempty : steps ≠ []
  isClosed : ∀ p ∈ steps.zip (steps.rotate 1), G.stepTgt p.1 = G.stepSrc p.2

namespace ClosedStepList

variable {G : MetricGraph V BEdge Empty}

/-- Number of oriented steps in a closed step list. -/
@[expose] def stepCount (c : G.ClosedStepList) : ℕ := c.steps.length

lemma stepCount_def (c : G.ClosedStepList) : c.stepCount = c.steps.length := rfl

lemma stepCount_pos (c : G.ClosedStepList) : 0 < c.stepCount := List.length_pos_of_ne_nil c.nonempty

/-- Total metric length of a closed step list. -/
@[expose] noncomputable def length (c : G.ClosedStepList) : ℝ :=
  (c.steps.map (fun s ↦ G.edgeLen s.1)).sum

lemma length_def (c : G.ClosedStepList) :
    c.length = (c.steps.map (fun s ↦ G.edgeLen s.1)).sum := rfl

theorem length_pos (c : G.ClosedStepList) : 0 < c.length := by
  rw [length_def]; rcases List.exists_cons_of_ne_nil c.nonempty with ⟨s, rest, hs⟩
  rw [hs, List.map_cons, List.sum_cons]
  linarith [G.edgeLen_pos s.1, List.sum_nonneg (l := rest.map fun x ↦ G.edgeLen x.1)
    fun x hx ↦ by rcases List.mem_map.mp hx with ⟨y, _, rfl⟩; exact (G.edgeLen_pos y.1).le]

/-- Starting vertex of a closed step list. -/
@[expose] def startVertex (c : G.ClosedStepList) : V := G.stepSrc (c.steps.head c.nonempty)

lemma startVertex_def (c : G.ClosedStepList) :
    c.startVertex = G.stepSrc (c.steps.head c.nonempty) := rfl

/-- Cyclically rotate a closed step list by `n` steps. -/
@[expose] def rotate (c : G.ClosedStepList) (n : ℕ) : G.ClosedStepList where
  steps := c.steps.rotate n; nonempty := by simpa using c.nonempty
  isClosed p hp := by rw [zip_rotate_one_distrib, List.mem_rotate] at hp; exact c.isClosed p hp

@[simp, grind =] lemma rotate_steps (c : G.ClosedStepList) (n : ℕ) :
    (c.rotate n).steps = c.steps.rotate n := rfl

@[simp, grind =] lemma rotate_stepCount (c : G.ClosedStepList) (n : ℕ) :
    (c.rotate n).stepCount = c.stepCount := by simp [stepCount]

@[simp, grind =] lemma rotate_length (c : G.ClosedStepList) (n : ℕ) :
    (c.rotate n).length = c.length := by
  simp only [length_def, rotate_steps]; exact ((List.rotate_perm _ n).map _).sum_eq

@[simp, grind =] lemma rotate_zero (c : G.ClosedStepList) : c.rotate 0 = c := by ext1; simp

@[simp, grind =] lemma rotate_rotate (c : G.ClosedStepList) (n m : ℕ) :
    (c.rotate n).rotate m = c.rotate (n + m) := by ext1; simp

/-- Single-step closed list along a self-loop edge `e`. -/
@[expose] def singleLoop (G : MetricGraph V BEdge Empty) (e : BEdge) (h : G.src e = G.tgt e)
    (b : Bool) : G.ClosedStepList where
  steps := [(e, b)]; nonempty := List.cons_ne_nil _ _
  isClosed p hp := by
    simp only [List.rotate_singleton, List.zip_cons_cons, List.zip_nil_right,
      List.mem_singleton] at hp
    subst hp; cases b <;> simp [h]

@[simp, grind =] lemma singleLoop_steps (G : MetricGraph V BEdge Empty) (e : BEdge)
    (h : G.src e = G.tgt e) (b : Bool) : (singleLoop G e h b).steps = [(e, b)] := rfl

@[simp, grind =] lemma singleLoop_length (G : MetricGraph V BEdge Empty) (e : BEdge)
    (h : G.src e = G.tgt e) (b : Bool) :
    (singleLoop G e h b).length = G.edgeLen e := by simp [length]

/-- Two-step backtracking closed list traversing bounded edge `e` forward then backward. -/
@[expose] def backtrack (G : MetricGraph V BEdge Empty) (e : BEdge) : G.ClosedStepList where
  steps := [(e, false), (e, true)]; nonempty := List.cons_ne_nil _ _
  isClosed p hp := by
    simp only [List.rotate_cons_succ, List.rotate_zero, List.cons_append, List.nil_append,
      List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> rfl

@[simp, grind =] lemma backtrack_steps (G : MetricGraph V BEdge Empty) (e : BEdge) :
    (backtrack G e).steps = [(e, false), (e, true)] := rfl

@[simp, grind =] lemma backtrack_length (G : MetricGraph V BEdge Empty) (e : BEdge) :
    (backtrack G e).length = 2 * G.edgeLen e := by simp [length, two_mul]

instance instNonempty [Nonempty BEdge] : Nonempty G.ClosedStepList :=
  ⟨backtrack G (Classical.arbitrary BEdge)⟩

/-- Repeat a closed step list `m` times (`0 < m`). -/
@[expose] def iterate (c : G.ClosedStepList) (m : ℕ) (hm : 0 < m) : G.ClosedStepList where
  steps := (List.replicate m c.steps).flatten
  nonempty := by exact flatten_replicate_ne_nil c.nonempty hm
  isClosed p hp := by
    rw [zip_rotate_flatten_replicate c.nonempty m hm, List.mem_flatten] at hp
    rcases hp with ⟨l, hl, hmem⟩; rw [List.mem_replicate] at hl; exact c.isClosed p (hl.2 ▸ hmem)

@[simp, grind =] lemma iterate_steps (c : G.ClosedStepList) (m : ℕ) (hm : 0 < m) :
    (c.iterate m hm).steps = (List.replicate m c.steps).flatten := rfl

@[simp, grind =] lemma iterate_stepCount (c : G.ClosedStepList) (m : ℕ) (hm : 0 < m) :
    (c.iterate m hm).stepCount = m * c.stepCount := length_flatten_replicate c.steps m

@[simp, grind =] lemma iterate_length (c : G.ClosedStepList) (m : ℕ) (hm : 0 < m) :
    (c.iterate m hm).length = (m : ℝ) * c.length := by
  rw [length_def, iterate_steps, sum_map_flatten_replicate, length_def]

@[simp, grind =] lemma iterate_one (c : G.ClosedStepList) :
    c.iterate 1 Nat.one_pos = c := by ext1; simp

end ClosedStepList

/-! ### 3. Bridges Between `MetricGraph.Walk` and `ClosedStepList` -/

section WalkBridges

/-- Sequence of oriented steps traversed by a combinatorial walk `p : G.Walk u v`. -/
@[expose] def Walk.toStepList {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray} :
    ∀ {u v : V}, G.Walk u v → List (BEdge × Bool)
  | _, _, .nil _ => []
  | _, _, .consFwd e _ _ q => (e, false) :: q.toStepList
  | _, _, .consBwd e _ _ q => (e, true) :: q.toStepList

@[simp, grind =] lemma Walk.toStepList_nil {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}
    (u : V) : (Walk.nil (G := G) u).toStepList = [] := rfl

@[simp, grind =] lemma Walk.toStepList_consFwd {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}
    {u v w : V} (e : BEdge) (hs : G.src e = u) (ht : G.tgt e = v) (q : G.Walk v w) :
    (Walk.consFwd e hs ht q).toStepList = (e, false) :: q.toStepList := rfl

@[simp, grind =] lemma Walk.toStepList_consBwd {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}
    {u v w : V} (e : BEdge) (ht : G.tgt e = u) (hs : G.src e = v) (q : G.Walk v w) :
    (Walk.consBwd e ht hs q).toStepList = (e, true) :: q.toStepList := rfl

lemma Walk.toStepList_ne_nil_iff {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}
    {v : V} (p : G.Walk v v) : p.toStepList ≠ [] ↔ p ≠ .nil v := by cases p <;> simp

@[simp, grind =] lemma Walk.toStepList_length_sum {V BEdge Ray : Type*}
    {G : MetricGraph V BEdge Ray} {u v : V} (p : G.Walk u v) :
    (p.toStepList.map (fun s ↦ G.edgeLen s.1)).sum = p.length := by
  induction p with | nil _ => simp | consFwd _ _ _ _ ih | consBwd _ _ _ _ ih => simp [ih]

@[simp, grind =] lemma Walk.toStepList_append {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}
    {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    (p.append q).toStepList = p.toStepList ++ q.toStepList := by
  induction p with | nil _ => simp | consFwd _ _ _ _ ih | consBwd _ _ _ _ ih => simp [ih]

/-- Two walks with the same endpoints are uniquely determined by their `toStepList`. -/
theorem Walk.toStepList_injective {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}
    {u v : V} : Function.Injective (Walk.toStepList : G.Walk u v → List (BEdge × Bool)) := by
  intro p₁; induction p₁ with
  | nil _ => intro p₂ h; cases p₂ with | nil _ => rfl | _ => simp at h
  | consFwd e₁ hs₁ ht₁ q₁ ih =>
    intro p₂ h; cases p₂ with
    | consFwd e₂ hs₂ ht₂ q₂ =>
      simp only [Walk.toStepList_consFwd, List.cons.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, _⟩, hq⟩ := h; cases ht₁; cases ht₂; rw [ih hq]
    | _ => simp at h
  | consBwd e₁ ht₁ hs₁ q₁ ih =>
    intro p₂ h; cases p₂ with
    | consBwd e₂ ht₂ hs₂ q₂ =>
      simp only [Walk.toStepList_consBwd, List.cons.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, _⟩, hq⟩ := h; cases hs₁; cases hs₂; rw [ih hq]
    | _ => simp at h

private lemma walk_toStepList_head_src {G : MetricGraph V BEdge Empty} :
    ∀ {u v : V} (p : G.Walk u v) (hp : p.toStepList ≠ []),
      G.stepSrc (p.toStepList.head hp) = u
  | _, _, .nil _, hp => absurd rfl hp
  | _, _, .consFwd _ hs _ _, _ => hs
  | _, _, .consBwd _ ht _ _, _ => ht

private lemma walk_toStepList_adjPairs_cons {G : MetricGraph V BEdge Empty} {v w : V}
    (s first : BEdge × Bool) (hfirst : G.stepSrc first = w) (hs : G.stepTgt s = v)
    (q : G.Walk v w) (ih : q.toStepList ≠ [] →
      ∀ r ∈ adjPairs first q.toStepList, G.stepTgt r.1 = G.stepSrc r.2) :
    ∀ r ∈ adjPairs first (s :: q.toStepList), G.stepTgt r.1 = G.stepSrc r.2 := by
  cases q with
  | nil =>
    intro r hr; simp only [Walk.toStepList_nil, adjPairs, List.mem_singleton] at hr; subst hr
    exact hs.trans hfirst.symm
  | consFwd e' hs' _ q' =>
    intro r hr; simp only [Walk.toStepList_consFwd, adjPairs, List.mem_cons] at hr
    rcases hr with rfl | hr
    · exact hs.trans hs'.symm
    · exact ih (by simp) r hr
  | consBwd e' ht' _ q' =>
    intro r hr; simp only [Walk.toStepList_consBwd, adjPairs, List.mem_cons] at hr
    rcases hr with rfl | hr
    · exact hs.trans ht'.symm
    · exact ih (by simp) r hr

private lemma walk_toStepList_adjPairs {G : MetricGraph V BEdge Empty} :
    ∀ {u v : V} (p : G.Walk u v), p.toStepList ≠ [] → ∀ (first : BEdge × Bool),
      G.stepSrc first = v → ∀ q ∈ adjPairs first p.toStepList, G.stepTgt q.1 = G.stepSrc q.2
  | _, _, .nil _, hp, _, _ => fun _ _ ↦ absurd rfl hp
  | _, _, .consFwd e _ ht q, _, first, hfirst =>
    walk_toStepList_adjPairs_cons (e, false) first hfirst ht q
      (fun hq ↦ walk_toStepList_adjPairs q hq first hfirst)
  | _, _, .consBwd e _ hs q, _, first, hfirst =>
    walk_toStepList_adjPairs_cons (e, true) first hfirst hs q
      (fun hq ↦ walk_toStepList_adjPairs q hq first hfirst)

/-- Convert a nonempty closed walk `p : G.Walk v v` (`p ≠ .nil v`) into a `G.ClosedStepList`. -/
@[expose] def Walk.toClosedStepList {G : MetricGraph V BEdge Empty} {v : V} (p : G.Walk v v)
    (hp : p ≠ .nil v) : G.ClosedStepList where
  steps := p.toStepList
  nonempty := (Walk.toStepList_ne_nil_iff p).mpr hp
  isClosed q hq := by
    have hne := (Walk.toStepList_ne_nil_iff p).mpr hp
    rcases List.exists_cons_of_ne_nil hne with ⟨a, tl, ha⟩
    have hfirst : G.stepSrc a = v := by simpa [ha] using walk_toStepList_head_src p hne
    rw [ha, zip_rotate_one_eq_adjPairs] at hq
    have hchain := walk_toStepList_adjPairs p hne a hfirst; rw [ha] at hchain; exact hchain q hq

@[simp, grind =] lemma Walk.toClosedStepList_steps {G : MetricGraph V BEdge Empty} {v : V}
    (p : G.Walk v v) (hp : p ≠ .nil v) : (p.toClosedStepList hp).steps = p.toStepList := rfl

@[simp, grind =] lemma Walk.toClosedStepList_length {G : MetricGraph V BEdge Empty} {v : V}
    (p : G.Walk v v) (hp : p ≠ .nil v) : (p.toClosedStepList hp).length = p.length :=
  p.toStepList_length_sum

@[simp, grind =] lemma Walk.toClosedStepList_startVertex {G : MetricGraph V BEdge Empty} {v : V}
    (p : G.Walk v v) (hp : p ≠ .nil v) : (p.toClosedStepList hp).startVertex = v :=
  walk_toStepList_head_src p ((Walk.toStepList_ne_nil_iff p).mpr hp)

private def adjPairsToWalk {G : MetricGraph V BEdge Empty} (first : BEdge × Bool) :
    ∀ (l : List (BEdge × Bool)) (hl : l ≠ []),
      (∀ q ∈ adjPairs first l, G.stepTgt q.1 = G.stepSrc q.2) →
      G.Walk (G.stepSrc (l.head hl)) (G.stepSrc first)
  | [], hl, _ => absurd rfl hl
  | [s], _, hadj =>
    have hlast := hadj (s, first) (by simp [adjPairs])
    match s with
    | (e, false) => .consFwd e rfl hlast (.nil _)
    | (e, true) => .consBwd e rfl hlast (.nil _)
  | s₁ :: s₂ :: rest, _, hadj =>
    have h12 : G.stepTgt s₁ = G.stepSrc s₂ := hadj (s₁, s₂) (by simp [adjPairs])
    let tw := adjPairsToWalk first (s₂ :: rest) (List.cons_ne_nil _ _) fun q hq ↦
      hadj q (by simp [adjPairs, hq])
    match s₁ with | (e, false) => .consFwd e rfl h12 tw | (e, true) => .consBwd e rfl h12 tw

private lemma adjPairsToWalk_toStepList {G : MetricGraph V BEdge Empty} (first : BEdge × Bool) :
    ∀ (l : List (BEdge × Bool)) (hl : l ≠ [])
      (hadj : ∀ q ∈ adjPairs first l, G.stepTgt q.1 = G.stepSrc q.2),
      (adjPairsToWalk first l hl hadj).toStepList = l
  | [], hl, _ => absurd rfl hl
  | [(_, false)], _, _ | [(_, true)], _, _ => rfl
  | (e, false) :: s₂ :: rest, _, hadj => by
    change (e, false) :: (adjPairsToWalk first (s₂ :: rest) _ _).toStepList = _
    rw [adjPairsToWalk_toStepList first (s₂ :: rest) (List.cons_ne_nil _ _) _]
  | (e, true) :: s₂ :: rest, _, hadj => by
    change (e, true) :: (adjPairsToWalk first (s₂ :: rest) _ _).toStepList = _
    rw [adjPairsToWalk_toStepList first (s₂ :: rest) (List.cons_ne_nil _ _) _]

private lemma toStepList_cast {G : MetricGraph V BEdge Empty} {u v : V} (h : u = v)
    (p : G.Walk u u) : (h ▸ p).toStepList = p.toStepList := by subst h; rfl

private lemma startVertex_eq_stepSrc_cons {G : MetricGraph V BEdge Empty}
    (c : G.ClosedStepList) {a : BEdge × Bool} {tl : List (BEdge × Bool)}
    (h : c.steps = a :: tl) : G.stepSrc a = c.startVertex := by
  rw [ClosedStepList.startVertex_def]
  have h1 : c.steps.head? = some (c.steps.head c.nonempty) := List.head?_eq_some_head c.nonempty
  have h2 : c.steps.head? = some a := by simp [h]
  exact congrArg G.stepSrc (Option.some.inj (h1.symm.trans h2)).symm

/-- Convert a closed step list `c` into a nonempty closed walk based at `c.startVertex`. -/
def ClosedStepList.toWalk {G : MetricGraph V BEdge Empty} (c : G.ClosedStepList) :
    G.Walk c.startVertex c.startVertex :=
  match hsteps : c.steps with
  | [] => absurd hsteps c.nonempty
  | a :: tl => (startVertex_eq_stepSrc_cons c hsteps) ▸
      (adjPairsToWalk a (a :: tl) (List.cons_ne_nil _ _) fun q hq ↦ by
        have hcl := c.isClosed q; rw [hsteps, zip_rotate_one_eq_adjPairs] at hcl; exact hcl hq)

@[simp, grind =] lemma ClosedStepList.toStepList_toWalk {G : MetricGraph V BEdge Empty}
    (c : G.ClosedStepList) : c.toWalk.toStepList = c.steps := by
  dsimp only [ClosedStepList.toWalk]; split
  next h => exact absurd h c.nonempty
  next a tl h => erw [toStepList_cast, adjPairsToWalk_toStepList, h]

lemma ClosedStepList.toWalk_ne_nil {G : MetricGraph V BEdge Empty} (c : G.ClosedStepList) :
    c.toWalk ≠ .nil c.startVertex := by
  rw [← Walk.toStepList_ne_nil_iff, ClosedStepList.toStepList_toWalk]; exact c.nonempty

@[simp, grind =] lemma ClosedStepList.length_toWalk {G : MetricGraph V BEdge Empty}
    (c : G.ClosedStepList) : c.toWalk.length = c.length := by
  rw [← Walk.toStepList_length_sum, ClosedStepList.toStepList_toWalk, length_def]

/-- Round-tripping `ClosedStepList → Walk → ClosedStepList` recovers `c`. -/
@[simp, grind =] theorem ClosedStepList.toClosedStepList_toWalk {G : MetricGraph V BEdge Empty}
    (c : G.ClosedStepList) : c.toWalk.toClosedStepList c.toWalk_ne_nil = c := by
  ext1; exact c.toStepList_toWalk

private lemma walk_heq_of_toStepList_eq {G : MetricGraph V BEdge Empty} {u v : V}
    (huv : u = v) (q : G.Walk u u) (p : G.Walk v v) (h : q.toStepList = p.toStepList) :
    HEq q p := by subst huv; exact heq_of_eq (Walk.toStepList_injective h)

/-- Round-tripping `Walk → ClosedStepList → Walk` recovers `p` up to `HEq` (`startVertex = v`). -/
theorem Walk.toWalk_toClosedStepList_heq {G : MetricGraph V BEdge Empty} {v : V}
    (p : G.Walk v v) (hp : p ≠ .nil v) : HEq (p.toClosedStepList hp).toWalk p :=
  walk_heq_of_toStepList_eq (p.toClosedStepList_startVertex hp) _ _ (by simp)

end WalkBridges

end ClosedStepLists

/-! ### 4. Periodic Orbits and Primitive Decomposition -/

section PeriodicOrbits

variable {V BEdge : Type*}

/-- Equivalence relation of cyclic word rotation (`List.IsRotated`) on closed step lists. -/
@[expose] def closedStepListSetoid (G : MetricGraph V BEdge Empty) : Setoid G.ClosedStepList where
  r c₁ c₂ := c₁.steps ~r c₂.steps
  iseqv := ⟨fun c ↦ List.IsRotated.refl c.steps, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Periodic orbits in a rayless metric graph `G`, defined as closed step lists modulo cyclic
rotation. -/
@[expose] def PeriodicOrbit (G : MetricGraph V BEdge Empty) : Type _ :=
  Quotient (closedStepListSetoid G)
namespace PeriodicOrbit
/-- Quotient constructor mapping a closed step list to its periodic orbit. -/
@[expose] def mk {G : MetricGraph V BEdge Empty} (c : G.ClosedStepList) : G.PeriodicOrbit :=
  Quotient.mk (closedStepListSetoid G) c

@[simp, grind =] theorem mk_eq_mk_iff {G : MetricGraph V BEdge Empty} {c₁ c₂ : G.ClosedStepList} :
    mk c₁ = mk c₂ ↔ c₁.steps ~r c₂.steps := @Quotient.eq _ (closedStepListSetoid G) c₁ c₂

@[simp, grind =] theorem mk_rotate {G : MetricGraph V BEdge Empty} (c : G.ClosedStepList) (n : ℕ) :
    mk (c.rotate n) = mk c := Quotient.sound (List.IsRotated.forall c.steps n)

@[elab_as_elim, induction_eliminator]
theorem ind {G : MetricGraph V BEdge Empty} {motive : G.PeriodicOrbit → Prop}
    (h : ∀ c : G.ClosedStepList, motive (mk c)) (p : G.PeriodicOrbit) : motive p :=
  Quotient.ind h p

instance instNonempty {G : MetricGraph V BEdge Empty} [Nonempty BEdge] :
    Nonempty G.PeriodicOrbit := ⟨mk (Classical.arbitrary G.ClosedStepList)⟩
end PeriodicOrbit

section OrbitInvariants
variable (G : MetricGraph V BEdge Empty)
/-- Number of steps in a periodic orbit `p`. -/
@[expose] def orbitStepCount (p : G.PeriodicOrbit) : ℕ :=
  Quotient.liftOn p ClosedStepList.stepCount fun _ _ h ↦ h.perm.length_eq

@[simp, grind =] lemma orbitStepCount_mk (c : G.ClosedStepList) :
    G.orbitStepCount (PeriodicOrbit.mk c) = c.stepCount := rfl

theorem orbitStepCount_pos (p : G.PeriodicOrbit) : 0 < G.orbitStepCount p := by
  induction p with | h c => exact c.stepCount_pos

/-- Total metric length $\ell(p)$ of a periodic orbit `p`. -/
@[expose] noncomputable def orbitLength (p : G.PeriodicOrbit) : ℝ :=
  Quotient.liftOn p ClosedStepList.length fun _ _ h ↦ by
    simp only [ClosedStepList.length_def]; exact (h.perm.map _).sum_eq

@[simp, grind =] lemma orbitLength_mk (c : G.ClosedStepList) :
    G.orbitLength (PeriodicOrbit.mk c) = c.length := rfl

theorem orbitLength_pos (p : G.PeriodicOrbit) : 0 < G.orbitLength p := by
  induction p with | h c => exact c.length_pos

/-- Repeat a periodic orbit `m` times (`0 < m`). -/
@[expose] def orbitIterate (p : G.PeriodicOrbit) (m : ℕ) (hm : 0 < m) : G.PeriodicOrbit :=
  Quotient.liftOn p (fun c ↦ PeriodicOrbit.mk (c.iterate m hm)) fun c₁ c₂ h ↦ by
    apply Quotient.sound; obtain ⟨n, hn⟩ := h; refine ⟨n, ?_⟩
    change ((List.replicate m c₁.steps).flatten).rotate n = (List.replicate m c₂.steps).flatten
    rw [flatten_replicate_rotate, hn]

@[simp, grind =] lemma orbitIterate_mk (c : G.ClosedStepList) (m : ℕ) (hm : 0 < m) :
    G.orbitIterate (PeriodicOrbit.mk c) m hm = PeriodicOrbit.mk (c.iterate m hm) := rfl

@[simp, grind =] lemma orbitIterate_one (p : G.PeriodicOrbit) :
    G.orbitIterate p 1 Nat.one_pos = p := by induction p with | h c => simp

@[simp, grind =] lemma orbitStepCount_orbitIterate (p : G.PeriodicOrbit) (m : ℕ) (hm : 0 < m) :
    G.orbitStepCount (G.orbitIterate p m hm) = m * G.orbitStepCount p := by
  induction p with | h c => simp

@[simp, grind =] lemma orbitLength_orbitIterate (p : G.PeriodicOrbit) (m : ℕ) (hm : 0 < m) :
    G.orbitLength (G.orbitIterate p m hm) = (m : ℝ) * G.orbitLength p := by
  induction p with | h c => simp
end OrbitInvariants

section PrimitiveDecomposition

variable {G : MetricGraph V BEdge Empty}

private lemma isClosed_take_listPrimPeriod (c : G.ClosedStepList) :
    ∀ p ∈ (c.steps.take (listPrimPeriod c.steps c.nonempty)).zip
        ((c.steps.take (listPrimPeriod c.steps c.nonempty)).rotate 1),
      G.stepTgt p.1 = G.stepSrc p.2 := by
  let k₀ := listPrimPeriod c.steps c.nonempty; let t := c.steps.take k₀
  have hle := listPrimPeriod_le_length c.steps c.nonempty
  have hk0_pos := listPrimPeriod_pos c.steps c.nonempty
  have ht_ne : t ≠ [] := fun ht ↦ hk0_pos.ne' (by
    have hlen := congrArg List.length ht; rwa [List.length_take_of_le hle, List.length_nil] at hlen)
  have hrep := eq_flatten_replicate_take_listPrimPeriod c.steps c.nonempty
  obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.div_pos hle hk0_pos).ne'
  rcases r' with _ | r''
  · have hteq : t = c.steps := by
      change c.steps = (List.replicate (c.steps.length / k₀) t).flatten at hrep
      rw [hr', List.replicate_one, List.flatten_singleton] at hrep; exact hrep.symm
    change ∀ p ∈ t.zip (t.rotate 1), G.stepTgt p.1 = G.stepSrc p.2; rw [hteq]; exact c.isClosed
  · rcases List.exists_cons_of_ne_nil ht_ne with ⟨a, ta, hta⟩
    obtain ⟨tb, htb⟩ := flatten_replicate_cons_eq a ta r''
    have hstep_eq : c.steps = (a :: ta) ++ (a :: tb) := by
      change c.steps = (List.replicate (c.steps.length / k₀) t).flatten at hrep
      rw [hrep, hr', List.replicate_succ, List.flatten_cons, hta, htb]
    change ∀ p ∈ t.zip (t.rotate 1), G.stepTgt p.1 = G.stepSrc p.2
    intro p hp; apply c.isClosed; rw [hstep_eq, zip_append_rotate_one, List.mem_append]
    exact Or.inl (by simpa [hta] using hp)

private noncomputable def closedTakePrim (c : G.ClosedStepList) : G.ClosedStepList where
  steps := c.steps.take (listPrimPeriod c.steps c.nonempty)
  nonempty := fun h ↦ (listPrimPeriod_pos c.steps c.nonempty).ne' (by
    have hlen := congrArg List.length h
    rwa [List.length_take_of_le (listPrimPeriod_le_length c.steps c.nonempty),
      List.length_nil] at hlen)
  isClosed := isClosed_take_listPrimPeriod c

private lemma closedTakePrim_isRotated {c₁ c₂ : G.ClosedStepList} (h : c₁.steps ~r c₂.steps) :
    (closedTakePrim c₁).steps ~r (closedTakePrim c₂).steps := by
  let k₀ := listPrimPeriod c₁.steps c₁.nonempty
  have hk_eq := (listPrimPeriod_eq_of_isRotated c₁.nonempty c₂.nonempty h).symm
  obtain ⟨n, hn⟩ := h; have hrep1 := eq_flatten_replicate_take_listPrimPeriod c₁.steps c₁.nonempty
  obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.div_pos (listPrimPeriod_le_length c₁.steps c₁.nonempty)
      (listPrimPeriod_pos c₁.steps c₁.nonempty)).ne'
  have hc2 : c₂.steps = (List.replicate (r' + 1) ((c₁.steps.take k₀).rotate n)).flatten := by
    rw [← hn]; conv_lhs => rw [hrep1, hr']; exact flatten_replicate_rotate _ _ _
  have htake2 : c₂.steps.take k₀ = (c₁.steps.take k₀).rotate n := by
    rw [hc2, List.replicate_succ, List.flatten_cons, List.take_left' (by
      rw [List.length_rotate, List.length_take_of_le (listPrimPeriod_le_length c₁.steps _)])]
  change c₁.steps.take k₀ ~r c₂.steps.take (listPrimPeriod c₂.steps c₂.nonempty)
  rw [hk_eq, htake2]; exact (List.IsRotated.forall (c₁.steps.take k₀) n).symm

variable (G : MetricGraph V BEdge Empty)

/-- Primitive periodic orbit $\mathrm{prim}(p)$ whose repetition yields `p`. -/
noncomputable def takePrim (p : G.PeriodicOrbit) : G.PeriodicOrbit :=
  Quotient.liftOn p (fun c ↦ PeriodicOrbit.mk (closedTakePrim c)) fun _ _ h ↦
    Quotient.sound (closedTakePrim_isRotated h)

/-- Repetition multiplicity $r(p) \ge 1$ such that `p` repeats `G.takePrim p` `r(p)` times. -/
noncomputable def repetitionCount (p : G.PeriodicOrbit) : ℕ :=
  Quotient.liftOn p (fun c ↦ c.steps.length / listPrimPeriod c.steps c.nonempty) fun c₁ c₂ h ↦ by
    rw [h.perm.length_eq, listPrimPeriod_eq_of_isRotated c₁.nonempty c₂.nonempty h]

/-- Primitive orbit length $\ell(\mathrm{prim}(p))$ of `p`. -/
@[expose] noncomputable def primLength (p : G.PeriodicOrbit) : ℝ := G.orbitLength (G.takePrim p)

lemma primLength_def (p : G.PeriodicOrbit) :
    G.primLength p = G.orbitLength (G.takePrim p) := rfl

private lemma takePrim_mk (c : G.ClosedStepList) :
    G.takePrim (PeriodicOrbit.mk c) = PeriodicOrbit.mk (closedTakePrim c) := rfl

private lemma repetitionCount_mk (c : G.ClosedStepList) :
    G.repetitionCount (PeriodicOrbit.mk c) =
      c.steps.length / listPrimPeriod c.steps c.nonempty := rfl

theorem repetitionCount_pos (p : G.PeriodicOrbit) : 0 < G.repetitionCount p := by
  induction p with | h c =>
  exact Nat.div_pos (listPrimPeriod_le_length c.steps c.nonempty)
    (listPrimPeriod_pos c.steps c.nonempty)

theorem primLength_pos (p : G.PeriodicOrbit) : 0 < G.primLength p := by
  rw [primLength_def]; exact G.orbitLength_pos (G.takePrim p)

theorem orbitIterate_takePrim_repetitionCount (p : G.PeriodicOrbit) :
    G.orbitIterate (G.takePrim p) (G.repetitionCount p) (G.repetitionCount_pos p) = p := by
  induction p with | h c =>
  rw [takePrim_mk, orbitIterate_mk, PeriodicOrbit.mk_eq_mk_iff, ClosedStepList.iterate_steps,
    repetitionCount_mk]
  conv_rhs => rw [eq_flatten_replicate_take_listPrimPeriod c.steps c.nonempty]
  rfl

theorem orbitLength_eq_repetitionCount_mul_primLength (p : G.PeriodicOrbit) :
    G.orbitLength p = (G.repetitionCount p : ℝ) * G.primLength p := by
  conv_lhs => rw [← G.orbitIterate_takePrim_repetitionCount p]
  rw [G.orbitLength_orbitIterate, primLength_def]

theorem primLength_le_orbitLength (p : G.PeriodicOrbit) : G.primLength p ≤ G.orbitLength p := by
  rw [G.orbitLength_eq_repetitionCount_mul_primLength]
  have hr : (1 : ℝ) ≤ G.repetitionCount p := by exact_mod_cast G.repetitionCount_pos p
  nlinarith [(G.primLength_pos p).le]

@[simp, grind =] theorem takePrim_takePrim (p : G.PeriodicOrbit) :
    G.takePrim (G.takePrim p) = G.takePrim p := by
  induction p with | h c =>
  rw [takePrim_mk, takePrim_mk, PeriodicOrbit.mk_eq_mk_iff]
  let k₀ := listPrimPeriod c.steps c.nonempty; let t := c.steps.take k₀
  have hrep := eq_flatten_replicate_take_listPrimPeriod c.steps c.nonempty
  have hr_pos := Nat.div_pos (listPrimPeriod_le_length c.steps c.nonempty)
    (listPrimPeriod_pos c.steps c.nonempty)
  have ht_ne : t ≠ [] := (closedTakePrim c).nonempty
  have hper : listPrimPeriod t ht_ne = k₀ :=
    (listPrimPeriod_flatten_replicate ht_ne hr_pos).symm.trans
      (listPrimPeriod_eq_of_isRotated c.nonempty (flatten_replicate_ne_nil ht_ne hr_pos)
        (hrep ▸ List.IsRotated.refl c.steps)).symm
  change t.take (listPrimPeriod t ht_ne) ~r t
  rw [hper, List.take_of_length_le (List.length_take_of_le
    (listPrimPeriod_le_length c.steps c.nonempty)).le]

@[simp, grind =] theorem repetitionCount_takePrim (p : G.PeriodicOrbit) :
    G.repetitionCount (G.takePrim p) = 1 := by
  have h1 := G.orbitLength_eq_repetitionCount_mul_primLength (G.takePrim p)
  rw [primLength_def, G.takePrim_takePrim] at h1
  have hpos := G.orbitLength_pos (G.takePrim p)
  exact_mod_cast (by nlinarith : (G.repetitionCount (G.takePrim p) : ℝ) = 1)

@[simp, grind =] theorem takePrim_orbitIterate (p : G.PeriodicOrbit) (m : ℕ) (hm : 0 < m) :
    G.takePrim (G.orbitIterate p m hm) = G.takePrim p := by
  induction p with | h c =>
  rw [orbitIterate_mk, takePrim_mk, takePrim_mk, PeriodicOrbit.mk_eq_mk_iff]
  let k₀ := listPrimPeriod c.steps c.nonempty
  have hflat : (c.iterate m hm).steps.take k₀ = c.steps.take k₀ := by
    obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [ClosedStepList.iterate_steps, hm', List.replicate_succ, List.flatten_cons,
      List.take_append_of_le_length (listPrimPeriod_le_length c.steps c.nonempty)]
  have hper' : listPrimPeriod (c.iterate m hm).steps (c.iterate m hm).nonempty = k₀ := by
    simpa [ClosedStepList.iterate_steps] using listPrimPeriod_flatten_replicate c.nonempty hm
  change (c.iterate m hm).steps.take (listPrimPeriod _ _) ~r c.steps.take k₀; rw [hper', hflat]

@[simp, grind =] theorem primLength_orbitIterate (p : G.PeriodicOrbit) (m : ℕ) (hm : 0 < m) :
    G.primLength (G.orbitIterate p m hm) = G.primLength p := by
  rw [primLength_def, takePrim_orbitIterate, primLength_def]

@[simp, grind =] theorem repetitionCount_orbitIterate (p : G.PeriodicOrbit) (m : ℕ) (hm : 0 < m) :
    G.repetitionCount (G.orbitIterate p m hm) = m * G.repetitionCount p := by
  have h1 := G.orbitLength_eq_repetitionCount_mul_primLength (G.orbitIterate p m hm)
  rw [G.orbitLength_orbitIterate, G.primLength_orbitIterate,
    G.orbitLength_eq_repetitionCount_mul_primLength] at h1
  have hp := G.primLength_pos p
  exact_mod_cast (by push_cast; nlinarith :
    (G.repetitionCount (G.orbitIterate p m hm) : ℝ) = ((m * G.repetitionCount p : ℕ) : ℝ))

/-- A closed step list of step count `1` is already primitive (`takePrim` fixes its orbit). -/
theorem takePrim_mk_of_stepCount_eq_one {c : G.ClosedStepList} (h1 : c.stepCount = 1) :
    G.takePrim (PeriodicOrbit.mk c) = PeriodicOrbit.mk c := by
  rw [takePrim_mk, PeriodicOrbit.mk_eq_mk_iff]
  have hper : listPrimPeriod c.steps c.nonempty = 1 :=
    le_antisymm ((listPrimPeriod_le_length c.steps c.nonempty).trans_eq h1)
      (listPrimPeriod_pos c.steps c.nonempty)
  change c.steps.take (listPrimPeriod c.steps c.nonempty) ~r c.steps
  rw [hper, List.take_of_length_le h1.le]

/-- A closed step list of step count `2` not fixed by a `1`-step rotation is primitive. -/
theorem takePrim_mk_of_stepCount_eq_two {c : G.ClosedStepList} (h2 : c.stepCount = 2)
    (hne : c.steps.rotate 1 ≠ c.steps) :
    G.takePrim (PeriodicOrbit.mk c) = PeriodicOrbit.mk c := by
  rw [takePrim_mk, PeriodicOrbit.mk_eq_mk_iff]
  have hle := (listPrimPeriod_le_length c.steps c.nonempty).trans_eq h2
  have hpos := listPrimPeriod_pos c.steps c.nonempty
  have hne1 : listPrimPeriod c.steps c.nonempty ≠ 1 :=
    fun h ↦ hne (h ▸ rotate_listPrimPeriod c.steps c.nonempty)
  have hper : listPrimPeriod c.steps c.nonempty = 2 := by omega
  change c.steps.take (listPrimPeriod c.steps c.nonempty) ~r c.steps
  rw [hper, List.take_of_length_le h2.le]

end PrimitiveDecomposition
end PeriodicOrbits

end MetricGraph
