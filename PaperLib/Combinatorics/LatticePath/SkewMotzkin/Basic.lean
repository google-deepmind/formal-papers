/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.LatticePath.Motzkin
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Data.Sym.Sym2

/-!
# Quarter-Plane Skew Motzkin Steps, Paths, Subclasses, and Equivalences

Elementary steps `{up = (1, 1), down = (1, -1), flat = (1, 0), left = (-1, -1)}`, trajectories
`scanPoints` / `endPoint`, diagonal segment sets `upSegments` / `leftSegments`, quarter-plane skew
Motzkin paths `SkewMotzkinPath`, subclass predicates (`IsMotzkin`, `IsSkewDyck`, `IsDyck`),
finiteness, and canonical equivalences with `DyckWord` and `MotzkinPath`.

## Main declarations

- `Combinatorics.SkewMotzkinStep`, `Combinatorics.SkewMotzkinStep.scanPoints`,
  `Combinatorics.SkewMotzkinStep.endPoint`, `Combinatorics.SkewMotzkinStep.upSegments`,
  `Combinatorics.SkewMotzkinStep.leftSegments`: elementary steps, trajectories, and undirected
  diagonal segments with translation invariance.
- `Combinatorics.IsSkewMotzkinWord`, `Combinatorics.SkewMotzkinPath`,
  `Combinatorics.SkewMotzkinPath.IsMotzkin`, `Combinatorics.SkewMotzkinPath.IsSkewDyck`,
  `Combinatorics.SkewMotzkinPath.IsDyck`: quarter-plane skew Motzkin paths and subclasses.
- `Combinatorics.SkewMotzkinPath.dyckEquiv`, `Combinatorics.SkewMotzkinPath.motzkinLengthEquiv`:
  canonical equivalences to `DyckWord` and `MotzkinPath n 0 0`.

## References

* Jean-Luc Baril, Sergey Kirgizov, *Lattice paths with a first return decomposition constrained
  by the maximal height of a pattern*, arXiv:2110.02831 (2021) (source licensed under CC BY
  4.0).
-/

@[expose] public section

namespace Combinatorics

/-! ### Elementary skew Motzkin steps, trajectories, and diagonal segments -/

/-- Elementary lattice steps for quarter-plane skew Motzkin paths: `up = (1, 1)`, `down = (1, -1)`,
`flat = (1, 0)`, and `left = (-1, -1)`. -/
inductive SkewMotzkinStep : Type
  | up : SkewMotzkinStep
  | down : SkewMotzkinStep
  | flat : SkewMotzkinStep
  | left : SkewMotzkinStep
  deriving DecidableEq, Repr

namespace SkewMotzkinStep

/-- Finite enumeration of the four elementary skew Motzkin steps. -/
instance instFintype : Fintype SkewMotzkinStep where
  elems := ⟨[SkewMotzkinStep.up, .down, .flat, .left], by decide⟩
  complete s := by cases s <;> simp

/-- Horizontal displacement `Δx(s)` of a skew Motzkin step. -/
def dx : SkewMotzkinStep → ℤ
  | .up => 1
  | .down => 1
  | .flat => 1
  | .left => -1

@[simp, grind =] theorem dx_up : dx .up = 1 := rfl

@[simp, grind =] theorem dx_down : dx .down = 1 := rfl

@[simp, grind =] theorem dx_flat : dx .flat = 1 := rfl

@[simp, grind =] theorem dx_left : dx .left = -1 := rfl

/-- Vertical displacement `Δy(s)` of a skew Motzkin step. -/
def dy : SkewMotzkinStep → ℤ
  | .up => 1
  | .down => -1
  | .flat => 0
  | .left => -1

@[simp, grind =] theorem dy_up : dy .up = 1 := rfl

@[simp, grind =] theorem dy_down : dy .down = -1 := rfl

@[simp, grind =] theorem dy_flat : dy .flat = 0 := rfl

@[simp, grind =] theorem dy_left : dy .left = -1 := rfl

/-- Lattice displacement vector `(Δx(s), Δy(s)) ∈ ℤ × ℤ` of a skew Motzkin step. -/
def toVec (s : SkewMotzkinStep) : ℤ × ℤ := (s.dx, s.dy)

/-- Definitional unfolding of `toVec`. -/
theorem toVec_def (s : SkewMotzkinStep) : s.toVec = (s.dx, s.dy) := rfl

@[simp, grind =] theorem toVec_up : toVec .up = (1, 1) := rfl

@[simp, grind =] theorem toVec_down : toVec .down = (1, -1) := rfl

@[simp, grind =] theorem toVec_flat : toVec .flat = (1, 0) := rfl

@[simp, grind =] theorem toVec_left : toVec .left = (-1, -1) := rfl

/-- Every skew Motzkin step has non-negative diagonal increment `Δx(s) - Δy(s) ≥ 0`. -/
theorem dx_sub_dy_nonneg (s : SkewMotzkinStep) : 0 ≤ s.dx - s.dy := by cases s <;> decide

@[simp, grind =] theorem dx_sub_dy_eq_zero_iff (s : SkewMotzkinStep) :
    s.dx - s.dy = 0 ↔ s = .up ∨ s = .left := by cases s <;> decide

@[simp, grind =] theorem dy_eq_zero_iff (s : SkewMotzkinStep) :
    s.dy = 0 ↔ s = .flat := by cases s <;> decide

/-- Every skew Motzkin step increases the ordinate by at most `1`. -/
theorem dy_le_one (s : SkewMotzkinStep) : s.dy ≤ 1 := by cases s <;> decide

@[simp, grind =] theorem dy_eq_one_iff (s : SkewMotzkinStep) :
    s.dy = 1 ↔ s = .up := by cases s <;> decide

@[simp, grind =] theorem dy_eq_neg_one_iff (s : SkewMotzkinStep) :
    s.dy = -1 ↔ s = .down ∨ s = .left := by cases s <;> decide

/-- Sequence of lattice vertices visited by `w` starting from `p₀ ∈ ℤ × ℤ`. -/
def scanPoints (p₀ : ℤ × ℤ) : List SkewMotzkinStep → List (ℤ × ℤ)
  | [] => [p₀]
  | s :: w => p₀ :: scanPoints (p₀.1 + s.dx, p₀.2 + s.dy) w

@[simp, grind =] theorem scanPoints_nil (p₀ : ℤ × ℤ) : scanPoints p₀ [] = [p₀] := rfl

@[simp, grind =] theorem scanPoints_cons (p₀ : ℤ × ℤ) (s : SkewMotzkinStep)
    (w : List SkewMotzkinStep) :
    scanPoints p₀ (s :: w) = p₀ :: scanPoints (p₀.1 + s.dx, p₀.2 + s.dy) w := rfl

@[simp, grind =] theorem length_scanPoints (p₀ : ℤ × ℤ) (w : List SkewMotzkinStep) :
    (scanPoints p₀ w).length = w.length + 1 := by
  induction w generalizing p₀ with | nil => rfl | cons _ _ ih => simp [ih]

/-- The starting vertex `p₀` belongs to `scanPoints p₀ w`. -/
theorem self_mem_scanPoints (p₀ : ℤ × ℤ) (w : List SkewMotzkinStep) :
    p₀ ∈ scanPoints p₀ w := by cases w <;> simp

/-- Final lattice vertex reached by `w` starting from `p₀ ∈ ℤ × ℤ`. -/
def endPoint (p₀ : ℤ × ℤ) : List SkewMotzkinStep → ℤ × ℤ
  | [] => p₀
  | s :: w => endPoint (p₀.1 + s.dx, p₀.2 + s.dy) w

@[simp, grind =] theorem endPoint_nil (p₀ : ℤ × ℤ) : endPoint p₀ [] = p₀ := rfl

@[simp, grind =] theorem endPoint_cons (p₀ : ℤ × ℤ) (s : SkewMotzkinStep)
    (w : List SkewMotzkinStep) :
    endPoint p₀ (s :: w) = endPoint (p₀.1 + s.dx, p₀.2 + s.dy) w := rfl

@[simp, grind =] theorem endPoint_append (p₀ : ℤ × ℤ) (u v : List SkewMotzkinStep) :
    endPoint p₀ (u ++ v) = endPoint (endPoint p₀ u) v := by
  induction u generalizing p₀ with | nil => rfl | cons _ _ ih => exact ih _

/-- The endpoint `endPoint p₀ w` belongs to `scanPoints p₀ w`. -/
theorem endPoint_mem_scanPoints (p₀ : ℤ × ℤ) (w : List SkewMotzkinStep) :
    endPoint p₀ w ∈ scanPoints p₀ w := by
  induction w generalizing p₀ with
  | nil => simp
  | cons _ _ ih => exact List.mem_cons_of_mem _ (ih _)

private lemma shift_step_pt (p₀ δ : ℤ × ℤ) (s : SkewMotzkinStep) :
    ((p₀ + δ).1 + s.dx, (p₀ + δ).2 + s.dy) = (p₀.1 + s.dx, p₀.2 + s.dy) + δ :=
  Prod.ext (add_right_comm p₀.1 δ.1 s.dx) (add_right_comm p₀.2 δ.2 s.dy)

/-- Translation covariance of `scanPoints` under shifting the starting point by `δ ∈ ℤ × ℤ`. -/
theorem scanPoints_add (p₀ δ : ℤ × ℤ) (w : List SkewMotzkinStep) :
    scanPoints (p₀ + δ) w = (scanPoints p₀ w).map (· + δ) := by
  induction w generalizing p₀ with
  | nil => rfl
  | cons s w ih => rw [scanPoints_cons, shift_step_pt, ih, scanPoints_cons]; rfl

/-- Translation covariance of `endPoint` under shifting the starting point by `δ ∈ ℤ × ℤ`. -/
theorem endPoint_add (p₀ δ : ℤ × ℤ) (w : List SkewMotzkinStep) :
    endPoint (p₀ + δ) w = endPoint p₀ w + δ := by
  induction w generalizing p₀ with
  | nil => rfl
  | cons s w ih => rw [endPoint_cons, shift_step_pt, ih, endPoint_cons]

/-- Vertices of a concatenated step word `u ++ v` split between `u` and the shifted `v`. -/
theorem mem_scanPoints_append {p₀ pt : ℤ × ℤ} {u v : List SkewMotzkinStep} :
    pt ∈ scanPoints p₀ (u ++ v) ↔
      pt ∈ scanPoints p₀ u ∨ pt ∈ scanPoints (endPoint p₀ u) v := by
  induction u generalizing p₀ with
  | nil =>
    simp only [List.nil_append, scanPoints_nil, endPoint_nil, List.mem_singleton]
    exact ⟨Or.inr, fun h ↦ h.elim (fun e ↦ e ▸ self_mem_scanPoints _ _) id⟩
  | cons _ _ ih =>
    simp only [List.cons_append, scanPoints_cons, List.mem_cons, endPoint_cons, ih, or_assoc]

/-- The index-`0` element of `scanPoints p₀ w` is `p₀`. -/
theorem getElem_scanPoints_zero (p₀ : ℤ × ℤ) (w : List SkewMotzkinStep) :
    (scanPoints p₀ w)[0]'(by simp) = p₀ := by cases w <;> rfl

/-- The final element (at index `w.length`) of `scanPoints p₀ w` is `endPoint p₀ w`. -/
theorem getElem_scanPoints_length (p₀ : ℤ × ℤ) (w : List SkewMotzkinStep) :
    (scanPoints p₀ w)[w.length]'(by simp) = endPoint p₀ w := by
  induction w generalizing p₀ with
  | nil => rfl
  | cons s w ih => simpa using ih (p₀.1 + s.dx, p₀.2 + s.dy)

/-- Successor step formula for `(scanPoints p₀ w)[i + 1]`. -/
theorem getElem_scanPoints_succ (p₀ : ℤ × ℤ) (w : List SkewMotzkinStep)
    {i : ℕ} (hi : i < w.length) :
    (scanPoints p₀ w)[i + 1]'(by simp; omega) =
      let pt := (scanPoints p₀ w)[i]'(by simp; omega)
      (pt.1 + (w[i]'hi).dx, pt.2 + (w[i]'hi).dy) := by
  induction w generalizing p₀ i with
  | nil => simp at hi
  | cons s w ih =>
    cases i with
    | zero => simp [getElem_scanPoints_zero]
    | succ j => simpa using ih (p₀.1 + s.dx, p₀.2 + s.dy) (Nat.lt_of_succ_lt_succ hi)

/-- Indexing `scanPoints p₀ (u ++ v)` at `i ≤ u.length` agrees with `scanPoints p₀ u`. -/
theorem getElem_scanPoints_append_left (p₀ : ℤ × ℤ) (u v : List SkewMotzkinStep)
    {i : ℕ} (hi : i ≤ u.length) :
    (scanPoints p₀ (u ++ v))[i]'(by simp; omega) =
      (scanPoints p₀ u)[i]'(by simp; omega) := by
  induction u generalizing p₀ i with
  | nil => obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi; simp [getElem_scanPoints_zero]
  | cons _ _ ih => cases i with | zero => rfl | succ j => exact ih _ (Nat.le_of_succ_le_succ hi)

/-- Indexing `scanPoints p₀ (u ++ v)` at `u.length + j` agrees with `scanPoints` on `v`. -/
theorem getElem_scanPoints_append_right (p₀ : ℤ × ℤ) (u v : List SkewMotzkinStep)
    {j : ℕ} (hj : j ≤ v.length) :
    (scanPoints p₀ (u ++ v))[u.length + j]'(by simp; omega) =
      (scanPoints (endPoint p₀ u) v)[j]'(by simp; omega) := by
  induction u generalizing p₀ with
  | nil => simp
  | cons s u ih => simpa [Nat.succ_add] using ih (p₀.1 + s.dx, p₀.2 + s.dy)

/-- Diagonal monotonicity lower bound: `x - y` never decreases along `scanPoints p₀ w`. -/
theorem sub_le_sub_of_mem_scanPoints {p₀ pt : ℤ × ℤ} {w : List SkewMotzkinStep}
    (h : pt ∈ scanPoints p₀ w) : p₀.1 - p₀.2 ≤ pt.1 - pt.2 := by
  induction w generalizing p₀ with
  | nil => simp only [scanPoints_nil, List.mem_singleton] at h; subst h; exact le_rfl
  | cons s w ih =>
    rcases List.mem_cons.mp h with rfl | hmem
    · exact le_rfl
    · have hstep := s.dx_sub_dy_nonneg; have hrec := ih hmem; omega

/-- Diagonal monotonicity upper bound: `x - y` along `scanPoints p₀ w` is bounded by `endPoint`. -/
theorem sub_le_endPoint_sub_of_mem_scanPoints {p₀ pt : ℤ × ℤ} {w : List SkewMotzkinStep}
    (h : pt ∈ scanPoints p₀ w) :
    pt.1 - pt.2 ≤ (endPoint p₀ w).1 - (endPoint p₀ w).2 := by
  induction w generalizing p₀ with
  | nil =>
    simp only [scanPoints_nil, List.mem_singleton, endPoint_nil] at h ⊢; subst h; exact le_rfl
  | cons s w ih =>
    rcases List.mem_cons.mp h with rfl | hmem
    · have hstep := s.dx_sub_dy_nonneg
      have hend := sub_le_sub_of_mem_scanPoints
        (endPoint_mem_scanPoints (pt.1 + s.dx, pt.2 + s.dy) w)
      simp only [endPoint_cons]; omega
    · exact ih hmem

/-- Every vertex along a skew-Motzkin step word starting at `(0, 0)` satisfies `y ≤ x`. -/
theorem snd_le_fst_of_mem_scanPoints_zero {pt : ℤ × ℤ} {w : List SkewMotzkinStep}
    (h : pt ∈ scanPoints (0, 0) w) : pt.2 ≤ pt.1 := by
  have hsub := sub_le_sub_of_mem_scanPoints h; omega

/-- Net ordinate balance of `endPoint p₀ w` in terms of `up`, `down`, and `left` step counts. -/
theorem endPoint_snd_eq (p₀ : ℤ × ℤ) (w : List SkewMotzkinStep) :
    (endPoint p₀ w).2 =
      p₀.2 + (w.count .up : ℤ) - (w.count .down : ℤ) - (w.count .left : ℤ) := by
  induction w generalizing p₀ with
  | nil => simp
  | cons s w ih => rw [endPoint_cons, ih]; cases s <;> simp <;> omega

/-- Finite set of undirected unit north-east segments traversed by `up` steps of `w` from `p₀`. -/
def upSegments (p₀ : ℤ × ℤ) : List SkewMotzkinStep → Finset (Sym2 (ℤ × ℤ))
  | [] => ∅
  | s :: w =>
    let p₁ := (p₀.1 + s.dx, p₀.2 + s.dy)
    if s = .up then insert s(p₀, p₁) (upSegments p₁ w) else upSegments p₁ w

@[simp, grind =] theorem upSegments_nil (p₀ : ℤ × ℤ) : upSegments p₀ [] = ∅ := rfl

@[simp, grind =] theorem upSegments_cons_up (p₀ : ℤ × ℤ) (w : List SkewMotzkinStep) :
    upSegments p₀ (.up :: w) =
      insert s(p₀, (p₀.1 + 1, p₀.2 + 1)) (upSegments (p₀.1 + 1, p₀.2 + 1) w) := rfl

@[simp, grind =] theorem upSegments_cons_ne_up (p₀ : ℤ × ℤ) {s : SkewMotzkinStep} (hs : s ≠ .up)
    (w : List SkewMotzkinStep) :
    upSegments p₀ (s :: w) = upSegments (p₀.1 + s.dx, p₀.2 + s.dy) w := by simp [upSegments, hs]

/-- Finite set of undirected unit south-west segments traversed by `left` steps of `w` from `p₀`. -/
def leftSegments (p₀ : ℤ × ℤ) : List SkewMotzkinStep → Finset (Sym2 (ℤ × ℤ))
  | [] => ∅
  | s :: w =>
    let p₁ := (p₀.1 + s.dx, p₀.2 + s.dy)
    if s = .left then insert s(p₀, p₁) (leftSegments p₁ w) else leftSegments p₁ w

@[simp, grind =] theorem leftSegments_nil (p₀ : ℤ × ℤ) : leftSegments p₀ [] = ∅ := rfl

@[simp, grind =] theorem leftSegments_cons_left (p₀ : ℤ × ℤ) (w : List SkewMotzkinStep) :
    leftSegments p₀ (.left :: w) =
      insert s(p₀, (p₀.1 - 1, p₀.2 - 1)) (leftSegments (p₀.1 - 1, p₀.2 - 1) w) := by
  simp [leftSegments, sub_eq_add_neg]

@[simp, grind =] theorem leftSegments_cons_ne_left (p₀ : ℤ × ℤ) {s : SkewMotzkinStep}
    (hs : s ≠ .left) (w : List SkewMotzkinStep) :
    leftSegments p₀ (s :: w) = leftSegments (p₀.1 + s.dx, p₀.2 + s.dy) w := by
  simp [leftSegments, hs]

@[simp, grind =] theorem upSegments_append (p₀ : ℤ × ℤ) (u v : List SkewMotzkinStep) :
    upSegments p₀ (u ++ v) = upSegments p₀ u ∪ upSegments (endPoint p₀ u) v := by
  induction u generalizing p₀ with
  | nil => simp
  | cons s u ih => simp only [List.cons_append, upSegments, endPoint_cons]; split_ifs <;>
    simp [ih, Finset.insert_union]

@[simp, grind =] theorem leftSegments_append (p₀ : ℤ × ℤ) (u v : List SkewMotzkinStep) :
    leftSegments p₀ (u ++ v) = leftSegments p₀ u ∪ leftSegments (endPoint p₀ u) v := by
  induction u generalizing p₀ with
  | nil => simp
  | cons s u ih => simp only [List.cons_append, leftSegments, endPoint_cons]; split_ifs <;>
    simp [ih, Finset.insert_union]

/-- Words containing no `.left` step have empty `leftSegments`. -/
theorem leftSegments_eq_empty_of_forall_ne_left (p₀ : ℤ × ℤ) {w : List SkewMotzkinStep}
    (hw : ∀ s ∈ w, s ≠ .left) : leftSegments p₀ w = ∅ := by
  induction w generalizing p₀ with
  | nil => rfl
  | cons s w ih =>
    rw [leftSegments_cons_ne_left _ (hw s List.mem_cons_self)]
    exact ih _ fun t ht ↦ hw t (List.mem_cons_of_mem _ ht)

/-- Translation covariance of `upSegments` under shifting the starting point by `δ ∈ ℤ × ℤ`. -/
theorem upSegments_add (p₀ δ : ℤ × ℤ) (w : List SkewMotzkinStep) :
    upSegments (p₀ + δ) w = (upSegments p₀ w).image (Sym2.map (· + δ)) := by
  induction w generalizing p₀ with
  | nil => simp
  | cons s w ih =>
    simp only [upSegments, shift_step_pt]; split_ifs <;> simp [ih, Finset.image_insert]

/-- Translation covariance of `leftSegments` under shifting the starting point by `δ ∈ ℤ × ℤ`. -/
theorem leftSegments_add (p₀ δ : ℤ × ℤ) (w : List SkewMotzkinStep) :
    leftSegments (p₀ + δ) w = (leftSegments p₀ w).image (Sym2.map (· + δ)) := by
  induction w generalizing p₀ with
  | nil => simp
  | cons s w ih =>
    simp only [leftSegments, shift_step_pt]; split_ifs <;> simp [ih, Finset.image_insert]

/-- Translation invariance of segment disjointness under shifting the starting point by `δ`. -/
@[simp, grind =] theorem disjoint_upSegments_leftSegments_add (p₀ δ : ℤ × ℤ)
    (w : List SkewMotzkinStep) :
    Disjoint (upSegments (p₀ + δ) w) (leftSegments (p₀ + δ) w) ↔
      Disjoint (upSegments p₀ w) (leftSegments p₀ w) := by
  rw [upSegments_add, leftSegments_add]
  exact Finset.disjoint_image (Sym2.map.injective (add_left_injective δ))

theorem disjoint_upSegments_leftSegments_iff (p₀ : ℤ × ℤ) (w : List SkewMotzkinStep) :
    Disjoint (upSegments p₀ w) (leftSegments p₀ w) ↔
      Disjoint (upSegments (0, 0) w) (leftSegments (0, 0) w) := by
  have h := disjoint_upSegments_leftSegments_add (0, 0) p₀ w
  have hz : (0, 0) + p₀ = p₀ := Prod.ext (Int.zero_add p₀.1) (Int.zero_add p₀.2)
  rwa [hz] at h

theorem unitDiagSeg_eq_iff {p q : ℤ × ℤ} :
    s(p, (p.1 + 1, p.2 + 1)) = s(q, (q.1 + 1, q.2 + 1)) ↔ p = q := by
  rw [Sym2.eq_iff]
  constructor
  · rintro (⟨rfl, _⟩ | ⟨rfl, h2⟩)
    · rfl
    · have := congrArg Prod.snd h2; dsimp at this; omega
  · rintro rfl; exact Or.inl ⟨rfl, rfl⟩

/-- Every segment in `upSegments p₀ w` or `leftSegments p₀ w` has south-west base vertex in
`scanPoints p₀ w`. -/
theorem exists_base_of_mem_segments {p₀ : ℤ × ℤ} {w : List SkewMotzkinStep}
    {e : Sym2 (ℤ × ℤ)} (he : e ∈ upSegments p₀ w ∨ e ∈ leftSegments p₀ w) :
    ∃ p ∈ scanPoints p₀ w, e = s(p, (p.1 + 1, p.2 + 1)) := by
  induction w generalizing p₀ with
  | nil => simp at he
  | cons s w ih =>
    rcases he with heU | heL
    · simp only [upSegments] at heU
      split_ifs at heU with hs
      · subst hs
        rcases Finset.mem_insert.mp heU with rfl | heU'
        · exact ⟨p₀, self_mem_scanPoints _ _, rfl⟩
        · rcases ih (Or.inl heU') with ⟨p, hp, rfl⟩; exact ⟨p, List.mem_cons_of_mem _ hp, rfl⟩
      · rcases ih (Or.inl heU) with ⟨p, hp, rfl⟩; exact ⟨p, List.mem_cons_of_mem _ hp, rfl⟩
    · simp only [leftSegments] at heL
      split_ifs at heL with hs
      · subst hs
        rcases Finset.mem_insert.mp heL with rfl | heL'
        · refine ⟨(p₀.1 + -1, p₀.2 + -1),
            List.mem_cons_of_mem _ (self_mem_scanPoints _ _), ?_⟩
          have hq : (p₀.1 + -1 + 1, p₀.2 + -1 + 1) = p₀ := Prod.ext (by omega) (by omega)
          rw [hq, dx_left, dy_left, Sym2.eq_swap]
        · rcases ih (Or.inr heL') with ⟨p, hp, rfl⟩; exact ⟨p, List.mem_cons_of_mem _ hp, rfl⟩
      · rcases ih (Or.inr heL) with ⟨p, hp, rfl⟩; exact ⟨p, List.mem_cons_of_mem _ hp, rfl⟩

/-- Disjoint vertex trajectories force disjointness between `upSegments p₀ u` and
`leftSegments q₀ v`. -/
theorem disjoint_segments_of_ne_base {p₀ q₀ : ℤ × ℤ} {u v : List SkewMotzkinStep}
    (hsep : ∀ p ∈ scanPoints p₀ u, ∀ q ∈ scanPoints q₀ v, p ≠ q) :
    Disjoint (upSegments p₀ u) (leftSegments q₀ v) := by
  refine Finset.disjoint_left.mpr fun e heU heL ↦ ?_
  rcases exists_base_of_mem_segments (Or.inl heU) with ⟨p, hp, rfl⟩
  rcases exists_base_of_mem_segments (Or.inr heL) with ⟨q, hq, heq⟩
  exact hsep p hp q hq (unitDiagSeg_eq_iff.mp heq)

/-- If `p ∉ scanPoints p₀ w`, the unit diagonal segment based at `p` lies outside both
`upSegments p₀ w` and `leftSegments p₀ w`. -/
theorem unitDiagSeg_notMem_segments {p p₀ : ℤ × ℤ} {w : List SkewMotzkinStep}
    (hp : p ∉ scanPoints p₀ w) :
    s(p, (p.1 + 1, p.2 + 1)) ∉ upSegments p₀ w ∧
      s(p, (p.1 + 1, p.2 + 1)) ∉ leftSegments p₀ w :=
  ⟨fun h ↦ by
      rcases exists_base_of_mem_segments (Or.inl h) with ⟨q, hq, heq⟩
      exact hp (unitDiagSeg_eq_iff.mp heq ▸ hq),
    fun h ↦ by
      rcases exists_base_of_mem_segments (Or.inr h) with ⟨q, hq, heq⟩
      exact hp (unitDiagSeg_eq_iff.mp heq ▸ hq)⟩

end SkewMotzkinStep

/-! ### Embeddings of Dyck and Motzkin steps -/

end Combinatorics

namespace DyckStep

open Combinatorics (SkewMotzkinStep)

/-- Canonical embedding of `DyckStep` (`U`, `D`) into `Combinatorics.SkewMotzkinStep`. -/
def toSkewMotzkinStep : DyckStep → SkewMotzkinStep | .U => .up | .D => .down

@[simp, grind =] theorem toSkewMotzkinStep_U :
    DyckStep.U.toSkewMotzkinStep = .up := rfl

@[simp, grind =] theorem toSkewMotzkinStep_D :
    DyckStep.D.toSkewMotzkinStep = .down := rfl

/-- Injectivity of `DyckStep.toSkewMotzkinStep`. -/
theorem toSkewMotzkinStep_injective :
    Function.Injective toSkewMotzkinStep := fun a b h ↦ by
  cases a <;> cases b <;> simp at h ⊢

@[simp] theorem toSkewMotzkinStep_ne_flat (s : DyckStep) :
    s.toSkewMotzkinStep ≠ .flat := by cases s <;> decide

@[simp] theorem toSkewMotzkinStep_ne_left (s : DyckStep) :
    s.toSkewMotzkinStep ≠ .left := by cases s <;> decide

end DyckStep

namespace Combinatorics

/-- Canonical embedding of `MotzkinStep` (`up`, `level`, `down`) into `SkewMotzkinStep`. -/
def MotzkinStep.toSkewMotzkinStep : MotzkinStep → SkewMotzkinStep
  | .up => .up | .level => .flat | .down => .down

@[simp, grind =] theorem MotzkinStep.toSkewMotzkinStep_up :
    MotzkinStep.up.toSkewMotzkinStep = .up := rfl

@[simp, grind =] theorem MotzkinStep.toSkewMotzkinStep_level :
    MotzkinStep.level.toSkewMotzkinStep = .flat := rfl

@[simp, grind =] theorem MotzkinStep.toSkewMotzkinStep_down :
    MotzkinStep.down.toSkewMotzkinStep = .down := rfl

/-- Injectivity of `MotzkinStep.toSkewMotzkinStep`. -/
theorem MotzkinStep.toSkewMotzkinStep_injective :
    Function.Injective MotzkinStep.toSkewMotzkinStep := fun a b h ↦ by
  cases a <;> cases b <;> simp at h ⊢

@[simp] theorem MotzkinStep.toSkewMotzkinStep_ne_left (s : MotzkinStep) :
    s.toSkewMotzkinStep ≠ .left := by cases s <;> decide

/-! ### Quarter-plane skew Motzkin paths, subclasses, finiteness, and equivalences -/

/-- Predicate asserting that `w` traces a quarter-plane skew Motzkin path from `(0, 0)`:
all vertices lie in `ℕ × ℕ` (`0 ≤ x ∧ 0 ≤ y`), the final ordinate is `0`, and `upSegments` is
disjoint from `leftSegments`. -/
def IsSkewMotzkinWord (w : List SkewMotzkinStep) : Prop :=
  (∀ pt ∈ SkewMotzkinStep.scanPoints (0, 0) w, 0 ≤ pt.1 ∧ 0 ≤ pt.2) ∧
    (SkewMotzkinStep.endPoint (0, 0) w).2 = 0 ∧
    Disjoint (SkewMotzkinStep.upSegments (0, 0) w) (SkewMotzkinStep.leftSegments (0, 0) w)

/-- Definitional unfolding of `IsSkewMotzkinWord`. -/
theorem isSkewMotzkinWord_def (w : List SkewMotzkinStep) :
    IsSkewMotzkinWord w =
      ((∀ pt ∈ SkewMotzkinStep.scanPoints (0, 0) w, 0 ≤ pt.1 ∧ 0 ≤ pt.2) ∧
        (SkewMotzkinStep.endPoint (0, 0) w).2 = 0 ∧
        Disjoint (SkewMotzkinStep.upSegments (0, 0) w)
          (SkewMotzkinStep.leftSegments (0, 0) w)) := rfl

@[grind =] theorem isSkewMotzkinWord_iff (w : List SkewMotzkinStep) :
    IsSkewMotzkinWord w ↔
      (∀ pt ∈ SkewMotzkinStep.scanPoints (0, 0) w, 0 ≤ pt.1 ∧ 0 ≤ pt.2) ∧
        (SkewMotzkinStep.endPoint (0, 0) w).2 = 0 ∧
        Disjoint (SkewMotzkinStep.upSegments (0, 0) w)
          (SkewMotzkinStep.leftSegments (0, 0) w) := Iff.rfl

/-- Decidability of `IsSkewMotzkinWord`. -/
instance instDecidableIsSkewMotzkinWord (w : List SkewMotzkinStep) :
    Decidable (IsSkewMotzkinWord w) :=
  decidable_of_iff
    (((SkewMotzkinStep.scanPoints (0, 0) w).all fun pt ↦ decide (0 ≤ pt.1 ∧ 0 ≤ pt.2)) = true ∧
      (SkewMotzkinStep.endPoint (0, 0) w).2 = 0 ∧
      Disjoint (SkewMotzkinStep.upSegments (0, 0) w) (SkewMotzkinStep.leftSegments (0, 0) w))
    (by simp [isSkewMotzkinWord_iff])

/-- Because `y ≤ x` holds automatically along every word starting at `(0, 0)`, quarter-plane
non-negativity `0 ≤ x ∧ 0 ≤ y` is equivalent to ordinate non-negativity `0 ≤ y`. -/
theorem isSkewMotzkinWord_iff_snd_nonneg (w : List SkewMotzkinStep) :
    IsSkewMotzkinWord w ↔
      (∀ pt ∈ SkewMotzkinStep.scanPoints (0, 0) w, 0 ≤ pt.2) ∧
        (SkewMotzkinStep.endPoint (0, 0) w).2 = 0 ∧
        Disjoint (SkewMotzkinStep.upSegments (0, 0) w)
          (SkewMotzkinStep.leftSegments (0, 0) w) := by
  rw [isSkewMotzkinWord_iff]
  refine and_congr_left' ⟨fun h pt hpt ↦ (h pt hpt).2, fun h pt hpt ↦ ⟨?_, h pt hpt⟩⟩
  exact le_trans (h pt hpt) (SkewMotzkinStep.snd_le_fst_of_mem_scanPoints_zero hpt)

@[simp] theorem isSkewMotzkinWord_nil : IsSkewMotzkinWord [] := by decide

/-- A **quarter-plane skew Motzkin path** starting at `(0, 0)` and returning to ordinate `0`
without overlapping `up` and `left` diagonal segments. -/
@[ext]
structure SkewMotzkinPath : Type where
  /-- Underlying sequence of skew Motzkin steps. -/
  toList : List SkewMotzkinStep
  /-- Proof that `toList` satisfies the quarter-plane skew Motzkin conditions. -/
  isSkewMotzkin : IsSkewMotzkinWord toList
  deriving DecidableEq

namespace SkewMotzkinPath

/-- Empty skew Motzkin path `0` (`[]`). -/
instance instZero : Zero SkewMotzkinPath := ⟨⟨[], isSkewMotzkinWord_nil⟩⟩

@[simp, grind =] theorem toList_zero : (0 : SkewMotzkinPath).toList = [] := rfl

@[simp, grind =] theorem mk_nil : (⟨[], isSkewMotzkinWord_nil⟩ : SkewMotzkinPath) = 0 := rfl

@[simp, grind =] theorem toList_eq_nil_iff (P : SkewMotzkinPath) : P.toList = [] ↔ P = 0 := by
  rw [SkewMotzkinPath.ext_iff, toList_zero]

theorem toList_ne_nil_iff (P : SkewMotzkinPath) : P.toList ≠ [] ↔ P ≠ 0 :=
  (toList_eq_nil_iff P).not

/-- Total number of steps in `P`. -/
def length (P : SkewMotzkinPath) : ℕ := P.toList.length

/-- Definitional unfolding of `SkewMotzkinPath.length`. -/
theorem length_def (P : SkewMotzkinPath) : P.length = P.toList.length := rfl

@[simp, grind =] theorem length_zero : (0 : SkewMotzkinPath).length = 0 := rfl

@[simp, grind =] theorem length_eq_zero_iff (P : SkewMotzkinPath) : P.length = 0 ↔ P = 0 := by
  rw [length_def, List.length_eq_zero_iff, toList_eq_nil_iff]

/-- Semilength of `P`, defined as the number of `up` steps in `P`. -/
def semilength (P : SkewMotzkinPath) : ℕ := P.toList.count .up

/-- Definitional unfolding of `SkewMotzkinPath.semilength`. -/
theorem semilength_def (P : SkewMotzkinPath) : P.semilength = P.toList.count .up := rfl

@[simp, grind =] theorem semilength_zero : (0 : SkewMotzkinPath).semilength = 0 := rfl

/-- Every vertex along a skew Motzkin path has non-negative abscissa. -/
theorem fst_nonneg_of_mem_scanPoints (P : SkewMotzkinPath) {pt : ℤ × ℤ}
    (hpt : pt ∈ SkewMotzkinStep.scanPoints (0, 0) P.toList) : 0 ≤ pt.1 :=
  (P.isSkewMotzkin.1 pt hpt).1

/-- Every vertex along a skew Motzkin path has non-negative ordinate. -/
theorem snd_nonneg_of_mem_scanPoints (P : SkewMotzkinPath) {pt : ℤ × ℤ}
    (hpt : pt ∈ SkewMotzkinStep.scanPoints (0, 0) P.toList) : 0 ≤ pt.2 :=
  (P.isSkewMotzkin.1 pt hpt).2

@[simp, grind =] theorem endPoint_snd (P : SkewMotzkinPath) :
    (SkewMotzkinStep.endPoint (0, 0) P.toList).2 = 0 := P.isSkewMotzkin.2.1

/-- The final abscissa of a skew Motzkin path is non-negative. -/
theorem endPoint_fst_nonneg (P : SkewMotzkinPath) :
    0 ≤ (SkewMotzkinStep.endPoint (0, 0) P.toList).1 :=
  P.fst_nonneg_of_mem_scanPoints (SkewMotzkinStep.endPoint_mem_scanPoints _ _)

/-- A skew Motzkin path has disjoint `upSegments` and `leftSegments`. -/
theorem disjoint_upSegments_leftSegments (P : SkewMotzkinPath) :
    Disjoint (SkewMotzkinStep.upSegments (0, 0) P.toList)
      (SkewMotzkinStep.leftSegments (0, 0) P.toList) := P.isSkewMotzkin.2.2

private lemma exists_up_left_factor :
    ∀ u : List SkewMotzkinStep,
      (∀ s ∈ SkewMotzkinStep.up :: u, s = .up ∨ s = .left) →
      SkewMotzkinStep.left ∈ u →
      ∃ a b, SkewMotzkinStep.up :: u = a ++ .up :: .left :: b
  | [], _, hmem => by simp at hmem
  | .left :: b, _, _ => ⟨[], b, rfl⟩
  | .up :: u', hall, hmem => by
    have hmem' : SkewMotzkinStep.left ∈ u' := by simpa using hmem
    rcases exists_up_left_factor u' (fun s hs ↦ hall s (List.mem_cons_of_mem _ hs)) hmem' with
      ⟨a, b, hab⟩
    exact ⟨.up :: a, b, by simpa using congrArg (SkewMotzkinStep.up :: ·) hab⟩
  | .down :: _, hall, _ =>
    False.elim (by simpa using hall .down (List.mem_cons_of_mem _ List.mem_cons_self))
  | .flat :: _, hall, _ =>
    False.elim (by simpa using hall .flat (List.mem_cons_of_mem _ List.mem_cons_self))

/-- Every nonempty skew Motzkin path ends at a strictly positive abscissa `x_end ≥ 1`. -/
theorem one_le_endPoint_fst_of_ne_zero {P : SkewMotzkinPath} (hP : P ≠ 0) :
    1 ≤ (SkewMotzkinStep.endPoint (0, 0) P.toList).1 := by
  by_contra hlt
  have hnonneg := P.endPoint_fst_nonneg; have hy0 := P.endPoint_snd
  have hall : ∀ s ∈ P.toList, s = .up ∨ s = .left := by
    have haux : ∀ (w : List SkewMotzkinStep) (p₀ : ℤ × ℤ),
        (SkewMotzkinStep.endPoint p₀ w).1 - (SkewMotzkinStep.endPoint p₀ w).2 = p₀.1 - p₀.2 →
        ∀ s ∈ w, s = .up ∨ s = .left := by
      intro w; induction w with
      | nil => intro _ _ s hs; simp at hs
      | cons t w ih =>
        intro p₀ hend s hs; rw [SkewMotzkinStep.endPoint_cons] at hend
        have hstep := t.dx_sub_dy_nonneg
        have hmono := SkewMotzkinStep.sub_le_sub_of_mem_scanPoints
          (SkewMotzkinStep.endPoint_mem_scanPoints (p₀.1 + t.dx, p₀.2 + t.dy) w)
        rcases List.mem_cons.mp hs with rfl | hs'
        · exact (SkewMotzkinStep.dx_sub_dy_eq_zero_iff s).mp (by omega)
        · exact ih (p₀.1 + t.dx, p₀.2 + t.dy) (by omega) s hs'
    exact haux P.toList (0, 0) (by omega)
  rcases hlist : P.toList with _ | ⟨s₀, u⟩
  · exact hP ((toList_eq_nil_iff P).mp hlist)
  · have hs₀ : s₀ = .up := by
      rcases hall s₀ (hlist ▸ List.mem_cons_self) with rfl | rfl
      · rfl
      · have hpt : (-1, -1) ∈ SkewMotzkinStep.scanPoints (0, 0) P.toList := by
          rw [hlist, SkewMotzkinStep.scanPoints_cons]
          exact List.mem_cons_of_mem _ (SkewMotzkinStep.self_mem_scanPoints _ _)
        have hy := P.snd_nonneg_of_mem_scanPoints hpt; omega
    subst hs₀
    have hleft_mem : SkewMotzkinStep.left ∈ u := by
      have hbal := SkewMotzkinStep.endPoint_snd_eq (0, 0) (.up :: u)
      rw [← hlist, hy0] at hbal; by_contra hno
      have hc : (SkewMotzkinStep.up :: u).count .left = 0 :=
        List.count_eq_zero.mpr (by simp [hno])
      have hd : (SkewMotzkinStep.up :: u).count .down = 0 :=
        List.count_eq_zero.mpr fun hd ↦ by rcases hall .down (hlist ▸ hd) with h | h <;> cases h
      have hup : 1 ≤ (SkewMotzkinStep.up :: u).count .up := by simp
      rw [hlist] at hbal; omega
    rcases exists_up_left_factor u (hlist ▸ hall) hleft_mem with ⟨a, b, hab⟩
    have hdisj := P.disjoint_upSegments_leftSegments
    rw [hlist, hab, SkewMotzkinStep.upSegments_append, SkewMotzkinStep.leftSegments_append,
      SkewMotzkinStep.upSegments_cons_up, SkewMotzkinStep.leftSegments_cons_ne_left _ (by decide),
      SkewMotzkinStep.leftSegments_cons_left] at hdisj
    set q := SkewMotzkinStep.endPoint (0, 0) a
    have hswap : s((q.1 + 1, q.2 + 1), (q.1 + 1 - 1, q.2 + 1 - 1)) = s(q, (q.1 + 1, q.2 + 1)) := by
      have hq : (q.1 + 1 - 1, q.2 + 1 - 1) = q := Prod.ext (by omega) (by omega)
      rw [hq, Sym2.eq_swap]
    exact Finset.disjoint_left.mp hdisj
      (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
      (hswap ▸ Finset.mem_union_right _ (Finset.mem_insert_self _ _))

/-- In every skew Motzkin path, the number of `up` steps equals `down` steps plus `left` steps. -/
theorem count_up_eq_count_down_add_count_left (P : SkewMotzkinPath) :
    P.toList.count .up = P.toList.count .down + P.toList.count .left := by
  have h := SkewMotzkinStep.endPoint_snd_eq (0, 0) P.toList; rw [P.endPoint_snd] at h; omega

/-- Every skew Motzkin path satisfies `length = 2 * semilength + count flat`. -/
theorem length_eq_two_mul_semilength_add_count_flat (P : SkewMotzkinPath) :
    P.length = 2 * P.semilength + P.toList.count .flat := by
  have hsum : ∀ w : List SkewMotzkinStep,
      w.length = w.count .up + w.count .down + w.count .flat + w.count .left := fun w ↦ by
    induction w with | nil => simp | cons s _ ih => cases s <;> simp [ih] <;> omega
  have hbal := P.count_up_eq_count_down_add_count_left
  rw [length_def, semilength_def, hsum P.toList]; omega

/-- Predicate asserting that `P` contains no `left` steps (i.e. is a Motzkin path). -/
def IsMotzkin (P : SkewMotzkinPath) : Prop := ∀ s ∈ P.toList, s ≠ .left

/-- Definitional unfolding of `SkewMotzkinPath.IsMotzkin`. -/
theorem isMotzkin_def (P : SkewMotzkinPath) : P.IsMotzkin = (∀ s ∈ P.toList, s ≠ .left) := rfl

@[grind =] theorem isMotzkin_iff (P : SkewMotzkinPath) :
    P.IsMotzkin ↔ ∀ s ∈ P.toList, s ≠ .left := Iff.rfl

/-- Decidability of `IsMotzkin`. -/
instance instDecidableIsMotzkin (P : SkewMotzkinPath) : Decidable P.IsMotzkin :=
  decidable_of_iff ((P.toList.all fun s ↦ decide (s ≠ .left)) = true) (by simp [isMotzkin_iff])

/-- Predicate asserting that `P` contains no `flat` steps (i.e. is a skew Dyck path). -/
def IsSkewDyck (P : SkewMotzkinPath) : Prop := ∀ s ∈ P.toList, s ≠ .flat

/-- Definitional unfolding of `SkewMotzkinPath.IsSkewDyck`. -/
theorem isSkewDyck_def (P : SkewMotzkinPath) : P.IsSkewDyck = (∀ s ∈ P.toList, s ≠ .flat) := rfl

@[grind =] theorem isSkewDyck_iff (P : SkewMotzkinPath) :
    P.IsSkewDyck ↔ ∀ s ∈ P.toList, s ≠ .flat := Iff.rfl

/-- Decidability of `IsSkewDyck`. -/
instance instDecidableIsSkewDyck (P : SkewMotzkinPath) : Decidable P.IsSkewDyck :=
  decidable_of_iff ((P.toList.all fun s ↦ decide (s ≠ .flat)) = true) (by simp [isSkewDyck_iff])

/-- Predicate asserting that `P` contains neither `left` nor `flat` steps (i.e. is a Dyck path). -/
def IsDyck (P : SkewMotzkinPath) : Prop := ∀ s ∈ P.toList, s ≠ .left ∧ s ≠ .flat

/-- Definitional unfolding of `SkewMotzkinPath.IsDyck`. -/
theorem isDyck_def (P : SkewMotzkinPath) :
    P.IsDyck = (∀ s ∈ P.toList, s ≠ .left ∧ s ≠ .flat) := rfl

@[grind =] theorem isDyck_iff (P : SkewMotzkinPath) :
    P.IsDyck ↔ ∀ s ∈ P.toList, s ≠ .left ∧ s ≠ .flat := Iff.rfl

/-- Decidability of `IsDyck`. -/
instance instDecidableIsDyck (P : SkewMotzkinPath) : Decidable P.IsDyck :=
  decidable_of_iff ((P.toList.all fun s ↦ decide (s ≠ .left ∧ s ≠ .flat)) = true)
    (by simp [isDyck_iff])

@[simp] theorem isMotzkin_zero : (0 : SkewMotzkinPath).IsMotzkin := by decide

@[simp] theorem isSkewDyck_zero : (0 : SkewMotzkinPath).IsSkewDyck := by decide

@[simp] theorem isDyck_zero : (0 : SkewMotzkinPath).IsDyck := by decide

/-- A skew Motzkin path is Dyck if and only if it is both Motzkin and skew Dyck. -/
theorem isDyck_iff_isMotzkin_and_isSkewDyck (P : SkewMotzkinPath) :
    P.IsDyck ↔ P.IsMotzkin ∧ P.IsSkewDyck := by
  simp only [isDyck_iff, isMotzkin_iff, isSkewDyck_iff, forall_and]

/-- Every Dyck path is a Motzkin path. -/
theorem IsDyck.isMotzkin {P : SkewMotzkinPath} (hP : P.IsDyck) : P.IsMotzkin :=
  ((isDyck_iff_isMotzkin_and_isSkewDyck P).mp hP).1

/-- Every Dyck path is a skew Dyck path. -/
theorem IsDyck.isSkewDyck {P : SkewMotzkinPath} (hP : P.IsDyck) : P.IsSkewDyck :=
  ((isDyck_iff_isMotzkin_and_isSkewDyck P).mp hP).2

/-- Every skew Dyck path has even length equal to twice its semilength. -/
theorem IsSkewDyck.two_mul_semilength_eq_length {P : SkewMotzkinPath} (hP : P.IsSkewDyck) :
    2 * P.semilength = P.length := by
  have hflat : P.toList.count .flat = 0 := List.count_eq_zero.mpr fun hm ↦ hP .flat hm rfl
  have hlen := P.length_eq_two_mul_semilength_add_count_flat; omega

/-- Every skew Dyck path has length `2 * semilength`. -/
theorem two_mul_semilength_eq_length {P : SkewMotzkinPath} (hP : P.IsSkewDyck) :
    2 * P.semilength = P.length := hP.two_mul_semilength_eq_length

/-- Single flat-step path `[flat]`, witnessing `IsMotzkin \ IsSkewDyck`. -/
def singleFlat : SkewMotzkinPath := ⟨[.flat], by decide⟩

/-- Length-4 skew Dyck path `[up, up, down, left]`, witnessing `IsSkewDyck \ IsMotzkin`. -/
def skewDyckWitness : SkewMotzkinPath := ⟨[.up, .up, .down, .left], by decide⟩

/-- Length-3 skew Motzkin path `[up, flat, left]`, witnessing `SkewMotzkinPath \ (M ∪ SD)`. -/
def strictSkewMotzkinWitness : SkewMotzkinPath := ⟨[.up, .flat, .left], by decide⟩

/-- `singleFlat` is a Motzkin path. -/
theorem isMotzkin_singleFlat : singleFlat.IsMotzkin := by decide

/-- `singleFlat` is not a skew Dyck path. -/
theorem not_isSkewDyck_singleFlat : ¬ singleFlat.IsSkewDyck := by decide

/-- `skewDyckWitness` is a skew Dyck path. -/
theorem isSkewDyck_skewDyckWitness : skewDyckWitness.IsSkewDyck := by decide

/-- `skewDyckWitness` is not a Motzkin path. -/
theorem not_isMotzkin_skewDyckWitness : ¬ skewDyckWitness.IsMotzkin := by decide

/-- `strictSkewMotzkinWitness` is not a Motzkin path. -/
theorem not_isMotzkin_strictSkewMotzkinWitness : ¬ strictSkewMotzkinWitness.IsMotzkin := by decide

/-- `strictSkewMotzkinWitness` is not a skew Dyck path. -/
theorem not_isSkewDyck_strictSkewMotzkinWitness : ¬ strictSkewMotzkinWitness.IsSkewDyck := by
  decide

/-- Strictness of `{P | P.IsDyck} ⊂ {P | P.IsSkewDyck}`. -/
theorem isDyck_ssubset_isSkewDyck :
    {P : SkewMotzkinPath | P.IsDyck} ⊂ {P : SkewMotzkinPath | P.IsSkewDyck} :=
  Set.ssubset_iff_subset_ne.mpr ⟨fun _ hP ↦ hP.isSkewDyck, fun hEq ↦
    not_isMotzkin_skewDyckWitness
      (((Set.ext_iff.mp hEq skewDyckWitness).mpr isSkewDyck_skewDyckWitness).isMotzkin)⟩

/-- Strictness of `{P | P.IsSkewDyck} ⊂ Set.univ`. -/
theorem isSkewDyck_ssubset_univ :
    {P : SkewMotzkinPath | P.IsSkewDyck} ⊂ (Set.univ : Set SkewMotzkinPath) :=
  Set.ssubset_iff_subset_ne.mpr ⟨Set.subset_univ _, fun hEq ↦
    not_isSkewDyck_singleFlat ((Set.ext_iff.mp hEq singleFlat).mpr trivial)⟩

/-- Strictness of `{P | P.IsDyck} ⊂ {P | P.IsMotzkin}`. -/
theorem isDyck_ssubset_isMotzkin :
    {P : SkewMotzkinPath | P.IsDyck} ⊂ {P : SkewMotzkinPath | P.IsMotzkin} :=
  Set.ssubset_iff_subset_ne.mpr ⟨fun _ hP ↦ hP.isMotzkin, fun hEq ↦
    not_isSkewDyck_singleFlat
      (((Set.ext_iff.mp hEq singleFlat).mpr isMotzkin_singleFlat).isSkewDyck)⟩

/-- Strictness of `{P | P.IsMotzkin} ⊂ Set.univ`. -/
theorem isMotzkin_ssubset_univ :
    {P : SkewMotzkinPath | P.IsMotzkin} ⊂ (Set.univ : Set SkewMotzkinPath) :=
  Set.ssubset_iff_subset_ne.mpr ⟨Set.subset_univ _, fun hEq ↦
    not_isMotzkin_strictSkewMotzkinWitness
      ((Set.ext_iff.mp hEq strictSkewMotzkinWitness).mpr trivial)⟩

/-- There are only finitely many skew Motzkin paths of any fixed length `n`. -/
theorem finite_length_eq (n : ℕ) : {P : SkewMotzkinPath | P.length = n}.Finite := by
  let f : {P : SkewMotzkinPath | P.length = n} → (Fin n → SkewMotzkinStep) :=
    fun P i ↦ P.val.toList[i.val]'(by rw [← P.val.length_def, P.property]; exact i.isLt)
  have hinj : Function.Injective f := fun P Q hPQ ↦ by
    ext1; ext1
    refine List.ext_getElem
      (by rw [← P.val.length_def, ← Q.val.length_def, P.property, Q.property]) fun i hiP _ ↦ ?_
    exact congrFun hPQ ⟨i, P.property ▸ hiP⟩
  exact Set.finite_coe_iff.mp (Finite.of_injective f hinj)

/-- There are only finitely many skew Dyck paths of any fixed semilength `n`. -/
theorem finite_isSkewDyck_and_semilength_eq (n : ℕ) :
    {P : SkewMotzkinPath | P.IsSkewDyck ∧ P.semilength = n}.Finite := by
  refine (finite_length_eq (2 * n)).subset fun P hP ↦ ?_
  rw [Set.mem_ofPred_eq, ← hP.1.two_mul_semilength_eq_length, hP.2]

/-! #### Equivalence with `DyckWord` -/

private lemma map_toSkewMotzkinStep_scanPoints_snd :
    ∀ (u : List DyckStep) (p₀ : ℤ × ℤ) (i : ℕ) (hi : i ≤ u.length),
      ((SkewMotzkinStep.scanPoints p₀ (u.map DyckStep.toSkewMotzkinStep))[i]'(by simp; omega)).2 =
        p₀.2 + ((u.take i).count .U : ℤ) - ((u.take i).count .D : ℤ)
  | _, _, 0, _ => by simp [SkewMotzkinStep.getElem_scanPoints_zero]
  | [], _, _ + 1, hi => by simp at hi
  | s :: u, p₀, i + 1, hi => by
    have ih := map_toSkewMotzkinStep_scanPoints_snd u
      (p₀.1 + s.toSkewMotzkinStep.dx, p₀.2 + s.toSkewMotzkinStep.dy) i (Nat.le_of_succ_le_succ hi)
    simp only [List.map_cons, SkewMotzkinStep.scanPoints_cons, List.getElem_cons_succ]
    rw [ih]; cases s <;> simp [List.take_succ_cons] <;> omega

private lemma map_toDyckStep_cancel {w : List SkewMotzkinStep}
    (hw : ∀ s ∈ w, s ≠ .left ∧ s ≠ .flat) :
    (w.map fun s ↦ match s with | .up => DyckStep.U | _ => .D).map
      DyckStep.toSkewMotzkinStep = w := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    have hs := hw s List.mem_cons_self
    have htail : ∀ t ∈ w, t ≠ .left ∧ t ≠ .flat := fun t ht ↦ hw t (List.mem_cons_of_mem _ ht)
    cases s with
    | up => simp [ih htail]
    | down => simp [ih htail]
    | flat => exact absurd rfl hs.2
    | left => exact absurd rfl hs.1

private lemma isDyckWord_of_isDyck (P : {P : SkewMotzkinPath // P.IsDyck}) :
    let u := P.val.toList.map fun s ↦ match s with | .up => DyckStep.U | _ => .D
    u.count .U = u.count .D ∧ ∀ i, (u.take i).count .D ≤ (u.take i).count .U := by
  intro u
  have hmap : u.map DyckStep.toSkewMotzkinStep = P.val.toList := map_toDyckStep_cancel P.property
  refine ⟨?_, fun i ↦ ?_⟩
  · have hbal := P.val.count_up_eq_count_down_add_count_left
    have hleft : P.val.toList.count .left = 0 :=
      List.count_eq_zero.mpr fun hm ↦ (P.property .left hm).1 rfl
    have hU : u.count .U = P.val.toList.count .up := by
      rw [← List.count_map_of_injective u _ DyckStep.toSkewMotzkinStep_injective .U, hmap]; rfl
    have hD : u.count .D = P.val.toList.count .down := by
      rw [← List.count_map_of_injective u _ DyckStep.toSkewMotzkinStep_injective .D, hmap]; rfl
    omega
  · let m := min i u.length
    have hm_le : m ≤ u.length := min_le_right _ _
    have htake : u.take i = u.take m := by simp [m]
    rw [htake]; have hpt_eq := map_toSkewMotzkinStep_scanPoints_snd u (0, 0) m hm_le
    have hmem : (SkewMotzkinStep.scanPoints (0, 0) (u.map DyckStep.toSkewMotzkinStep))[m]'(by
        simp; omega) ∈ SkewMotzkinStep.scanPoints (0, 0) P.val.toList := by
      rw [← hmap]; exact List.getElem_mem _
    have hnonneg := P.val.snd_nonneg_of_mem_scanPoints hmem
    rw [hpt_eq] at hnonneg; omega

private lemma isSkewMotzkin_and_isDyck_of_dyckWord (d : DyckWord) :
    IsSkewMotzkinWord (d.toList.map DyckStep.toSkewMotzkinStep) ∧
      ∀ s ∈ d.toList.map DyckStep.toSkewMotzkinStep, s ≠ .left ∧ s ≠ .flat := by
  refine ⟨(isSkewMotzkinWord_iff_snd_nonneg _).mpr ⟨?_, ?_, ?_⟩, fun s hs ↦ ?_⟩
  · intro pt hpt
    rcases List.mem_iff_getElem.mp hpt with ⟨i, hi, rfl⟩
    simp only [SkewMotzkinStep.length_scanPoints, List.length_map] at hi
    rw [map_toSkewMotzkinStep_scanPoints_snd d.toList (0, 0) i (by omega)]
    have hc := d.count_D_le_count_U i; omega
  · have hend := SkewMotzkinStep.getElem_scanPoints_length (0, 0)
      (d.toList.map DyckStep.toSkewMotzkinStep)
    have hform := map_toSkewMotzkinStep_scanPoints_snd d.toList (0, 0) d.toList.length le_rfl
    simp only [List.length_map] at hend
    rw [← hend, hform, List.take_length, d.count_U_eq_count_D]; omega
  · rw [SkewMotzkinStep.leftSegments_eq_empty_of_forall_ne_left]
    · exact Finset.disjoint_empty_right _
    · intro s hs; rcases List.mem_map.mp hs with ⟨t, _, rfl⟩; exact t.toSkewMotzkinStep_ne_left
  · rcases List.mem_map.mp hs with ⟨t, _, rfl⟩
    exact ⟨t.toSkewMotzkinStep_ne_left, t.toSkewMotzkinStep_ne_flat⟩

/-- Canonical bijection between Dyck skew Motzkin paths and `DyckWord`, preserving step lists and
semilength. -/
def dyckEquiv : {P : SkewMotzkinPath // P.IsDyck} ≃ DyckWord where
  toFun P :=
    ⟨P.val.toList.map fun s ↦ match s with | .up => .U | _ => .D,
      by exact (isDyckWord_of_isDyck P).1, by exact (isDyckWord_of_isDyck P).2⟩
  invFun d :=
    ⟨⟨d.toList.map DyckStep.toSkewMotzkinStep,
        by exact (isSkewMotzkin_and_isDyck_of_dyckWord d).1⟩,
      by exact (isSkewMotzkin_and_isDyck_of_dyckWord d).2⟩
  left_inv P := by ext1; ext1; exact map_toDyckStep_cancel P.property
  right_inv d := by
    ext1
    change ((d.toList.map DyckStep.toSkewMotzkinStep).map
      fun s ↦ match s with | .up => DyckStep.U | _ => .D) = d.toList
    rw [List.map_map]
    have hid : (fun s : SkewMotzkinStep ↦ match s with | .up => DyckStep.U | _ => .D) ∘
        DyckStep.toSkewMotzkinStep = id := by funext s; cases s <;> rfl
    simp [hid]

@[simp, grind =] theorem toList_dyckEquiv_symm (d : DyckWord) :
    (dyckEquiv.symm d).val.toList = d.toList.map DyckStep.toSkewMotzkinStep := rfl

@[simp, grind =] theorem map_toSkewMotzkinStep_dyckEquiv (P : {P : SkewMotzkinPath // P.IsDyck}) :
    (dyckEquiv P).toList.map DyckStep.toSkewMotzkinStep = P.val.toList := by
  simpa only [toList_dyckEquiv_symm] using
    congrArg (fun Q : {P : SkewMotzkinPath // P.IsDyck} ↦ Q.val.toList)
      (dyckEquiv.symm_apply_apply P)

@[simp, grind =] theorem semilength_dyckEquiv (P : {P : SkewMotzkinPath // P.IsDyck}) :
    (dyckEquiv P).semilength = P.val.semilength := by
  change (dyckEquiv P).toList.count .U = P.val.toList.count .up
  rw [← List.count_map_of_injective (dyckEquiv P).toList _
    DyckStep.toSkewMotzkinStep_injective .U, map_toSkewMotzkinStep_dyckEquiv]; rfl

@[simp, grind =] theorem semilength_dyckEquiv_symm (d : DyckWord) :
    (dyckEquiv.symm d).val.semilength = d.semilength := by
  rw [← semilength_dyckEquiv (dyckEquiv.symm d), dyckEquiv.apply_symm_apply]

/-! #### Equivalence with `MotzkinPath n 0 0` -/

private lemma ofFn_step_scanPoints_nonneg {n j l : ℕ} (ω : MotzkinPath n j l) (x₀ : ℤ) :
    let w := (List.ofFn ω.step).map MotzkinStep.toSkewMotzkinStep
    (∀ pt ∈ SkewMotzkinStep.scanPoints (x₀, (j : ℤ)) w, 0 ≤ pt.2) ∧
      (SkewMotzkinStep.endPoint (x₀, (j : ℤ)) w).2 = (l : ℤ) := by
  induction ω generalizing x₀ with
  | nil j => simp
  | @cons p j k l s hs tail ih =>
    have htl : (List.ofFn (MotzkinPath.cons s hs tail).step).map MotzkinStep.toSkewMotzkinStep =
        s.toSkewMotzkinStep :: (List.ofFn tail.step).map MotzkinStep.toSkewMotzkinStep := by
      rw [List.ofFn_succ, List.map_cons, MotzkinPath.step_cons_zero]; simp
    simp only [htl, SkewMotzkinStep.scanPoints_cons, SkewMotzkinStep.endPoint_cons]
    have hj_eq : ((j : ℤ) + s.toSkewMotzkinStep.dy) = (k : ℤ) := by
      cases s with
      | up => rw [MotzkinStep.nextHeight?_up] at hs; cases hs; simp
      | level => rw [MotzkinStep.nextHeight?_level] at hs; cases hs; simp
      | down =>
        cases j with
        | zero => rw [MotzkinStep.nextHeight?_down_zero] at hs; cases hs
        | succ j' => rw [MotzkinStep.nextHeight?_down_succ] at hs; cases hs; simp
    rw [hj_eq]; rcases ih (x₀ + s.toSkewMotzkinStep.dx) with ⟨hpts, hend⟩
    exact ⟨fun pt hpt ↦ (List.mem_cons.mp hpt).elim (fun e ↦ by rw [e]; omega) (hpts pt), hend⟩

private lemma isSkewMotzkin_of_motzkinPath {n : ℕ} (ω : MotzkinPath n 0 0) :
    let w := (List.ofFn ω.step).map MotzkinStep.toSkewMotzkinStep
    IsSkewMotzkinWord w ∧ (∀ s ∈ w, s ≠ .left) ∧ w.length = n := by
  intro w
  have hnl : ∀ s ∈ w, s ≠ .left := fun s hs ↦ by
    rcases List.mem_map.mp hs with ⟨t, _, rfl⟩; exact t.toSkewMotzkinStep_ne_left
  refine ⟨(isSkewMotzkinWord_iff_snd_nonneg w).mpr ⟨?_, ?_, ?_⟩, hnl, by simp [w]⟩
  · exact (ofFn_step_scanPoints_nonneg ω 0).1
  · exact (ofFn_step_scanPoints_nonneg ω 0).2
  · rw [SkewMotzkinStep.leftSegments_eq_empty_of_forall_ne_left _ hnl]
    exact Finset.disjoint_empty_right _

/-- Recursive conversion of an `L`-free step word of length `n` starting at ordinate `j` and
returning to ordinate `0` without dipping below `0` into `MotzkinPath n j 0`. -/
def wordToMotzkinPath :
    ∀ (n j : ℕ) (w : List SkewMotzkinStep) (x₀ : ℤ),
      w.length = n → (∀ s ∈ w, s ≠ .left) →
      (∀ pt ∈ SkewMotzkinStep.scanPoints (x₀, (j : ℤ)) w, 0 ≤ pt.2) →
      (SkewMotzkinStep.endPoint (x₀, (j : ℤ)) w).2 = 0 → MotzkinPath n j 0
  | 0, j, [], _, _, _, _, hend =>
    (by simp only [SkewMotzkinStep.endPoint_nil] at hend; omega : j = 0) ▸ .nil 0
  | 0, _, _ :: _, _, hlen, _, _, _ => False.elim (by simp at hlen)
  | _ + 1, _, [], _, hlen, _, _, _ => False.elim (by simp at hlen)
  | n + 1, j, s :: w, x₀, hlen, hnl, hpts, hend =>
    have hs_ne : s ≠ .left := hnl s List.mem_cons_self
    have hnl' : ∀ t ∈ w, t ≠ .left := fun t ht ↦ hnl t (List.mem_cons_of_mem _ ht)
    have hlen' : w.length = n := Nat.succ.inj hlen
    have hpts' : ∀ pt ∈ SkewMotzkinStep.scanPoints (x₀ + s.dx, (j : ℤ) + s.dy) w, 0 ≤ pt.2 :=
      fun pt hpt ↦ hpts pt (List.mem_cons_of_mem _ hpt)
    match s, hs_ne, hpts', hend with
    | .up, _, hpts', hend =>
      .cons .up (MotzkinStep.nextHeight?_up j)
        (wordToMotzkinPath n (j + 1) w (x₀ + 1) hlen' hnl'
          (by simpa [Nat.cast_add] using hpts') (by simpa [Nat.cast_add] using hend))
    | .flat, _, hpts', hend =>
      .cons .level (MotzkinStep.nextHeight?_level j)
        (wordToMotzkinPath n j w (x₀ + 1) hlen' hnl' (by simpa using hpts') (by simpa using hend))
    | .down, _, hpts', hend =>
      match j, hpts', hend with
      | 0, hpts', _ =>
        False.elim (by
          have h0 := hpts' (x₀ + 1, -1) (SkewMotzkinStep.self_mem_scanPoints _ _)
          omega)
      | j' + 1, hpts', hend =>
        .cons .down (MotzkinStep.nextHeight?_down_succ j')
          (wordToMotzkinPath n j' w (x₀ + 1) hlen' hnl'
            (by simpa [Nat.cast_add] using hpts') (by simpa [Nat.cast_add] using hend))
    | .left, hs_ne, _, _ => False.elim (hs_ne rfl)

private lemma ofFn_step_wordToMotzkinPath :
    ∀ (n j : ℕ) (w : List SkewMotzkinStep) (x₀ : ℤ)
      (hlen : w.length = n) (hnl : ∀ s ∈ w, s ≠ .left)
      (hpts : ∀ pt ∈ SkewMotzkinStep.scanPoints (x₀, (j : ℤ)) w, 0 ≤ pt.2)
      (hend : (SkewMotzkinStep.endPoint (x₀, (j : ℤ)) w).2 = 0),
      (List.ofFn (wordToMotzkinPath n j w x₀ hlen hnl hpts hend).step).map
        MotzkinStep.toSkewMotzkinStep = w
  | 0, j, [], _, _, _, _, hend => by
    obtain rfl : j = 0 := by simp at hend; omega
    rfl
  | n + 1, j, .up :: w, x₀, _, _, _, _ => by
    simp [wordToMotzkinPath, List.ofFn_succ, ofFn_step_wordToMotzkinPath n (j + 1) w (x₀ + 1)]
  | n + 1, j, .flat :: w, x₀, _, _, _, _ => by
    simp [wordToMotzkinPath, List.ofFn_succ, ofFn_step_wordToMotzkinPath n j w (x₀ + 1)]
  | n + 1, 0, .down :: w, x₀, _, _, hpts, _ => by
    have h0 := hpts (x₀ + 1, -1) (List.mem_cons_of_mem _ (SkewMotzkinStep.self_mem_scanPoints _ _))
    omega
  | n + 1, j' + 1, .down :: w, x₀, _, _, _, _ => by
    simp [wordToMotzkinPath, List.ofFn_succ, ofFn_step_wordToMotzkinPath n j' w (x₀ + 1)]
  | _ + 1, _, .left :: _, _, _, hnl, _, _ => False.elim (hnl .left List.mem_cons_self rfl)

/-- Canonical bijection between Motzkin paths in `SkewMotzkinPath` of length `n` and
`MotzkinPath n 0 0`. -/
def motzkinLengthEquiv (n : ℕ) :
    {P : SkewMotzkinPath // P.IsMotzkin ∧ P.length = n} ≃ MotzkinPath n 0 0 where
  toFun P := wordToMotzkinPath n 0 P.val.toList 0 P.property.2 P.property.1
    (fun _ hpt ↦ P.val.snd_nonneg_of_mem_scanPoints hpt) P.val.endPoint_snd
  invFun ω :=
    ⟨⟨(List.ofFn ω.step).map MotzkinStep.toSkewMotzkinStep,
        by exact (isSkewMotzkin_of_motzkinPath ω).1⟩,
      by exact (isSkewMotzkin_of_motzkinPath ω).2⟩
  left_inv P := by
    ext1; ext1
    exact ofFn_step_wordToMotzkinPath n 0 P.val.toList 0 P.property.2 P.property.1 _ _
  right_inv ω := by
    apply MotzkinPath.step_injective; funext i
    have h := ofFn_step_wordToMotzkinPath n 0
      ((List.ofFn ω.step).map MotzkinStep.toSkewMotzkinStep) 0
      (isSkewMotzkin_of_motzkinPath ω).2.2 (isSkewMotzkin_of_motzkinPath ω).2.1
      (ofFn_step_scanPoints_nonneg ω 0).1 (ofFn_step_scanPoints_nonneg ω 0).2
    have hget := congrArg (fun l : List SkewMotzkinStep ↦ l[i.val]?) h
    simp only [List.getElem?_map, List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.map_some,
      Option.some.injEq] at hget
    exact MotzkinStep.toSkewMotzkinStep_injective hget

@[simp, grind =] theorem toList_motzkinLengthEquiv_symm {n : ℕ} (ω : MotzkinPath n 0 0) :
    ((motzkinLengthEquiv n).symm ω).val.toList =
      (List.ofFn ω.step).map MotzkinStep.toSkewMotzkinStep := rfl

@[simp, grind =] theorem ofFn_step_motzkinLengthEquiv {n : ℕ}
    (P : {P : SkewMotzkinPath // P.IsMotzkin ∧ P.length = n}) :
    List.ofFn (MotzkinStep.toSkewMotzkinStep ∘ (motzkinLengthEquiv n P).step) = P.val.toList := by
  simpa only [toList_motzkinLengthEquiv_symm, List.map_ofFn] using
    congrArg (fun Q : {P : SkewMotzkinPath // P.IsMotzkin ∧ P.length = n} ↦ Q.val.toList)
      ((motzkinLengthEquiv n).symm_apply_apply P)

end SkewMotzkinPath

end Combinatorics
