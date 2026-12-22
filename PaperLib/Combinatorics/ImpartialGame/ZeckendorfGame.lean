module

public import PaperLib.Combinatorics.ImpartialGame.Grundy
public import PaperLib.Combinatorics.ImpartialGame.Remoteness
public import PaperLib.Combinatorics.SubtractionGame.Basic
public import PaperLib.Data.Nat.Zeckendorf
public import Mathlib.Data.Finsupp.Basic

import Mathlib.Data.Finsupp.Order

/-!
# The Zeckendorf Game

This module formalizes the classical Zeckendorf Game of Baird-Smith, Epstein, Flint, and Miller
(2020) as an impartial normal-play game on the directed graph `Digraph.zeckendorfDigraph` whose
vertices are finitely supported board configurations `b : ℕ →₀ ℕ`, where column `i : ℕ` carries
Fibonacci weight `Nat.fib (i + 2)` (`F_2 = 1`, `F_3 = 2`, `F_4 = 3`, `F_5 = 5`, ...).

1. **Board functionals and canonical Zeckendorf configurations**:
   `Digraph.zeckendorfPieces`, `Digraph.zeckendorfWeight`, `Digraph.zeckendorfQuadMoment`,
   `Digraph.zeckendorfListToBoard`, and `Digraph.zeckendorfBoard`, with additivity,
   `zeckendorfPieces_le_zeckendorfWeight`, `zeckendorfQuadMoment_le_sq_zeckendorfWeight`,
   `zeckendorfBoard_eq_zeckendorfListToBoard`, `zeckendorfBoard_apply`,
   `zeckendorfWeight_zeckendorfBoard`, and `zeckendorfBoard_injective`.
2. **Moves, monovariants, finite playability, and height bound**:
   `Digraph.ZeckendorfMove` (`merge`, `add`, `splitOne`, `splitSucc`), `Digraph.zeckendorfDigraph`,
   weight conservation, piece-count monotonicity, exact quadratic-moment increments,
   `Digraph.zeckendorfDigraph_wellFounded_flip`, `Digraph.zeckendorfDigraph_isOutLocallyFinite`,
   and the quadratic longest-play bound `Digraph.zeckendorfDigraph_height_single_zero_le`.
3. **Terminal configuration theorem, sink equivalences, and order bridge**:
   `Digraph.zeckendorfDigraph_isSink_iff`,
   `Digraph.zeckendorfDigraph_isSink_iff_eq_zeckendorfBoard`,
   `Digraph.zeckendorfDigraph_terminal_eq_zeckendorfBoard`,
   `Digraph.zeckendorfBoardEquiv`, `Digraph.sinkBoardEquivZeckendorfRep` (factoring through
   `Nat.zeckendorfEquiv`), and `Digraph.zeckendorfBoard_lex_iff_lt` (bridging to
   `Nat.zeckendorfOrderIso`).
4. **Baird-Smith–Epstein–Flint–Miller P/N classification, Conway pre-game, and outcomes**:
   `Digraph.zeckendorfDigraph_single_zero_two_isNPosition`,
   `Digraph.zeckendorfDigraph_single_zero_isPPosition_iff`,
   `Digraph.zeckendorfDigraph_single_zero_isNPosition_iff`,
   `Digraph.zeckendorfDigraph_even_remoteness_single_zero_iff`,
   `Digraph.zeckendorfPGame` (via `Digraph.toPGame`), and `Digraph.zeckendorfOutcome` (via
   `Combinatorics.ImpartialOutcome`).

## Main declarations

* `Digraph.zeckendorfWeight`, `Digraph.zeckendorfPieces`, `Digraph.zeckendorfQuadMoment`,
  `Digraph.zeckendorfQuadMoment_le_sq_zeckendorfWeight`
* `Digraph.zeckendorfListToBoard`, `Digraph.zeckendorfBoard`,
  `Digraph.zeckendorfBoard_eq_zeckendorfListToBoard`, `Digraph.zeckendorfBoard_apply`,
  `Digraph.zeckendorfWeight_zeckendorfBoard`, `Digraph.zeckendorfBoard_injective`
* `Digraph.ZeckendorfMove`, `Digraph.zeckendorfMove_iff`, `Digraph.zeckendorfDigraph`
* `Digraph.zeckendorfWeight_eq_of_adj`, `Digraph.zeckendorfPieces_le_of_adj`,
  `Digraph.zeckendorfQuadMoment_lt_of_adj`, `Digraph.zeckendorfDigraph_wellFounded_flip`,
  `Digraph.zeckendorfDigraph_isOutLocallyFinite`, `Digraph.zeckendorfDigraph_height_single_zero_le`
* `Digraph.zeckendorfDigraph_isSink_iff`,
  `Digraph.zeckendorfDigraph_isSink_iff_eq_zeckendorfBoard`,
  `Digraph.zeckendorfDigraph_terminal_eq_zeckendorfBoard`,
  `Digraph.zeckendorfBoardEquiv`, `Digraph.sinkBoardEquivZeckendorfRep`,
  `Digraph.sinkBoardEquivZeckendorfRep_trans_symm`, `Digraph.zeckendorfBoard_lex_iff_lt`
* `Digraph.zeckendorfDigraph_single_zero_isPPosition_iff`,
  `Digraph.zeckendorfDigraph_single_zero_two_isNPosition`,
  `Digraph.zeckendorfDigraph_single_zero_isNPosition_iff`,
  `Digraph.zeckendorfDigraph_even_remoteness_single_zero_iff`
* `Digraph.zeckendorfPGame`, `Digraph.instIsImpartialZeckendorfPGame`,
  `Digraph.isShort_zeckendorfPGame`, `Digraph.zeckendorfPGame_equiv_zero_iff_isPPosition`,
  `Digraph.zeckendorfPGame_fuzzy_zero_iff_isNPosition`,
  `Digraph.zeckendorfPGame_single_zero_equiv_zero_iff`,
  `Digraph.zeckendorfPGame_single_zero_fuzzy_zero_iff`, `Digraph.zeckendorfPGame_equiv_nim_grundy`
* `Digraph.zeckendorfOutcome`, `Digraph.zeckendorfOutcome_eq_P_iff_isPPosition`,
  `Digraph.zeckendorfOutcome_single_zero_eq_P_iff`

## References

* Caroline Cashman, Steven J. Miller, Jenna Shuffleton, Daeyoung Son, *Black Hole Zeckendorf
  Games*, arXiv:2409.10981 (2024) (source licensed under CC BY 4.0).
-/

public section

open Function Relation

namespace Digraph

/-! ### Board functionals and canonical Zeckendorf configurations -/

/-- The Fibonacci weight `∑_{i ≥ 0} b(i) F_{i + 2}` of a Zeckendorf Game board `b : ℕ →₀ ℕ`, where
column `i` has value `Nat.fib (i + 2)`. -/
@[expose] def zeckendorfWeight (b : ℕ →₀ ℕ) : ℕ := b.sum fun i c ↦ c * Nat.fib (i + 2)

/-- Definitional unfolding of `Digraph.zeckendorfWeight`. -/
theorem zeckendorfWeight_def (b : ℕ →₀ ℕ) :
    zeckendorfWeight b = b.sum fun i c ↦ c * Nat.fib (i + 2) := rfl

/-- The empty board has Fibonacci weight `0`. -/
@[simp, grind =] theorem zeckendorfWeight_zero : zeckendorfWeight 0 = 0 := Finsupp.sum_zero_index

/-- Placing `c` pieces on column `i` has Fibonacci weight `c * Nat.fib (i + 2)`. -/
@[simp, grind =] theorem zeckendorfWeight_single (i c : ℕ) :
    zeckendorfWeight (Finsupp.single i c) = c * Nat.fib (i + 2) :=
  Finsupp.sum_single_index (Nat.zero_mul _)

/-- Placing `n` pieces on column `0` has Fibonacci weight `n`. -/
theorem zeckendorfWeight_single_zero (n : ℕ) : zeckendorfWeight (Finsupp.single 0 n) = n := by simp

/-- `Digraph.zeckendorfWeight` is additive with respect to board addition. -/
@[simp] theorem zeckendorfWeight_add (b₁ b₂ : ℕ →₀ ℕ) :
    zeckendorfWeight (b₁ + b₂) = zeckendorfWeight b₁ + zeckendorfWeight b₂ :=
  Finsupp.sum_add_index' (fun _ ↦ Nat.zero_mul _) (fun _ _ _ ↦ Nat.add_mul _ _ _)

/-- The total piece count `∑_{i ≥ 0} b(i)` of a Zeckendorf Game board `b : ℕ →₀ ℕ`. -/
@[expose] def zeckendorfPieces (b : ℕ →₀ ℕ) : ℕ := b.sum fun _ c ↦ c

/-- Definitional unfolding of `Digraph.zeckendorfPieces`. -/
theorem zeckendorfPieces_def (b : ℕ →₀ ℕ) : zeckendorfPieces b = b.sum fun _ c ↦ c := rfl

/-- The empty board has `0` pieces. -/
@[simp, grind =] theorem zeckendorfPieces_zero : zeckendorfPieces 0 = 0 := Finsupp.sum_zero_index

/-- Placing `c` pieces on column `i` yields total piece count `c`. -/
@[simp, grind =] theorem zeckendorfPieces_single (i c : ℕ) :
    zeckendorfPieces (Finsupp.single i c) = c := Finsupp.sum_single_index rfl

/-- `Digraph.zeckendorfPieces` is additive with respect to board addition. -/
@[simp] theorem zeckendorfPieces_add (b₁ b₂ : ℕ →₀ ℕ) :
    zeckendorfPieces (b₁ + b₂) = zeckendorfPieces b₁ + zeckendorfPieces b₂ :=
  Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

/-- Every board's total piece count is bounded above by its Fibonacci weight. -/
theorem zeckendorfPieces_le_zeckendorfWeight (b : ℕ →₀ ℕ) :
    zeckendorfPieces b ≤ zeckendorfWeight b :=
  Finsupp.sum_le_sum fun i _ ↦ Nat.le_mul_of_pos_right (b i) (Nat.fib_pos.mpr (by omega))

/-- A board has `0` pieces if and only if it is the zero configuration. -/
@[simp] theorem zeckendorfPieces_eq_zero_iff {b : ℕ →₀ ℕ} : zeckendorfPieces b = 0 ↔ b = 0 := by
  rw [zeckendorfPieces_def, Finsupp.sum, Finset.sum_eq_zero_iff]
  refine ⟨fun h ↦ Finsupp.ext fun i ↦ ?_, fun h i hi ↦ by subst h; simp at hi⟩
  exact if hi : i ∈ b.support then h i hi else Finsupp.notMem_support_iff.mp hi

/-- A board has Fibonacci weight `0` if and only if it is the zero configuration. -/
@[simp] theorem zeckendorfWeight_eq_zero_iff {b : ℕ →₀ ℕ} : zeckendorfWeight b = 0 ↔ b = 0 :=
  ⟨fun h ↦ zeckendorfPieces_eq_zero_iff.mp
      (Nat.eq_zero_of_le_zero (h ▸ zeckendorfPieces_le_zeckendorfWeight b)),
    fun h ↦ by subst h; simp⟩

/-- The quadratic Fibonacci moment `∑_{i ≥ 0} b(i) F_{i + 2}^2` of a board `b : ℕ →₀ ℕ`. -/
@[expose] def zeckendorfQuadMoment (b : ℕ →₀ ℕ) : ℕ := b.sum fun i c ↦ c * Nat.fib (i + 2) ^ 2

/-- Definitional unfolding of `Digraph.zeckendorfQuadMoment`. -/
theorem zeckendorfQuadMoment_def (b : ℕ →₀ ℕ) :
    zeckendorfQuadMoment b = b.sum fun i c ↦ c * Nat.fib (i + 2) ^ 2 := rfl

/-- The empty board has quadratic Fibonacci moment `0`. -/
@[simp, grind =] theorem zeckendorfQuadMoment_zero : zeckendorfQuadMoment 0 = 0 :=
  Finsupp.sum_zero_index

/-- Placing `c` pieces on column `i` has quadratic Fibonacci moment `c * Nat.fib (i + 2) ^ 2`. -/
@[simp, grind =] theorem zeckendorfQuadMoment_single (i c : ℕ) :
    zeckendorfQuadMoment (Finsupp.single i c) = c * Nat.fib (i + 2) ^ 2 :=
  Finsupp.sum_single_index (Nat.zero_mul _)

/-- `Digraph.zeckendorfQuadMoment` is additive with respect to board addition. -/
@[simp] theorem zeckendorfQuadMoment_add (b₁ b₂ : ℕ →₀ ℕ) :
    zeckendorfQuadMoment (b₁ + b₂) = zeckendorfQuadMoment b₁ + zeckendorfQuadMoment b₂ :=
  Finsupp.sum_add_index' (fun _ ↦ Nat.zero_mul _) (fun _ _ _ ↦ Nat.add_mul _ _ _)

/-- The quadratic Fibonacci moment of any board is bounded above by the square of its Fibonacci
weight (`Q(b) ≤ W(b)^2`). -/
theorem zeckendorfQuadMoment_le_sq_zeckendorfWeight (b : ℕ →₀ ℕ) :
    zeckendorfQuadMoment b ≤ zeckendorfWeight b ^ 2 := by
  induction b using Finsupp.induction with
  | zero => simp
  | single_add i c b' _ _ ih =>
    rw [zeckendorfQuadMoment_add, zeckendorfWeight_add, zeckendorfQuadMoment_single,
      zeckendorfWeight_single]
    have hc : c ≤ c ^ 2 := by
      rcases eq_or_ne c 0 with rfl | hne
      · simp
      · rw [sq]; exact Nat.le_mul_of_pos_left c (Nat.pos_of_ne_zero hne)
    have hsingle : c * Nat.fib (i + 2) ^ 2 ≤ (c * Nat.fib (i + 2)) ^ 2 := by
      rw [mul_pow]; exact Nat.mul_le_mul_right _ hc
    have hexp : (c * Nat.fib (i + 2) + zeckendorfWeight b') ^ 2 =
        (c * Nat.fib (i + 2)) ^ 2 + zeckendorfWeight b' ^ 2 +
          2 * (c * Nat.fib (i + 2)) * zeckendorfWeight b' := by ring
    exact (Nat.add_le_add hsingle ih).trans (by omega)

/-- Convert a list `l : List ℕ` of Fibonacci indices into the board configuration
`∑_{k ∈ l} e_{k - 2} : ℕ →₀ ℕ`. -/
@[expose] noncomputable def zeckendorfListToBoard (l : List ℕ) : ℕ →₀ ℕ :=
  (l.map fun k ↦ Finsupp.single (k - 2) 1).sum

/-- Definitional unfolding of `Digraph.zeckendorfListToBoard`. -/
theorem zeckendorfListToBoard_def (l : List ℕ) :
    zeckendorfListToBoard l = (l.map fun k ↦ Finsupp.single (k - 2) 1).sum := rfl

/-- The empty Fibonacci index list maps to the zero board configuration. -/
@[simp, grind =] theorem zeckendorfListToBoard_nil : zeckendorfListToBoard [] = 0 := rfl

/-- Prepending a Fibonacci index `k` adds a single token at column `k - 2`. -/
@[simp] theorem zeckendorfListToBoard_cons (k : ℕ) (l : List ℕ) :
    zeckendorfListToBoard (k :: l) = Finsupp.single (k - 2) 1 + zeckendorfListToBoard l := rfl

/-- The canonical Zeckendorf board configuration `Z(n) : ℕ →₀ ℕ` associated with `n : ℕ`, placing
`1` piece at column `k - 2` for each Fibonacci index `k ∈ n.zeckendorf`. -/
@[expose] noncomputable def zeckendorfBoard (n : ℕ) : ℕ →₀ ℕ :=
  zeckendorfListToBoard (Nat.zeckendorfEquiv n).val

/-- Definitional unfolding of `Digraph.zeckendorfBoard`. -/
theorem zeckendorfBoard_def (n : ℕ) :
    zeckendorfBoard n = (n.zeckendorf.map fun k ↦ Finsupp.single (k - 2) 1).sum := rfl

/-- `Digraph.zeckendorfBoard n` factors as `zeckendorfListToBoard` applied to the canonical
Zeckendorf representation `(Nat.zeckendorfEquiv n).1`. -/
theorem zeckendorfBoard_eq_zeckendorfListToBoard (n : ℕ) :
    zeckendorfBoard n = zeckendorfListToBoard (Nat.zeckendorfEquiv n).val := rfl

/-- The canonical Zeckendorf configuration of `0` is `0`. -/
@[simp, grind =] theorem zeckendorfBoard_zero : zeckendorfBoard 0 = 0 := by
  simp [zeckendorfBoard_def]

private lemma list_sum_single_sub_two_apply {l : List ℕ} (hl : l.IsZeckendorfRep) (i : ℕ) :
    ((l.map fun k ↦ Finsupp.single (k - 2) (1 : ℕ)).sum) i = if i + 2 ∈ l then 1 else 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha2 : 2 ≤ a := hl.two_le_of_mem List.mem_cons_self
    have hanot : a ∉ t := fun him ↦ ((List.pairwise_cons.mp hl.pairwise_gt).1 a him).false
    rw [List.map_cons, List.sum_cons, add_apply, ih hl.of_cons, Finsupp.single_apply]
    by_cases hia : i + 2 = a
    · subst hia
      rw [Nat.add_sub_cancel, ite_eq_left rfl, ite_eq_right hanot, ite_eq_left List.mem_cons_self]
    · have hne : ¬ i = a - 2 := by omega
      have hmem : (i + 2 ∈ a :: t) ↔ i + 2 ∈ t := by simp [hia]
      rw [ite_eq_right hne, zero_add, if_congr hmem rfl rfl]

/-- Pointwise evaluation of `zeckendorfBoard n`: column `i` holds `1` piece if
`i + 2 ∈ n.zeckendorf` and `0` pieces otherwise. -/
theorem zeckendorfBoard_apply (n i : ℕ) :
    zeckendorfBoard n i = if i + 2 ∈ n.zeckendorf then 1 else 0 :=
  list_sum_single_sub_two_apply (Nat.isZeckendorfRep_zeckendorf n) i

private lemma zeckendorfWeight_list_sum (l : List (ℕ →₀ ℕ)) :
    zeckendorfWeight l.sum = (l.map zeckendorfWeight).sum := by
  induction l with
  | nil => simp
  | cons b t ih => rw [List.sum_cons, zeckendorfWeight_add, ih, List.map_cons, List.sum_cons]

private lemma zeckendorfPieces_list_sum (l : List (ℕ →₀ ℕ)) :
    zeckendorfPieces l.sum = (l.map zeckendorfPieces).sum := by
  induction l with
  | nil => simp
  | cons b t ih => rw [List.sum_cons, zeckendorfPieces_add, ih, List.map_cons, List.sum_cons]

/-- The Fibonacci weight of `zeckendorfBoard n` recovers `n`. -/
@[simp] theorem zeckendorfWeight_zeckendorfBoard (n : ℕ) :
    zeckendorfWeight (zeckendorfBoard n) = n := by
  rw [zeckendorfBoard_def, zeckendorfWeight_list_sum, List.map_map]
  have hcongr : List.map (zeckendorfWeight ∘ fun k ↦ Finsupp.single (k - 2) 1) n.zeckendorf =
      n.zeckendorf.map Nat.fib := List.map_congr_left fun k hk ↦ by
    simp [Nat.sub_add_cancel ((Nat.isZeckendorfRep_zeckendorf n).two_le_of_mem hk)]
  rw [hcongr, Nat.sum_zeckendorf_fib]

/-- The piece count of `zeckendorfBoard n` equals the number of Zeckendorf summands of `n`. -/
@[simp] theorem zeckendorfPieces_zeckendorfBoard (n : ℕ) :
    zeckendorfPieces (zeckendorfBoard n) = n.zeckendorf.length := by
  rw [zeckendorfBoard_def, zeckendorfPieces_list_sum, List.map_map]
  have hcongr : List.map (zeckendorfPieces ∘ fun k ↦ Finsupp.single (k - 2) 1) n.zeckendorf =
      List.replicate n.zeckendorf.length 1 := by
    rw [← List.map_const']; exact List.map_congr_left fun _ _ ↦ by simp
  rw [hcongr, List.sum_replicate, smul_eq_mul, mul_one]

/-- `Digraph.zeckendorfBoard` is injective. -/
theorem zeckendorfBoard_injective : Injective zeckendorfBoard :=
  LeftInverse.injective zeckendorfWeight_zeckendorfBoard

/-- Two canonical Zeckendorf boards are equal if and only if their indices are equal. -/
@[simp] theorem zeckendorfBoard_inj {m n : ℕ} : zeckendorfBoard m = zeckendorfBoard n ↔ m = n :=
  zeckendorfBoard_injective.eq_iff

/-! ### Legal moves and game digraph of the Zeckendorf Game -/

/-- Legal moves `ZeckendorfMove b b'` of Baird-Smith, Epstein, Flint, and Miller's Zeckendorf Game
on finitely supported board configurations `b, b' : ℕ →₀ ℕ`, where column `i` carries Fibonacci
weight `Nat.fib (i + 2)`. -/
inductive ZeckendorfMove : (ℕ →₀ ℕ) → (ℕ →₀ ℕ) → Prop
  /-- Merge two unit tokens at column `0` into one token at column `1` (`2 F_2 = F_3`). -/
  | merge (r : ℕ →₀ ℕ) : ZeckendorfMove (r + Finsupp.single 0 2) (r + Finsupp.single 1 1)
  /-- Combine tokens at consecutive columns `i, i + 1` into column `i + 2`
  (`F_{i + 2} + F_{i + 3} = F_{i + 4}`). -/
  | add (r : ℕ →₀ ℕ) (i : ℕ) :
      ZeckendorfMove (r + (Finsupp.single i 1 + Finsupp.single (i + 1) 1))
        (r + Finsupp.single (i + 2) 1)
  /-- Boundary split of two tokens at column `1` into columns `0` and `2` (`2 F_3 = F_2 + F_4`). -/
  | splitOne (r : ℕ →₀ ℕ) :
      ZeckendorfMove (r + Finsupp.single 1 2) (r + (Finsupp.single 0 1 + Finsupp.single 2 1))
  /-- Interior split of two tokens at column `k + 2` into columns `k` and `k + 3`
  (`2 F_{k + 4} = F_{k + 2} + F_{k + 5}`). -/
  | splitSucc (r : ℕ →₀ ℕ) (k : ℕ) :
      ZeckendorfMove (r + Finsupp.single (k + 2) 2)
        (r + (Finsupp.single k 1 + Finsupp.single (k + 3) 1))

/-- Explicit four-case characterization of `Digraph.ZeckendorfMove`. -/
theorem zeckendorfMove_iff {b b' : ℕ →₀ ℕ} :
    ZeckendorfMove b b' ↔
      (∃ r : ℕ →₀ ℕ, b = r + Finsupp.single 0 2 ∧ b' = r + Finsupp.single 1 1) ∨
      (∃ (r : ℕ →₀ ℕ) (i : ℕ),
        b = r + (Finsupp.single i 1 + Finsupp.single (i + 1) 1) ∧
        b' = r + Finsupp.single (i + 2) 1) ∨
      (∃ r : ℕ →₀ ℕ, b = r + Finsupp.single 1 2 ∧
        b' = r + (Finsupp.single 0 1 + Finsupp.single 2 1)) ∨
      (∃ (r : ℕ →₀ ℕ) (k : ℕ), b = r + Finsupp.single (k + 2) 2 ∧
        b' = r + (Finsupp.single k 1 + Finsupp.single (k + 3) 1)) := by
  refine ⟨?_, ?_⟩
  · rintro (_ | _ | _ | _)
    · exact .inl ⟨_, rfl, rfl⟩
    · exact .inr (.inl ⟨_, _, rfl, rfl⟩)
    · exact .inr (.inr (.inl ⟨_, rfl, rfl⟩))
    · exact .inr (.inr (.inr ⟨_, _, rfl, rfl⟩))
  · rintro (⟨r, rfl, rfl⟩ | ⟨r, i, rfl, rfl⟩ | ⟨r, rfl, rfl⟩ | ⟨r, k, rfl, rfl⟩)
    · exact .merge r
    · exact .add r i
    · exact .splitOne r
    · exact .splitSucc r k

private lemma single_add_single_succ_le_iff {b : ℕ →₀ ℕ} {i : ℕ} :
    Finsupp.single i 1 + Finsupp.single (i + 1) 1 ≤ b ↔ 1 ≤ b i ∧ 1 ≤ b (i + 1) := by
  rw [Finsupp.le_def]
  refine ⟨fun h ↦ ⟨by have := h i; grind,
      by have := h (i + 1); grind⟩,
    fun ⟨hi, hi1⟩ j ↦ by have := b.toFun; grind⟩

private lemma zeckendorfMove_iff_sub {b b' : ℕ →₀ ℕ} :
    ZeckendorfMove b b' ↔
      (2 ≤ b 0 ∧ b' = b - Finsupp.single 0 2 + Finsupp.single 1 1) ∨
      (∃ i : ℕ, 1 ≤ b i ∧ 1 ≤ b (i + 1) ∧
        b' = b - (Finsupp.single i 1 + Finsupp.single (i + 1) 1) + Finsupp.single (i + 2) 1) ∨
      (2 ≤ b 1 ∧
        b' = b - Finsupp.single 1 2 + (Finsupp.single 0 1 + Finsupp.single 2 1)) ∨
      (∃ k : ℕ, 2 ≤ b (k + 2) ∧
        b' = b - Finsupp.single (k + 2) 2 + (Finsupp.single k 1 + Finsupp.single (k + 3) 1)) := by
  rw [zeckendorfMove_iff]
  have hcancel : ∀ {r u : ℕ →₀ ℕ}, b = r + u → r = b - u := fun h ↦ by
    rw [h, add_tsub_cancel_right]
  refine or_congr ?_ (or_congr ?_ (or_congr ?_ ?_))
  · refine ⟨fun ⟨r, hb, hb'⟩ ↦ ⟨?_, by rw [hb', hcancel hb]⟩, fun ⟨h2, hb'⟩ ↦
      ⟨b - Finsupp.single 0 2, (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr h2)).symm, hb'⟩⟩
    rw [← Finsupp.single_le_iff, hb]; exact le_add_left le_rfl
  · refine ⟨fun ⟨r, i, hb, hb'⟩ ↦ ?_, fun ⟨i, hi, hi1, hb'⟩ ↦
      ⟨b - (Finsupp.single i 1 + Finsupp.single (i + 1) 1), i,
        (tsub_add_cancel_of_le (single_add_single_succ_le_iff.mpr ⟨hi, hi1⟩)).symm, hb'⟩⟩
    obtain ⟨hi, hi1⟩ := single_add_single_succ_le_iff.mp (hb ▸ le_add_left le_rfl)
    exact ⟨i, hi, hi1, by rw [hb', hcancel hb]⟩
  · refine ⟨fun ⟨r, hb, hb'⟩ ↦ ⟨?_, by rw [hb', hcancel hb]⟩, fun ⟨h2, hb'⟩ ↦
      ⟨b - Finsupp.single 1 2, (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr h2)).symm, hb'⟩⟩
    rw [← Finsupp.single_le_iff, hb]; exact le_add_left le_rfl
  · refine ⟨fun ⟨r, k, hb, hb'⟩ ↦ ⟨k, ?_, by rw [hb', hcancel hb]⟩, fun ⟨k, h2, hb'⟩ ↦
      ⟨b - Finsupp.single (k + 2) 2, k,
        (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr h2)).symm, hb'⟩⟩
    rw [← Finsupp.single_le_iff, hb]; exact le_add_left le_rfl

/-- The impartial normal-play game digraph of the Zeckendorf Game on `ℕ →₀ ℕ`, with directed arcs
given by `Digraph.ZeckendorfMove`. -/
@[expose] def zeckendorfDigraph : Digraph (ℕ →₀ ℕ) where Adj := ZeckendorfMove

/-- Definitional unfolding of `Digraph.zeckendorfDigraph`. -/
theorem zeckendorfDigraph_def : zeckendorfDigraph = ⟨ZeckendorfMove⟩ := rfl

/-- Adjacency in `zeckendorfDigraph` is `ZeckendorfMove`. -/
@[simp, grind =] theorem zeckendorfDigraph_adj (b b' : ℕ →₀ ℕ) :
    zeckendorfDigraph.Adj b b' ↔ ZeckendorfMove b b' := .rfl

/-! ### Weight invariance, piece monotonicity, quadratic moment growth, and finite playability -/

/-- Every legal move in the Zeckendorf Game preserves the Fibonacci weight `W(b') = W(b)`. -/
theorem zeckendorfWeight_eq_of_adj {b b' : ℕ →₀ ℕ} (h : zeckendorfDigraph.Adj b b') :
    zeckendorfWeight b' = zeckendorfWeight b := by
  cases h with
  | merge r =>
    have hf3 : Nat.fib 3 = 2 := rfl
    simp [hf3]
  | add r i =>
    simp only [zeckendorfWeight_add, zeckendorfWeight_single, one_mul]
    rw [show i + 1 + 2 = i + 3 by omega, show i + 2 + 2 = i + 4 by omega]
    have hfib : Nat.fib (i + 4) = Nat.fib (i + 2) + Nat.fib (i + 3) := Nat.fib_add_two
    omega
  | splitOne r =>
    have hf3 : Nat.fib 3 = 2 := rfl
    have hf4 : Nat.fib 4 = 3 := rfl
    simp [hf3, hf4]
  | splitSucc r k =>
    simp only [zeckendorfWeight_add, zeckendorfWeight_single, one_mul]
    rw [show k + 2 + 2 = k + 4 by omega, show k + 3 + 2 = k + 5 by omega]
    have h1 : Nat.fib (k + 4) = Nat.fib (k + 2) + Nat.fib (k + 3) := Nat.fib_add_two
    have h2 : Nat.fib (k + 5) = Nat.fib (k + 3) + Nat.fib (k + 4) := Nat.fib_add_two
    omega

/-- Multi-step directed paths in `zeckendorfDigraph` preserve the Fibonacci weight. -/
theorem zeckendorfWeight_eq_of_reflTransGen {b b' : ℕ →₀ ℕ}
    (h : ReflTransGen zeckendorfDigraph.Adj b b') :
    zeckendorfWeight b' = zeckendorfWeight b := by
  induction h with
  | refl => rfl
  | tail _ hadj ih => exact (zeckendorfWeight_eq_of_adj hadj).trans ih

/-- Every legal move in the Zeckendorf Game weakly decreases the piece count `P(b') ≤ P(b)`. -/
theorem zeckendorfPieces_le_of_adj {b b' : ℕ →₀ ℕ} (h : zeckendorfDigraph.Adj b b') :
    zeckendorfPieces b' ≤ zeckendorfPieces b := by cases h <;> simp

/-- Multi-step directed paths in `zeckendorfDigraph` weakly decrease the total piece count. -/
theorem zeckendorfPieces_le_of_reflTransGen {b b' : ℕ →₀ ℕ}
    (h : ReflTransGen zeckendorfDigraph.Adj b b') :
    zeckendorfPieces b' ≤ zeckendorfPieces b := by
  induction h with
  | refl => exact le_rfl
  | tail _ hadj ih => exact (zeckendorfPieces_le_of_adj hadj).trans ih

/-- Exact quadratic-moment increment `+ 2` under a Merge move at column `0`. -/
theorem zeckendorfQuadMoment_merge (r : ℕ →₀ ℕ) :
    zeckendorfQuadMoment (r + Finsupp.single 1 1) =
      zeckendorfQuadMoment (r + Finsupp.single 0 2) + 2 := by
  have hf2 : Nat.fib 2 = 1 := rfl
  have hf3 : Nat.fib 3 = 2 := rfl
  simp only [zeckendorfQuadMoment_add, zeckendorfQuadMoment_single, Nat.zero_add, hf2, hf3]
  omega

/-- Exact quadratic-moment increment `+ 2 * fib (i + 2) * fib (i + 3)` under a Consecutive Addition
move at columns `i, i + 1`. -/
theorem zeckendorfQuadMoment_add_step (r : ℕ →₀ ℕ) (i : ℕ) :
    zeckendorfQuadMoment (r + Finsupp.single (i + 2) 1) =
      zeckendorfQuadMoment (r + (Finsupp.single i 1 + Finsupp.single (i + 1) 1)) +
        2 * Nat.fib (i + 2) * Nat.fib (i + 3) := by
  simp only [zeckendorfQuadMoment_add, zeckendorfQuadMoment_single, one_mul]
  rw [show i + 1 + 2 = i + 3 by omega, show i + 2 + 2 = i + 4 by omega]
  have hfib : Nat.fib (i + 4) = Nat.fib (i + 2) + Nat.fib (i + 3) := Nat.fib_add_two
  rw [hfib]; ring

/-- Exact quadratic-moment increment `+ 2` under a Boundary Split move at column `1`. -/
theorem zeckendorfQuadMoment_splitOne (r : ℕ →₀ ℕ) :
    zeckendorfQuadMoment (r + (Finsupp.single 0 1 + Finsupp.single 2 1)) =
      zeckendorfQuadMoment (r + Finsupp.single 1 2) + 2 := by
  have hf2 : Nat.fib 2 = 1 := rfl
  have hf3 : Nat.fib 3 = 2 := rfl
  have hf4 : Nat.fib 4 = 3 := rfl
  simp only [zeckendorfQuadMoment_add, zeckendorfQuadMoment_single, Nat.zero_add, hf2, hf3, hf4]
  omega

/-- Exact quadratic-moment increment `+ 2 * fib (k + 3) ^ 2` under an Interior Split move at column
`k + 2` (`i = k + 2 ≥ 2`, increment `2 * fib (i + 1) ^ 2`). -/
theorem zeckendorfQuadMoment_splitSucc (r : ℕ →₀ ℕ) (k : ℕ) :
    zeckendorfQuadMoment (r + (Finsupp.single k 1 + Finsupp.single (k + 3) 1)) =
      zeckendorfQuadMoment (r + Finsupp.single (k + 2) 2) + 2 * Nat.fib (k + 3) ^ 2 := by
  simp only [zeckendorfQuadMoment_add, zeckendorfQuadMoment_single, one_mul]
  rw [show k + 2 + 2 = k + 4 by omega, show k + 3 + 2 = k + 5 by omega]
  have h1 : Nat.fib (k + 4) = Nat.fib (k + 2) + Nat.fib (k + 3) := Nat.fib_add_two
  have h2 : Nat.fib (k + 5) = Nat.fib (k + 2) + 2 * Nat.fib (k + 3) := by
    have h2' : Nat.fib (k + 5) = Nat.fib (k + 3) + Nat.fib (k + 4) := Nat.fib_add_two
    omega
  rw [h1, h2]; ring

/-- Every legal move in the Zeckendorf Game increases `zeckendorfQuadMoment` by at least `2`. -/
theorem zeckendorfQuadMoment_add_two_le_of_adj {b b' : ℕ →₀ ℕ}
    (h : zeckendorfDigraph.Adj b b') :
    zeckendorfQuadMoment b + 2 ≤ zeckendorfQuadMoment b' := by
  cases h with
  | merge r => rw [zeckendorfQuadMoment_merge]
  | add r i =>
    rw [zeckendorfQuadMoment_add_step, mul_assoc]
    have hmul : 1 ≤ Nat.fib (i + 2) * Nat.fib (i + 3) :=
      Nat.mul_le_mul (Nat.fib_pos.mpr (by omega)) (Nat.fib_pos.mpr (by omega))
    omega
  | splitOne r => rw [zeckendorfQuadMoment_splitOne]
  | splitSucc r k =>
    rw [zeckendorfQuadMoment_splitSucc]
    have hf : 1 ≤ Nat.fib (k + 3) := Nat.fib_pos.mpr (by omega)
    have hsq : 1 ≤ Nat.fib (k + 3) ^ 2 := by rw [sq]; exact Nat.mul_le_mul hf hf
    omega

/-- Every legal move in the Zeckendorf Game strictly increases the quadratic Fibonacci moment
`Q(b) < Q(b')`. -/
theorem zeckendorfQuadMoment_lt_of_adj {b b' : ℕ →₀ ℕ} (h : zeckendorfDigraph.Adj b b') :
    zeckendorfQuadMoment b < zeckendorfQuadMoment b' :=
  Nat.lt_of_succ_le (Nat.le_of_succ_le (zeckendorfQuadMoment_add_two_le_of_adj h))

/-- The natural-number potential `W(b)^2 - Q(b)` strictly decreases along every legal move in
`zeckendorfDigraph`. -/
theorem zeckendorfDigraph_potential_lt_of_adj {b b' : ℕ →₀ ℕ} (h : zeckendorfDigraph.Adj b b') :
    zeckendorfWeight b' ^ 2 - zeckendorfQuadMoment b' <
      zeckendorfWeight b ^ 2 - zeckendorfQuadMoment b := by
  have hw := zeckendorfWeight_eq_of_adj h
  have hq := zeckendorfQuadMoment_lt_of_adj h
  have hbdd := zeckendorfQuadMoment_le_sq_zeckendorfWeight b'
  rw [hw] at hbdd ⊢; omega

/-- The reverse move relation of `zeckendorfDigraph` is well-founded, so the Zeckendorf Game admits
no infinite forward play. -/
theorem zeckendorfDigraph_wellFounded_flip : WellFounded (flip zeckendorfDigraph.Adj) :=
  wellFounded_flip_of_measure (f := fun b ↦ zeckendorfWeight b ^ 2 - zeckendorfQuadMoment b)
    zeckendorfDigraph_potential_lt_of_adj

/-- `zeckendorfDigraph` is directed acyclic. -/
theorem zeckendorfDigraph_isAcyclic : zeckendorfDigraph.IsAcyclic :=
  isAcyclic_of_wellFounded_flip zeckendorfDigraph_wellFounded_flip

/-- `zeckendorfDigraph` is out-locally finite: every board configuration admits only finitely many
legal moves. -/
theorem zeckendorfDigraph_isOutLocallyFinite : zeckendorfDigraph.IsOutLocallyFinite := by
  classical
  intro b
  let S : Finset (ℕ →₀ ℕ) :=
    {b - Finsupp.single 0 2 + Finsupp.single 1 1,
      b - Finsupp.single 1 2 + (Finsupp.single 0 1 + Finsupp.single 2 1)} ∪
    (b.support.image fun i ↦
      b - (Finsupp.single i 1 + Finsupp.single (i + 1) 1) + Finsupp.single (i + 2) 1) ∪
    (b.support.image fun j ↦
      b - Finsupp.single j 2 + (Finsupp.single (j - 2) 1 + Finsupp.single (j + 1) 1))
  refine S.finite_toSet.subset fun b' hb' ↦ ?_
  rw [mem_outNeighborSet_iff, zeckendorfDigraph_adj, zeckendorfMove_iff_sub] at hb'
  simp only [S, Finset.coe_union, Finset.coe_insert, Finset.coe_singleton, Finset.coe_image,
    Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image, Finset.mem_coe,
    Finsupp.mem_support_iff]
  rcases hb' with ⟨_, rfl⟩ | ⟨i, hi, _, rfl⟩ | ⟨_, rfl⟩ | ⟨k, hk, rfl⟩
  · exact .inl (.inl (.inl rfl))
  · exact .inl (.inr ⟨i, by omega, rfl⟩)
  · exact .inl (.inl (.inr rfl))
  · exact .inr ⟨k + 2, by omega, by simp⟩

/-- From every starting board `b`, only finitely many configurations are reachable in
`zeckendorfDigraph`. -/
theorem zeckendorfDigraph_finite_reachable (b : ℕ →₀ ℕ) :
    {b' : ℕ →₀ ℕ | ReflTransGen zeckendorfDigraph.Adj b b'}.Finite :=
  finite_reachable_of_wellFounded_flip zeckendorfDigraph_wellFounded_flip
    zeckendorfDigraph_isOutLocallyFinite b

/-- Universal quadratic bound on longest-path height in `zeckendorfDigraph`:
`2 * height b + Q(b) ≤ W(b)^2`. -/
theorem zeckendorfDigraph_two_mul_height_add_le (b : ℕ →₀ ℕ) :
    2 * zeckendorfDigraph.height zeckendorfDigraph_wellFounded_flip
        zeckendorfDigraph_isOutLocallyFinite b + zeckendorfQuadMoment b ≤
      zeckendorfWeight b ^ 2 := by
  induction b using zeckendorfDigraph_wellFounded_flip.induction with
  | h b ih =>
    by_cases hs : zeckendorfDigraph.IsSink b
    · rw [height_eq_zero_of_isSink hs, mul_zero, zero_add]
      exact zeckendorfQuadMoment_le_sq_zeckendorfWeight b
    · obtain ⟨b', hbb', hht⟩ := exists_adj_height_add_one
        (hwf := zeckendorfDigraph_wellFounded_flip)
        (hfin := zeckendorfDigraph_isOutLocallyFinite) hs
      have hw := zeckendorfWeight_eq_of_adj hbb'
      have hq := zeckendorfQuadMoment_add_two_le_of_adj hbb'
      have ih' := ih b' hbb'
      rw [hw] at ih'; rw [← hht]; omega

/-- Every play of the Zeckendorf Game starting from `n` unit tokens on column `0` has length at most
`n * (n - 1) / 2`. -/
theorem zeckendorfDigraph_height_single_zero_le (n : ℕ) :
    zeckendorfDigraph.height zeckendorfDigraph_wellFounded_flip
      zeckendorfDigraph_isOutLocallyFinite (Finsupp.single 0 n) ≤ n * (n - 1) / 2 := by
  have h := zeckendorfDigraph_two_mul_height_add_le (Finsupp.single 0 n)
  rw [zeckendorfQuadMoment_single, zeckendorfWeight_single_zero] at h
  have hfib : Nat.fib (0 + 2) ^ 2 = 1 := rfl
  rw [hfib, mul_one] at h
  have hsq : n ^ 2 = n * (n - 1) + n := by
    cases n with
    | zero => rfl
    | succ m => rw [Nat.add_sub_cancel]; ring
  omega

/-! ### Terminal configuration theorem and confluence to `zeckendorfBoard` -/

/-- A board `b` is a sink in `zeckendorfDigraph` if and only if every column holds at most `1`
piece and no two consecutive columns both hold `1` piece. -/
theorem zeckendorfDigraph_isSink_iff {b : ℕ →₀ ℕ} :
    zeckendorfDigraph.IsSink b ↔
      (∀ i : ℕ, b i ≤ 1) ∧ (∀ i : ℕ, b i = 1 → b (i + 1) = 0) := by
  rw [isSink_iff]
  constructor
  · intro hs
    refine ⟨fun i ↦ ?_, fun i hi ↦ ?_⟩
    · by_contra hgt
      have hb : b = b - Finsupp.single i 2 + Finsupp.single i 2 :=
        (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (by omega))).symm
      rcases i with _ | _ | k
      · exact hs _ (hb ▸ ZeckendorfMove.merge _)
      · exact hs _ (hb ▸ ZeckendorfMove.splitOne _)
      · exact hs _ (hb ▸ ZeckendorfMove.splitSucc _ k)
    · by_contra hne
      have hb : b = b - (Finsupp.single i 1 + Finsupp.single (i + 1) 1) +
          (Finsupp.single i 1 + Finsupp.single (i + 1) 1) :=
        (tsub_add_cancel_of_le (single_add_single_succ_le_iff.mpr ⟨by omega, by omega⟩)).symm
      exact hs _ (hb ▸ ZeckendorfMove.add _ i)
  · rintro ⟨h1, h2⟩ b' hbb'
    rw [zeckendorfDigraph_adj, zeckendorfMove_iff_sub] at hbb'
    rcases hbb' with ⟨hm, -⟩ | ⟨i, hi, hi1, -⟩ | ⟨hs1, -⟩ | ⟨k, hsk, -⟩
    · have := h1 0; omega
    · have := h1 i; have := h2 i (by omega); omega
    · have := h1 1; omega
    · have := h1 (k + 2); omega

private lemma not_mem_succ_of_isZeckendorfRep {l : List ℕ} (hl : l.IsZeckendorfRep) {m : ℕ}
    (hm : m ∈ l) : m + 1 ∉ l := by
  induction l with
  | nil => cases hm
  | cons a t ih =>
    have hgap := (List.pairwise_cons.mp hl.pairwise_add_two_le).1
    rcases List.mem_cons.mp hm with rfl | hmt <;> intro hsucc
    · rcases List.mem_cons.mp hsucc with heq | hst
      · omega
      · have := hgap (m + 1) hst; omega
    · rcases List.mem_cons.mp hsucc with heq | hst
      · have := hgap m hmt; omega
      · exact ih hl.of_cons hmt hst

/-- Every canonical Zeckendorf configuration `zeckendorfBoard n` is a sink in
`zeckendorfDigraph`. -/
theorem zeckendorfDigraph_isSink_zeckendorfBoard (n : ℕ) :
    zeckendorfDigraph.IsSink (zeckendorfBoard n) := by
  rw [zeckendorfDigraph_isSink_iff]
  refine ⟨fun i ↦ by rw [zeckendorfBoard_apply]; split_ifs <;> omega, fun i hi ↦ ?_⟩
  rw [zeckendorfBoard_apply] at hi
  split_ifs at hi with hmem
  have hnot := not_mem_succ_of_isZeckendorfRep (Nat.isZeckendorfRep_zeckendorf n) hmem
  rw [zeckendorfBoard_apply, show i + 1 + 2 = i + 3 by omega, ite_eq_right hnot]

private def sinkZeckendorfList (b : ℕ →₀ ℕ) : ℕ → List ℕ
  | 0 => []
  | m + 1 => if b m = 0 then sinkZeckendorfList b m else (m + 2) :: sinkZeckendorfList b m

private lemma mem_sinkZeckendorfList_iff {b : ℕ →₀ ℕ} {m k : ℕ} :
    k ∈ sinkZeckendorfList b m ↔ 2 ≤ k ∧ k < m + 2 ∧ b (k - 2) ≠ 0 := by
  induction m with
  | zero => simp only [sinkZeckendorfList, List.not_mem_nil, false_iff]; omega
  | succ m ih =>
    simp only [sinkZeckendorfList]
    split_ifs with hbm
    · rw [ih]
      refine ⟨fun ⟨h2, hlt, hne⟩ ↦ ⟨h2, by omega, hne⟩, fun ⟨h2, hlt, hne⟩ ↦ ⟨h2, ?_, hne⟩⟩
      by_contra hge; exact hne ((show k - 2 = m by omega) ▸ hbm)
    · rw [List.mem_cons, ih]
      refine ⟨?_, fun ⟨h2, hlt, hne⟩ ↦
        if hk : k = m + 2 then .inl hk else .inr ⟨h2, by omega, hne⟩⟩
      rintro (rfl | ⟨h2, hlt, hne⟩)
      · exact ⟨by omega, by omega, by simpa using hbm⟩
      · exact ⟨h2, by omega, hne⟩

private lemma isZeckendorfRep_sinkZeckendorfList {b : ℕ →₀ ℕ}
    (h1 : ∀ i, b i ≤ 1) (h2 : ∀ i, b i = 1 → b (i + 1) = 0) (m : ℕ) :
    (sinkZeckendorfList b m).IsZeckendorfRep := by
  induction m with
  | zero => simp [sinkZeckendorfList]
  | succ m ih =>
    simp only [sinkZeckendorfList]
    split_ifs with hbm
    · exact ih
    · rw [List.isZeckendorfRep_cons_iff]
      refine ⟨by omega, fun a ha ↦ ?_, ih⟩
      have hamem : a ∈ sinkZeckendorfList b m := List.mem_of_mem_head? ha
      rcases m with _ | m'
      · simp [sinkZeckendorfList] at hamem
      · have hbm1 : b (m' + 1) = 1 := by have := h1 (m' + 1); omega
        have hbm' : b m' = 0 := by
          by_contra hne
          exact absurd (h2 m' (by have := h1 m'; omega)) (by omega)
        obtain ⟨_, halt, _⟩ := mem_sinkZeckendorfList_iff.mp
          (by simpa [sinkZeckendorfList, hbm'] using hamem)
        omega

private lemma sum_fib_sinkZeckendorfList {b : ℕ →₀ ℕ} (h1 : ∀ i, b i ≤ 1) (m : ℕ) :
    ((sinkZeckendorfList b m).map Nat.fib).sum =
      ∑ i ∈ Finset.range m, b i * Nat.fib (i + 2) := by
  induction m with
  | zero => simp [sinkZeckendorfList]
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih]; simp only [sinkZeckendorfList]
    split_ifs with hbm
    · simp [hbm]
    · have hbm1 : b m = 1 := by have := h1 m; omega
      simp [hbm1, Nat.add_comm]

/-- A board configuration `b` is a sink in `zeckendorfDigraph` if and only if it equals the
canonical Zeckendorf configuration `zeckendorfBoard (zeckendorfWeight b)`. -/
theorem zeckendorfDigraph_isSink_iff_eq_zeckendorfBoard {b : ℕ →₀ ℕ} :
    zeckendorfDigraph.IsSink b ↔ b = zeckendorfBoard (zeckendorfWeight b) := by
  refine ⟨fun hs ↦ ?_, fun heq ↦ heq ▸ zeckendorfDigraph_isSink_zeckendorfBoard _⟩
  obtain ⟨h1, h2⟩ := zeckendorfDigraph_isSink_iff.mp hs
  let M : ℕ := b.support.sup (fun x ↦ x) + 1
  have hsupp : b.support ⊆ Finset.range M := fun i hi ↦ by
    rw [Finset.mem_range]; have := Finset.le_sup (f := fun x ↦ x) hi; omega
  have hsum : ((sinkZeckendorfList b M).map Nat.fib).sum = zeckendorfWeight b := by
    rw [sum_fib_sinkZeckendorfList h1 M, zeckendorfWeight_def,
      Finsupp.sum_of_support_subset b hsupp (fun i c ↦ c * Nat.fib (i + 2))
        (fun _ _ ↦ Nat.zero_mul _)]
  have hzeck : (zeckendorfWeight b).zeckendorf = sinkZeckendorfList b M :=
    hsum ▸ Nat.zeckendorf_sum_fib (isZeckendorfRep_sinkZeckendorfList h1 h2 M)
  ext i; rw [zeckendorfBoard_apply, hzeck]
  by_cases hbi : b i = 0
  · have hnot : i + 2 ∉ sinkZeckendorfList b M := fun hm ↦
      (mem_sinkZeckendorfList_iff.mp hm).2.2 (by simpa using hbi)
    rw [ite_eq_right hnot, hbi]
  · have hi_mem : i < M := Finset.mem_range.mp (hsupp (Finsupp.mem_support_iff.mpr hbi))
    have hmem : i + 2 ∈ sinkZeckendorfList b M :=
      mem_sinkZeckendorfList_iff.mpr ⟨by omega, by omega, by simpa using hbi⟩
    rw [ite_eq_left hmem, show b i = 1 by have := h1 i; omega]

/-- **Confluence of the Zeckendorf Game.** Every maximal play starting from `n` unit tokens on
column `0` terminates at the unique canonical Zeckendorf configuration `zeckendorfBoard n`. -/
theorem zeckendorfDigraph_terminal_eq_zeckendorfBoard {n : ℕ} {b : ℕ →₀ ℕ}
    (hreach : ReflTransGen zeckendorfDigraph.Adj (Finsupp.single 0 n) b)
    (hsink : zeckendorfDigraph.IsSink b) : b = zeckendorfBoard n := by
  rw [zeckendorfDigraph_isSink_iff_eq_zeckendorfBoard.mp hsink,
    zeckendorfWeight_eq_of_reflTransGen hreach, zeckendorfWeight_single_zero]

/-- Canonical equivalence between `ℕ` and sink board configurations
`{b : ℕ →₀ ℕ // zeckendorfDigraph.IsSink b}`, sending `n` to `zeckendorfBoard n` with inverse
`b ↦ zeckendorfWeight b.1`. -/
@[expose]
noncomputable def zeckendorfBoardEquiv : ℕ ≃ {b : ℕ →₀ ℕ // zeckendorfDigraph.IsSink b} where
  toFun n := ⟨zeckendorfBoard n, zeckendorfDigraph_isSink_zeckendorfBoard n⟩
  invFun b := zeckendorfWeight b.val
  left_inv n := zeckendorfWeight_zeckendorfBoard n
  right_inv b := Subtype.ext (zeckendorfDigraph_isSink_iff_eq_zeckendorfBoard.mp b.property).symm

/-- Applying `zeckendorfBoardEquiv` to `n : ℕ` yields `⟨zeckendorfBoard n, _⟩`. -/
@[simp] theorem zeckendorfBoardEquiv_apply (n : ℕ) :
    zeckendorfBoardEquiv n = ⟨zeckendorfBoard n, zeckendorfDigraph_isSink_zeckendorfBoard n⟩ := rfl

/-- Applying `zeckendorfBoardEquiv.symm` to a sink board `b` yields `zeckendorfWeight b.1`. -/
@[simp] theorem zeckendorfBoardEquiv_symm_apply
    (b : {b : ℕ →₀ ℕ // zeckendorfDigraph.IsSink b}) :
    zeckendorfBoardEquiv.symm b = zeckendorfWeight b.val := rfl

/-- Canonical equivalence between sink boards of `zeckendorfDigraph` and valid Zeckendorf
representations, factoring through `zeckendorfBoardEquiv.symm` and `Nat.zeckendorfEquiv`. -/
noncomputable def sinkBoardEquivZeckendorfRep :
    {b : ℕ →₀ ℕ // zeckendorfDigraph.IsSink b} ≃ {l : List ℕ // l.IsZeckendorfRep} :=
  zeckendorfBoardEquiv.symm.trans Nat.zeckendorfEquiv

/-- Composing `sinkBoardEquivZeckendorfRep` with `Nat.zeckendorfEquiv.symm` recovers
`zeckendorfBoardEquiv.symm`. -/
@[simp] theorem sinkBoardEquivZeckendorfRep_trans_symm :
    sinkBoardEquivZeckendorfRep.trans Nat.zeckendorfEquiv.symm = zeckendorfBoardEquiv.symm :=
  Equiv.ext fun b ↦ Nat.zeckendorfEquiv.symm_apply_apply (zeckendorfBoardEquiv.symm b)

/-- Under `sinkBoardEquivZeckendorfRep`, strict lexicographic precedence on valid Zeckendorf
representations characterizes strict inequality of Fibonacci weights `zeckendorfWeight b₁.1 <
zeckendorfWeight b₂.1`. -/
theorem zeckendorfBoard_lex_iff_lt
    {b₁ b₂ : {b : ℕ →₀ ℕ // zeckendorfDigraph.IsSink b}} :
    List.Lex (· < ·)
        (sinkBoardEquivZeckendorfRep b₁).val (sinkBoardEquivZeckendorfRep b₂).val ↔
      zeckendorfWeight b₁.val < zeckendorfWeight b₂.val := by
  change List.Lex (· < ·)
      (Nat.zeckendorf (zeckendorfWeight b₁.val)) (Nat.zeckendorf (zeckendorfWeight b₂.val)) ↔
    zeckendorfWeight b₁.val < zeckendorfWeight b₂.val
  exact Nat.zeckendorf_lex_iff_lt

/-! ### Outgoing options of sparse boards and the Baird-Smith–Epstein–Flint–Miller theorem -/

/-- Outgoing options of `Finsupp.single 0 m`: only Merge applies, requiring `2 ≤ m` and yielding
`Finsupp.single 0 (m - 2) + Finsupp.single 1 1`. -/
theorem zeckendorfDigraph_adj_single_zero_iff (m : ℕ) {b' : ℕ →₀ ℕ} :
    zeckendorfDigraph.Adj (Finsupp.single 0 m) b' ↔
      2 ≤ m ∧ b' = Finsupp.single 0 (m - 2) + Finsupp.single 1 1 := by
  rw [zeckendorfDigraph_adj, zeckendorfMove_iff_sub]
  constructor
  · rintro (⟨h2, rfl⟩ | ⟨i, hi, hi1, -⟩ | ⟨hs1, -⟩ | ⟨k, hsk, -⟩)
    · exact ⟨by simpa using h2, by rw [Finsupp.single_tsub]⟩
    · grind
    · simp at hs1
    · grind
  · rintro ⟨h2, rfl⟩
    exact .inl ⟨by simpa using h2, by rw [Finsupp.single_tsub]⟩

/-- Outgoing options of `Finsupp.single 0 m + Finsupp.single j 1` for `2 ≤ j`: only Merge applies,
requiring `2 ≤ m` and yielding `Finsupp.single 0 (m - 2) + Finsupp.single 1 1 + Finsupp.single j 1`.
-/
theorem zeckendorfDigraph_adj_single_zero_add_single_one_iff {j : ℕ} (hj : 2 ≤ j) (m : ℕ)
    {b' : ℕ →₀ ℕ} :
    zeckendorfDigraph.Adj (Finsupp.single 0 m + Finsupp.single j 1) b' ↔
      2 ≤ m ∧ b' = Finsupp.single 0 (m - 2) + Finsupp.single 1 1 + Finsupp.single j 1 := by
  rw [zeckendorfDigraph_adj, zeckendorfMove_iff_sub]
  refine ⟨?_, fun ⟨h2, rfl⟩ ↦ .inl ⟨by grind,
    Finsupp.ext fun x ↦ by grind [Finsupp.tsub_apply]⟩⟩
  rintro (⟨h2, rfl⟩ | ⟨i, hi, hi1, -⟩ | ⟨hs1, -⟩ | ⟨k, hsk, -⟩)
  · exact ⟨by grind,
      Finsupp.ext fun x ↦ by grind [Finsupp.tsub_apply]⟩
  · grind
  · grind
  · grind

/-- Outgoing options of `Finsupp.single 0 m + Finsupp.single 2 2`: either Interior Split at column
`2` yields `Finsupp.single 0 (m + 1) + Finsupp.single 3 1`, or `2 ≤ m` and Merge at column `0`
yields `Finsupp.single 0 (m - 2) + Finsupp.single 1 1 + Finsupp.single 2 2`. -/
theorem zeckendorfDigraph_adj_single_zero_add_single_two_two_iff (m : ℕ) {b' : ℕ →₀ ℕ} :
    zeckendorfDigraph.Adj (Finsupp.single 0 m + Finsupp.single 2 2) b' ↔
      b' = Finsupp.single 0 (m + 1) + Finsupp.single 3 1 ∨
        (2 ≤ m ∧ b' = Finsupp.single 0 (m - 2) + Finsupp.single 1 1 + Finsupp.single 2 2) := by
  rw [zeckendorfDigraph_adj, zeckendorfMove_iff_sub]
  constructor
  · rintro (⟨h2, rfl⟩ | ⟨i, hi, hi1, -⟩ | ⟨hs1, -⟩ | ⟨k, hsk, rfl⟩)
    · exact .inr ⟨by grind,
        Finsupp.ext fun x ↦ by grind [Finsupp.tsub_apply]⟩
    · grind
    · grind
    · rcases k with _ | k
      · exact .inl (Finsupp.ext fun x ↦ by grind [Finsupp.tsub_apply])
      · grind
  · rintro (rfl | ⟨h2, rfl⟩)
    · exact .inr (.inr (.inr ⟨0, by simp,
        Finsupp.ext fun x ↦ by grind [Finsupp.tsub_apply]⟩))
    · exact .inl ⟨by grind,
        Finsupp.ext fun x ↦ by grind [Finsupp.tsub_apply]⟩

private lemma isSink_single (j : ℕ) : zeckendorfDigraph.IsSink (Finsupp.single j 1) :=
  zeckendorfDigraph_isSink_iff.mpr ⟨fun _ ↦ by grind, fun _ _ ↦ by grind⟩

private lemma isSink_single_zero_add_single {j : ℕ} (hj : 2 ≤ j) :
    zeckendorfDigraph.IsSink (Finsupp.single 0 1 + Finsupp.single j 1) :=
  zeckendorfDigraph_isSink_iff.mpr
    ⟨fun _ ↦ by grind, fun _ _ ↦ by grind⟩

/-- For `n = 2`, the initial position `Finsupp.single 0 2` is an N-position (Player 1 wins in one
move by merging `2 e_0 → e_1`). -/
theorem zeckendorfDigraph_single_zero_two_isNPosition :
    zeckendorfDigraph.IsNPosition zeckendorfDigraph_wellFounded_flip (Finsupp.single 0 2) :=
  isNPosition_iff.mpr ⟨Finsupp.single 1 1, by simpa using ZeckendorfMove.merge 0,
    isPPosition_of_isSink (isSink_single 1)⟩

private lemma add_zero_move_from_s1 {m : ℕ} (hm : 1 ≤ m) :
    zeckendorfDigraph.Adj (Finsupp.single 0 m + Finsupp.single 1 1)
      (Finsupp.single 0 (m - 1) + Finsupp.single 2 1) := by
  have heq : Finsupp.single 0 m + Finsupp.single 1 1 =
      Finsupp.single 0 (m - 1) + (Finsupp.single 0 1 + Finsupp.single 1 1) := by
    rw [← add_assoc, ← Finsupp.single_add, Nat.sub_add_cancel hm]
  exact heq ▸ ZeckendorfMove.add (Finsupp.single 0 (m - 1)) 0

private lemma single_zero_isPPosition_of_le_six {n : ℕ} (hle : n ≤ 6) (hne : n ≠ 2) :
    zeckendorfDigraph.IsPPosition zeckendorfDigraph_wellFounded_flip (Finsupp.single 0 n) := by
  rcases n with _ | _ | _ | _ | _ | _ | _ | n
  · have h0 : zeckendorfDigraph.IsSink (0 : ℕ →₀ ℕ) :=
      zeckendorfDigraph_isSink_iff.mpr ⟨fun _ ↦ Nat.zero_le _, fun _ h ↦ nomatch h⟩
    simpa using isPPosition_of_isSink (hwf := zeckendorfDigraph_wellFounded_flip) h0
  · exact isPPosition_of_isSink (isSink_single 0)
  · exact (hne rfl).elim
  · rw [isPPosition_iff]; intro b' hb'
    obtain ⟨_, rfl⟩ := (zeckendorfDigraph_adj_single_zero_iff 3).mp hb'
    rw [← isNPosition_iff_not_isPPosition, isNPosition_iff]
    exact ⟨Finsupp.single 2 1, by simpa using add_zero_move_from_s1 (m := 1) le_rfl,
      isPPosition_of_isSink (isSink_single 2)⟩
  · rw [isPPosition_iff]; intro b' hb'
    obtain ⟨_, rfl⟩ := (zeckendorfDigraph_adj_single_zero_iff 4).mp hb'
    rw [← isNPosition_iff_not_isPPosition, isNPosition_iff]
    exact ⟨Finsupp.single 0 1 + Finsupp.single 2 1, add_zero_move_from_s1 (m := 2) (by decide),
      isPPosition_of_isSink (isSink_single_zero_add_single (by decide))⟩
  · rw [isPPosition_iff]; intro b' hb'
    obtain ⟨_, rfl⟩ := (zeckendorfDigraph_adj_single_zero_iff 5).mp hb'
    rw [← isNPosition_iff_not_isPPosition, isNPosition_iff]
    refine ⟨Finsupp.single 0 2 + Finsupp.single 2 1, add_zero_move_from_s1 (m := 3) (by decide),
      isPPosition_iff.mpr fun u hu ↦ ?_⟩
    obtain ⟨_, rfl⟩ :=
      (zeckendorfDigraph_adj_single_zero_add_single_one_iff (by decide) 2).mp hu
    rw [← isNPosition_iff_not_isPPosition, isNPosition_iff]
    exact ⟨Finsupp.single 3 1, by simpa using ZeckendorfMove.add 0 1,
      isPPosition_of_isSink (isSink_single 3)⟩
  · rw [isPPosition_iff]; intro b' hb'
    obtain ⟨_, rfl⟩ := (zeckendorfDigraph_adj_single_zero_iff 6).mp hb'
    rw [← isNPosition_iff_not_isPPosition, isNPosition_iff]
    refine ⟨Finsupp.single 0 3 + Finsupp.single 2 1, add_zero_move_from_s1 (m := 4) (by decide),
      isPPosition_iff.mpr fun u hu ↦ ?_⟩
    obtain ⟨_, rfl⟩ :=
      (zeckendorfDigraph_adj_single_zero_add_single_one_iff (by decide) 3).mp hu
    rw [← isNPosition_iff_not_isPPosition, isNPosition_iff]
    exact ⟨Finsupp.single 0 1 + Finsupp.single 3 1,
      by simpa [add_assoc] using ZeckendorfMove.add (Finsupp.single 0 1) 1,
      isPPosition_of_isSink (isSink_single_zero_add_single (by decide))⟩
  · omega

private lemma single_zero_isPPosition_of_seven_le {n : ℕ} (hn : 7 ≤ n) :
    zeckendorfDigraph.IsPPosition zeckendorfDigraph_wellFounded_flip (Finsupp.single 0 n) := by
  let hwf := zeckendorfDigraph_wellFounded_flip
  rw [isPPosition_iff]; intro b' hb'
  obtain ⟨_, rfl⟩ := (zeckendorfDigraph_adj_single_zero_iff n).mp hb'
  intro hs₁
  let s₁ := Finsupp.single 0 (n - 2) + Finsupp.single 1 1
  let u₁ := Finsupp.single 0 (n - 3) + Finsupp.single 2 1
  let v := Finsupp.single 0 (n - 5) + Finsupp.single 1 1 + Finsupp.single 2 1
  let w₁ := Finsupp.single 0 (n - 5) + Finsupp.single 3 1
  let w₂ := Finsupp.single 0 (n - 6) + Finsupp.single 2 2
  let z₁ := Finsupp.single 0 (n - 7) + Finsupp.single 1 1 + Finsupp.single 3 1
  have hs₁_u₁ : zeckendorfDigraph.Adj s₁ u₁ := by
    have hsub : n - 2 - 1 = n - 3 := by omega
    simpa [s₁, u₁, hsub] using add_zero_move_from_s1 (m := n - 2) (by omega)
  obtain ⟨t₁, hu₁_t₁, ht₁_P⟩ := isNPosition_iff.mp
    (isNPosition_iff_not_isPPosition.mpr (isPPosition_iff.mp hs₁ u₁ hs₁_u₁))
  obtain ⟨_, rfl⟩ :=
    (zeckendorfDigraph_adj_single_zero_add_single_one_iff (j := 2) (by decide) (n - 3)).mp hu₁_t₁
  have hv_P : zeckendorfDigraph.IsPPosition hwf v := by
    simpa [v, show n - 3 - 2 = n - 5 by omega] using ht₁_P
  have hv_w₁ : zeckendorfDigraph.Adj v w₁ := by
    simpa [v, w₁, add_assoc] using ZeckendorfMove.add (Finsupp.single 0 (n - 5)) 1
  have hv_w₂ : zeckendorfDigraph.Adj v w₂ := by
    have heq_v : v = (Finsupp.single 0 (n - 6) + Finsupp.single 2 1) +
        (Finsupp.single 0 1 + Finsupp.single 1 1) := by
      calc
        v = Finsupp.single 0 ((n - 6) + 1) + Finsupp.single 1 1 + Finsupp.single 2 1 := by
          simp [v, show n - 5 = (n - 6) + 1 by omega]
        _ = Finsupp.single 0 (n - 6) + Finsupp.single 0 1 + Finsupp.single 1 1 +
              Finsupp.single 2 1 := by rw [Finsupp.single_add]
        _ = (Finsupp.single 0 (n - 6) + Finsupp.single 2 1) +
              (Finsupp.single 0 1 + Finsupp.single 1 1) := by abel
    have heq_w₂ : w₂ = (Finsupp.single 0 (n - 6) + Finsupp.single 2 1) + Finsupp.single 2 1 := by
      rw [add_assoc, ← Finsupp.single_add]
    rw [zeckendorfDigraph_adj, heq_v, heq_w₂]
    exact ZeckendorfMove.add (Finsupp.single 0 (n - 6) + Finsupp.single 2 1) 0
  have hw₁_notP : ¬ zeckendorfDigraph.IsPPosition hwf w₁ := isPPosition_iff.mp hv_P w₁ hv_w₁
  have hw₂_notP : ¬ zeckendorfDigraph.IsPPosition hwf w₂ := isPPosition_iff.mp hv_P w₂ hv_w₂
  obtain ⟨t₂, hw₁_t₂, ht₂_P⟩ := isNPosition_iff.mp (isNPosition_iff_not_isPPosition.mpr hw₁_notP)
  obtain ⟨_, rfl⟩ :=
    (zeckendorfDigraph_adj_single_zero_add_single_one_iff (j := 3) (by decide) (n - 5)).mp hw₁_t₂
  have hz₁_P : zeckendorfDigraph.IsPPosition hwf z₁ := by
    simpa [z₁, show n - 5 - 2 = n - 7 by omega] using ht₂_P
  refine hw₂_notP (isPPosition_iff.mpr fun y hy ↦ ?_)
  rcases (zeckendorfDigraph_adj_single_zero_add_single_two_two_iff (n - 6)).mp hy with
    rfl | ⟨hge2, rfl⟩
  · simpa [w₁, show n - 6 + 1 = n - 5 by omega] using hw₁_notP
  · have hy_z₁ : zeckendorfDigraph.Adj
        (Finsupp.single 0 (n - 6 - 2) + Finsupp.single 1 1 + Finsupp.single 2 2) z₁ := by
      have hlhs : (Finsupp.single 0 (n - 8) + Finsupp.single 1 1) + Finsupp.single 2 2 =
          Finsupp.single 0 (n - 6 - 2) + Finsupp.single 1 1 + Finsupp.single 2 2 := by
        simp [show n - 6 - 2 = n - 8 by omega]
      have hrhs : (Finsupp.single 0 (n - 8) + Finsupp.single 1 1) +
          (Finsupp.single 0 1 + Finsupp.single 3 1) = z₁ := by
        calc
          (Finsupp.single 0 (n - 8) + Finsupp.single 1 1) +
              (Finsupp.single 0 1 + Finsupp.single 3 1)
            = (Finsupp.single 0 (n - 8) + Finsupp.single 0 1) + Finsupp.single 1 1 +
                Finsupp.single 3 1 := by abel
          _ = z₁ := by rw [← Finsupp.single_add, show (n - 8) + 1 = n - 7 by omega]
      rw [zeckendorfDigraph_adj, ← hlhs, ← hrhs]
      exact ZeckendorfMove.splitSucc (Finsupp.single 0 (n - 8) + Finsupp.single 1 1) 0
    exact fun hyP ↦ isPPosition_iff.mp hyP z₁ hy_z₁ hz₁_P

/-- For every natural number `n ≠ 2`, the initial position `Finsupp.single 0 n` in the Zeckendorf
Game is a P-position (Player 2 has a winning strategy under normal play). -/
theorem zeckendorfDigraph_single_zero_isPPosition_of_ne_two {n : ℕ} (hn : n ≠ 2) :
    zeckendorfDigraph.IsPPosition zeckendorfDigraph_wellFounded_flip (Finsupp.single 0 n) := by
  by_cases hle : n ≤ 6
  · exact single_zero_isPPosition_of_le_six hle hn
  · exact single_zero_isPPosition_of_seven_le (by omega)

/-- **Baird-Smith, Epstein, Flint, and Miller (2020).** For every `n : ℕ`, the initial position
`Finsupp.single 0 n` of the Zeckendorf Game is a P-position if and only if `n ≠ 2`. -/
theorem zeckendorfDigraph_single_zero_isPPosition_iff (n : ℕ) :
    zeckendorfDigraph.IsPPosition zeckendorfDigraph_wellFounded_flip (Finsupp.single 0 n) ↔
      n ≠ 2 := by
  refine ⟨fun hP h2 ↦ ?_, zeckendorfDigraph_single_zero_isPPosition_of_ne_two⟩
  subst h2
  exact isNPosition_iff_not_isPPosition.mp zeckendorfDigraph_single_zero_two_isNPosition hP

/-- For every `n : ℕ`, the initial position `Finsupp.single 0 n` of the Zeckendorf Game is an
N-position if and only if `n = 2`. -/
theorem zeckendorfDigraph_single_zero_isNPosition_iff (n : ℕ) :
    zeckendorfDigraph.IsNPosition zeckendorfDigraph_wellFounded_flip (Finsupp.single 0 n) ↔
      n = 2 := by
  rw [isNPosition_iff_not_isPPosition, zeckendorfDigraph_single_zero_isPPosition_iff, not_not]

/-- Smith's remoteness of the initial Zeckendorf Game position `Finsupp.single 0 n` is even if and
only if `n ≠ 2`. -/
theorem zeckendorfDigraph_even_remoteness_single_zero_iff (n : ℕ) :
    Even (zeckendorfDigraph.remoteness zeckendorfDigraph_wellFounded_flip
      zeckendorfDigraph_isOutLocallyFinite (Finsupp.single 0 n)) ↔ n ≠ 2 := by
  rw [← isPPosition_iff_even_remoteness, zeckendorfDigraph_single_zero_isPPosition_iff]

/-! ### Conway pre-game realization and two-valued normal-play outcomes -/

/-- Canonical Conway pre-game realization `SetTheory.PGame.{0}` of a Zeckendorf Game board
configuration `b : ℕ →₀ ℕ` via `Digraph.toPGame`. -/
noncomputable def zeckendorfPGame (b : ℕ →₀ ℕ) : SetTheory.PGame.{0} :=
  zeckendorfDigraph.toPGame zeckendorfDigraph_wellFounded_flip b

/-- Every Conway pre-game `zeckendorfPGame b` of the Zeckendorf Game is impartial. -/
instance instIsImpartialZeckendorfPGame (b : ℕ →₀ ℕ) :
    SetTheory.PGame.IsImpartial (zeckendorfPGame b) :=
  zeckendorfDigraph.instIsImpartialToPGame zeckendorfDigraph_wellFounded_flip b

/-- Every Conway pre-game `zeckendorfPGame b` of the Zeckendorf Game is short (hereditarily
finite). -/
theorem isShort_zeckendorfPGame (b : ℕ →₀ ℕ) :
    SetTheory.PGame.IsShort (zeckendorfPGame b) :=
  zeckendorfDigraph.isShort_toPGame zeckendorfDigraph_wellFounded_flip
    zeckendorfDigraph_isOutLocallyFinite b

/-- The Conway pre-game `zeckendorfPGame b` is equivalent to `0` if and only if `b` is a
P-position of `zeckendorfDigraph`. -/
theorem zeckendorfPGame_equiv_zero_iff_isPPosition (b : ℕ →₀ ℕ) :
    (zeckendorfPGame b).Equiv 0 ↔
      zeckendorfDigraph.IsPPosition zeckendorfDigraph_wellFounded_flip b :=
  zeckendorfDigraph.toPGame_equiv_zero_iff_isPPosition zeckendorfDigraph_wellFounded_flip b

/-- The Conway pre-game `zeckendorfPGame b` is fuzzy with `0` if and only if `b` is an
N-position of `zeckendorfDigraph`. -/
theorem zeckendorfPGame_fuzzy_zero_iff_isNPosition (b : ℕ →₀ ℕ) :
    (zeckendorfPGame b).Fuzzy 0 ↔
      zeckendorfDigraph.IsNPosition zeckendorfDigraph_wellFounded_flip b :=
  zeckendorfDigraph.toPGame_fuzzy_zero_iff_isNPosition zeckendorfDigraph_wellFounded_flip b

/-- The Conway pre-game of the initial Zeckendorf Game configuration `Finsupp.single 0 n` is
equivalent to `0` if and only if `n ≠ 2`. -/
theorem zeckendorfPGame_single_zero_equiv_zero_iff (n : ℕ) :
    (zeckendorfPGame (Finsupp.single 0 n)).Equiv 0 ↔ n ≠ 2 :=
  (zeckendorfPGame_equiv_zero_iff_isPPosition (Finsupp.single 0 n)).trans
    (zeckendorfDigraph_single_zero_isPPosition_iff n)

/-- The Conway pre-game of the initial Zeckendorf Game configuration `Finsupp.single 0 n` is
fuzzy with `0` if and only if `n = 2`. -/
theorem zeckendorfPGame_single_zero_fuzzy_zero_iff (n : ℕ) :
    (zeckendorfPGame (Finsupp.single 0 n)).Fuzzy 0 ↔ n = 2 :=
  (zeckendorfPGame_fuzzy_zero_iff_isNPosition (Finsupp.single 0 n)).trans
    (zeckendorfDigraph_single_zero_isNPosition_iff n)

/-- The Conway pre-game `zeckendorfPGame b` is equivalent to the Nim heap of size
`zeckendorfDigraph.grundy zeckendorfDigraph_wellFounded_flip zeckendorfDigraph_isOutLocallyFinite
b`. -/
theorem zeckendorfPGame_equiv_nim_grundy (b : ℕ →₀ ℕ) :
    (zeckendorfPGame b).Equiv
      (SetTheory.PGame.nim
        (zeckendorfDigraph.grundy zeckendorfDigraph_wellFounded_flip
          zeckendorfDigraph_isOutLocallyFinite b : Ordinal.{0})) :=
  zeckendorfDigraph.toPGame_equiv_nim_grundy zeckendorfDigraph_wellFounded_flip
    zeckendorfDigraph_isOutLocallyFinite b

/-- Normal-play outcome (`.P` or `.N`) of a Zeckendorf Game board configuration `b : ℕ →₀ ℕ`. -/
noncomputable def zeckendorfOutcome (b : ℕ →₀ ℕ) : Combinatorics.ImpartialOutcome := by
  classical
  exact if zeckendorfDigraph.IsPPosition zeckendorfDigraph_wellFounded_flip b then .P else .N

/-- Board `b` has outcome `.P` in the Zeckendorf Game if and only if `b` is a P-position of
`zeckendorfDigraph`. -/
theorem zeckendorfOutcome_eq_P_iff_isPPosition (b : ℕ →₀ ℕ) :
    zeckendorfOutcome b = .P ↔
      zeckendorfDigraph.IsPPosition zeckendorfDigraph_wellFounded_flip b := by
  classical
  rw [zeckendorfOutcome]
  split_ifs with h <;> simp [h]

/-- Board `b` has outcome `.N` in the Zeckendorf Game if and only if `b` is an N-position of
`zeckendorfDigraph`. -/
theorem zeckendorfOutcome_eq_N_iff_isNPosition (b : ℕ →₀ ℕ) :
    zeckendorfOutcome b = .N ↔
      zeckendorfDigraph.IsNPosition zeckendorfDigraph_wellFounded_flip b := by
  rw [isNPosition_iff_not_isPPosition, ← zeckendorfOutcome_eq_P_iff_isPPosition,
    ← Combinatorics.ImpartialOutcome.ne_P_iff_eq_N]

/-- The initial Zeckendorf Game board `Finsupp.single 0 n` has outcome `.P` if and only if
`n ≠ 2`. -/
theorem zeckendorfOutcome_single_zero_eq_P_iff (n : ℕ) :
    zeckendorfOutcome (Finsupp.single 0 n) = .P ↔ n ≠ 2 :=
  (zeckendorfOutcome_eq_P_iff_isPPosition (Finsupp.single 0 n)).trans
    (zeckendorfDigraph_single_zero_isPPosition_iff n)

/-- Under `Combinatorics.ImpartialOutcome.equivBool`, the outcome of `Finsupp.single 0 n` maps to
`true` if and only if `n ≠ 2`. -/
theorem zeckendorfOutcome_equivBool_single_zero_eq_true_iff (n : ℕ) :
    (zeckendorfOutcome (Finsupp.single 0 n)).equivBool = true ↔ n ≠ 2 := by
  rw [Combinatorics.ImpartialOutcome.equivBool_apply, decide_eq_true_eq,
    zeckendorfOutcome_single_zero_eq_P_iff]

end Digraph
