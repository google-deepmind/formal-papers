module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Int.Interval

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Self-Avoiding Walks on Integer Lattices

Foundational theory of $n$-step self-avoiding walks on the $d$-dimensional integer lattice
$\mathbb{Z}^d$ (`Fin d → ℤ`) starting at the origin `0`, including `FunLike`, `DecidableEq`,
and computable `Fintype` instances, step-increment characterizations, pairwise Euclidean
squared-distance bounds, structural equivalences with pairwise-bounded integer sequences, step
increment matrices, and signed standard-basis sequences, exact small-step enumerations ($n = 0, 1$,
and $(d, n) = (2, 2), (3, 2)$), exponential orthant/lattice bounds $d^n \le c_d(n) \le (2d)^n$,
nonemptiness for $d \ge 1$, and Hammersley submultiplicativity $c_d(m + n) \le c_d(m) c_d(n)$.

## Main declarations

- `Combinatorics.SelfAvoidingWalk`: `@[ext]` structure of $n$-step self-avoiding walks on
  `Fin d → ℤ` starting at `0`, with `FunLike`, `coe_mk`, `DecidableEq`, and `Fintype` instances.
- `Combinatorics.sawCount`, `Combinatorics.sawCount_def`: cardinality $c_d(n)$ of
  `SelfAvoidingWalk d n`.
- `Combinatorics.SelfAvoidingWalk.stepVector` (exported as `Combinatorics.stepVector`),
  `stepVector_apply`, `stepVector_sq_sum`, `abs_stepVector_le_one`,
  `apply_eq_sum_stepVector`, `apply_sub_apply_eq_sum_stepVector`, `abs_apply_le`,
  `abs_apply_le_nat`, `one_le_sum_sq_sub`, `sum_sq_sub_le`: step-increment representation,
  coordinate bounds $|w_k(a)| \le k \le n$, and pairwise squared-distance bounds
  $1 \le \|w_k - w_j\|_2^2 \le (k - j)^2$ for $j < k$.
- `Combinatorics.selfAvoidingWalkEquivPairBounds`,
  `Combinatorics.selfAvoidingWalkEquivStepVectors`, `Combinatorics.signedBasis`,
  `Combinatorics.signedWalkFun`, `Combinatorics.selfAvoidingWalkEquivSignedSteps`,
  `Combinatorics.selfAvoidingWalkZeroEquiv`, `Combinatorics.selfAvoidingWalkOneEquiv`,
  `Combinatorics.selfAvoidingWalkTwoEquiv`: structural and small-step equivalences.
- `Combinatorics.sawCount_zero`, `Combinatorics.sawCount_one`, `Combinatorics.sawCount_two_two`,
  `Combinatorics.sawCount_three_two`, `Combinatorics.pow_le_sawCount`,
  `Combinatorics.sawCount_le_pow`, `Combinatorics.sawCount_add_le`,
  `Combinatorics.nonempty_selfAvoidingWalk`: exact small-step counts, exponential bounds,
  Hammersley submultiplicativity, and nonemptiness for positive dimension.

## References

* Youssef Lazar, *A lattice point counting approach for the study of the number of self-avoiding
  walks on $\mathbb{Z}^{d}$*, arXiv:2504.13093 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Combinatorics

private lemma one_le_sq_of_ne_zero {z : ℤ} (hz : z ≠ 0) : 1 ≤ z ^ 2 := by
  have h : z ≤ -1 ∨ 1 ≤ z := by omega
  rcases h with h | h <;> nlinarith

/-- An `n`-step self-avoiding walk on $\mathbb{Z}^d$ (`Fin d → ℤ`) starting at `0`,
represented by its sequence of `n + 1` visited sites `toFun : Fin (n + 1) → Fin d → ℤ`
with `toFun 0 = 0`, unit Euclidean step lengths, and pairwise distinct vertices. -/
@[ext]
structure SelfAvoidingWalk (d n : ℕ) where
  /-- Sequence of `n + 1` lattice sites visited along the walk. -/
  toFun : Fin (n + 1) → (Fin d → ℤ)
  /-- The walk begins at the origin `0 ∈ ℤ^d`. -/
  start_eq : toFun 0 = 0
  /-- Each step has unit Euclidean squared norm `∑ a, (toFun (i + 1) a - toFun i a) ^ 2 = 1`. -/
  step_unit : ∀ i : Fin n, ∑ a : Fin d, (toFun i.succ a - toFun i.castSucc a) ^ 2 = 1
  /-- All visited lattice sites are pairwise distinct. -/
  injective : Function.Injective toFun

namespace SelfAvoidingWalk

instance instFunLike (d n : ℕ) : FunLike (SelfAvoidingWalk d n) (Fin (n + 1)) (Fin d → ℤ) where
  coe := SelfAvoidingWalk.toFun
  coe_injective w₁ w₂ h := by cases w₁; cases w₂; subst h; rfl

/-- Coercion of `SelfAvoidingWalk.mk` agrees with its underlying function `toFun`. -/
@[simp]
theorem coe_mk {d n : ℕ} (toFun : Fin (n + 1) → (Fin d → ℤ)) (start_eq : toFun 0 = 0)
    (step_unit : ∀ i : Fin n, ∑ a : Fin d, (toFun i.succ a - toFun i.castSucc a) ^ 2 = 1)
    (injective : Function.Injective toFun) :
    ⇑(mk toFun start_eq step_unit injective) = toFun :=
  rfl

/-- Decidable equality on `SelfAvoidingWalk d n` via vertex-sequence equality. -/
instance instDecidableEq (d n : ℕ) : DecidableEq (SelfAvoidingWalk d n) :=
  fun w₁ w₂ ↦ decidable_of_iff (w₁.toFun = w₂.toFun)
    ⟨fun h ↦ SelfAvoidingWalk.ext h, fun h ↦ by rw [h]⟩

/-- Every `SelfAvoidingWalk d n` starts at the origin `0 ∈ ℤ^d`. -/
@[simp, grind =]
theorem apply_zero {d n : ℕ} (w : SelfAvoidingWalk d n) : w 0 = 0 :=
  w.start_eq

/-- Every coordinate of `w 0` is `0` for a `SelfAvoidingWalk d n`. -/
@[simp, grind =]
theorem apply_zero_coord {d n : ℕ} (w : SelfAvoidingWalk d n) (a : Fin d) : w 0 a = 0 :=
  congrFun w.start_eq a

/-- The vertex map of a `SelfAvoidingWalk d n` is injective. -/
theorem apply_injective {d n : ℕ} (w : SelfAvoidingWalk d n) : Function.Injective w :=
  w.injective

/-! ### Step-increment characterization and pairwise distance bounds -/

/-- Step displacement vector `w (i + 1) a - w i a` at step `i : Fin n` and coordinate
`a : Fin d`. -/
def stepVector {d n : ℕ} (w : SelfAvoidingWalk d n) (i : Fin n) (a : Fin d) : ℤ :=
  w i.succ a - w i.castSucc a

/-- Definitional unfolding of `SelfAvoidingWalk.stepVector`. -/
@[simp, grind =]
theorem stepVector_apply {d n : ℕ} (w : SelfAvoidingWalk d n) (i : Fin n) (a : Fin d) :
    w.stepVector i a = w i.succ a - w i.castSucc a :=
  rfl

/-- Each step vector of a `SelfAvoidingWalk` has unit Euclidean squared norm. -/
theorem stepVector_sq_sum {d n : ℕ} (w : SelfAvoidingWalk d n) (i : Fin n) :
    ∑ a : Fin d, w.stepVector i a ^ 2 = 1 :=
  w.step_unit i

/-- Every coordinate of a step vector of a `SelfAvoidingWalk` satisfies `|w.stepVector i a| ≤ 1`. -/
theorem abs_stepVector_le_one {d n : ℕ} (w : SelfAvoidingWalk d n) (i : Fin n) (a : Fin d) :
    |w.stepVector i a| ≤ 1 := by
  have hle : w.stepVector i a ^ 2 ≤ ∑ b : Fin d, w.stepVector i b ^ 2 :=
    Finset.single_le_sum (fun b _ ↦ sq_nonneg (w.stepVector i b)) (Finset.mem_univ a)
  rw [w.stepVector_sq_sum i] at hle
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- Cumulative prefix sum `∑ i < k, g i` of an integer sequence `g : Fin n → ℤ`. -/
def prefixSum {n : ℕ} (g : Fin n → ℤ) (k : Fin (n + 1)) : ℤ :=
  ∑ i : Fin n, if (i : ℕ) < k then g i else 0

@[simp]
theorem prefixSum_zero {n : ℕ} (g : Fin n → ℤ) : prefixSum g 0 = 0 := by
  simp [prefixSum]

theorem prefixSum_succ {n : ℕ} (g : Fin n → ℤ) (m : Fin n) :
    prefixSum g m.succ = prefixSum g m.castSucc + g m := by
  simp only [prefixSum, Fin.val_succ, Fin.val_castSucc]
  have hterm : ∀ i : Fin n,
      (if (i : ℕ) < (m : ℕ) + 1 then g i else 0) =
        (if (i : ℕ) < (m : ℕ) then g i else 0) + (if i = m then g i else 0) := by
    intro i
    by_cases him : i = m
    · subst him; simp
    · have hne : (i : ℕ) ≠ (m : ℕ) := fun h ↦ him (Fin.ext h)
      split_ifs <;> omega
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, reduceIte]

/-- Each coordinate `w k a` equals the prefix sum of step vectors `∑ i < k, w.stepVector i a`. -/
theorem apply_eq_sum_stepVector {d n : ℕ} (w : SelfAvoidingWalk d n) (k : Fin (n + 1))
    (a : Fin d) :
    w k a = ∑ i : Fin n, if (i : ℕ) < k then w.stepVector i a else 0 := by
  change w k a = prefixSum (fun i ↦ w.stepVector i a) k
  induction k using Fin.induction with
  | zero => rw [w.apply_zero_coord, prefixSum_zero]
  | succ m ih => rw [prefixSum_succ, ← ih, stepVector_apply, add_sub_cancel]

/-- For `j ≤ k`, the coordinate increment `w k a - w j a` equals the sum of `w.stepVector i a`
over `j ≤ i < k`. -/
theorem apply_sub_apply_eq_sum_stepVector {d n : ℕ} (w : SelfAvoidingWalk d n)
    {j k : Fin (n + 1)} (hjk : j ≤ k) (a : Fin d) :
    w k a - w j a =
      ∑ i : Fin n, if (j : ℕ) ≤ i ∧ (i : ℕ) < k then w.stepVector i a else 0 := by
  rw [w.apply_eq_sum_stepVector k a, w.apply_eq_sum_stepVector j a, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hjle : (j : ℕ) ≤ (k : ℕ) := hjk
  split_ifs <;> omega

/-- Every coordinate of `w k` satisfies `|w k a| ≤ k`. -/
theorem abs_apply_le {d n : ℕ} (w : SelfAvoidingWalk d n) (k : Fin (n + 1)) (a : Fin d) :
    |w k a| ≤ k := by
  rw [w.apply_eq_sum_stepVector k a]
  have h1 : |∑ i : Fin n, if (i : ℕ) < k then w.stepVector i a else 0| ≤
      ∑ i : Fin n, |if (i : ℕ) < k then w.stepVector i a else 0| :=
    Finset.abs_sum_le_sum_abs _ _
  have h2 : (∑ i : Fin n, |if (i : ℕ) < k then w.stepVector i a else 0|) ≤
      ∑ i : Fin n, if (i : ℕ) < (k : ℕ) then (1 : ℤ) else 0 := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    split_ifs
    · exact w.abs_stepVector_le_one i a
    · simp
  have h3 : (∑ i : Fin n, if (i : ℕ) < (k : ℕ) then (1 : ℤ) else 0) = (k : ℤ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    have hk : (k : ℕ) ≤ n := Nat.le_of_lt_succ k.isLt
    have hbij : (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < (k : ℕ)).card =
        (Finset.range (k : ℕ)).card := by
      refine Finset.card_bij (fun i _ ↦ (i : ℕ))
        (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun m hm ↦ ⟨⟨m, lt_of_lt_of_le (Finset.mem_range.mp hm) hk⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
    rw [hbij, Finset.card_range]
  exact h1.trans (h2.trans h3.le)

/-- Every coordinate of `w k` satisfies `|w k a| ≤ n`. -/
theorem abs_apply_le_nat {d n : ℕ} (w : SelfAvoidingWalk d n) (k : Fin (n + 1)) (a : Fin d) :
    |w k a| ≤ n :=
  (w.abs_apply_le k a).trans (Int.ofNat_le.mpr (Nat.le_of_lt_succ k.isLt))

/-- Distinct vertices `w j` and `w k` (`j < k`) have Euclidean squared distance at least `1`. -/
theorem one_le_sum_sq_sub {d n : ℕ} (w : SelfAvoidingWalk d n) {j k : Fin (n + 1)}
    (hjk : j < k) :
    1 ≤ ∑ a : Fin d, (w k a - w j a) ^ 2 := by
  have hne : w k ≠ w j := fun h ↦ hjk.ne (w.apply_injective h).symm
  obtain ⟨a₀, ha₀⟩ := Function.ne_iff.mp hne
  exact (one_le_sq_of_ne_zero (sub_ne_zero.mpr ha₀)).trans
    (Finset.single_le_sum (fun a _ ↦ sq_nonneg (w k a - w j a)) (Finset.mem_univ a₀))

private lemma sum_sq_le_sq_sum_abs {d : ℕ} (v : Fin d → ℤ) :
    ∑ a : Fin d, v a ^ 2 ≤ (∑ a : Fin d, |v a|) ^ 2 := by
  rw [sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  rw [Finset.mul_sum, ← sq_abs, sq]
  exact Finset.single_le_sum
    (fun b _ ↦ mul_nonneg (abs_nonneg (v a)) (abs_nonneg (v b))) (Finset.mem_univ a)

private lemma abs_eq_sq_of_abs_le_one {z : ℤ} (hz : |z| ≤ 1) : |z| = z ^ 2 := by
  have hbounds := abs_le.mp hz
  have hcases : z = -1 ∨ z = 0 ∨ z = 1 := by omega
  rcases hcases with rfl | rfl | rfl <;> decide

/-- For `j < k`, the Euclidean squared distance between `w k` and `w j` is at most `(k - j) ^ 2`. -/
theorem sum_sq_sub_le {d n : ℕ} (w : SelfAvoidingWalk d n) {j k : Fin (n + 1)}
    (hjk : j < k) :
    ∑ a : Fin d, (w k a - w j a) ^ 2 ≤ ((k : ℤ) - j) ^ 2 := by
  have hl1 : ∑ a : Fin d, |w k a - w j a| ≤ (k : ℤ) - j := by
    calc
      ∑ a : Fin d, |w k a - w j a|
          = ∑ a : Fin d,
              |∑ i : Fin n, if (j : ℕ) ≤ i ∧ (i : ℕ) < k then w.stepVector i a else 0| := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [w.apply_sub_apply_eq_sum_stepVector hjk.le a]
      _ ≤ ∑ a : Fin d,
            ∑ i : Fin n, |if (j : ℕ) ≤ i ∧ (i : ℕ) < k then w.stepVector i a else 0| :=
          Finset.sum_le_sum fun a _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin n,
            ∑ a : Fin d, |if (j : ℕ) ≤ i ∧ (i : ℕ) < k then w.stepVector i a else 0| :=
          Finset.sum_comm
      _ = ∑ i : Fin n, if (j : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) < k then (1 : ℤ) else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs
          · calc
              ∑ a : Fin d, |w.stepVector i a|
                  = ∑ a : Fin d, w.stepVector i a ^ 2 :=
                    Finset.sum_congr rfl fun a _ ↦
                      abs_eq_sq_of_abs_le_one (w.abs_stepVector_le_one i a)
              _ = 1 := w.stepVector_sq_sum i
          · simp
      _ = (k : ℤ) - j := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hk : (k : ℕ) ≤ n := Nat.le_of_lt_succ k.isLt
          have hjk_nat : (j : ℕ) ≤ (k : ℕ) := hjk.le
          have hbij :
              (Finset.univ.filter fun i : Fin n ↦ (j : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) < k).card =
                (Finset.Ico (j : ℕ) (k : ℕ)).card := by
            refine Finset.card_bij (fun i _ ↦ (i : ℕ))
              (fun i hi ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hi).2)
              (fun _ _ _ _ h ↦ Fin.ext h)
              (fun m hm ↦ ⟨⟨m, lt_of_lt_of_le (Finset.mem_Ico.mp hm).2 hk⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hm⟩, rfl⟩)
          rw [hbij, Nat.card_Ico, Int.ofNat_sub hjk_nat]
  have hnonneg : (0 : ℤ) ≤ ∑ a : Fin d, |w k a - w j a| :=
    Finset.sum_nonneg fun a _ ↦ abs_nonneg _
  exact (sum_sq_le_sq_sum_abs (fun a ↦ w k a - w j a)).trans
    (sq_le_sq' (b := (k : ℤ) - j) (by linarith) hl1)

/-- Ambient finite box `Fin (n + 1) → Fin d → [-n, n]` containing all `n`-step walks on `ℤ^d`. -/
abbrev BoundedLatticeSeq (d n : ℕ) : Type :=
  Fin (n + 1) → (Fin d → Finset.Icc (-(n : ℤ)) (n : ℤ))

/-- Decidable predicate characterizing valid `SelfAvoidingWalk d n` sequences inside
`BoundedLatticeSeq d n`. -/
def IsSelfAvoidingBoundedSeq (d n : ℕ) (g : BoundedLatticeSeq d n) : Prop :=
  (∀ a : Fin d, (g 0 a : ℤ) = 0) ∧
    (∀ i : Fin n, ∑ a : Fin d, ((g i.succ a : ℤ) - (g i.castSucc a : ℤ)) ^ 2 = 1) ∧
    (∀ j k : Fin (n + 1), (∀ a : Fin d, (g j a : ℤ) = (g k a : ℤ)) → j = k)

/-- Equivalence between `SelfAvoidingWalk d n` and `{ g // IsSelfAvoidingBoundedSeq d n g }`. -/
def equivBoundedSeq (d n : ℕ) :
    SelfAvoidingWalk d n ≃ { g : BoundedLatticeSeq d n // IsSelfAvoidingBoundedSeq d n g } where
  toFun w :=
    ⟨fun k a ↦ ⟨w k a, Finset.mem_Icc.mpr
        ⟨neg_le_of_abs_le (w.abs_apply_le_nat k a), le_of_abs_le (w.abs_apply_le_nat k a)⟩⟩,
      ⟨fun a ↦ w.apply_zero_coord a, fun i ↦ w.stepVector_sq_sum i,
        fun _ _ h ↦ w.apply_injective (funext h)⟩⟩
  invFun p :=
    { toFun := fun k a ↦ (p.val k a : ℤ)
      start_eq := funext p.property.1
      step_unit := p.property.2.1
      injective := fun j k h ↦ p.property.2.2 j k (fun a ↦ congrFun h a) }
  left_inv _ := rfl
  right_inv _ := rfl

/-- Computable `Fintype` instance on `SelfAvoidingWalk d n` via the coordinate bound `|w k a| ≤ n`,
embedding into `Fin (n + 1) → (Fin d → Finset.Icc (-(n : ℤ)) (n : ℤ))`. -/
instance instFintype (d n : ℕ) : Fintype (SelfAvoidingWalk d n) :=
  let : DecidablePred (IsSelfAvoidingBoundedSeq d n) := fun g ↦
    inferInstanceAs (Decidable ((∀ a : Fin d, (g 0 a : ℤ) = 0) ∧
      (∀ i : Fin n, ∑ a : Fin d, ((g i.succ a : ℤ) - (g i.castSucc a : ℤ)) ^ 2 = 1) ∧
      (∀ j k : Fin (n + 1), (∀ a : Fin d, (g j a : ℤ) = (g k a : ℤ)) → j = k)))
  Fintype.ofEquiv { g : BoundedLatticeSeq d n // IsSelfAvoidingBoundedSeq d n g }
    (equivBoundedSeq d n).symm

end SelfAvoidingWalk

export SelfAvoidingWalk (stepVector stepVector_apply stepVector_sq_sum abs_stepVector_le_one
  apply_eq_sum_stepVector apply_sub_apply_eq_sum_stepVector abs_apply_le abs_apply_le_nat
  one_le_sum_sq_sub sum_sq_sub_le)

/-! ### Counting function and structural equivalences -/

/-- The number $c_d(n)$ of `n`-step self-avoiding walks on $\mathbb{Z}^d$ starting at `0`. -/
def sawCount (d n : ℕ) : ℕ :=
  Fintype.card (SelfAvoidingWalk d n)

/-- Definitional expansion of `Combinatorics.sawCount`. -/
theorem sawCount_def (d n : ℕ) : sawCount d n = Fintype.card (SelfAvoidingWalk d n) :=
  rfl

/-- Equivalence between `SelfAvoidingWalk d n` and integer vertex sequences starting at `0` whose
pairwise Euclidean squared distances satisfy `1 ≤ ‖f k - f j‖₂² ≤ (k - j)²` for all `j < k`. -/
def selfAvoidingWalkEquivPairBounds (d n : ℕ) :
    SelfAvoidingWalk d n ≃
      { f : Fin (n + 1) → (Fin d → ℤ) //
        f 0 = 0 ∧
          ∀ j k : Fin (n + 1), j < k →
            1 ≤ ∑ a : Fin d, (f k a - f j a) ^ 2 ∧
              ∑ a : Fin d, (f k a - f j a) ^ 2 ≤ ((k : ℤ) - j) ^ 2 } where
  toFun w := ⟨w, w.start_eq, fun _ _ hjk ↦ ⟨w.one_le_sum_sq_sub hjk, w.sum_sq_sub_le hjk⟩⟩
  invFun p :=
    { toFun := p.val
      start_eq := p.property.1
      step_unit := fun i ↦ by
        have h := p.property.2 i.castSucc i.succ (Fin.castSucc_lt_succ (i := i))
        have hsub : ((i.succ : ℤ) - i.castSucc) ^ 2 = 1 := by simp [Fin.val_castSucc]
        omega
      injective := fun j k hjk ↦ by
        rcases lt_trichotomy j k with h | rfl | h
        · have h1 := (p.property.2 j k h).1
          simp [hjk] at h1
        · rfl
        · have h1 := (p.property.2 k j h).1
          simp [hjk] at h1 }
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem selfAvoidingWalkEquivPairBounds_apply (d n : ℕ) (w : SelfAvoidingWalk d n) :
    (selfAvoidingWalkEquivPairBounds d n w).val = w :=
  rfl

@[simp, grind =]
theorem selfAvoidingWalkEquivPairBounds_symm_apply (d n : ℕ)
    (p : { f : Fin (n + 1) → (Fin d → ℤ) //
      f 0 = 0 ∧
        ∀ j k : Fin (n + 1), j < k →
          1 ≤ ∑ a : Fin d, (f k a - f j a) ^ 2 ∧
            ∑ a : Fin d, (f k a - f j a) ^ 2 ≤ ((k : ℤ) - j) ^ 2 }) :
    ⇑((selfAvoidingWalkEquivPairBounds d n).symm p) = p.val :=
  rfl

/-- Equivalence between `SelfAvoidingWalk d n` and unit-norm step-increment matrices
`x : Fin d → Fin n → ℤ` whose cumulative vertex sequences are injective. -/
def selfAvoidingWalkEquivStepVectors (d n : ℕ) :
    SelfAvoidingWalk d n ≃
      { x : Fin d → Fin n → ℤ //
        (∀ i, ∑ a, x a i ^ 2 = 1) ∧
          Function.Injective
            (fun k : Fin (n + 1) ↦ fun a ↦ ∑ i : Fin n, if (i : ℕ) < k then x a i else 0) } where
  toFun w :=
    ⟨fun a i ↦ w.stepVector i a, w.stepVector_sq_sum, fun j k hjk ↦ by
      apply w.apply_injective
      funext a
      rw [w.apply_eq_sum_stepVector j a, w.apply_eq_sum_stepVector k a]
      exact congrFun hjk a⟩
  invFun x :=
    { toFun := fun k a ↦ ∑ i : Fin n, if (i : ℕ) < k then x.val a i else 0
      start_eq := funext fun a ↦ SelfAvoidingWalk.prefixSum_zero (x.val a)
      step_unit := fun i ↦ by
        have hstep : ∀ a : Fin d,
            (∑ j : Fin n, if (j : ℕ) < i.succ then x.val a j else 0) -
              (∑ j : Fin n, if (j : ℕ) < i.castSucc then x.val a j else 0) = x.val a i := fun a ↦ by
          change SelfAvoidingWalk.prefixSum (x.val a) i.succ -
            SelfAvoidingWalk.prefixSum (x.val a) i.castSucc = x.val a i
          rw [SelfAvoidingWalk.prefixSum_succ, add_sub_cancel_left]
        simp_rw [hstep]
        exact x.property.1 i
      injective := x.property.2 }
  left_inv w := by
    ext k a
    exact (w.apply_eq_sum_stepVector k a).symm
  right_inv x := by
    ext a i
    change SelfAvoidingWalk.prefixSum (x.val a) i.succ -
      SelfAvoidingWalk.prefixSum (x.val a) i.castSucc = x.val a i
    rw [SelfAvoidingWalk.prefixSum_succ, add_sub_cancel_left]

@[simp, grind =]
theorem selfAvoidingWalkEquivStepVectors_apply (d n : ℕ) (w : SelfAvoidingWalk d n)
    (a : Fin d) (i : Fin n) :
    (selfAvoidingWalkEquivStepVectors d n w).val a i = w.stepVector i a :=
  rfl

@[simp, grind =]
theorem selfAvoidingWalkEquivStepVectors_symm_apply (d n : ℕ)
    (x : { x : Fin d → Fin n → ℤ //
      (∀ i, ∑ a, x a i ^ 2 = 1) ∧
        Function.Injective
          (fun k : Fin (n + 1) ↦ fun a ↦ ∑ i : Fin n, if (i : ℕ) < k then x a i else 0) })
    (k : Fin (n + 1)) (a : Fin d) :
    (selfAvoidingWalkEquivStepVectors d n).symm x k a =
      ∑ i : Fin n, if (i : ℕ) < k then x.val a i else 0 :=
  rfl

/-! ### Signed standard-basis steps and small-step equivalences -/

/-- Signed standard basis vector in `Fin d → ℤ`: $+e_a$ when `b = true`, $-e_a$ when
`b = false`. -/
def signedBasis (d : ℕ) (p : Fin d × Bool) : Fin d → ℤ :=
  fun a ↦ if a = p.1 then (if p.2 then 1 else -1) else 0

@[simp, grind =]
theorem signedBasis_apply (d : ℕ) (p : Fin d × Bool) (a : Fin d) :
    signedBasis d p a = if a = p.1 then (if p.2 then 1 else -1) else 0 :=
  rfl

/-- Every `signedBasis` vector has unit Euclidean squared norm. -/
theorem signedBasis_sq_sum (d : ℕ) (p : Fin d × Bool) :
    ∑ a : Fin d, signedBasis d p a ^ 2 = 1 := by
  have hsq : ∀ a : Fin d, signedBasis d p a ^ 2 = if a = p.1 then 1 else 0 := fun a ↦ by
    by_cases ha : a = p.1 <;> cases hb : p.2 <;> simp [ha, hb]
  simp_rw [hsq]
  simp

/-- `signedBasis d` is injective on `Fin d × Bool`. -/
theorem signedBasis_injective (d : ℕ) : Function.Injective (signedBasis d) := by
  intro p₁ p₂ h
  have h1 := congrFun h p₁.1
  simp only [signedBasis_apply, reduceIte] at h1
  have ha : p₁.1 = p₂.1 := by
    by_contra hne
    have hne' : p₁.1 ≠ p₂.1 := hne
    simp only [hne', reduceIte] at h1
    cases hb : p₁.2 <;> simp [hb] at h1
  rw [ha] at h1
  have hb : p₁.2 = p₂.2 := by
    cases hb₁ : p₁.2 <;> cases hb₂ : p₂.2 <;> simp_all
  exact Prod.ext ha hb

/-- Every integer vector `v : Fin d → ℤ` with unit Euclidean squared norm equals
`signedBasis d p` for some `p : Fin d × Bool`. -/
theorem exists_signedBasis_of_sq_sum_eq_one {d : ℕ} {v : Fin d → ℤ}
    (hv : ∑ a : Fin d, v a ^ 2 = 1) :
    ∃ p : Fin d × Bool, v = signedBasis d p := by
  have hne0 : ∃ a : Fin d, v a ≠ 0 := by
    by_contra h
    push Not at h
    have hzero : ∑ a : Fin d, v a ^ 2 = 0 := Finset.sum_eq_zero fun a _ ↦ by simp [h a]
    omega
  obtain ⟨a₀, ha₀⟩ := hne0
  have ha₀_sq : v a₀ ^ 2 = 1 := by
    have hle := Finset.single_le_sum (fun a _ ↦ sq_nonneg (v a)) (Finset.mem_univ a₀)
    have hge := one_le_sq_of_ne_zero ha₀
    omega
  have hother : ∀ a : Fin d, a ≠ a₀ → v a = 0 := by
    intro a ha
    by_contra hva
    have hva_sq := one_le_sq_of_ne_zero hva
    have htwo : v a ^ 2 + v a₀ ^ 2 ≤ ∑ b : Fin d, v b ^ 2 :=
      Finset.add_le_sum (fun b _ ↦ sq_nonneg (v b)) (Finset.mem_univ a)
        (Finset.mem_univ a₀) ha
    omega
  have hcases : v a₀ = 1 ∨ v a₀ = -1 := by
    have h : v a₀ ≤ -1 ∨ v a₀ = 0 ∨ 1 ≤ v a₀ := by omega
    rcases h with h | h0 | h
    · right; nlinarith
    · exact absurd h0 ha₀
    · left; nlinarith
  rcases hcases with hpos | hneg
  · refine ⟨(a₀, true), funext fun a ↦ ?_⟩
    by_cases ha : a = a₀
    · subst ha; simp [hpos]
    · simp [ha, hother a ha]
  · refine ⟨(a₀, false), funext fun a ↦ ?_⟩
    by_cases ha : a = a₀
    · subst ha; simp [hneg]
    · simp [ha, hother a ha]

/-- Lattice vertex sequence on `Fin d → ℤ` starting at `0` determined by a sequence
`s : Fin n → Fin d × Bool` of signed standard basis steps. -/
def signedWalkFun {d n : ℕ} (s : Fin n → Fin d × Bool) (k : Fin (n + 1)) (a : Fin d) : ℤ :=
  ∑ i : Fin n, if (i : ℕ) < k then signedBasis d (s i) a else 0

@[simp, grind =]
theorem signedWalkFun_zero {d n : ℕ} (s : Fin n → Fin d × Bool) : signedWalkFun s 0 = 0 :=
  funext fun a ↦ SelfAvoidingWalk.prefixSum_zero (fun i ↦ signedBasis d (s i) a)

/-- Each step increment of `signedWalkFun s` is `signedBasis d (s i)`. -/
theorem signedWalkFun_succ_sub {d n : ℕ} (s : Fin n → Fin d × Bool) (i : Fin n) (a : Fin d) :
    signedWalkFun s i.succ a - signedWalkFun s i.castSucc a = signedBasis d (s i) a := by
  change SelfAvoidingWalk.prefixSum (fun j ↦ signedBasis d (s j) a) i.succ -
    SelfAvoidingWalk.prefixSum (fun j ↦ signedBasis d (s j) a) i.castSucc = signedBasis d (s i) a
  rw [SelfAvoidingWalk.prefixSum_succ, add_sub_cancel_left]

/-- Every step of `signedWalkFun s` has unit Euclidean squared norm. -/
theorem signedWalkFun_step_sq_sum {d n : ℕ} (s : Fin n → Fin d × Bool) (i : Fin n) :
    ∑ a : Fin d, (signedWalkFun s i.succ a - signedWalkFun s i.castSucc a) ^ 2 = 1 := by
  simp_rw [signedWalkFun_succ_sub]
  exact signedBasis_sq_sum d (s i)

/-- Equivalence between `SelfAvoidingWalk d n` and sequences `s : Fin n → Fin d × Bool` of signed
standard basis steps generating injective vertex sequences. -/
noncomputable def selfAvoidingWalkEquivSignedSteps (d n : ℕ) :
    SelfAvoidingWalk d n ≃ { s : Fin n → Fin d × Bool // Function.Injective (signedWalkFun s) }
    where
  toFun w :=
    let s : Fin n → Fin d × Bool :=
      fun i ↦ Classical.choose (exists_signedBasis_of_sq_sum_eq_one (w.stepVector_sq_sum i))
    have hs : ∀ i : Fin n, signedBasis d (s i) = w.stepVector i :=
      fun i ↦ (Classical.choose_spec (exists_signedBasis_of_sq_sum_eq_one
        (w.stepVector_sq_sum i))).symm
    ⟨s, fun j k hjk ↦ by
      apply w.apply_injective
      funext a
      rw [w.apply_eq_sum_stepVector j a, w.apply_eq_sum_stepVector k a]
      have h1 : signedWalkFun s j a = ∑ i : Fin n, if (i : ℕ) < j then w.stepVector i a else 0 :=
        Finset.sum_congr rfl fun i _ ↦ by
          split_ifs
          · rw [hs i]
          · rfl
      have h2 : signedWalkFun s k a = ∑ i : Fin n, if (i : ℕ) < k then w.stepVector i a else 0 :=
        Finset.sum_congr rfl fun i _ ↦ by
          split_ifs
          · rw [hs i]
          · rfl
      rw [← h1, ← h2]
      exact congrFun hjk a⟩
  invFun s :=
    { toFun := signedWalkFun s.val
      start_eq := signedWalkFun_zero s.val
      step_unit := signedWalkFun_step_sq_sum s.val
      injective := s.property }
  left_inv w := by
    ext k a
    have hs : ∀ i : Fin n,
        signedBasis d (Classical.choose (exists_signedBasis_of_sq_sum_eq_one
          (w.stepVector_sq_sum i))) = w.stepVector i :=
      fun i ↦ (Classical.choose_spec (exists_signedBasis_of_sq_sum_eq_one
        (w.stepVector_sq_sum i))).symm
    change signedWalkFun _ k a = w k a
    rw [w.apply_eq_sum_stepVector k a]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs
    · rw [hs i]
    · rfl
  right_inv s := by
    apply Subtype.ext
    funext i
    exact signedBasis_injective d
      ((Classical.choose_spec (exists_signedBasis_of_sq_sum_eq_one
        (signedWalkFun_step_sq_sum s.val i))).symm.trans
        (funext fun a ↦ signedWalkFun_succ_sub s.val i a))

/-- Equivalence `SelfAvoidingWalk d 0 ≃ Unit` for `0`-step walks. -/
def selfAvoidingWalkZeroEquiv (d : ℕ) : SelfAvoidingWalk d 0 ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨fun _ ↦ 0, rfl, fun i ↦ Fin.elim0 i, fun j k _ ↦ Fin.ext (by omega)⟩
  left_inv w := by
    ext k a
    rw [Fin.eq_zero k]
    exact (w.apply_zero_coord a).symm
  right_inv _ := rfl

private lemma fin_two_eq (j : Fin 2) : j = 0 ∨ j = 1 := by
  rcases j with ⟨j, hj⟩; omega

private lemma fin_three_eq (j : Fin 3) : j = 0 ∨ j = 1 ∨ j = 2 := by
  rcases j with ⟨j, hj⟩; omega

/-- Every `1`-step signed standard basis sequence generates an injective vertex map. -/
theorem signedWalkFun_one_injective {d : ℕ} (s : Fin 1 → Fin d × Bool) :
    Function.Injective (signedWalkFun s) := by
  intro j k hjk
  have h10 : signedWalkFun s 1 = signedBasis d (s 0) := by
    funext a
    have h := signedWalkFun_succ_sub s 0 a
    rw [show (0 : Fin 1).castSucc = 0 from rfl, signedWalkFun_zero, Pi.zero_apply, sub_zero] at h
    exact h
  have hne0 : signedBasis d (s 0) ≠ 0 := by
    intro h0
    have hsq := signedBasis_sq_sum d (s 0)
    rw [h0] at hsq
    simp at hsq
  rcases fin_two_eq j with rfl | rfl <;> rcases fin_two_eq k with rfl | rfl
  · rfl
  · rw [signedWalkFun_zero, h10] at hjk
    exact absurd hjk.symm hne0
  · rw [h10, signedWalkFun_zero] at hjk
    exact absurd hjk hne0
  · rfl

/-- Equivalence `SelfAvoidingWalk d 1 ≃ Fin d × Bool` for `1`-step walks. -/
noncomputable def selfAvoidingWalkOneEquiv (d : ℕ) : SelfAvoidingWalk d 1 ≃ Fin d × Bool :=
  (selfAvoidingWalkEquivSignedSteps d 1).trans
    ((Equiv.subtypeUnivEquiv signedWalkFun_one_injective).trans
      (Equiv.funUnique (Fin 1) (Fin d × Bool)))

private lemma signedBasis_add_eq_zero_iff {d : ℕ} (p q : Fin d × Bool) :
    signedBasis d p + signedBasis d q = 0 ↔ q.1 = p.1 ∧ q.2 ≠ p.2 := by
  constructor
  · intro h
    have h1 := congrFun h p.1
    simp only [Pi.add_apply, Pi.zero_apply, signedBasis_apply, reduceIte] at h1
    have hq1 : q.1 = p.1 := by
      by_contra hne
      have hne' : p.1 ≠ q.1 := Ne.symm hne
      simp only [hne', reduceIte] at h1
      cases hp2 : p.2 <;> simp [hp2] at h1
    rw [hq1] at h1
    have hq2 : q.2 ≠ p.2 := by
      cases hp2 : p.2 <;> cases hq2' : q.2 <;> simp_all
    exact ⟨hq1, hq2⟩
  · rintro ⟨hq1, hq2⟩
    funext a
    simp only [Pi.add_apply, Pi.zero_apply, signedBasis_apply, hq1]
    by_cases ha : a = p.1
    · subst ha
      cases hp2 : p.2 <;> cases hq2' : q.2 <;> simp_all
    · simp [ha]

/-- Characterization of self-avoidance for `2`-step signed standard basis sequences:
the second step cannot be the exact opposite of the first step. -/
theorem signedWalkFun_two_injective_iff {d : ℕ} (s : Fin 2 → Fin d × Bool) :
    Function.Injective (signedWalkFun s) ↔ (s 1).1 ≠ (s 0).1 ∨ (s 1).2 = (s 0).2 := by
  have hv1 : signedWalkFun s 1 = signedBasis d (s 0) := by
    funext a
    have h := signedWalkFun_succ_sub s 0 a
    rw [show (0 : Fin 2).castSucc = 0 from rfl, signedWalkFun_zero, Pi.zero_apply, sub_zero] at h
    exact h
  have hv2 : signedWalkFun s 2 = signedBasis d (s 0) + signedBasis d (s 1) := by
    funext a
    have h := signedWalkFun_succ_sub s 1 a
    rw [show (1 : Fin 2).succ = 2 from rfl, show (1 : Fin 2).castSucc = 1 from rfl, hv1] at h
    rw [Pi.add_apply, ← h, add_sub_cancel]
  have hne0 : signedBasis d (s 0) ≠ 0 := by
    intro h0
    have hsq := signedBasis_sq_sum d (s 0)
    rw [h0] at hsq
    simp at hsq
  have hne1 : signedBasis d (s 1) ≠ 0 := by
    intro h0
    have hsq := signedBasis_sq_sum d (s 1)
    rw [h0] at hsq
    simp at hsq
  have hinj_iff : Function.Injective (signedWalkFun s) ↔
      signedBasis d (s 0) + signedBasis d (s 1) ≠ 0 := by
    constructor
    · intro hinj h0
      have h02 : signedWalkFun s 0 = signedWalkFun s 2 := by rw [signedWalkFun_zero, hv2, h0]
      exact absurd (hinj h02) (by decide)
    · intro hsum j k hjk
      have hcancel : signedBasis d (s 0) = signedBasis d (s 0) + signedBasis d (s 1) → False := by
        intro heq
        apply hne1
        funext a
        have ha := congrFun heq a
        simp only [Pi.add_apply] at ha
        change signedBasis d (s 1) a = 0
        omega
      rcases fin_three_eq j with rfl | rfl | rfl <;>
        rcases fin_three_eq k with rfl | rfl | rfl
      · rfl
      · rw [signedWalkFun_zero, hv1] at hjk
        exact absurd hjk.symm hne0
      · rw [signedWalkFun_zero, hv2] at hjk
        exact absurd hjk.symm hsum
      · rw [hv1, signedWalkFun_zero] at hjk
        exact absurd hjk hne0
      · rfl
      · rw [hv1, hv2] at hjk
        exact absurd hjk hcancel
      · rw [hv2, signedWalkFun_zero] at hjk
        exact absurd hjk hsum
      · rw [hv2, hv1] at hjk
        exact absurd hjk.symm hcancel
      · rfl
  rw [hinj_iff, ne_eq, signedBasis_add_eq_zero_iff, not_and_or, not_not]

/-- Equivalence between `SelfAvoidingWalk d 2` and non-backtracking two-step signed basis pairs
`{ s : Fin 2 → Fin d × Bool // (s 1).1 ≠ (s 0).1 ∨ (s 1).2 = (s 0).2 }`. -/
noncomputable def selfAvoidingWalkTwoEquiv (d : ℕ) :
    SelfAvoidingWalk d 2 ≃
      { s : Fin 2 → Fin d × Bool // (s 1).1 ≠ (s 0).1 ∨ (s 1).2 = (s 0).2 } :=
  (selfAvoidingWalkEquivSignedSteps d 2).trans
    (Equiv.subtypeEquivRight signedWalkFun_two_injective_iff)

/-! ### Exact evaluations, exponential bounds, and Hammersley submultiplicativity -/

/-- There is a unique `0`-step self-avoiding walk on `ℤ^d` (`sawCount d 0 = 1`). -/
@[simp]
theorem sawCount_zero (d : ℕ) : sawCount d 0 = 1 := by
  rw [sawCount_def, Fintype.card_congr (selfAvoidingWalkZeroEquiv d), Fintype.card_unit]

/-- There are `2 * d` single-step self-avoiding walks on `ℤ^d` (`sawCount d 1 = 2 * d`). -/
@[simp]
theorem sawCount_one (d : ℕ) : sawCount d 1 = 2 * d := by
  rw [sawCount_def, Fintype.card_congr (selfAvoidingWalkOneEquiv d), Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool, mul_comm]

/-- On `ℤ^2`, there are `12` self-avoiding walks of length `2`. -/
theorem sawCount_two_two : sawCount 2 2 = 12 := by
  rw [sawCount_def, Fintype.card_congr (selfAvoidingWalkTwoEquiv 2)]
  decide

/-- On `ℤ^3`, there are `30` self-avoiding walks of length `2`. -/
theorem sawCount_three_two : sawCount 3 2 = 30 := by
  rw [sawCount_def, Fintype.card_congr (selfAvoidingWalkTwoEquiv 3)]
  decide

private lemma signedWalkFun_pos_strict_mono_coord {d n : ℕ} (f : Fin n → Fin d)
    {j k : Fin (n + 1)} (hjk : j < k) :
    signedWalkFun (fun i ↦ (f i, true)) j (f ⟨j.val, by omega⟩) <
      signedWalkFun (fun i ↦ (f i, true)) k (f ⟨j.val, by omega⟩) := by
  let i₀ : Fin n := ⟨j.val, by omega⟩
  let a₀ : Fin d := f i₀
  change signedWalkFun (fun i ↦ (f i, true)) j a₀ < signedWalkFun (fun i ↦ (f i, true)) k a₀
  have hsub : signedWalkFun (fun i ↦ (f i, true)) k a₀ -
      signedWalkFun (fun i ↦ (f i, true)) j a₀ =
      ∑ i : Fin n, if (j : ℕ) ≤ i ∧ (i : ℕ) < k then
        signedBasis d (f i, true) a₀ else 0 := by
    simp only [signedWalkFun, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hjle : (j : ℕ) ≤ (k : ℕ) := hjk.le
    split_ifs <;> omega
  have hpos : (1 : ℤ) ≤ ∑ i : Fin n,
      if (j : ℕ) ≤ i ∧ (i : ℕ) < k then signedBasis d (f i, true) a₀ else 0 := by
    have hnonneg : ∀ i : Fin n,
        (0 : ℤ) ≤ if (j : ℕ) ≤ i ∧ (i : ℕ) < k then signedBasis d (f i, true) a₀ else 0 :=
      fun i ↦ by
        by_cases h1 : (j : ℕ) ≤ i ∧ (i : ℕ) < k <;> by_cases h2 : a₀ = f i <;> simp [h1, h2]
    have hi₀ : (if (j : ℕ) ≤ (i₀ : ℕ) ∧ (i₀ : ℕ) < k then
        signedBasis d (f i₀, true) a₀ else 0) = 1 := by
      have hj1 : (j : ℕ) ≤ (i₀ : ℕ) := le_rfl
      have hk1 : (i₀ : ℕ) < k := hjk
      simp [hj1, hk1, a₀]
    calc
      (1 : ℤ) = if (j : ℕ) ≤ (i₀ : ℕ) ∧ (i₀ : ℕ) < k then
          signedBasis d (f i₀, true) a₀ else 0 := hi₀.symm
      _ ≤ ∑ i : Fin n, if (j : ℕ) ≤ i ∧ (i : ℕ) < k then
          signedBasis d (f i, true) a₀ else 0 :=
        Finset.single_le_sum (fun i _ ↦ hnonneg i) (Finset.mem_univ i₀)
  omega

private def orthantWalk (d n : ℕ) (f : Fin n → Fin d) : SelfAvoidingWalk d n where
  toFun := signedWalkFun (fun i ↦ (f i, true))
  start_eq := signedWalkFun_zero _
  step_unit := signedWalkFun_step_sq_sum _
  injective j k hjk := by
    rcases lt_trichotomy j k with h | rfl | h
    · have hlt := signedWalkFun_pos_strict_mono_coord f h
      have heq := congrFun hjk (f ⟨j.val, by omega⟩)
      omega
    · rfl
    · have hlt := signedWalkFun_pos_strict_mono_coord f h
      have heq := congrFun hjk (f ⟨k.val, by omega⟩)
      omega

private lemma orthantWalk_injective (d n : ℕ) : Function.Injective (orthantWalk d n) := by
  intro f₁ f₂ h
  ext i
  have hstep : (orthantWalk d n f₁).stepVector i = (orthantWalk d n f₂).stepVector i := by
    rw [h]
  have hsb : signedBasis d (f₁ i, true) = signedBasis d (f₂ i, true) := by
    funext a
    have h1 := signedWalkFun_succ_sub (fun j ↦ (f₁ j, true)) i a
    have h2 := signedWalkFun_succ_sub (fun j ↦ (f₂ j, true)) i a
    exact h1.symm.trans ((congrFun hstep a).trans h2)
  exact congrArg Fin.val (congrArg Prod.fst (signedBasis_injective d hsb))

/-- Lower bound `d ^ n ≤ sawCount d n` via positive-orthant walks. -/
theorem pow_le_sawCount (d n : ℕ) : d ^ n ≤ sawCount d n := by
  rw [sawCount_def]
  calc
    d ^ n = Fintype.card (Fin n → Fin d) := by simp
    _ ≤ Fintype.card (SelfAvoidingWalk d n) :=
      Fintype.card_le_of_injective (orthantWalk d n) (orthantWalk_injective d n)

/-- Upper bound `sawCount d n ≤ (2 * d) ^ n` via signed standard-basis step sequences. -/
theorem sawCount_le_pow (d n : ℕ) : sawCount d n ≤ (2 * d) ^ n := by
  rw [sawCount_def, Fintype.card_congr (selfAvoidingWalkEquivSignedSteps d n)]
  calc
    Fintype.card { s : Fin n → Fin d × Bool // Function.Injective (signedWalkFun s) }
        ≤ Fintype.card (Fin n → Fin d × Bool) := Fintype.card_subtype_le _
    _ = (2 * d) ^ n := by simp [mul_comm]

private def prefixWalk {d m n : ℕ} (w : SelfAvoidingWalk d (m + n)) :
    SelfAvoidingWalk d m where
  toFun k := w ⟨k.val, by omega⟩
  start_eq := w.start_eq
  step_unit i := by
    let i' : Fin (m + n) := ⟨i.val, by omega⟩
    have hsucc : (⟨i.succ.val, by omega⟩ : Fin (m + n + 1)) = i'.succ := rfl
    have hcast : (⟨i.castSucc.val, by omega⟩ : Fin (m + n + 1)) = i'.castSucc := rfl
    rw [hsucc, hcast]
    exact w.step_unit i'
  injective _ _ hjk := Fin.ext (Fin.mk.inj (w.apply_injective hjk))

private def suffixWalk {d m n : ℕ} (w : SelfAvoidingWalk d (m + n)) :
    SelfAvoidingWalk d n where
  toFun k := w ⟨m + k.val, by omega⟩ - w ⟨m, by omega⟩
  start_eq := sub_self _
  step_unit i := by
    let i' : Fin (m + n) := ⟨m + i.val, by omega⟩
    have hsucc : (⟨m + i.succ.val, by omega⟩ : Fin (m + n + 1)) = i'.succ := by
      ext; simp [i', add_assoc]
    have hcast : (⟨m + i.castSucc.val, by omega⟩ : Fin (m + n + 1)) = i'.castSucc := rfl
    simp only [Pi.sub_apply, hsucc, hcast, sub_sub_sub_cancel_right]
    exact w.step_unit i'
  injective j k hjk := by
    have heq : w ⟨m + j.val, by omega⟩ = w ⟨m + k.val, by omega⟩ := sub_left_inj.mp hjk
    exact Fin.ext (by have := Fin.mk.inj (w.apply_injective heq); omega)

private lemma splitWalk_injective (d m n : ℕ) :
    Function.Injective (fun w : SelfAvoidingWalk d (m + n) ↦ (prefixWalk w, suffixWalk w)) := by
  intro w₁ w₂ h
  have hpre : prefixWalk w₁ = prefixWalk w₂ := congrArg Prod.fst h
  have hsuf : suffixWalk w₁ = suffixWalk w₂ := congrArg Prod.snd h
  have hm : w₁ ⟨m, by omega⟩ = w₂ ⟨m, by omega⟩ :=
    DFunLike.congr_fun hpre ⟨m, Nat.lt_succ_self m⟩
  ext t a
  by_cases ht : t.val ≤ m
  · exact congrFun (DFunLike.congr_fun hpre ⟨t.val, Nat.lt_succ_of_le ht⟩) a
  · let k : Fin (n + 1) := ⟨t.val - m, by omega⟩
    have hidx : (⟨m + k.val, by omega⟩ : Fin (m + n + 1)) = t := by
      ext; simp only [k]; omega
    have hsub : w₁ ⟨m + k.val, by omega⟩ a - w₁ ⟨m, by omega⟩ a =
        w₂ ⟨m + k.val, by omega⟩ a - w₂ ⟨m, by omega⟩ a :=
      congrFun (DFunLike.congr_fun hsuf k) a
    have hw₁ : w₁ ⟨m + k.val, by omega⟩ a = w₁ t a := congrArg (fun x ↦ w₁ x a) hidx
    have hw₂ : w₂ ⟨m + k.val, by omega⟩ a = w₂ t a := congrArg (fun x ↦ w₂ x a) hidx
    have hm_a : w₁ ⟨m, by omega⟩ a = w₂ ⟨m, by omega⟩ a := congrFun hm a
    rw [hw₁, hw₂] at hsub
    calc
      w₁ t a = (w₁ t a - w₁ ⟨m, by omega⟩ a) + w₁ ⟨m, by omega⟩ a := (sub_add_cancel _ _).symm
      _ = (w₂ t a - w₂ ⟨m, by omega⟩ a) + w₂ ⟨m, by omega⟩ a := by rw [hsub, hm_a]
      _ = w₂ t a := sub_add_cancel _ _

/-- **Hammersley submultiplicativity** for self-avoiding walks on `ℤ^d`:
`sawCount d (m + n) ≤ sawCount d m * sawCount d n`. -/
theorem sawCount_add_le (d m n : ℕ) : sawCount d (m + n) ≤ sawCount d m * sawCount d n := by
  rw [sawCount_def, sawCount_def, sawCount_def, ← Fintype.card_prod]
  exact Fintype.card_le_of_injective _ (splitWalk_injective d m n)

/-- Whenever `d ≥ 1` (`[NeZero d]`), `SelfAvoidingWalk d n` is nonempty for every `n : ℕ`. -/
theorem nonempty_selfAvoidingWalk (d n : ℕ) [NeZero d] : Nonempty (SelfAvoidingWalk d n) :=
  ⟨orthantWalk d n (fun _ ↦ ⟨0, NeZero.pos d⟩)⟩

end Combinatorics
