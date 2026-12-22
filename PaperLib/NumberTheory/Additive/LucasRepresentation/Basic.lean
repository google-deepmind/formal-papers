module

public import PaperLib.Data.Nat.Zeckendorf

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Brown's Lucas Representation and Fibonacci–Lucas Digits

This module develops **Brown's Lucas representation theorem** alongside the indicator-digit and
digit-sum APIs for both Zeckendorf and Lucas decompositions over `ℕ`. While Zeckendorf's theorem
decomposes every natural number uniquely as a sum of non-consecutive Fibonacci numbers `Nat.fib k`
(`k ≥ 2`), J. L. Brown Jr. (1969) showed that the companion Lucas sequence `Nat.lucas` (`L_0 = 2`,
`L_1 = 1`, `L_{n + 2} = L_n + L_{n + 1}`) yields an analogous canonical representation in which
`0` and `1` are both permitted as indices, provided that `2` and `0` never appear simultaneously
(excluding the ambiguity `L_0 + L_2 = 2 + 3 = 5 = 4 + 1 = L_3 + L_1`).

## Main declarations

* `PaperLib.List.IsLucasRep`: validity predicate for a list `l : List ℕ` of Lucas indices,
  requiring the adjacent gap condition `b + 2 ≤ a` together with the boundary exclusion
  `¬ (2 ∈ l ∧ 0 ∈ l)`, with structural API (`PaperLib.List.isLucasRep_nil`,
  `PaperLib.List.isLucasRep_singleton`, `PaperLib.List.isLucasRep_cons_iff`,
  `PaperLib.List.IsLucasRep.of_cons`, `PaperLib.List.IsLucasRep.pairwise_add_two_le`,
  `PaperLib.List.IsLucasRep.pairwise_gt`, `PaperLib.List.IsLucasRep.nodup`,
  `PaperLib.List.IsLucasRep.not_two_and_zero`, `PaperLib.List.IsLucasRep.sum_lucas_lt`).
* `PaperLib.Nat.greatestLucas`: greatest Lucas index (`0` at `0`, `1` at `1`, `0` at `2`, and
  `(n + 1).findGreatest (fun k ↦ 2 ≤ k ∧ lucas k ≤ n)` for `n ≥ 3`), with order adjunctions
  `PaperLib.Nat.le_greatestLucas_iff`, `PaperLib.Nat.greatestLucas_lt_iff`, and exact inverse
  `PaperLib.Nat.greatestLucas_lucas`.
* `PaperLib.Nat.lucasRep`, `PaperLib.Nat.lucasEquiv`: greedy Lucas decomposition `ℕ → List ℕ` and
  canonical equivalence `ℕ ≃ {l : List ℕ // PaperLib.List.IsLucasRep l}`
  (`PaperLib.Nat.isLucasRep_lucasRep`, `PaperLib.Nat.sum_lucasRep_lucas`,
  `PaperLib.Nat.lucasRep_sum_lucas`).
* `PaperLib.Nat.zeckendorfDigit`, `PaperLib.Nat.zeckendorfDigitSum`: `{0, 1}`-valued Zeckendorf
  digit indicators and digit-sum function (`zeckendorfDigitSum n = n.zeckendorf.length`), with
  non-adjacency, reconstructions, sequence uniqueness (`PaperLib.Nat.zeckendorfDigit_unique`),
  explicit list recovery, positivity (`PaperLib.Nat.zeckendorfDigitSum_pos_iff`), and additive
  upper bound `PaperLib.Nat.zeckendorfDigitSum_le_self`.
* `PaperLib.Nat.lucasDigit`, `PaperLib.Nat.lucasDigitSum`: `{0, 1}`-valued Lucas digit indicators
  and digit-sum function (`lucasDigitSum n = (lucasRep n).length`), with non-adjacency, `{0, 2}`
  exclusion (`PaperLib.Nat.lucasDigit_zero_add_two_le_one`), sequence uniqueness
  (`PaperLib.Nat.lucasDigit_unique`), explicit list recovery, positivity
  (`PaperLib.Nat.lucasDigitSum_pos_iff`), and additive upper bound
  `PaperLib.Nat.lucasDigitSum_le_self`.

## References

* Kelly Lao, Steven J. Miller, Nicholas Rosa, Mark Shiliaev, Garrett Tresch, et al., *On
  Zeckendorf-Niven numbers and arithmetic progressions*, arXiv:2606.24006 (2026) (source
  licensed under CC BY 4.0).
-/

public section

private local instance instIsTransGapTwo : IsTrans ℕ fun a b ↦ b + 2 ≤ a :=
  ⟨fun _ _ _ _ _ ↦ by omega⟩

namespace PaperLib.List

open _root_.List

private theorem pairwise_rel_or_symm {α : Type*} {R : α → α → Prop} :
    ∀ {l : List α}, l.Pairwise R → ∀ {a b : α}, a ∈ l → b ∈ l → a ≠ b → R a b ∨ R b a
  | [], _, _, _, ha, _, _ => by simp at ha
  | x :: t, hpw, a, b, ha, hb, hab => by
    rw [pairwise_cons] at hpw
    rcases mem_cons.mp ha with rfl | ha' <;> rcases mem_cons.mp hb with rfl | hb'
    · exact (hab rfl).elim
    · exact Or.inl (hpw.1 b hb')
    · exact Or.inr (hpw.1 a ha')
    · exact pairwise_rel_or_symm hpw.2 ha' hb' hab

/-! ### Valid Lucas representation lists -/

/-- A list `l : List ℕ` is a valid Lucas representation if consecutive entries decrease by at
least `2` (`b + 2 ≤ a`) and `2` and `0` do not both appear in `l`. -/
def IsLucasRep (l : List ℕ) : Prop :=
  l.IsChain (fun a b ↦ b + 2 ≤ a) ∧ ¬ (2 ∈ l ∧ 0 ∈ l)

/-- Definitional characterization of `PaperLib.List.IsLucasRep`. -/
theorem isLucasRep_def (l : List ℕ) :
    IsLucasRep l ↔ l.IsChain (fun a b ↦ b + 2 ≤ a) ∧ ¬ (2 ∈ l ∧ 0 ∈ l) :=
  Iff.rfl

/-- The empty list is a valid Lucas representation. -/
@[simp]
theorem isLucasRep_nil : IsLucasRep [] := by simp [IsLucasRep]

/-- Every singleton list `[k]` is a valid Lucas representation. -/
@[simp]
theorem isLucasRep_singleton (k : ℕ) : IsLucasRep [k] := by
  simp only [IsLucasRep, isChain_singleton, mem_singleton, true_and]
  omega

/-- Characterization of `IsLucasRep (a :: l)`: `b + 2 ≤ a` for the head `b` of `l` (if nonempty),
`a` and `0` do not create `{0, 2}`, and `IsLucasRep l`. -/
theorem isLucasRep_cons_iff {a : ℕ} {l : List ℕ} :
    IsLucasRep (a :: l) ↔
      (∀ b ∈ l.head?, b + 2 ≤ a) ∧ ¬ (a = 2 ∧ 0 ∈ l) ∧ IsLucasRep l := by
  rw [IsLucasRep, isChain_cons, IsLucasRep]
  constructor
  · rintro ⟨⟨hhead, hchain⟩, h20⟩
    refine ⟨hhead, fun ⟨ha2, h0⟩ ↦ h20 ⟨ha2 ▸ mem_cons_self, mem_cons_of_mem a h0⟩,
      ⟨hchain, fun ⟨h2, h0⟩ ↦ h20 ⟨mem_cons_of_mem a h2, mem_cons_of_mem a h0⟩⟩⟩
  · rintro ⟨hhead, ha20, ⟨hchain, hl20⟩⟩
    refine ⟨⟨hhead, hchain⟩, fun ⟨h2, h0⟩ ↦ ?_⟩
    rcases mem_cons.mp h2 with rfl | h2l <;> rcases mem_cons.mp h0 with h0a | h0l
    · exact absurd h0a (by omega)
    · exact ha20 ⟨rfl, h0l⟩
    · subst h0a
      cases l with
      | nil => simp at h2l
      | cons b _ => have hb : b + 2 ≤ 0 := hhead b rfl; omega
    · exact hl20 ⟨h2l, h0l⟩

/-- The tail of a nonempty valid Lucas representation is a valid Lucas representation. -/
theorem IsLucasRep.of_cons {a : ℕ} {l : List ℕ} (hl : IsLucasRep (a :: l)) : IsLucasRep l :=
  (isLucasRep_cons_iff.mp hl).2.2

/-- Every valid Lucas representation satisfies `b + 2 ≤ a` pairwise. -/
theorem IsLucasRep.pairwise_add_two_le {l : List ℕ} (hl : IsLucasRep l) :
    l.Pairwise (fun a b ↦ b + 2 ≤ a) := isChain_iff_pairwise.mp hl.1

/-- Every valid Lucas representation is strictly decreasing (`Pairwise (· > ·)`). -/
theorem IsLucasRep.pairwise_gt {l : List ℕ} (hl : IsLucasRep l) : l.Pairwise (· > ·) :=
  hl.pairwise_add_two_le.imp fun h ↦ by omega

/-- Every valid Lucas representation is duplicate-free. -/
theorem IsLucasRep.nodup {l : List ℕ} (hl : IsLucasRep l) : l.Nodup := hl.pairwise_gt.nodup

/-- A valid Lucas representation cannot contain both `2` and `0`. -/
theorem IsLucasRep.not_two_and_zero {l : List ℕ} (hl : IsLucasRep l) : ¬ (2 ∈ l ∧ 0 ∈ l) := hl.2

private theorem IsLucasRep.tail_eq_nil_of_le_two {a : ℕ} {t : List ℕ}
    (hl : IsLucasRep (a :: t)) (ha : a ≤ 2) : t = [] := by
  have hcons := isLucasRep_cons_iff.mp hl
  cases t with
  | nil => rfl
  | cons b t' =>
    have hb : b + 2 ≤ a := hcons.1 b rfl
    rcases (by omega : a < 2 ∨ a = 2) with ha2 | rfl
    · omega
    · have hb0 : b = 0 := by omega
      subst hb0
      exact (hcons.2.1 ⟨rfl, mem_cons_self⟩).elim

/-- **Lucas sum upper bound.** If `l` is a valid Lucas representation whose entries are all strictly
less than `n` with `2 ≤ n`, then `(l.map Nat.lucas).sum < Nat.lucas n`. -/
theorem IsLucasRep.sum_lucas_lt : ∀ {l : List ℕ} {n : ℕ},
    IsLucasRep l → 2 ≤ n → (∀ a ∈ l, a < n) → (l.map Nat.lucas).sum < Nat.lucas n
  | [], n, _, _, _ => by simpa using Nat.lucas_pos n
  | a :: t, n, hl, hn, hlt => by
    have han : a < n := hlt a mem_cons_self
    rcases Nat.lt_trichotomy a 2 with ha2 | rfl | ha2
    · obtain rfl : t = [] := hl.tail_eq_nil_of_le_two (by omega)
      have hla : Nat.lucas a ≤ 2 := by
        rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;> simp [Nat.lucas_zero, Nat.lucas_one]
      have hln : 3 ≤ Nat.lucas n := by
        simpa [Nat.lucas_two] using
          Nat.lucas_strictMonoOn.monotoneOn (by simp) (by simp; omega) hn
      simp only [map_cons, map_nil, sum_cons, sum_nil, add_zero]
      omega
    · obtain rfl : t = [] := hl.tail_eq_nil_of_le_two le_rfl
      have h3n : 3 ≤ n := by omega
      have h3 : Nat.lucas 3 = 4 := by
        rw [show (3 : ℕ) = 1 + 2 from rfl, Nat.lucas_add_two, Nat.lucas_one, Nat.lucas_two]
      have hln : 4 ≤ Nat.lucas n := by
        simpa [h3] using Nat.lucas_strictMonoOn.monotoneOn (by simp) (by simp; omega) h3n
      simp only [map_cons, map_nil, sum_cons, sum_nil, add_zero, Nat.lucas_two]
      omega
    · have ha3 : 3 ≤ a := ha2
      have ht_lt : ∀ b ∈ t, b < a - 1 := by
        intro b hb
        have hpw := (pairwise_cons.mp hl.pairwise_add_two_le).1 b hb
        omega
      have ih : (t.map Nat.lucas).sum < Nat.lucas (a - 1) :=
        sum_lucas_lt hl.of_cons (by omega) ht_lt
      have hrec : Nat.lucas a + Nat.lucas (a - 1) = Nat.lucas (a + 1) := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ha3
        rw [show k + 3 - 1 = k + 2 from rfl, show k + 3 + 1 = (k + 2) + 2 from rfl,
          Nat.lucas_add_two (k + 2), add_comm]
      have hmono : Nat.lucas (a + 1) ≤ Nat.lucas n :=
        Nat.lucas_strictMonoOn.monotoneOn (by simp) (by simp; omega) (by omega)
      simp only [map_cons, sum_cons]
      omega

end PaperLib.List

namespace PaperLib.Nat

open _root_.Nat
open PaperLib.List

private theorem lucas_three : lucas 3 = 4 := by
  rw [show (3 : ℕ) = 1 + 2 from rfl, lucas_add_two, lucas_one, lucas_two]

private theorem lucas_four : lucas 4 = 7 := by
  rw [show (4 : ℕ) = 2 + 2 from rfl, lucas_add_two, lucas_two, lucas_three]

private theorem lucas_add_lucas_sub_one {a : ℕ} (ha : 1 ≤ a) :
    lucas a + lucas (a - 1) = lucas (a + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ha
  rw [Nat.add_sub_cancel, show k + 1 + 1 = k + 2 from rfl, lucas_add_two, add_comm]

/-! ### Growth bounds, greatest Lucas index, and greedy Lucas decomposition -/

/-- For every `2 ≤ k`, `k + 1 ≤ lucas k`. -/
theorem add_one_le_lucas {k : ℕ} (hk : 2 ≤ k) : k + 1 ≤ lucas k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more m ih0 ih1 =>
    rw [show m + 2 + 2 = (m + 2) + 2 from rfl, lucas_add_two,
      show m + 2 + 1 = m + 1 + 2 by omega]
    change m + 2 + 1 ≤ lucas (m + 2) at ih0
    change m + 1 + 2 + 1 ≤ lucas (m + 1 + 2) at ih1
    omega

/-- For every `k : ℕ`, `k ≤ lucas k`. -/
theorem self_le_lucas (k : ℕ) : k ≤ lucas k := by
  rcases Nat.lt_or_ge k 2 with hk | hk
  · rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> simp [lucas_zero, lucas_one]
  · exact le_trans (Nat.le_succ k) (add_one_le_lucas hk)

/-- The greatest Lucas index `greatestLucas n`, defined to be `0` at `0`, `1` at `1`, `0` at `2`,
and the largest `k ≤ n + 1` satisfying `2 ≤ k` and `lucas k ≤ n` for `3 ≤ n`. -/
def greatestLucas : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | n + 3 => (n + 4).findGreatest (fun k ↦ 2 ≤ k ∧ lucas k ≤ n + 3)

/-- Explicit piecewise specification of `PaperLib.Nat.greatestLucas`. -/
theorem greatestLucas_def (n : ℕ) :
    greatestLucas n = match n with
      | 0 => 0
      | 1 => 1
      | 2 => 0
      | n + 3 => (n + 4).findGreatest (fun k ↦ 2 ≤ k ∧ lucas k ≤ n + 3) := by
  rcases n with _ | _ | _ | _ <;> rfl

/-- Base value `greatestLucas 0 = 0`. -/
@[simp, grind =]
theorem greatestLucas_zero : greatestLucas 0 = 0 := greatestLucas_def 0

/-- Base value `greatestLucas 1 = 1`. -/
@[simp, grind =]
theorem greatestLucas_one : greatestLucas 1 = 1 := greatestLucas_def 1

/-- Base value `greatestLucas 2 = 0`. -/
@[simp, grind =]
theorem greatestLucas_two : greatestLucas 2 = 0 := greatestLucas_def 2

/-- For `3 ≤ n`, `greatestLucas n` equals `(n + 1).findGreatest (fun k ↦ 2 ≤ k ∧ lucas k ≤ n)`. -/
theorem greatestLucas_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    greatestLucas n = (n + 1).findGreatest (fun k ↦ 2 ≤ k ∧ lucas k ≤ n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rfl

/-- For `3 ≤ n`, `2 ≤ greatestLucas n`. -/
theorem two_le_greatestLucas {n : ℕ} (hn : 3 ≤ n) : 2 ≤ greatestLucas n := by
  rw [greatestLucas_of_three_le hn]
  exact (findGreatest_spec (P := fun k ↦ 2 ≤ k ∧ lucas k ≤ n) (n := n + 1) (m := 2)
    (by omega) ⟨le_rfl, by simpa [lucas_two] using hn⟩).1

/-- For every `0 < n`, `lucas (greatestLucas n) ≤ n`. -/
theorem lucas_greatestLucas_le {n : ℕ} (hn : 0 < n) : lucas (greatestLucas n) ≤ n := by
  rcases Nat.lt_or_ge n 3 with hn3 | hn3
  · rcases (by omega : n = 1 ∨ n = 2) with rfl | rfl <;>
      simp [greatestLucas_one, greatestLucas_two, lucas_zero, lucas_one]
  · rw [greatestLucas_of_three_le hn3]
    exact (findGreatest_spec (P := fun k ↦ 2 ≤ k ∧ lucas k ≤ n) (n := n + 1) (m := 2)
      (by omega) ⟨le_rfl, by simpa [lucas_two] using hn3⟩).2

/-- Galois adjunction for `greatestLucas` above `2`: for `2 ≤ m`,
`m ≤ greatestLucas n ↔ lucas m ≤ n`. -/
theorem le_greatestLucas_iff {m n : ℕ} (hm : 2 ≤ m) :
    m ≤ greatestLucas n ↔ lucas m ≤ n := by
  rcases Nat.lt_or_ge n 3 with hn3 | hn3
  · have h3 : 3 ≤ lucas m := by
      simpa [lucas_two] using lucas_strictMonoOn.monotoneOn (by simp) (by simp; omega) hm
    rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl <;>
      simp only [greatestLucas_zero, greatestLucas_one, greatestLucas_two] <;> omega
  · constructor
    · intro hle
      have h2 := two_le_greatestLucas hn3
      have hmono : lucas m ≤ lucas (greatestLucas n) :=
        lucas_strictMonoOn.monotoneOn (by simp; omega) (by simp; omega) hle
      exact hmono.trans (lucas_greatestLucas_le (by omega))
    · intro hln
      rw [greatestLucas_of_three_le hn3]
      have hadd := add_one_le_lucas hm
      have hmn : m ≤ n + 1 := by omega
      exact le_findGreatest hmn ⟨hm, hln⟩

/-- Dual strict inequality for `greatestLucas`: for `2 ≤ n`, `greatestLucas m < n ↔ m < lucas n`. -/
theorem greatestLucas_lt_iff {m n : ℕ} (hn : 2 ≤ n) :
    greatestLucas m < n ↔ m < lucas n :=
  lt_iff_lt_of_le_iff_le (le_greatestLucas_iff hn)

/-- For `3 ≤ n`, `n < lucas (greatestLucas n + 1)`. -/
theorem lt_lucas_greatestLucas_add_one {n : ℕ} (hn : 3 ≤ n) :
    n < lucas (greatestLucas n + 1) :=
  (greatestLucas_lt_iff (by have h2 := two_le_greatestLucas hn; omega)).mp (Nat.lt_succ_self _)

/-- `greatestLucas` is a left inverse to `lucas` on all of `ℕ`. -/
@[simp]
theorem greatestLucas_lucas (k : ℕ) : greatestLucas (lucas k) = k := by
  rcases Nat.lt_or_ge k 2 with hk | hk
  · rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;>
      simp [lucas_zero, lucas_one]
  · have h1 : k ≤ greatestLucas (lucas k) := (le_greatestLucas_iff hk).mpr le_rfl
    have h2 : greatestLucas (lucas k) < k + 1 :=
      (greatestLucas_lt_iff (by omega)).mpr (lucas_lt_lucas_succ (by omega))
    omega

/-- The greedy Lucas decomposition `lucasRep : ℕ → List ℕ`, returning `[]` at `0`, `[1]` at `1`,
`[0]` at `2`, and `greatestLucas n :: lucasRep (n - lucas (greatestLucas n))` for `3 ≤ n`. -/
def lucasRep : ℕ → List ℕ
  | 0 => []
  | 1 => [1]
  | 2 => [0]
  | m + 3 =>
    let a := greatestLucas (m + 3)
    a :: lucasRep (m + 3 - lucas a)
termination_by n => n
decreasing_by
  have hpos : 0 < lucas (greatestLucas (m + 3)) := lucas_pos _
  have hle : lucas (greatestLucas (m + 3)) ≤ m + 3 := lucas_greatestLucas_le (by omega)
  omega

/-- Explicit piecewise recurrence for `PaperLib.Nat.lucasRep`. -/
theorem lucasRep_def (n : ℕ) :
    lucasRep n = match n with
      | 0 => []
      | 1 => [1]
      | 2 => [0]
      | m + 3 =>
        let a := greatestLucas (m + 3)
        a :: lucasRep (m + 3 - lucas a) := by
  rcases n with _ | _ | _ | m <;> · conv_lhs => unfold lucasRep

/-- `lucasRep 0 = []`. -/
@[simp, grind =]
theorem lucasRep_zero : lucasRep 0 = [] := lucasRep_def 0

/-- `lucasRep 1 = [1]`. -/
@[simp, grind =]
theorem lucasRep_one : lucasRep 1 = [1] := lucasRep_def 1

/-- `lucasRep 2 = [0]`. -/
@[simp, grind =]
theorem lucasRep_two : lucasRep 2 = [0] := lucasRep_def 2

/-- Equational lemma for `lucasRep n` when `3 ≤ n`. -/
@[simp]
theorem lucasRep_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    lucasRep n = greatestLucas n :: lucasRep (n - lucas (greatestLucas n)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact lucasRep_def (m + 3)

/-! ### Brown's Lucas representation theorem -/

/-- For every `n : ℕ`, `lucasRep n` is a valid Lucas representation. -/
theorem isLucasRep_lucasRep (n : ℕ) : IsLucasRep (lucasRep n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.lt_or_ge n 3 with hn3 | hn3
    · rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl <;> simp
    · have ha2 : 2 ≤ greatestLucas n := two_le_greatestLucas hn3
      have hle : lucas (greatestLucas n) ≤ n := lucas_greatestLucas_le (by omega)
      have hlt : n < lucas (greatestLucas n + 1) := lt_lucas_greatestLucas_add_one hn3
      have hrec : lucas (greatestLucas n + 1) =
          lucas (greatestLucas n - 1) + lucas (greatestLucas n) := by
        rw [← lucas_add_lucas_sub_one (by omega), add_comm]
      have hr_lt_L : n - lucas (greatestLucas n) < lucas (greatestLucas n - 1) := by omega
      have hr_lt_n : n - lucas (greatestLucas n) < n := Nat.sub_lt (by omega) (lucas_pos _)
      have ihr : IsLucasRep (lucasRep (n - lucas (greatestLucas n))) := ih _ hr_lt_n
      rw [lucasRep_of_three_le hn3, isLucasRep_cons_iff]
      refine ⟨?_, ?_, ihr⟩
      · intro b hb
        rcases Nat.lt_or_ge (n - lucas (greatestLucas n)) 3 with hr3 | hr3
        · rcases (by omega : n - lucas (greatestLucas n) = 0 ∨
              n - lucas (greatestLucas n) = 1 ∨ n - lucas (greatestLucas n) = 2) with
            hr0 | hr1 | hr2
          · rw [hr0, lucasRep_zero] at hb; simp at hb
          · rw [hr1, lucasRep_one, List.head?_cons, Option.mem_some_iff] at hb; subst hb
            have hne2 : greatestLucas n ≠ 2 := by
              intro haeq
              have hL1 : lucas (greatestLucas n - 1) = 1 := by rw [haeq]; simp [lucas_one]
              omega
            omega
          · rw [hr2, lucasRep_two, List.head?_cons, Option.mem_some_iff] at hb; subst hb; omega
        · rw [lucasRep_of_three_le hr3, List.head?_cons, Option.mem_some_iff] at hb; subst hb
          have ha4 : 4 ≤ greatestLucas n := by
            by_contra hlt4
            rcases (by omega : greatestLucas n = 2 ∨ greatestLucas n = 3) with haeq | haeq
            · have hL1 : lucas (greatestLucas n - 1) = 1 := by rw [haeq]; simp [lucas_one]
              omega
            · have hL2 : lucas (greatestLucas n - 1) = 3 := by
                rw [haeq, show (3 - 1 : ℕ) = 2 from rfl, lucas_two]
              omega
          have hb_lt : greatestLucas (n - lucas (greatestLucas n)) < greatestLucas n - 1 :=
            (greatestLucas_lt_iff (by omega)).mpr hr_lt_L
          omega
      · rintro ⟨ha2', h0⟩
        have hL1 : lucas (greatestLucas n - 1) = 1 := by rw [ha2']; simp [lucas_one]
        have hr0 : n - lucas (greatestLucas n) = 0 := by omega
        rw [hr0, lucasRep_zero] at h0; simp at h0

/-- The Lucas sum of `lucasRep n` equals `n`. -/
@[simp]
theorem sum_lucasRep_lucas (n : ℕ) : ((lucasRep n).map lucas).sum = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.lt_or_ge n 3 with hn3 | hn3
    · rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl <;>
        simp [lucas_zero, lucas_one]
    · have hle : lucas (greatestLucas n) ≤ n := lucas_greatestLucas_le (by omega)
      have hr_lt : n - lucas (greatestLucas n) < n := Nat.sub_lt (by omega) (lucas_pos _)
      rw [lucasRep_of_three_le hn3, List.map_cons, List.sum_cons, ih _ hr_lt]
      omega

/-- Uniqueness half of Brown's theorem: `lucasRep` recovers any valid Lucas representation from its
Lucas sum. -/
theorem lucasRep_sum_lucas : ∀ {l : List ℕ}, IsLucasRep l → lucasRep (l.map lucas).sum = l
  | [], _ => by simp
  | a :: t, hl => by
    have hcons := isLucasRep_cons_iff.mp hl
    rcases Nat.lt_or_ge a 3 with ha3 | ha3
    · obtain rfl : t = [] := hl.tail_eq_nil_of_le_two (by omega)
      rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl
      · simp [lucas_zero]
      · simp [lucas_one]
      · have h3 : (([2] : List ℕ).map lucas).sum = 3 := by
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, lucas_two]
        rw [h3, lucasRep_of_three_le le_rfl]
        have hg3 : greatestLucas 3 = 2 := by simpa [lucas_two] using greatestLucas_lucas 2
        simp [hg3]
    · set s := ((a :: t).map lucas).sum
      have hs3 : 3 ≤ s := by
        have hla : 4 ≤ lucas a := by
          simpa [lucas_three] using lucas_strictMonoOn.monotoneOn (by simp) (by simp; omega) ha3
        have hle_s : lucas a ≤ s := by simp only [s, List.map_cons, List.sum_cons]; omega
        omega
      have hge : a ≤ greatestLucas s := by
        refine (le_greatestLucas_iff (by omega)).mpr ?_
        simp only [s, List.map_cons, List.sum_cons]; omega
      have hlt : greatestLucas s < a + 1 := by
        refine (greatestLucas_lt_iff (by omega)).mpr (hl.sum_lucas_lt (by omega) fun x hx ↦ ?_)
        rcases List.mem_cons.mp hx with rfl | hxt
        · omega
        · have hpw := (List.pairwise_cons.mp hl.pairwise_gt).1 x hxt; omega
      have hg : greatestLucas s = a := by omega
      rw [lucasRep_of_three_le hs3, hg]
      have hsub : s - lucas a = (t.map lucas).sum := by
        simp only [s, List.map_cons, List.sum_cons, Nat.add_sub_cancel_left]
      rw [hsub, lucasRep_sum_lucas hcons.2.2]

/-- The Lucas representation of any Lucas number `lucas k` is the singleton `[k]`. -/
@[simp]
theorem lucasRep_lucas (k : ℕ) : lucasRep (lucas k) = [k] := by
  simpa using lucasRep_sum_lucas (isLucasRep_singleton k)

/-- **Brown's Lucas representation theorem** as an equivalence between natural numbers and valid
Lucas representations. -/
def lucasEquiv : ℕ ≃ {l : List ℕ // IsLucasRep l} where
  toFun n := ⟨lucasRep n, isLucasRep_lucasRep n⟩
  invFun l := (l.val.map lucas).sum
  left_inv := sum_lucasRep_lucas
  right_inv l := Subtype.ext <| lucasRep_sum_lucas l.property

/-- Applying `lucasEquiv` evaluates to `lucasRep`. -/
@[simp]
theorem lucasEquiv_apply (n : ℕ) :
    lucasEquiv n = ⟨lucasRep n, isLucasRep_lucasRep n⟩ := by
  unfold lucasEquiv; rfl

/-- Underlying list of `lucasEquiv n` is `lucasRep n`. -/
theorem coe_lucasEquiv_apply (n : ℕ) : (lucasEquiv n : List ℕ) = lucasRep n := by
  rw [lucasEquiv_apply]

/-- Applying `lucasEquiv.symm` evaluates to the Lucas sum of the underlying list. -/
@[simp]
theorem lucasEquiv_symm_apply (l : {l : List ℕ // IsLucasRep l}) :
    lucasEquiv.symm l = (l.val.map lucas).sum := by
  unfold lucasEquiv; rfl

/-! ### Zeckendorf and Lucas digit indicators and digit sums -/

private theorem isChain_reverse_filter_range {N : ℕ} {c : ℕ → ℕ}
    (hgap : ∀ i, c i + c (i + 1) ≤ 1) :
    (((List.range N).filter (fun i ↦ c i == 1)).reverse).IsChain (fun a b ↦ b + 2 ≤ a) := by
  rw [List.isChain_iff_pairwise]
  have hlt : ((List.range N).filter (fun i ↦ c i == 1)).Pairwise (· < ·) :=
    List.pairwise_lt_range.filter _
  have hgt : (((List.range N).filter (fun i ↦ c i == 1)).reverse).Pairwise (· > ·) :=
    List.pairwise_reverse.mpr hlt
  refine hgt.imp_of_mem fun {a b} ha hb hab ↦ ?_
  simp only [List.mem_reverse, List.mem_filter, List.mem_range, beq_iff_eq] at ha hb
  have hne : a ≠ b + 1 := by
    rintro rfl
    have h := hgap b
    omega
  omega

private theorem sum_map_reverse_filter_range {N : ℕ} {c f : ℕ → ℕ}
    (h01 : ∀ i < N, c i = 0 ∨ c i = 1) :
    ((((List.range N).filter (fun i ↦ c i == 1)).reverse.map f).sum) =
      ∑ i ∈ Finset.range N, c i * f i := by
  set l := ((List.range N).filter (fun i ↦ c i == 1)).reverse
  have hnodup : l.Nodup := List.nodup_reverse.mpr (List.nodup_range.filter _)
  have htoFinset : l.toFinset = (Finset.range N).filter (fun i ↦ c i = 1) := by
    ext i
    simp [l, List.mem_toFinset]
  rw [← List.sum_toFinset f hnodup, htoFinset, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rcases h01 i (Finset.mem_range.mp hi) with hc | hc <;> simp [hc]

private theorem sum_range_indicator_mul {l : List ℕ} {N : ℕ} (hl : l.Nodup)
    (hlt : ∀ i ∈ l, i < N) (f : ℕ → ℕ) :
    ∑ i ∈ Finset.range N, (if i ∈ l then 1 else 0) * f i = (l.map f).sum := by
  have hfilter : (Finset.range N).filter (fun i ↦ i ∈ l) = l.toFinset := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset]
    exact ⟨fun h ↦ h.2, fun hi ↦ ⟨hlt i hi, hi⟩⟩
  calc
    ∑ i ∈ Finset.range N, (if i ∈ l then 1 else 0) * f i
      = ∑ i ∈ Finset.range N, (if i ∈ l then f i else 0) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs <;> simp
    _ = ∑ i ∈ (Finset.range N).filter (fun i ↦ i ∈ l), f i := by rw [Finset.sum_filter]
    _ = ∑ i ∈ l.toFinset, f i := by rw [hfilter]
    _ = (l.map f).sum := List.sum_toFinset f hl

/-- The `i`-th Zeckendorf digit of `n`, equal to `1` if `i ∈ n.zeckendorf` and `0` otherwise. -/
def zeckendorfDigit (n i : ℕ) : ℕ := if i ∈ n.zeckendorf then 1 else 0

/-- Definitional equation for `PaperLib.Nat.zeckendorfDigit`. -/
theorem zeckendorfDigit_def (n i : ℕ) :
    zeckendorfDigit n i = if i ∈ n.zeckendorf then 1 else 0 := by
  unfold zeckendorfDigit; rfl

/-- All Zeckendorf digits of `0` vanish. -/
@[simp, grind =]
theorem zeckendorfDigit_zero (i : ℕ) : zeckendorfDigit 0 i = 0 := by simp [zeckendorfDigit_def]

/-- `zeckendorfDigit n i = 1` if and only if `i ∈ n.zeckendorf`. -/
@[simp, grind =]
theorem zeckendorfDigit_eq_one_iff {n i : ℕ} :
    zeckendorfDigit n i = 1 ↔ i ∈ n.zeckendorf := by simp [zeckendorfDigit_def]

/-- `zeckendorfDigit n i = 0` if and only if `i ∉ n.zeckendorf`. -/
@[simp, grind =]
theorem zeckendorfDigit_eq_zero_iff {n i : ℕ} :
    zeckendorfDigit n i = 0 ↔ i ∉ n.zeckendorf := by simp [zeckendorfDigit_def]

/-- Every Zeckendorf digit is either `0` or `1`. -/
theorem zeckendorfDigit_eq_zero_or_one (n i : ℕ) :
    zeckendorfDigit n i = 0 ∨ zeckendorfDigit n i = 1 := by
  rw [zeckendorfDigit_def]; split_ifs <;> simp

/-- Every Zeckendorf digit is strictly less than `2`. -/
theorem zeckendorfDigit_lt_two (n i : ℕ) : zeckendorfDigit n i < 2 := by
  rcases zeckendorfDigit_eq_zero_or_one n i with h | h <;> omega

/-- Zeckendorf digits at indices `i < 2` vanish identically. -/
theorem zeckendorfDigit_eq_zero_of_lt_two {n i : ℕ} (hi : i < 2) : zeckendorfDigit n i = 0 := by
  rw [zeckendorfDigit_eq_zero_iff]
  exact fun hm ↦ by have h2 := (isZeckendorfRep_zeckendorf n).two_le_of_mem hm; omega

/-- Adjacent Zeckendorf digits cannot both equal `1`. -/
theorem zeckendorfDigit_add_add_one_le_one (n i : ℕ) :
    zeckendorfDigit n i + zeckendorfDigit n (i + 1) ≤ 1 := by
  by_contra hgt
  have hlt1 := zeckendorfDigit_lt_two n i; have hlt2 := zeckendorfDigit_lt_two n (i + 1)
  have h1 : zeckendorfDigit n i = 1 := by omega
  have h2 : zeckendorfDigit n (i + 1) = 1 := by omega
  rw [zeckendorfDigit_eq_one_iff] at h1 h2
  have hrel := pairwise_rel_or_symm (isZeckendorfRep_zeckendorf n).pairwise_add_two_le
    h1 h2 (by omega)
  omega

/-- If `n < fib i`, then the `i`-th Zeckendorf digit of `n` is `0`. -/
theorem zeckendorfDigit_eq_zero_of_lt_fib {n i : ℕ} (h : n < fib i) : zeckendorfDigit n i = 0 := by
  rw [zeckendorfDigit_eq_zero_iff]
  intro hmem
  have hle : fib i ≤ (n.zeckendorf.map fib).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem hmem)
  rw [sum_zeckendorf_fib] at hle; omega

private theorem mem_zeckendorf_lt_add_two {n i : ℕ} (hi : i ∈ n.zeckendorf) : i < n + 2 := by
  have hle : fib i ≤ (n.zeckendorf.map fib).sum := List.le_sum_of_mem (List.mem_map_of_mem hi)
  rw [sum_zeckendorf_fib] at hle
  have hfib := le_fib_add_one i; omega

/-- Zeckendorf reconstruction from `zeckendorfDigit` over any `Finset.range N` with `n + 2 ≤ N`. -/
theorem sum_zeckendorfDigit_mul_fib_of_le {n N : ℕ} (hN : n + 2 ≤ N) :
    ∑ i ∈ Finset.range N, zeckendorfDigit n i * fib i = n := by
  have h := sum_range_indicator_mul (isZeckendorfRep_zeckendorf n).nodup
    (fun i hi ↦ (mem_zeckendorf_lt_add_two hi).trans_le hN) fib
  simpa [zeckendorfDigit_def, sum_zeckendorf_fib] using h

/-- Zeckendorf reconstruction from `zeckendorfDigit` over `Finset.range N` whenever `n < fib N`. -/
theorem sum_zeckendorfDigit_mul_fib_of_lt_fib {n N : ℕ} (hN : n < fib N) :
    ∑ i ∈ Finset.range N, zeckendorfDigit n i * fib i = n := by
  have hlt : ∀ i ∈ n.zeckendorf, i < N := by
    intro i hi
    have hi2 : 2 ≤ i := (isZeckendorfRep_zeckendorf n).two_le_of_mem hi
    have hle : fib i ≤ (n.zeckendorf.map fib).sum := List.le_sum_of_mem (List.mem_map_of_mem hi)
    rw [sum_zeckendorf_fib] at hle
    exact (fib_lt_fib hi2).mp (hle.trans_lt hN)
  have h := sum_range_indicator_mul (isZeckendorfRep_zeckendorf n).nodup hlt fib
  simpa [zeckendorfDigit_def, sum_zeckendorf_fib] using h

/-- Canonical Zeckendorf sum reconstruction over `Finset.range (n + 2)`. -/
@[simp]
theorem sum_zeckendorfDigit_mul_fib (n : ℕ) :
    ∑ i ∈ Finset.range (n + 2), zeckendorfDigit n i * fib i = n :=
  sum_zeckendorfDigit_mul_fib_of_le le_rfl

private theorem zeckendorf_eq_reverse_filter_range {n N : ℕ} {c : ℕ → ℕ}
    (h01 : ∀ i < N, c i = 0 ∨ c i = 1)
    (hlt2 : ∀ i < 2, i < N → c i = 0)
    (hgap : ∀ i, c i + c (i + 1) ≤ 1)
    (hsum : ∑ i ∈ Finset.range N, c i * fib i = n) :
    n.zeckendorf = ((List.range N).filter (fun i ↦ c i == 1)).reverse := by
  set l := ((List.range N).filter (fun i ↦ c i == 1)).reverse
  have hl_rep : l.IsZeckendorfRep := by
    rw [List.IsZeckendorfRep, List.isChain_iff_pairwise, List.pairwise_append]
    refine ⟨List.isChain_iff_pairwise.mp (isChain_reverse_filter_range hgap),
      List.pairwise_singleton _ _, fun a ha _ h0 ↦ ?_⟩
    simp only [List.mem_singleton] at h0
    subst h0
    simp only [l, List.mem_reverse, List.mem_filter, List.mem_range, beq_iff_eq] at ha
    have hge2 : 2 ≤ a := by
      by_contra hlt
      exact absurd (hlt2 a (by omega) ha.1) (by omega)
    omega
  have hl_sum : (l.map fib).sum = n := by
    rw [sum_map_reverse_filter_range h01, hsum]
  rw [← hl_sum]
  exact zeckendorf_sum_fib hl_rep

/-- Sequence-uniqueness on `[0, N)` for Zeckendorf digit sequences. -/
theorem zeckendorfDigit_eq_of_sum_range {n N : ℕ} {c : ℕ → ℕ}
    (h01 : ∀ i < N, c i = 0 ∨ c i = 1)
    (hlt2 : ∀ i < 2, i < N → c i = 0)
    (hgap : ∀ i, c i + c (i + 1) ≤ 1)
    (hsum : ∑ i ∈ Finset.range N, c i * fib i = n) :
    ∀ i < N, c i = zeckendorfDigit n i := by
  have hzeck := zeckendorf_eq_reverse_filter_range h01 hlt2 hgap hsum
  intro i hiN
  rw [zeckendorfDigit_def, hzeck]
  rcases h01 i hiN with hc | hc <;> simp [hiN, hc]

/-- **Sequence-uniqueness for Zeckendorf decompositions:** any finitely supported `{0, 1}`-sequence
vanishing below `2` with no adjacent `1`s whose `fib`-weighted sum equals `n` coincides with
`zeckendorfDigit n`. -/
theorem zeckendorfDigit_unique {n N : ℕ} {c : ℕ → ℕ}
    (h01 : ∀ i, c i = 0 ∨ c i = 1)
    (hlt2 : ∀ i < 2, c i = 0)
    (hgap : ∀ i, c i + c (i + 1) ≤ 1)
    (hsupp : ∀ i, N ≤ i → c i = 0)
    (hsum : ∑ i ∈ Finset.range N, c i * fib i = n) :
    c = zeckendorfDigit n := by
  funext i
  have hzeck := zeckendorf_eq_reverse_filter_range (fun j _ ↦ h01 j) (fun j hj _ ↦ hlt2 j hj)
    hgap hsum
  rcases Nat.lt_or_ge i N with hi | hi
  · rw [zeckendorfDigit_def, hzeck]
    rcases h01 i with hc | hc <;> simp [hi, hc]
  · rw [hsupp i hi, eq_comm, zeckendorfDigit_eq_zero_iff, hzeck]
    simp only [List.mem_reverse, List.mem_filter, List.mem_range, beq_iff_eq]
    omega

/-- Recovery of Zeckendorf digits from any explicit valid Zeckendorf representation `l`. -/
theorem zeckendorfDigit_sum_fib_of_isZeckendorfRep {l : List ℕ} (hl : l.IsZeckendorfRep)
    (i : ℕ) : zeckendorfDigit (l.map fib).sum i = if i ∈ l then 1 else 0 := by
  rw [zeckendorfDigit_def, zeckendorf_sum_fib hl]

/-- The Zeckendorf digit-sum function `s_Z(n) = (n.zeckendorf).length`. -/
def zeckendorfDigitSum (n : ℕ) : ℕ := n.zeckendorf.length

/-- Definitional equation for `PaperLib.Nat.zeckendorfDigitSum`. -/
theorem zeckendorfDigitSum_def (n : ℕ) : zeckendorfDigitSum n = n.zeckendorf.length := by
  unfold zeckendorfDigitSum; rfl

/-- `zeckendorfDigitSum 0 = 0`. -/
@[simp, grind =]
theorem zeckendorfDigitSum_zero : zeckendorfDigitSum 0 = 0 := by simp [zeckendorfDigitSum_def]

/-- `zeckendorfDigitSum n` is positive if and only if `0 < n`. -/
@[simp]
theorem zeckendorfDigitSum_pos_iff {n : ℕ} : 0 < zeckendorfDigitSum n ↔ 0 < n := by
  rw [zeckendorfDigitSum_def]
  rcases Nat.eq_zero_or_pos n with rfl | hn <;> simp [*]

/-- Formula expressing `zeckendorfDigitSum n` as a finite sum of digits over `Finset.range N` for
any `n + 2 ≤ N`. -/
theorem zeckendorfDigitSum_eq_sum_of_le {n N : ℕ} (hN : n + 2 ≤ N) :
    zeckendorfDigitSum n = ∑ i ∈ Finset.range N, zeckendorfDigit n i := by
  have h := sum_range_indicator_mul (isZeckendorfRep_zeckendorf n).nodup
    (fun i hi ↦ (mem_zeckendorf_lt_add_two hi).trans_le hN) (fun _ ↦ 1)
  simpa [zeckendorfDigitSum_def, zeckendorfDigit_def] using h.symm

/-- Canonical finite-sum representation of `zeckendorfDigitSum n`. -/
theorem zeckendorfDigitSum_eq_sum (n : ℕ) :
    zeckendorfDigitSum n = ∑ i ∈ Finset.range (n + 2), zeckendorfDigit n i :=
  zeckendorfDigitSum_eq_sum_of_le le_rfl

/-- Additive upper bound `zeckendorfDigitSum n ≤ n`. -/
theorem zeckendorfDigitSum_le_self (n : ℕ) : zeckendorfDigitSum n ≤ n := by
  calc
    zeckendorfDigitSum n = ∑ i ∈ Finset.range (n + 2), zeckendorfDigit n i :=
      zeckendorfDigitSum_eq_sum n
    _ ≤ ∑ i ∈ Finset.range (n + 2), zeckendorfDigit n i * fib i := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rcases Classical.em (i ∈ n.zeckendorf) with hi | hi
      · have hi2 : 2 ≤ i := (isZeckendorfRep_zeckendorf n).two_le_of_mem hi
        have hfib : 1 ≤ fib i := fib_pos.mpr (by omega)
        simpa [zeckendorfDigit_def, hi] using hfib
      · simp [zeckendorfDigit_def, hi]
    _ = n := sum_zeckendorfDigit_mul_fib n

/-- Recovery of `zeckendorfDigitSum` from an explicit valid Zeckendorf representation. -/
theorem zeckendorfDigitSum_sum_fib_of_isZeckendorfRep {l : List ℕ} (hl : l.IsZeckendorfRep) :
    zeckendorfDigitSum (l.map fib).sum = l.length := by
  rw [zeckendorfDigitSum_def, zeckendorf_sum_fib hl]

/-- Every positive-index Fibonacci number has Zeckendorf digit sum `1`. -/
@[simp]
theorem zeckendorfDigitSum_fib {k : ℕ} (hk : 0 < k) : zeckendorfDigitSum (fib k) = 1 := by
  rcases (by omega : k = 1 ∨ 2 ≤ k) with rfl | hk2
  · have h1 : zeckendorf 1 = [2] := by simpa using zeckendorf_fib (k := 2) le_rfl
    rw [zeckendorfDigitSum_def, fib_one, h1]; rfl
  · simp [zeckendorfDigitSum_def, zeckendorf_fib hk2]

/-- The `i`-th Lucas digit of `n`, equal to `1` if `i ∈ lucasRep n` and `0` otherwise. -/
def lucasDigit (n i : ℕ) : ℕ := if i ∈ lucasRep n then 1 else 0

/-- Definitional equation for `PaperLib.Nat.lucasDigit`. -/
theorem lucasDigit_def (n i : ℕ) : lucasDigit n i = if i ∈ lucasRep n then 1 else 0 := by
  unfold lucasDigit; rfl

/-- All Lucas digits of `0` vanish. -/
@[simp, grind =]
theorem lucasDigit_zero (i : ℕ) : lucasDigit 0 i = 0 := by simp [lucasDigit_def]

/-- `lucasDigit n i = 1` if and only if `i ∈ lucasRep n`. -/
@[simp, grind =]
theorem lucasDigit_eq_one_iff {n i : ℕ} :
    lucasDigit n i = 1 ↔ i ∈ lucasRep n := by simp [lucasDigit_def]

/-- `lucasDigit n i = 0` if and only if `i ∉ lucasRep n`. -/
@[simp, grind =]
theorem lucasDigit_eq_zero_iff {n i : ℕ} :
    lucasDigit n i = 0 ↔ i ∉ lucasRep n := by simp [lucasDigit_def]

/-- Every Lucas digit is either `0` or `1`. -/
theorem lucasDigit_eq_zero_or_one (n i : ℕ) : lucasDigit n i = 0 ∨ lucasDigit n i = 1 := by
  rw [lucasDigit_def]; split_ifs <;> simp

/-- Every Lucas digit is strictly less than `2`. -/
theorem lucasDigit_lt_two (n i : ℕ) : lucasDigit n i < 2 := by
  rcases lucasDigit_eq_zero_or_one n i with h | h <;> omega

/-- Adjacent Lucas digits cannot both equal `1`. -/
theorem lucasDigit_add_add_one_le_one (n i : ℕ) :
    lucasDigit n i + lucasDigit n (i + 1) ≤ 1 := by
  by_contra hgt
  have hlt1 := lucasDigit_lt_two n i; have hlt2 := lucasDigit_lt_two n (i + 1)
  have h1 : lucasDigit n i = 1 := by omega
  have h2 : lucasDigit n (i + 1) = 1 := by omega
  rw [lucasDigit_eq_one_iff] at h1 h2
  have hrel := pairwise_rel_or_symm (isLucasRep_lucasRep n).pairwise_add_two_le
    h1 h2 (by omega)
  omega

/-- Lucas digits at indices `0` and `2` cannot both equal `1`. -/
theorem lucasDigit_zero_add_two_le_one (n : ℕ) : lucasDigit n 0 + lucasDigit n 2 ≤ 1 := by
  by_contra hgt
  have hlt0 := lucasDigit_lt_two n 0; have hlt2 := lucasDigit_lt_two n 2
  have h0 : lucasDigit n 0 = 1 := by omega
  have h2 : lucasDigit n 2 = 1 := by omega
  rw [lucasDigit_eq_one_iff] at h0 h2
  exact (isLucasRep_lucasRep n).not_two_and_zero ⟨h2, h0⟩

/-- If `n < lucas i`, then the `i`-th Lucas digit of `n` is `0`. -/
theorem lucasDigit_eq_zero_of_lt_lucas {n i : ℕ} (h : n < lucas i) : lucasDigit n i = 0 := by
  rw [lucasDigit_eq_zero_iff]
  intro hmem
  have hle : lucas i ≤ ((lucasRep n).map lucas).sum := List.le_sum_of_mem (List.mem_map_of_mem hmem)
  rw [sum_lucasRep_lucas] at hle; omega

private theorem mem_lucasRep_lt_succ {n i : ℕ} (hi : i ∈ lucasRep n) : i < n + 1 := by
  have hle : lucas i ≤ ((lucasRep n).map lucas).sum := List.le_sum_of_mem (List.mem_map_of_mem hi)
  rw [sum_lucasRep_lucas] at hle
  have hself := self_le_lucas i; omega

/-- Lucas reconstruction from `lucasDigit` over any `Finset.range N` with `n + 1 ≤ N`. -/
theorem sum_lucasDigit_mul_lucas_of_le {n N : ℕ} (hN : n + 1 ≤ N) :
    ∑ i ∈ Finset.range N, lucasDigit n i * lucas i = n := by
  have h := sum_range_indicator_mul (isLucasRep_lucasRep n).nodup
    (fun i hi ↦ (mem_lucasRep_lt_succ hi).trans_le hN) lucas
  simpa [lucasDigit_def, sum_lucasRep_lucas] using h

/-- Lucas reconstruction from `lucasDigit` over `Finset.range N` when `0 < N` and `n < lucas N`. -/
theorem sum_lucasDigit_mul_lucas_of_lt_lucas {n N : ℕ} (hN_pos : 0 < N) (hN : n < lucas N) :
    ∑ i ∈ Finset.range N, lucasDigit n i * lucas i = n := by
  have hlt : ∀ i ∈ lucasRep n, i < N := by
    intro i hi
    rcases Nat.lt_or_ge N 2 with hN2 | hN2
    · have hN1 : N = 1 := by omega
      subst hN1; rw [lucas_one] at hN
      have hn0 : n = 0 := by omega
      subst hn0; simp at hi
    · have hle : lucas i ≤ ((lucasRep n).map lucas).sum :=
        List.le_sum_of_mem (List.mem_map_of_mem hi)
      rw [sum_lucasRep_lucas] at hle
      have hlt_L : lucas i < lucas N := hle.trans_lt hN
      by_contra hge
      have hmono : lucas N ≤ lucas i :=
        lucas_strictMonoOn.monotoneOn (by simp; omega) (by simp; omega) (by omega)
      omega
  have h := sum_range_indicator_mul (isLucasRep_lucasRep n).nodup hlt lucas
  simpa [lucasDigit_def, sum_lucasRep_lucas] using h

/-- Canonical Lucas sum reconstruction over `Finset.range (n + 1)`. -/
@[simp]
theorem sum_lucasDigit_mul_lucas (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), lucasDigit n i * lucas i = n :=
  sum_lucasDigit_mul_lucas_of_le le_rfl

private theorem lucasRep_eq_reverse_filter_range {n N : ℕ} {c : ℕ → ℕ}
    (h01 : ∀ i < N, c i = 0 ∨ c i = 1)
    (hgap : ∀ i, c i + c (i + 1) ≤ 1)
    (h02 : c 0 + c 2 ≤ 1)
    (hsum : ∑ i ∈ Finset.range N, c i * lucas i = n) :
    lucasRep n = ((List.range N).filter (fun i ↦ c i == 1)).reverse := by
  set l := ((List.range N).filter (fun i ↦ c i == 1)).reverse
  have hl_rep : IsLucasRep l := by
    refine ⟨isChain_reverse_filter_range hgap, ?_⟩
    rintro ⟨h2, h0⟩
    simp only [l, List.mem_reverse, List.mem_filter, List.mem_range, beq_iff_eq] at h2 h0; omega
  have hl_sum : (l.map lucas).sum = n := by rw [sum_map_reverse_filter_range h01, hsum]
  rw [← hl_sum]; exact lucasRep_sum_lucas hl_rep

/-- Sequence-uniqueness on `[0, N)` for Lucas digit sequences. -/
theorem lucasDigit_eq_of_sum_range {n N : ℕ} {c : ℕ → ℕ}
    (h01 : ∀ i < N, c i = 0 ∨ c i = 1)
    (hgap : ∀ i, c i + c (i + 1) ≤ 1)
    (h02 : c 0 + c 2 ≤ 1)
    (hsum : ∑ i ∈ Finset.range N, c i * lucas i = n) :
    ∀ i < N, c i = lucasDigit n i := by
  have hrep := lucasRep_eq_reverse_filter_range h01 hgap h02 hsum
  intro i hiN; rw [lucasDigit_def, hrep]
  rcases h01 i hiN with hc | hc <;> simp [hiN, hc]

/-- **Sequence-indicator uniqueness for Brown's theorem:** any finitely supported
`{0, 1}`-sequence satisfying `c i + c (i + 1) ≤ 1`, `c 0 + c 2 ≤ 1`, and `∑ c i * lucas i = n`
coincides with `lucasDigit n`. -/
theorem lucasDigit_unique {n N : ℕ} {c : ℕ → ℕ}
    (h01 : ∀ i, c i = 0 ∨ c i = 1)
    (hgap : ∀ i, c i + c (i + 1) ≤ 1)
    (h02 : c 0 + c 2 ≤ 1)
    (hsupp : ∀ i, N ≤ i → c i = 0)
    (hsum : ∑ i ∈ Finset.range N, c i * lucas i = n) :
    c = lucasDigit n := by
  funext i
  have hrep := lucasRep_eq_reverse_filter_range (fun j _ ↦ h01 j) hgap h02 hsum
  rcases Nat.lt_or_ge i N with hi | hi
  · rw [lucasDigit_def, hrep]; rcases h01 i with hc | hc <;> simp [hi, hc]
  · rw [hsupp i hi, eq_comm, lucasDigit_eq_zero_iff, hrep]
    simp only [List.mem_reverse, List.mem_filter, List.mem_range, beq_iff_eq]; omega

/-- Recovery of Lucas digits from any explicit valid Lucas representation `l`. -/
theorem lucasDigit_sum_lucas_of_isLucasRep {l : List ℕ} (hl : IsLucasRep l) (i : ℕ) :
    lucasDigit (l.map lucas).sum i = if i ∈ l then 1 else 0 := by
  rw [lucasDigit_def, lucasRep_sum_lucas hl]

/-- The Lucas digit-sum function `s_L(n) = (lucasRep n).length`. -/
def lucasDigitSum (n : ℕ) : ℕ := (lucasRep n).length

/-- Definitional equation for `PaperLib.Nat.lucasDigitSum`. -/
theorem lucasDigitSum_def (n : ℕ) : lucasDigitSum n = (lucasRep n).length := by
  unfold lucasDigitSum; rfl

/-- `lucasDigitSum 0 = 0`. -/
@[simp, grind =]
theorem lucasDigitSum_zero : lucasDigitSum 0 = 0 := by simp [lucasDigitSum_def]

/-- `lucasDigitSum n` is positive if and only if `0 < n`. -/
@[simp]
theorem lucasDigitSum_pos_iff {n : ℕ} : 0 < lucasDigitSum n ↔ 0 < n := by
  rw [lucasDigitSum_def]
  rcases Nat.lt_or_ge n 3 with hn3 | hn3
  · rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl <;> simp
  · simp [lucasRep_of_three_le hn3, show 0 < n by omega]

/-- Formula expressing `lucasDigitSum n` as a finite sum of digits over `Finset.range N` for any
`n + 1 ≤ N`. -/
theorem lucasDigitSum_eq_sum_of_le {n N : ℕ} (hN : n + 1 ≤ N) :
    lucasDigitSum n = ∑ i ∈ Finset.range N, lucasDigit n i := by
  have h := sum_range_indicator_mul (isLucasRep_lucasRep n).nodup
    (fun i hi ↦ (mem_lucasRep_lt_succ hi).trans_le hN) (fun _ ↦ 1)
  simpa [lucasDigitSum_def, lucasDigit_def] using h.symm

/-- Canonical finite-sum representation of `lucasDigitSum n`. -/
theorem lucasDigitSum_eq_sum (n : ℕ) :
    lucasDigitSum n = ∑ i ∈ Finset.range (n + 1), lucasDigit n i :=
  lucasDigitSum_eq_sum_of_le le_rfl

/-- Additive upper bound `lucasDigitSum n ≤ n`. -/
theorem lucasDigitSum_le_self (n : ℕ) : lucasDigitSum n ≤ n := by
  calc
    lucasDigitSum n = ∑ i ∈ Finset.range (n + 1), lucasDigit n i := lucasDigitSum_eq_sum n
    _ ≤ ∑ i ∈ Finset.range (n + 1), lucasDigit n i * lucas i := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hpos : 1 ≤ lucas i := one_le_lucas i
      rcases Classical.em (i ∈ lucasRep n) with hi | hi
      · simpa [lucasDigit_def, hi] using hpos
      · simp [lucasDigit_def, hi]
    _ = n := sum_lucasDigit_mul_lucas n

/-- Recovery of `lucasDigitSum` from an explicit valid Lucas representation. -/
theorem lucasDigitSum_sum_lucas_of_isLucasRep {l : List ℕ} (hl : IsLucasRep l) :
    lucasDigitSum (l.map lucas).sum = l.length := by rw [lucasDigitSum_def, lucasRep_sum_lucas hl]

/-- Every Lucas number has Lucas digit sum `1`. -/
@[simp]
theorem lucasDigitSum_lucas (k : ℕ) : lucasDigitSum (lucas k) = 1 := by simp [lucasDigitSum_def]

/-! ### Concrete benchmarks and non-validity witnesses -/

/-- Benchmark: `lucasRep 3 = [2]`. -/
theorem lucasRep_three : lucasRep 3 = [2] := by simpa [lucas_two] using lucasRep_lucas 2

/-- Benchmark: `lucasRep 4 = [3]`. -/
theorem lucasRep_four : lucasRep 4 = [3] := by simpa [lucas_three] using lucasRep_lucas 3

/-- Benchmark: `lucasRep 5 = [3, 1]` (not `[2, 0]`). -/
theorem lucasRep_five : lucasRep 5 = [3, 1] := by
  have hl : IsLucasRep [3, 1] := by simp [isLucasRep_cons_iff]
  have hsum : (([3, 1] : List ℕ).map lucas).sum = 5 := by simp
  simpa [hsum] using lucasRep_sum_lucas hl

/-- Benchmark: `lucasRep 6 = [3, 0]`. -/
theorem lucasRep_six : lucasRep 6 = [3, 0] := by
  have hl : IsLucasRep [3, 0] := by simp [isLucasRep_cons_iff]
  have hsum : (([3, 0] : List ℕ).map lucas).sum = 6 := by simp
  simpa [hsum] using lucasRep_sum_lucas hl

/-- Negative witness: `[2, 0]` is not a valid Lucas representation despite having gap `2`. -/
theorem not_isLucasRep_two_zero : ¬ IsLucasRep [2, 0] := by simp [isLucasRep_cons_iff]

/-- Negative witness: `[3, 2]` is not a valid Lucas representation since it violates gap `≥ 2`. -/
theorem not_isLucasRep_three_two : ¬ IsLucasRep [3, 2] := by simp [isLucasRep_cons_iff]

/-- Benchmark: `zeckendorfDigitSum 7 = 2` (from `7 = fib 5 + fib 3`). -/
theorem zeckendorfDigitSum_seven : zeckendorfDigitSum 7 = 2 := by
  have hl : ([5, 3] : List ℕ).IsZeckendorfRep := by simp [List.isZeckendorfRep_cons_iff]
  have h7 : (7 : ℕ) = (([5, 3] : List ℕ).map fib).sum := by
    have h5 : fib 5 = 5 := rfl; have h3 : fib 3 = 2 := rfl; simp [h5, h3]
  rw [h7, zeckendorfDigitSum_sum_fib_of_isZeckendorfRep hl]; rfl

/-- Benchmark: `lucasDigitSum 7 = 1` (from `7 = lucas 4`). -/
theorem lucasDigitSum_seven : lucasDigitSum 7 = 1 := by
  simpa [lucas_four] using lucasDigitSum_lucas 4

/-- Benchmark: `lucasDigitSum 5 = 2` (from `lucasRep 5 = [3, 1]`). -/
theorem lucasDigitSum_five : lucasDigitSum 5 = 2 := by
  rw [lucasDigitSum_def, lucasRep_five]; rfl

end PaperLib.Nat
