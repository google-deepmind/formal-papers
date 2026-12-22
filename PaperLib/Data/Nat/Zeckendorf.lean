module

public import Mathlib.Data.Nat.Fib.Zeckendorf

/-!
# Companion Lucas Numbers, Determinant Identities, and Zeckendorf Order

Alongside the Fibonacci sequence `(Nat.fib n)_{n ∈ ℕ}`, the companion Lucas sequence
`(Nat.lucas n)_{n ∈ ℕ}` (`L_0 = 2`, `L_1 = 1`, `L_{n + 2} = L_n + L_{n + 1}`) encodes the trace of
the `n`-th power of the Fibonacci transition matrix, while Zeckendorf's theorem represents every
natural number `n` uniquely as `(n.zeckendorf.map Nat.fib).sum` indexed by a strictly decreasing
list `n.zeckendorf` of non-consecutive integers at least `2`.

This module establishes the linear, index-doubling, norm, and period-`3` greatest-common-divisor
identities linking `Nat.fib` and `Nat.lucas`, proves Cassini's, d'Ocagne's, and Catalan's
determinant identities in `ℤ`, derives the sharp extremal length bound
`2 * (zeckendorf n).length ≤ greatestFib n` attained at `fib (2 * m + 1) - 1`, upgrades
`Nat.zeckendorfEquiv` to the lexicographic order isomorphism `Nat.zeckendorfOrderIso`, and
develops the Carlitz–Knuth Fibonacci successor-shift operator `Nat.fibSuccShift` together with its
strict monotonicity and exact image criterion `m ∈ Set.range fibSuccShift ↔ 2 ∉ m.zeckendorf`.

## Main declarations

* `Nat.lucas`: the companion Lucas sequence `L_0 = 2`, `L_1 = 1`,
  `L_{n + 2} = L_n + L_{n + 1}`, with strict monotonicity on `{n | 1 ≤ n}` (`lucas_strictMonoOn`),
  linear and doubling identities (`two_mul_fib_succ`, `lucas_succ_eq_fib_add_fib_add_two`,
  `lucas_add_two_mul_fib`, `fib_two_mul_eq_fib_mul_lucas`), `ℤ`-valued norm and doubling laws
  (`lucas_sq_sub_five_mul_fib_sq`, `lucas_two_mul_intCast`), and period-`3` greatest-common-divisor
  dichotomy (`gcd_fib_lucas`, `coprime_fib_lucas_iff`).
* `Nat.fib_add_two_mul_fib_sub_sq`, `Nat.fib_add_one_mul_fib_sub_one_sub_sq`,
  `Nat.fib_add_mul_fib_succ_sub`, `Nat.fib_mul_fib_succ_sub`, `Nat.fib_add_sq_sub_fib_add_two_mul`,
  `Nat.fib_sq_sub_fib_add_mul_fib_sub`: Cassini's, d'Ocagne's, and Catalan's identities in `ℤ`.
* `List.IsZeckendorfRep.two_le_of_mem`, `List.IsZeckendorfRep.pairwise_gt`,
  `List.IsZeckendorfRep.nodup`, `Nat.zeckendorf_fib`: structural properties of valid Zeckendorf
  representations and singleton Fibonacci representations.
* `Nat.sum_range_fib_two_mul_add_two`, `Nat.zeckendorf_fib_two_mul_add_one_sub_one`,
  `Nat.two_mul_length_zeckendorf_le_greatestFib`, `Nat.two_mul_length_zeckendorf_fib_odd_sub_one`:
  even-indexed Fibonacci sums and sharp extremal length bounds for `Nat.zeckendorf`.
* `List.IsZeckendorfRep.sum_map_fib_lt_iff_lex`, `Nat.zeckendorf_lex_iff_lt`,
  `Nat.zeckendorf_lt_iff`, `Nat.zeckendorf_le_iff`, `Nat.zeckendorfOrderIso`: lexicographic order
  characterization of Fibonacci sums and bundled order isomorphism
  `ℕ ≃o {l : List ℕ // l.IsZeckendorfRep}`.
* `Nat.fibSuccShift`: Carlitz–Knuth Fibonacci successor shift
  `n ↦ (n.zeckendorf.map fun k ↦ fib (k + 1)).sum`, with Zeckendorf shift law
  `zeckendorf_fibSuccShift`, strict monotonicity `fibSuccShift_strictMono`, inflation bounds
  `le_fibSuccShift` and `lt_fibSuccShift`, and range characterization `mem_range_fibSuccShift_iff`.

## References

* Johan Kok, Susanth C., Sunny Joseph Kalayathankal, *Contemplating on Brush Numbers of
  Mycielski Jaco Graphs, $\mu(J_n(1)), n \in \Bbb N$*, arXiv:1501.01381 (2015) (source licensed
  under CC BY 3.0).
-/

public section

namespace List

private local instance instIsTransGapTwo : IsTrans ℕ fun a b ↦ b + 2 ≤ a :=
  ⟨fun _ _ _ _ _ ↦ by omega⟩

/-- Every entry of a valid Zeckendorf representation is at least `2`. -/
theorem IsZeckendorfRep.two_le_of_mem {l : List ℕ} (hl : l.IsZeckendorfRep) {k : ℕ}
    (hk : k ∈ l) : 2 ≤ k := by
  rw [IsZeckendorfRep, isChain_iff_pairwise, pairwise_append] at hl
  have h0 := hl.2.2 k hk 0 (mem_singleton_self 0)
  omega

/-- Every valid Zeckendorf representation satisfies `b + 2 ≤ a` pairwise, so each entry exceeds
all subsequent entries by at least `2`. -/
theorem IsZeckendorfRep.pairwise_add_two_le {l : List ℕ} (hl : l.IsZeckendorfRep) :
    l.Pairwise (fun a b ↦ b + 2 ≤ a) := by
  rw [IsZeckendorfRep, isChain_iff_pairwise, pairwise_append] at hl
  exact hl.1

/-- Every valid Zeckendorf representation is strictly decreasing (`Pairwise (· > ·)`). -/
theorem IsZeckendorfRep.pairwise_gt {l : List ℕ} (hl : l.IsZeckendorfRep) :
    l.Pairwise (· > ·) :=
  hl.pairwise_add_two_le.imp fun h ↦ by omega

/-- Every valid Zeckendorf representation is duplicate-free. -/
theorem IsZeckendorfRep.nodup {l : List ℕ} (hl : l.IsZeckendorfRep) : l.Nodup :=
  hl.pairwise_gt.nodup

/-- The tail of a nonempty valid Zeckendorf representation is a valid Zeckendorf representation. -/
theorem IsZeckendorfRep.of_cons {a : ℕ} {l : List ℕ} (hl : (a :: l).IsZeckendorfRep) :
    l.IsZeckendorfRep :=
  List.IsChain.tail hl

/-- Characterization of `IsZeckendorfRep (a :: l)`: `2 ≤ a`, `b + 2 ≤ a` for the head of `l` (when
nonempty), and `IsZeckendorfRep l`. -/
theorem isZeckendorfRep_cons_iff {a : ℕ} {l : List ℕ} :
    (a :: l).IsZeckendorfRep ↔
      2 ≤ a ∧ (∀ b ∈ l.head?, b + 2 ≤ a) ∧ l.IsZeckendorfRep := by
  rw [IsZeckendorfRep, cons_append, isChain_cons, ← IsZeckendorfRep]
  cases l with
  | nil => simp
  | cons b t =>
    simp only [cons_append, head?_cons, Option.mem_some_iff, forall_eq']
    refine ⟨fun ⟨hba, hbt⟩ ↦ ⟨by omega, hba, hbt⟩, fun ⟨_, hba, hbt⟩ ↦ ⟨hba, hbt⟩⟩

/-- A singleton list `[k]` is a valid Zeckendorf representation if and only if `2 ≤ k`. -/
@[simp]
theorem isZeckendorfRep_singleton_iff {k : ℕ} :
    IsZeckendorfRep [k] ↔ 2 ≤ k := by
  simp [isZeckendorfRep_cons_iff]

/-- Shifting every entry of a valid Zeckendorf representation upward by `1` yields a valid
Zeckendorf representation. -/
theorem IsZeckendorfRep.map_succ {l : List ℕ} (hl : l.IsZeckendorfRep) :
    (l.map (· + 1)).IsZeckendorfRep := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [isZeckendorfRep_cons_iff] at hl
    rcases hl with ⟨ha, hhead, ht⟩
    rw [map_cons, isZeckendorfRep_cons_iff]
    refine ⟨by omega, ?_, ih ht⟩
    cases t with
    | nil => simp
    | cons b t' =>
      simp only [map_cons, head?_cons, Option.mem_some_iff, forall_eq'] at hhead ⊢
      omega

/-- **Lexicographic order characterization of Fibonacci sums.** For any valid Zeckendorf
representations `l₁` and `l₂`, `(l₁.map Nat.fib).sum < (l₂.map Nat.fib).sum` holds if and only if
`l₁` precedes `l₂` in the strict lexicographic order `List.Lex (· < ·)`. -/
theorem IsZeckendorfRep.sum_map_fib_lt_iff_lex {l₁ l₂ : List ℕ}
    (hl₁ : l₁.IsZeckendorfRep) (hl₂ : l₂.IsZeckendorfRep) :
    (l₁.map Nat.fib).sum < (l₂.map Nat.fib).sum ↔ List.Lex (· < ·) l₁ l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil =>
      simp only [map_nil, sum_nil, lt_self_iff_false, false_iff]
      intro h
      cases h
    | cons b t₂ =>
      have hb : 2 ≤ b := hl₂.two_le_of_mem mem_cons_self
      have hfb : 0 < Nat.fib b := Nat.fib_pos.mpr (by omega)
      simp only [map_nil, sum_nil, map_cons, sum_cons]
      exact ⟨fun _ ↦ Lex.nil, fun _ ↦ by omega⟩
  | cons a t₁ ih =>
    cases l₂ with
    | nil =>
      simp only [map_nil, sum_nil, not_lt_zero, false_iff]
      intro h
      cases h
    | cons b t₂ =>
      have ht₁ : t₁.IsZeckendorfRep := hl₁.of_cons
      have ht₂ : t₂.IsZeckendorfRep := hl₂.of_cons
      rcases lt_trichotomy a b with hab | rfl | hba
      · have hsum_lt : ((a :: t₁).map Nat.fib).sum < Nat.fib (a + 1) := by
          refine hl₁.sum_fib_lt ?_
          simp
        have hfib_le : Nat.fib (a + 1) ≤ Nat.fib b := Nat.fib_mono hab
        have hb_le : Nat.fib b ≤ ((b :: t₂).map Nat.fib).sum := by
          simp
        exact ⟨fun _ ↦ Lex.rel hab, fun _ ↦ lt_of_lt_of_le hsum_lt (hfib_le.trans hb_le)⟩
      · simp only [map_cons, sum_cons, Nat.add_lt_add_iff_left, lex_cons_iff]
        exact ih ht₁ ht₂
      · have hsum_lt : ((b :: t₂).map Nat.fib).sum < Nat.fib (b + 1) := by
          refine hl₂.sum_fib_lt ?_
          simp
        have hfib_le : Nat.fib (b + 1) ≤ Nat.fib a := Nat.fib_mono hba
        have ha_le : Nat.fib a ≤ ((a :: t₁).map Nat.fib).sum := by
          simp
        have hnot_sum : ¬ ((a :: t₁).map Nat.fib).sum < ((b :: t₂).map Nat.fib).sum :=
          not_lt.mpr (le_of_lt (lt_of_lt_of_le hsum_lt (hfib_le.trans ha_le)))
        have hnot_lex : ¬ List.Lex (· < ·) (a :: t₁) (b :: t₂) := by
          intro hlex
          cases hlex with
          | rel h => omega
          | cons _ => omega
        exact ⟨fun h ↦ (hnot_sum h).elim, fun h ↦ (hnot_lex h).elim⟩

/-- Strict list inequality characterization of Fibonacci sums on valid Zeckendorf
representations. -/
theorem IsZeckendorfRep.sum_map_fib_lt_iff {l₁ l₂ : List ℕ}
    (hl₁ : l₁.IsZeckendorfRep) (hl₂ : l₂.IsZeckendorfRep) :
    (l₁.map Nat.fib).sum < (l₂.map Nat.fib).sum ↔ l₁ < l₂ :=
  hl₁.sum_map_fib_lt_iff_lex hl₂

/-- Non-strict list inequality characterization of Fibonacci sums on valid Zeckendorf
representations. -/
theorem IsZeckendorfRep.sum_map_fib_le_iff {l₁ l₂ : List ℕ}
    (hl₁ : l₁.IsZeckendorfRep) (hl₂ : l₂.IsZeckendorfRep) :
    (l₁.map Nat.fib).sum ≤ (l₂.map Nat.fib).sum ↔ l₁ ≤ l₂ := by
  rw [← not_lt, hl₂.sum_map_fib_lt_iff hl₁, not_lt]

end List

namespace Nat

/-! ### Companion Lucas numbers and Fibonacci–Lucas identities -/

/-- The companion Lucas sequence `(L_n)_{n ∈ ℕ}`, defined by `lucas 0 = 2`, `lucas 1 = 1`, and
`lucas (n + 2) = lucas n + lucas (n + 1)` via iterated state transition on `ℕ × ℕ`. -/
def lucas (n : ℕ) : ℕ :=
  ((fun p : ℕ × ℕ ↦ (p.snd, p.fst + p.snd))^[n] (2, 1)).fst

/-- Explicit recursive characterization of `Nat.lucas`. -/
theorem lucas_def (n : ℕ) :
    lucas n = match n with
      | 0 => 2
      | 1 => 1
      | n + 2 => lucas n + lucas (n + 1) := by
  cases n with
  | zero => rfl
  | succ m =>
    cases m with
    | zero => rfl
    | succ k => simp [lucas, Function.iterate_succ_apply']

/-- Base value `lucas 0 = 2`. -/
@[simp, grind =]
theorem lucas_zero : lucas 0 = 2 := by
  rfl

/-- Base value `lucas 1 = 1`. -/
@[simp, grind =]
theorem lucas_one : lucas 1 = 1 := by
  rfl

/-- Value `lucas 2 = 3`. -/
@[grind =]
theorem lucas_two : lucas 2 = 3 := by
  rfl

/-- Second-order recurrence `lucas (n + 2) = lucas n + lucas (n + 1)`. -/
@[simp, grind =]
theorem lucas_add_two (n : ℕ) : lucas (n + 2) = lucas n + lucas (n + 1) := by
  simp [lucas, Function.iterate_succ_apply']

/-- Every Lucas number is at least `1`. -/
theorem one_le_lucas (n : ℕ) : 1 ≤ lucas n := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n ih0 ih1 =>
    rw [lucas_add_two]
    omega

/-- Every Lucas number is strictly positive. -/
theorem lucas_pos (n : ℕ) : 0 < lucas n :=
  one_le_lucas n

/-- For `1 ≤ n`, the Lucas sequence strictly increases from `n` to `n + 1`. -/
theorem lucas_lt_lucas_succ {n : ℕ} (hn : 1 ≤ n) : lucas n < lucas (n + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hk := one_le_lucas k
  rw [show k + 1 + 1 = k + 2 from rfl, lucas_add_two]
  omega

/-- `lucas (n + 1)` is strictly monotone in `n`. -/
theorem lucas_add_one_strictMono : StrictMono fun n ↦ lucas (n + 1) :=
  strictMono_nat_of_lt_succ fun n ↦ lucas_lt_lucas_succ (Nat.le_add_left 1 n)

/-- The Lucas sequence is strictly increasing on `{n : ℕ | 1 ≤ n}`. -/
theorem lucas_strictMonoOn : StrictMonoOn lucas (Set.Ici 1) := by
  intro m hm n hn hmn
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact lucas_add_one_strictMono (by omega)

/-- Linear identity `2 * fib (n + 1) = fib n + lucas n` in `ℕ`. -/
theorem two_mul_fib_succ (n : ℕ) : 2 * fib (n + 1) = fib n + lucas n := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n ih0 ih1 =>
    have h2 : fib (n + 3) = fib (n + 1) + fib (n + 2) := fib_add_two
    have h1 : fib (n + 2) = fib n + fib (n + 1) := fib_add_two
    have hL : lucas (n + 2) = lucas n + lucas (n + 1) := lucas_add_two n
    change 2 * fib (n + 3) = fib (n + 2) + lucas (n + 2)
    change 2 * fib (n + 2) = fib (n + 1) + lucas (n + 1) at ih1
    omega

/-- Linear identity `lucas (n + 1) = fib n + fib (n + 2)` in `ℕ`. -/
theorem lucas_succ_eq_fib_add_fib_add_two (n : ℕ) :
    lucas (n + 1) = fib n + fib (n + 2) := by
  have h1 : 2 * fib (n + 2) = fib (n + 1) + lucas (n + 1) := two_mul_fib_succ (n + 1)
  have h2 : fib (n + 2) = fib n + fib (n + 1) := fib_add_two
  omega

/-- Linear identity `lucas n + 2 * fib n = fib (n + 3)` in `ℕ`. -/
theorem lucas_add_two_mul_fib (n : ℕ) : lucas n + 2 * fib n = fib (n + 3) := by
  have h1 := two_mul_fib_succ n
  rw [fib_add_two, fib_add_two]
  omega

/-- Fibonacci index-doubling identity `fib (2 * n) = fib n * lucas n` in `ℕ`. -/
theorem fib_two_mul_eq_fib_mul_lucas (n : ℕ) : fib (2 * n) = fib n * lucas n := by
  rw [fib_two_mul, two_mul_fib_succ, Nat.add_sub_cancel_left]

/-- **d'Ocagne's identity** in `ℤ`:
`fib (d + n) * fib (n + 1) - fib (d + n + 1) * fib n = (-1) ^ n * fib d`. -/
theorem fib_add_mul_fib_succ_sub (d n : ℕ) :
    (fib (d + n) : ℤ) * fib (n + 1) - (fib (d + n + 1) : ℤ) * fib n =
      (-1 : ℤ) ^ n * fib d := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn2 : (fib (n + 2) : ℤ) = fib n + fib (n + 1) := by
      exact_mod_cast fib_add_two (n := n)
    have hdn2 : (fib (d + n + 2) : ℤ) = fib (d + n) + fib (d + n + 1) := by
      exact_mod_cast fib_add_two (n := d + n)
    calc
      (fib (d + (n + 1)) : ℤ) * fib (n + 1 + 1) - (fib (d + (n + 1) + 1) : ℤ) * fib (n + 1)
        = (fib (d + n + 1) : ℤ) * ((fib n : ℤ) + fib (n + 1)) -
            ((fib (d + n) : ℤ) + fib (d + n + 1)) * fib (n + 1) := by
          rw [show d + (n + 1) = d + n + 1 by omega, show n + 1 + 1 = n + 2 from rfl,
            show d + n + 1 + 1 = d + n + 2 from rfl, hn2, hdn2]
      _ = -((fib (d + n) : ℤ) * fib (n + 1) - (fib (d + n + 1) : ℤ) * fib n) := by ring
      _ = (-1 : ℤ) ^ (n + 1) * fib d := by
        rw [ih, pow_succ]
        ring

/-- **d'Ocagne's identity (subtraction form)** in `ℤ`: for `n ≤ m`,
`fib m * fib (n + 1) - fib (m + 1) * fib n = (-1) ^ n * fib (m - n)`. -/
theorem fib_mul_fib_succ_sub {m n : ℕ} (hnm : n ≤ m) :
    (fib m : ℤ) * fib (n + 1) - (fib (m + 1) : ℤ) * fib n = (-1 : ℤ) ^ n * fib (m - n) := by
  have h := fib_add_mul_fib_succ_sub (m - n) n
  rwa [Nat.sub_add_cancel hnm] at h

/-- **Cassini's identity** in `ℤ`: `fib (n + 2) * fib n - fib (n + 1) ^ 2 = (-1) ^ (n + 1)`. -/
theorem fib_add_two_mul_fib_sub_sq (n : ℕ) :
    (fib (n + 2) : ℤ) * fib n - (fib (n + 1) : ℤ) ^ 2 = (-1 : ℤ) ^ (n + 1) := by
  have h := congrArg (- ·) (fib_add_mul_fib_succ_sub 1 n)
  simpa [Nat.one_add, sq, pow_succ] using h

/-- **Cassini's identity (centered form)** in `ℤ`: for `1 ≤ n`,
`fib (n + 1) * fib (n - 1) - fib n ^ 2 = (-1) ^ n`. -/
theorem fib_add_one_mul_fib_sub_one_sub_sq {n : ℕ} (hn : 1 ≤ n) :
    (fib (n + 1) : ℤ) * fib (n - 1) - (fib n : ℤ) ^ 2 = (-1 : ℤ) ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa using fib_add_two_mul_fib_sub_sq k

/-- Norm identity `lucas n ^ 2 - 5 * fib n ^ 2 = 4 * (-1) ^ n` in `ℤ`. -/
theorem lucas_sq_sub_five_mul_fib_sq (n : ℕ) :
    (lucas n : ℤ) ^ 2 - 5 * (fib n : ℤ) ^ 2 = 4 * (-1 : ℤ) ^ n := by
  have hlin : (lucas n : ℤ) = 2 * (fib (n + 1) : ℤ) - (fib n : ℤ) := by
    have h := congrArg (Nat.cast (R := ℤ)) (two_mul_fib_succ n)
    push_cast at h
    omega
  have hfib : (fib (n + 2) : ℤ) = fib n + fib (n + 1) := by
    exact_mod_cast fib_add_two (n := n)
  have hcass := fib_add_two_mul_fib_sub_sq n
  calc
    (lucas n : ℤ) ^ 2 - 5 * (fib n : ℤ) ^ 2
      = (2 * (fib (n + 1) : ℤ) - fib n) ^ 2 - 5 * (fib n : ℤ) ^ 2 := by rw [hlin]
    _ = -4 * (((fib n : ℤ) + fib (n + 1)) * fib n - (fib (n + 1) : ℤ) ^ 2) := by ring
    _ = -4 * ((fib (n + 2) : ℤ) * fib n - (fib (n + 1) : ℤ) ^ 2) := by rw [← hfib]
    _ = 4 * (-1 : ℤ) ^ n := by
      rw [hcass, pow_succ]
      ring

/-- Lucas index-doubling identity `lucas (2 * n) = lucas n ^ 2 - 2 * (-1) ^ n` in `ℤ`. -/
theorem lucas_two_mul_intCast (n : ℕ) :
    (lucas (2 * n) : ℤ) = (lucas n : ℤ) ^ 2 - 2 * (-1 : ℤ) ^ n := by
  have h2n1 : 2 * (fib (2 * n + 1) : ℤ) = fib (2 * n) + lucas (2 * n) := by
    exact_mod_cast two_mul_fib_succ (2 * n)
  have hf2n1 : (fib (2 * n + 1) : ℤ) = (fib (n + 1) : ℤ) ^ 2 + (fib n : ℤ) ^ 2 := by
    exact_mod_cast fib_two_mul_add_one n
  have hf2n : (fib (2 * n) : ℤ) = (fib n : ℤ) * lucas n := by
    exact_mod_cast fib_two_mul_eq_fib_mul_lucas n
  have hlin : (lucas n : ℤ) = 2 * (fib (n + 1) : ℤ) - (fib n : ℤ) := by
    have h := congrArg (Nat.cast (R := ℤ)) (two_mul_fib_succ n)
    push_cast at h
    omega
  have hfib : (fib (n + 2) : ℤ) = fib n + fib (n + 1) := by
    exact_mod_cast fib_add_two (n := n)
  have hcass := fib_add_two_mul_fib_sub_sq n
  calc
    (lucas (2 * n) : ℤ)
      = 2 * (fib (2 * n + 1) : ℤ) - fib (2 * n) := by omega
    _ = 2 * ((fib (n + 1) : ℤ) ^ 2 + (fib n : ℤ) ^ 2) -
          (fib n : ℤ) * (2 * (fib (n + 1) : ℤ) - fib n) := by
        rw [hf2n1, hf2n, hlin]
    _ = (2 * (fib (n + 1) : ℤ) - fib n) ^ 2 +
          2 * (((fib n : ℤ) + fib (n + 1)) * fib n - (fib (n + 1) : ℤ) ^ 2) := by ring
    _ = (lucas n : ℤ) ^ 2 + 2 * ((fib (n + 2) : ℤ) * fib n - (fib (n + 1) : ℤ) ^ 2) := by
        rw [← hlin, ← hfib]
    _ = (lucas n : ℤ) ^ 2 - 2 * (-1 : ℤ) ^ n := by
        rw [hcass, pow_succ]
        ring

private theorem two_dvd_fib_iff (n : ℕ) : 2 ∣ fib n ↔ 3 ∣ n := by
  rw [← Nat.gcd_eq_left_iff_dvd, ← Nat.gcd_eq_left_iff_dvd]
  change Nat.gcd (fib 3) (fib n) = 2 ↔ Nat.gcd 3 n = 3
  rw [← Nat.fib_gcd]
  refine ⟨fun h ↦ le_antisymm (Nat.gcd_le_left n (by decide)) ?_, fun h ↦ by rw [h]; rfl⟩
  by_contra hlt
  have : fib (Nat.gcd 3 n) ≤ fib 2 := fib_mono (by omega)
  rw [fib_two] at this
  omega

private theorem two_dvd_lucas_iff (n : ℕ) : 2 ∣ lucas n ↔ 3 ∣ n := by
  have h := two_mul_fib_succ n
  rw [← two_dvd_fib_iff]
  omega

/-- Period-`3` greatest-common-divisor law: `gcd (fib n) (lucas n)` equals `2` if `3 ∣ n` and
`1` otherwise. -/
theorem gcd_fib_lucas (n : ℕ) : Nat.gcd (fib n) (lucas n) = if 3 ∣ n then 2 else 1 := by
  set g := Nat.gcd (fib n) (lucas n)
  have hgF : (g : ℤ) ∣ (fib n : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
  have hgL : (g : ℤ) ∣ (lucas n : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
  have hgsqF : ((g ^ 2 : ℕ) : ℤ) ∣ 5 * (fib n : ℤ) ^ 2 := by
    push_cast
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hgF 2) 5
  have hgsqL : ((g ^ 2 : ℕ) : ℤ) ∣ (lucas n : ℤ) ^ 2 := by
    push_cast
    exact pow_dvd_pow_of_dvd hgL 2
  have hgdvd4z : ((g ^ 2 : ℕ) : ℤ) ∣ 4 * (-1 : ℤ) ^ n := by
    rw [← lucas_sq_sub_five_mul_fib_sq n]
    exact Int.dvd_sub hgsqL hgsqF
  have hgdvd4 : g ^ 2 ∣ 4 :=
    Int.natCast_dvd_natCast.mp ((isUnit_one.neg.pow n).dvd_mul_right.mp hgdvd4z)
  have hgle : g ≤ 2 := by
    by_contra hgt
    have h9 : 3 * 3 ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
    have hle4 : g ^ 2 ≤ 4 := Nat.le_of_dvd (by decide) hgdvd4
    rw [sq] at hle4
    omega
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_right _ (lucas_pos n)
  split_ifs with h3
  · have h2g : 2 ∣ g :=
      Nat.dvd_gcd ((two_dvd_fib_iff n).mpr h3) ((two_dvd_lucas_iff n).mpr h3)
    have h2le : 2 ≤ g := Nat.le_of_dvd hgpos h2g
    omega
  · have hnot2 : ¬ 2 ∣ g := fun h2g ↦
      h3 ((two_dvd_fib_iff n).mp (dvd_trans h2g (Nat.gcd_dvd_left _ _)))
    omega

/-- `fib n` and `lucas n` are coprime if and only if `3` does not divide `n`. -/
theorem coprime_fib_lucas_iff {n : ℕ} : Nat.Coprime (fib n) (lucas n) ↔ ¬ 3 ∣ n := by
  rw [Nat.Coprime, gcd_fib_lucas]
  split_ifs <;> simp_all

/-- **Catalan's identity** in `ℤ`:
`fib (d + r) ^ 2 - fib (d + 2 * r) * fib d = (-1) ^ d * fib r ^ 2`. -/
theorem fib_add_sq_sub_fib_add_two_mul (d r : ℕ) :
    (fib (d + r) : ℤ) ^ 2 - (fib (d + 2 * r) : ℤ) * fib d =
      (-1 : ℤ) ^ d * (fib r : ℤ) ^ 2 := by
  cases d with
  | zero => simp
  | succ k =>
    have h1 : (fib (k + 1 + r) : ℤ) = fib k * fib r + fib (k + 1) * fib (r + 1) := by
      rw [show k + 1 + r = k + r + 1 by omega]
      exact_mod_cast fib_add k r
    have h2 : (fib (k + 1 + 2 * r) : ℤ) = fib (k + r) * fib r + fib (k + r + 1) * fib (r + 1) := by
      rw [show k + 1 + 2 * r = (k + r) + r + 1 by omega]
      exact_mod_cast fib_add (k + r) r
    have hdoc := fib_add_mul_fib_succ_sub r k
    rw [show r + k = k + r by omega] at hdoc
    calc
      (fib (k + 1 + r) : ℤ) ^ 2 - (fib (k + 1 + 2 * r) : ℤ) * fib (k + 1)
        = (fib (k + 1 + r) : ℤ) * ((fib k : ℤ) * fib r + fib (k + 1) * fib (r + 1)) -
            ((fib (k + r) : ℤ) * fib r + fib (k + r + 1) * fib (r + 1)) * fib (k + 1) := by
          rw [sq]
          nth_rw 2 [h1]
          rw [h2]
      _ = -(fib r : ℤ) * ((fib (k + r) : ℤ) * fib (k + 1) - (fib (k + r + 1) : ℤ) * fib k) := by
          rw [show k + 1 + r = k + r + 1 by omega]
          ring
      _ = (-1 : ℤ) ^ (k + 1) * (fib r : ℤ) ^ 2 := by
          rw [hdoc, pow_succ]
          ring

/-- **Catalan's identity (centered form)** in `ℤ`: for `r ≤ n`,
`fib n ^ 2 - fib (n + r) * fib (n - r) = (-1) ^ (n - r) * fib r ^ 2`. -/
theorem fib_sq_sub_fib_add_mul_fib_sub {n r : ℕ} (hrn : r ≤ n) :
    (fib n : ℤ) ^ 2 - (fib (n + r) : ℤ) * fib (n - r) =
      (-1 : ℤ) ^ (n - r) * (fib r : ℤ) ^ 2 := by
  have h := fib_add_sq_sub_fib_add_two_mul (n - r) r
  rwa [Nat.sub_add_cancel hrn, show n - r + 2 * r = n + r by omega] at h

/-! ### Zeckendorf representations, extremal length bounds, and order isomorphism -/

/-- For every `2 ≤ k`, the Zeckendorf representation of `fib k` is the singleton `[k]`. -/
@[simp]
theorem zeckendorf_fib {k : ℕ} (hk : 2 ≤ k) : zeckendorf (fib k) = [k] := by
  have hrep : ([k] : List ℕ).IsZeckendorfRep := List.isZeckendorfRep_singleton_iff.mpr hk
  simpa using zeckendorf_sum_fib hrep

/-- Even-indexed Fibonacci summation formula:
`∑ i ∈ Finset.range m, fib (2 * i + 2) = fib (2 * m + 1) - 1`. -/
theorem sum_range_fib_two_mul_add_two (m : ℕ) :
    ∑ i ∈ Finset.range m, fib (2 * i + 2) = fib (2 * m + 1) - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have hpos : 1 ≤ fib (2 * m + 1) := fib_pos.mpr (by omega)
    have hstep : fib (2 * (m + 1) + 1) = fib (2 * m + 1) + fib (2 * m + 2) := by
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega]
      exact fib_add_two
    omega

private theorem isZeckendorfRep_reverse_map_two_mul_add_two (m : ℕ) :
    (((List.range m).map fun i ↦ 2 * i + 2).reverse).IsZeckendorfRep := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.reverse_append,
      List.reverse_singleton, List.singleton_append, List.isZeckendorfRep_cons_iff]
    refine ⟨by omega, ?_, ih⟩
    cases m with
    | zero => simp
    | succ m' =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.reverse_append,
        List.reverse_singleton, List.singleton_append]
      simp only [List.head?_cons, Option.mem_some_iff, forall_eq']
      omega

/-- The Zeckendorf representation of `fib (2 * m + 1) - 1` is the decreasing list of the first `m`
positive even numbers `[2 * m, 2 * m - 2, ..., 2]`. -/
theorem zeckendorf_fib_two_mul_add_one_sub_one (m : ℕ) :
    zeckendorf (fib (2 * m + 1) - 1) = ((List.range m).map fun i ↦ 2 * i + 2).reverse := by
  have hrep := isZeckendorfRep_reverse_map_two_mul_add_two m
  have hsum : (((((List.range m).map fun i ↦ 2 * i + 2).reverse).map fib).sum) =
      fib (2 * m + 1) - 1 := by
    rw [List.map_reverse, List.sum_reverse, List.map_map, Function.comp_def]
    simpa [Finset.sum, Finset.range, Multiset.range] using sum_range_fib_two_mul_add_two m
  rw [← hsum]
  exact zeckendorf_sum_fib hrep

/-- `zeckendorf (fib (2 * m + 1) - 1)` has length `m`. -/
@[simp]
theorem length_zeckendorf_fib_two_mul_add_one_sub_one (m : ℕ) :
    (zeckendorf (fib (2 * m + 1) - 1)).length = m := by
  rw [zeckendorf_fib_two_mul_add_one_sub_one, List.length_reverse, List.length_map,
    List.length_range]

/-- Greatest Fibonacci index of `fib (2 * m + 1) - 1`:
`greatestFib (fib (2 * m + 1) - 1) = 2 * m`. -/
theorem greatestFib_fib_two_mul_add_one_sub_one (m : ℕ) :
    greatestFib (fib (2 * m + 1) - 1) = 2 * m := by
  cases m with
  | zero => simp
  | succ m =>
    apply le_antisymm
    · rw [← Nat.lt_succ_iff, greatestFib_lt]
      have hpos : 0 < fib (2 * (m + 1) + 1) := fib_pos.mpr (by omega)
      exact Nat.sub_lt hpos zero_lt_one
    · rw [le_greatestFib]
      have hstep : fib (2 * (m + 1) + 1) = fib (2 * m + 1) + fib (2 * (m + 1)) := by
        rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega,
          show 2 * (m + 1) = 2 * m + 2 by omega]
        exact fib_add_two
      have hpos : 1 ≤ fib (2 * m + 1) := fib_pos.mpr (by omega)
      omega

/-- **Sharp Zeckendorf length bound.** For every natural number `n`, twice the number of Fibonacci
summands in `zeckendorf n` is at most `greatestFib n`. -/
theorem two_mul_length_zeckendorf_le_greatestFib (n : ℕ) :
    2 * (zeckendorf n).length ≤ greatestFib n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases eq_zero_or_pos n with rfl | hn
    · simp
    · have h2le : 2 ≤ greatestFib n := le_greatestFib.mpr hn
      have hrlt : n - fib (greatestFib n) < n :=
        Nat.sub_lt hn (fib_pos.mpr (greatestFib_pos.mpr hn))
      have ihr := ih (n - fib (greatestFib n)) hrlt
      have hr_gf : greatestFib (n - fib (greatestFib n)) ≤ greatestFib n - 2 :=
        greatestFib_sub_fib_greatestFib_le_greatestFib hn.ne'
      rw [zeckendorf_of_pos hn, List.length_cons]
      omega

/-- Equality in `two_mul_length_zeckendorf_le_greatestFib` holds at every
`n = fib (2 * m + 1) - 1`. -/
theorem two_mul_length_zeckendorf_fib_odd_sub_one (m : ℕ) :
    2 * (zeckendorf (fib (2 * m + 1) - 1)).length = greatestFib (fib (2 * m + 1) - 1) := by
  rw [length_zeckendorf_fib_two_mul_add_one_sub_one, greatestFib_fib_two_mul_add_one_sub_one]

/-- `zeckendorf m` strictly precedes `zeckendorf n` lexicographically if and only if `m < n`. -/
theorem zeckendorf_lex_iff_lt {m n : ℕ} :
    List.Lex (· < ·) (zeckendorf m) (zeckendorf n) ↔ m < n := by
  have h := (isZeckendorfRep_zeckendorf m).sum_map_fib_lt_iff_lex (isZeckendorfRep_zeckendorf n)
  rw [sum_zeckendorf_fib, sum_zeckendorf_fib] at h
  exact h.symm

/-- Strict order preservation and reflection for `Nat.zeckendorf`. -/
@[simp]
theorem zeckendorf_lt_iff {m n : ℕ} : zeckendorf m < zeckendorf n ↔ m < n :=
  zeckendorf_lex_iff_lt

/-- Non-strict order preservation and reflection for `Nat.zeckendorf`. -/
@[simp]
theorem zeckendorf_le_iff {m n : ℕ} : zeckendorf m ≤ zeckendorf n ↔ m ≤ n := by
  rw [← not_lt, zeckendorf_lt_iff, not_lt]

/-- `Nat.zeckendorf` is strictly monotone from `ℕ` to `List ℕ` under the lexicographic order. -/
theorem zeckendorf_strictMono : StrictMono zeckendorf :=
  fun _ _ h ↦ zeckendorf_lt_iff.mpr h

/-- **Zeckendorf Lexicographic Order Isomorphism.** Sending `n : ℕ` to `zeckendorf n` upgrades
`Nat.zeckendorfEquiv` to an order isomorphism from `(ℕ, ≤)` onto
`{l : List ℕ // l.IsZeckendorfRep}` equipped with the lexicographic linear order. -/
def zeckendorfOrderIso : ℕ ≃o {l : List ℕ // l.IsZeckendorfRep} where
  toEquiv := zeckendorfEquiv
  map_rel_iff' := by
    intro a b
    exact zeckendorf_le_iff

/-- The underlying equivalence of `zeckendorfOrderIso` is `zeckendorfEquiv`. -/
@[simp]
theorem zeckendorfOrderIso_toEquiv : zeckendorfOrderIso.toEquiv = zeckendorfEquiv := by
  rfl

/-- Applying `zeckendorfOrderIso` agrees with `zeckendorfEquiv`. -/
@[simp]
theorem zeckendorfOrderIso_apply (n : ℕ) :
    zeckendorfOrderIso n = zeckendorfEquiv n := by
  rfl

/-- Underlying list of `zeckendorfOrderIso n` is `zeckendorf n`. -/
theorem coe_zeckendorfOrderIso_apply (n : ℕ) :
    (zeckendorfOrderIso n : List ℕ) = zeckendorf n := by
  rfl

/-- Applying `zeckendorfOrderIso.symm` agrees with `zeckendorfEquiv.symm`. -/
@[simp]
theorem zeckendorfOrderIso_symm_apply (l : {l : List ℕ // l.IsZeckendorfRep}) :
    zeckendorfOrderIso.symm l = zeckendorfEquiv.symm l := by
  rfl

/-! ### Carlitz–Knuth Fibonacci successor shift -/

/-- The Carlitz–Knuth Fibonacci successor-shift operator `σ(n) := ∑_{k ∈ Z(n)} F_{k + 1}`, sending
each Fibonacci summand `F_k` in the Zeckendorf representation of `n` to `F_{k + 1}`. -/
def fibSuccShift (n : ℕ) : ℕ :=
  (n.zeckendorf.map fun k ↦ fib (k + 1)).sum

/-- Explicit definition of `Nat.fibSuccShift`. -/
theorem fibSuccShift_def (n : ℕ) :
    fibSuccShift n = (n.zeckendorf.map fun k ↦ fib (k + 1)).sum := by
  rfl

/-- The Zeckendorf representation of `fibSuccShift n` shifts every index of `zeckendorf n`
by `+1`. -/
@[simp]
theorem zeckendorf_fibSuccShift (n : ℕ) :
    zeckendorf (fibSuccShift n) = n.zeckendorf.map (· + 1) := by
  have hrep : (n.zeckendorf.map (· + 1)).IsZeckendorfRep :=
    (isZeckendorfRep_zeckendorf n).map_succ
  have hmap : ((n.zeckendorf.map (· + 1)).map fib).sum = fibSuccShift n := by
    rw [List.map_map]
    rfl
  rw [← hmap]
  exact zeckendorf_sum_fib hrep

/-- `fibSuccShift` maps `0` to `0`. -/
@[simp, grind =]
theorem fibSuccShift_zero : fibSuccShift 0 = 0 := by
  simp [fibSuccShift_def]

/-- `fibSuccShift` preserves the number of Zeckendorf summands. -/
theorem length_zeckendorf_fibSuccShift (n : ℕ) :
    (zeckendorf (fibSuccShift n)).length = (zeckendorf n).length := by
  rw [zeckendorf_fibSuccShift, List.length_map]

/-- On individual Fibonacci numbers `fib k` (`2 ≤ k`), `fibSuccShift` shifts the index to
`fib (k + 1)`. -/
theorem fibSuccShift_fib {k : ℕ} (hk : 2 ≤ k) :
    fibSuccShift (fib k) = fib (k + 1) := by
  rw [fibSuccShift_def, zeckendorf_fib hk]
  simp

private theorem lex_map_succ_iff {l₁ l₂ : List ℕ} :
    List.Lex (· < ·) (l₁.map (· + 1)) (l₂.map (· + 1)) ↔ List.Lex (· < ·) l₁ l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil =>
      simp only [List.map_nil]
    | cons b t₂ =>
      simp only [List.map_nil, List.map_cons]
      exact ⟨fun _ ↦ List.Lex.nil, fun _ ↦ List.Lex.nil⟩
  | cons a t₁ ih =>
    cases l₂ with
    | nil =>
      simp only [List.map_cons, List.map_nil]
      constructor <;> (intro h; cases h)
    | cons b t₂ =>
      simp only [List.map_cons]
      rcases lt_trichotomy a b with hab | rfl | hba
      · exact ⟨fun _ ↦ List.Lex.rel hab, fun _ ↦ List.Lex.rel (by omega)⟩
      · simp only [List.lex_cons_iff]
        exact ih
      · constructor
        · intro h
          cases h with
          | rel hlt => omega
          | cons _ => omega
        · intro h
          cases h with
          | rel hlt => omega
          | cons _ => omega

/-- `fibSuccShift` is strictly monotone on `ℕ`. -/
theorem fibSuccShift_strictMono : StrictMono fibSuccShift := by
  intro m n hmn
  rw [← zeckendorf_lex_iff_lt, zeckendorf_fibSuccShift, zeckendorf_fibSuccShift,
    lex_map_succ_iff, zeckendorf_lex_iff_lt]
  exact hmn

/-- Strict inequality characterization for `fibSuccShift`. -/
@[simp]
theorem fibSuccShift_lt_iff {m n : ℕ} : fibSuccShift m < fibSuccShift n ↔ m < n :=
  fibSuccShift_strictMono.lt_iff_lt

/-- Non-strict inequality characterization for `fibSuccShift`. -/
@[simp]
theorem fibSuccShift_le_iff {m n : ℕ} : fibSuccShift m ≤ fibSuccShift n ↔ m ≤ n :=
  fibSuccShift_strictMono.le_iff_le

/-- `fibSuccShift` is injective. -/
theorem fibSuccShift_injective : Function.Injective fibSuccShift :=
  fibSuccShift_strictMono.injective

/-- For every `1 ≤ n`, `n < fibSuccShift n`. -/
theorem lt_fibSuccShift {n : ℕ} (hn : 1 ≤ n) : n < fibSuccShift n := by
  rw [← zeckendorf_lt_iff, zeckendorf_fibSuccShift, zeckendorf_of_pos hn, List.map_cons]
  exact List.Lex.rel (Nat.lt_succ_self _)

/-- For every natural number `n`, `n ≤ fibSuccShift n`. -/
theorem le_fibSuccShift (n : ℕ) : n ≤ fibSuccShift n := by
  rcases eq_zero_or_pos n with rfl | hn
  · simp
  · exact (lt_fibSuccShift hn).le

private theorem isZeckendorfRep_map_pred_of_forall_three_le :
    ∀ {l : List ℕ}, l.IsZeckendorfRep → (∀ j ∈ l, 3 ≤ j) → (l.map (· - 1)).IsZeckendorfRep
  | [], _, _ => by simp
  | a :: t, hl, h3 => by
    have ha3 : 3 ≤ a := h3 a List.mem_cons_self
    rw [List.isZeckendorfRep_cons_iff] at hl
    rcases hl with ⟨_, hhead, ht⟩
    rw [List.map_cons, List.isZeckendorfRep_cons_iff]
    refine ⟨by omega, ?_,
      isZeckendorfRep_map_pred_of_forall_three_le ht (fun j hj ↦ h3 j (List.mem_cons_of_mem a hj))⟩
    cases t with
    | nil => simp
    | cons b t' =>
      have hb3 : 3 ≤ b := h3 b (List.mem_cons_of_mem a List.mem_cons_self)
      simp only [List.map_cons, List.head?_cons, Option.mem_some_iff, forall_eq'] at hhead ⊢
      omega

/-- A natural number `m` lies in the range of `fibSuccShift` if and only if `2 ∉ m.zeckendorf`. -/
theorem mem_range_fibSuccShift_iff {m : ℕ} :
    m ∈ Set.range fibSuccShift ↔ 2 ∉ m.zeckendorf := by
  constructor
  · rintro ⟨n, rfl⟩ hmem
    rw [zeckendorf_fibSuccShift, List.mem_map] at hmem
    rcases hmem with ⟨k, hk, hk2⟩
    have hk_ge : 2 ≤ k := (isZeckendorfRep_zeckendorf n).two_le_of_mem hk
    omega
  · intro hnot2
    have h3 : ∀ j ∈ m.zeckendorf, 3 ≤ j := by
      intro j hj
      have hj2 : 2 ≤ j := (isZeckendorfRep_zeckendorf m).two_le_of_mem hj
      have hjne : j ≠ 2 := fun hjeq ↦ hnot2 (hjeq ▸ hj)
      omega
    let l₀ : List ℕ := m.zeckendorf.map (· - 1)
    have hl₀ : l₀.IsZeckendorfRep :=
      isZeckendorfRep_map_pred_of_forall_three_le (isZeckendorfRep_zeckendorf m) h3
    refine ⟨(l₀.map fib).sum, ?_⟩
    have hzeck_n : zeckendorf (l₀.map fib).sum = l₀ := zeckendorf_sum_fib hl₀
    have hmap_inv : l₀.map (· + 1) = m.zeckendorf := by
      rw [List.map_map]
      nth_rw 2 [← List.map_id m.zeckendorf]
      refine List.map_congr_left fun j hj ↦ ?_
      have hj3 := h3 j hj
      dsimp
      omega
    have hzeck_eq : zeckendorf (fibSuccShift (l₀.map fib).sum) = zeckendorf m := by
      rw [zeckendorf_fibSuccShift, hzeck_n, hmap_inv]
    exact zeckendorf_strictMono.injective hzeck_eq

/-! ### Non-vacuity and non-tautology witnesses -/

/-- Non-vacuity witness: there exists a positive natural number in `Set.range fibSuccShift`
(`2 = fib 3 = fibSuccShift (fib 2)`). -/
theorem exists_pos_mem_range_fibSuccShift : ∃ m > 0, m ∈ Set.range fibSuccShift :=
  ⟨2, by decide, ⟨1, by
    have h := fibSuccShift_fib (k := 2) (by decide)
    have hf2 : fib 2 = 1 := rfl
    have hf3 : fib 3 = 2 := rfl
    rwa [hf2, hf3] at h⟩⟩

/-- Non-tautology witness: there exists a natural number outside `Set.range fibSuccShift`
(`1 = fib 2`, whose Zeckendorf representation `[2]` contains `2`). -/
theorem exists_not_mem_range_fibSuccShift : ∃ m, m ∉ Set.range fibSuccShift := by
  refine ⟨1, ?_⟩
  rw [mem_range_fibSuccShift_iff]
  have h1 : zeckendorf 1 = [2] := by
    simpa using zeckendorf_fib (k := 2) (by decide)
  rw [h1]
  simp

/-- Non-vacuity witness for `coprime_fib_lucas_iff`: `fib 1 = 1` and `lucas 1 = 1` are coprime,
while `fib 3 = 2` and `lucas 3 = 4` are not coprime. -/
theorem exists_coprime_and_not_coprime_fib_lucas :
    (∃ n > 0, Nat.Coprime (fib n) (lucas n)) ∧ (∃ n > 0, ¬ Nat.Coprime (fib n) (lucas n)) :=
  ⟨⟨1, by decide, coprime_fib_lucas_iff.mpr (by decide)⟩,
   ⟨3, by decide, coprime_fib_lucas_iff.not.mpr (by decide)⟩⟩

end Nat
