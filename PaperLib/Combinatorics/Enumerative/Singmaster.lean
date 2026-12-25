module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Singmaster's Binomial Multiplicity Function and Conjecture

This module develops Singmaster's binomial multiplicity function $N(a)$, counting interior
occurrences $\binom{n}{k} = a$ ($1 \le k < n$) in Pascal's triangle, together with the canonical
open statement of Singmaster's conjecture, the elementary logarithmic upper bound
$N(a) \le 2 \lfloor \log_2 a \rfloor = O(\log a)$, the exact evaluation $N(3003) = 8$, and the
Singmaster--Lind Fibonacci infinite family witnessing $N(a) \ge 6$ infinitely often.

## Main declarations

- `Nat.pascalPairSet`, `Nat.pascalPairFinset`, `Nat.pascalMultiplicity`: the set, computable
  finset, and cardinality $N(a)$ of interior Pascal's triangle pairs $(n, k)$ with $1 \le k < n$
  and $\binom{n}{k} = a$, with finiteness for all $a \in \mathbb{N}$ and Pascal symmetry.
- `Nat.SingmasterConjecture`, `Nat.singmasterConjecture_def`, `Nat.singmasterConjecture_iff`,
  `Nat.singmasterConjecture_iff_bddAbove`: canonical `Prop` statement of Singmaster's conjecture
  and equivalent boundedness characterizations.
- `Nat.pascalMultiplicity_le_two_mul_log`, `Nat.pascalMultiplicity_le_two_mul_real_log`,
  `Nat.isBigO_pascalMultiplicity_log`: Singmaster's logarithmic upper bounds
  $N(a) \le 2 \lfloor \log_2 a \rfloor$, $N(a) \le 2 \log a / \log 2$, and $N(a) = O(\log a)$.
- `Nat.pascalPairFinset_3003`, `Nat.pascalMultiplicity_3003`: exact determination of all eight
  interior occurrences of $3003$ in Pascal's triangle ($N(3003) = 8$), via the certified finite
  search `Nat.pascalPairFinsetCompact`.
- `Nat.fib_sq_sub_fib_mul_fib`, `Nat.choose_fib_mul_eq`,
  `Nat.six_le_pascalMultiplicity_fib_choose`, `Nat.infinite_setOf_six_le_pascalMultiplicity`:
  Cassini's identity and the Singmaster--Lind infinite family proving $N(a) \ge 6$ infinitely
  often.
-/

public section

open Filter

namespace Nat

/-! ### Interior Pascal's triangle multiplicities and Singmaster's conjecture -/

/-- The set of interior Pascal's triangle positions $(n, k)$ with $1 \le k < n$ and
$\binom{n}{k} = a$. -/
@[expose]
def pascalPairSet (a : ℕ) : Set (ℕ × ℕ) :=
  {p : ℕ × ℕ | 1 ≤ p.2 ∧ p.2 < p.1 ∧ p.1.choose p.2 = a}

/-- Unfolding identity for `Nat.pascalPairSet`. -/
theorem pascalPairSet_def (a : ℕ) :
    pascalPairSet a = {p : ℕ × ℕ | 1 ≤ p.2 ∧ p.2 < p.1 ∧ p.1.choose p.2 = a} :=
  rfl

@[simp, grind =]
theorem mem_pascalPairSet {a : ℕ} {p : ℕ × ℕ} :
    p ∈ pascalPairSet a ↔ 1 ≤ p.2 ∧ p.2 < p.1 ∧ p.1.choose p.2 = a :=
  Iff.rfl

/-- Symmetry of `Nat.pascalPairSet` under $(n, k) \mapsto (n, n - k)$. -/
theorem mem_pascalPairSet_symm {a n k : ℕ} :
    (n, k) ∈ pascalPairSet a ↔ (n, n - k) ∈ pascalPairSet a := by
  constructor
  · rintro ⟨hk, hkn, hch⟩
    exact ⟨by omega, by omega, by rw [Nat.choose_symm hkn.le, hch]⟩
  · rintro ⟨hk, hkn, hch⟩
    have hkn' : k < n := by omega
    exact ⟨by omega, hkn', by rw [← Nat.choose_symm hkn'.le, hch]⟩

/-- Every interior binomial coefficient satisfies $n \le \binom{n}{k}$ for $1 \le k < n$. -/
theorem le_choose_of_one_le_of_lt {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    n ≤ n.choose k := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le hk with rfl | hk2
    · simp
    · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hkn) with rfl | hlt
      · simp [Nat.choose_succ_self_right]
      · cases k with
        | zero => omega
        | succ j =>
          rw [Nat.choose_succ_succ]
          have h1 := ih (by omega : 1 ≤ j) (by omega : j < n)
          have h2 := ih (by omega : 1 ≤ j + 1) hlt
          rw [Nat.succ_eq_add_one]
          omega

/-- Computable finset of interior Pascal's triangle positions $(n, k)$ with $1 \le k < n$ and
$\binom{n}{k} = a$. -/
@[expose]
def pascalPairFinset (a : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 2 a ×ˢ Finset.Icc 1 a).filter (fun p ↦ p.2 < p.1 ∧ p.1.choose p.2 = a)

/-- Unfolding identity for `Nat.pascalPairFinset`. -/
theorem pascalPairFinset_def (a : ℕ) :
    pascalPairFinset a =
      (Finset.Icc 2 a ×ˢ Finset.Icc 1 a).filter (fun p ↦ p.2 < p.1 ∧ p.1.choose p.2 = a) :=
  rfl

/-- Coercion of `Nat.pascalPairFinset a` equals `Nat.pascalPairSet a`. -/
theorem coe_pascalPairFinset (a : ℕ) :
    (pascalPairFinset a : Set (ℕ × ℕ)) = pascalPairSet a := by
  ext ⟨n, k⟩
  simp only [pascalPairFinset_def, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
    Finset.mem_Icc, mem_pascalPairSet]
  constructor
  · rintro ⟨⟨_, ⟨hk1, _⟩⟩, hkn, hch⟩
    exact ⟨hk1, hkn, hch⟩
  · rintro ⟨hk1, hkn, hch⟩
    have hna : n ≤ a := hch ▸ le_choose_of_one_le_of_lt hk1 hkn
    exact ⟨⟨⟨by omega, hna⟩, ⟨hk1, by omega⟩⟩, hkn, hch⟩

@[simp, grind =]
theorem mem_pascalPairFinset {a : ℕ} {p : ℕ × ℕ} :
    p ∈ pascalPairFinset a ↔ 1 ≤ p.2 ∧ p.2 < p.1 ∧ p.1.choose p.2 = a := by
  rw [← Finset.mem_coe, coe_pascalPairFinset, mem_pascalPairSet]

/-- For every $a \in \mathbb{N}$, the set `Nat.pascalPairSet a` is finite. -/
theorem finite_pascalPairSet (a : ℕ) : (pascalPairSet a).Finite := by
  rw [← coe_pascalPairFinset]
  exact Finset.finite_toSet _

/-- Singmaster's binomial multiplicity function $N(a)$, equal to the number of pairs $(n, k)$ with
$1 \le k < n$ and $\binom{n}{k} = a$. -/
@[expose]
noncomputable def pascalMultiplicity (a : ℕ) : ℕ :=
  (pascalPairSet a).ncard

/-- Unfolding identity for `Nat.pascalMultiplicity`. -/
theorem pascalMultiplicity_def (a : ℕ) :
    pascalMultiplicity a = (pascalPairSet a).ncard :=
  rfl

/-- `Nat.pascalMultiplicity a` equals the cardinality of `Nat.pascalPairFinset a`. -/
theorem pascalMultiplicity_eq_card_pascalPairFinset (a : ℕ) :
    pascalMultiplicity a = (pascalPairFinset a).card := by
  rw [pascalMultiplicity_def, ← coe_pascalPairFinset, Set.ncard_coe_finset]

@[simp, grind =]
theorem pascalMultiplicity_zero : pascalMultiplicity 0 = 0 := by
  rw [pascalMultiplicity_eq_card_pascalPairFinset]; decide

@[simp, grind =]
theorem pascalMultiplicity_one : pascalMultiplicity 1 = 0 := by
  rw [pascalMultiplicity_eq_card_pascalPairFinset]; decide

/-- The integer $2$ occurs exactly once in the interior of Pascal's triangle: $N(2) = 1$. -/
theorem pascalMultiplicity_two : pascalMultiplicity 2 = 1 := by
  rw [pascalMultiplicity_eq_card_pascalPairFinset]; decide

/-- Every integer $a \ge 3$ occurs at least twice in the interior of Pascal's triangle, at
$(a, 1)$ and $(a, a - 1)$. -/
theorem two_le_pascalMultiplicity {a : ℕ} (ha : 3 ≤ a) : 2 ≤ pascalMultiplicity a := by
  rw [pascalMultiplicity_eq_card_pascalPairFinset]
  have hsub : ({(a, 1), (a, a - 1)} : Finset (ℕ × ℕ)) ⊆ pascalPairFinset a := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rw [mem_pascalPairFinset]
    rcases hp with rfl | rfl
    · exact ⟨le_rfl, by omega, Nat.choose_one_right a⟩
    · refine ⟨by omega, by omega, ?_⟩
      dsimp only
      rw [Nat.choose_symm (by omega : 1 ≤ a), Nat.choose_one_right]
  have hcard : ({(a, 1), (a, a - 1)} : Finset (ℕ × ℕ)).card = 2 := by
    rw [Finset.card_pair]
    intro h
    have := congrArg Prod.snd h
    dsimp only at this
    omega
  exact hcard ▸ Finset.card_le_card hsub

/-- Singmaster's conjecture: there is a uniform constant $C \in \mathbb{N}$ bounding the interior
Pascal's triangle multiplicity $N(a)$ for every integer $a \ge 2$. -/
@[expose]
def SingmasterConjecture : Prop :=
  ∃ C : ℕ, ∀ a : ℕ, 2 ≤ a → pascalMultiplicity a ≤ C

/-- Unfolding identity for `Nat.SingmasterConjecture`. -/
theorem singmasterConjecture_def :
    SingmasterConjecture ↔ ∃ C : ℕ, ∀ a : ℕ, 2 ≤ a → pascalMultiplicity a ≤ C :=
  Iff.rfl

/-- `Nat.SingmasterConjecture` is equivalent to a uniform bound over all $a \in \mathbb{N}$, since
$N(0) = N(1) = 0$. -/
theorem singmasterConjecture_iff :
    SingmasterConjecture ↔ ∃ C : ℕ, ∀ a : ℕ, pascalMultiplicity a ≤ C := by
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C, fun a ↦ ?_⟩
    match a with
    | 0 => simp
    | 1 => simp
    | a + 2 => exact hC (a + 2) (by omega)
  · rintro ⟨C, hC⟩
    exact ⟨C, fun a _ ↦ hC a⟩

/-- `Nat.SingmasterConjecture` is equivalent to boundedness above of the range of
`Nat.pascalMultiplicity`. -/
theorem singmasterConjecture_iff_bddAbove :
    SingmasterConjecture ↔ BddAbove (Set.range pascalMultiplicity) := by
  rw [singmasterConjecture_iff, bddAbove_def]
  simp only [Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff]

/-! ### Singmaster's elementary logarithmic upper bound -/

private lemma choose_two_mul_succ_ge (k : ℕ) :
    2 * (2 * k).choose k ≤ (2 * (k + 1)).choose (k + 1) := by
  have hsymm : (2 * k + 1).choose (k + 1) = (2 * k + 1).choose k := by
    rw [show k + 1 = (2 * k + 1) - k by omega, Nat.choose_symm (by omega)]
  have hstep : (2 * (k + 1)).choose (k + 1) = 2 * (2 * k + 1).choose k := by
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, Nat.choose_succ_succ, hsymm, ← two_mul]
  rw [hstep]
  exact Nat.mul_le_mul_left 2 (Nat.choose_le_choose k (Nat.le_succ _))

/-- Elementary central binomial lower bound $2^k \le \binom{2 k}{k}$ for all $k \in \mathbb{N}$. -/
theorem two_pow_le_choose_two_mul (k : ℕ) : 2 ^ k ≤ (2 * k).choose k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ']
    exact (Nat.mul_le_mul_left 2 ih).trans (choose_two_mul_succ_ge k)

/-- For every $k \ge 1$, the map $n \mapsto \binom{n}{k}$ is strictly increasing on
$\{n \in \mathbb{N} \mid k \le n\}$. -/
theorem choose_strictMonoOn {k : ℕ} (hk : 1 ≤ k) :
    StrictMonoOn (fun n ↦ n.choose k) (Set.Ici k) := by
  intro m hm n hn hmn
  rw [Set.mem_Ici] at hm
  clear hn
  cases k with
  | zero => omega
  | succ j =>
    induction n, hmn using Nat.le_induction with
    | base =>
      dsimp only
      rw [Nat.choose_succ_succ]
      exact Nat.lt_add_of_pos_left (Nat.choose_pos (by omega))
    | succ r hr ih =>
      dsimp only at ih ⊢
      rw [Nat.choose_succ_succ]
      exact ih.trans (Nat.lt_add_of_pos_left (Nat.choose_pos (by omega)))

/-- Singmaster's elementary upper bound $N(a) \le 2 \lfloor \log_2 a \rfloor$ for all
$a \in \mathbb{N}$. -/
theorem pascalMultiplicity_le_two_mul_log (a : ℕ) :
    pascalMultiplicity a ≤ 2 * Nat.log 2 a := by
  rw [pascalMultiplicity_eq_card_pascalPairFinset]
  set L := (pascalPairFinset a).filter (fun p ↦ 2 * p.2 ≤ p.1)
  set R := (pascalPairFinset a).filter (fun p ↦ ¬ 2 * p.2 ≤ p.1)
  have hunion : pascalPairFinset a = L ∪ R := (Finset.filter_union_filter_not_eq _ _).symm
  have hL : L.card ≤ (Finset.Icc 1 (Nat.log 2 a)).card := by
    refine Finset.card_le_card_of_injOn Prod.snd (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
    · rw [Finset.mem_coe, Finset.mem_filter, mem_pascalPairFinset] at hp
      rw [Finset.mem_coe, Finset.mem_Icc]
      refine ⟨hp.1.1, Nat.le_log_of_pow_le (by decide) ?_⟩
      exact (two_pow_le_choose_two_mul p.2).trans
        ((Nat.choose_le_choose p.2 hp.2).trans hp.1.2.2.le)
    · rw [Finset.mem_coe, Finset.mem_filter, mem_pascalPairFinset] at hp₁ hp₂
      have hch : p₁.1.choose p₁.2 = p₂.1.choose p₁.2 := by rw [hp₁.1.2.2, ← hp₂.1.2.2, heq]
      have h1 : p₁.1 = p₂.1 := (choose_strictMonoOn hp₁.1.1).injOn
        (Set.mem_Ici.mpr hp₁.1.2.1.le) (Set.mem_Ici.mpr (by omega)) hch
      exact Prod.ext h1 heq
  have hR : R.card ≤ (Finset.Icc 1 (Nat.log 2 a)).card := by
    refine Finset.card_le_card_of_injOn (fun p ↦ p.1 - p.2)
      (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
    · rw [Finset.mem_coe, Finset.mem_filter, mem_pascalPairFinset] at hp
      dsimp only
      rw [Finset.mem_coe, Finset.mem_Icc]
      have hle : 2 * (p.1 - p.2) ≤ p.1 := by omega
      have hpow : 2 ^ (p.1 - p.2) ≤ a :=
        (two_pow_le_choose_two_mul (p.1 - p.2)).trans
          ((Nat.choose_le_choose (p.1 - p.2) hle).trans
            (by rw [Nat.choose_symm hp.1.2.1.le, hp.1.2.2]))
      exact ⟨by omega, Nat.le_log_of_pow_le (by decide) hpow⟩
    · rw [Finset.mem_coe, Finset.mem_filter, mem_pascalPairFinset] at hp₁ hp₂
      dsimp only at heq
      have hm : 1 ≤ p₁.1 - p₁.2 := by omega
      have hch : p₁.1.choose (p₁.1 - p₁.2) = p₂.1.choose (p₁.1 - p₁.2) := by
        rw [Nat.choose_symm hp₁.1.2.1.le, hp₁.1.2.2, heq,
          Nat.choose_symm hp₂.1.2.1.le, hp₂.1.2.2]
      have h1 : p₁.1 = p₂.1 := (choose_strictMonoOn hm).injOn
        (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega)) hch
      exact Prod.ext h1 (by omega)
  calc
    (pascalPairFinset a).card = (L ∪ R).card := by rw [← hunion]
    _ ≤ L.card + R.card := Finset.card_union_le L R
    _ ≤ (Finset.Icc 1 (Nat.log 2 a)).card + (Finset.Icc 1 (Nat.log 2 a)).card :=
      Nat.add_le_add hL hR
    _ = 2 * Nat.log 2 a := by simp [Nat.card_Icc, two_mul]

/-- Real logarithmic upper bound $N(a) \le 2 \frac{\log a}{\log 2}$ for all $a \ge 1$. -/
theorem pascalMultiplicity_le_two_mul_real_log {a : ℕ} (ha : 1 ≤ a) :
    (pascalMultiplicity a : ℝ) ≤ 2 * (Real.log (a : ℝ) / Real.log 2) := by
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hpow : ((2 ^ Nat.log 2 a : ℕ) : ℝ) ≤ (a : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : a ≠ 0)
  have hlog : (Nat.log 2 a : ℝ) * Real.log 2 ≤ Real.log (a : ℝ) := by
    have hpos : (0 : ℝ) < ((2 ^ Nat.log 2 a : ℕ) : ℝ) := by positivity
    simpa [Nat.cast_pow, Real.log_pow] using Real.log_le_log hpos hpow
  have hdiv : (Nat.log 2 a : ℝ) ≤ Real.log (a : ℝ) / Real.log 2 := (le_div_iff₀ hlog2).mpr hlog
  have hN : (pascalMultiplicity a : ℝ) ≤ 2 * (Nat.log 2 a : ℝ) := by
    exact_mod_cast pascalMultiplicity_le_two_mul_log a
  linarith

/-- Singmaster's asymptotic upper bound $N(a) = O(\log a)$ as $a \to \infty$. -/
theorem isBigO_pascalMultiplicity_log :
    (fun a : ℕ ↦ (pascalMultiplicity a : ℝ)) =O[atTop] (fun a : ℕ ↦ Real.log (a : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound (2 / Real.log 2) ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with a ha
  have hlog_nn : 0 ≤ Real.log (a : ℝ) := Real.log_nonneg (by exact_mod_cast ha)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hlog_nn]
  have h := pascalMultiplicity_le_two_mul_real_log ha
  have heq : 2 / Real.log 2 * Real.log (a : ℝ) = 2 * (Real.log (a : ℝ) / Real.log 2) := by ring
  linarith

/-! ### Exact evaluation $N(3003) = 8$ -/

private lemma choose_two_le_of_two_le {m j : ℕ} (hj1 : 2 ≤ j) (hj2 : j + 2 ≤ m) :
    m.choose 2 ≤ m.choose j := by
  have hm4 : 4 ≤ m := by omega
  induction m, hm4 using Nat.le_induction generalizing j with
  | base =>
    have hj : j = 2 := by omega
    subst hj
    exact le_rfl
  | succ m hm ih =>
    rcases eq_or_lt_of_le hj1 with rfl | hj3
    · exact le_rfl
    · rcases eq_or_lt_of_le (show j ≤ m - 1 by omega) with rfl | hjm
      · rw [show m - 1 = (m + 1) - 2 by omega, Nat.choose_symm (by omega)]
      · cases j with
        | zero => omega
        | succ l =>
          rw [Nat.choose_succ_succ m 1, Nat.choose_one_right, Nat.choose_succ_succ m l]
          have h1 : m ≤ m.choose l := le_choose_of_one_le_of_lt (by omega) (by omega)
          have h2 : m.choose 2 ≤ m.choose (l + 1) := ih (by omega) (by omega)
          simp only [Nat.succ_eq_add_one, show (1 + 1 : ℕ) = 2 by rfl]
          omega

private theorem mem_pascalLeftPairs {a n k : ℕ} :
    (n, k) ∈ (Finset.Icc 4 ((2 * a).sqrt + 1) ×ˢ Finset.Icc 2 (Nat.log 2 a)).filter
      (fun p ↦ 2 * p.2 ≤ p.1 ∧ Nat.fast_choose p.1 p.2 = a) ↔
      2 ≤ k ∧ 2 * k ≤ n ∧ n.choose k = a := by
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, ← Nat.choose_eq_fast_choose]
  constructor
  · rintro ⟨⟨_, hk⟩, hkn, heq⟩
    exact ⟨hk.1, hkn, heq⟩
  · rintro ⟨hk, hkn, heq⟩
    have hlog : k ≤ Nat.log 2 a := Nat.le_log_of_pow_le (by decide)
      ((two_pow_le_choose_two_mul k).trans ((Nat.choose_le_choose k hkn).trans_eq heq))
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have htwo : (t + 1).choose 2 ≤ a := (choose_two_le_of_two_le hk (by omega)).trans_eq heq
    rw [Nat.choose_two_right] at htwo
    simp only [Nat.add_sub_cancel, Nat.add_mul, Nat.one_mul] at htwo
    have hs : t ≤ (2 * a).sqrt := Nat.le_sqrt.mpr (by omega)
    exact ⟨⟨⟨by omega, by omega⟩, hk, hlog⟩, hkn, heq⟩

/-- Exact bounded search for the interior occurrences of `a`. The two outer columns have row `a`.
In any other column, symmetry allows a left-half search; the quadratic and logarithmic bounds
truncate the row and column ranges before any binomial coefficients are evaluated. -/
@[expose]
def pascalPairFinsetCompact (a : ℕ) : Finset (ℕ × ℕ) :=
  let s := (Finset.Icc 4 ((2 * a).sqrt + 1) ×ˢ Finset.Icc 2 (Nat.log 2 a)).filter
    fun p ↦ 2 * p.2 ≤ p.1 ∧ Nat.fast_choose p.1 p.2 = a
  (if 2 ≤ a then {(a, 1), (a, a - 1)} else ∅) ∪
    (s ∪ s.image (fun p ↦ (p.1, p.1 - p.2)))

private lemma pascalPairFinset_of_left (a : ℕ) (s : Finset (ℕ × ℕ))
    (hs : ∀ n k, (n, k) ∈ s ↔ 2 ≤ k ∧ 2 * k ≤ n ∧ n.choose k = a) :
    pascalPairFinset a = (if 2 ≤ a then {(a, 1), (a, a - 1)} else ∅) ∪
      (s ∪ s.image (fun p ↦ (p.1, p.1 - p.2))) := by
  ext ⟨n, k⟩
  rw [mem_pascalPairFinset]
  simp only [Finset.mem_union]
  constructor
  · rintro ⟨hk, hkn, heq⟩
    have ha : 2 ≤ a := (by omega : 2 ≤ n).trans ((le_choose_of_one_le_of_lt hk hkn).trans_eq heq)
    rw [ite_eq_left ha]
    have hsym : n.choose (n - k) = a := (Nat.choose_symm hkn.le).trans heq
    by_cases hk1 : k = 1
    · subst k
      have hn : n = a := by simpa using heq
      exact Or.inl (Finset.mem_insert.mpr (Or.inl (Prod.ext hn rfl)))
    by_cases hr1 : n - k = 1
    · have hn : n = a := by simpa [hr1] using hsym
      exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr
        (Prod.ext hn (by dsimp; omega))))
    by_cases hleft : 2 * k ≤ n
    · exact Or.inr (Or.inl ((hs _ _).mpr ⟨by omega, hleft, heq⟩))
    · exact Or.inr (Or.inr (Finset.mem_image.mpr ⟨(n, n - k),
        (hs _ _).mpr ⟨by omega, by omega, hsym⟩, Prod.ext rfl (by dsimp; omega)⟩))
  · rintro (h | h | h)
    · by_cases ha : 2 ≤ a
      · rw [ite_eq_left ha, Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        · exact ⟨by decide, by omega, Nat.choose_one_right _⟩
        · exact ⟨by omega, by omega, (Nat.choose_symm (by omega : 1 ≤ n)).trans
            (Nat.choose_one_right _)⟩
      · simp [ha] at h
    · rcases (hs _ _).mp h with ⟨hk, hn, heq⟩
      exact ⟨by omega, by omega, heq⟩
    · obtain ⟨⟨m, j⟩, hj, hp⟩ := Finset.mem_image.mp h
      rcases (hs _ _).mp hj with ⟨hj, hm, heq⟩
      change (m, m - j) = (n, k) at hp
      rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
      exact ⟨by omega, by omega, (Nat.choose_symm (by omega : j ≤ m)).trans heq⟩

/-- The rectangular and compact searches return the same positions, including the central column
exactly once. This is a computation rule for finite certificates, not a compiler override. -/
theorem pascalPairFinset_eq_compact (a : ℕ) :
    pascalPairFinset a = pascalPairFinsetCompact a := by
  unfold pascalPairFinsetCompact
  exact pascalPairFinset_of_left a _ fun _ _ ↦ mem_pascalLeftPairs

/-- Exact enumeration of all eight interior occurrences of $3003$ in Pascal's triangle:
$\binom{3003}{1} = \binom{3003}{3002} = \binom{78}{2} = \binom{78}{76} = \binom{15}{5} =
\binom{15}{10} = \binom{14}{6} = \binom{14}{8} = 3003$. -/
theorem pascalPairFinset_3003 :
    pascalPairFinset 3003 =
      {(3003, 1), (3003, 3002), (78, 2), (78, 76), (15, 5), (15, 10), (14, 6), (14, 8)} := by
  rw [pascalPairFinset_eq_compact]
  decide +kernel

/-- Singmaster's record multiplicity evaluation $N(3003) = 8$. -/
theorem pascalMultiplicity_3003 : pascalMultiplicity 3003 = 8 := by
  rw [pascalMultiplicity_eq_card_pascalPairFinset, pascalPairFinset_3003]
  decide

/-! ### Cassini's identity and the Singmaster--Lind infinite family -/

/-- Cassini's identity $F_{m + 1}^2 - F_m F_{m + 2} = (-1)^m$ for Fibonacci numbers in
$\mathbb{Z}$. -/
theorem fib_sq_sub_fib_mul_fib (m : ℕ) :
    (fib (m + 1) : ℤ) ^ 2 - (fib m : ℤ) * (fib (m + 2) : ℤ) = (-1 : ℤ) ^ m := by
  induction m with
  | zero => simp [Nat.fib_zero, Nat.fib_one, Nat.fib_two]
  | succ m ih =>
    have h1 : (fib (m + 3) : ℤ) = (fib (m + 1) : ℤ) + (fib (m + 2) : ℤ) := by
      exact_mod_cast Nat.fib_add_two (n := m + 1)
    have h2 : (fib (m + 2) : ℤ) = (fib m : ℤ) + (fib (m + 1) : ℤ) := by
      exact_mod_cast Nat.fib_add_two (n := m)
    rw [show m + 1 + 2 = m + 3 by ring, show m + 1 + 1 = m + 2 by ring]
    calc
      (fib (m + 2) : ℤ) ^ 2 - (fib (m + 1) : ℤ) * (fib (m + 3) : ℤ)
          = -((fib (m + 1) : ℤ) ^ 2 - (fib m : ℤ) * (fib (m + 2) : ℤ)) := by rw [h1, h2]; ring
      _ = -((-1 : ℤ) ^ m) := by rw [ih]
      _ = (-1 : ℤ) ^ (m + 1) := by rw [pow_succ]; ring

private lemma choose_succ_mul_sub (m k : ℕ) (hkm : k ≤ m) :
    (m + 1).choose k * (m + 1 - k) = (m + 1) * m.choose k := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show k ≤ m + 1 by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial hkm
  have hfac : (m + 1 - k).factorial = (m + 1 - k) * (m - k).factorial := by
    rw [show m + 1 - k = (m - k) + 1 by omega, Nat.factorial_succ]
  have hpos : 0 < k.factorial * (m - k).factorial :=
    Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (m - k))
  refine Nat.eq_of_mul_eq_mul_right hpos ?_
  calc
    (m + 1).choose k * (m + 1 - k) * (k.factorial * (m - k).factorial)
        = (m + 1).choose k * k.factorial * ((m + 1 - k) * (m - k).factorial) := by ring
    _ = (m + 1).factorial := by rw [← hfac, h1]
    _ = (m + 1) * m.factorial := Nat.factorial_succ m
    _ = (m + 1) * (m.choose k * k.factorial * (m - k).factorial) := by rw [h2]
    _ = (m + 1) * m.choose k * (k.factorial * (m - k).factorial) := by ring

/-- Singmaster--Lind binomial identity: for every $i \ge 1$, setting
$n = F_{2 i + 2} F_{2 i + 3}$ and $k = F_{2 i} F_{2 i + 3}$, one has
$\binom{n}{k} = \binom{n - 1}{k + 1}$. -/
theorem choose_fib_mul_eq {i : ℕ} (hi : 1 ≤ i) :
    (fib (2 * i + 2) * fib (2 * i + 3)).choose (fib (2 * i) * fib (2 * i + 3)) =
      (fib (2 * i + 2) * fib (2 * i + 3) - 1).choose (fib (2 * i) * fib (2 * i + 3) + 1) := by
  set a := fib (2 * i)
  set b := fib (2 * i + 1)
  set c := fib (2 * i + 2)
  set d := fib (2 * i + 3)
  have hc : c = a + b := Nat.fib_add_two (n := 2 * i)
  have hd : d = b + c := Nat.fib_add_two (n := 2 * i + 1)
  have hcass : (b : ℤ) ^ 2 - (a : ℤ) * (c : ℤ) = 1 := by
    simpa [a, b, c] using fib_sq_sub_fib_mul_fib (2 * i)
  have ha1 : 1 ≤ a := by simpa [a, Nat.fib_two] using Nat.fib_mono (by omega : 2 ≤ 2 * i)
  have hb2 : 2 ≤ b := by
    have h := Nat.fib_mono (by omega : 3 ≤ 2 * i + 1)
    have hf3 : fib 3 = 2 := by decide
    omega
  set n := c * d
  set k := a * d
  have hnk_sub : n - k = b * d := by
    have : n = k + b * d := by simp only [n, k, hc]; ring
    omega
  have hbd2 : 2 ≤ b * d := by
    have : 2 ≤ d := by omega
    nlinarith
  have hm_eq : (n - 1) + 1 = n := Nat.sub_add_cancel (by omega)
  have hkm : k ≤ n - 1 := by omega
  have hrel : n * (k + 1) = (n - k) * (n - k - 1) := by
    have h2 : (c * d : ℤ) * (a * d + 1) = (b * d : ℤ) * (b * d - 1) := by
      have hd' : (d : ℤ) = (b : ℤ) + c := by exact_mod_cast hd
      have hdiff : (b * d : ℤ) * (b * d - 1) - (c * d : ℤ) * (a * d + 1) =
          (((b : ℤ) ^ 2 - (a : ℤ) * c) * d - (b + c)) * d := by ring
      rw [hcass, one_mul, ← hd', sub_self, zero_mul] at hdiff
      linarith
    have hbd_sub : ((b * d - 1 : ℕ) : ℤ) = (b * d : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ b * d)]; simp
    rw [hnk_sub]
    have hcast : ((c * d * (a * d + 1) : ℕ) : ℤ) = ((b * d * (b * d - 1) : ℕ) : ℤ) := by
      push_cast [hbd_sub]; exact h2
    exact_mod_cast hcast
  set m := n - 1
  have hpos : 0 < (k + 1) * (m + 1 - k) := Nat.mul_pos (Nat.succ_pos k) (by omega)
  refine Nat.eq_of_mul_eq_mul_right hpos ?_
  have hleft : (m + 1).choose k * ((k + 1) * (m + 1 - k)) = ((m + 1) * (k + 1)) * m.choose k := by
    calc
      (m + 1).choose k * ((k + 1) * (m + 1 - k))
          = (k + 1) * ((m + 1).choose k * (m + 1 - k)) := by ring
      _ = (k + 1) * ((m + 1) * m.choose k) := by rw [choose_succ_mul_sub m k hkm]
      _ = ((m + 1) * (k + 1)) * m.choose k := by ring
  have hright : m.choose (k + 1) * ((k + 1) * (m + 1 - k)) =
      ((m + 1 - k) * (m - k)) * m.choose k := by
    calc
      m.choose (k + 1) * ((k + 1) * (m + 1 - k))
          = (m + 1 - k) * (m.choose (k + 1) * (k + 1)) := by ring
      _ = (m + 1 - k) * (m.choose k * (m - k)) := by rw [Nat.choose_succ_right_eq m k]
      _ = ((m + 1 - k) * (m - k)) * m.choose k := by ring
  rw [← hm_eq, hleft, hright, hm_eq, show m - k = n - k - 1 by omega, hrel]

/-- Every member of the Singmaster--Lind Fibonacci family occurs at least six times in the interior
of Pascal's triangle: for every $i \ge 1$,
$N\!\left(\binom{F_{2 i + 2} F_{2 i + 3}}{F_{2 i} F_{2 i + 3}}\right) \ge 6$. -/
theorem six_le_pascalMultiplicity_fib_choose {i : ℕ} (hi : 1 ≤ i) :
    6 ≤ pascalMultiplicity
      ((fib (2 * i + 2) * fib (2 * i + 3)).choose (fib (2 * i) * fib (2 * i + 3))) := by
  set n := fib (2 * i + 2) * fib (2 * i + 3)
  set k := fib (2 * i) * fib (2 * i + 3)
  set a := n.choose k
  have hfi : 1 ≤ fib (2 * i) := by simpa [Nat.fib_two] using Nat.fib_mono (by omega : 2 ≤ 2 * i)
  have hfi3 : 5 ≤ fib (2 * i + 3) := by
    have h := Nat.fib_mono (by omega : 5 ≤ 2 * i + 3)
    have hf5 : fib 5 = 5 := by decide
    omega
  have hsub1 : fib (2 * i + 2) = fib (2 * i) + fib (2 * i + 1) := Nat.fib_add_two (n := 2 * i)
  have hsub2 : fib (2 * i + 1) = fib (2 * i - 1) + fib (2 * i) := by
    have h := Nat.fib_add_two (n := 2 * i - 1)
    rwa [show 2 * i - 1 + 2 = 2 * i + 1 by omega, show 2 * i - 1 + 1 = 2 * i by omega] at h
  have hfim1 : 1 ≤ fib (2 * i - 1) := by
    simpa [Nat.fib_one] using Nat.fib_mono (by omega : 1 ≤ 2 * i - 1)
  have hk5 : 5 ≤ k := Nat.mul_le_mul hfi hfi3
  have hgap : 2 * k + 5 ≤ n := by
    have h1 : 2 * fib (2 * i) + 1 ≤ fib (2 * i + 2) := by omega
    have h2 : (2 * fib (2 * i) + 1) * fib (2 * i + 3) ≤ n := Nat.mul_le_mul_right _ h1
    have h3 : (2 * fib (2 * i) + 1) * fib (2 * i + 3) = 2 * k + fib (2 * i + 3) := by
      dsimp only [k]; ring
    omega
  have hna : n < a := by
    have hch2 : n.choose 2 ≤ a := choose_two_le_of_two_le (by omega) (by omega)
    have hn_lt_c2 : n < n.choose 2 := by
      rw [Nat.choose_two_right]
      have hmul : 2 * n + 2 ≤ n * (n - 1) := by
        have h4 : 4 ≤ n - 1 := by omega
        nlinarith
      omega
    exact lt_of_lt_of_le hn_lt_c2 hch2
  have heq_lind : a = (n - 1).choose (k + 1) := choose_fib_mul_eq hi
  let S : Finset (ℕ × ℕ) :=
    {(a, 1), (a, a - 1), (n, k), (n, n - k), (n - 1, k + 1), (n - 1, n - 1 - (k + 1))}
  have hsub : S ⊆ pascalPairFinset a := by
    intro p hp
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
    rw [mem_pascalPairFinset]
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨le_rfl, by omega, Nat.choose_one_right a⟩
    · refine ⟨by omega, by omega, ?_⟩
      dsimp only
      rw [Nat.choose_symm (by omega : 1 ≤ a), Nat.choose_one_right]
    · exact ⟨by omega, by omega, rfl⟩
    · exact ⟨by omega, by omega, by rw [Nat.choose_symm (by omega)]⟩
    · exact ⟨by omega, by omega, heq_lind.symm⟩
    · refine ⟨by omega, by omega, ?_⟩
      dsimp only
      rw [Nat.choose_symm (by omega : k + 1 ≤ n - 1)]
      exact heq_lind.symm
  have hcard : S.card = 6 := by
    simp only [S]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton, Prod.mk.injEq]; omega
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
  rw [pascalMultiplicity_eq_card_pascalPairFinset]
  exact hcard ▸ Finset.card_le_card hsub

/-- Singmaster--Lind theorem: infinitely many natural numbers occur at least six times in the
interior of Pascal's triangle. -/
theorem infinite_setOf_six_le_pascalMultiplicity :
    {a : ℕ | 6 ≤ pascalMultiplicity a}.Infinite := by
  refine Set.infinite_of_forall_exists_gt fun N ↦ ?_
  set i := N + 1
  have hi : 1 ≤ i := Nat.succ_pos N
  set n := fib (2 * i + 2) * fib (2 * i + 3)
  set k := fib (2 * i) * fib (2 * i + 3)
  refine ⟨n.choose k, six_le_pascalMultiplicity_fib_choose hi, ?_⟩
  have hfi : 1 ≤ fib (2 * i) := by simpa [Nat.fib_two] using Nat.fib_mono (by omega : 2 ≤ 2 * i)
  have hfi1 : 2 ≤ fib (2 * i + 1) := by
    have h := Nat.fib_mono (by omega : 3 ≤ 2 * i + 1)
    have hf3 : fib 3 = 2 := by decide
    omega
  have hfi2 : 3 ≤ fib (2 * i + 2) := by
    have h := Nat.fib_mono (by omega : 4 ≤ 2 * i + 2)
    have hf4 : fib 4 = 3 := by decide
    omega
  have hfi3 : 2 * i + 3 ≤ fib (2 * i + 3) := Nat.le_fib_self (by omega)
  have hsub : fib (2 * i + 2) = fib (2 * i) + fib (2 * i + 1) := Nat.fib_add_two (n := 2 * i)
  have hk1 : 1 ≤ k := Nat.mul_pos (by omega) (by omega)
  have hkn : k < n := Nat.mul_lt_mul_of_pos_right (by omega : fib (2 * i) < fib (2 * i + 2))
    (by omega)
  have hle : n ≤ n.choose k := le_choose_of_one_le_of_lt hk1 hkn
  have hNn : N < n := by
    have h1 : 3 * (2 * i + 3) ≤ n := Nat.mul_le_mul hfi2 hfi3
    omega
  exact lt_of_lt_of_le hNn hle

end Nat
