module

public import PaperLib.Combinatorics.Words.SubwordComplexity
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Log

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Subword Collision Bijections, Second-Moment Expectations, and Kamae's Counting Bound

Building on `Tuple.subwordComplexity` and `Tuple.subwordSecondMoment` from
`PaperLib.Combinatorics.Words.SubwordComplexity`, this module develops the second-moment method
for subword collisions in finite words $w : \mathrm{Fin}\ n \to \alpha$ and establishes Kamae's
probabilistic counting bound for high-complexity finite words:

1. **Coordinate-update bijection for subword collisions**: for distinct offsets $i < j$ with
   $j + (k + 1) \le n$, overwriting coordinate $j + k$ defines an explicit equivalence
   `Tuple.subwordCollisionStepEquiv` between
   $\{w \in \alpha^n \mid w_{[i, i + k + 1)} = w_{[j, j + k + 1)}\} \times \alpha$ and
   $\{w' \in \alpha^n \mid w'_{[i, i + k)} = w'_{[j, j + k)}\}$, proving by induction that exactly
   $|\alpha|^{n-k}$ words have colliding length-$k$ subwords at any $i \ne j$.
2. **Total and expected second moment**: summing over all $w \in \alpha^n$ gives
   $\sum_{w \in \alpha^n} \Sigma_k^n(w) = (n - k + 1)|\alpha|^n + (n - k + 1)(n - k)|\alpha|^{n-k}$,
   and for $|\alpha| = 2$ at $k_n = \lfloor \log_2 n \rfloor$, the uniform expectation is at most
   $3n$ (`Tuple.expectation_subwordSecondMoment_le_three_mul`).
3. **Dyadic logarithm estimates and high-complexity word ensembles**: the predicate
   `Tuple.IsHighComplexityWord` ($n \le 4\,\mathcal{C}_{\lfloor \log_2 n \rfloor}(w)$) and finite
   ensemble `Tuple.highComplexityWords`, monotonicity transfer, witness-position cardinality bounds,
   and nontrivial positive/negative witnesses.
4. **Kamae's counting bound**: Cauchy–Schwarz on low-complexity words yields
   $16\,\#(\alpha^n \setminus \mathcal{F}_n(\alpha)) \le 15 \cdot 2^n$ and hence
   $2^n \le 16\,\#\mathcal{F}_n(\alpha)$ ($\frac{1}{16} \cdot 2^n \le \#\mathcal{F}_n(\alpha)$ in
   $\mathbb{R}$) for every two-letter alphabet $\alpha$ and every $n \in \mathbb{N}$.

## Main declarations

* `Tuple.subwordCollisionStepEquiv`: explicit coordinate-update equivalence stepping subword
  collisions at $i < j$ from length $k + 1$ to length $k$.
* `Tuple.card_filter_subwordOfLe_eq_of_lt`, `Tuple.card_filter_subwordAt_eq_of_ne`: exact collision
  count $|\alpha|^{n-k}$ at distinct offsets $i \ne j$.
* `Tuple.sum_subwordSecondMoment`: exact sum of $\Sigma_k^n(w)$ over all words $w \in \alpha^n$.
* `Tuple.five_mul_le_two_pow_add_five`, `Tuple.four_mul_log_bound`,
  `Tuple.four_mul_two_pow_log_bound`: dyadic logarithm inequalities for second-moment tail bounds.
* `Tuple.IsHighComplexityWord`, `Tuple.highComplexityWords`: predicate and finite ensemble
  $\mathcal{F}_n(\alpha)$ of words satisfying $n \le 4\,\mathcal{C}_{\lfloor \log_2 n \rfloor}(w)$.
* `Tuple.expectation_subwordSecondMoment_eq`,
  `Tuple.expectation_subwordSecondMoment_le_three_mul`,
  `Tuple.sixteen_mul_card_compl_highComplexityWords_le`,
  `Tuple.two_pow_le_sixteen_mul_card_highComplexityWords`,
  `Tuple.one_sixteenth_mul_two_pow_le_card_highComplexityWords`,
  `Tuple.one_sixteenth_mul_two_pow_le_card_highComplexityWords_bool`,
  `Tuple.exists_subset_highComplexityWords_card_eq`: uniform expectation bounds and Kamae's
  high-complexity counting theorem.
-/

@[expose] public section

section SubwordCollisionBijection

namespace Tuple

variable {α : Type*}

/-- Two length-$(k + 1)$ subwords $w_{[i, i + k + 1)}$ and $w_{[j, j + k + 1)}$ of
$w : \mathrm{Fin}\ n \to \alpha$ are equal if and only if their length-$k$ prefixes agree and
$w(i + k) = w(j + k)$. -/
theorem subwordOfLe_succ_eq_iff {n i j k : ℕ} (w : Fin n → α)
    (hi : i + (k + 1) ≤ n) (hj : j + (k + 1) ≤ n) :
    subwordOfLe w hi = subwordOfLe w hj ↔
      subwordOfLe (i := i) (k := k) w (by omega) = subwordOfLe (i := j) (k := k) w (by omega) ∧
        w ⟨i + k, by omega⟩ = w ⟨j + k, by omega⟩ := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · ext r
      exact congr_fun h r.castSucc
    · exact congr_fun h (Fin.last k)
  · rintro ⟨h1, h2⟩
    ext r
    by_cases hr : r.val < k
    · exact congr_fun h1 ⟨r.val, hr⟩
    · have hr_lt : r.val < k + 1 := r.isLt
      have hr_eq : r.val = k := by omega
      simp only [subwordOfLe_apply, hr_eq]
      exact h2

/-- Updating a finite word $w : \mathrm{Fin}\ n \to \alpha$ at coordinate $m$ with $i + k \le m < n$
leaves its length-$k$ subword $w_{[i, i + k)}$ unchanged. -/
@[simp]
theorem subwordOfLe_update_of_lt {n i k m : ℕ} (w : Fin n → α)
    (hi : i + k ≤ n) (hm : m < n) (h : i + k ≤ m) (a : α) :
    subwordOfLe (Function.update w ⟨m, hm⟩ a) hi = subwordOfLe w hi := by
  ext r
  have hr : r.val < k := r.isLt
  have hne : (⟨i + r.val, by omega⟩ : Fin n) ≠ ⟨m, hm⟩ := by
    intro heq
    have hval : i + r.val = m := congr_arg Fin.val heq
    omega
  simp [subwordOfLe_apply, Function.update_of_ne hne]

/-- Coordinate-update bijection $\Phi_{i, j, k}$ between pairs $(w, a)$ where $w \in \alpha^n$ has
matching length-$(k + 1)$ subwords at $i < j$ and $a \in \alpha$, and words $w' \in \alpha^n$
with matching length-$k$ subwords at offsets $i < j$, obtained by overwriting coordinate $j + k$
with $a$. -/
def subwordCollisionStepEquiv {n i j k : ℕ} (hij : i < j)
    (hi : i + (k + 1) ≤ n) (hj : j + (k + 1) ≤ n) :
    {w : Fin n → α // subwordOfLe w hi = subwordOfLe w hj} × α ≃
      {w : Fin n → α //
        subwordOfLe (i := i) (k := k) w (by omega) =
          subwordOfLe (i := j) (k := k) w (by omega)} where
  toFun p :=
    ⟨Function.update p.1.val ⟨j + k, by omega⟩ p.2, by
      rw [subwordOfLe_update_of_lt _ _ _ (by omega), subwordOfLe_update_of_lt _ _ _ (by omega)]
      exact ((subwordOfLe_succ_eq_iff p.1.val hi hj).mp p.1.property).1⟩
  invFun w' :=
    (⟨Function.update w'.val ⟨j + k, by omega⟩ (w'.val ⟨i + k, by omega⟩), by
        rw [subwordOfLe_succ_eq_iff,
          subwordOfLe_update_of_lt _ _ _ (by omega), subwordOfLe_update_of_lt _ _ _ (by omega)]
        refine ⟨w'.property, ?_⟩
        have hne : (⟨i + k, by omega⟩ : Fin n) ≠ ⟨j + k, by omega⟩ := by
          intro heq
          have hval : i + k = j + k := congr_arg Fin.val heq
          omega
        simp [Function.update_of_ne hne]⟩,
      w'.val ⟨j + k, by omega⟩)
  left_inv := by
    rintro ⟨⟨w, hw⟩, a⟩
    have hw_last : w ⟨i + k, by omega⟩ = w ⟨j + k, by omega⟩ :=
      ((subwordOfLe_succ_eq_iff w hi hj).mp hw).2
    have hne : (⟨i + k, by omega⟩ : Fin n) ≠ ⟨j + k, by omega⟩ := by
      intro heq
      have hval : i + k = j + k := congr_arg Fin.val heq
      omega
    ext x
    · simp only [Function.update_of_ne hne, hw_last, Function.update_idem,
        Function.update_eq_self]
    · simp
  right_inv := by
    rintro ⟨w, hw⟩
    ext x
    simp

/-- The underlying word of `Tuple.subwordCollisionStepEquiv hij hi hj p` equals `p.1.1` updated at
coordinate $j + k$ with `p.2`. -/
@[simp, grind =]
theorem subwordCollisionStepEquiv_apply_fst {n i j k : ℕ} (hij : i < j)
    (hi : i + (k + 1) ≤ n) (hj : j + (k + 1) ≤ n)
    (p : {w : Fin n → α // subwordOfLe w hi = subwordOfLe w hj} × α) :
    (subwordCollisionStepEquiv hij hi hj p).val =
      Function.update p.1.val ⟨j + k, by omega⟩ p.2 :=
  rfl

/-- Evaluating `(Tuple.subwordCollisionStepEquiv hij hi hj p).1` at coordinate $j + k$ recovers
`p.2` (derived directly without `@[simp]` so `subwordCollisionStepEquiv_apply_fst` stays in
`simp` normal form). -/
theorem subwordCollisionStepEquiv_apply_snd {n i j k : ℕ} (hij : i < j)
    (hi : i + (k + 1) ≤ n) (hj : j + (k + 1) ≤ n)
    (p : {w : Fin n → α // subwordOfLe w hi = subwordOfLe w hj} × α) :
    (subwordCollisionStepEquiv hij hi hj p).val ⟨j + k, by omega⟩ = p.2 := by
  simp

/-- The first component of `(Tuple.subwordCollisionStepEquiv hij hi hj).symm w'` updates `w'.1` at
coordinate $j + k$ with `w'.1 ⟨i + k, _⟩`. -/
@[simp, grind =]
theorem subwordCollisionStepEquiv_symm_apply_fst {n i j k : ℕ} (hij : i < j)
    (hi : i + (k + 1) ≤ n) (hj : j + (k + 1) ≤ n)
    (w' : {w : Fin n → α //
      subwordOfLe (i := i) (k := k) w (by omega) =
        subwordOfLe (i := j) (k := k) w (by omega)}) :
    (((subwordCollisionStepEquiv hij hi hj).symm w').1 : Fin n → α) =
      Function.update w'.val ⟨j + k, by omega⟩ (w'.val ⟨i + k, by omega⟩) :=
  rfl

/-- The second component of `(Tuple.subwordCollisionStepEquiv hij hi hj).symm w'` equals the symbol
of `w'.1` at coordinate $j + k$. -/
@[simp, grind =]
theorem subwordCollisionStepEquiv_symm_apply_snd {n i j k : ℕ} (hij : i < j)
    (hi : i + (k + 1) ≤ n) (hj : j + (k + 1) ≤ n)
    (w' : {w : Fin n → α //
      subwordOfLe (i := i) (k := k) w (by omega) =
        subwordOfLe (i := j) (k := k) w (by omega)}) :
    ((subwordCollisionStepEquiv hij hi hj).symm w').2 = w'.val ⟨j + k, by omega⟩ :=
  rfl

end Tuple

end SubwordCollisionBijection

section SubwordCollisionCounting

namespace Tuple

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Over a finite alphabet $\alpha$, for any starting offsets $i < j$ with $i + k \le n$ and
$j + k \le n$, the number of words $w \in \alpha^n$ whose length-$k$ subwords at $i$ and $j$
coincide equals $|\alpha|^{n - k}$. -/
theorem card_filter_subwordOfLe_eq_of_lt {n i j k : ℕ} (hij : i < j)
    (hi : i + k ≤ n) (hj : j + k ≤ n) :
    (Finset.univ.filter fun w : Fin n → α ↦ subwordOfLe w hi = subwordOfLe w hj).card =
      (Fintype.card α) ^ (n - k) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hbij := Fintype.card_congr (subwordCollisionStepEquiv (α := α) hij hi hj)
    rw [Fintype.card_prod, Fintype.card_subtype, Fintype.card_subtype, ih (by omega) (by omega)]
      at hbij
    by_cases hcard : Fintype.card α = 0
    · have hle :
          (Finset.univ.filter fun w : Fin n → α ↦ subwordOfLe w hi = subwordOfLe w hj).card ≤
            (Finset.univ : Finset (Fin n → α)).card :=
        Finset.card_le_card (Finset.subset_univ _)
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hcard, zero_pow (by omega)] at hle
      rw [hcard, zero_pow (by omega)]
      omega
    · have hpow : (Fintype.card α) ^ (n - k) =
          (Fintype.card α) ^ (n - (k + 1)) * Fintype.card α := by
        rw [← pow_succ]
        congr 1
        omega
      rw [hpow] at hbij
      exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hcard) hbij

/-- For any two distinct window indices $i \ne j$ in $\mathrm{Fin}(n + 1 - k)$, exactly
$|\alpha|^{n - k}$ words $w \in \alpha^n$ satisfy `Tuple.subwordAt w k i = Tuple.subwordAt w k j`.
-/
theorem card_filter_subwordAt_eq_of_ne {n k : ℕ} {i j : Fin (n + 1 - k)} (hij : i ≠ j) :
    (Finset.univ.filter fun w : Fin n → α ↦ subwordAt w k i = subwordAt w k j).card =
      (Fintype.card α) ^ (n - k) := by
  have hi_le : i.val + k ≤ n := by omega
  have hj_le : j.val + k ≤ n := by omega
  have hconv :
      (Finset.univ.filter fun w : Fin n → α ↦ subwordAt w k i = subwordAt w k j) =
        Finset.univ.filter fun w : Fin n → α ↦ subwordOfLe w hi_le = subwordOfLe w hj_le := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      subwordAt_eq_subwordOfLe w k i hi_le, subwordAt_eq_subwordOfLe w k j hj_le]
  rw [hconv]
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · exact card_filter_subwordOfLe_eq_of_lt hlt hi_le hj_le
  · have hsymm :
        (Finset.univ.filter fun w : Fin n → α ↦ subwordOfLe w hi_le = subwordOfLe w hj_le) =
          Finset.univ.filter fun w : Fin n → α ↦ subwordOfLe w hj_le = subwordOfLe w hi_le := by
      ext w
      simp [eq_comm]
    rw [hsymm]
    exact card_filter_subwordOfLe_eq_of_lt hgt hj_le hi_le

/-- Exact total second moment over all words $w \in \alpha^n$: for $k \le n$,
$\sum_{w \in \alpha^n} \Sigma_k^n(w) = (n - k + 1)|\alpha|^n + (n - k + 1)(n - k)|\alpha|^{n-k}$.
-/
theorem sum_subwordSecondMoment {n k : ℕ} (hk : k ≤ n) :
    ∑ w : Fin n → α, subwordSecondMoment k w =
      (n - k + 1) * (Fintype.card α) ^ n +
        (n - k + 1) * (n - k) * (Fintype.card α) ^ (n - k) := by
  simp_rw [subwordSecondMoment_eq_sum_boole_subwordAt_eq]
  rw [Finset.sum_comm]
  have hrow : ∀ i : Fin (n + 1 - k),
      (∑ x : Fin n → α, ∑ j : Fin (n + 1 - k),
        if subwordAt x k i = subwordAt x k j then 1 else 0) =
      (Fintype.card α) ^ n + (n - k) * (Fintype.card α) ^ (n - k) := by
    intro i
    rw [Finset.sum_comm]
    have hinner : ∀ j : Fin (n + 1 - k),
        (∑ x : Fin n → α, if subwordAt x k i = subwordAt x k j then 1 else 0) =
        if j = i then (Fintype.card α) ^ n else (Fintype.card α) ^ (n - k) := by
      intro j
      rw [← Finset.card_filter]
      by_cases hji : j = i
      · subst hji
        simp
      · simp [hji, card_filter_subwordAt_eq_of_ne (Ne.symm hji)]
    simp_rw [hinner]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [↓reduceIte]
    congr 1
    have herase :
        ∑ x ∈ Finset.univ.erase i,
          (if x = i then (Fintype.card α) ^ n else (Fintype.card α) ^ (n - k)) =
        ∑ _x ∈ Finset.univ.erase i, (Fintype.card α) ^ (n - k) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      simp [hji]
    rw [herase, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    congr 1
    omega
  simp_rw [hrow]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hlen : n + 1 - k = n - k + 1 := by omega
  rw [hlen, Nat.mul_add, Nat.mul_assoc]

end Tuple

end SubwordCollisionCounting

section DyadicLogBounds

namespace Tuple

/-- For every natural number $k \ge 4$, the linear-exponential bound $5k \le 2^k + 5$ holds. -/
theorem five_mul_le_two_pow_add_five {k : ℕ} (hk : 4 ≤ k) : 5 * k ≤ 2 ^ k + 5 := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have hpow : 5 ≤ 2 ^ m := by
      calc
        5 ≤ 2 ^ 4 := by decide
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
    calc
      5 * (m + 1) = 5 * m + 5 := by ring
      _ ≤ (2 ^ m + 5) + 2 ^ m := by omega
      _ = 2 ^ (m + 1) + 5 := by ring

/-- For all $n \ge 1$ and $k = \lfloor \log_2 n \rfloor$,
$4n(2^k + (n - k)) \le 15(n - k + 1)\,2^k$. -/
theorem four_mul_log_bound {n : ℕ} (hn : 1 ≤ n) :
    4 * n * (2 ^ Nat.log 2 n + (n - Nat.log 2 n)) ≤
      15 * (n - Nat.log 2 n + 1) * 2 ^ Nat.log 2 n := by
  by_cases hn10 : n < 10
  · have hfin : ∀ m : Fin 10, 1 ≤ m.val →
        4 * m.val * (2 ^ Nat.log 2 m.val + (m.val - Nat.log 2 m.val)) ≤
          15 * (m.val - Nat.log 2 m.val + 1) * 2 ^ Nat.log 2 m.val := by decide
    exact hfin ⟨n, hn10⟩ hn
  · push Not at hn10
    set k := Nat.log 2 n
    have hk_le : 2 ^ k ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hn_lt : n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) n
    have hn_le_two_pow : n < 2 * 2 ^ k := by
      simpa [pow_succ, mul_comm] using hn_lt
    have h5k : 5 * k ≤ n + 5 := by
      by_cases hk4 : k < 4
      · omega
      · push Not at hk4
        have h := five_mul_le_two_pow_add_five hk4
        omega
    have h12n : 12 * n ≤ 15 * (n - k + 1) := by omega
    have h3pow : 2 ^ k + (n - k) ≤ 3 * 2 ^ k := by omega
    calc
      4 * n * (2 ^ k + (n - k)) ≤ 4 * n * (3 * 2 ^ k) :=
        Nat.mul_le_mul_left (4 * n) h3pow
      _ = 12 * n * 2 ^ k := by ring
      _ ≤ 15 * (n - k + 1) * 2 ^ k := Nat.mul_le_mul_right (2 ^ k) h12n

/-- For all $n \ge 1$ and $k = \lfloor \log_2 n \rfloor$, multiplying `Tuple.four_mul_log_bound`
by $2^{n - k}$ gives $4n(2^n + (n - k)\,2^{n - k}) \le 15(n - k + 1)\,2^n$. -/
theorem four_mul_two_pow_log_bound {n : ℕ} (hn : 1 ≤ n) :
    4 * n * (2 ^ n + (n - Nat.log 2 n) * 2 ^ (n - Nat.log 2 n)) ≤
      15 * (n - Nat.log 2 n + 1) * 2 ^ n := by
  set k := Nat.log 2 n
  have hk_le : k ≤ n := Nat.log_le_self 2 n
  have hpow : 2 ^ k * 2 ^ (n - k) = 2 ^ n := by
    rw [← pow_add, Nat.add_sub_of_le hk_le]
  calc
    4 * n * (2 ^ n + (n - k) * 2 ^ (n - k))
      = 4 * n * (2 ^ k * 2 ^ (n - k) + (n - k) * 2 ^ (n - k)) := by rw [hpow]
    _ = 4 * n * (2 ^ k + (n - k)) * 2 ^ (n - k) := by ring
    _ ≤ 15 * (n - k + 1) * 2 ^ k * 2 ^ (n - k) :=
      Nat.mul_le_mul_right (2 ^ (n - k)) (four_mul_log_bound hn)
    _ = 15 * (n - k + 1) * (2 ^ k * 2 ^ (n - k)) := by ring
    _ = 15 * (n - k + 1) * 2 ^ n := by rw [hpow]

end Tuple

end DyadicLogBounds

section HighComplexityWords

namespace Tuple

variable {α : Type*} [DecidableEq α]

/-- A finite word $w : \mathrm{Fin}\ n \to \alpha$ is a high-complexity word if its subword
complexity at scale $k_n = \lfloor \log_2 n \rfloor$ satisfies
$n \le 4\,\mathcal{C}_{k_n}(w)$. -/
def IsHighComplexityWord {n : ℕ} (w : Fin n → α) : Prop :=
  n ≤ 4 * subwordComplexity (Nat.log 2 n) w

/-- Definitional unfolding of `Tuple.IsHighComplexityWord w` as
$n \le 4\,\mathcal{C}_{\lfloor \log_2 n \rfloor}(w)$. -/
@[simp, grind =]
theorem isHighComplexityWord_iff {n : ℕ} (w : Fin n → α) :
    IsHighComplexityWord w ↔ n ≤ 4 * subwordComplexity (Nat.log 2 n) w :=
  Iff.rfl

/-- Decidability of `Tuple.IsHighComplexityWord`. -/
instance instDecidablePredIsHighComplexityWord {n : ℕ} :
    DecidablePred (IsHighComplexityWord (α := α) (n := n)) :=
  fun _ ↦ inferInstanceAs (Decidable (_ ≤ _))

/-- Real-number characterization of `Tuple.IsHighComplexityWord`: $w \in \alpha^n$ has high
complexity if and only if $\frac{1}{4}n \le \mathcal{C}_{\lfloor \log_2 n \rfloor}(w)$ in
$\mathbb{R}$. -/
theorem isHighComplexityWord_iff_real {n : ℕ} (w : Fin n → α) :
    IsHighComplexityWord w ↔
      (1 / 4 : ℝ) * (n : ℝ) ≤ (subwordComplexity (Nat.log 2 n) w : ℝ) := by
  rw [isHighComplexityWord_iff]
  constructor
  · intro h
    have h' : (n : ℝ) ≤ 4 * (subwordComplexity (Nat.log 2 n) w : ℝ) := by exact_mod_cast h
    linarith
  · intro h
    have h' : (n : ℝ) ≤ (4 * subwordComplexity (Nat.log 2 n) w : ℕ) := by
      push_cast
      linarith
    exact_mod_cast h'

/-- Injective alphabet maps preserve `Tuple.IsHighComplexityWord`. -/
theorem isHighComplexityWord_comp_iff_of_injective {β : Type*} [DecidableEq β] {n : ℕ}
    {f : α → β} (hf : Function.Injective f) (w : Fin n → α) :
    IsHighComplexityWord (f ∘ w) ↔ IsHighComplexityWord w := by
  simp [isHighComplexityWord_iff, subwordComplexity_comp_of_injective hf]

/-- Equivalence invariance of `Tuple.IsHighComplexityWord` across alphabet equivalences
$e : \alpha \simeq \beta$. -/
theorem isHighComplexityWord_comp_equiv_iff {β : Type*} [DecidableEq β] {n : ℕ}
    (e : α ≃ β) (w : Fin n → α) :
    IsHighComplexityWord (e ∘ w) ↔ IsHighComplexityWord w :=
  isHighComplexityWord_comp_iff_of_injective e.injective w

/-- Every finite word $w : \mathrm{Fin}\ n \to \alpha$ of length $n \le 4$ is a high-complexity
word. -/
theorem isHighComplexityWord_of_le_four {n : ℕ} (w : Fin n → α) (hn : n ≤ 4) :
    IsHighComplexityWord w := by
  rw [isHighComplexityWord_iff]
  by_cases hn0 : n = 0
  · omega
  · have h1 : 1 ≤ subwordComplexity (Nat.log 2 n) w :=
      one_le_subwordComplexity w (Nat.log_le_self 2 n)
    omega

/-- For any word length $n \ge 5$ and symbol $a \in \alpha$, the constant word
`fun _ : Fin n ↦ a` is not a high-complexity word. -/
theorem not_isHighComplexityWord_const {n : ℕ} (a : α) (hn : 5 ≤ n) :
    ¬ IsHighComplexityWord (fun _ : Fin n ↦ a) := by
  rw [isHighComplexityWord_iff, subwordComplexity_const a (Nat.log_le_self 2 n)]
  omega

/-- Over any `[Nontrivial α]` alphabet at length $n = 5$, there exists a high-complexity word
$w : \mathrm{Fin}\ 5 \to \alpha$. -/
theorem exists_isHighComplexityWord [Nontrivial α] :
    ∃ w : Fin 5 → α, IsHighComplexityWord w := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  let f : Bool → α := fun x ↦ if x then a else b
  have hf : Function.Injective f := by
    intro x y hxy
    cases x <;> cases y <;> simp [f, hab, hab.symm] at hxy ⊢
  let wBool : Fin 5 → Bool := fun i ↦ decide (i.val = 0)
  have hwBool : IsHighComplexityWord wBool := by decide
  exact ⟨f ∘ wBool, (isHighComplexityWord_comp_iff_of_injective hf wBool).mpr hwBool⟩

/-- Over any `[Nonempty α]` alphabet at length $n = 5$, there exists a word
$w : \mathrm{Fin}\ 5 \to \alpha$ that is not a high-complexity word. -/
theorem exists_not_isHighComplexityWord [Nonempty α] :
    ∃ w : Fin 5 → α, ¬ IsHighComplexityWord w := by
  obtain ⟨a⟩ := ‹Nonempty α›
  exact ⟨fun _ ↦ a, not_isHighComplexityWord_const a (by decide)⟩

/-- Monotonicity transfer for high-complexity words: if $w : \mathrm{Fin}\ n \to \alpha$ satisfies
`Tuple.IsHighComplexityWord w` and $k' \ge k_n = \lfloor \log_2 n \rfloor$ satisfies
$8(k' - k_n) \le n$, then $n \le 8\,\mathcal{C}_{k'}(w)$. -/
theorem le_eight_mul_subwordComplexity_of_isHighComplexityWord {n k' : ℕ} {w : Fin n → α}
    (hw : IsHighComplexityWord w) (hk : Nat.log 2 n ≤ k')
    (hk' : 8 * (k' - Nat.log 2 n) ≤ n) :
    n ≤ 8 * subwordComplexity k' w := by
  have h1 : n ≤ 4 * subwordComplexity (Nat.log 2 n) w := (isHighComplexityWord_iff w).mp hw
  have h2 := subwordComplexity_le_add_sub w hk
  omega

/-- If $w : \mathrm{Fin}\ n \to \alpha$ is a high-complexity word, then its canonical witness
position set $\mathcal{P}_{\lfloor \log_2 n \rfloor}(w)$ has cardinality at least
$\lfloor (n + 3) / 4 \rfloor$. -/
theorem div_four_le_card_distinctSubwordPositions_of_isHighComplexityWord {n : ℕ} {w : Fin n → α}
    (hw : IsHighComplexityWord w) :
    (n + 3) / 4 ≤ (distinctSubwordPositions (Nat.log 2 n) w).card := by
  rw [card_distinctSubwordPositions]
  have h : n ≤ 4 * subwordComplexity (Nat.log 2 n) w := (isHighComplexityWord_iff w).mp hw
  omega

/-- If $w : \mathrm{Fin}\ n \to \alpha$ is a high-complexity word, then
$n \le 4\,\#\mathcal{P}_{\lfloor \log_2 n \rfloor}(w)$. -/
theorem le_four_mul_card_distinctSubwordPositions_of_isHighComplexityWord {n : ℕ} {w : Fin n → α}
    (hw : IsHighComplexityWord w) :
    n ≤ 4 * (distinctSubwordPositions (Nat.log 2 n) w).card := by
  rw [card_distinctSubwordPositions]
  exact (isHighComplexityWord_iff w).mp hw

end Tuple

end HighComplexityWords

section HighComplexityCounting

namespace Tuple

/-- The finite ensemble $\mathcal{F}_n(\alpha)$ of high-complexity words
$w : \mathrm{Fin}\ n \to \alpha$ satisfying $n \le 4\,\mathcal{C}_{\lfloor \log_2 n \rfloor}(w)$.
-/
def highComplexityWords (α : Type*) [Fintype α] [DecidableEq α] (n : ℕ) :
    Finset (Fin n → α) :=
  Finset.univ.filter IsHighComplexityWord

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Definitional unfolding of `Tuple.highComplexityWords α n` as the finset of words satisfying
`Tuple.IsHighComplexityWord`. -/
theorem highComplexityWords_def (n : ℕ) :
    highComplexityWords α n = Finset.univ.filter IsHighComplexityWord :=
  rfl

/-- A word $w \in \alpha^n$ belongs to `Tuple.highComplexityWords α n` if and only if
`Tuple.IsHighComplexityWord w` holds. -/
@[simp, grind =]
theorem mem_highComplexityWords {n : ℕ} (w : Fin n → α) :
    w ∈ highComplexityWords α n ↔ IsHighComplexityWord w := by
  simp [highComplexityWords]

/-- Real-number membership characterization for `Tuple.highComplexityWords α n`:
$w \in \mathcal{F}_n(\alpha)$ if and only if
$\frac{1}{4}n \le \mathcal{C}_{\lfloor \log_2 n \rfloor}(w)$ in $\mathbb{R}$. -/
theorem mem_highComplexityWords_iff_real {n : ℕ} (w : Fin n → α) :
    w ∈ highComplexityWords α n ↔
      (1 / 4 : ℝ) * (n : ℝ) ≤ (subwordComplexity (Nat.log 2 n) w : ℝ) := by
  rw [mem_highComplexityWords, isHighComplexityWord_iff_real]

/-- The ensemble `Tuple.highComplexityWords α n` equals the finset of words $w \in \alpha^n$
satisfying $\frac{1}{4}n \le \mathcal{C}_{\lfloor \log_2 n \rfloor}(w)$ in $\mathbb{R}$. -/
theorem highComplexityWords_eq_filter_real (n : ℕ) :
    highComplexityWords α n =
      Finset.univ.filter fun w : Fin n → α ↦
        (1 / 4 : ℝ) * (n : ℝ) ≤ (subwordComplexity (Nat.log 2 n) w : ℝ) := by
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_highComplexityWords_iff_real]

/-- Over a two-letter alphabet $\alpha$ ($|\alpha| = 2$) and $k \le n$, the uniform expectation
of $\Sigma_k^n$ over $\alpha^n$ equals $(n - k + 1) + (n - k + 1)(n - k)\,2^{-k}$. -/
theorem expectation_subwordSecondMoment_eq {n k : ℕ} (hα : Fintype.card α = 2) (hk : k ≤ n) :
    ((∑ w : Fin n → α, subwordSecondMoment k w : ℕ) : ℝ) / (2 : ℝ) ^ n =
      (n - k + 1 : ℕ) + (n - k + 1 : ℕ) * (n - k : ℕ) * ((2 : ℝ) ^ k)⁻¹ := by
  rw [sum_subwordSecondMoment hk, hα]
  have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ k * (2 : ℝ) ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_of_le hk]
  have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
  have h2nk : (2 : ℝ) ^ (n - k) ≠ 0 := by positivity
  push_cast
  rw [add_div, mul_div_cancel_right₀ _ h2n, hpow, mul_div_mul_right _ _ h2nk, div_eq_mul_inv]

/-- Over a two-letter alphabet $\alpha$ ($|\alpha| = 2$) with $n \ge 2$, the uniform expectation
of $\Sigma_{\lfloor \log_2 n \rfloor}^n$ over $\alpha^n$ is at most $3n$. -/
theorem expectation_subwordSecondMoment_le_three_mul {n : ℕ} (hα : Fintype.card α = 2)
    (hn : 2 ≤ n) :
    ((∑ w : Fin n → α, subwordSecondMoment (Nat.log 2 n) w : ℕ) : ℝ) / (2 : ℝ) ^ n ≤
      3 * (n : ℝ) := by
  set k := Nat.log 2 n
  have hk_le : k ≤ n := Nat.log_le_self 2 n
  have hk_pos : 1 ≤ k := Nat.log_pos (by decide) hn
  have hn_lt : n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) n
  have hn_le_two_pow : n ≤ 2 * 2 ^ k := by
    have : n < 2 * 2 ^ k := by simpa [pow_succ, mul_comm] using hn_lt
    omega
  have hpow : 2 ^ k * 2 ^ (n - k) = 2 ^ n := by
    rw [← pow_add, Nat.add_sub_of_le hk_le]
  have hterm2 : (n - k) * 2 ^ (n - k) ≤ 2 * 2 ^ n := by
    calc
      (n - k) * 2 ^ (n - k) ≤ n * 2 ^ (n - k) := Nat.mul_le_mul_right _ (Nat.sub_le n k)
      _ ≤ (2 * 2 ^ k) * 2 ^ (n - k) := Nat.mul_le_mul_right _ hn_le_two_pow
      _ = 2 * (2 ^ k * 2 ^ (n - k)) := by ring
      _ = 2 * 2 ^ n := by rw [hpow]
  have hsum_nat : ∑ w : Fin n → α, subwordSecondMoment k w ≤ 3 * n * 2 ^ n := by
    rw [sum_subwordSecondMoment hk_le, hα]
    have hnk1 : n - k + 1 ≤ n := by omega
    calc
      (n - k + 1) * 2 ^ n + (n - k + 1) * (n - k) * 2 ^ (n - k)
        = (n - k + 1) * (2 ^ n + (n - k) * 2 ^ (n - k)) := by ring
      _ ≤ n * (2 ^ n + 2 * 2 ^ n) := Nat.mul_le_mul hnk1 (Nat.add_le_add_left hterm2 _)
      _ = 3 * n * 2 ^ n := by ring
  have hsum_real :
      ((∑ w : Fin n → α, subwordSecondMoment k w : ℕ) : ℝ) ≤ 3 * (n : ℝ) * (2 : ℝ) ^ n := by
    exact_mod_cast hsum_nat
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  exact (div_le_iff₀ h2n_pos).mpr hsum_real

/-- Upper bound on the complement `(highComplexityWords α n)ᶜ` over any two-letter alphabet
$\alpha$ ($|\alpha| = 2$): $16\,\#(\alpha^n \setminus \mathcal{F}_n(\alpha)) \le 15 \cdot 2^n$. -/
theorem sixteen_mul_card_compl_highComplexityWords_le {n : ℕ} (hα : Fintype.card α = 2) :
    16 * (highComplexityWords α n)ᶜ.card ≤ 15 * 2 ^ n := by
  have hcompl_eq :
      (highComplexityWords α n)ᶜ =
        Finset.univ.filter fun w : Fin n → α ↦ ¬ IsHighComplexityWord w := by
    ext w
    simp
  rw [hcompl_eq]
  by_cases hn4 : n ≤ 4
  · have hempty :
        (Finset.univ.filter fun w : Fin n → α ↦ ¬ IsHighComplexityWord w) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro w _
      exact not_not.mpr (isHighComplexityWord_of_le_four w hn4)
    rw [hempty]
    simp
  · push Not at hn4
    set k := Nat.log 2 n
    have hk_le : k ≤ n := Nat.log_le_self 2 n
    set B := Finset.univ.filter fun w : Fin n → α ↦ ¬ IsHighComplexityWord w
    have hpt : ∀ w ∈ B, 4 * (n - k + 1) ^ 2 ≤ n * subwordSecondMoment k w := by
      intro w hw
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, isHighComplexityWord_iff,
        not_le] at hw
      have hw_le : 4 * subwordComplexity k w ≤ n := le_of_lt hw
      have hcs := sq_sub_add_one_le_subwordComplexity_mul_subwordSecondMoment k w
      have hlen : n + 1 - k = n - k + 1 := by omega
      rw [hlen] at hcs
      calc
        4 * (n - k + 1) ^ 2 ≤ 4 * (subwordComplexity k w * subwordSecondMoment k w) :=
          Nat.mul_le_mul_left 4 hcs
        _ = (4 * subwordComplexity k w) * subwordSecondMoment k w := by ring
        _ ≤ n * subwordSecondMoment k w :=
          Nat.mul_le_mul_right (subwordSecondMoment k w) hw_le
    have hsumB :
        B.card * (4 * (n - k + 1) ^ 2) ≤ n * ∑ w : Fin n → α, subwordSecondMoment k w := by
      calc
        B.card * (4 * (n - k + 1) ^ 2) = ∑ _w ∈ B, 4 * (n - k + 1) ^ 2 := by
          rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ w ∈ B, n * subwordSecondMoment k w := Finset.sum_le_sum hpt
        _ = n * ∑ w ∈ B, subwordSecondMoment k w := by rw [Finset.mul_sum]
        _ ≤ n * ∑ w : Fin n → α, subwordSecondMoment k w :=
          Nat.mul_le_mul_left n (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _)
    rw [sum_subwordSecondMoment hk_le, hα] at hsumB
    have hmul4 :
        16 * B.card * (n - k + 1) ^ 2 ≤ 15 * 2 ^ n * (n - k + 1) ^ 2 := by
      calc
        16 * B.card * (n - k + 1) ^ 2 = 4 * (B.card * (4 * (n - k + 1) ^ 2)) := by ring
        _ ≤ 4 * (n * ((n - k + 1) * 2 ^ n + (n - k + 1) * (n - k) * 2 ^ (n - k))) :=
          Nat.mul_le_mul_left 4 hsumB
        _ = 4 * n * (2 ^ n + (n - k) * 2 ^ (n - k)) * (n - k + 1) := by ring
        _ ≤ 15 * (n - k + 1) * 2 ^ n * (n - k + 1) :=
          Nat.mul_le_mul_right (n - k + 1) (four_mul_two_pow_log_bound (by omega))
        _ = 15 * 2 ^ n * (n - k + 1) ^ 2 := by ring
    exact Nat.le_of_mul_le_mul_right hmul4 (by positivity)

/-- Kamae's high-complexity counting bound (natural-number form): for any two-letter alphabet
$\alpha$ ($|\alpha| = 2$) and every $n \in \mathbb{N}$,
$2^n \le 16\,\#\mathcal{F}_n(\alpha)$. -/
theorem two_pow_le_sixteen_mul_card_highComplexityWords {n : ℕ} (hα : Fintype.card α = 2) :
    2 ^ n ≤ 16 * (highComplexityWords α n).card := by
  have hpart : (highComplexityWords α n).card + (highComplexityWords α n)ᶜ.card = 2 ^ n := by
    rw [Finset.card_add_card_compl, Fintype.card_fun, Fintype.card_fin, hα]
  have hcompl := sixteen_mul_card_compl_highComplexityWords_le (n := n) hα
  omega

/-- Kamae's high-complexity counting bound (real-number form): for any two-letter alphabet
$\alpha$ ($|\alpha| = 2$) and every $n \in \mathbb{N}$,
$\frac{1}{16} \cdot 2^n \le \#\mathcal{F}_n(\alpha)$. -/
theorem one_sixteenth_mul_two_pow_le_card_highComplexityWords {n : ℕ}
    (hα : Fintype.card α = 2) :
    (1 / 16 : ℝ) * (2 : ℝ) ^ n ≤ ((highComplexityWords α n).card : ℝ) := by
  have h : (2 : ℝ) ^ n ≤ 16 * ((highComplexityWords α n).card : ℝ) := by
    exact_mod_cast two_pow_le_sixteen_mul_card_highComplexityWords (n := n) hα
  linarith

/-- Kamae's high-complexity counting bound specialized to Boolean words `Fin n → Bool`: for every
$n \in \mathbb{N}$, $\frac{1}{16} \cdot 2^n \le \#\mathcal{F}_n(\mathrm{Bool})$. -/
theorem one_sixteenth_mul_two_pow_le_card_highComplexityWords_bool (n : ℕ) :
    (1 / 16 : ℝ) * (2 : ℝ) ^ n ≤ ((highComplexityWords Bool n).card : ℝ) :=
  one_sixteenth_mul_two_pow_le_card_highComplexityWords (α := Bool) rfl

/-- For any two-letter alphabet $\alpha$ ($|\alpha| = 2$) and any $m \in \mathbb{N}$ with
$16m \le 2^n$, there exists a subset $\mathcal{F}' \subseteq \mathcal{F}_n(\alpha)$ of exact
cardinality $\#\mathcal{F}' = m$. -/
theorem exists_subset_highComplexityWords_card_eq {n m : ℕ} (hα : Fintype.card α = 2)
    (hm : 16 * m ≤ 2 ^ n) :
    ∃ F' ⊆ highComplexityWords α n, F'.card = m := by
  have hcard := two_pow_le_sixteen_mul_card_highComplexityWords (n := n) hα
  exact Finset.exists_subset_card_eq (by omega)

end Tuple

end HighComplexityCounting
