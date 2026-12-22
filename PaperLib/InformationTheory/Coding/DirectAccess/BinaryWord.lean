module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Log

/-!
# Fixed-Width Binary Words and Base-2 Ceiling Logarithm Bounds

Big-endian fixed-width $m$-bit binary encodings `PaperLib.Nat.binWord m n : List Bool` and
big-endian evaluations `PaperLib.Nat.ofBinWord w : ℕ`, together with exact round-trip, injectivity,
prefix-freeness, and base-$2$ ceiling logarithm inequalities.

## Main definitions

* `PaperLib.Nat.binWord`: big-endian $m$-bit binary word representation.
* `PaperLib.Nat.ofBinWord`: big-endian natural-number evaluation of a bit list.

## Main results

* `PaperLib.Nat.length_binWord`, `PaperLib.Nat.ofBinWord_lt_two_pow`,
  `PaperLib.Nat.ofBinWord_binWord`, `PaperLib.Nat.ofBinWord_binWord_eq_mod`,
  `PaperLib.Nat.binWord_injOn`, `PaperLib.Nat.not_binWord_prefix`: length, range, lossless
  round-trip, modular overflow, injectivity, and fixed-width prefix-freeness.
* `PaperLib.Nat.lt_two_pow_clog_succ`, `PaperLib.Nat.sub_one_lt_two_pow_clog`,
  `PaperLib.Real.natCeil_log_div_log_two_eq_clog`, `PaperLib.Real.natCeil_log_div_log_two_lt`,
  `PaperLib.Real.clog_two_clog_two_add_two_lt`: exact base-$2$ ceiling logarithm identities and
  upper bounds for variable-length header widths.

## References

* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley-Interscience,
  Hoboken, NJ, 2006, `ISBN 978-0-471-24195-9`, `doi:10.1002/047174882x`.
* B. Ya. Ryabko, *A fast on-line adaptive code*, IEEE Transactions on Information Theory **38**(4)
  (1992), 1400–1404, `doi:10.1109/18.144725`.
* Boris Ryabko, *Fast direct access to variable length codes*, arXiv:2107.14577 (2021) (source
  licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Nat

/-! ### Big-endian fixed-width binary words -/

/-- Big-endian $m$-bit binary word representation $\mathrm{bin}_m(n)$ of a natural number `n`. -/
@[expose] def binWord : ℕ → ℕ → List Bool
  | 0, _ => []
  | m + 1, n => binWord m (n / 2) ++ [n % 2 == 1]

/-- Definitional unfolding of `PaperLib.Nat.binWord`. -/
lemma binWord_def (m n : ℕ) :
    binWord m n = match m with
      | 0 => []
      | k + 1 => binWord k (n / 2) ++ [n % 2 == 1] := by
  cases m <;> rfl

/-- Zero-width binary word is empty. -/
@[simp, grind =] lemma binWord_zero (n : ℕ) : binWord 0 n = [] := rfl

/-- Recursive step for `(m + 1)`-bit binary word. -/
@[simp, grind =] lemma binWord_succ (m n : ℕ) :
    binWord (m + 1) n = binWord m (n / 2) ++ [n % 2 == 1] := rfl

/-- Every $m$-bit binary word `binWord m n` has length `m`. -/
@[simp, grind =] lemma length_binWord (m n : ℕ) : (binWord m n).length = m := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih => simp [ih]

/-- Big-endian natural number value of a bit list `w : List Bool`. -/
@[expose] def ofBinWord (w : List Bool) : ℕ :=
  w.foldl (fun acc b ↦ 2 * acc + if b then 1 else 0) 0

/-- Definitional unfolding of `PaperLib.Nat.ofBinWord`. -/
lemma ofBinWord_def (w : List Bool) :
    ofBinWord w = w.foldl (fun acc b ↦ 2 * acc + if b then 1 else 0) 0 := rfl

/-- Value of the empty bit word is `0`. -/
@[simp, grind =] lemma ofBinWord_nil : ofBinWord [] = 0 := rfl

private lemma foldl_bin_eq (w : List Bool) (init : ℕ) :
    w.foldl (fun acc b ↦ 2 * acc + if b then 1 else 0) init =
      init * 2 ^ w.length + ofBinWord w := by
  induction w generalizing init with
  | nil => simp [ofBinWord]
  | cons b tl ih =>
    simp only [List.foldl_cons, List.length_cons, ofBinWord]
    rw [ih (2 * init + if b then 1 else 0), ih (2 * 0 + if b then 1 else 0)]
    ring

/-- Evaluation of a concatenated bit word `w₁ ++ w₂`. -/
@[simp, grind =] lemma ofBinWord_append (w₁ w₂ : List Bool) :
    ofBinWord (w₁ ++ w₂) = ofBinWord w₁ * 2 ^ w₂.length + ofBinWord w₂ := by
  rw [ofBinWord_def, List.foldl_append, ← ofBinWord_def, foldl_bin_eq]

/-- Evaluation of a cons bit word `b :: w`. -/
@[simp, grind =] lemma ofBinWord_cons (b : Bool) (w : List Bool) :
    ofBinWord (b :: w) = (if b then 1 else 0) * 2 ^ w.length + ofBinWord w := by
  rw [← List.singleton_append, ofBinWord_append]
  simp [ofBinWord]

/-- Every bit word `w` evaluates to strictly less than `2 ^ w.length`. -/
theorem ofBinWord_lt_two_pow (w : List Bool) : ofBinWord w < 2 ^ w.length := by
  induction w with
  | nil => simp
  | cons b tl ih =>
    rw [ofBinWord_cons, List.length_cons, pow_succ']
    cases b <;> simp <;> omega

/-- Modular evaluation identity: `ofBinWord (binWord m n) = n % 2 ^ m` for all `m, n`. -/
@[simp, grind =] theorem ofBinWord_binWord_eq_mod (m n : ℕ) :
    ofBinWord (binWord m n) = n % 2 ^ m := by
  induction m generalizing n with
  | zero => simp [Nat.mod_one]
  | succ m ih =>
    rw [binWord_succ, ofBinWord_append, ih (n / 2)]
    have hbit : ofBinWord [n % 2 == 1] = n % 2 := by
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h, ofBinWord]
    rw [List.length_singleton, pow_one, hbit]
    have hpow : 2 ^ (m + 1) = 2 ^ m * 2 := pow_succ 2 m
    set p := 2 ^ m
    have hp : 0 < p := pow_pos (by omega) m
    have hm := Nat.mod_lt (n / 2) hp
    have h2m := Nat.mod_lt n (by omega : 0 < 2)
    have hlt : (n / 2 % p) * 2 + n % 2 < 2 ^ (m + 1) := by
      rw [hpow]; omega
    have heq : n = ((n / 2) / p) * 2 ^ (m + 1) + ((n / 2 % p) * 2 + n % 2) := by
      calc
        n = 2 * (n / 2) + n % 2 := (Nat.div_add_mod n 2).symm
        _ = 2 * (p * (n / 2 / p) + n / 2 % p) + n % 2 := by rw [Nat.div_add_mod (n / 2) p]
        _ = ((n / 2) / p) * 2 ^ (m + 1) + ((n / 2 % p) * 2 + n % 2) := by rw [hpow]; ring
    have hdiv : n % 2 ^ (m + 1) = (n / 2 % p) * 2 + n % 2 := by
      conv_lhs => rw [heq]
      exact (Nat.mul_add_mod_self_right _ _ _).trans (Nat.mod_eq_of_lt hlt)
    exact hdiv.symm

/-- Lossless round-trip: for `n < 2 ^ m`, `ofBinWord (binWord m n) = n`. -/
theorem ofBinWord_binWord {m n : ℕ} (hn : n < 2 ^ m) : ofBinWord (binWord m n) = n := by
  rw [ofBinWord_binWord_eq_mod, Nat.mod_eq_of_lt hn]

/-- Equality of $m$-bit words on `{n | n < 2 ^ m}`. -/
theorem binWord_eq_iff {m n₁ n₂ : ℕ} (h₁ : n₁ < 2 ^ m) (h₂ : n₂ < 2 ^ m) :
    binWord m n₁ = binWord m n₂ ↔ n₁ = n₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hval := congrArg ofBinWord h
  rwa [ofBinWord_binWord h₁, ofBinWord_binWord h₂] at hval

/-- Fixed-width binary encoding `binWord m` is injective on `{n : ℕ | n < 2 ^ m}`. -/
theorem binWord_injOn (m : ℕ) : Set.InjOn (binWord m) {n : ℕ | n < 2 ^ m} :=
  fun _ h₁ _ h₂ heq ↦ (binWord_eq_iff h₁ h₂).mp heq

/-- Distinct $m$-bit words cannot be prefixes of one another. -/
theorem not_binWord_prefix {m n₁ n₂ : ℕ} (h₁ : n₁ < 2 ^ m) (h₂ : n₂ < 2 ^ m)
    (hne : n₁ ≠ n₂) : ¬ (binWord m n₁ <+: binWord m n₂) := by
  intro ⟨t, ht⟩
  have hlen := congrArg List.length ht
  simp only [List.length_append, length_binWord] at hlen
  have ht0 : t = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst ht0
  rw [List.append_nil] at ht
  exact hne ((binWord_eq_iff h₁ h₂).mp ht)

/-! ### Base-2 ceiling logarithm bounds -/

/-- Every `k : ℕ` satisfies `k < 2 ^ Nat.clog 2 (k + 1)`. -/
theorem lt_two_pow_clog_succ (k : ℕ) : k < 2 ^ Nat.clog 2 (k + 1) :=
  Nat.lt_of_succ_le (Nat.le_pow_clog Nat.one_lt_two (k + 1))

/-- Every `k ≥ 1` satisfies `k - 1 < 2 ^ Nat.clog 2 k`. -/
theorem sub_one_lt_two_pow_clog {k : ℕ} (hk : 1 ≤ k) : k - 1 < 2 ^ Nat.clog 2 k := by
  have h := Nat.le_pow_clog Nat.one_lt_two k
  omega

end PaperLib.Nat

namespace PaperLib.Real

/-- For every `n ≥ 1`, `⌈Real.log n / Real.log 2⌉₊ = Nat.clog 2 n`. -/
theorem natCeil_log_div_log_two_eq_clog {n : ℕ} (hn : 1 ≤ n) :
    ⌈Real.log n / Real.log 2⌉₊ = Nat.clog 2 n := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnonneg : 0 ≤ Real.log n / Real.log 2 :=
    div_nonneg (Real.log_nonneg hn_ge1) hlog2_pos.le
  refine eq_of_forall_ge_iff fun k ↦ ?_
  rw [Nat.ceil_le, div_le_iff₀ hlog2_pos, Nat.clog_le_iff_le_pow Nat.one_lt_two]
  have hpow_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
  have hpow_eq : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by push_cast; rfl
  rw [← Real.log_pow, ← hpow_eq, Real.log_le_log_iff hn_pos hpow_pos, Nat.cast_le]

/-- Upper bound `(Nat.clog 2 n : ℝ) < Real.log n / Real.log 2 + 1` for `1 ≤ n`. -/
theorem natCeil_log_div_log_two_lt {n : ℕ} (hn : 1 ≤ n) :
    (Nat.clog 2 n : ℝ) < Real.log n / Real.log 2 + 1 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnonneg : 0 ≤ Real.log n / Real.log 2 :=
    div_nonneg (Real.log_nonneg hn_ge1) hlog2_pos.le
  rw [← natCeil_log_div_log_two_eq_clog hn]
  exact Nat.ceil_lt_add_one hnonneg

/-- Strict doubly-logarithmic header bound: for `2 ≤ L`,
`Nat.clog 2 (Nat.clog 2 L + 2) < Real.log (Real.log L / Real.log 2 + 2) / Real.log 2 + 1`. -/
theorem clog_two_clog_two_add_two_lt {L : ℕ} (hL : 2 ≤ L) :
    (Nat.clog 2 (Nat.clog 2 L + 2) : ℝ) <
      Real.log (Real.log L / Real.log 2 + 2) / Real.log 2 + 1 := by
  set k := Nat.clog 2 L
  have hk_pos : 0 < k := Nat.clog_pos Nat.one_lt_two (by omega)
  have hpred : 2 ^ (Nat.clog 2 (k + 2)).pred < k + 2 :=
    Nat.pow_pred_clog_lt_self 2 (by omega)
  have hm_pos : 0 < Nat.clog 2 (k + 2) := Nat.clog_pos Nat.one_lt_two (by omega)
  have hpow_le : 2 ^ Nat.clog 2 (k + 2) ≤ 2 * k + 2 := by
    have hm1 : (Nat.clog 2 (k + 2)).pred + 1 = Nat.clog 2 (k + 2) :=
      Nat.succ_pred_eq_of_pos hm_pos
    rw [← hm1, pow_succ]
    omega
  have hk_lt : (k : ℝ) < Real.log L / Real.log 2 + 1 :=
    natCeil_log_div_log_two_lt (by omega)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hx_pos : 0 < Real.log L / Real.log 2 + 2 := by
    have : 0 ≤ Real.log L / Real.log 2 :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L))) hlog2_pos.le
    linarith
  have h2_lt : ((2 ^ Nat.clog 2 (k + 2) : ℕ) : ℝ) < 2 * (Real.log L / Real.log 2 + 2) := by
    have h1 : ((2 ^ Nat.clog 2 (k + 2) : ℕ) : ℝ) ≤ (2 * k + 2 : ℝ) := by exact_mod_cast hpow_le
    linarith
  have hlog_lt := Real.log_lt_log (by positivity) h2_lt
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow,
    Real.log_mul (by norm_num) hx_pos.ne'] at hlog_lt
  rw [← sub_lt_iff_lt_add, lt_div_iff₀ hlog2_pos]
  linarith

end PaperLib.Real
