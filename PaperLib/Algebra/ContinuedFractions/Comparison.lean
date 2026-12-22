module

public import PaperLib.Algebra.ContinuedFractions.Evaluation

/-!
# Alternating Comparison, Möbius Monotonicity, and Hančl–Turek Difference Formulas

Establishes exact difference formulas, Möbius monotonicity/antitonicity by prefix parity,
alternating lexicographic ordering, cylinder bracketing, quantitative gap bounds, and sharpness
counterexamples for finite and infinite simple continued fractions built on
`PaperLib.Algebra.ContinuedFractions.Evaluation`.

## Main declarations

- **Prefix & successor updates**: `cfNumSeqInt_congr`, `cfNumSeq_congr`, `finEvalInt_congr`,
  `finEval_congr`, `cfDenSeq_update_succ_eq_add`, `cfNumSeqInt_update_succ_eq_add`,
  `finEvalInt_append_one_eq_update_succ`.
- **Möbius fold & real-tail comparison**: `continuant_append_singleton_eq_linear`,
  `finEvalTail_nonneg`, `finEvalTail_pos_of_ne_nil`, `foldr_gaussBranch_sub_foldr_gaussBranch`,
  `finEvalTail_append_singleton_sub`, `finEvalTail_lt_append_iff`, `finEvalTail_append_lt_iff`,
  `finEvalReal_cons_append_singleton_sub`, `strictMonoOn_finEvalReal_append_of_even`,
  `strictAntiOn_finEvalReal_append_of_odd`, `mobius_cf_sub`, `add_foldr_gaussBranch_sub`,
  `add_finEvalTail_append_real_sub` and parity `iff`s.
- **Finite comparison**: `finEvalList_append_singleton_sub`, `finEvalList_mem_Ico_of_even`,
  `finEvalList_mem_Ioc_of_odd`, `finEvalInt_sub_of_prefix_eq`, `finEvalInt_lt_iff_of_prefix_eq`,
  `finEval_lt_iff_of_prefix_eq`, `finEvalInt_update_lt_iff_of_even`,
  `finEvalInt_update_lt_iff_of_odd`, `abs_finEvalInt_update_succ_sub`,
  `finEvalInt_lt_finEvalInt_iff_even`, `finEval_lt_finEval_iff_even`.
- **Finite-vs-infinite & Hančl–Turek**: `finEvalInt_lt_infEvalInt_iff_even`,
  `infEvalInt_lt_finEvalInt_iff_odd`, `infEvalInt_mem_Ioo_of_even`, `infEvalInt_mem_Ioo_of_odd`,
  `infEvalInt_sub_finEvalInt_eq`, `one_div_lt_abs_infEvalInt_sub_finEvalInt`,
  `abs_infEvalInt_sub_finEvalInt_pred_bounds`, `infEvalInt_sub_at_one`,
  `infEvalInt_sub_of_prefix_eq`, `abs_infEvalInt_sub_of_prefix_eq`, `infEval_sub_of_prefix_eq`,
  `infEvalInt_lt_iff_of_prefix_eq`, `infEval_lt_iff_of_prefix_eq`,
  `abs_infEvalInt_sub_lt_of_prefix_eq`, `lt_abs_infEvalInt_sub_of_prefix_eq`,
  `one_div_lt_abs_infEvalInt_sub_of_dist_ge_two`.
- **Counterexamples & witnesses**: `counterexample_unshared_prefix_fin`,
  `counterexample_unshared_prefix_inf`, `prefix_extension_parity_witness`,
  `alternating_comparison_witness`.

## References

* Amanda Burcroff, Eric Winsor, *Generalized Lyndon Factorizations of Infinite Words*,
  arXiv:1905.04746 (2019) (source licensed under CC BY 4.0).
-/

public section

open Set

namespace GenContFract

private lemma abs_neg_one_pow_div {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {a d : K} (n : ℕ) (hd : 0 < d) : |(-1 : K) ^ n * a / d| = |a| / d := by
  rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hd]

private lemma sub_lt_of_even {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {a b s t d : K} {n : ℕ} (hd : 0 < d) (he : Even n) (h : a - b = (-1) ^ n * (s - t) / d) :
    a < b ↔ s < t := by
  rw [← sub_neg, h, he.neg_one_pow, one_mul, div_lt_iff₀ hd, zero_mul, sub_neg]

private lemma sub_le_of_even {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {a b s t d : K} {n : ℕ} (hd : 0 < d) (he : Even n) (h : a - b = (-1) ^ n * (s - t) / d) :
    a ≤ b ↔ s ≤ t := by
  rw [← sub_nonpos, h, he.neg_one_pow, one_mul, div_le_iff₀ hd, zero_mul, sub_nonpos]

private lemma sub_lt_of_odd {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {a b s t d : K} {n : ℕ} (hd : 0 < d) (ho : Odd n) (h : a - b = (-1) ^ n * (s - t) / d) :
    a < b ↔ t < s := by
  rw [← sub_neg, h, ho.neg_one_pow, neg_one_mul, neg_sub, div_lt_iff₀ hd, zero_mul, sub_neg]

private lemma sub_le_of_odd {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {a b s t d : K} {n : ℕ} (hd : 0 < d) (ho : Odd n) (h : a - b = (-1) ^ n * (s - t) / d) :
    a ≤ b ↔ t ≤ s := by
  rw [← sub_nonpos, h, ho.neg_one_pow, neg_one_mul, neg_sub, div_le_iff₀ hd, zero_mul, sub_nonpos]

private lemma map_range_congr {α : Type*} {f g : ℕ → α} {n : ℕ} (h : ∀ i < n, f i = g i) :
    (List.range n).map f = (List.range n).map g :=
  List.map_congr_left fun i hi ↦ h i (List.mem_range.mp hi)

private lemma map_range_add {α : Type*} (f : ℕ → α) (m d : ℕ) :
    (List.range (m + d)).map f = (List.range m).map f ++ (List.range d).map fun i ↦ f (m + i) := by
  induction d with | zero => simp | succ d ih =>
    rw [← Nat.add_assoc, List.range_succ, List.map_append, List.map_singleton, ih,
      List.range_succ, List.map_append, List.map_singleton, List.append_assoc]

private lemma mem_range_pos_real {a : ℕ → ℕ} {n : ℕ} (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) :
    ∀ x ∈ (List.range n).map (fun i ↦ (a (i + 1) : ℝ)), 0 < x := fun _ hx ↦ by
  rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
  exact Nat.cast_pos.mpr (ha (i + 1) (by omega) (by have := List.mem_range.mp hi; omega))

private lemma cfDenSeq_rpos {a : ℕ → ℕ} (ha : ∀ i, 1 ≤ i → 1 ≤ a i) (k : ℕ) :
    (0 : ℝ) < cfDenSeq a k := Nat.cast_pos.mpr (cfDenSeq_pos fun j hj _ ↦ ha j hj)

private lemma int_add_frac_lt {m n : ℤ} {s t : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (ht0 : 0 < t)
    (ht1 : t < 1) (hne : m ≠ n) : (m : ℝ) + s < (n : ℝ) + t ↔ m < n := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra hmn
    have h1 : (n : ℝ) + 1 ≤ m := by exact_mod_cast (by omega : n + 1 ≤ m)
    linarith
  · have h1 : (m : ℝ) + 1 ≤ n := by exact_mod_cast (by omega : m + 1 ≤ n)
    linarith

private lemma cq_bounds {a : ℕ → ℕ} (ha : ∀ i, 1 ≤ i → 1 ≤ a i) (n : ℕ) :
    (a n : ℝ) < infEvalInt (a n : ℤ) (fun i ↦ a (n + i)) ∧
      infEvalInt (a n : ℤ) (fun i ↦ a (n + i)) < (a n : ℝ) + 1 := by
  have ha' : ∀ i, 1 ≤ i → 1 ≤ a (n + i) := fun i hi ↦ ha (n + i) (by omega)
  rw [infEvalInt_eq_add (a n : ℤ) ha', Int.cast_natCast]
  exact ⟨by linarith [infEvalInt_zero_pos ha'], by linarith [infEvalInt_zero_lt_one ha']⟩

private lemma cq_pos {a : ℕ → ℕ} (ha : ∀ i, 1 ≤ i → 1 ≤ a i) {n : ℕ} (hn : 1 ≤ n) :
    0 < infEvalInt (a n : ℤ) (fun i ↦ a (n + i)) :=
  lt_trans (Nat.cast_pos.mpr (ha n hn)) (cq_bounds ha n).1

private lemma cfDenSeq_cast_rec (a : ℕ → ℕ) {n : ℕ} (hn : 2 ≤ n) :
    (cfDenSeq a n : ℝ) = (a n : ℝ) * cfDenSeq a (n - 1) + cfDenSeq a (n - 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega, cfDenSeq_add_two]
  push_cast; ring

/-! ### Prefix Congruence and Successor-Update Identities -/

section PrefixCongr
/-- `cfNumSeqInt a₀ a n` depends only on `a 1, …, a n`. -/
theorem cfNumSeqInt_congr (a₀ : ℤ) {a b : ℕ → ℕ} {n : ℕ}
    (h : ∀ j, 1 ≤ j → j ≤ n → a j = b j) : cfNumSeqInt a₀ a n = cfNumSeqInt a₀ b n := by
  rw [cfNumSeqInt_eq_continuant, cfNumSeqInt_eq_continuant]
  exact congrArg (fun u ↦ continuant (a₀ :: u))
    (map_range_congr fun i hi ↦ congrArg (Nat.cast : ℕ → ℤ) (h (i + 1) (by omega) (by omega)))

/-- `cfNumSeq a n` depends only on `a 0, a 1, …, a n`. -/
theorem cfNumSeq_congr {a b : ℕ → ℕ} {n : ℕ} (h0 : a 0 = b 0)
    (h : ∀ j, 1 ≤ j → j ≤ n → a j = b j) : cfNumSeq a n = cfNumSeq b n := by
  rw [cfNumSeq_eq_continuant, cfNumSeq_eq_continuant, h0,
    map_range_congr fun i hi ↦ h (i + 1) (by omega) (by omega)]

/-- `finEvalInt a₀ a n` depends only on `a 1, …, a n`. -/
theorem finEvalInt_congr (a₀ : ℤ) {a b : ℕ → ℕ} {n : ℕ}
    (h : ∀ j, 1 ≤ j → j ≤ n → a j = b j) : finEvalInt a₀ a n = finEvalInt a₀ b n := by
  rw [finEvalInt_def, finEvalInt_def, map_range_congr fun i hi ↦ h (i + 1) (by omega) (by omega)]

/-- `finEval a n` depends only on `a 0, a 1, …, a n`. -/
theorem finEval_congr {a b : ℕ → ℕ} {n : ℕ} (h0 : a 0 = b 0)
    (h : ∀ j, 1 ≤ j → j ≤ n → a j = b j) : finEval a n = finEval b n := by
  rw [finEval_def, finEval_def, h0]; exact finEvalInt_congr (b 0 : ℤ) h

/-- Incrementing `a n` by `1` adds `q_{n-1}(a)` to `q_n(a)` for all `1 ≤ n`. -/
theorem cfDenSeq_update_succ_eq_add (a : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) :
    cfDenSeq (Function.update a n (a n + 1)) n = cfDenSeq a n + cfDenSeq a (n - 1) := by
  rcases n with _ | _ | k
  · omega
  · simp
  · rw [cfDenSeq_add_two, Function.update_self,
      cfDenSeq_congr (b := a) (n := k + 1) fun j _ _ ↦ Function.update_of_ne (by omega) _ a,
      cfDenSeq_congr (b := a) (n := k) fun j _ _ ↦ Function.update_of_ne (by omega) _ a,
      cfDenSeq_add_two, Nat.add_sub_cancel]; ring

/-- Incrementing `a n` by `1` adds `p_{n-1}(a₀, a)` to `p_n(a₀, a)` for all `1 ≤ n`. -/
theorem cfNumSeqInt_update_succ_eq_add (a₀ : ℤ) (a : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) :
    cfNumSeqInt a₀ (Function.update a n (a n + 1)) n =
      cfNumSeqInt a₀ a n + cfNumSeqInt a₀ a (n - 1) := by
  rcases n with _ | _ | k
  · omega
  · simp; ring
  · rw [cfNumSeqInt_add_two, Function.update_self,
      cfNumSeqInt_congr a₀ (b := a) (n := k + 1) fun j _ _ ↦ Function.update_of_ne (by omega) _ a,
      cfNumSeqInt_congr a₀ (b := a) (n := k) fun j _ _ ↦ Function.update_of_ne (by omega) _ a,
      cfNumSeqInt_add_two, Nat.add_sub_cancel]; push_cast; ring

/-- When `a (n + 1) = 1` (`1 ≤ n`), `[a₀; a 1, …, a n, 1] = [a₀; a 1, …, a n + 1]`. -/
theorem finEvalInt_append_one_eq_update_succ (a₀ : ℤ) {a : ℕ → ℕ} {n : ℕ} (hn : 1 ≤ n)
    (h1 : a (n + 1) = 1) :
    finEvalInt a₀ a (n + 1) = finEvalInt a₀ (Function.update a n (a n + 1)) n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [finEvalInt_def, finEvalInt_def, List.range_succ, List.map_append, List.map_singleton,
    show (List.range (m + 1)).map (fun i ↦ a (i + 1)) ++ [a (m + 1 + 1)] =
      (List.range m).map (fun i ↦ a (i + 1)) ++ [a (m + 1), 1] by
        rw [List.range_succ, List.map_append, List.map_singleton, List.append_assoc,
          List.singleton_append, h1],
    show (List.range (m + 1)).map (fun i ↦ Function.update a (m + 1) (a (m + 1) + 1) (i + 1)) =
      (List.range m).map (fun i ↦ a (i + 1)) ++ [a (m + 1) + 1] by
        rw [List.range_succ, List.map_append, List.map_singleton, Function.update_self,
          map_range_congr fun i hi ↦ Function.update_of_ne (by omega) _ a],
    finEvalList_append_collapse]
end PrefixCongr

/-! ### Möbius Fold and Real-Tail Comparison -/

/-- Linear expansion of `continuant (l ++ [x])` over any commutative semiring (`l` may be `[]`). -/
theorem continuant_append_singleton_eq_linear {R : Type*} [CommSemiring R] (l : List R) (x : R) :
    continuant (l ++ [x]) = x * continuantMatrix l 0 0 + continuantMatrix l 0 1 := by
  rw [← continuantMatrix_zero_zero, continuantMatrix_append, continuantMatrix_singleton,
    Matrix.mul_apply, Fin.sum_univ_two]; simp [mul_comm]

section MobiusComparison
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
/-- Nonnegativity of `finEvalTail l` when all entries of `l` are strictly positive. -/
theorem finEvalTail_nonneg : ∀ {l : List K}, (∀ b ∈ l, 0 < b) → 0 ≤ finEvalTail l
  | [], _ => by simp
  | b :: _, h => by
    have hb := h b List.mem_cons_self
    have hr := finEvalTail_nonneg fun x hx ↦ h x (List.mem_cons_of_mem b hx)
    rw [finEvalTail_cons, gaussBranch_eq_inv]; exact inv_nonneg.mpr (by linarith)

/-- Strict positivity of `finEvalTail l` for every nonempty list `l` of positive entries. -/
theorem finEvalTail_pos_of_ne_nil :
    ∀ {l : List K}, l ≠ [] → (∀ b ∈ l, 0 < b) → 0 < finEvalTail l
  | [], hne, _ => absurd rfl hne
  | b :: _, _, h => by
    have hb := h b List.mem_cons_self
    have hr := finEvalTail_nonneg fun x hx ↦ h x (List.mem_cons_of_mem b hx)
    rw [finEvalTail_cons, gaussBranch_eq_inv]; exact inv_pos.mpr (by linarith)
section MobiusList
variable {l : List K} (hl : ∀ b ∈ l, 0 < b)
include hl
private lemma foldr_den_pos {u : K} (hu : 0 ≤ u) :
    0 < continuantMatrix l 0 0 + continuantMatrix l 0 1 * u :=
  add_pos_of_pos_of_nonneg (by simpa using continuant_pos_of_pos hl)
    (mul_nonneg (continuantMatrix_nonneg (fun x hx ↦ (hl x hx).le) 0 1) hu)

private lemma cont_app_pos {x : K} (hx : 0 < x) : 0 < continuant (l ++ [x]) :=
  continuant_pos_of_pos fun b hb ↦ (List.mem_append.mp hb).elim (hl b) fun h ↦
    by rwa [List.mem_singleton.mp h]

/-- Exact Möbius fold difference formula for `l.foldr gaussBranch`. -/
theorem foldr_gaussBranch_sub_foldr_gaussBranch {s t : K} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    l.foldr gaussBranch s - l.foldr gaussBranch t =
      (-1 : K) ^ l.length * (s - t) /
        ((continuantMatrix l 0 0 + continuantMatrix l 0 1 * s) *
          (continuantMatrix l 0 0 + continuantMatrix l 0 1 * t)) := by
  have hdet : continuantMatrix l 0 0 * continuantMatrix l 1 1 -
      continuantMatrix l 0 1 * continuantMatrix l 1 0 = (-1 : K) ^ l.length := by
    have h := det_continuantMatrix l; rwa [Matrix.det_fin_two] at h
  rw [foldr_gaussBranch_eq_div hl hs, foldr_gaussBranch_eq_div hl ht,
    div_sub_div _ _ (foldr_den_pos hl hs).ne' (foldr_den_pos hl ht).ne']
  congr 1; linear_combination (s - t) * hdet

/-- Strict and weak order preservation of `l.foldr gaussBranch` for even-length positive `l`. -/
theorem foldr_gaussBranch_lt_iff_of_even (he : Even l.length) {s t : K} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    l.foldr gaussBranch s < l.foldr gaussBranch t ↔ s < t :=
  sub_lt_of_even (mul_pos (foldr_den_pos hl hs) (foldr_den_pos hl ht)) he
    (foldr_gaussBranch_sub_foldr_gaussBranch hl hs ht)

/-- Weak order preservation of `l.foldr gaussBranch` for even-length positive `l`. -/
theorem foldr_gaussBranch_le_iff_of_even (he : Even l.length) {s t : K} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    l.foldr gaussBranch s ≤ l.foldr gaussBranch t ↔ s ≤ t :=
  sub_le_of_even (mul_pos (foldr_den_pos hl hs) (foldr_den_pos hl ht)) he
    (foldr_gaussBranch_sub_foldr_gaussBranch hl hs ht)

/-- Strict order reversal of `l.foldr gaussBranch` for odd-length positive `l`. -/
theorem foldr_gaussBranch_lt_iff_of_odd (ho : Odd l.length) {s t : K} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    l.foldr gaussBranch s < l.foldr gaussBranch t ↔ t < s :=
  sub_lt_of_odd (mul_pos (foldr_den_pos hl hs) (foldr_den_pos hl ht)) ho
    (foldr_gaussBranch_sub_foldr_gaussBranch hl hs ht)

/-- Weak order reversal of `l.foldr gaussBranch` for odd-length positive `l`. -/
theorem foldr_gaussBranch_le_iff_of_odd (ho : Odd l.length) {s t : K} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    l.foldr gaussBranch s ≤ l.foldr gaussBranch t ↔ t ≤ s :=
  sub_le_of_odd (mul_pos (foldr_den_pos hl hs) (foldr_den_pos hl ht)) ho
    (foldr_gaussBranch_sub_foldr_gaussBranch hl hs ht)

/-- **Exact difference formula for `finEvalTail (l ++ [x])`**. -/
theorem finEvalTail_append_singleton_sub {x y : K} (hx : 0 < x) (hy : 0 < y) :
    finEvalTail (l ++ [x]) - finEvalTail (l ++ [y]) =
      (-1 : K) ^ (l.length + 1) * (x - y) / (continuant (l ++ [x]) * continuant (l ++ [y])) := by
  have hdx := foldr_den_pos hl (inv_nonneg.mpr hx.le)
  have hdy := foldr_den_pos hl (inv_nonneg.mpr hy.le)
  have hkx : continuant (l ++ [x]) = x * (continuantMatrix l 0 0 + continuantMatrix l 0 1 * x⁻¹) :=
    by rw [continuant_append_singleton_eq_linear]; field_simp [hx.ne']
  have hky : continuant (l ++ [y]) = y * (continuantMatrix l 0 0 + continuantMatrix l 0 1 * y⁻¹) :=
    by rw [continuant_append_singleton_eq_linear]; field_simp [hy.ne']
  rw [finEvalTail_append, finEvalTail_append, finEvalTail_cons, finEvalTail_cons, finEvalTail_nil,
    gaussBranch_zero_right, gaussBranch_zero_right,
    foldr_gaussBranch_sub_foldr_gaussBranch hl (inv_nonneg.mpr hx.le) (inv_nonneg.mpr hy.le),
    hkx, hky, pow_succ]; field_simp [hx.ne', hy.ne', hdx.ne', hdy.ne']; ring

/-- Absolute difference formula for `finEvalTail (l ++ [x])`. -/
theorem abs_finEvalTail_append_singleton_sub {x y : K} (hx : 0 < x) (hy : 0 < y) :
    |finEvalTail (l ++ [x]) - finEvalTail (l ++ [y])| =
      |x - y| / (continuant (l ++ [x]) * continuant (l ++ [y])) := by
  rw [finEvalTail_append_singleton_sub hl hx hy,
    abs_neg_one_pow_div _ (mul_pos (cont_app_pos hl hx) (cont_app_pos hl hy))]

/-- Strict order preservation for `finEvalTail (l ++ [x])` at odd-length `l` (even slot). -/
theorem finEvalTail_append_singleton_lt_iff_of_odd (ho : Odd l.length) {x y : K} (hx : 0 < x)
    (hy : 0 < y) : finEvalTail (l ++ [x]) < finEvalTail (l ++ [y]) ↔ x < y :=
  sub_lt_of_even (mul_pos (cont_app_pos hl hx) (cont_app_pos hl hy)) ho.add_one
    (finEvalTail_append_singleton_sub hl hx hy)

/-- Weak order preservation for `finEvalTail (l ++ [x])` at odd-length `l` (even slot). -/
theorem finEvalTail_append_singleton_le_iff_of_odd (ho : Odd l.length) {x y : K} (hx : 0 < x)
    (hy : 0 < y) : finEvalTail (l ++ [x]) ≤ finEvalTail (l ++ [y]) ↔ x ≤ y :=
  sub_le_of_even (mul_pos (cont_app_pos hl hx) (cont_app_pos hl hy)) ho.add_one
    (finEvalTail_append_singleton_sub hl hx hy)

/-- Strict order reversal for `finEvalTail (l ++ [x])` at even-length `l` (odd slot). -/
theorem finEvalTail_append_singleton_lt_iff_of_even (he : Even l.length) {x y : K} (hx : 0 < x)
    (hy : 0 < y) : finEvalTail (l ++ [x]) < finEvalTail (l ++ [y]) ↔ y < x :=
  sub_lt_of_odd (mul_pos (cont_app_pos hl hx) (cont_app_pos hl hy)) he.add_one
    (finEvalTail_append_singleton_sub hl hx hy)

/-- Weak order reversal for `finEvalTail (l ++ [x])` at even-length `l` (odd slot). -/
theorem finEvalTail_append_singleton_le_iff_of_even (he : Even l.length) {x y : K} (hx : 0 < x)
    (hy : 0 < y) : finEvalTail (l ++ [x]) ≤ finEvalTail (l ++ [y]) ↔ y ≤ x :=
  sub_le_of_odd (mul_pos (cont_app_pos hl hx) (cont_app_pos hl hy)) he.add_one
    (finEvalTail_append_singleton_sub hl hx hy)

/-- Appending any nonempty positive tail `v` increases `finEvalTail l` iff `Even l.length`. -/
theorem finEvalTail_lt_append_iff {v : List K} (hvne : v ≠ []) (hv : ∀ c ∈ v, 0 < c) :
    finEvalTail l < finEvalTail (l ++ v) ↔ Even l.length := by
  have hs := finEvalTail_pos_of_ne_nil hvne hv
  rw [finEvalTail_append]; conv_lhs => lhs; rw [finEvalTail_eq_foldr]
  rcases Nat.even_or_odd l.length with he | ho
  · simp [he, foldr_gaussBranch_lt_iff_of_even hl he le_rfl hs.le, hs]
  · simp [Nat.not_even_iff_odd.mpr ho, foldr_gaussBranch_lt_iff_of_odd hl ho le_rfl hs.le,
      not_lt_of_gt hs]

/-- Appending any nonempty positive tail `v` decreases `finEvalTail l` iff `Odd l.length`. -/
theorem finEvalTail_append_lt_iff {v : List K} (hvne : v ≠ []) (hv : ∀ c ∈ v, 0 < c) :
    finEvalTail (l ++ v) < finEvalTail l ↔ Odd l.length := by
  have hs := finEvalTail_pos_of_ne_nil hvne hv
  rw [finEvalTail_append]; conv_lhs => rhs; rw [finEvalTail_eq_foldr]
  rcases Nat.even_or_odd l.length with he | ho
  · simp [Nat.not_odd_iff_even.mpr he, foldr_gaussBranch_lt_iff_of_even hl he hs.le le_rfl,
      not_lt_of_gt hs]
  · simp [ho, foldr_gaussBranch_lt_iff_of_odd hl ho hs.le le_rfl, hs]
end MobiusList
end MobiusComparison

/-- Exact difference formula for `finEvalReal (h :: (l ++ [x]))`. -/
theorem finEvalReal_cons_append_singleton_sub (h : ℝ) {l : List ℝ} (hl : ∀ b ∈ l, 0 < b)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    finEvalReal (h :: (l ++ [x])) - finEvalReal (h :: (l ++ [y])) =
      (-1 : ℝ) ^ (l.length + 1) * (x - y) / (continuant (l ++ [x]) * continuant (l ++ [y])) := by
  simp only [finEvalReal_cons, add_sub_add_left_eq_sub]
  exact finEvalTail_append_singleton_sub hl hx hy

/-- For even-length `p : List ℝ` (`0 < b` on `p.tail`), `finEvalReal (p ++ [x])` preserves `<`. -/
theorem finEvalReal_append_singleton_lt_iff_of_even {p : List ℝ} (hp : ∀ b ∈ p.tail, 0 < b)
    (he : Even p.length) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    finEvalReal (p ++ [x]) < finEvalReal (p ++ [y]) ↔ x < y := by
  cases p with | nil => simp | cons h l =>
    simpa [List.cons_append, finEvalReal_cons] using finEvalTail_append_singleton_lt_iff_of_odd
      (by simpa using hp) (Nat.not_even_iff_odd.mp (Nat.even_add_one.mp (by simpa using he))) hx hy

/-- For even-length `p : List ℝ` (`0 < b` on `p.tail`), `finEvalReal (p ++ [x])` preserves `≤`. -/
theorem finEvalReal_append_singleton_le_iff_of_even {p : List ℝ} (hp : ∀ b ∈ p.tail, 0 < b)
    (he : Even p.length) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    finEvalReal (p ++ [x]) ≤ finEvalReal (p ++ [y]) ↔ x ≤ y := by
  cases p with | nil => simp | cons h l =>
    simpa [List.cons_append, finEvalReal_cons] using finEvalTail_append_singleton_le_iff_of_odd
      (by simpa using hp) (Nat.not_even_iff_odd.mp (Nat.even_add_one.mp (by simpa using he))) hx hy

/-- For odd-length `p : List ℝ` (`0 < b` on `p.tail`), `finEvalReal (p ++ [x])` reverses `<`. -/
theorem finEvalReal_append_singleton_lt_iff_of_odd {p : List ℝ} (hp : ∀ b ∈ p.tail, 0 < b)
    (ho : Odd p.length) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    finEvalReal (p ++ [x]) < finEvalReal (p ++ [y]) ↔ y < x := by
  cases p with | nil => exact absurd ho (by simp) | cons h l =>
    simpa [List.cons_append, finEvalReal_cons] using finEvalTail_append_singleton_lt_iff_of_even
      (by simpa using hp) (Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp (by simpa using ho))) hx hy

/-- For odd-length `p : List ℝ` (`0 < b` on `p.tail`), `finEvalReal (p ++ [x])` reverses `≤`. -/
theorem finEvalReal_append_singleton_le_iff_of_odd {p : List ℝ} (hp : ∀ b ∈ p.tail, 0 < b)
    (ho : Odd p.length) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    finEvalReal (p ++ [x]) ≤ finEvalReal (p ++ [y]) ↔ y ≤ x := by
  cases p with | nil => exact absurd ho (by simp) | cons h l =>
    simpa [List.cons_append, finEvalReal_cons] using finEvalTail_append_singleton_le_iff_of_even
      (by simpa using hp) (Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp (by simpa using ho))) hx hy

/-- On `Ioi 0`, `x ↦ finEvalReal (p ++ [x])` is strictly increasing when `Even p.length`. -/
theorem strictMonoOn_finEvalReal_append_of_even {p : List ℝ} (hp : ∀ b ∈ p.tail, 0 < b)
    (he : Even p.length) : StrictMonoOn (fun x ↦ finEvalReal (p ++ [x])) (Ioi 0) :=
  fun _ hx _ hy hxy ↦ (finEvalReal_append_singleton_lt_iff_of_even hp he hx hy).mpr hxy

/-- On `Ioi 0`, `x ↦ finEvalReal (p ++ [x])` is strictly decreasing when `Odd p.length`. -/
theorem strictAntiOn_finEvalReal_append_of_odd {p : List ℝ} (hp : ∀ b ∈ p.tail, 0 < b)
    (ho : Odd p.length) : StrictAntiOn (fun x ↦ finEvalReal (p ++ [x])) (Ioi 0) :=
  fun _ hx _ hy hxy ↦ (finEvalReal_append_singleton_lt_iff_of_odd hp ho hy hx).mpr hxy

/-- Appending a nonempty positive tail `v` increases `finEvalReal (h :: l)` iff `Even l.length`. -/
theorem finEvalReal_cons_lt_append_iff (h : ℝ) {l v : List ℝ} (hl : ∀ b ∈ l, 0 < b)
    (hvne : v ≠ []) (hv : ∀ c ∈ v, 0 < c) :
    finEvalReal (h :: l) < finEvalReal (h :: (l ++ v)) ↔ Even l.length := by
  simpa [finEvalReal_cons] using finEvalTail_lt_append_iff hl hvne hv

/-- **Algebraic Möbius ratio difference identity** (`2 ≤ n`). -/
theorem mobius_cf_sub (a₀ : ℤ) (a : ℕ → ℕ) {n : ℕ} (hn : 2 ≤ n) {x y : ℝ}
    (hx : x * cfDenSeq a (n - 1) + cfDenSeq a (n - 2) ≠ 0)
    (hy : y * cfDenSeq a (n - 1) + cfDenSeq a (n - 2) ≠ 0) :
    (x * cfNumSeqInt a₀ a (n - 1) + cfNumSeqInt a₀ a (n - 2)) /
        (x * cfDenSeq a (n - 1) + cfDenSeq a (n - 2)) -
      (y * cfNumSeqInt a₀ a (n - 1) + cfNumSeqInt a₀ a (n - 2)) /
        (y * cfDenSeq a (n - 1) + cfDenSeq a (n - 2)) =
      (-1 : ℝ) ^ n * (x - y) / ((x * cfDenSeq a (n - 1) + cfDenSeq a (n - 2)) *
        (y * cfDenSeq a (n - 1) + cfDenSeq a (n - 2))) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega] at hx hy ⊢
  have hcas : (cfNumSeqInt a₀ a k : ℝ) * cfDenSeq a (k + 1) -
      (cfNumSeqInt a₀ a (k + 1) : ℝ) * cfDenSeq a k = (-1 : ℝ) ^ (k + 1) := by
    exact_mod_cast cfNumSeqInt_mul_cfDenSeq_sub a₀ a k
  rw [div_sub_div _ _ hx hy]; congr 1; rw [pow_succ]; linear_combination -(x - y) * hcas

/-- Exact difference for `a₀ + [a 1, …, a n].foldr gaussBranch s` (`1 ≤ n`, `s, t ≥ 0`). -/
theorem add_foldr_gaussBranch_sub (a₀ : ℤ) {a : ℕ → ℕ} {n : ℕ} (hn : 1 ≤ n)
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ((a₀ : ℝ) + ((List.range n).map fun i ↦ (a (i + 1) : ℝ)).foldr gaussBranch s) -
      ((a₀ : ℝ) + ((List.range n).map fun i ↦ (a (i + 1) : ℝ)).foldr gaussBranch t) =
      (-1 : ℝ) ^ n * (s - t) / (((cfDenSeq a n : ℝ) + s * cfDenSeq a (n - 1)) *
        ((cfDenSeq a n : ℝ) + t * cfDenSeq a (n - 1))) := by
  have hq : (0 : ℝ) < cfDenSeq a n := Nat.cast_pos.mpr (cfDenSeq_pos ha)
  have hds : (cfDenSeq a n : ℝ) + s * cfDenSeq a (n - 1) ≠ 0 := by positivity
  have hdt : (cfDenSeq a n : ℝ) + t * cfDenSeq a (n - 1) ≠ 0 := by positivity
  rw [add_foldr_gaussBranch_eq_mobius a₀ hn ha hs, add_foldr_gaussBranch_eq_mobius a₀ hn ha ht,
    div_sub_div _ _ hds hdt]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; rw [Nat.add_sub_cancel] at hds hdt ⊢
  have hcas : (cfNumSeqInt a₀ a k : ℝ) * cfDenSeq a (k + 1) -
      (cfNumSeqInt a₀ a (k + 1) : ℝ) * cfDenSeq a k = (-1 : ℝ) ^ (k + 1) := by
    exact_mod_cast cfNumSeqInt_mul_cfDenSeq_sub a₀ a k
  congr 1; linear_combination (s - t) * hcas

/-- **Exact difference formula for `ℕ`-prefix with positive real tail (`2 ≤ n`)**. -/
theorem add_finEvalTail_append_real_sub (a₀ : ℤ) {a : ℕ → ℕ} {n : ℕ} (hn : 2 ≤ n)
    (ha : ∀ j, 1 ≤ j → j ≤ n - 1 → 1 ≤ a j) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ((a₀ : ℝ) + finEvalTail (((List.range (n - 1)).map fun i ↦ (a (i + 1) : ℝ)) ++ [x])) -
      ((a₀ : ℝ) + finEvalTail (((List.range (n - 1)).map fun i ↦ (a (i + 1) : ℝ)) ++ [y])) =
      (-1 : ℝ) ^ n * (x - y) / ((x * cfDenSeq a (n - 1) + cfDenSeq a (n - 2)) *
        (y * cfDenSeq a (n - 1) + cfDenSeq a (n - 2))) := by
  have hq : (0 : ℝ) < cfDenSeq a (n - 1) := Nat.cast_pos.mpr (cfDenSeq_pos ha)
  rw [add_finEvalTail_append_real_eq_mobius a₀ hn ha hx,
    add_finEvalTail_append_real_eq_mobius a₀ hn ha hy]
  exact mobius_cf_sub a₀ a hn (by positivity) (by positivity)

/-- Absolute difference formula for `ℕ`-prefix with positive real tail (`2 ≤ n`). -/
theorem abs_add_finEvalTail_append_real_sub (a₀ : ℤ) {a : ℕ → ℕ} {n : ℕ} (hn : 2 ≤ n)
    (ha : ∀ j, 1 ≤ j → j ≤ n - 1 → 1 ≤ a j) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    |((a₀ : ℝ) + finEvalTail (((List.range (n - 1)).map fun i ↦ (a (i + 1) : ℝ)) ++ [x])) -
      ((a₀ : ℝ) + finEvalTail (((List.range (n - 1)).map fun i ↦ (a (i + 1) : ℝ)) ++ [y]))| =
      |x - y| / ((x * cfDenSeq a (n - 1) + cfDenSeq a (n - 2)) *
        (y * cfDenSeq a (n - 1) + cfDenSeq a (n - 2))) := by
  have hq : (0 : ℝ) < cfDenSeq a (n - 1) := Nat.cast_pos.mpr (cfDenSeq_pos ha)
  rw [add_finEvalTail_append_real_sub a₀ hn ha hx hy, abs_neg_one_pow_div _ (by positivity)]

private lemma odd_map_range_pred {a : ℕ → ℕ} {n : ℕ} (hn : 1 ≤ n) (he : Even n) :
    Odd ((List.range (n - 1)).map fun i ↦ (a (i + 1) : ℝ)).length := by
  rw [List.length_map, List.length_range]; obtain ⟨k, hk⟩ := he; exact ⟨k - 1, by omega⟩

private lemma even_map_range_pred {a : ℕ → ℕ} {n : ℕ} (ho : Odd n) :
    Even ((List.range (n - 1)).map fun i ↦ (a (i + 1) : ℝ)).length := by
  rw [List.length_map, List.length_range]; obtain ⟨k, hk⟩ := ho; exact ⟨k, by omega⟩
section NatPrefixRealTail
variable (a₀ : ℤ) {a : ℕ → ℕ} {n : ℕ}
variable (ha : ∀ j, 1 ≤ j → j ≤ n - 1 → 1 ≤ a j) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
include ha hx hy
/-- Strict order preservation for `ℕ`-prefix with positive real tail at even `n ≥ 1`. -/
theorem add_finEvalTail_append_real_lt_iff_of_even (hn : 1 ≤ n) (he : Even n) :
    (a₀ : ℝ) + finEvalTail (((List.range (n - 1)).map fun i ↦ (a (i + 1) : ℝ)) ++ [x]) <
      (a₀ : ℝ) + finEvalTail (((List.range (n - 1)).map fun i ↦ (a (i + 1) : ℝ)) ++ [y]) ↔
      x < y := by
  rw [add_lt_add_iff_left]
  exact finEvalTail_append_singleton_lt_iff_of_odd (mem_range_pos_real ha)
    (odd_map_range_pred hn he) hx hy

/-- Weak order preservation for `ℕ`-prefix with positive real tail at even `n ≥ 1`. -/
theorem add_finEvalTail_append_real_le_iff_of_even (hn : 1 ≤ n) (he : Even n) :
    (a₀ : ℝ) + finEvalTail (((List.range (n - 1)).map fun i ↦ (a (i + 1) : ℝ)) ++ [x]) ≤
      (a₀ : ℝ) + finEvalTail (((List.range (n - 1)).map fun i ↦ (a (i + 1) : ℝ)) ++ [y]) ↔
      x ≤ y := by
  rw [add_le_add_iff_left]
  exact finEvalTail_append_singleton_le_iff_of_odd (mem_range_pos_real ha)
    (odd_map_range_pred hn he) hx hy

/-- Strict order reversal for `ℕ`-prefix with positive real tail at odd `n`. -/
theorem add_finEvalTail_append_real_lt_iff_of_odd (ho : Odd n) :
    (a₀ : ℝ) + finEvalTail (((List.range (n - 1)).map fun i ↦ (a (i + 1) : ℝ)) ++ [x]) <
      (a₀ : ℝ) + finEvalTail (((List.range (n - 1)).map fun i ↦ (a (i + 1) : ℝ)) ++ [y]) ↔
      y < x := by
  rw [add_lt_add_iff_left]
  exact finEvalTail_append_singleton_lt_iff_of_even (mem_range_pos_real ha)
    (even_map_range_pred ho) hx hy

/-- Weak order reversal for `ℕ`-prefix with positive real tail at odd `n`. -/
theorem add_finEvalTail_append_real_le_iff_of_odd (ho : Odd n) :
    (a₀ : ℝ) + finEvalTail (((List.range (n - 1)).map fun i ↦ (a (i + 1) : ℝ)) ++ [x]) ≤
      (a₀ : ℝ) + finEvalTail (((List.range (n - 1)).map fun i ↦ (a (i + 1) : ℝ)) ++ [y]) ↔
      y ≤ x := by
  rw [add_le_add_iff_left]
  exact finEvalTail_append_singleton_le_iff_of_even (mem_range_pos_real ha)
    (even_map_range_pred ho) hx hy
end NatPrefixRealTail

/-! ### Finite Continued-Fraction Comparison (`finEvalList`, `finEvalInt`, `finEval`) -/

section FinComparison
private lemma mem_map_cast_pos {l : List ℕ} (hl : ∀ b ∈ l, 1 ≤ b) :
    ∀ x ∈ l.map (Nat.cast : ℕ → ℝ), (0 : ℝ) < x := fun _ hx ↦ by
  rcases List.mem_map.mp hx with ⟨b, hb, rfl⟩; exact Nat.cast_pos.mpr (hl b hb)

private lemma cast_cont_real (l : List ℕ) :
    ((continuant l : ℕ) : ℝ) = continuant (l.map (Nat.cast : ℕ → ℝ)) := by
  simpa [Function.comp_def] using map_continuant (Nat.castRingHom ℝ) l

private lemma finEvalTail_map_le_one {v : List ℕ} (hv : ∀ d ∈ v, 1 ≤ d) :
    finEvalTail (v.map (Nat.cast : ℕ → ℝ)) ≤ 1 := by
  cases v with | nil => simp | cons d _ =>
    have hd : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr (hv d List.mem_cons_self)
    have hr := finEvalTail_nonneg (mem_map_cast_pos fun x hx ↦ hv x (List.mem_cons_of_mem d hx))
    rw [List.map_cons, finEvalTail_cons, gaussBranch_eq_inv]
    exact inv_le_one_of_one_le₀ (by linarith)

private lemma finEvalList_append_cons_eq (a₀ : ℤ) (l : List ℕ) (c : ℕ) (v : List ℕ) :
    finEvalList a₀ (l ++ c :: v) = (a₀ : ℝ) + finEvalTail (l.map (Nat.cast : ℕ → ℝ) ++
      [(c : ℝ) + finEvalTail (v.map (Nat.cast : ℕ → ℝ))]) := by
  rw [finEvalList_def, List.map_append, List.map_cons, finEvalTail_append, finEvalTail_append,
    finEvalTail_cons, finEvalTail_cons, finEvalTail_nil, gaussBranch_zero_right, gaussBranch_eq_inv]

section FinEvalListComp
variable (a₀ : ℤ) {l : List ℕ} (hl : ∀ b ∈ l, 1 ≤ b)
include hl
/-- Exact difference formula for `finEvalList a₀ (l ++ [c]) - finEvalList a₀ (l ++ [d])`. -/
theorem finEvalList_append_singleton_sub {c d : ℕ} (hc : 1 ≤ c) (hd : 1 ≤ d) :
    finEvalList a₀ (l ++ [c]) - finEvalList a₀ (l ++ [d]) =
      (-1 : ℝ) ^ (l.length + 1) * ((c : ℝ) - d) /
        (((continuant (l ++ [c]) : ℕ) : ℝ) * ((continuant (l ++ [d]) : ℕ) : ℝ)) := by
  have hcc : continuant (l.map (Nat.cast : ℕ → ℝ) ++ [(c : ℝ)]) =
      ((continuant (l ++ [c]) : ℕ) : ℝ) := by
    rw [cast_cont_real, List.map_append, List.map_singleton]
  have hcd : continuant (l.map (Nat.cast : ℕ → ℝ) ++ [(d : ℝ)]) =
      ((continuant (l ++ [d]) : ℕ) : ℝ) := by
    rw [cast_cont_real, List.map_append, List.map_singleton]
  rw [finEvalList_def, finEvalList_def, add_sub_add_left_eq_sub, List.map_append, List.map_append,
    List.map_singleton, List.map_singleton,
    finEvalTail_append_singleton_sub (mem_map_cast_pos hl) (Nat.cast_pos.mpr hc)
      (Nat.cast_pos.mpr hd), List.length_map, hcc, hcd]

/-- Convenience comparison for even prefix `l`: `[a₀; l, c + 1] < [a₀; l, c]`. -/
theorem finEvalList_append_succ_lt_of_even (he : Even l.length) {c : ℕ} (hc : 1 ≤ c) :
    finEvalList a₀ (l ++ [c + 1]) < finEvalList a₀ (l ++ [c]) := by
  rw [finEvalList_def, finEvalList_def, add_lt_add_iff_left, List.map_append, List.map_append,
    List.map_singleton, List.map_singleton]
  exact (finEvalTail_append_singleton_lt_iff_of_even (mem_map_cast_pos hl) (by simpa using he)
    (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr hc)).mpr (by exact_mod_cast Nat.lt_succ_self c)

/-- Convenience comparison for odd prefix `l`: `[a₀; l, c] < [a₀; l, c + 1]`. -/
theorem finEvalList_append_lt_succ_of_odd (ho : Odd l.length) {c : ℕ} (hc : 1 ≤ c) :
    finEvalList a₀ (l ++ [c]) < finEvalList a₀ (l ++ [c + 1]) := by
  rw [finEvalList_def, finEvalList_def, add_lt_add_iff_left, List.map_append, List.map_append,
    List.map_singleton, List.map_singleton]
  exact (finEvalTail_append_singleton_lt_iff_of_odd (mem_map_cast_pos hl) (by simpa using ho)
    (Nat.cast_pos.mpr hc) (Nat.cast_pos.mpr (by omega))).mpr (by exact_mod_cast Nat.lt_succ_self c)

/-- Appending any nonempty positive tail `v` increases `finEvalList a₀ l` iff `Even l.length`. -/
theorem finEvalList_lt_append_iff {v : List ℕ} (hvne : v ≠ []) (hv : ∀ d ∈ v, 1 ≤ d) :
    finEvalList a₀ l < finEvalList a₀ (l ++ v) ↔ Even l.length := by
  rw [finEvalList_def, finEvalList_def, add_lt_add_iff_left, List.map_append]
  simpa using finEvalTail_lt_append_iff (mem_map_cast_pos hl) (by simpa using hvne)
    (mem_map_cast_pos hv)

/-- Sharp `Ico` sandwich for extending even-length `l` with `c :: v` (`v ≠ []`). -/
theorem finEvalList_mem_Ico_of_even (he : Even l.length) {c : ℕ} (hc : 1 ≤ c) {v : List ℕ}
    (hvne : v ≠ []) (hv : ∀ d ∈ v, 1 ≤ d) :
    finEvalList a₀ (l ++ [c + 1]) ≤ finEvalList a₀ (l ++ c :: v) ∧
      finEvalList a₀ (l ++ c :: v) < finEvalList a₀ (l ++ [c]) := by
  have htv0 := finEvalTail_pos_of_ne_nil (by simpa using hvne) (mem_map_cast_pos hv)
  have htv1 := finEvalTail_map_le_one hv; have hc0 : (0 : ℝ) < c := Nat.cast_pos.mpr hc
  have he' : Even (l.map (Nat.cast : ℕ → ℝ)).length := by simpa using he
  rw [finEvalList_append_cons_eq a₀ l c v, finEvalList_def, finEvalList_def]
  simp only [List.map_append, List.map_singleton, Nat.cast_add, Nat.cast_one, add_le_add_iff_left,
    add_lt_add_iff_left]
  exact ⟨(finEvalTail_append_singleton_le_iff_of_even (mem_map_cast_pos hl) he'
      (by linarith) (by linarith)).mpr (by linarith),
    (finEvalTail_append_singleton_lt_iff_of_even (mem_map_cast_pos hl) he'
      (by linarith) hc0).mpr (by linarith)⟩

/-- Sharp `Ioc` sandwich for extending odd-length `l` with `c :: v` (`v ≠ []`). -/
theorem finEvalList_mem_Ioc_of_odd (ho : Odd l.length) {c : ℕ} (hc : 1 ≤ c) {v : List ℕ}
    (hvne : v ≠ []) (hv : ∀ d ∈ v, 1 ≤ d) :
    finEvalList a₀ (l ++ [c]) < finEvalList a₀ (l ++ c :: v) ∧
      finEvalList a₀ (l ++ c :: v) ≤ finEvalList a₀ (l ++ [c + 1]) := by
  have htv0 := finEvalTail_pos_of_ne_nil (by simpa using hvne) (mem_map_cast_pos hv)
  have htv1 := finEvalTail_map_le_one hv; have hc0 : (0 : ℝ) < c := Nat.cast_pos.mpr hc
  have ho' : Odd (l.map (Nat.cast : ℕ → ℝ)).length := by simpa using ho
  rw [finEvalList_append_cons_eq a₀ l c v, finEvalList_def, finEvalList_def]
  simp only [List.map_append, List.map_singleton, Nat.cast_add, Nat.cast_one, add_le_add_iff_left,
    add_lt_add_iff_left]
  exact ⟨(finEvalTail_append_singleton_lt_iff_of_odd (mem_map_cast_pos hl) ho'
      hc0 (by linarith)).mpr (by linarith),
    (finEvalTail_append_singleton_le_iff_of_odd (mem_map_cast_pos hl) ho'
      (by linarith) (by linarith)).mpr (by linarith)⟩
end FinEvalListComp

section FinEvalIntSameLen
variable (a₀ : ℤ) {a b : ℕ → ℕ} {n : ℕ} (hn : 1 ≤ n)
variable (hpre : ∀ k, 1 ≤ k → k < n → a k = b k)
variable (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) (hb : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ b j)
include hn hpre ha hb
/-- **Exact same-length finite difference formula** (`1 ≤ n`, shared prefix `1 ≤ k < n`). -/
theorem finEvalInt_sub_of_prefix_eq :
    finEvalInt a₀ a n - finEvalInt a₀ b n =
      (-1 : ℝ) ^ n * ((a n : ℝ) - b n) / ((cfDenSeq a n : ℝ) * cfDenSeq b n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h1 : (List.range (m + 1)).map (fun i ↦ a (i + 1)) =
      (List.range m).map (fun i ↦ a (i + 1)) ++ [a (m + 1)] := by
    rw [List.range_succ, List.map_append, List.map_singleton]
  have h2 : (List.range (m + 1)).map (fun i ↦ b (i + 1)) =
      (List.range m).map (fun i ↦ a (i + 1)) ++ [b (m + 1)] := by
    rw [List.range_succ, List.map_append, List.map_singleton,
      map_range_congr fun i hi ↦ (hpre (i + 1) (by omega) (by omega)).symm]
  have hpp : ∀ c ∈ (List.range m).map (fun i ↦ a (i + 1)), 1 ≤ c := fun _ hc ↦ by
    rcases List.mem_map.mp hc with ⟨i, hi, rfl⟩
    exact ha (i + 1) (by omega) (by have := List.mem_range.mp hi; omega)
  rw [finEvalInt_def, finEvalInt_def, h1, h2,
    finEvalList_append_singleton_sub a₀ hpp (ha (m + 1) (by omega) le_rfl)
      (hb (m + 1) (by omega) le_rfl), List.length_map, List.length_range,
    ← h1, ← h2, cfDenSeq_eq_continuant, cfDenSeq_eq_continuant]

/-- Absolute same-length finite difference formula (`1 ≤ n`, shared prefix). -/
theorem abs_finEvalInt_sub_of_prefix_eq :
    |finEvalInt a₀ a n - finEvalInt a₀ b n| =
      |(a n : ℝ) - b n| / ((cfDenSeq a n : ℝ) * cfDenSeq b n) := by
  have hp := mul_pos (Nat.cast_pos (α := ℝ).mpr (cfDenSeq_pos ha))
    (Nat.cast_pos (α := ℝ).mpr (cfDenSeq_pos hb))
  rw [finEvalInt_sub_of_prefix_eq a₀ hn hpre ha hb, abs_neg_one_pow_div _ hp]

/-- Strict order preservation for `finEvalInt a₀` at even `n ≥ 1` with shared prefix. -/
theorem finEvalInt_lt_iff_of_prefix_eq_even (he : Even n) :
    finEvalInt a₀ a n < finEvalInt a₀ b n ↔ a n < b n := by
  have hp := mul_pos (Nat.cast_pos (α := ℝ).mpr (cfDenSeq_pos ha))
    (Nat.cast_pos (α := ℝ).mpr (cfDenSeq_pos hb))
  simpa only [Nat.cast_lt] using sub_lt_of_even hp he (finEvalInt_sub_of_prefix_eq a₀ hn hpre ha hb)

/-- Weak order preservation for `finEvalInt a₀` at even `n ≥ 1` with shared prefix. -/
theorem finEvalInt_le_iff_of_prefix_eq_even (he : Even n) :
    finEvalInt a₀ a n ≤ finEvalInt a₀ b n ↔ a n ≤ b n := by
  have hp := mul_pos (Nat.cast_pos (α := ℝ).mpr (cfDenSeq_pos ha))
    (Nat.cast_pos (α := ℝ).mpr (cfDenSeq_pos hb))
  simpa only [Nat.cast_le] using sub_le_of_even hp he (finEvalInt_sub_of_prefix_eq a₀ hn hpre ha hb)

/-- Strict order reversal for `finEvalInt a₀` at odd `n ≥ 1` with shared prefix. -/
theorem finEvalInt_lt_iff_of_prefix_eq_odd (ho : Odd n) :
    finEvalInt a₀ a n < finEvalInt a₀ b n ↔ b n < a n := by
  have hp := mul_pos (Nat.cast_pos (α := ℝ).mpr (cfDenSeq_pos ha))
    (Nat.cast_pos (α := ℝ).mpr (cfDenSeq_pos hb))
  simpa only [Nat.cast_lt] using sub_lt_of_odd hp ho (finEvalInt_sub_of_prefix_eq a₀ hn hpre ha hb)

/-- Weak order reversal for `finEvalInt a₀` at odd `n ≥ 1` with shared prefix. -/
theorem finEvalInt_le_iff_of_prefix_eq_odd (ho : Odd n) :
    finEvalInt a₀ a n ≤ finEvalInt a₀ b n ↔ b n ≤ a n := by
  have hp := mul_pos (Nat.cast_pos (α := ℝ).mpr (cfDenSeq_pos ha))
    (Nat.cast_pos (α := ℝ).mpr (cfDenSeq_pos hb))
  simpa only [Nat.cast_le] using sub_le_of_odd hp ho (finEvalInt_sub_of_prefix_eq a₀ hn hpre ha hb)

/-- Combined same-length comparison for `finEvalInt a₀` (`1 ≤ n`, shared prefix). -/
theorem finEvalInt_lt_iff_of_prefix_eq :
    finEvalInt a₀ a n < finEvalInt a₀ b n ↔ (Even n ∧ a n < b n) ∨ (Odd n ∧ b n < a n) := by
  rcases Nat.even_or_odd n with he | ho
  · simp [he, Nat.not_odd_iff_even.mpr he, finEvalInt_lt_iff_of_prefix_eq_even a₀ hn hpre ha hb he]
  · simp [ho, Nat.not_even_iff_odd.mpr ho, finEvalInt_lt_iff_of_prefix_eq_odd a₀ hn hpre ha hb ho]
end FinEvalIntSameLen

/-- Exact same-length difference formula for `finEval` for all `n : ℕ` (`n = 0` included). -/
theorem finEval_sub_of_prefix_eq {a b : ℕ → ℕ} {n : ℕ} (hpre : ∀ k, k < n → a k = b k)
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) (hb : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ b j) :
    finEval a n - finEval b n =
      (-1 : ℝ) ^ n * ((a n : ℝ) - b n) / ((cfDenSeq a n : ℝ) * cfDenSeq b n) := by
  cases n with | zero => simp [finEval_def] | succ m =>
    rw [finEval_def, finEval_def, hpre 0 (Nat.zero_lt_succ m)]
    exact finEvalInt_sub_of_prefix_eq (b 0 : ℤ) (Nat.succ_pos m) (fun k _ hk ↦ hpre k hk) ha hb

/-- Combined same-length comparison for `finEval` for all `n : ℕ` (`n = 0` included). -/
theorem finEval_lt_iff_of_prefix_eq {a b : ℕ → ℕ} {n : ℕ} (hpre : ∀ k, k < n → a k = b k)
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) (hb : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ b j) :
    finEval a n < finEval b n ↔ (Even n ∧ a n < b n) ∨ (Odd n ∧ b n < a n) := by
  cases n with | zero => simp [finEval_def] | succ m =>
    rw [finEval_def, finEval_def, hpre 0 (Nat.zero_lt_succ m)]
    exact finEvalInt_lt_iff_of_prefix_eq (b 0 : ℤ) (Nat.succ_pos m) (fun k _ hk ↦ hpre k hk) ha hb

private lemma one_le_update {a : ℕ → ℕ} {n c : ℕ} (ha : ∀ j, 1 ≤ j → j < n → 1 ≤ a j)
    (hc : 1 ≤ c) : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ Function.update a n c j := fun j hj1 hj2 ↦ by
  by_cases hjn : j = n
  · subst hjn; simpa using hc
  · rw [Function.update_of_ne hjn]; exact ha j hj1 (by omega)

/-- Strict monotonicity of `c ↦ finEvalInt a₀ (Function.update a n c) n` at even `n ≥ 1`. -/
theorem finEvalInt_update_lt_iff_of_even (a₀ : ℤ) {a : ℕ → ℕ} {n : ℕ} (hn : 1 ≤ n)
    (ha : ∀ j, 1 ≤ j → j < n → 1 ≤ a j) {c d : ℕ} (hc : 1 ≤ c) (hd : 1 ≤ d) (he : Even n) :
    finEvalInt a₀ (Function.update a n c) n < finEvalInt a₀ (Function.update a n d) n ↔
      c < d := by
  simpa [Function.update_self] using finEvalInt_lt_iff_of_prefix_eq_even a₀ hn
    (a := Function.update a n c) (b := Function.update a n d)
    (fun k _ hk ↦ by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)])
    (one_le_update ha hc) (one_le_update ha hd) he

/-- Strict antitonicity of `c ↦ finEvalInt a₀ (Function.update a n c) n` at odd `n ≥ 1`. -/
theorem finEvalInt_update_lt_iff_of_odd (a₀ : ℤ) {a : ℕ → ℕ} {n : ℕ} (hn : 1 ≤ n)
    (ha : ∀ j, 1 ≤ j → j < n → 1 ≤ a j) {c d : ℕ} (hc : 1 ≤ c) (hd : 1 ≤ d) (ho : Odd n) :
    finEvalInt a₀ (Function.update a n c) n < finEvalInt a₀ (Function.update a n d) n ↔
      d < c := by
  simpa [Function.update_self] using finEvalInt_lt_iff_of_prefix_eq_odd a₀ hn
    (a := Function.update a n c) (b := Function.update a n d)
    (fun k _ hk ↦ by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)])
    (one_le_update ha hc) (one_le_update ha hd) ho

/-- Cylinder length identity: incrementing `a n` by `1` shifts `finEvalInt a₀ a n`
by `1 / (q_n(a) * (q_n(a) + q_{n-1}(a)))` (`1 ≤ n`). -/
theorem abs_finEvalInt_update_succ_sub (a₀ : ℤ) {a : ℕ → ℕ} {n : ℕ} (hn : 1 ≤ n)
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) :
    |finEvalInt a₀ (Function.update a n (a n + 1)) n - finEvalInt a₀ a n| =
      1 / ((cfDenSeq a n : ℝ) * ((cfDenSeq a n : ℝ) + cfDenSeq a (n - 1))) := by
  have h := abs_finEvalInt_sub_of_prefix_eq a₀ hn (a := Function.update a n (a n + 1)) (b := a)
    (fun k _ hk ↦ Function.update_of_ne (by omega) _ a)
    (one_le_update (fun j h1 h2 ↦ ha j h1 (by omega)) (by omega)) ha
  rw [Function.update_self, cfDenSeq_update_succ_eq_add a hn] at h
  rw [h]; push_cast; rw [show |((a n : ℝ) + 1) - (a n : ℝ)| = 1 by norm_num, mul_comm]

/-- At even `n ≥ 1`, incrementing `a n` increases `finEvalInt`; at odd `n ≥ 1`, it decreases it. -/
theorem finEvalInt_lt_update_succ_of_even (a₀ : ℤ) {a : ℕ → ℕ} {n : ℕ} (hn : 1 ≤ n) (he : Even n)
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) :
    finEvalInt a₀ a n < finEvalInt a₀ (Function.update a n (a n + 1)) n := by
  simpa [Function.update_eq_self] using (finEvalInt_update_lt_iff_of_even a₀ hn
    (fun j h1 h2 ↦ ha j h1 (by omega)) (ha n hn le_rfl) (by omega) he).mpr (Nat.lt_succ_self _)

/-- At odd `n ≥ 1`, incrementing the `n`-th digit strictly decreases `finEvalInt a₀ a n`. -/
theorem finEvalInt_update_succ_lt_of_odd (a₀ : ℤ) {a : ℕ → ℕ} {n : ℕ} (hn : 1 ≤ n) (ho : Odd n)
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) :
    finEvalInt a₀ (Function.update a n (a n + 1)) n < finEvalInt a₀ a n := by
  simpa [Function.update_eq_self] using (finEvalInt_update_lt_iff_of_odd a₀ hn
    (fun j h1 h2 ↦ ha j h1 (by omega)) (by omega) (ha n hn le_rfl) ho).mpr (Nat.lt_succ_self _)

/-- Different-length finite comparison (`m < n`, shared prefix `1 ≤ k ≤ m`). -/
theorem finEvalInt_lt_finEvalInt_iff_even (a₀ : ℤ) {a b : ℕ → ℕ} {m n : ℕ} (hmn : m < n)
    (hpre : ∀ k, 1 ≤ k → k ≤ m → a k = b k) (hb : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ b j) :
    finEvalInt a₀ a m < finEvalInt a₀ b n ↔ Even m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.succ_le_of_lt hmn)
  have hl : ∀ c ∈ (List.range m).map (fun i ↦ b (i + 1)), 1 ≤ c := fun _ hc ↦ by
    rcases List.mem_map.mp hc with ⟨i, hi, rfl⟩
    exact hb (i + 1) (by omega) (by have := List.mem_range.mp hi; omega)
  have hv : ∀ c ∈ (List.range (d + 1)).map (fun i ↦ b (m + i + 1)), 1 ≤ c := fun _ hc ↦ by
    rcases List.mem_map.mp hc with ⟨i, hi, rfl⟩
    exact hb (m + i + 1) (by omega) (by have := List.mem_range.mp hi; omega)
  rw [finEvalInt_congr a₀ hpre, finEvalInt_def, finEvalInt_def,
    show d + (m + 1) = m + (d + 1) by omega, map_range_add]
  simpa [Nat.add_assoc] using finEvalList_lt_append_iff a₀ hl (by simp) hv

/-- Different-length finite comparison for `finEval` (`m < n`, shared prefix `k ≤ m`). -/
theorem finEval_lt_finEval_iff_even {a b : ℕ → ℕ} {m n : ℕ} (hmn : m < n)
    (hpre : ∀ k, k ≤ m → a k = b k) (hb : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ b j) :
    finEval a m < finEval b n ↔ Even m := by
  rw [finEval_def, finEval_def, hpre 0 (Nat.zero_le m)]
  exact finEvalInt_lt_finEvalInt_iff_even (b 0 : ℤ) hmn (fun k _ hk ↦ hpre k hk) hb
end FinComparison

/-! ### Finite-vs-Infinite Comparison, Cylinder Bracketing, and Approximation Bounds -/

section FinVsInfComparison
section FinVsInfSingle
variable (a₀ : ℤ) {a : ℕ → ℕ} (ha : ∀ i, 1 ≤ i → 1 ≤ a i)
include ha
/-- Strict parity characterization: `finEvalInt a₀ a n < infEvalInt a₀ a ↔ Even n`. -/
theorem finEvalInt_lt_infEvalInt_iff_even (n : ℕ) :
    finEvalInt a₀ a n < infEvalInt a₀ a ↔ Even n := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · simp [finEvalInt_even_lt_infEvalInt a₀ ha k]
  · simp [Nat.not_even_iff_odd.mpr ⟨k, rfl⟩, not_lt_of_gt (infEvalInt_lt_finEvalInt_odd a₀ ha k)]

/-- Strict parity characterization: `infEvalInt a₀ a < finEvalInt a₀ a n ↔ Odd n`. -/
theorem infEvalInt_lt_finEvalInt_iff_odd (n : ℕ) :
    infEvalInt a₀ a < finEvalInt a₀ a n ↔ Odd n := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · simp [Nat.not_odd_iff_even.mpr (even_two_mul k),
      not_lt_of_gt (finEvalInt_even_lt_infEvalInt a₀ ha k)]
  · simp [infEvalInt_lt_finEvalInt_odd a₀ ha k]

/-- Weak parity characterization: `finEvalInt a₀ a n ≤ infEvalInt a₀ a ↔ Even n`. -/
theorem finEvalInt_le_infEvalInt_iff_even (n : ℕ) :
    finEvalInt a₀ a n ≤ infEvalInt a₀ a ↔ Even n := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · simp [(finEvalInt_even_lt_infEvalInt a₀ ha k).le]
  · simp [Nat.not_even_iff_odd.mpr ⟨k, rfl⟩, not_le_of_gt (infEvalInt_lt_finEvalInt_odd a₀ ha k)]

/-- Weak parity characterization: `infEvalInt a₀ a ≤ finEvalInt a₀ a n ↔ Odd n`. -/
theorem infEvalInt_le_finEvalInt_iff_odd (n : ℕ) :
    infEvalInt a₀ a ≤ finEvalInt a₀ a n ↔ Odd n := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · simp [Nat.not_odd_iff_even.mpr (even_two_mul k),
      not_le_of_gt (finEvalInt_even_lt_infEvalInt a₀ ha k)]
  · simp [(infEvalInt_lt_finEvalInt_odd a₀ ha k).le]
end FinVsInfSingle
/-- Finite vs infinite comparison for two sequences sharing prefix `1 ≤ k ≤ n`. -/
theorem finEvalInt_lt_infEvalInt_of_prefix_eq_iff_even (a₀ : ℤ) {a b : ℕ → ℕ} {n : ℕ}
    (hb : ∀ i, 1 ≤ i → 1 ≤ b i) (hpre : ∀ k, 1 ≤ k → k ≤ n → a k = b k) :
    finEvalInt a₀ a n < infEvalInt a₀ b ↔ Even n := by
  rw [finEvalInt_congr a₀ hpre]; exact finEvalInt_lt_infEvalInt_iff_even a₀ hb n

/-- Finite vs infinite comparison for `finEval` and `infEval` sharing prefix `k ≤ n`. -/
theorem finEval_lt_infEval_of_prefix_eq_iff_even {a b : ℕ → ℕ} {n : ℕ}
    (hb : ∀ i, 1 ≤ i → 1 ≤ b i) (hpre : ∀ k, k ≤ n → a k = b k) :
    finEval a n < infEval b ↔ Even n := by
  rw [finEval_def, infEval_def, hpre 0 (Nat.zero_le n)]
  exact finEvalInt_lt_infEvalInt_of_prefix_eq_iff_even (b 0 : ℤ) hb fun k _ hk ↦ hpre k hk

/-- Finite list vs infinite: `finEvalList a₀ l < infEvalInt a₀ a ↔ Even l.length`. -/
theorem finEvalList_lt_infEvalInt_iff_even (a₀ : ℤ) {l : List ℕ} {a : ℕ → ℕ}
    (ha : ∀ i, 1 ≤ i → 1 ≤ a i) (hl : ∀ (i : ℕ) (hi : i < l.length), a (i + 1) = l[i]) :
    finEvalList a₀ l < infEvalInt a₀ a ↔ Even l.length := by
  have heq : finEvalList a₀ l = finEvalInt a₀ a l.length := by
    rw [finEvalInt_def]; congr 1
    exact List.ext_getElem (by simp) fun i h1 _ ↦ by
      simp only [List.getElem_map, List.getElem_range]; exact (hl i h1).symm
  rw [heq]; exact finEvalInt_lt_infEvalInt_iff_even a₀ ha l.length

private lemma infEvalInt_eq_add_tail_cq (a₀ : ℤ) {a : ℕ → ℕ} (ha : ∀ i, 1 ≤ i → 1 ≤ a i) {n : ℕ}
    (hn : 1 ≤ n) : infEvalInt a₀ a = (a₀ : ℝ) + finEvalTail
      (((List.range (n - 1)).map fun i ↦ (a (i + 1) : ℝ)) ++
        [infEvalInt (a n : ℤ) (fun i ↦ a (n + i))]) := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · simp only [Nat.sub_self, List.range_zero, List.map_nil, List.nil_append, finEvalTail_cons,
      finEvalTail_nil, gaussBranch_zero_right]
    have hshift : (fun i ↦ a (1 + i)) = fun i ↦ a (i + 1) := by ext i; congr 1; omega
    simpa [hshift] using infEvalInt_eq_add_inv a₀ ha
  · rw [add_finEvalTail_append_real_eq_mobius a₀ hgt (fun j hj _ ↦ ha j hj) (cq_pos ha hn)]
    exact infEvalInt_eq_mobius a₀ ha hgt

private lemma finEvalInt_update_succ_eq_tail (a₀ : ℤ) (a : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) :
    finEvalInt a₀ (Function.update a n (a n + 1)) n = (a₀ : ℝ) + finEvalTail
      (((List.range (n - 1)).map fun i ↦ (a (i + 1) : ℝ)) ++ [(a n : ℝ) + 1]) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel, finEvalInt_def, finEvalList_def, List.range_succ, List.map_append,
    List.map_singleton, Function.update_self, List.map_append, List.map_singleton, List.map_map,
    Nat.cast_add, Nat.cast_one]
  refine congrArg ((a₀ : ℝ) + finEvalTail ·) (congrArg (· ++ [(a (m + 1) : ℝ) + 1])
    (map_range_congr fun i hi ↦ by simp [Function.update_of_ne (by omega : i + 1 ≠ m + 1)]))

/-- Strict cylinder bracketing at even `n ≥ 1`. -/
theorem infEvalInt_mem_Ioo_of_even (a₀ : ℤ) {a : ℕ → ℕ} (ha : ∀ i, 1 ≤ i → 1 ≤ a i) {n : ℕ}
    (hn : 1 ≤ n) (he : Even n) :
    finEvalInt a₀ a n < infEvalInt a₀ a ∧
      infEvalInt a₀ a < finEvalInt a₀ (Function.update a n (a n + 1)) n := by
  refine ⟨(finEvalInt_lt_infEvalInt_iff_even a₀ ha n).mpr he, ?_⟩
  rw [infEvalInt_eq_add_tail_cq a₀ ha hn, finEvalInt_update_succ_eq_tail a₀ a hn]
  exact (add_finEvalTail_append_real_lt_iff_of_even a₀ (fun j hj _ ↦ ha j hj)
    (cq_pos ha hn) (by positivity) hn he).mpr (cq_bounds ha n).2

/-- Strict cylinder bracketing at odd `n ≥ 1`. -/
theorem infEvalInt_mem_Ioo_of_odd (a₀ : ℤ) {a : ℕ → ℕ} (ha : ∀ i, 1 ≤ i → 1 ≤ a i) {n : ℕ}
    (hn : 1 ≤ n) (ho : Odd n) :
    finEvalInt a₀ (Function.update a n (a n + 1)) n < infEvalInt a₀ a ∧
      infEvalInt a₀ a < finEvalInt a₀ a n := by
  refine ⟨?_, (infEvalInt_lt_finEvalInt_iff_odd a₀ ha n).mpr ho⟩
  rw [infEvalInt_eq_add_tail_cq a₀ ha hn, finEvalInt_update_succ_eq_tail a₀ a hn]
  exact (add_finEvalTail_append_real_lt_iff_of_odd a₀ (fun j hj _ ↦ ha j hj)
    (by positivity) (cq_pos ha hn) ho).mpr (cq_bounds ha n).2

/-- Exact signed error (`1 ≤ n`). -/
theorem infEvalInt_sub_finEvalInt_eq (a₀ : ℤ) {a : ℕ → ℕ} (ha : ∀ i, 1 ≤ i → 1 ≤ a i) {n : ℕ}
    (hn : 1 ≤ n) :
    let t := infEvalInt 0 (fun i ↦ a (n + i))
    infEvalInt a₀ a - finEvalInt a₀ a n =
      (-1 : ℝ) ^ n * t / ((cfDenSeq a n : ℝ) * ((cfDenSeq a n : ℝ) + t * cfDenSeq a (n - 1))) := by
  dsimp only; set t := infEvalInt 0 (fun i ↦ a (n + i))
  have ht := infEvalInt_zero_pos fun i hi ↦ ha (n + i) (by omega)
  have hfold : infEvalInt a₀ a =
      (a₀ : ℝ) + ((List.range n).map fun i ↦ (a (i + 1) : ℝ)).foldr gaussBranch t := by
    rw [infEvalInt_eq_add a₀ ha, infEvalInt_zero_eq_foldr ha n]
  have hfin : finEvalInt a₀ a n =
      (a₀ : ℝ) + ((List.range n).map fun i ↦ (a (i + 1) : ℝ)).foldr gaussBranch 0 := by
    rw [finEvalInt_def, finEvalList_def, finEvalTail_eq_foldr, List.map_map]; rfl
  rw [hfold, hfin, add_foldr_gaussBranch_sub a₀ hn (fun j hj _ ↦ ha j hj) ht.le le_rfl]; ring

/-- Sharp lower approximation bound for all `n : ℕ`. -/
theorem one_div_lt_abs_infEvalInt_sub_finEvalInt (a₀ : ℤ) {a : ℕ → ℕ}
    (ha : ∀ i, 1 ≤ i → 1 ≤ a i) (n : ℕ) :
    1 / ((cfDenSeq a n : ℝ) * ((cfDenSeq a (n + 1) : ℝ) + cfDenSeq a n)) <
      |infEvalInt a₀ a - finEvalInt a₀ a n| := by
  cases n with
  | zero =>
    rw [cfDenSeq_zero, cfDenSeq_one, finEvalInt_zero, infEvalInt_eq_add a₀ ha,
      add_sub_cancel_left, abs_of_pos (infEvalInt_zero_pos ha)]
    simpa [one_div] using inv_add_one_lt_infEvalInt_zero ha
  | succ m =>
    set t := infEvalInt 0 (fun i ↦ a (m + 1 + i))
    have hsh : ∀ i, 1 ≤ i → 1 ≤ a (m + 1 + i) := fun i hi ↦ ha (m + 1 + i) (by omega)
    have ht_pos : 0 < t := infEvalInt_zero_pos hsh
    have ht_lo : ((a (m + 2) : ℝ) + 1)⁻¹ < t := by
      simpa [show m + 1 + 1 = m + 2 by omega] using inv_add_one_lt_infEvalInt_zero hsh
    have hq1 := cfDenSeq_rpos ha (m + 1)
    have hsub := infEvalInt_sub_finEvalInt_eq a₀ ha (n := m + 1) (by omega)
    dsimp only at hsub; rw [Nat.add_sub_cancel] at hsub
    rw [hsub, abs_neg_one_pow_div _ (by positivity), abs_of_pos ht_pos]
    have hd_lt : t⁻¹ * (cfDenSeq a (m + 1) : ℝ) + cfDenSeq a m <
        (cfDenSeq a (m + 2) : ℝ) + cfDenSeq a (m + 1) := by
      rw [show (cfDenSeq a (m + 2) : ℝ) = (a (m + 2) : ℝ) * cfDenSeq a (m + 1) + cfDenSeq a m by
        rw [cfDenSeq_add_two]; push_cast; ring]
      nlinarith [(inv_lt_comm₀ (by positivity : (0 : ℝ) < a (m + 2) + 1) ht_pos).mp ht_lo]
    have hd1 : (cfDenSeq a (m + 1) : ℝ) + t * cfDenSeq a m ≠ 0 := by positivity
    have hd2 : t⁻¹ * (cfDenSeq a (m + 1) : ℝ) + cfDenSeq a m ≠ 0 := by positivity
    rw [show t / ((cfDenSeq a (m + 1) : ℝ) * ((cfDenSeq a (m + 1) : ℝ) + t * cfDenSeq a m)) =
        1 / ((cfDenSeq a (m + 1) : ℝ) * (t⁻¹ * cfDenSeq a (m + 1) + cfDenSeq a m)) by
      field_simp [ht_pos.ne', hq1.ne', hd1, hd2]]
    exact one_div_lt_one_div_of_lt (by positivity) (mul_lt_mul_of_pos_left hd_lt hq1)

/-- Sharp two-sided approximation bounds at `n - 1` (`1 ≤ n`). -/
theorem abs_infEvalInt_sub_finEvalInt_pred_bounds (a₀ : ℤ) {a : ℕ → ℕ}
    (ha : ∀ i, 1 ≤ i → 1 ≤ a i) {n : ℕ} (hn : 1 ≤ n) :
    1 / ((cfDenSeq a (n - 1) : ℝ) * ((cfDenSeq a n : ℝ) + cfDenSeq a (n - 1))) <
        |infEvalInt a₀ a - finEvalInt a₀ a (n - 1)| ∧
      |infEvalInt a₀ a - finEvalInt a₀ a (n - 1)| <
        1 / ((cfDenSeq a (n - 1) : ℝ) * cfDenSeq a n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; rw [Nat.add_sub_cancel]
  exact ⟨one_div_lt_abs_infEvalInt_sub_finEvalInt a₀ ha m, abs_infEvalInt_sub_finEvalInt_lt a₀ ha m⟩
end FinVsInfComparison

/-! ### Hančl–Turek Infinite Difference, Alternating Order, and Gap Bounds -/

section InfComparison
/-- Exact difference at `n = 1` for two regular infinite continued fractions sharing `a₀`. -/
theorem infEvalInt_sub_at_one (a₀ : ℤ) {a b : ℕ → ℕ} (ha : ∀ i, 1 ≤ i → 1 ≤ a i)
    (hb : ∀ i, 1 ≤ i → 1 ≤ b i) :
    let α := infEvalInt (a 1 : ℤ) (fun i ↦ a (1 + i))
    let β := infEvalInt (b 1 : ℤ) (fun i ↦ b (1 + i))
    infEvalInt a₀ a - infEvalInt a₀ b = -(α - β) / (α * β) := by
  dsimp only
  have hα := cq_pos ha (n := 1) le_rfl; have hβ := cq_pos hb (n := 1) le_rfl
  have hsa : (fun i ↦ a (1 + i)) = fun i ↦ a (i + 1) := funext fun i ↦ by congr 1; omega
  have hsb : (fun i ↦ b (1 + i)) = fun i ↦ b (i + 1) := funext fun i ↦ by congr 1; omega
  rw [infEvalInt_eq_add_inv a₀ ha, infEvalInt_eq_add_inv a₀ hb, ← hsa, ← hsb,
    add_sub_add_left_eq_sub, inv_eq_one_div, inv_eq_one_div, div_sub_div _ _ hα.ne' hβ.ne']
  congr 1; ring

/-- **Hančl–Turek exact difference formula** (`2 ≤ n`, explicit shared prefix `1 ≤ k < n`). -/
theorem infEvalInt_sub_of_prefix_eq (a₀ : ℤ) {a b : ℕ → ℕ} {n : ℕ} (hn : 2 ≤ n)
    (ha : ∀ i, 1 ≤ i → 1 ≤ a i) (hb : ∀ i, 1 ≤ i → 1 ≤ b i)
    (hpre : ∀ k, 1 ≤ k → k < n → a k = b k) :
    let α := infEvalInt (a n : ℤ) (fun i ↦ a (n + i))
    let β := infEvalInt (b n : ℤ) (fun i ↦ b (n + i))
    infEvalInt a₀ a - infEvalInt a₀ b = (-1 : ℝ) ^ n * (α - β) /
      ((α * cfDenSeq a (n - 1) + cfDenSeq a (n - 2)) *
        (β * cfDenSeq a (n - 1) + cfDenSeq a (n - 2))) := by
  dsimp only
  have hα := cq_pos ha (n := n) (by omega); have hβ := cq_pos hb (n := n) (by omega)
  have hq := cfDenSeq_rpos ha (n - 1)
  have hpa := infEvalInt_eq_mobius a₀ ha hn; have hpb := infEvalInt_eq_mobius a₀ hb hn
  dsimp only at hpa hpb
  have hs : ∀ j, 1 ≤ j → j ≤ n - 1 → b j = a j := fun j hj1 hj2 ↦ (hpre j hj1 (by omega)).symm
  rw [cfNumSeqInt_congr a₀ hs, cfNumSeqInt_congr a₀ fun j hj1 hj2 ↦ hs j hj1 (by omega),
    cfDenSeq_congr (n := n - 1) hs, cfDenSeq_congr (n := n - 2) fun j hj1 hj2 ↦ hs j hj1 (by omega)]
    at hpb
  rw [hpa, hpb]; exact mobius_cf_sub a₀ a hn (by positivity) (by positivity)

/-- Absolute Hančl–Turek difference formula (`2 ≤ n`, shared prefix). -/
theorem abs_infEvalInt_sub_of_prefix_eq (a₀ : ℤ) {a b : ℕ → ℕ} {n : ℕ} (hn : 2 ≤ n)
    (ha : ∀ i, 1 ≤ i → 1 ≤ a i) (hb : ∀ i, 1 ≤ i → 1 ≤ b i)
    (hpre : ∀ k, 1 ≤ k → k < n → a k = b k) :
    let α := infEvalInt (a n : ℤ) (fun i ↦ a (n + i))
    let β := infEvalInt (b n : ℤ) (fun i ↦ b (n + i))
    |infEvalInt a₀ a - infEvalInt a₀ b| = |α - β| /
      ((α * cfDenSeq a (n - 1) + cfDenSeq a (n - 2)) *
        (β * cfDenSeq a (n - 1) + cfDenSeq a (n - 2))) := by
  dsimp only; have hα := cq_pos ha (n := n) (by omega); have hβ := cq_pos hb (n := n) (by omega)
  have hq := cfDenSeq_rpos ha (n - 1)
  have h := infEvalInt_sub_of_prefix_eq a₀ hn ha hb hpre; dsimp only at h
  rw [h, abs_neg_one_pow_div _ (by positivity)]

/-- Hančl–Turek difference formula for natural-headed `infEval` (`2 ≤ n`, shared prefix). -/
theorem infEval_sub_of_prefix_eq {a b : ℕ → ℕ} {n : ℕ} (hn : 2 ≤ n) (ha : ∀ i, 1 ≤ i → 1 ≤ a i)
    (hb : ∀ i, 1 ≤ i → 1 ≤ b i) (hpre : ∀ k, k < n → a k = b k) :
    let α := infEvalInt (a n : ℤ) (fun i ↦ a (n + i))
    let β := infEvalInt (b n : ℤ) (fun i ↦ b (n + i))
    infEval a - infEval b = (-1 : ℝ) ^ n * (α - β) /
      ((α * cfDenSeq a (n - 1) + cfDenSeq a (n - 2)) *
        (β * cfDenSeq a (n - 1) + cfDenSeq a (n - 2))) := by
  dsimp only; rw [infEval_def, infEval_def, hpre 0 (by omega)]
  exact infEvalInt_sub_of_prefix_eq (b 0 : ℤ) hn ha hb fun k _ hk ↦ hpre k hk

private lemma infEvalInt_cq_congr (a₀ : ℤ) {a b : ℕ → ℕ} {n : ℕ} (hn : 1 ≤ n)
    (hb : ∀ i, 1 ≤ i → 1 ≤ b i) (hpre : ∀ k, 1 ≤ k → k < n → a k = b k) :
    infEvalInt a₀ b = (a₀ : ℝ) + finEvalTail
      (((List.range (n - 1)).map fun i ↦ (a (i + 1) : ℝ)) ++
        [infEvalInt (b n : ℤ) (fun i ↦ b (n + i))]) := by
  rw [infEvalInt_eq_add_tail_cq a₀ hb hn,
    map_range_congr (n := n - 1) fun i hi ↦
      congrArg (Nat.cast : ℕ → ℝ) (hpre (i + 1) (by omega) (by omega)).symm]

section InfOrderSharedPrefix
variable (a₀ : ℤ) {a b : ℕ → ℕ} {n : ℕ} (hn : 1 ≤ n)
variable (ha : ∀ i, 1 ≤ i → 1 ≤ a i) (hb : ∀ i, 1 ≤ i → 1 ≤ b i)
variable (hpre : ∀ k, 1 ≤ k → k < n → a k = b k)
include hn ha hb hpre
/-- Complete-quotient strict comparison at even `n ≥ 1` (without requiring `a n ≠ b n`). -/
theorem infEvalInt_lt_iff_completeQuot_of_even (he : Even n) :
    infEvalInt a₀ a < infEvalInt a₀ b ↔
      infEvalInt (a n : ℤ) (fun i ↦ a (n + i)) < infEvalInt (b n : ℤ) (fun i ↦ b (n + i)) := by
  rw [infEvalInt_eq_add_tail_cq a₀ ha hn, infEvalInt_cq_congr a₀ hn hb hpre]
  exact add_finEvalTail_append_real_lt_iff_of_even a₀ (fun j hj _ ↦ ha j hj)
    (cq_pos ha hn) (cq_pos hb hn) hn he

/-- Complete-quotient strict comparison at odd `n ≥ 1` (without requiring `a n ≠ b n`). -/
theorem infEvalInt_lt_iff_completeQuot_of_odd (ho : Odd n) :
    infEvalInt a₀ a < infEvalInt a₀ b ↔
      infEvalInt (b n : ℤ) (fun i ↦ b (n + i)) < infEvalInt (a n : ℤ) (fun i ↦ a (n + i)) := by
  rw [infEvalInt_eq_add_tail_cq a₀ ha hn, infEvalInt_cq_congr a₀ hn hb hpre]
  exact add_finEvalTail_append_real_lt_iff_of_odd a₀ (fun j hj _ ↦ ha j hj)
    (cq_pos ha hn) (cq_pos hb hn) ho

/-- Alternating lexicographic order at even `n ≥ 1` with shared prefix and `a n ≠ b n`. -/
theorem infEvalInt_lt_iff_of_prefix_eq_even (he : Even n) (hne : a n ≠ b n) :
    infEvalInt a₀ a < infEvalInt a₀ b ↔ a n < b n := by
  rw [infEvalInt_lt_iff_completeQuot_of_even a₀ hn ha hb hpre he,
    infEvalInt_eq_add (a n : ℤ) fun i hi ↦ ha (n + i) (by omega),
    infEvalInt_eq_add (b n : ℤ) fun i hi ↦ hb (n + i) (by omega)]
  simpa using int_add_frac_lt (m := (a n : ℤ)) (n := (b n : ℤ))
    (infEvalInt_zero_pos fun i hi ↦ ha (n + i) (by omega))
    (infEvalInt_zero_lt_one fun i hi ↦ ha (n + i) (by omega))
    (infEvalInt_zero_pos fun i hi ↦ hb (n + i) (by omega))
    (infEvalInt_zero_lt_one fun i hi ↦ hb (n + i) (by omega)) (by exact_mod_cast hne)

/-- Alternating lexicographic order at odd `n ≥ 1` with shared prefix and `a n ≠ b n`. -/
theorem infEvalInt_lt_iff_of_prefix_eq_odd (ho : Odd n) (hne : a n ≠ b n) :
    infEvalInt a₀ a < infEvalInt a₀ b ↔ b n < a n := by
  rw [infEvalInt_lt_iff_completeQuot_of_odd a₀ hn ha hb hpre ho,
    infEvalInt_eq_add (a n : ℤ) fun i hi ↦ ha (n + i) (by omega),
    infEvalInt_eq_add (b n : ℤ) fun i hi ↦ hb (n + i) (by omega)]
  simpa using int_add_frac_lt (m := (b n : ℤ)) (n := (a n : ℤ))
    (infEvalInt_zero_pos fun i hi ↦ hb (n + i) (by omega))
    (infEvalInt_zero_lt_one fun i hi ↦ hb (n + i) (by omega))
    (infEvalInt_zero_pos fun i hi ↦ ha (n + i) (by omega))
    (infEvalInt_zero_lt_one fun i hi ↦ ha (n + i) (by omega)) (by exact_mod_cast hne.symm)

/-- **Full alternating lexicographic comparison for `infEvalInt`** (`1 ≤ n`, shared prefix). -/
theorem infEvalInt_lt_iff_of_prefix_eq (hne : a n ≠ b n) :
    infEvalInt a₀ a < infEvalInt a₀ b ↔ (Even n ∧ a n < b n) ∨ (Odd n ∧ b n < a n) := by
  rcases Nat.even_or_odd n with he | ho
  · simp [he, Nat.not_odd_iff_even.mpr he,
      infEvalInt_lt_iff_of_prefix_eq_even a₀ hn ha hb hpre he hne]
  · simp [ho, Nat.not_even_iff_odd.mpr ho,
      infEvalInt_lt_iff_of_prefix_eq_odd a₀ hn ha hb hpre ho hne]

/-- Distinct regular continued fractions agreeing up to `n - 1` with `a n ≠ b n` are unequal. -/
theorem infEvalInt_ne_of_ne_digit (hne : a n ≠ b n) : infEvalInt a₀ a ≠ infEvalInt a₀ b := by
  have hlt := infEvalInt_lt_iff_of_prefix_eq a₀ hn ha hb hpre hne
  have hgt := infEvalInt_lt_iff_of_prefix_eq a₀ hn hb ha
    (fun k h1 h2 ↦ (hpre k h1 h2).symm) hne.symm
  rcases lt_or_gt_of_ne hne with h | h <;> rcases Nat.even_or_odd n with he | ho
  · exact (hlt.mpr (Or.inl ⟨he, h⟩)).ne
  · exact (hgt.mpr (Or.inr ⟨ho, h⟩)).ne'
  · exact (hgt.mpr (Or.inl ⟨he, h⟩)).ne'
  · exact (hlt.mpr (Or.inr ⟨ho, h⟩)).ne
end InfOrderSharedPrefix

/-- Comparison at index `0` for distinct integer heads `a₀ ≠ b₀`. -/
theorem infEvalInt_lt_iff_of_head_ne {a₀ b₀ : ℤ} (hne : a₀ ≠ b₀) {a b : ℕ → ℕ}
    (ha : ∀ i, 1 ≤ i → 1 ≤ a i) (hb : ∀ i, 1 ≤ i → 1 ≤ b i) :
    infEvalInt a₀ a < infEvalInt b₀ b ↔ a₀ < b₀ := by
  rw [infEvalInt_eq_add a₀ ha, infEvalInt_eq_add b₀ hb]
  exact int_add_frac_lt (infEvalInt_zero_pos ha) (infEvalInt_zero_lt_one ha)
    (infEvalInt_zero_pos hb) (infEvalInt_zero_lt_one hb) hne

/-- **Full alternating lexicographic comparison for `infEval`** for all `n : ℕ` (`0` included). -/
theorem infEval_lt_iff_of_prefix_eq {a b : ℕ → ℕ} {n : ℕ} (ha : ∀ i, 1 ≤ i → 1 ≤ a i)
    (hb : ∀ i, 1 ≤ i → 1 ≤ b i) (hpre : ∀ k, k < n → a k = b k) (hne : a n ≠ b n) :
    infEval a < infEval b ↔ (Even n ∧ a n < b n) ∨ (Odd n ∧ b n < a n) := by
  cases n with
  | zero =>
    rw [infEval_def, infEval_def, infEvalInt_lt_iff_of_head_ne (by exact_mod_cast hne) ha hb]; simp
  | succ m =>
    rw [infEval_def, infEval_def, hpre 0 (Nat.zero_lt_succ m)]
    exact infEvalInt_lt_iff_of_prefix_eq (b 0 : ℤ) (Nat.succ_pos m) ha hb
      (fun k _ hk ↦ hpre k hk) hne

/-- Cylinder diameter bound (`1 ≤ n`, shared prefix `1 ≤ k ≤ n`). -/
theorem abs_infEvalInt_sub_lt_of_prefix_eq_same_digit (a₀ : ℤ) {a b : ℕ → ℕ} {n : ℕ} (hn : 1 ≤ n)
    (ha : ∀ i, 1 ≤ i → 1 ≤ a i) (hb : ∀ i, 1 ≤ i → 1 ≤ b i)
    (hpre : ∀ k, 1 ≤ k → k ≤ n → a k = b k) :
    |infEvalInt a₀ a - infEvalInt a₀ b| <
      1 / ((cfDenSeq a n : ℝ) * ((cfDenSeq a n : ℝ) + cfDenSeq a (n - 1))) := by
  have hfin := finEvalInt_congr a₀ (a := b) (b := a) fun j hj1 hj2 ↦ (hpre j hj1 hj2).symm
  have hup : finEvalInt a₀ (Function.update b n (b n + 1)) n =
      finEvalInt a₀ (Function.update a n (a n + 1)) n :=
    finEvalInt_congr a₀ fun j hj1 hj2 ↦ by
      by_cases hjn : j = n
      · subst hjn; simp [hpre j hj1 le_rfl]
      · rw [Function.update_of_ne hjn, Function.update_of_ne hjn]; exact (hpre j hj1 hj2).symm
  have hgap := abs_finEvalInt_update_succ_sub a₀ hn (a := a) fun j hj _ ↦ ha j hj
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨ha1, ha2⟩ := infEvalInt_mem_Ioo_of_even a₀ ha hn he
    obtain ⟨hb1, hb2⟩ := infEvalInt_mem_Ioo_of_even a₀ hb hn he
    rw [hfin] at hb1; rw [hup] at hb2
    rw [abs_of_pos (sub_pos.mpr (lt_trans ha1 ha2))] at hgap
    rw [← hgap, abs_lt]; constructor <;> linarith
  · obtain ⟨ha1, ha2⟩ := infEvalInt_mem_Ioo_of_odd a₀ ha hn ho
    obtain ⟨hb1, hb2⟩ := infEvalInt_mem_Ioo_of_odd a₀ hb hn ho
    rw [hfin] at hb2; rw [hup] at hb1
    rw [abs_of_neg (sub_neg.mpr (lt_trans ha1 ha2))] at hgap
    rw [← hgap, abs_lt]; constructor <;> linarith

private lemma cq_rec_lt {a : ℕ → ℕ} {n : ℕ} (hn : 2 ≤ n) (ha : ∀ i, 1 ≤ i → 1 ≤ a i) :
    (cfDenSeq a n : ℝ) <
      infEvalInt (a n : ℤ) (fun i ↦ a (n + i)) * cfDenSeq a (n - 1) + cfDenSeq a (n - 2) := by
  have := cfDenSeq_rpos ha (n - 1); rw [cfDenSeq_cast_rec a hn]; nlinarith [(cq_bounds ha n).1]

private lemma cq_rec_gt {a : ℕ → ℕ} {n : ℕ} (hn : 2 ≤ n) (ha : ∀ i, 1 ≤ i → 1 ≤ a i) :
    infEvalInt (a n : ℤ) (fun i ↦ a (n + i)) * cfDenSeq a (n - 1) + cfDenSeq a (n - 2) <
      (cfDenSeq a n : ℝ) + cfDenSeq a (n - 1) := by
  have := cfDenSeq_rpos ha (n - 1); rw [cfDenSeq_cast_rec a hn]; nlinarith [(cq_bounds ha n).2]

/-- Quantitative upper gap bound (`2 ≤ n`, shared prefix `1 ≤ k < n`). -/
theorem abs_infEvalInt_sub_lt_of_prefix_eq (a₀ : ℤ) {a b : ℕ → ℕ} {n : ℕ} (hn : 2 ≤ n)
    (ha : ∀ i, 1 ≤ i → 1 ≤ a i) (hb : ∀ i, 1 ≤ i → 1 ≤ b i)
    (hpre : ∀ k, 1 ≤ k → k < n → a k = b k) :
    |infEvalInt a₀ a - infEvalInt a₀ b| <
      (|(a n : ℝ) - b n| + 1) / ((cfDenSeq a n : ℝ) * cfDenSeq b n) := by
  have habs := abs_infEvalInt_sub_of_prefix_eq a₀ hn ha hb hpre; dsimp only at habs; rw [habs]
  have ha_b := cq_bounds ha n; have hb_b := cq_bounds hb n
  have hnum : |infEvalInt (a n : ℤ) (fun i ↦ a (n + i)) -
      infEvalInt (b n : ℤ) (fun i ↦ b (n + i))| < |(a n : ℝ) - b n| + 1 := by
    rw [abs_lt]; constructor <;>
      linarith [neg_abs_le ((a n : ℝ) - b n), le_abs_self ((a n : ℝ) - b n)]
  have hqap := cfDenSeq_rpos ha n; have hqbp := cfDenSeq_rpos hb n
  have hqb : (cfDenSeq b n : ℝ) <
      infEvalInt (b n : ℤ) (fun i ↦ b (n + i)) * cfDenSeq a (n - 1) + cfDenSeq a (n - 2) := by
    have h := cq_rec_lt hn hb
    have hs : ∀ j, 1 ≤ j → j ≤ n - 1 → b j = a j := fun j hj1 hj2 ↦ (hpre j hj1 (by omega)).symm
    rwa [cfDenSeq_congr (n := n - 1) hs,
      cfDenSeq_congr (n := n - 2) fun j hj1 hj2 ↦ hs j hj1 (by omega)] at h
  have hden_lt := mul_lt_mul'' (cq_rec_lt hn ha) hqb hqap.le hqbp.le
  exact (div_lt_div_of_pos_right hnum (lt_trans (mul_pos hqap hqbp) hden_lt)).trans_le
    (div_le_div_of_nonneg_left (by positivity) (mul_pos hqap hqbp) hden_lt.le)

/-- Quantitative lower gap bound (`2 ≤ n`, shared prefix `1 ≤ k < n`). -/
theorem lt_abs_infEvalInt_sub_of_prefix_eq (a₀ : ℤ) {a b : ℕ → ℕ} {n : ℕ} (hn : 2 ≤ n)
    (ha : ∀ i, 1 ≤ i → 1 ≤ a i) (hb : ∀ i, 1 ≤ i → 1 ≤ b i)
    (hpre : ∀ k, 1 ≤ k → k < n → a k = b k) :
    (|(a n : ℝ) - b n| - 1) / (((cfDenSeq a n : ℝ) + cfDenSeq a (n - 1)) *
        ((cfDenSeq b n : ℝ) + cfDenSeq a (n - 1))) <
      |infEvalInt a₀ a - infEvalInt a₀ b| := by
  have hqa_p := cfDenSeq_rpos ha n; have hqb_p := cfDenSeq_rpos hb n
  have hq1_p := cfDenSeq_rpos ha (n - 1)
  have hD_pos : 0 < ((cfDenSeq a n : ℝ) + cfDenSeq a (n - 1)) *
      ((cfDenSeq b n : ℝ) + cfDenSeq a (n - 1)) := by positivity
  by_cases hgap : |(a n : ℝ) - b n| - 1 ≤ 0
  · by_cases hne : a n = b n
    · have hneg : (|(a n : ℝ) - b n| - 1) / (((cfDenSeq a n : ℝ) + cfDenSeq a (n - 1)) *
          ((cfDenSeq b n : ℝ) + cfDenSeq a (n - 1))) < 0 := by
        rw [hne, sub_self, abs_zero, zero_sub]; exact div_neg_of_neg_of_pos (by norm_num) hD_pos
      exact lt_of_lt_of_le hneg (abs_nonneg _)
    · exact lt_of_le_of_lt (div_nonpos_of_nonpos_of_nonneg hgap hD_pos.le)
        (abs_pos.mpr (sub_ne_zero.mpr (infEvalInt_ne_of_ne_digit a₀ (by omega) ha hb hpre hne)))
  · push Not at hgap
    have habs := abs_infEvalInt_sub_of_prefix_eq a₀ hn ha hb hpre; dsimp only at habs; rw [habs]
    have ha_b := cq_bounds ha n; have hb_b := cq_bounds hb n
    have hnum : |(a n : ℝ) - b n| - 1 < |infEvalInt (a n : ℤ) (fun i ↦ a (n + i)) -
        infEvalInt (b n : ℤ) (fun i ↦ b (n + i))| := by
      rcases le_or_gt (b n : ℝ) (a n : ℝ) with hle | hlt
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
        exact lt_of_lt_of_le (by linarith [ha_b.1, hb_b.2]) (le_abs_self _)
      · rw [abs_of_neg (sub_neg.mpr hlt), neg_sub, abs_sub_comm]
        exact lt_of_lt_of_le (by linarith [hb_b.1, ha_b.2]) (le_abs_self _)
    have hα_pos : 0 < infEvalInt (a n : ℤ) (fun i ↦ a (n + i)) * cfDenSeq a (n - 1) +
        cfDenSeq a (n - 2) := by have := cq_pos ha (n := n) (by omega); positivity
    have hβ_pos : 0 < infEvalInt (b n : ℤ) (fun i ↦ b (n + i)) * cfDenSeq a (n - 1) +
        cfDenSeq a (n - 2) := by have := cq_pos hb (n := n) (by omega); positivity
    have hqb : infEvalInt (b n : ℤ) (fun i ↦ b (n + i)) * cfDenSeq a (n - 1) +
        cfDenSeq a (n - 2) < (cfDenSeq b n : ℝ) + cfDenSeq a (n - 1) := by
      have h := cq_rec_gt hn hb
      have hs : ∀ j, 1 ≤ j → j ≤ n - 1 → b j = a j := fun j hj1 hj2 ↦ (hpre j hj1 (by omega)).symm
      rwa [cfDenSeq_congr (n := n - 1) hs,
        cfDenSeq_congr (n := n - 2) fun j hj1 hj2 ↦ hs j hj1 (by omega)] at h
    exact (div_lt_div_of_pos_left hgap (mul_pos hα_pos hβ_pos)
      (mul_lt_mul'' (cq_rec_gt hn ha) hqb hα_pos.le hβ_pos.le)).trans
      (div_lt_div_of_pos_right hnum (mul_pos hα_pos hβ_pos))

/-- Specialization when `|a n - b n| ≥ 2`. -/
theorem one_div_lt_abs_infEvalInt_sub_of_dist_ge_two (a₀ : ℤ) {a b : ℕ → ℕ} {n : ℕ}
    (hn : 2 ≤ n) (ha : ∀ i, 1 ≤ i → 1 ≤ a i) (hb : ∀ i, 1 ≤ i → 1 ≤ b i)
    (hpre : ∀ k, 1 ≤ k → k < n → a k = b k) (hdist : 2 ≤ |(a n : ℤ) - b n|) :
    1 / (((cfDenSeq a n : ℝ) + cfDenSeq a (n - 1)) *
        ((cfDenSeq b n : ℝ) + cfDenSeq a (n - 1))) < |infEvalInt a₀ a - infEvalInt a₀ b| := by
  have h1 : (2 : ℝ) ≤ |(a n : ℝ) - b n| := by exact_mod_cast hdist
  have hqa := cfDenSeq_rpos ha n; have hqb := cfDenSeq_rpos hb n
  have hq1 := cfDenSeq_rpos ha (n - 1)
  have hD : 0 < ((cfDenSeq a n : ℝ) + cfDenSeq a (n - 1)) *
      ((cfDenSeq b n : ℝ) + cfDenSeq a (n - 1)) := by positivity
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right (by linarith) hD.le)
    (lt_abs_infEvalInt_sub_of_prefix_eq a₀ hn ha hb hpre)
end InfComparison

/-! ### Sharpness Counterexamples and Concrete Witnesses -/

section CounterexamplesAndWitnesses
/-- **Finite counterexample to unguarded single-index comparison & difference formula**. -/
theorem counterexample_unshared_prefix_fin :
    let a : ℕ → ℕ := fun _ ↦ 1; let b : ℕ → ℕ := fun _ ↦ 2
    Even 2 ∧ a 2 < b 2 ∧ a 2 ≠ b 2 ∧ finEvalInt 0 a 2 = 1 / 2 ∧ finEvalInt 0 b 2 = 2 / 5 ∧
      ¬ (finEvalInt 0 a 2 < finEvalInt 0 b 2) ∧
      finEvalInt 0 a 2 - finEvalInt 0 b 2 ≠ (-1 : ℝ) ^ 2 * ((a 2 : ℝ) - b 2) /
        (((a 2 : ℝ) * cfDenSeq a 1 + cfDenSeq a 0) * ((b 2 : ℝ) * cfDenSeq a 1 + cfDenSeq a 0)) ∧
      finEvalInt 0 a 2 - finEvalInt 0 b 2 ≠ (-1 : ℝ) ^ 2 * ((a 2 : ℝ) - b 2) /
        (((a 2 : ℝ) * cfDenSeq b 1 + cfDenSeq b 0) *
          ((b 2 : ℝ) * cfDenSeq b 1 + cfDenSeq b 0)) := by
  dsimp only
  have ha : finEvalInt 0 (fun _ ↦ 1) 2 = 1 / 2 := by
    norm_num [finEvalInt_def, List.range_succ, finEvalList_cons, finEvalList_nil]
  have hb : finEvalInt 0 (fun _ ↦ 2) 2 = 2 / 5 := by
    norm_num [finEvalInt_def, List.range_succ, finEvalList_cons, finEvalList_nil]
  refine ⟨⟨1, rfl⟩, by decide, by decide, ha, hb, ?_, ?_, ?_⟩ <;> (rw [ha, hb]; norm_num)

/-- **Infinite counterexample to unguarded Hančl–Turek comparison & difference formula**. -/
theorem counterexample_unshared_prefix_inf :
    let a : ℕ → ℕ := fun _ ↦ 1; let b : ℕ → ℕ := fun _ ↦ 2
    let α := infEvalInt (a 2 : ℤ) (fun i ↦ a (2 + i))
    let β := infEvalInt (b 2 : ℤ) (fun i ↦ b (2 + i))
    Even 2 ∧ a 2 < b 2 ∧ a 2 ≠ b 2 ∧ infEvalInt 0 b < 1 / 2 ∧ 1 / 2 < infEvalInt 0 a ∧
      ¬ (infEvalInt 0 a < infEvalInt 0 b) ∧
      infEvalInt 0 a - infEvalInt 0 b ≠ (-1 : ℝ) ^ 2 * (α - β) /
        ((α * cfDenSeq a 1 + cfDenSeq a 0) * (β * cfDenSeq a 1 + cfDenSeq a 0)) ∧
      infEvalInt 0 a - infEvalInt 0 b ≠ (-1 : ℝ) ^ 2 * (α - β) /
        ((α * cfDenSeq b 1 + cfDenSeq b 0) * (β * cfDenSeq b 1 + cfDenSeq b 0)) := by
  dsimp only
  have ha : ∀ i, 1 ≤ i → 1 ≤ (fun _ : ℕ ↦ 1) i := fun _ _ ↦ le_rfl
  have hb : ∀ i, 1 ≤ i → 1 ≤ (fun _ : ℕ ↦ 2) i := fun _ _ ↦ by norm_num
  have ha_gt := (one_half_lt_infEvalInt_zero_of_one ha rfl).1
  have hb_lt : infEvalInt 0 (fun _ ↦ 2) < 1 / 2 := by simpa using infEvalInt_zero_lt_inv hb
  have hα_lt : infEvalInt 1 (fun _ ↦ 1) < 2 := by
    have := (cq_bounds ha 2).2; norm_num at this; exact this
  have hβ_gt : (2 : ℝ) < infEvalInt 2 (fun _ ↦ 2) := by
    have := (cq_bounds hb 2).1; norm_num at this; exact this
  have hα_pos : 0 < infEvalInt 1 (fun _ ↦ 1) := by simpa using cq_pos ha (n := 2) (by omega)
  have hβ_pos : 0 < infEvalInt 2 (fun _ ↦ 2) := by simpa using cq_pos hb (n := 2) (by omega)
  refine ⟨⟨1, rfl⟩, by decide, by decide, hb_lt, ha_gt, by linarith, ?_, ?_⟩
  · have : (-1 : ℝ) ^ 2 * (infEvalInt 1 (fun _ ↦ 1) - infEvalInt 2 (fun _ ↦ 2)) /
        ((infEvalInt 1 (fun _ ↦ 1) * (1 : ℝ) + 1) *
          (infEvalInt 2 (fun _ ↦ 2) * (1 : ℝ) + 1)) < 0 :=
      div_neg_of_neg_of_pos (by linarith) (by positivity)
    simp only [cfDenSeq_one, cfDenSeq_zero, Nat.cast_one]; linarith
  · have : (-1 : ℝ) ^ 2 * (infEvalInt 1 (fun _ ↦ 1) - infEvalInt 2 (fun _ ↦ 2)) /
        ((infEvalInt 1 (fun _ ↦ 1) * (2 : ℝ) + 1) *
          (infEvalInt 2 (fun _ ↦ 2) * (2 : ℝ) + 1)) < 0 :=
      div_neg_of_neg_of_pos (by linarith) (by positivity)
    simp only [cfDenSeq_one, cfDenSeq_zero, Nat.cast_ofNat, Nat.cast_one]; linarith

/-- Prefix-extension parity contrast: `[0; 1, 1] < [0; 1]` vs `[0; 1, 2] < [0; 1, 2, 1]`. -/
theorem prefix_extension_parity_witness :
    finEvalList 0 [1, 1] = 1 / 2 ∧ finEvalList 0 [1] = 1 ∧
      finEvalList 0 [1, 1] < finEvalList 0 [1] ∧ finEvalList 0 [1, 2] = 2 / 3 ∧
      finEvalList 0 [1, 2, 1] = 3 / 4 ∧ finEvalList 0 [1, 2] < finEvalList 0 [1, 2, 1] := by
  norm_num [finEvalList_cons, finEvalList_nil]

/-- Concrete alternating comparison witnesses at indices `n = 0, 1, 2, 3`. -/
theorem alternating_comparison_witness :
    finEvalList 1 [2] < finEvalList 2 [2] ∧ finEvalList 0 [2] < finEvalList 0 [1] ∧
      finEvalList 0 [1, 1] < finEvalList 0 [1, 2] ∧
      finEvalList 0 [1, 2, 2] < finEvalList 0 [1, 2, 1] ∧
      finEvalList 0 [1, 2, 1] - finEvalList 0 [1, 2, 2] = 1 / 28 ∧
      infEval (fun | 0 => 1 | _ => 1) < infEval (fun | 0 => 2 | _ => 1) ∧
      infEvalInt 0 (fun | 1 => 2 | _ => 1) < infEvalInt 0 (fun | 1 => 1 | _ => 1) ∧
      infEvalInt 0 (fun | 1 => 1 | 2 => 1 | _ => 1) <
        infEvalInt 0 (fun | 1 => 1 | 2 => 2 | _ => 1) ∧
      infEvalInt 0 (fun | 1 => 1 | 2 => 2 | 3 => 2 | _ => 1) <
        infEvalInt 0 (fun | 1 => 1 | 2 => 2 | 3 => 1 | _ => 1) := by
  refine ⟨by norm_num [finEvalList_cons, finEvalList_nil],
    by norm_num [finEvalList_cons, finEvalList_nil],
    by norm_num [finEvalList_cons, finEvalList_nil],
    by norm_num [finEvalList_cons, finEvalList_nil],
    by norm_num [finEvalList_cons, finEvalList_nil], ?_, ?_, ?_, ?_⟩
  · exact (infEval_lt_iff_of_prefix_eq (n := 0) (fun i _ ↦ by cases i <;> simp)
      (fun i _ ↦ by cases i <;> simp) (fun k hk ↦ by omega) (by decide)).mpr
      (Or.inl ⟨⟨0, rfl⟩, by decide⟩)
  · exact (infEvalInt_lt_iff_of_prefix_eq_odd 0 (n := 1) le_rfl
      (fun i _ ↦ by rcases i with _ | _ | _ <;> simp)
      (fun i _ ↦ by rcases i with _ | _ | _ <;> simp)
      (fun k _ _ ↦ by omega) ⟨0, rfl⟩ (by decide)).mpr (by decide)
  · exact (infEvalInt_lt_iff_of_prefix_eq_even 0 (n := 2) (by omega)
      (fun i _ ↦ by rcases i with _ | _ | _ | _ <;> simp)
      (fun i _ ↦ by rcases i with _ | _ | _ | _ <;> simp)
      (fun k _ _ ↦ by have hk : k = 1 := by omega
                      subst hk; rfl) ⟨1, rfl⟩ (by decide)).mpr (by decide)
  · exact (infEvalInt_lt_iff_of_prefix_eq_odd 0 (n := 3) (by omega)
      (fun i _ ↦ by rcases i with _ | _ | _ | _ | _ <;> simp)
      (fun i _ ↦ by rcases i with _ | _ | _ | _ | _ <;> simp)
      (fun k _ _ ↦ by have hk : k = 1 ∨ k = 2 := by omega
                      rcases hk with rfl | rfl <;> rfl) ⟨1, rfl⟩ (by decide)).mpr (by decide)
end CounterexamplesAndWitnesses

end GenContFract
