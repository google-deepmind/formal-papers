module

public import PaperLib.Algebra.ContinuedFractions.Cylinders

import PaperLib.Algebra.ContinuedFractions.Comparison

/-!
# Canonical Finite Expansions, Continuant Quotient Bounds, and Metallic Means

Builds canonical finite continued-fraction characterizations, continuant index splitting and
quotient comparison bounds, and metallic means with constant periodic continued fractions on top
of `Comparison` and `Cylinders`:

1. **Canonical finite expansions and unit-interval trichotomy**: `cfDigit` behavior at `0`, `1`,
   and vanishing Gauss-map iterates; `[0, 1)` trichotomy (`0`, unique canonical finite expansion
   `[0; a₁, …, aₙ]` with `aₙ ≥ 2`, or irrational infinite expansion); cylinder endpoint formulas;
   and strict inequalities against finite convergents.
2. **Continuant splitting and quotient lower bounds**: index-split formula
   `qₙ(c) = qₖ(c) q_{n-k}(σᵏ c) + q_{k-1}(c) q_{n-k-1}(σ^{k+1} c)`, digitwise monotonicity of
   `cfDenSeq`, tail continuant ratio bounds, and Shulga's continuant quotient inequality.
3. **Metallic means and constant periodic continued fractions**: `(k + √(k² + 4)) / 2`, quadratic
   and reciprocal identities, strict monotonicity, closed-form evaluation of
   `infEvalInt 0 (const k)` and `infEval (const k)`, irrationality, Simson-type continuant
   identities, and convergent limits.

## Main declarations

- **Canonical finite expansions & trichotomy**: `cfDigit_at_zero`, `cfDigit_at_one_one`,
  `cfDigit_at_one_of_two_le`, `cfDigit_eq_zero_of_iterate_gaussMap_eq_zero`,
  `cfDigit_eq_zero_of_cfDigit_eq_zero`, `one_le_cfDigit_of_le_of_ne_zero`, `cfDigit_one_mem_Ioc`,
  `mem_openCylinder_of_one_le_cfDigit`, `finEvalInt_zero_eq_cylinderParamEval_zero`,
  `finEvalInt_zero_mem_Ioo`, `cfDigit_finEvalInt_zero`, `cfDigit_finEvalInt_zero_eq_zero`,
  `finEvalInt_zero_canonical_inj`, `exists_cfDigit_eq_finEvalInt_zero_of_not_irrational`,
  `mem_Ico_cf_trichotomy`, `cylinderLeft_of_even_pos`, `cylinderRight_of_even_pos`,
  `cylinderLeft_of_odd_pos`, `cylinderRight_of_odd_pos`,
  `finEvalInt_zero_lt_of_one_le_cfDigit_even`, `lt_finEvalInt_zero_of_one_le_cfDigit_odd`,
  `abs_infEvalInt_sub_finEvalInt_succ_lt`, `strictAnti_abs_infEvalInt_sub_finEvalInt`.
- **Continuant splitting & quotient bounds**: `cfDenSeq_split_eq`, `cfDenSeq_split`,
  `cfDenSeq_le_of_le`, `cfDenSeq_tail_mul_le`, `le_cfDenSeq_tail_mul`, `cfDenSeq_tail_div_bounds`,
  `cfDenSeq_div_ge_of_le`, `cfDenSeq_div_ge_of_le_one`.
- **Metallic means & constant periodic expansions**: `metallicMean`, `metallicMean_def`,
  `metallicMean_zero`, `metallicMean_one`, `metallicMean_two`, `metallicMean_pos`,
  `lt_metallicMean`, `metallicMean_sq`, `metallicMean_sub_inv`, `metallicMean_inv`,
  `metallicMean_inv_pos`, `metallicMean_inv_lt_one`, `metallicMean_inv_add_eq`,
  `metallicMean_strictMono`, `infEvalInt_const_zero_eq_inv`, `infEvalInt_const_eq`,
  `infEval_const_eq`, `irrational_metallicMean_inv`, `irrational_metallicMean`,
  `cfDigit_metallicMean_inv`, `cfNumSeqInt_zero_const_succ`, `finEvalInt_zero_const_succ`,
  `cfDenSeq_const_sq_sub`, `tendsto_cfDenSeq_const_div`.

## References

* Nikita Shulga, *On a Conjecture of Cusick on a sum of Cantor sets*, arXiv:2411.17379 (2024)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology

namespace GenContFract

private lemma iterate_gaussMap_zero (k : ℕ) : gaussMap^[k] (0 : ℝ) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, gaussMap_zero]

/-! ### Canonical Finite Simple Continued Fractions and Unit-Interval Trichotomy -/

section CanonicalFiniteCF

/-- Every canonical partial quotient of `0` vanishes. -/
theorem cfDigit_at_zero (n : ℕ) : cfDigit 0 n = 0 := by
  cases n with
  | zero => simp
  | succ k => rw [cfDigit_succ, iterate_gaussMap_zero, gaussDigit_zero]; rfl

/-- The first canonical partial quotient of `1` equals `1`. -/
theorem cfDigit_at_one_one : cfDigit 1 1 = 1 := by
  rw [cfDigit_succ, Function.iterate_zero_apply, gaussDigit_one]; rfl

/-- Every canonical partial quotient of `1` from index `2` onward vanishes. -/
theorem cfDigit_at_one_of_two_le {n : ℕ} (hn : 2 ≤ n) : cfDigit 1 n = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show k + 2 = (k + 1) + 1 by omega, cfDigit_succ, Function.iterate_succ_apply, gaussMap_one,
    iterate_gaussMap_zero, gaussDigit_zero]; rfl

/-- Zero-persistence: if `gaussMap^[m] x = 0`, then `cfDigit x n = 0` for all `n > m`. -/
theorem cfDigit_eq_zero_of_iterate_gaussMap_eq_zero {x : ℝ} {m n : ℕ}
    (hm : gaussMap^[m] x = 0) (hmn : m < n) : cfDigit x n = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hmn
  rw [show d + (m + 1) = (d + m) + 1 by omega, cfDigit_succ, Function.iterate_add_apply, hm,
    iterate_gaussMap_zero, gaussDigit_zero]; rfl

/-- Zero-persistence by digit index: if `x ∈ [0, 1]` and `cfDigit x m = 0` with `1 ≤ m ≤ n`, then
`cfDigit x n = 0`. -/
theorem cfDigit_eq_zero_of_cfDigit_eq_zero {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) {m n : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) (hz : cfDigit x m = 0) : cfDigit x n = 0 := by
  rcases eq_or_lt_of_le hx.2 with rfl | hx1
  · have hm2 : 2 ≤ m := by
      by_contra hlt
      have hm1 : m = 1 := by omega
      subst hm1
      rw [cfDigit_at_one_one] at hz
      omega
    exact cfDigit_at_one_of_two_le (le_trans hm2 hmn)
  · have hxIco : x ∈ Ico (0 : ℝ) 1 := ⟨hx.1, hx1⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    have hgm : gaussMap^[k] x = 0 := by
      by_contra hne
      have hpos : 0 < gaussMap^[k] x :=
        lt_of_le_of_ne (iterate_gaussMap_mem_Ico hxIco k).1 (Ne.symm hne)
      have hge := (one_le_cfDigit_succ_iff hxIco k).mpr hpos
      omega
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · exact hz
    · exact cfDigit_eq_zero_of_iterate_gaussMap_eq_zero hgm (by omega)

/-- Prefix positivity from a nonzero later digit: if `x ∈ [0, 1]` and `cfDigit x n ≠ 0` with
`1 ≤ m ≤ n`, then `1 ≤ cfDigit x m`. -/
theorem one_le_cfDigit_of_le_of_ne_zero {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) {m n : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) (hne : cfDigit x n ≠ 0) : 1 ≤ cfDigit x m :=
  Nat.pos_of_ne_zero fun hz ↦ hne (cfDigit_eq_zero_of_cfDigit_eq_zero hx hm hmn hz)

/-- First-digit interval characterization on `(0, 1]`: `1 ≤ cfDigit x 1` and
`(cfDigit x 1 + 1)⁻¹ < x ≤ (cfDigit x 1)⁻¹`. -/
theorem cfDigit_one_mem_Ioc {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    1 ≤ cfDigit x 1 ∧ ((cfDigit x 1 : ℝ) + 1)⁻¹ < x ∧ x ≤ (cfDigit x 1 : ℝ)⁻¹ := by
  rcases eq_or_lt_of_le hx.2 with rfl | hx1
  · refine ⟨by rw [cfDigit_at_one_one], ?_⟩
    rw [cfDigit_at_one_one]
    norm_num
  · have hxIco : x ∈ Ico (0 : ℝ) 1 := ⟨hx.1.le, hx1⟩
    have hd1 : 1 ≤ cfDigit x 1 := (one_le_cfDigit_succ_iff hxIco 0).mpr hx.1
    have hcyl : x ∈ cylinder (cfDigit x) 1 :=
      mem_cylinder_of_cfDigit_eq hxIco (fun j hj1 hj2 ↦ by
        obtain rfl : j = 1 := by omega
        exact hd1) fun _ _ _ ↦ rfl
    rw [cylinder_one, mem_Ioc, one_div, one_div] at hcyl
    exact ⟨hd1, hcyl.1, hcyl.2⟩

/-- If `x ∈ [0, 1)` has positive digits through index `n + 1`, then `x` lies in the open
fundamental cylinder `openCylinder (cfDigit x) n`. -/
theorem mem_openCylinder_of_one_le_cfDigit {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) {n : ℕ}
    (hd : ∀ j, 1 ≤ j → j ≤ n + 1 → 1 ≤ cfDigit x j) : x ∈ openCylinder (cfDigit x) n := by
  have hdn : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ cfDigit x j := fun j h1 h2 ↦ hd j h1 (by omega)
  have ht : gaussMap^[n] x ∈ Ioo (0 : ℝ) 1 :=
    ⟨(one_le_cfDigit_succ_iff hx n).mp (hd (n + 1) (by omega) le_rfl),
      (iterate_gaussMap_mem_Ico hx n).2⟩
  rw [openCylinder_eq_image hdn]
  refine ⟨gaussMap^[n] x, ht, ?_⟩
  rw [cylinderParamEval_eq_foldr hdn ht.1.le]
  exact (eq_foldr_gaussBranch_cfDigit hx n).symm

/-- Under `1 ≤ a j` for `1 ≤ j ≤ n`, `finEvalInt 0 a n = cylinderParamEval a n 0`. -/
theorem finEvalInt_zero_eq_cylinderParamEval_zero {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) : finEvalInt 0 a n = cylinderParamEval a n 0 := by
  rw [finEvalInt_eq_div 0 ha, cylinderParamEval_at_zero]

/-- Under `1 ≤ n`, `1 ≤ a j` (`1 ≤ j ≤ n`), and `2 ≤ a n`, `finEvalInt 0 a n ∈ (0, 1)`. -/
theorem finEvalInt_zero_mem_Ioo {a : ℕ → ℕ} {n : ℕ} (hn : 1 ≤ n)
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) (hlast : 2 ≤ a n) :
    finEvalInt 0 a n ∈ Ioo (0 : ℝ) 1 := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · have ha1 : (2 : ℝ) ≤ a 1 := by exact_mod_cast hlast
    rw [finEvalInt_eq_div 0 ha, cfNumSeqInt_one, cfDenSeq_one]
    simp only [zero_mul, zero_add, Int.cast_one, mem_Ioo]
    exact ⟨div_pos one_pos (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
  · have hmem : finEvalInt 0 a n ∈ closedCylinder a n := by
      rw [finEvalInt_zero_eq_cylinderParamEval_zero ha, closedCylinder_eq_image ha]
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    exact closedCylinder_subset_Ioo_zero_one_of_two_le hgt ha hmem

/-- Canonical finite CF inversion (with `1 ≤ a j` on `1 ≤ j ≤ n` and `n ≤ 1 ∨ 2 ≤ a n`):
`cfDigit (finEvalInt 0 a n) k = a k` for `1 ≤ k ≤ n`. -/
theorem cfDigit_finEvalInt_zero {a : ℕ → ℕ} {n : ℕ} (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j)
    (hcond : n ≤ 1 ∨ 2 ≤ a n) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    cfDigit (finEvalInt 0 a n) k = a k := by
  rw [finEvalInt_zero_eq_cylinderParamEval_zero ha]
  have hcond' : n ≤ 1 ∨ (0 : ℝ) < 0 ∨ 2 ≤ a n := by
    rcases hcond with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  exact (cfDigit_eq_of_cylinderParamEval ha le_rfl zero_lt_one hcond').2 k hk1 hkn

/-- Vanishing tail digits of a canonical finite CF (with `1 ≤ a j` on `1 ≤ j ≤ n` and
`n ≤ 1 ∨ 2 ≤ a n`): `cfDigit (finEvalInt 0 a n) k = 0` for `n < k`. -/
theorem cfDigit_finEvalInt_zero_eq_zero {a : ℕ → ℕ} {n : ℕ} (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j)
    (hcond : n ≤ 1 ∨ 2 ≤ a n) {k : ℕ} (hnk : n < k) :
    cfDigit (finEvalInt 0 a n) k = 0 := by
  have hcond' : n ≤ 1 ∨ (0 : ℝ) < 0 ∨ 2 ≤ a n := by
    rcases hcond with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  have hgm := (cfDigit_eq_of_cylinderParamEval ha le_rfl zero_lt_one hcond').1
  rw [← finEvalInt_zero_eq_cylinderParamEval_zero ha] at hgm
  exact cfDigit_eq_zero_of_iterate_gaussMap_eq_zero hgm hnk

/-- Uniqueness of canonical finite continued fractions (`a m ≥ 2` and `b n ≥ 2`): equal evaluations
force equal lengths and identical partial quotients on `1 ≤ k ≤ m`. -/
theorem finEvalInt_zero_canonical_inj {a b : ℕ → ℕ} {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (ha : ∀ j, 1 ≤ j → j ≤ m → 1 ≤ a j) (hb : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ b j)
    (hla : 2 ≤ a m) (hlb : 2 ≤ b n) (heq : finEvalInt 0 a m = finEvalInt 0 b n) :
    m = n ∧ ∀ k, 1 ≤ k → k ≤ m → a k = b k := by
  have hmn : m = n := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := cfDigit_finEvalInt_zero hb (Or.inr hlb) hn le_rfl
      have h2 := cfDigit_finEvalInt_zero_eq_zero ha (Or.inr hla) hlt
      have hbpos := hb n hn le_rfl
      rw [heq, h1] at h2; omega
    · have h1 := cfDigit_finEvalInt_zero ha (Or.inr hla) hm le_rfl
      have h2 := cfDigit_finEvalInt_zero_eq_zero hb (Or.inr hlb) hgt
      have hapos := ha m hm le_rfl
      rw [← heq, h1] at h2; omega
  refine ⟨hmn, fun k hk1 hkm ↦ ?_⟩
  have h1 := cfDigit_finEvalInt_zero ha (Or.inr hla) hk1 hkm
  have h2 := cfDigit_finEvalInt_zero hb (Or.inr hlb) hk1 (hmn ▸ hkm)
  rw [← h1, heq, h2]

/-- Every nonzero rational number `x ∈ [0, 1)` admits a finite canonical continued-fraction
expansion `x = finEvalInt 0 (cfDigit x) n` with `n ≥ 1`, positive digits up to `n`,
`2 ≤ cfDigit x n`, and `cfDigit x k = 0` for all `k > n`. -/
theorem exists_cfDigit_eq_finEvalInt_zero_of_not_irrational {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1)
    (hne0 : x ≠ 0) (hrat : ¬ Irrational x) :
    ∃ n : ℕ, 1 ≤ n ∧ (∀ j, 1 ≤ j → j ≤ n → 1 ≤ cfDigit x j) ∧ 2 ≤ cfDigit x n ∧
      (∀ k, n < k → cfDigit x k = 0) ∧ x = finEvalInt 0 (cfDigit x) n := by
  classical
  have hex : ∃ m : ℕ, gaussMap^[m] x = 0 := by
    by_contra hnone
    push Not at hnone
    have hall : ∀ k, 1 ≤ cfDigit x (k + 1) := fun k ↦
      (one_le_cfDigit_succ_iff hx k).mpr
        (lt_of_le_of_ne (iterate_gaussMap_mem_Ico hx k).1 (Ne.symm (hnone k)))
    exact hrat (irrational_of_one_le_cfDigit hx fun k hk ↦ by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk; exact hall j)
  let m := Nat.find hex
  have hm0 : gaussMap^[m] x = 0 := Nat.find_spec hex
  have hmmin : ∀ j < m, gaussMap^[j] x ≠ 0 := fun j hj ↦ Nat.find_min hex hj
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero fun hz ↦ by
    have hz0 : gaussMap^[0] x = 0 := hz ▸ hm0
    exact hne0 hz0
  have hpos : ∀ j, 1 ≤ j → j ≤ m → 1 ≤ cfDigit x j := by
    intro j hj1 hjm
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hj1
    exact (one_le_cfDigit_succ_iff hx s).mpr
      (lt_of_le_of_ne (iterate_gaussMap_mem_Ico hx s).1 (Ne.symm (hmmin s (by omega))))
  have hlast : 2 ≤ cfDigit x m := by
    obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le' hm1
    have hs' : s + 1 = m := hs.symm
    set y : ℝ := gaussMap^[s] x
    have hyIco := iterate_gaussMap_mem_Ico hx s
    have hy0 : 0 < y := lt_of_le_of_ne hyIco.1 (Ne.symm (hmmin s (by omega)))
    have hgm : gaussMap y = 0 := by
      have hm0' : gaussMap^[s + 1] x = 0 := hs' ▸ hm0
      simpa [y, Nat.succ_eq_add_one, Function.iterate_succ_apply'] using hm0'
    have hinv : (cfDigit x (s + 1) : ℝ) = y⁻¹ := by
      rw [cfDigit_succ_cast_real hx s]
      have hadd := gaussDigit_add_gaussMap y
      rw [hgm, add_zero] at hadd
      exact hadd
    have hgt1 : (1 : ℝ) < (cfDigit x (s + 1) : ℝ) := by
      rw [hinv]; exact (one_lt_inv₀ hy0).mpr hyIco.2
    have hnat : 1 < cfDigit x (s + 1) := by exact_mod_cast hgt1
    rw [hs'] at hnat; omega
  have htail : ∀ k, m < k → cfDigit x k = 0 := fun k hmk ↦
    cfDigit_eq_zero_of_iterate_gaussMap_eq_zero hm0 hmk
  have heq : x = finEvalInt 0 (cfDigit x) m := by
    rw [finEvalInt_def, finEvalList_def, Int.cast_zero, zero_add,
      finEvalTail_eq_foldr, List.map_map]
    simpa [Function.comp_def, hm0] using eq_foldr_gaussBranch_cfDigit hx m
  exact ⟨m, hm1, hpos, hlast, htail, heq⟩

/-- **Unit-interval continued-fraction trichotomy**: every `x ∈ [0, 1)` is either `0` (with
vanishing digits), a canonical finite continued fraction `[0; a₁, …, aₙ]` with `aₙ ≥ 2`, or an
irrational infinite continued fraction `[0; a₁, a₂, …]`. -/
theorem mem_Ico_cf_trichotomy {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    (x = 0 ∧ ∀ n, cfDigit x n = 0) ∨
      (∃ n : ℕ, 1 ≤ n ∧ (∀ j, 1 ≤ j → j ≤ n → 1 ≤ cfDigit x j) ∧ 2 ≤ cfDigit x n ∧
        (∀ k, n < k → cfDigit x k = 0) ∧ x = finEvalInt 0 (cfDigit x) n) ∨
      (Irrational x ∧ (∀ n, 1 ≤ n → 1 ≤ cfDigit x n) ∧ x = infEvalInt 0 (cfDigit x)) := by
  by_cases hx0 : x = 0
  · subst hx0; exact Or.inl ⟨rfl, cfDigit_at_zero⟩
  · by_cases hirr : Irrational x
    · have hall := (irrational_iff_forall_one_le_cfDigit hx).mp hirr
      exact Or.inr (Or.inr ⟨hirr, hall, eq_infEvalInt_of_one_le_cfDigit hx hall⟩)
    · exact Or.inr (Or.inl (exists_cfDigit_eq_finEvalInt_zero_of_not_irrational hx hx0 hirr))

/-- At even `n : ℕ` (with `1 ≤ a j` for `1 ≤ j ≤ n`), `cylinderLeft a n = finEvalInt 0 a n`. -/
theorem cylinderLeft_of_even_pos {a : ℕ → ℕ} {n : ℕ} (he : Even n)
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) :
    cylinderLeft a n = finEvalInt 0 a n := by
  rw [cylinderLeft_of_even a he, finEvalInt_eq_div 0 ha]

/-- At even `n ≥ 1` (with `1 ≤ a j` for `1 ≤ j ≤ n`),
`cylinderRight a n = finEvalInt 0 (Function.update a n (a n + 1)) n`. -/
theorem cylinderRight_of_even_pos {a : ℕ → ℕ} {n : ℕ} (hn : 1 ≤ n) (he : Even n)
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) :
    cylinderRight a n = finEvalInt 0 (Function.update a n (a n + 1)) n := by
  have ha' : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ Function.update a n (a n + 1) j := fun j h1 h2 ↦ by
    by_cases hjn : j = n
    · subst hjn; simp
    · rw [Function.update_of_ne hjn]; exact ha j h1 h2
  rw [cylinderRight_of_even a he, cfNumZeroPrev_eq_sub_one a hn, cfDenPrev_eq_sub_one a hn,
    finEvalInt_eq_div 0 ha', cfNumSeqInt_update_succ_eq_add 0 a hn,
    cfDenSeq_update_succ_eq_add a hn]
  push_cast; rfl

/-- At odd `n` (with `1 ≤ a j` for `1 ≤ j ≤ n`), `cylinderRight a n = finEvalInt 0 a n`. -/
theorem cylinderRight_of_odd_pos {a : ℕ → ℕ} {n : ℕ} (ho : Odd n)
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) :
    cylinderRight a n = finEvalInt 0 a n := by
  rw [cylinderRight_of_odd a ho, finEvalInt_eq_div 0 ha]

/-- At odd `n` (with `1 ≤ a j` for `1 ≤ j ≤ n`),
`cylinderLeft a n = finEvalInt 0 (Function.update a n (a n + 1)) n`. -/
theorem cylinderLeft_of_odd_pos {a : ℕ → ℕ} {n : ℕ} (ho : Odd n)
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) :
    cylinderLeft a n = finEvalInt 0 (Function.update a n (a n + 1)) n := by
  have hn : 1 ≤ n := by obtain ⟨k, rfl⟩ := ho; omega
  have ha' : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ Function.update a n (a n + 1) j := fun j h1 h2 ↦ by
    by_cases hjn : j = n
    · subst hjn; simp
    · rw [Function.update_of_ne hjn]; exact ha j h1 h2
  rw [cylinderLeft_of_odd a ho, cfNumZeroPrev_eq_sub_one a hn, cfDenPrev_eq_sub_one a hn,
    finEvalInt_eq_div 0 ha', cfNumSeqInt_update_succ_eq_add 0 a hn,
    cfDenSeq_update_succ_eq_add a hn]
  push_cast; rfl

/-- If `x ∈ [0, 1)` has `n + 1` positive digits and `1 ≤ n` with `Even n`, then
`finEvalInt 0 (cfDigit x) n < x` and
`x < finEvalInt 0 (Function.update (cfDigit x) n (cfDigit x n + 1)) n`. -/
theorem finEvalInt_zero_lt_of_one_le_cfDigit_even {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) {n : ℕ}
    (hn : 1 ≤ n) (he : Even n) (hd : ∀ j, 1 ≤ j → j ≤ n + 1 → 1 ≤ cfDigit x j) :
    finEvalInt 0 (cfDigit x) n < x ∧
      x < finEvalInt 0 (Function.update (cfDigit x) n (cfDigit x n + 1)) n := by
  have hdn : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ cfDigit x j := fun j h1 h2 ↦ hd j h1 (by omega)
  have hcyl : x ∈ cylinder (cfDigit x) (n + 1) :=
    mem_cylinder_of_cfDigit_eq hx hd fun _ _ _ ↦ rfl
  have hcyl_n : x ∈ cylinder (cfDigit x) n :=
    mem_cylinder_of_cfDigit_eq hx hdn fun _ _ _ ↦ rfl
  simp only [cylinder_def, he, ↓reduceIte, cylinderLeft_of_even_pos he hdn,
    cylinderRight_of_even_pos hn he hdn, mem_Ico] at hcyl_n
  have ho : Odd (n + 1) := he.add_odd odd_one
  let b : ℕ → ℕ := Function.update (cfDigit x) (n + 1) (cfDigit x (n + 1) + 1)
  have hb : ∀ j, 1 ≤ j → j ≤ n + 1 → 1 ≤ b j := fun j hj1 hj2 ↦ by
    by_cases hjn : j = n + 1
    · subst hjn; simp [b]
    · simp only [b, Function.update_of_ne hjn]; exact hd j hj1 hj2
  simp only [cylinder_def, Nat.not_even_iff_odd.mpr ho, ↓reduceIte,
    cylinderLeft_of_odd_pos ho hd, cylinderRight_of_odd_pos ho hd, mem_Ioc] at hcyl
  have hlt : finEvalInt 0 (cfDigit x) n < finEvalInt 0 b (n + 1) :=
    (finEvalInt_lt_finEvalInt_iff_even 0 (Nat.lt_succ_self n)
      (fun k _ hkn ↦ (Function.update_of_ne (by omega) _ _).symm) hb).mpr he
  exact ⟨lt_trans hlt hcyl.1, hcyl_n.2⟩

/-- If `x ∈ [0, 1)` has `n + 1` positive digits and `Odd n`, then
`finEvalInt 0 (Function.update (cfDigit x) n (cfDigit x n + 1)) n < x` and
`x < finEvalInt 0 (cfDigit x) n`. -/
theorem lt_finEvalInt_zero_of_one_le_cfDigit_odd {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) {n : ℕ}
    (ho : Odd n) (hd : ∀ j, 1 ≤ j → j ≤ n + 1 → 1 ≤ cfDigit x j) :
    finEvalInt 0 (Function.update (cfDigit x) n (cfDigit x n + 1)) n < x ∧
      x < finEvalInt 0 (cfDigit x) n := by
  have hdn : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ cfDigit x j := fun j h1 h2 ↦ hd j h1 (by omega)
  have hcyl : x ∈ cylinder (cfDigit x) (n + 1) :=
    mem_cylinder_of_cfDigit_eq hx hd fun _ _ _ ↦ rfl
  have hcyl_n : x ∈ cylinder (cfDigit x) n :=
    mem_cylinder_of_cfDigit_eq hx hdn fun _ _ _ ↦ rfl
  simp only [cylinder_def, Nat.not_even_iff_odd.mpr ho, ↓reduceIte,
    cylinderLeft_of_odd_pos ho hdn, cylinderRight_of_odd_pos ho hdn, mem_Ioc] at hcyl_n
  have he : Even (n + 1) := ho.add_odd odd_one
  have hn1 : 1 ≤ n + 1 := by omega
  let b : ℕ → ℕ := Function.update (cfDigit x) (n + 1) (cfDigit x (n + 1) + 1)
  have hb : ∀ j, 1 ≤ j → j ≤ n + 1 → 1 ≤ b j := fun j hj1 hj2 ↦ by
    by_cases hjn : j = n + 1
    · subst hjn; simp [b]
    · simp only [b, Function.update_of_ne hjn]; exact hd j hj1 hj2
  simp only [cylinder_def, he, ↓reduceIte, cylinderLeft_of_even_pos he hd,
    cylinderRight_of_even_pos hn1 he hd, mem_Ico] at hcyl
  have hle : finEvalInt 0 b (n + 1) ≤ finEvalInt 0 (cfDigit x) n := by
    rw [← not_lt, finEvalInt_lt_finEvalInt_iff_even 0 (Nat.lt_succ_self n)
      (fun k _ hkn ↦ (Function.update_of_ne (by omega) _ _).symm) hb]
    exact Nat.not_even_iff_odd.mpr ho
  exact ⟨hcyl_n.1, lt_of_lt_of_le hcyl.2 hle⟩

/-- Strict approximation decay at consecutive convergents (for `1 ≤ a i` on `1 ≤ i`):
`|infEvalInt a₀ a - finEvalInt a₀ a (n + 1)| < |infEvalInt a₀ a - finEvalInt a₀ a n|`. -/
theorem abs_infEvalInt_sub_finEvalInt_succ_lt (a₀ : ℤ) {a : ℕ → ℕ}
    (ha : ∀ i, 1 ≤ i → 1 ≤ a i) (n : ℕ) :
    |infEvalInt a₀ a - finEvalInt a₀ a (n + 1)| < |infEvalInt a₀ a - finEvalInt a₀ a n| := by
  have hup := (abs_infEvalInt_sub_finEvalInt_pred_bounds a₀ ha (n := n + 2) (by omega)).2
  have hlo := (abs_infEvalInt_sub_finEvalInt_pred_bounds a₀ ha (n := n + 1) (by omega)).1
  rw [show n + 2 - 1 = n + 1 by omega] at hup
  rw [show n + 1 - 1 = n by omega] at hlo
  have hqn : 0 < cfDenSeq a n := cfDenSeq_pos fun j hj _ ↦ ha j hj
  have hqn1 : 0 < cfDenSeq a (n + 1) := cfDenSeq_pos fun j hj _ ↦ ha j hj
  have hmono : cfDenSeq a n ≤ cfDenSeq a (n + 1) :=
    cfDenSeq_mono (fun j hj _ ↦ ha j hj) (Nat.le_succ n)
  have hsum : cfDenSeq a (n + 1) + cfDenSeq a n ≤ cfDenSeq a (n + 2) := by
    rw [cfDenSeq_add_two]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (ha (n + 2) (by omega))) _
  have hden_nat : cfDenSeq a n * (cfDenSeq a (n + 1) + cfDenSeq a n) ≤
      cfDenSeq a (n + 1) * cfDenSeq a (n + 2) :=
    Nat.mul_le_mul hmono hsum
  have hden_pos : (0 : ℝ) < (cfDenSeq a n : ℝ) * ((cfDenSeq a (n + 1) : ℝ) + cfDenSeq a n) := by
    positivity
  have hden_le : (cfDenSeq a n : ℝ) * ((cfDenSeq a (n + 1) : ℝ) + cfDenSeq a n) ≤
      (cfDenSeq a (n + 1) : ℝ) * cfDenSeq a (n + 2) := by
    exact_mod_cast hden_nat
  exact lt_trans (lt_of_lt_of_le hup (one_div_le_one_div_of_le hden_pos hden_le)) hlo

/-- Strict monotonicity of the convergent approximation errors
`|infEvalInt a₀ a - finEvalInt a₀ a n|` in `n` (for `1 ≤ a i` on `1 ≤ i`). -/
theorem strictAnti_abs_infEvalInt_sub_finEvalInt (a₀ : ℤ) {a : ℕ → ℕ}
    (ha : ∀ i, 1 ≤ i → 1 ≤ a i) :
    StrictAnti fun n ↦ |infEvalInt a₀ a - finEvalInt a₀ a n| :=
  strictAnti_nat_of_succ_lt (abs_infEvalInt_sub_finEvalInt_succ_lt a₀ ha)

end CanonicalFiniteCF

/-! ### Continuant Index Splitting and Shulga's Quotient Lower Bound -/

section ContinuantSplitAndQuotient

/-- Uniform continuant index-split formula for all `k + 1 ≤ n`:
`qₙ(c) = qₖ(c) q_{n-k}(σᵏ c) + cfDenPrev c k * q_{n-k-1}(σ^{k+1} c)`. -/
theorem cfDenSeq_split_eq (c : ℕ → ℕ) {k n : ℕ} (hkn : k + 1 ≤ n) :
    cfDenSeq c n =
      cfDenSeq c k * cfDenSeq (fun i ↦ c (k + i)) (n - k) +
        cfDenPrev c k * cfDenSeq (fun i ↦ c (k + 1 + i)) (n - k - 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hkn
  have hn1 : d + (k + 1) - k = d + 1 := by omega
  rw [hn1, Nat.add_sub_cancel]
  clear hn1 hkn
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    rcases d with _ | _ | m
    · simp [cfDenSeq_succ_eq_mul_add_prev, mul_comm]
    · rw [show 1 + (k + 1) = (k + 1) + 1 by omega,
        show k + 1 + 1 = k + 2 by omega,
        show (2 : ℕ) = 0 + 2 from rfl,
        cfDenSeq_add_two c k, cfDenSeq_succ_eq_mul_add_prev c k,
        cfDenSeq_add_two (fun i ↦ c (k + i)) 0]
      simp [Nat.add_assoc]; ring
    · have ih1 := ih (m + 1) (by omega)
      have ih0 := ih m (by omega)
      rw [show (m + 2) + (k + 1) = (k + m + 1) + 2 by omega, cfDenSeq_add_two c (k + m + 1),
        show k + m + 1 + 2 = k + (m + 3) by omega,
        show k + m + 1 + 1 = (m + 1) + (k + 1) by omega,
        show k + m + 1 = m + (k + 1) by omega, ih1, ih0,
        show m + 2 + 1 = (m + 1) + 2 by omega,
        cfDenSeq_add_two (fun i ↦ c (k + i)) (m + 1),
        cfDenSeq_add_two (fun i ↦ c (k + 1 + i)) m]
      simp only [show k + (m + 1 + 2) = k + (m + 3) by omega,
        show k + 1 + (m + 2) = k + (m + 3) by omega]
      ring

/-- Continuant index-split formula for `1 ≤ k` and `k + 1 ≤ n`:
`qₙ(c) = qₖ(c) q_{n-k}(σᵏ c) + q_{k-1}(c) q_{n-k-1}(σ^{k+1} c)`. -/
theorem cfDenSeq_split (c : ℕ → ℕ) {k n : ℕ} (hk : 1 ≤ k) (hkn : k + 1 ≤ n) :
    cfDenSeq c n =
      cfDenSeq c k * cfDenSeq (fun i ↦ c (k + i)) (n - k) +
        cfDenSeq c (k - 1) * cfDenSeq (fun i ↦ c (k + 1 + i)) (n - k - 1) := by
  rw [cfDenSeq_split_eq c hkn, cfDenPrev_eq_sub_one c hk]

/-- Unconditional digitwise monotonicity of `cfDenSeq`: if `c j ≤ b j` for `1 ≤ j ≤ n`, then
`cfDenSeq c n ≤ cfDenSeq b n`. -/
theorem cfDenSeq_le_of_le {c b : ℕ → ℕ} {n : ℕ} (hcb : ∀ j, 1 ≤ j → j ≤ n → c j ≤ b j) :
    cfDenSeq c n ≤ cfDenSeq b n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · simp
    · simpa using hcb 1 le_rfl le_rfl
    · have ih1 := ih (k + 1) (by omega) fun j h1 h2 ↦ hcb j h1 (by omega)
      have ih0 := ih k (by omega) fun j h1 h2 ↦ hcb j h1 (by omega)
      rw [cfDenSeq_add_two, cfDenSeq_add_two]
      exact Nat.add_le_add (Nat.mul_le_mul (hcb (k + 2) (by omega) le_rfl) ih1) ih0

/-- Lower bound for a shifted tail continuant: `c (k + 1) * q_{n-k-1}(σ^{k+1} c) ≤ q_{n-k}(σᵏ c)`
for `k + 1 ≤ n`. -/
theorem cfDenSeq_tail_mul_le (c : ℕ → ℕ) {k n : ℕ} (hkn : k + 1 ≤ n) :
    c (k + 1) * cfDenSeq (fun i ↦ c (k + 1 + i)) (n - k - 1) ≤
      cfDenSeq (fun i ↦ c (k + i)) (n - k) := by
  have h := cfDenSeq_mul_le (fun i ↦ c (k + i)) 1 (n - k - 1)
  have heq1 : cfDenSeq (fun i ↦ c (k + i)) 1 = c (k + 1) := by simp
  have heq2 : (fun i ↦ c (k + (1 + i))) = fun i ↦ c (k + 1 + i) := by
    ext i; congr 1; omega
  have heq3 : 1 + (n - k - 1) = n - k := by omega
  rwa [heq1, heq2, heq3] at h

/-- Upper bound for a shifted tail continuant when `1 ≤ c j` (`k + 1 ≤ j ≤ n`):
`q_{n-k}(σᵏ c) ≤ (c (k + 1) + 1) * q_{n-k-1}(σ^{k+1} c)`. -/
theorem le_cfDenSeq_tail_mul {c : ℕ → ℕ} {k n : ℕ} (hkn : k + 1 ≤ n)
    (hc : ∀ j, k + 1 ≤ j → j ≤ n → 1 ≤ c j) :
    cfDenSeq (fun i ↦ c (k + i)) (n - k) ≤
      (c (k + 1) + 1) * cfDenSeq (fun i ↦ c (k + 1 + i)) (n - k - 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hkn
  have hn1 : d + (k + 1) - k = d + 1 := by omega
  rw [hn1, Nat.add_sub_cancel]
  rcases d with _ | m
  · simp
  · have hsplit := cfDenSeq_split (fun i ↦ c (k + i)) (k := 1) (n := m + 2) le_rfl (by omega)
    rw [show m + 2 - 1 = m + 1 by omega, show m + 1 - 1 = m by omega, cfDenSeq_one,
      cfDenSeq_zero, one_mul,
      show (fun i ↦ c (k + (1 + i))) = fun i ↦ c (k + 1 + i) by ext i; congr 1; omega,
      show (fun i ↦ c (k + (2 + i))) = fun i ↦ c (k + 1 + (1 + i)) by ext i; congr 1; omega]
      at hsplit
    have hmul := cfDenSeq_mul_le (fun i ↦ c (k + 1 + i)) 1 m
    have hc2 : 1 ≤ c (k + 1 + 1) := hc (k + 2) (by omega) (by omega)
    have hsub : cfDenSeq (fun i ↦ c (k + 1 + (1 + i))) m ≤
        cfDenSeq (fun i ↦ c (k + 1 + i)) (m + 1) := by
      have h1 : cfDenSeq (fun i ↦ c (k + 1 + i)) 1 = c (k + 1 + 1) := by simp
      rw [h1, Nat.add_comm 1 m] at hmul
      exact le_trans (Nat.le_mul_of_pos_left _ hc2) hmul
    rw [hsplit]
    calc c (k + 1) * cfDenSeq (fun i ↦ c (k + 1 + i)) (m + 1) +
          cfDenSeq (fun i ↦ c (k + 1 + (1 + i))) m
      _ ≤ c (k + 1) * cfDenSeq (fun i ↦ c (k + 1 + i)) (m + 1) +
          cfDenSeq (fun i ↦ c (k + 1 + i)) (m + 1) := Nat.add_le_add_left hsub _
      _ = (c (k + 1) + 1) * cfDenSeq (fun i ↦ c (k + 1 + i)) (m + 1) := by ring

/-- Two-sided tail continuant ratio bounds (`k + 1 ≤ n`, `1 ≤ c j` for `k + 1 ≤ j ≤ n`):
`1 / (c (k + 1) + 1) ≤ q_{n-k-1}(σ^{k+1} c) / q_{n-k}(σᵏ c) ≤ 1 / c (k + 1)`. -/
theorem cfDenSeq_tail_div_bounds {c : ℕ → ℕ} {k n : ℕ} (hkn : k + 1 ≤ n)
    (hc : ∀ j, k + 1 ≤ j → j ≤ n → 1 ≤ c j) :
    1 / ((c (k + 1) : ℝ) + 1) ≤
        (cfDenSeq (fun i ↦ c (k + 1 + i)) (n - k - 1) : ℝ) /
          cfDenSeq (fun i ↦ c (k + i)) (n - k) ∧
      (cfDenSeq (fun i ↦ c (k + 1 + i)) (n - k - 1) : ℝ) /
          cfDenSeq (fun i ↦ c (k + i)) (n - k) ≤
        1 / (c (k + 1) : ℝ) := by
  have hApos : (0 : ℝ) < cfDenSeq (fun i ↦ c (k + i)) (n - k) := by
    refine Nat.cast_pos.mpr (cfDenSeq_pos fun j hj1 hj2 ↦ ?_)
    exact hc (k + j) (by omega) (by omega)
  have hBpos : (0 : ℝ) < cfDenSeq (fun i ↦ c (k + 1 + i)) (n - k - 1) := by
    refine Nat.cast_pos.mpr (cfDenSeq_pos fun j hj1 hj2 ↦ ?_)
    exact hc (k + 1 + j) (by omega) (by omega)
  have hc1 : (0 : ℝ) < c (k + 1) := Nat.cast_pos.mpr (hc (k + 1) le_rfl hkn)
  have hlo : (cfDenSeq (fun i ↦ c (k + i)) (n - k) : ℝ) ≤
      ((c (k + 1) : ℝ) + 1) * cfDenSeq (fun i ↦ c (k + 1 + i)) (n - k - 1) := by
    exact_mod_cast le_cfDenSeq_tail_mul hkn hc
  have hhi : (c (k + 1) : ℝ) * cfDenSeq (fun i ↦ c (k + 1 + i)) (n - k - 1) ≤
      cfDenSeq (fun i ↦ c (k + i)) (n - k) := by
    exact_mod_cast cfDenSeq_tail_mul_le c hkn
  constructor
  · rw [div_le_div_iff₀ (by positivity) hApos, one_mul]
    linarith
  · rw [div_le_div_iff₀ hApos hc1, one_mul]
    linarith

/-- **Shulga's continuant quotient lower bound** (`1 ≤ k ≤ n - 1`, `c j ≤ b j` and `1 ≤ c j` on
`1 ≤ j ≤ n`):
`qₙ(b) / qₙ(c) ≥ 1 + (qₖ(b) - qₖ(c) + (q_{k-1}(b) - q_{k-1}(c)) / (c_{k+1} + 1))`
divided by `(qₖ(c) + q_{k-1}(c) / c_{k+1})`. -/
theorem cfDenSeq_div_ge_of_le {c b : ℕ → ℕ} {k n : ℕ} (hk1 : 1 ≤ k) (hkn : k + 1 ≤ n)
    (hc : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ c j) (hcb : ∀ j, 1 ≤ j → j ≤ n → c j ≤ b j) :
    1 + ((cfDenSeq b k : ℝ) - cfDenSeq c k +
        ((cfDenSeq b (k - 1) : ℝ) - cfDenSeq c (k - 1)) / ((c (k + 1) : ℝ) + 1)) /
      ((cfDenSeq c k : ℝ) + (cfDenSeq c (k - 1) : ℝ) / (c (k + 1) : ℝ)) ≤
      (cfDenSeq b n : ℝ) / cfDenSeq c n := by
  let d : ℕ → ℕ := fun j ↦ if j ≤ k then b j else c j
  have hdb : ∀ j, 1 ≤ j → j ≤ n → d j ≤ b j := fun j h1 h2 ↦ by
    dsimp [d]; split_ifs
    · exact le_rfl
    · exact hcb j h1 h2
  have hdb_nat : cfDenSeq d n ≤ cfDenSeq b n := cfDenSeq_le_of_le hdb
  have hdc_split := cfDenSeq_split d hk1 hkn
  have hc_split := cfDenSeq_split c hk1 hkn
  have hd_pre_k : cfDenSeq d k = cfDenSeq b k := cfDenSeq_congr fun j _ hj2 ↦ by
    simp [d, hj2]
  have hd_pre_km1 : cfDenSeq d (k - 1) = cfDenSeq b (k - 1) := cfDenSeq_congr fun j _ hj2 ↦ by
    simp [d, show j ≤ k by omega]
  have hd_suf_1 : cfDenSeq (fun i ↦ d (k + i)) (n - k) = cfDenSeq (fun i ↦ c (k + i)) (n - k) :=
    cfDenSeq_congr fun j hj1 _ ↦ by simp [d, show ¬ (k + j ≤ k) by omega]
  have hd_suf_2 : cfDenSeq (fun i ↦ d (k + 1 + i)) (n - k - 1) =
      cfDenSeq (fun i ↦ c (k + 1 + i)) (n - k - 1) :=
    cfDenSeq_congr fun j hj1 _ ↦ by simp [d, show ¬ (k + 1 + j ≤ k) by omega]
  rw [hd_pre_k, hd_pre_km1, hd_suf_1, hd_suf_2] at hdc_split
  set A : ℝ := (cfDenSeq (fun i ↦ c (k + i)) (n - k) : ℝ)
  set B : ℝ := (cfDenSeq (fun i ↦ c (k + 1 + i)) (n - k - 1) : ℝ)
  have hApos : 0 < A := Nat.cast_pos.mpr (cfDenSeq_pos fun j hj1 hj2 ↦ hc (k + j) (by omega)
    (by omega))
  have hqc_pos : (0 : ℝ) < cfDenSeq c k :=
    Nat.cast_pos.mpr (cfDenSeq_pos fun j h1 h2 ↦ hc j h1 (by omega))
  have hqcm_pos : (0 : ℝ) < cfDenSeq c (k - 1) :=
    Nat.cast_pos.mpr (cfDenSeq_pos fun j h1 h2 ↦ hc j h1 (by omega))
  have hqn_pos : (0 : ℝ) < cfDenSeq c n := Nat.cast_pos.mpr (cfDenSeq_pos hc)
  have hc1_pos : (0 : ℝ) < c (k + 1) := Nat.cast_pos.mpr (hc (k + 1) (by omega) hkn)
  have hqk_le : (cfDenSeq c k : ℝ) ≤ cfDenSeq b k := by
    exact_mod_cast cfDenSeq_le_of_le fun j h1 h2 ↦ hcb j h1 (by omega)
  have hqkm_le : (cfDenSeq c (k - 1) : ℝ) ≤ cfDenSeq b (k - 1) := by
    exact_mod_cast cfDenSeq_le_of_le fun j h1 h2 ↦ hcb j h1 (by omega)
  obtain ⟨hRlo, hRhi⟩ := cfDenSeq_tail_div_bounds hkn fun j h1 h2 ↦ hc j (by omega) h2
  set R : ℝ := B / A
  have hR_nonneg : 0 ≤ R := by positivity
  have hnum_ge : (cfDenSeq b k : ℝ) - cfDenSeq c k +
      ((cfDenSeq b (k - 1) : ℝ) - cfDenSeq c (k - 1)) / ((c (k + 1) : ℝ) + 1) ≤
      (cfDenSeq b k : ℝ) - cfDenSeq c k +
      ((cfDenSeq b (k - 1) : ℝ) - cfDenSeq c (k - 1)) * R := by
    have hdiff_nonneg : 0 ≤ (cfDenSeq b (k - 1) : ℝ) - cfDenSeq c (k - 1) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hRlo hdiff_nonneg
    rw [mul_one_div] at hmul
    linarith
  have hden_le : (cfDenSeq c k : ℝ) + (cfDenSeq c (k - 1) : ℝ) * R ≤
      (cfDenSeq c k : ℝ) + (cfDenSeq c (k - 1) : ℝ) / (c (k + 1) : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hRhi hqcm_pos.le
    rw [mul_one_div] at hmul
    linarith
  have hnum_nonneg : 0 ≤ (cfDenSeq b k : ℝ) - cfDenSeq c k +
      ((cfDenSeq b (k - 1) : ℝ) - cfDenSeq c (k - 1)) / ((c (k + 1) : ℝ) + 1) := by
    have : 0 ≤ ((cfDenSeq b (k - 1) : ℝ) - cfDenSeq c (k - 1)) / ((c (k + 1) : ℝ) + 1) :=
      div_nonneg (by linarith) (by positivity)
    linarith
  have hden_pos1 : 0 < (cfDenSeq c k : ℝ) + (cfDenSeq c (k - 1) : ℝ) * R := by positivity
  have hden_pos2 : 0 < (cfDenSeq c k : ℝ) + (cfDenSeq c (k - 1) : ℝ) / (c (k + 1) : ℝ) := by
    positivity
  have hfrac_le :
      ((cfDenSeq b k : ℝ) - cfDenSeq c k +
          ((cfDenSeq b (k - 1) : ℝ) - cfDenSeq c (k - 1)) / ((c (k + 1) : ℝ) + 1)) /
        ((cfDenSeq c k : ℝ) + (cfDenSeq c (k - 1) : ℝ) / (c (k + 1) : ℝ)) ≤
      ((cfDenSeq b k : ℝ) - cfDenSeq c k +
          ((cfDenSeq b (k - 1) : ℝ) - cfDenSeq c (k - 1)) * R) /
        ((cfDenSeq c k : ℝ) + (cfDenSeq c (k - 1) : ℝ) * R) :=
    div_le_div₀ (le_trans hnum_nonneg hnum_ge) hnum_ge hden_pos1 hden_le
  have hdc_real : (cfDenSeq d n : ℝ) = (cfDenSeq b k : ℝ) * A + (cfDenSeq b (k - 1) : ℝ) * B := by
    dsimp only [A, B]; exact_mod_cast hdc_split
  have hc_real : (cfDenSeq c n : ℝ) = (cfDenSeq c k : ℝ) * A + (cfDenSeq c (k - 1) : ℝ) * B := by
    dsimp only [A, B]; exact_mod_cast hc_split
  have hratio_eq :
      (cfDenSeq d n : ℝ) / cfDenSeq c n =
        1 + ((cfDenSeq b k : ℝ) - cfDenSeq c k +
          ((cfDenSeq b (k - 1) : ℝ) - cfDenSeq c (k - 1)) * R) /
          ((cfDenSeq c k : ℝ) + (cfDenSeq c (k - 1) : ℝ) * R) := by
    have hden_sum_ne : (cfDenSeq c k : ℝ) * A + (cfDenSeq c (k - 1) : ℝ) * B ≠ 0 := by
      rw [← hc_real]; exact hqn_pos.ne'
    rw [hdc_real, hc_real, one_add_div hden_pos1.ne', div_eq_div_iff hden_sum_ne hden_pos1.ne']
    dsimp only [R]
    field_simp [hApos.ne']
    ring
  have hdb_real : (cfDenSeq d n : ℝ) ≤ cfDenSeq b n := by exact_mod_cast hdb_nat
  have hdiv_le : (cfDenSeq d n : ℝ) / cfDenSeq c n ≤ (cfDenSeq b n : ℝ) / cfDenSeq c n :=
    div_le_div_of_nonneg_right hdb_real hqn_pos.le
  linarith

/-- Specialization of Shulga's continuant quotient lower bound at `k = 1` (`2 ≤ n`):
`qₙ(b) / qₙ(c) ≥ 1 + (b 1 - c 1) / (c 1 + 1 / c 2)`. -/
theorem cfDenSeq_div_ge_of_le_one {c b : ℕ → ℕ} {n : ℕ} (hn : 2 ≤ n)
    (hc : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ c j) (hcb : ∀ j, 1 ≤ j → j ≤ n → c j ≤ b j) :
    1 + ((b 1 : ℝ) - c 1) / ((c 1 : ℝ) + 1 / (c 2 : ℝ)) ≤
      (cfDenSeq b n : ℝ) / cfDenSeq c n := by
  have h := cfDenSeq_div_ge_of_le (c := c) (b := b) (k := 1) (n := n) le_rfl hn hc hcb
  simpa [one_div] using h

end ContinuantSplitAndQuotient

/-! ### Metallic Means and Constant Periodic Continued Fractions -/

section MetallicMeans

/-- The `k`-th metallic mean `(k + √(k² + 4)) / 2`, equal to the infinite periodic continued
fraction `[k; k, k, …]` for every integer `k ≥ 1`. -/
noncomputable def metallicMean (k : ℝ) : ℝ := (k + √(k ^ 2 + 4)) / 2

/-- Definitional equation for `metallicMean`. -/
theorem metallicMean_def (k : ℝ) : metallicMean k = (k + √(k ^ 2 + 4)) / 2 := by rfl

/-- Specialization `metallicMean 0 = 1`. -/
@[simp, grind =]
theorem metallicMean_zero : metallicMean 0 = 1 := by
  rw [metallicMean_def]
  have h4 : √((0 : ℝ) ^ 2 + 4) = 2 := by
    rw [show (0 : ℝ) ^ 2 + 4 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h4]; norm_num

/-- Specialization `metallicMean 1 = (1 + √5) / 2` (the golden ratio). -/
theorem metallicMean_one : metallicMean 1 = (1 + √5) / 2 := by
  rw [metallicMean_def]
  norm_num

/-- Specialization `metallicMean 2 = 1 + √2` (the silver ratio). -/
theorem metallicMean_two : metallicMean 2 = 1 + √2 := by
  rw [metallicMean_def]
  have h8 : √((2 : ℝ) ^ 2 + 4) = 2 * √2 := by
    rw [show (2 : ℝ) ^ 2 + 4 = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [h8]; ring

/-- Every metallic mean is strictly positive. -/
theorem metallicMean_pos (k : ℝ) : 0 < metallicMean k := by
  rw [metallicMean_def]
  have hsq : k ^ 2 < k ^ 2 + 4 := by linarith
  have hlt : |k| < √(k ^ 2 + 4) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg k) hsq
  have hneg : -k ≤ |k| := neg_le_abs k
  linarith

/-- Every metallic mean strictly exceeds its parameter: `k < metallicMean k`. -/
theorem lt_metallicMean (k : ℝ) : k < metallicMean k := by
  rw [metallicMean_def]
  have hsq : k ^ 2 < k ^ 2 + 4 := by linarith
  have hlt : |k| < √(k ^ 2 + 4) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg k) hsq
  have hle : k ≤ |k| := le_abs_self k
  linarith

/-- Defining quadratic equation `metallicMean k ^ 2 = k * metallicMean k + 1`. -/
theorem metallicMean_sq (k : ℝ) : metallicMean k ^ 2 = k * metallicMean k + 1 := by
  rw [metallicMean_def]
  have hsq : (√(k ^ 2 + 4)) ^ 2 = k ^ 2 + 4 := Real.sq_sqrt (by positivity)
  calc ((k + √(k ^ 2 + 4)) / 2) ^ 2
    _ = (k ^ 2 + 2 * k * √(k ^ 2 + 4) + (√(k ^ 2 + 4)) ^ 2) / 4 := by ring
    _ = (k ^ 2 + 2 * k * √(k ^ 2 + 4) + (k ^ 2 + 4)) / 4 := by rw [hsq]
    _ = k * ((k + √(k ^ 2 + 4)) / 2) + 1 := by ring

/-- Reciprocal difference identity `metallicMean k - (metallicMean k)⁻¹ = k`. -/
theorem metallicMean_sub_inv (k : ℝ) : metallicMean k - (metallicMean k)⁻¹ = k := by
  have hpos := metallicMean_pos k
  have hmul : metallicMean k * (metallicMean k - (metallicMean k)⁻¹) = metallicMean k * k := by
    rw [mul_sub, ← sq, mul_inv_cancel₀ hpos.ne', metallicMean_sq]; ring
  exact mul_left_cancel₀ hpos.ne' hmul

/-- Conjugate closed form `(metallicMean k)⁻¹ = (√(k² + 4) - k) / 2`. -/
theorem metallicMean_inv (k : ℝ) : (metallicMean k)⁻¹ = (√(k ^ 2 + 4) - k) / 2 := by
  have hpos := metallicMean_pos k
  refine inv_eq_of_mul_eq_one_right ?_
  rw [metallicMean_def]
  have hsq : (√(k ^ 2 + 4)) ^ 2 = k ^ 2 + 4 := Real.sq_sqrt (by positivity)
  calc ((k + √(k ^ 2 + 4)) / 2) * ((√(k ^ 2 + 4) - k) / 2)
    _ = ((√(k ^ 2 + 4)) ^ 2 - k ^ 2) / 4 := by ring
    _ = ((k ^ 2 + 4) - k ^ 2) / 4 := by rw [hsq]
    _ = 1 := by norm_num

/-- Positivity of `(metallicMean k)⁻¹`. -/
theorem metallicMean_inv_pos (k : ℝ) : 0 < (metallicMean k)⁻¹ :=
  inv_pos.mpr (metallicMean_pos k)

/-- For `1 ≤ k`, `(metallicMean k)⁻¹ < 1`. -/
theorem metallicMean_inv_lt_one {k : ℝ} (hk : 1 ≤ k) : (metallicMean k)⁻¹ < 1 :=
  inv_lt_one_of_one_lt₀ (lt_of_le_of_lt hk (lt_metallicMean k))

/-- Fixed-point identity `(k + (metallicMean k)⁻¹)⁻¹ = (metallicMean k)⁻¹`. -/
theorem metallicMean_inv_add_eq (k : ℝ) :
    (k + (metallicMean k)⁻¹)⁻¹ = (metallicMean k)⁻¹ := by
  have heq : k + (metallicMean k)⁻¹ = metallicMean k := by
    linarith [metallicMean_sub_inv k]
  rw [heq]

/-- `metallicMean` is strictly increasing on `ℝ`. -/
theorem metallicMean_strictMono : StrictMono metallicMean := by
  intro x y hxy
  by_contra hle
  push Not at hle
  have hypos := metallicMean_pos y
  have hsub : metallicMean y - (metallicMean y)⁻¹ ≤ metallicMean x - (metallicMean x)⁻¹ := by
    have hinv : (metallicMean x)⁻¹ ≤ (metallicMean y)⁻¹ := inv_anti₀ hypos hle
    linarith
  rw [metallicMean_sub_inv x, metallicMean_sub_inv y] at hsub
  linarith

/-- For every `k ≥ 1`, `infEvalInt 0 (fun _ ↦ k) = (metallicMean k)⁻¹`. -/
theorem infEvalInt_const_zero_eq_inv {k : ℕ} (hk : 1 ≤ k) :
    infEvalInt 0 (fun _ ↦ k) = (metallicMean k)⁻¹ := by
  have ha : ∀ i, 1 ≤ i → 1 ≤ (fun _ : ℕ ↦ k) i := fun _ _ ↦ hk
  set x := infEvalInt 0 (fun _ ↦ k)
  have hx_pos : 0 < x := infEvalInt_zero_pos ha
  have hx_rec : x = ((k : ℝ) + x)⁻¹ := by
    simpa [x, gaussBranch_eq_inv] using infEvalInt_zero_eq_gaussBranch ha
  have hmul : x * ((k : ℝ) + x) = 1 :=
    (congrArg (· * ((k : ℝ) + x)) hx_rec).trans (inv_mul_cancel₀ (by positivity))
  have hquad : (2 * x + (k : ℝ)) ^ 2 = (k : ℝ) ^ 2 + 4 := by linarith
  have hsqrt : 2 * x + (k : ℝ) = √((k : ℝ) ^ 2 + 4) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * x + (k : ℝ)), hquad]
  rw [metallicMean_inv]
  linarith

/-- For every `k ≥ 1`, `infEvalInt (k : ℤ) (fun _ ↦ k) = metallicMean k`. -/
theorem infEvalInt_const_eq {k : ℕ} (hk : 1 ≤ k) :
    infEvalInt (k : ℤ) (fun _ ↦ k) = metallicMean k := by
  have ha : ∀ i, 1 ≤ i → 1 ≤ (fun _ : ℕ ↦ k) i := fun _ _ ↦ hk
  rw [infEvalInt_eq_add (k : ℤ) ha, infEvalInt_const_zero_eq_inv hk, Int.cast_natCast]
  linarith [metallicMean_sub_inv (k : ℝ)]

/-- For every `k ≥ 1`, `infEval (fun _ ↦ k) = metallicMean k`. -/
theorem infEval_const_eq {k : ℕ} (hk : 1 ≤ k) : infEval (fun _ ↦ k) = metallicMean k := by
  rw [infEval_def, infEvalInt_const_eq hk]

/-- For every integer `k ≥ 1`, `(metallicMean k)⁻¹` is irrational. -/
theorem irrational_metallicMean_inv {k : ℕ} (hk : 1 ≤ k) : Irrational (metallicMean k)⁻¹ := by
  rw [← infEvalInt_const_zero_eq_inv hk]
  exact irrational_infEvalInt 0 fun _ _ ↦ hk

/-- For every integer `k ≥ 1`, `metallicMean k` is irrational. -/
theorem irrational_metallicMean {k : ℕ} (hk : 1 ≤ k) : Irrational (metallicMean k) := by
  rw [← inv_inv (metallicMean k)]
  exact (irrational_metallicMean_inv hk).inv

/-- For every integer `k ≥ 1` and `n ≥ 1`, every canonical partial quotient of
`(metallicMean k)⁻¹` equals `k`. -/
theorem cfDigit_metallicMean_inv {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    cfDigit (metallicMean k)⁻¹ n = k := by
  rw [← infEvalInt_const_zero_eq_inv hk]
  exact cfDigit_infEvalInt_zero (fun _ _ ↦ hk) hn

/-- For constant partial quotients, `cfNumSeqInt 0 (fun _ ↦ k) (n + 1) = cfDenSeq (fun _ ↦ k) n`. -/
theorem cfNumSeqInt_zero_const_succ (k n : ℕ) :
    cfNumSeqInt 0 (fun _ ↦ k) (n + 1) = (cfDenSeq (fun _ ↦ k) n : ℤ) := by
  let a' : ℕ → ℕ := fun | 0 => 0 | _ + 1 => k
  have hnum := @cfNumSeq_zero_head_succ a' rfl n
  have hcongr1 : cfNumSeqInt 0 (fun _ ↦ k) (n + 1) = cfNumSeqInt 0 a' (n + 1) :=
    cfNumSeqInt_congr 0 fun j hj _ ↦ by
      obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hj; rfl
  have hcongr2 : cfDenSeq (fun i ↦ a' (i + 1)) n = cfDenSeq (fun _ ↦ k) n :=
    cfDenSeq_congr fun _ _ _ ↦ rfl
  rw [hcongr1, show (0 : ℤ) = (a' 0 : ℤ) by rfl, cfNumSeqInt_natCast, hnum, hcongr2]

/-- Closed-form finite convergent `[0; k, …, k]` (`n + 1` copies of `k ≥ 1`):
`finEvalInt 0 (fun _ ↦ k) (n + 1) = qₙ(k) / q_{n+1}(k)`. -/
theorem finEvalInt_zero_const_succ {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    finEvalInt 0 (fun _ ↦ k) (n + 1) =
      (cfDenSeq (fun _ ↦ k) n : ℝ) / cfDenSeq (fun _ ↦ k) (n + 1) := by
  rw [finEvalInt_eq_div 0 fun _ _ _ ↦ hk, cfNumSeqInt_zero_const_succ, Int.cast_natCast]

/-- Simson-type identity for constant continuants (`n ≥ 1`):
`(qₙ(k) : ℤ) ^ 2 - (q_{n+1}(k) : ℤ) * q_{n-1}(k) = (-1) ^ n`. -/
theorem cfDenSeq_const_sq_sub (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (cfDenSeq (fun _ ↦ k) n : ℤ) ^ 2 -
      (cfDenSeq (fun _ ↦ k) (n + 1) : ℤ) * (cfDenSeq (fun _ ↦ k) (n - 1) : ℤ) = (-1 : ℤ) ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hcas := cfNumSeqInt_mul_cfDenSeq_sub 0 (fun _ ↦ k) (m + 1)
  rw [cfNumSeqInt_zero_const_succ, cfNumSeqInt_zero_const_succ] at hcas
  rw [Nat.add_sub_cancel]
  rw [pow_succ] at hcas
  linear_combination -hcas

/-- Convergence of constant continuant ratios `(qₙ(k) : ℝ) / q_{n+1}(k) → (metallicMean k)⁻¹`. -/
theorem tendsto_cfDenSeq_const_div {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n ↦ (cfDenSeq (fun _ ↦ k) n : ℝ) / cfDenSeq (fun _ ↦ k) (n + 1))
      atTop (𝓝 (metallicMean k)⁻¹) := by
  have ht := (tendsto_finEvalInt 0 (a := fun _ ↦ k) fun _ _ ↦ hk).comp (tendsto_add_atTop_nat 1)
  rw [infEvalInt_const_zero_eq_inv hk] at ht
  simpa [Function.comp_def, finEvalInt_zero_const_succ hk] using ht

end MetallicMeans

end GenContFract
