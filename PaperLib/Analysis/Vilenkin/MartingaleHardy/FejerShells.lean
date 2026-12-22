module

public import PaperLib.Analysis.Vilenkin.FejerKernel
public import PaperLib.Analysis.Vilenkin.MartingaleHardy.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Vilenkin Fejér Coordinate Shells, $L_{3/4}$ Tail Estimates, and Extended Weak-$L_p$ Quasinorms

Pointwise off-origin bounds for Vilenkin Dirichlet and Fejér kernels, coordinate shell measure
estimates, mean-zero cylinder-supported $L_{3/4}$ tail bounds for `Vilenkin.fejerMaximal`, and the
extended $\mathrm{weak}\text{-}L_p(G_m)$ quasinorm `Vilenkin.eWeakLpNorm`.

## Main declarations

- `Vilenkin.norm_dirichletKernel_le_radix_of_notMem_zeroCylinder`,
  `Vilenkin.norm_fejerKernel_le_radix_of_notMem_zeroCylinder`,
  `Vilenkin.sum_dirichletKernel_radix_succ_eq_zero_of_notMem_of_ne`,
  `Vilenkin.dirichletKernel_add_mul_radix_of_notMem_zeroCylinder`,
  `Vilenkin.norm_sum_dirichletKernel_le_radix_mul_radix`,
  `Vilenkin.norm_fejerKernel_le_radix_mul_radix_div`: Paley and off-origin shell kernel bounds.
- `Vilenkin.fejerShell`, `Vilenkin.fejerShell_def`, `Vilenkin.mem_fejerShell_iff`,
  `Vilenkin.measurableSet_fejerShell`, `Vilenkin.notMem_zeroCylinder_of_mem_fejerShell`,
  `Vilenkin.haarMeasure_fejerShell_le`: Fejér coordinate shells and their Haar measures.
- `Vilenkin.eWeakLpNorm`, `Vilenkin.eWeakLpNorm_def`, `Vilenkin.le_eWeakLpNorm`,
  `Vilenkin.eWeakLpNorm_le_iff`, `Vilenkin.eWeakLpNorm_mono`,
  `Vilenkin.eWeakLpNorm_const_mul_le`, `Vilenkin.eWeakLpNorm_rpow`:
  extended $\mathrm{weak}\text{-}L_p$ quasinorm API.
- `Vilenkin.martingaleFejerMean_partialSum_radix`,
  `Vilenkin.fejerMean_eq_zero_of_support_subset_cylinder`,
  `Vilenkin.norm_fejerMean_le_of_sub_mem_fejerShell`,
  `Vilenkin.norm_fejerMean_le_of_sub_mem_fejerShell_of_ne`,
  `Vilenkin.setLIntegral_fejerMaximal_rpow_compl_cylinder_le`: mean-zero cylinder-supported
  $L_{3/4}$ tail estimate.

## References

* G. Tutberidze, *Maximal operators of $T$ means with respect to the Vilenkin system*,
  arXiv:2509.19321 (2025) (source licensed under CC BY 4.0).
-/

public section

open ENNReal Filter Finset MeasureTheory Set Topology
open scoped BigOperators ENNReal MeasureTheory NNReal ProbabilityTheory

namespace Vilenkin

open PaperLib.Vilenkin

private lemma rpow_cancel_left {x : ℝ≥0∞} (hx0 : x ≠ 0) (hxt : x ≠ ⊤) {a b : ℝ} (ha : 0 ≤ a) :
    (x ^ (a + b))⁻¹ * x ^ a = (x ^ b)⁻¹ := by
  have ha0 : x ^ a ≠ 0 := (rpow_pos (pos_iff_ne_zero.2 hx0) hxt).ne'
  have hat : x ^ a ≠ ⊤ := rpow_ne_top_of_nonneg ha hxt
  rw [rpow_add _ _ hx0 hxt, ENNReal.mul_inv (Or.inl ha0) (Or.inl hat), mul_comm (x ^ a)⁻¹,
    mul_assoc, ENNReal.inv_mul_cancel ha0 hat, mul_one]

private lemma rpow_mul_inv_eq {x : ℝ≥0∞} (hx0 : x ≠ 0) (hxt : x ≠ ⊤) {a b : ℝ} (hb : 0 ≤ b) :
    x ^ (a + b) * (x ^ b)⁻¹ = x ^ a := by
  have hb0 : x ^ b ≠ 0 := (rpow_pos (pos_iff_ne_zero.2 hx0) hxt).ne'
  have hbt : x ^ b ≠ ⊤ := rpow_ne_top_of_nonneg hb hxt
  rw [rpow_add _ _ hx0 hxt, mul_assoc, ENNReal.mul_inv_cancel hb0 hbt, mul_one]

private lemma meas_fejerKernel_sub (m : ℕ → ℕ) (n : ℕ) (x : Group m) :
    Measurable (fun y : Group m ↦ fejerKernel m n (x - y)) := by
  have heq : (fun y : Group m ↦ fejerKernel m n (x - y)) = fejerKernel m n ∘ (fun y ↦ x + (-y)) :=
    funext fun y ↦ by rw [Function.comp_apply, sub_eq_add_neg]
  rw [heq]
  exact (measurable_fejerKernel m n).comp ((measurable_const_add x).comp measurable_neg)

/-! ### Section 1: Paley Dirichlet kernel bound and Fejér kernel shell upper bounds -/

/-- Paley's off-origin Dirichlet kernel bound: for `z ∉ zeroCylinder m (k + 1)` and any `u : ℕ`,
`‖dirichletKernel m u z‖ ≤ radix m (k + 1)`. -/
theorem norm_dirichletKernel_le_radix_of_notMem_zeroCylinder {m : ℕ → ℕ} (hm : ∀ j, 2 ≤ m j)
    {k : ℕ} (u : ℕ) {z : Group m} (hz : z ∉ zeroCylinder m (k + 1)) :
    ‖dirichletKernel m u z‖ ≤ (radix m (k + 1) : ℝ) := by
  let N := max (k + 1) (u + 1)
  have huN : u < radix m N := lt_of_lt_of_le (lt_of_lt_of_le (Nat.lt_succ_self u)
    ((le_max_right (k + 1) (u + 1)).trans (Nat.lt_pow_self (by norm_num : 1 < 2)).le))
    (two_pow_le_radix hm N)
  rw [dirichletKernel_digit_decomp hm huN z]
  have hsub : (∑ j ∈ Finset.range N, (∏ l ∈ Finset.Ico (j + 1) N, rademacher m l z ^ digit m u l) *
      dirichletKernel m (radix m j) z * ∑ s ∈ Finset.range (digit m u j), rademacher m j z ^ s) =
      ∑ j ∈ Finset.range (k + 1), (∏ l ∈ Finset.Ico (j + 1) N, rademacher m l z ^ digit m u l) *
        dirichletKernel m (radix m j) z * ∑ s ∈ Finset.range (digit m u j),
          rademacher m j z ^ s := by
    refine (sum_subset (range_mono (le_max_left (k + 1) (u + 1))) fun j _ hnot ↦ ?_).symm
    have hzj : z ∉ zeroCylinder m j := fun h ↦ hz (zeroCylinder_anti
      (Nat.le_of_not_lt (mem_range.not.1 hnot)) h)
    rw [dirichletKernel_radix_of_notMem hm hzj, mul_zero, zero_mul]
  rw [hsub]
  have hterm : ∀ j ∈ Finset.range (k + 1),
      ‖(∏ l ∈ Finset.Ico (j + 1) N, rademacher m l z ^ digit m u l) *
        dirichletKernel m (radix m j) z * ∑ s ∈ Finset.range (digit m u j), rademacher m j z ^ s‖ ≤
        (radix m (j + 1) : ℝ) - (radix m j : ℝ) := fun j _ ↦ by
    have hmp : 0 < m j := lt_of_lt_of_le (by norm_num) (hm j)
    have hprod : ‖∏ l ∈ Finset.Ico (j + 1) N, rademacher m l z ^ digit m u l‖ = 1 := by
      rw [norm_prod]; exact prod_eq_one fun l _ ↦ by rw [norm_pow, norm_rademacher, one_pow]
    have hsum : ‖∑ s ∈ Finset.range (digit m u j), rademacher m j z ^ s‖ ≤ (m j : ℝ) - 1 := by
      refine (norm_sum_le _ _).trans ?_
      have h1 : (∑ _s ∈ Finset.range (digit m u j), ‖rademacher m j z ^ _s‖) =
          (digit m u j : ℝ) := by simp [norm_rademacher]
      rw [h1, ← Nat.cast_one, ← Nat.cast_sub (Nat.succ_le_of_lt hmp)]
      exact Nat.cast_le.2 (Nat.le_sub_one_of_lt (digit_lt hmp u))
    rw [norm_mul, norm_mul, hprod, one_mul]
    exact (mul_le_mul (norm_dirichletKernel_le m (radix m j) z) hsum (norm_nonneg _)
      (Nat.cast_nonneg _)).trans_eq (by rw [radix_succ, Nat.cast_mul]; ring)
  exact ((norm_sum_le _ _).trans (sum_le_sum hterm)).trans
    ((sum_range_sub (fun j ↦ (radix m j : ℝ)) (k + 1)).le.trans (by simp [radix_zero]))

/-- Off-origin Fejér kernel bound: for `z ∉ zeroCylinder m (k + 1)` and any `n : ℕ`,
`‖fejerKernel m n z‖ ≤ radix m (k + 1)`. -/
theorem norm_fejerKernel_le_radix_of_notMem_zeroCylinder {m : ℕ → ℕ} (hm : ∀ j, 2 ≤ m j)
    {k : ℕ} (n : ℕ) {z : Group m} (hz : z ∉ zeroCylinder m (k + 1)) :
    ‖fejerKernel m n z‖ ≤ (radix m (k + 1) : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [fejerKernel_zero, norm_zero]; exact Nat.cast_nonneg _
  · rw [fejerKernel_def, norm_mul, norm_inv, Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun u _ ↦
      norm_dirichletKernel_le_radix_of_notMem_zeroCylinder hm u hz)) (by positivity)).trans_eq (by
        rw [sum_const, card_range, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn), one_mul])

/-- Full radix-block cancellation: when `z ∉ zeroCylinder m l` and `z l ≠ 0`,
`\sum_{u < M_{l + 1}} D_u(z) = 0`. -/
theorem sum_dirichletKernel_radix_succ_eq_zero_of_notMem_of_ne {m : ℕ → ℕ} (hm : ∀ j, 2 ≤ m j)
    {l : ℕ} {z : Group m} (hzl : z ∉ zeroCylinder m l) (hne : z l ≠ 0) :
    ∑ u ∈ Finset.range (radix m (l + 1)), dirichletKernel m u z = 0 := by
  rw [sum_dirichletKernel_radix_succ hm l z, dirichletKernel_radix_of_notMem hm hzl,
    sum_range_rademacher_eq_zero_of_ne (lt_of_lt_of_le (by norm_num) (hm l)) hne]
  simp

private lemma digit_mul_add {m : ℕ → ℕ} (hm : ∀ j, 2 ≤ m j) {N : ℕ} (q : ℕ) {v : ℕ}
    (hv : v < radix m N) (j : ℕ) :
    digit m (q * radix m N + v) j = if j < N then digit m v j else digit m (q * radix m N) j := by
  have hmp : ∀ i, 0 < m i := fun i ↦ lt_of_lt_of_le (by norm_num) (hm i)
  split_ifs with hjN
  · obtain ⟨t, ht⟩ := radix_dvd_of_le m (Nat.succ_le_of_lt hjN)
    rw [digit_def, show q * radix m N + v = v + (q * t * m j) * radix m j by
      rw [ht, radix_succ]; ring, Nat.add_mul_div_right _ _ (radix_pos hmp j),
        Nat.add_mul_mod_self_right, ← digit_def]
  · obtain ⟨t, ht⟩ := radix_dvd_of_le m (Nat.le_of_not_lt hjN)
    rw [digit_def, digit_def, ht, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, add_comm,
      Nat.add_mul_div_right _ _ (radix_pos hmp N), Nat.div_eq_of_lt hv, zero_add,
      Nat.mul_div_cancel _ (radix_pos hmp N)]

private lemma vilenkinFun_mul_add {m : ℕ → ℕ} (hm : ∀ j, 2 ≤ m j) {N : ℕ} (q : ℕ) {v : ℕ}
    (hv : v < radix m N) (z : Group m) :
    vilenkinFun m (q * radix m N + v) z = vilenkinFun m (q * radix m N) z * vilenkinFun m v z := by
  have hmp : ∀ i, 0 < m i := fun i ↦ lt_of_lt_of_le (by norm_num) (hm i)
  let M := max N (q * radix m N + v + 1)
  have hlt : q * radix m N + v < radix m M := lt_of_lt_of_le (lt_of_lt_of_le (Nat.lt_succ_self _)
    ((le_max_right N _).trans (Nat.lt_pow_self (by norm_num : 1 < 2)).le)) (two_pow_le_radix hm M)
  rw [vilenkinFun_eq_prod_of_lt hm hlt z,
    vilenkinFun_eq_prod_of_lt hm (lt_of_le_of_lt (Nat.le_add_right _ _) hlt) z,
    vilenkinFun_eq_prod_of_lt hm (lt_of_lt_of_le hv (radix_le_radix hmp (le_max_left _ _))) z,
    ← prod_mul_distrib]
  refine prod_congr rfl fun j _ ↦ ?_
  rw [digit_mul_add hm q hv j]
  split_ifs with hjN
  · have h0 : digit m (q * radix m N) j = 0 := by
      simpa [hjN] using digit_mul_add hm q (radix_pos hmp N) j
    rw [h0, pow_zero, one_mul]
  · rw [digit_eq_zero_of_lt (lt_of_lt_of_le hv (radix_le_radix hmp (Nat.le_of_not_lt hjN))),
      pow_zero, mul_one]

/-- Radix-multiple Dirichlet kernel factorization outside `zeroCylinder m N`: for `r ≤ M_N` and
`z ∉ zeroCylinder m N`, `D_{q M_N + r}(z) = \psi_{q M_N}(z) D_r(z)`. -/
theorem dirichletKernel_add_mul_radix_of_notMem_zeroCylinder {m : ℕ → ℕ} (hm : ∀ j, 2 ≤ m j)
    {N : ℕ} (q : ℕ) {r : ℕ} (hr : r ≤ radix m N) {z : Group m} (hz : z ∉ zeroCylinder m N) :
    dirichletKernel m (q * radix m N + r) z =
      vilenkinFun m (q * radix m N) z * dirichletKernel m r z := by
  have hblk : ∀ b : ℕ, ∀ s ≤ radix m N, (∑ v ∈ Finset.range s, vilenkinFun m (b * radix m N + v) z)
      = vilenkinFun m (b * radix m N) z * dirichletKernel m s z := fun b s hs ↦ by
    rw [dirichletKernel_def, mul_sum]
    exact sum_congr rfl fun v hv ↦ vilenkinFun_mul_add hm b (lt_of_lt_of_le (mem_range.1 hv) hs) z
  have hq0 : dirichletKernel m (q * radix m N) z = 0 := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, dirichletKernel_def, sum_range_add, ← dirichletKernel_def, ih, zero_add,
        hblk q (radix m N) le_rfl, dirichletKernel_radix_of_notMem hm hz, mul_zero]
  rw [dirichletKernel_def, sum_range_add, ← dirichletKernel_def, hq0, zero_add, hblk q r hr]

/-- Two-coordinate Dirichlet kernel partial sum upper bound: for `k < l`,
`z ∉ zeroCylinder m (k + 1)`, and `z l ≠ 0`, `‖∑ u < n, D_u(z)‖ ≤ M_{k + 1} M_{l + 1}`. -/
theorem norm_sum_dirichletKernel_le_radix_mul_radix {m : ℕ → ℕ} (hm : ∀ j, 2 ≤ m j) {k l : ℕ}
    (hkl : k < l) (n : ℕ) {z : Group m} (hzk : z ∉ zeroCylinder m (k + 1)) (hzl : z l ≠ 0) :
    ‖∑ u ∈ Finset.range n, dirichletKernel m u z‖ ≤
      (radix m (k + 1) : ℝ) * (radix m (l + 1) : ℝ) := by
  have hmp : ∀ i, 0 < m i := fun i ↦ lt_of_lt_of_le (by norm_num) (hm i)
  have hzl0 : z ∉ zeroCylinder m l := fun h ↦ hzk (zeroCylinder_anti (Nat.succ_le_of_lt hkl) h)
  have hzl1 : z ∉ zeroCylinder m (l + 1) := fun h ↦ hzl0 (zeroCylinder_anti (Nat.le_succ l) h)
  let M := radix m (l + 1)
  have hfull : ∑ v ∈ Finset.range M, dirichletKernel m v z = 0 :=
    sum_dirichletKernel_radix_succ_eq_zero_of_notMem_of_ne hm hzl0 hzl
  have hq0 : ∀ q : ℕ, ∑ u ∈ Finset.range (q * M), dirichletKernel m u z = 0 := fun q ↦ by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, sum_range_add, ih, zero_add,
        show (∑ v ∈ Finset.range M, dirichletKernel m (q * M + v) z) =
          vilenkinFun m (q * M) z * ∑ v ∈ Finset.range M, dirichletKernel m v z by
          rw [mul_sum]; exact sum_congr rfl fun v hv ↦
            dirichletKernel_add_mul_radix_of_notMem_zeroCylinder hm q (mem_range.1 hv).le hzl1,
        hfull, mul_zero]
  let q := n / M; let r := n % M; have hr_lt : r < M := Nat.mod_lt n (radix_pos hmp (l + 1))
  have hdec : q * M + r = n := by dsimp only [q, r]; rw [mul_comm]; exact Nat.div_add_mod n M
  conv_lhs => rw [← hdec]
  rw [sum_range_add, hq0 q, zero_add,
    show (∑ v ∈ Finset.range r, dirichletKernel m (q * M + v) z) =
      vilenkinFun m (q * M) z * ∑ v ∈ Finset.range r, dirichletKernel m v z by
      rw [mul_sum]; exact sum_congr rfl fun v hv ↦
        dirichletKernel_add_mul_radix_of_notMem_zeroCylinder hm q
          (lt_trans (mem_range.1 hv) hr_lt).le hzl1,
    norm_mul, norm_vilenkinFun, one_mul]
  exact ((norm_sum_le _ _).trans (sum_le_sum fun v _ ↦
    norm_dirichletKernel_le_radix_of_notMem_zeroCylinder hm v hzk)).trans
    ((by rw [sum_const, card_range, nsmul_eq_mul, mul_comm] :
      (∑ _v ∈ Finset.range r, (radix m (k + 1) : ℝ)) =
        (radix m (k + 1) : ℝ) * (r : ℝ)).le.trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.2 hr_lt.le) (Nat.cast_nonneg _)))

/-- Two-coordinate Fejér kernel upper bound: for `k < l`, `z ∉ zeroCylinder m (k + 1)`, and
`z l ≠ 0`, `‖K_n(z)‖ ≤ M_{k + 1} M_{l + 1} / n`. -/
theorem norm_fejerKernel_le_radix_mul_radix_div {m : ℕ → ℕ} (hm : ∀ j, 2 ≤ m j) {k l : ℕ}
    (hkl : k < l) (n : ℕ) {z : Group m} (hzk : z ∉ zeroCylinder m (k + 1)) (hzl : z l ≠ 0) :
    ‖fejerKernel m n z‖ ≤ (radix m (k + 1) : ℝ) * (radix m (l + 1) : ℝ) / (n : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [fejerKernel_def, norm_mul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (norm_sum_dirichletKernel_le_radix_mul_radix hm hkl n hzk hzl)
      (by positivity)

/-! ### Section 2: Fejér coordinate shells -/

/-- The coordinate shell `{z ∈ G_m : (∀ j < l, j ≠ k → z j = 0) ∧ z k ≠ 0}` of elements whose
unique nonzero coordinate below `l` is at index `k`. -/
def fejerShell (m : ℕ → ℕ) (k l : ℕ) : Set (Group m) :=
  {z : Group m | (∀ j < l, j ≠ k → z j = 0) ∧ z k ≠ 0}

/-- Definitional unfolding of `Vilenkin.fejerShell`. -/
theorem fejerShell_def (m : ℕ → ℕ) (k l : ℕ) :
    fejerShell m k l = {z : Group m | (∀ j < l, j ≠ k → z j = 0) ∧ z k ≠ 0} := by rfl

/-- Membership characterization for `Vilenkin.fejerShell`. -/
@[simp, grind =]
theorem mem_fejerShell_iff {m : ℕ → ℕ} {k l : ℕ} {z : Group m} :
    z ∈ fejerShell m k l ↔ (∀ j < l, j ≠ k → z j = 0) ∧ z k ≠ 0 := by rw [fejerShell_def]; rfl

/-- Every coordinate shell `fejerShell m k l` is measurable in `Vilenkin.Group m`. -/
@[measurability]
theorem measurableSet_fejerShell (m : ℕ → ℕ) (k l : ℕ) : MeasurableSet (fejerShell m k l) := by
  rw [fejerShell_def]
  have h1 : MeasurableSet {z : Group m | ∀ j < l, j ≠ k → z j = 0} := by
    rw [show {z : Group m | ∀ j < l, j ≠ k → z j = 0} =
      ⋂ j ∈ Finset.range l, if j = k then Set.univ else {z : Group m | z j = 0} by
        ext z; simp +contextual]
    refine measurableSet_biInter _ fun j _ ↦ ?_
    split_ifs
    · exact MeasurableSet.univ
    · exact (measurableSet_singleton 0).preimage (measurable_pi_apply j)
  exact h1.inter (((measurableSet_singleton 0).preimage (measurable_pi_apply k)).compl)

/-- Every element of `fejerShell m k l` lies outside `zeroCylinder m (k + 1)`. -/
theorem notMem_zeroCylinder_of_mem_fejerShell {m : ℕ → ℕ} {k l : ℕ} {z : Group m}
    (hz : z ∈ fejerShell m k l) : z ∉ zeroCylinder m (k + 1) :=
  fun h0 ↦ (mem_fejerShell_iff.1 hz).2 (mem_zeroCylinder_iff.1 h0 k (Nat.lt_succ_self k))

/-- Haar measure upper bound `\mu(\mathrm{fejerShell}\, m\, k\, l) \le m_k M_l^{-1}`. -/
theorem haarMeasure_fejerShell_le {m : ℕ → ℕ} (hm : ∀ j, 2 ≤ m j) (k l : ℕ) :
    haarMeasure m hm (fejerShell m k l) ≤ (m k : ℝ≥0∞) * (radix m l : ℝ≥0∞)⁻¹ := by
  have : NeZero (m k) := ⟨(lt_of_lt_of_le (by norm_num) (hm k)).ne'⟩
  have hsub : fejerShell m k l ⊆ ⋃ c ∈ Finset.range (m k),
      cylinder m l (Function.update (0 : Group m) k (c : ZMod (m k))) := fun z hz ↦ by
    rw [mem_fejerShell_iff] at hz
    refine Set.mem_iUnion₂.2 ⟨(z k).val, mem_range.2 (ZMod.val_lt (z k)), ?_⟩
    rw [ZMod.natCast_zmod_val (z k), mem_cylinder_iff]
    intro j hj
    by_cases hjk : j = k
    · subst hjk; simp
    · rw [Function.update_of_ne hjk, hz.1 j hj hjk]; rfl
  exact ((measure_mono hsub).trans (measure_biUnion_finset_le _ _)).trans_eq
    (by simp [haarMeasure_cylinder hm l])

private lemma compl_zeroCyl_subset (m : ℕ → ℕ) (K R : ℕ) :
    (zeroCylinder m K)ᶜ ⊆ (⋃ k ∈ Finset.range K, fejerShell m k R) ∪
      (⋃ k ∈ Finset.range K, ⋃ l ∈ Finset.Ico (k + 1) R,
        {z : Group m | z ∈ fejerShell m k l ∧ z l ≠ 0}) := by
  classical
  intro z hz
  have hex : ∃ j, j < K ∧ z j ≠ 0 := by
    by_contra hnot; push Not at hnot; exact hz (mem_zeroCylinder_iff.2 hnot)
  let k := Nat.find hex; have hk_s : k < K ∧ z k ≠ 0 := Nat.find_spec hex
  have hk_m : ∀ j < k, z j = 0 := fun j hj ↦ by_contra fun hne ↦
    Nat.find_min hex hj ⟨lt_trans hj hk_s.1, hne⟩
  by_cases hex2 : ∃ l, (k + 1 ≤ l ∧ l < R) ∧ z l ≠ 0
  · right; let l := Nat.find hex2; have hl_s := Nat.find_spec hex2
    refine Set.mem_iUnion₂.2 ⟨k, mem_range.2 hk_s.1, Set.mem_iUnion₂.2 ⟨l, Finset.mem_Ico.2 hl_s.1,
      mem_fejerShell_iff.2 ⟨fun j hjl hjk ↦ ?_, hk_s.2⟩, hl_s.2⟩⟩
    rcases lt_trichotomy j k with hlt | rfl | hgt
    · exact hk_m j hlt
    · exact absurd rfl hjk
    · exact by_contra fun hne ↦ Nat.find_min hex2 hjl ⟨⟨hgt, lt_trans hjl hl_s.1.2⟩, hne⟩
  · left; push Not at hex2
    refine Set.mem_iUnion₂.2 ⟨k, mem_range.2 hk_s.1, mem_fejerShell_iff.2 ⟨fun j hjR hjk ↦ ?_,
      hk_s.2⟩⟩
    rcases lt_trichotomy j k with hlt | rfl | hgt
    · exact hk_m j hlt
    · exact absurd rfl hjk
    · exact hex2 j ⟨hgt, hjR⟩

private lemma setLInt_biUnion_le {ι : Type*} {m : ℕ → ℕ} {hm : ∀ k, 2 ≤ m k} (s : Finset ι)
    (S : ι → Set (Group m)) (g : Group m → ℝ≥0∞) :
    ∫⁻ x in ⋃ i ∈ s, S i, g x ∂haarMeasure m hm ≤ ∑ i ∈ s, ∫⁻ x in S i, g x ∂haarMeasure m hm := by
  induction s using cons_induction_on with
  | empty => simp
  | cons a s has ih =>
    rw [show (⋃ i ∈ Finset.cons a s has, S i) = S a ∪ ⋃ i ∈ s, S i by ext x; simp, sum_cons]
    exact (lintegral_union_le g (S a) (⋃ i ∈ s, S i)).trans (add_le_add le_rfl ih)

/-! ### Section 3: Extended weak-$L_p$ quasinorms and $L_{3/4}$ tail bound -/

/-- Extended weak-`L_p` quasinorm
`\sup_{t \in \mathbb{R}_{\ge 0}} t \, \mu(\{x : t < g(x)\})^{1/p}` on `Vilenkin.Group m`. -/
noncomputable def eWeakLpNorm (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (p : ℝ)
    (g : Group m → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ t : ℝ≥0, (t : ℝ≥0∞) * haarMeasure m hm {x : Group m | (t : ℝ≥0∞) < g x} ^ (1 / p)

/-- Definitional unfolding of `Vilenkin.eWeakLpNorm`. -/
theorem eWeakLpNorm_def (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (p : ℝ) (g : Group m → ℝ≥0∞) :
    eWeakLpNorm m hm p g =
      ⨆ t : ℝ≥0, (t : ℝ≥0∞) * haarMeasure m hm {x : Group m | (t : ℝ≥0∞) < g x} ^ (1 / p) := by
  rfl

/-- For every threshold `t : ℝ≥0`,
`t * \mu(\{x : t < g(x)\})^{1/p} \le eWeakLpNorm m hm p g`. -/
theorem le_eWeakLpNorm (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (p : ℝ) (g : Group m → ℝ≥0∞) (t : ℝ≥0) :
    (t : ℝ≥0∞) * haarMeasure m hm {x : Group m | (t : ℝ≥0∞) < g x} ^ (1 / p) ≤
      eWeakLpNorm m hm p g := by
  rw [eWeakLpNorm_def]
  exact le_iSup (fun t : ℝ≥0 ↦
    (t : ℝ≥0∞) * haarMeasure m hm {x : Group m | (t : ℝ≥0∞) < g x} ^ (1 / p)) t

/-- Upper-bound characterization of `Vilenkin.eWeakLpNorm`. -/
@[simp, grind =]
theorem eWeakLpNorm_le_iff {m : ℕ → ℕ} {hm : ∀ k, 2 ≤ m k} {p : ℝ} {g : Group m → ℝ≥0∞}
    {c : ℝ≥0∞} :
    eWeakLpNorm m hm p g ≤ c ↔
      ∀ t : ℝ≥0, (t : ℝ≥0∞) * haarMeasure m hm {x : Group m | (t : ℝ≥0∞) < g x} ^ (1 / p) ≤ c := by
  rw [eWeakLpNorm_def]; exact iSup_le_iff

/-- Pointwise monotonicity of `Vilenkin.eWeakLpNorm` for `0 < p`. -/
theorem eWeakLpNorm_mono {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {p : ℝ} (hp : 0 < p)
    {g₁ g₂ : Group m → ℝ≥0∞} (h : ∀ x, g₁ x ≤ g₂ x) :
    eWeakLpNorm m hm p g₁ ≤ eWeakLpNorm m hm p g₂ := by
  rw [eWeakLpNorm_def, eWeakLpNorm_def]
  exact iSup_mono fun t ↦ mul_le_mul' le_rfl (rpow_le_rpow
    (measure_mono fun x hx ↦ lt_of_lt_of_le hx (h x)) (one_div_nonneg.2 hp.le))

/-- Positive scalar homogeneity of `Vilenkin.eWeakLpNorm` for `0 < p` and `0 < c`. -/
theorem eWeakLpNorm_const_mul_le {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {p : ℝ} (hp : 0 < p)
    {c : ℝ≥0} (hc : 0 < c) (g : Group m → ℝ≥0∞) :
    eWeakLpNorm m hm p (fun x ↦ (c : ℝ≥0∞) * g x) ≤ (c : ℝ≥0∞) * eWeakLpNorm m hm p g := by
  rw [eWeakLpNorm_le_iff]
  intro t
  have hset : {x : Group m | (t : ℝ≥0∞) < (c : ℝ≥0∞) * g x} ⊆
      {x : Group m | ((t / c : ℝ≥0) : ℝ≥0∞) < g x} := fun x hx ↦ by
    rw [Set.mem_ofPred_eq] at hx ⊢
    rw [ENNReal.coe_div hc.ne']
    exact ENNReal.div_lt_of_lt_mul' hx
  have hmeas : haarMeasure m hm {x : Group m | (t : ℝ≥0∞) < (c : ℝ≥0∞) * g x} ^ (1 / p) ≤
      haarMeasure m hm {x : Group m | ((t / c : ℝ≥0) : ℝ≥0∞) < g x} ^ (1 / p) :=
    ENNReal.rpow_le_rpow (measure_mono hset) (one_div_nonneg.2 hp.le)
  calc (t : ℝ≥0∞) * haarMeasure m hm {x : Group m | (t : ℝ≥0∞) < (c : ℝ≥0∞) * g x} ^ (1 / p)
      = (c : ℝ≥0∞) * (((t / c : ℝ≥0) : ℝ≥0∞) *
          haarMeasure m hm {x : Group m | (t : ℝ≥0∞) < (c : ℝ≥0∞) * g x} ^ (1 / p)) := by
        rw [← mul_assoc, ← ENNReal.coe_mul, mul_div_cancel₀ _ hc.ne']
    _ ≤ (c : ℝ≥0∞) * (((t / c : ℝ≥0) : ℝ≥0∞) *
          haarMeasure m hm {x : Group m | ((t / c : ℝ≥0) : ℝ≥0∞) < g x} ^ (1 / p)) :=
        mul_le_mul_right (mul_le_mul_right hmeas _) (c : ℝ≥0∞)
    _ ≤ (c : ℝ≥0∞) * eWeakLpNorm m hm p g :=
        mul_le_mul_right (le_eWeakLpNorm m hm p g (t / c)) (c : ℝ≥0∞)

/-- Power identity `‖g‖_{\mathrm{weak}\text{-}L_p}^p = \sup_{t \ge 0} t^p \mu(\{g > t\})`
for `0 < p`. -/
theorem eWeakLpNorm_rpow {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {p : ℝ} (hp : 0 < p)
    (g : Group m → ℝ≥0∞) :
    eWeakLpNorm m hm p g ^ p =
      ⨆ t : ℝ≥0, (t : ℝ≥0∞) ^ p * haarMeasure m hm {x : Group m | (t : ℝ≥0∞) < g x} := by
  let S := ⨆ t : ℝ≥0, (t : ℝ≥0∞) ^ p * haarMeasure m hm {x : Group m | (t : ℝ≥0∞) < g x}
  refine le_antisymm ?_ ?_
  · have h1 : eWeakLpNorm m hm p g ≤ S ^ (1 / p) := by
      rw [eWeakLpNorm_le_iff]
      intro t
      have hle : (t : ℝ≥0∞) ^ p * haarMeasure m hm {x : Group m | (t : ℝ≥0∞) < g x} ≤ S :=
        le_iSup (fun s : ℝ≥0 ↦
          (s : ℝ≥0∞) ^ p * haarMeasure m hm {x : Group m | (s : ℝ≥0∞) < g x}) t
      have hr := ENNReal.rpow_le_rpow hle (one_div_nonneg.2 hp.le)
      rwa [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hp.le), ← ENNReal.rpow_mul,
        mul_one_div_cancel hp.ne', ENNReal.rpow_one] at hr
    have h2 := ENNReal.rpow_le_rpow h1 hp.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one] at h2
  · refine iSup_le fun t ↦ ?_
    have hr := ENNReal.rpow_le_rpow (le_eWeakLpNorm m hm p g t) hp.le
    rwa [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp.ne', ENNReal.rpow_one] at hr

/-- For any integrable function `b : Group m → ℂ`, the martingale Fejér means of
`r ↦ partialSum m hm (radix m r) b` coincide with `fejerMean m hm n b`. -/
theorem martingaleFejerMean_partialSum_radix {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (n : ℕ)
    {b : Group m → ℂ} (hb : Integrable b (haarMeasure m hm)) (x : Group m) :
    martingaleFejerMean m hm n (fun r ↦ partialSum m hm (radix m r) b) x =
      fejerMean m hm n b x := by
  rw [martingaleFejerMean_def, fejerMean_def]
  congr 1
  refine sum_congr rfl fun k _ ↦ ?_
  rw [martingalePartialSum_def, partialSum_def]
  exact sum_congr rfl fun i _ ↦ by rw [martingaleFourierCoeff_partialSum_radix hm hb i]

/-- Vanishing of low-order Fejér means (`n ≤ M_R + 1`) for mean-zero functions supported on
`cylinder m R y`. -/
theorem fejerMean_eq_zero_of_support_subset_cylinder {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {R n : ℕ}
    (hn : n ≤ radix m R + 1) {y : Group m} {b : Group m →
      ℂ} (hsupp : ∀ x ∉ cylinder m R y, b x = 0)
    (hmean : ∫ x, b x ∂haarMeasure m hm = 0) (x : Group m) :
    fejerMean m hm n b x = 0 := by
  rw [fejerMean_def, sum_eq_zero, mul_zero]
  intro k hk
  exact partialSum_eq_zero_of_forall_fourierCoeff_eq_zero hm (fun j hj ↦
    fourierCoeff_eq_zero_of_subset_cylinder hm hsupp hmean (lt_of_lt_of_le hj (Nat.lt_succ_iff.1
      (lt_of_lt_of_le (mem_range.1 hk) hn)))) x

/-- Single-shell Fejér mean upper bound for functions supported on `cylinder m R y`:
when `k < R` and `x - y ∈ fejerShell m k R`, `‖\sigma_n b(x)‖ \le M_{k + 1} \int ‖b‖`. -/
theorem norm_fejerMean_le_of_sub_mem_fejerShell {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {k R : ℕ}
    (hkR : k < R) (n : ℕ) {x y : Group m} (hx : x - y ∈ fejerShell m k R) {b : Group m → ℂ}
    (hb : Integrable b (haarMeasure m hm)) (hsupp : ∀ w ∉ cylinder m R y, b w = 0) :
    ‖fejerMean m hm n b x‖ ≤ (radix m (k + 1) : ℝ) * ∫ w, ‖b w‖ ∂haarMeasure m hm := by
  have hint : Integrable (fun w : Group m ↦ b w * fejerKernel m n (x - w)) (haarMeasure m hm) :=
    hb.mul_bdd (meas_fejerKernel_sub m n x).aestronglyMeasurable
      (ae_of_all _ fun w ↦ norm_fejerKernel_le m n (x - w))
  rw [fejerMean_eq_integral_fejerKernel hm n hb x, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono hint.norm (hb.norm.const_mul _)
    fun w ↦ ?_)
  dsimp only; rw [norm_mul, mul_comm]
  by_cases hw : w ∈ cylinder m R y
  · have hnot : x - w ∉ zeroCylinder m (k + 1) := fun h0 ↦ (mem_fejerShell_iff.1 hx).2 (by
      change x k - y k = 0; rw [← mem_cylinder_iff.1 hw k hkR]
      exact mem_zeroCylinder_iff.1 h0 k (Nat.lt_succ_self k))
    exact mul_le_mul_of_nonneg_right (norm_fejerKernel_le_radix_of_notMem_zeroCylinder hm n hnot)
      (norm_nonneg _)
  · simp [hsupp w hw]

/-- Two-coordinate shell Fejér mean upper bound for mean-zero functions supported on
`cylinder m R y`: when `k < l < R`, `x - y ∈ fejerShell m k l`, and `(x - y) l ≠ 0`,
`‖\sigma_n b(x)‖ \le (M_{k + 1} M_{l + 1} / M_R) \int ‖b‖`. -/
theorem norm_fejerMean_le_of_sub_mem_fejerShell_of_ne {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {k l R : ℕ}
    (hkl : k < l) (hlR : l < R) (n : ℕ) {x y : Group m} (hx : x - y ∈ fejerShell m k l)
    (hxl : (x - y) l ≠ 0) {b : Group m → ℂ} (hb : Integrable b (haarMeasure m hm))
    (hsupp : ∀ w ∉ cylinder m R y, b w = 0) (hmean : ∫ w, b w ∂haarMeasure m hm = 0) :
    ‖fejerMean m hm n b x‖ ≤
      ((radix m (k + 1) : ℝ) * (radix m (l + 1) : ℝ) / (radix m R : ℝ)) *
        ∫ w, ‖b w‖ ∂haarMeasure m hm := by
  have hmp : ∀ j, 0 < m j := fun j ↦ lt_of_lt_of_le (by norm_num) (hm j)
  by_cases hnR : n ≤ radix m R + 1
  · rw [fejerMean_eq_zero_of_support_subset_cylinder hm hnR hsupp hmean x, norm_zero]
    exact mul_nonneg (by positivity) (integral_nonneg fun _ ↦ norm_nonneg _)
  · have hRn : radix m R < n := Nat.lt_of_succ_lt (not_le.1 hnR)
    have hMR_pos : (0 : ℝ) < (radix m R : ℝ) := Nat.cast_pos.2 (radix_pos hmp R)
    have hint : Integrable (fun w : Group m ↦ b w * fejerKernel m n (x - w)) (haarMeasure m hm) :=
      hb.mul_bdd (meas_fejerKernel_sub m n x).aestronglyMeasurable
        (ae_of_all _ fun w ↦ norm_fejerKernel_le m n (x - w))
    rw [fejerMean_eq_integral_fejerKernel hm n hb x, ← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans (integral_mono hint.norm (hb.norm.const_mul _)
      fun w ↦ ?_)
    dsimp only; rw [norm_mul, mul_comm]
    by_cases hw : w ∈ cylinder m R y
    · have hnot : x - w ∉ zeroCylinder m (k + 1) := fun h0 ↦ (mem_fejerShell_iff.1 hx).2 (by
        change x k - y k = 0; rw [← mem_cylinder_iff.1 hw k (lt_trans hkl hlR)]
        exact mem_zeroCylinder_iff.1 h0 k (Nat.lt_succ_self k))
      have hwl : (x - w) l ≠ 0 := by
        change x l - w l ≠ 0; rw [mem_cylinder_iff.1 hw l hlR]; exact hxl
      exact mul_le_mul_of_nonneg_right ((norm_fejerKernel_le_radix_mul_radix_div hm hkl n hnot
        hwl).trans (div_le_div_of_nonneg_left (by positivity) hMR_pos (Nat.cast_le.2 hRn.le)))
        (norm_nonneg _)
    · simp [hsupp w hw]

private lemma meas_sub_const (m : ℕ → ℕ) (y : Group m) : Measurable (fun x : Group m ↦ x - y) := by
  rw [show (fun x : Group m ↦ x - y) = fun x ↦ -y + x by ext x; rw [sub_eq_add_neg, add_comm]]
  exact measurable_const_add (-y)

private lemma haar_sub_mem {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (y : Group m) (S : Set (Group m)) :
    haarMeasure m hm {x : Group m | x - y ∈ S} = haarMeasure m hm S := by
  rw [show {x : Group m | x - y ∈ S} = (fun x ↦ -y + x) ⁻¹' S by
    ext x; simp [sub_eq_add_neg, add_comm], measure_preimage_add]

private lemma sum_radix_rpow12_le {m : ℕ → ℕ} (hm : ∀ j, 2 ≤ m j) (K : ℕ) :
    ∑ k ∈ Finset.range K, (radix m (k + 1) : ℝ≥0∞) ^ (1 / 2 : ℝ) ≤
      4 * (radix m K : ℝ≥0∞) ^ (1 / 2 : ℝ) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ]
    have hcast : (16 : ℝ≥0∞) * (radix m K : ℝ≥0∞) ≤ (9 : ℝ≥0∞) * (radix m (K + 1) : ℝ≥0∞) := by
      exact_mod_cast
        (by rw [radix_succ]; have := hm K; nlinarith : 16 * radix m K ≤ 9 * radix m (K + 1))
    have hpow := rpow_le_rpow hcast (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [mul_rpow_of_nonneg _ _ (by norm_num), mul_rpow_of_nonneg _ _ (by norm_num),
      show (16 : ℝ≥0∞) = (4 : ℝ≥0∞) ^ (2 : ℝ) by norm_num,
      show (9 : ℝ≥0∞) = (3 : ℝ≥0∞) ^ (2 : ℝ) by norm_num, ← rpow_mul, ← rpow_mul,
      show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, rpow_one, rpow_one] at hpow
    exact (add_le_add (ih.trans hpow) le_rfl).trans_eq (by ring)

private lemma sum_radix_rpow34_le {m : ℕ → ℕ} (hm : ∀ j, 2 ≤ m j) (K : ℕ) :
    ∑ k ∈ Finset.range K, (radix m (k + 1) : ℝ≥0∞) ^ (3 / 4 : ℝ) ≤
      4 * (radix m K : ℝ≥0∞) ^ (3 / 4 : ℝ) := by
  have hmp : ∀ j, 0 < m j := fun j ↦ lt_of_lt_of_le (by norm_num) (hm j)
  have hsp : (3 / 4 : ℝ) = (1 / 2 : ℝ) + (1 / 4 : ℝ) := by norm_num
  have ht : ∀ k ∈ Finset.range K, (radix m (k + 1) : ℝ≥0∞) ^ (3 / 4 : ℝ) ≤
      (radix m (k + 1) : ℝ≥0∞) ^ (1 / 2 : ℝ) * (radix m K : ℝ≥0∞) ^ (1 / 4 : ℝ) := fun k hk ↦ by
    rw [hsp, rpow_add _ _ (Nat.cast_ne_zero.2 (radix_ne_zero hmp (k + 1))) (natCast_ne_top _)]
    gcongr; exact Nat.cast_le.2 (radix_le_radix hmp (Nat.succ_le_of_lt (mem_range.1 hk)))
  exact (((sum_le_sum ht).trans_eq (sum_mul _ _ _).symm).trans
    (mul_le_mul' (sum_radix_rpow12_le hm K) le_rfl)).trans_eq (by
      rw [mul_assoc, ← rpow_add _ _ (Nat.cast_ne_zero.2 (radix_ne_zero hmp K)) (natCast_ne_top _),
        ← hsp])

private lemma seven_mul_radix_qinv_le {m : ℕ → ℕ} (hm : ∀ j, 2 ≤ m j) (j : ℕ) :
    7 * ((radix m (j + 1) : ℝ≥0∞) ^ (1 / 4 : ℝ))⁻¹ ≤
      6 * ((radix m j : ℝ≥0∞) ^ (1 / 4 : ℝ))⁻¹ := by
  have hmp : ∀ i, 0 < m i := fun i ↦ lt_of_lt_of_le (by norm_num) (hm i)
  have hcast : (2401 : ℝ≥0∞) * (radix m j : ℝ≥0∞) ≤
      (1296 : ℝ≥0∞) * (radix m (j + 1) : ℝ≥0∞) := by
    exact_mod_cast (by
      rw [radix_succ]; have := hm j; nlinarith : 2401 * radix m j ≤ 1296 * radix m (j + 1))
  have hpow := rpow_le_rpow hcast (by norm_num : (0 : ℝ) ≤ 1 / 4)
  rw [mul_rpow_of_nonneg _ _ (by norm_num), mul_rpow_of_nonneg _ _ (by norm_num),
    show (2401 : ℝ≥0∞) = (7 : ℝ≥0∞) ^ (4 : ℝ) by norm_num,
    show (1296 : ℝ≥0∞) = (6 : ℝ≥0∞) ^ (4 : ℝ) by norm_num, ← rpow_mul, ← rpow_mul,
    show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, rpow_one, rpow_one] at hpow
  let A := (radix m j : ℝ≥0∞) ^ (1 / 4 : ℝ); let B := (radix m (j + 1) : ℝ≥0∞) ^ (1 / 4 : ℝ)
  have hA0 : A ≠ 0 := (rpow_pos (Nat.cast_pos.2 (radix_pos hmp j)) (natCast_ne_top _)).ne'
  have hAt : A ≠ ⊤ := rpow_ne_top_of_nonneg (by norm_num) (natCast_ne_top _)
  have hB0 : B ≠ 0 := (rpow_pos (Nat.cast_pos.2 (radix_pos hmp (j + 1))) (natCast_ne_top _)).ne'
  have hBt : B ≠ ⊤ := rpow_ne_top_of_nonneg (by norm_num) (natCast_ne_top _)
  have h1 : 7 * B⁻¹ = (7 * A) * (A⁻¹ * B⁻¹) := by
    rw [mul_assoc, ← mul_assoc A, ENNReal.mul_inv_cancel hA0 hAt, one_mul]
  rw [h1]
  exact (mul_le_mul' hpow le_rfl).trans_eq (by
    rw [mul_comm A⁻¹ B⁻¹, mul_assoc, ← mul_assoc B, ENNReal.mul_inv_cancel hB0 hBt, one_mul])

private lemma sum_Ico_radix_qinv_le {m : ℕ → ℕ} (hm : ∀ j, 2 ≤ m j) (a R : ℕ) :
    ∑ l ∈ Finset.Ico a R, ((radix m l : ℝ≥0∞) ^ (1 / 4 : ℝ))⁻¹ ≤
      7 * ((radix m a : ℝ≥0∞) ^ (1 / 4 : ℝ))⁻¹ := by
  have haux : ∀ (d a : ℕ), ∑ l ∈ Finset.Ico a (a + d), ((radix m l : ℝ≥0∞) ^ (1 / 4 : ℝ))⁻¹ ≤
      7 * ((radix m a : ℝ≥0∞) ^ (1 / 4 : ℝ))⁻¹ := fun d ↦ by
    induction d with
    | zero => intro a; simp
    | succ d ih =>
      intro a
      rw [show Finset.Ico a (a + (d + 1)) = insert a (Finset.Ico (a + 1) ((a + 1) + d)) by
        ext l; simp only [Finset.mem_Ico, Finset.mem_insert]; omega, sum_insert (by simp)]
      exact (add_le_add le_rfl ((ih (a + 1)).trans (seven_mul_radix_qinv_le hm a))).trans_eq
        (by ring)
  by_cases haR : a ≤ R
  · rw [← Nat.add_sub_of_le haR]; exact haux (R - a) a
  · rw [Finset.Ico_eq_empty (not_lt.2 (Nat.le_of_not_le haR)), sum_empty]; exact zero_le

/-- Mean-zero cylinder-supported $L_{3/4}$ tail bound for `fejerMaximal`: on bounded Vilenkin
groups, there exists `C < ⊤` such that for every `K ≤ R` and integrable `b` supported on
`cylinder m R y` with `\int b\,d\mu = 0`,
`\int_{(I_K(y))^c} (\sigma^* b)^{3/4}\,d\mu \le C M_K^{1/2} M_R^{-3/4} (\int ‖b‖)^{3/4}`. -/
theorem setLIntegral_fejerMaximal_rpow_compl_cylinder_le {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    (hbdd : IsBounded m) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {K R : ℕ}, K ≤ R → ∀ (y : Group m) {b : Group m → ℂ},
      Integrable b (haarMeasure m hm) → (∀ w ∉ cylinder m R y, b w = 0) →
      (∫ w, b w ∂haarMeasure m hm = 0) →
      ∫⁻ x in (cylinder m K y)ᶜ,
        (fejerMaximal m hm (fun r ↦ partialSum m hm (radix m r) b) x) ^ (3 / 4 : ℝ)
        ∂haarMeasure m hm ≤
        C * (radix m K : ℝ≥0∞) ^ (1 / 2 : ℝ) * ((radix m R : ℝ≥0∞)⁻¹) ^ (3 / 4 : ℝ) *
          ENNReal.ofReal (∫ w, ‖b w‖ ∂haarMeasure m hm) ^ (3 / 4 : ℝ) := by
  let μ := haarMeasure m hm; let rM : ℕ → ℝ≥0∞ := fun n ↦ (radix m n : ℝ≥0∞)
  have hmp : ∀ j, 0 < m j := fun j ↦ lt_of_lt_of_le (by norm_num) (hm j)
  have hr0 : ∀ n, rM n ≠ 0 := fun n ↦ Nat.cast_ne_zero.2 (radix_ne_zero hmp n)
  have hrt : ∀ n, rM n ≠ ⊤ := fun n ↦ natCast_ne_top _
  obtain ⟨B, hB⟩ := (isBounded_iff m).1 hbdd
  let C : ℝ≥0∞ := 4 * (B : ℝ≥0∞) + 28 * (B : ℝ≥0∞) * (B : ℝ≥0∞) ^ (3 / 4 : ℝ)
  have hC_lt : C < ⊤ := add_lt_top.2 ⟨mul_lt_top ofNat_ne_top.lt_top (natCast_lt_top B),
    mul_lt_top (mul_lt_top ofNat_ne_top.lt_top (natCast_lt_top B))
      (rpow_lt_top_of_nonneg (by norm_num) (natCast_ne_top B))⟩
  refine ⟨C, hC_lt, fun {K R} hKR y {b} hb hsupp hmean ↦ ?_⟩
  let g : Group m → ℝ≥0∞ :=
    fun x ↦ (fejerMaximal m hm (fun r ↦ partialSum m hm (radix m r) b) x) ^ (3 / 4 : ℝ)
  let L : ℝ≥0∞ := ENNReal.ofReal (∫ w, ‖b w‖ ∂μ)
  let A : ℕ → Set (Group m) := fun k ↦ {x : Group m | x - y ∈ fejerShell m k R}
  let D : ℕ → ℕ → Set (Group m) :=
    fun k l ↦ {x : Group m | x - y ∈ fejerShell m k l ∧ (x - y) l ≠ 0}
  have hcov : (cylinder m K y)ᶜ ⊆ (⋃ k ∈ Finset.range K, A k) ∪
      (⋃ k ∈ Finset.range K, ⋃ l ∈ Finset.Ico (k + 1) R, D k l) := fun x hx ↦ by
    rcases compl_zeroCyl_subset m K R (fun h0 ↦ hx (mem_cylinder_iff_sub_mem_zeroCylinder.2 h0))
      with h1 | h2
    · left; obtain ⟨k, hk, hxk⟩ := Set.mem_iUnion₂.1 h1; exact Set.mem_iUnion₂.2 ⟨k, hk, hxk⟩
    · right; obtain ⟨k, hk, h2'⟩ := Set.mem_iUnion₂.1 h2
      obtain ⟨l, hl, hxl⟩ := Set.mem_iUnion₂.1 h2'
      exact Set.mem_iUnion₂.2 ⟨k, hk, Set.mem_iUnion₂.2 ⟨l, hl, hxl⟩⟩
  have hA : ∀ k ∈ Finset.range K, ∫⁻ x in A k, g x ∂μ ≤
      (B : ℝ≥0∞) * (rM R)⁻¹ * (rM (k + 1)) ^ (3 / 4 : ℝ) * L ^ (3 / 4 : ℝ) := fun k hk ↦ by
    have hkR : k < R := lt_of_lt_of_le (mem_range.1 hk) hKR
    have hpt : ∀ x ∈ A k, g x ≤ (rM (k + 1)) ^ (3 / 4 : ℝ) * L ^ (3 / 4 : ℝ) := fun x hx ↦ by
      dsimp only [g, rM]; rw [← mul_rpow_of_nonneg _ _ (by norm_num)]
      refine rpow_le_rpow (iSup_le fun n ↦ ?_) (by norm_num)
      rw [martingaleFejerMean_partialSum_radix hm n hb x, ← ofReal_norm,
        ← ofReal_natCast (radix m (k + 1)), ← ofReal_mul (Nat.cast_nonneg _)]
      exact ofReal_le_ofReal (norm_fejerMean_le_of_sub_mem_fejerShell hm hkR n hx hb hsupp)
    have hmeas : μ (A k) ≤ (B : ℝ≥0∞) * (rM R)⁻¹ := by
      rw [haar_sub_mem hm y]
      exact (haarMeasure_fejerShell_le hm k R).trans (mul_le_mul' (Nat.cast_le.2 (hB k)) le_rfl)
    exact (((setLIntegral_mono' ((measurableSet_fejerShell m k R).preimage (meas_sub_const m y))
      hpt).trans_eq (setLIntegral_const _ _)).trans (mul_le_mul' le_rfl hmeas)).trans_eq (by ring)
  have hD : ∀ k ∈ Finset.range K, ∀ l ∈ Finset.Ico (k + 1) R, ∫⁻ x in D k l, g x ∂μ ≤
      (B : ℝ≥0∞) * (B : ℝ≥0∞) ^ (3 / 4 : ℝ) *
        ((rM (k + 1)) ^ (3 / 4 : ℝ) * ((rM l) ^ (1 / 4 : ℝ))⁻¹) *
        ((rM R)⁻¹) ^ (3 / 4 : ℝ) * L ^ (3 / 4 : ℝ) := fun k _ l hl ↦ by
    have hkl : k < l := (Finset.mem_Ico.1 hl).1; have hlR : l < R := (Finset.mem_Ico.1 hl).2
    have hpt : ∀ x ∈ D k l, g x ≤ (B : ℝ≥0∞) ^ (3 / 4 : ℝ) * (rM (k + 1)) ^ (3 / 4 : ℝ) *
        (rM l) ^ (3 / 4 : ℝ) * ((rM R)⁻¹) ^ (3 / 4 : ℝ) * L ^ (3 / 4 : ℝ) := fun x hx ↦ by
      have h1 : fejerMaximal m hm (fun r ↦ partialSum m hm (radix m r) b) x ≤
          (B : ℝ≥0∞) * rM (k + 1) * rM l * (rM R)⁻¹ * L := iSup_le fun n ↦ by
        rw [martingaleFejerMean_partialSum_radix hm n hb x, ← ofReal_norm]
        have hreal : ‖fejerMean m hm n b x‖ ≤
            (B : ℝ) * (radix m (k + 1) : ℝ) * (radix m l : ℝ) * (radix m R : ℝ)⁻¹ *
              ∫ w, ‖b w‖ ∂μ := by
          refine (norm_fejerMean_le_of_sub_mem_fejerShell_of_ne hm hkl hlR n hx.1 hx.2 hb hsupp
            hmean).trans ?_
          rw [radix_succ m l, Nat.cast_mul, div_eq_mul_inv]
          have hml : (m l : ℝ) ≤ (B : ℝ) := Nat.cast_le.2 (hB l)
          have hnn : 0 ≤ (radix m (k + 1) : ℝ) * (radix m l : ℝ) * (radix m R : ℝ)⁻¹ *
              ∫ w, ‖b w‖ ∂μ := mul_nonneg (by positivity) (integral_nonneg fun _ ↦ norm_nonneg _)
          nlinarith
        exact (ofReal_le_ofReal hreal).trans_eq (by
          rw [ofReal_mul (by positivity), ofReal_mul (by positivity), ofReal_mul (by positivity),
            ofReal_mul (by positivity), ofReal_natCast, ofReal_natCast, ofReal_natCast,
            ofReal_inv_of_pos (Nat.cast_pos.2 (radix_pos hmp R)), ofReal_natCast])
      refine (rpow_le_rpow h1 (by norm_num)).trans_eq ?_
      repeat rw [mul_rpow_of_nonneg _ _ (by norm_num)]
    have hmeas : μ (D k l) ≤ (B : ℝ≥0∞) * (rM l)⁻¹ :=
      (measure_mono (show D k l ⊆ {x : Group m | x - y ∈ fejerShell m k l} from
        fun _ hx ↦ hx.1)).trans (by
          rw [haar_sub_mem hm y]
          exact (haarMeasure_fejerShell_le hm k l).trans
            (mul_le_mul' (Nat.cast_le.2 (hB k)) le_rfl))
    have hMl : (rM l)⁻¹ * (rM l) ^ (3 / 4 : ℝ) = ((rM l) ^ (1 / 4 : ℝ))⁻¹ := by
      have h := rpow_cancel_left (hr0 l) (hrt l) (b := 1 / 4) (by norm_num : (0 : ℝ) ≤ 3 / 4)
      rwa [show (3 / 4 : ℝ) + (1 / 4 : ℝ) = 1 by norm_num, rpow_one] at h
    have hDm : MeasurableSet (D k l) := ((measurableSet_fejerShell m k l).inter
      ((measurableSet_singleton 0).preimage (measurable_pi_apply l)).compl).preimage
      (meas_sub_const m y)
    refine (((setLIntegral_mono' hDm hpt).trans_eq (setLIntegral_const _ _)).trans
      (mul_le_mul' le_rfl hmeas)).trans_eq ?_
    rw [show (B : ℝ≥0∞) ^ (3 / 4 : ℝ) * rM (k + 1) ^ (3 / 4 : ℝ) * rM l ^ (3 / 4 : ℝ) *
        (rM R)⁻¹ ^ (3 / 4 : ℝ) * L ^ (3 / 4 : ℝ) * ((B : ℝ≥0∞) * (rM l)⁻¹) =
      (B : ℝ≥0∞) * (B : ℝ≥0∞) ^ (3 / 4 : ℝ) *
        (rM (k + 1) ^ (3 / 4 : ℝ) * ((rM l)⁻¹ * rM l ^ (3 / 4 : ℝ))) *
        (rM R)⁻¹ ^ (3 / 4 : ℝ) * L ^ (3 / 4 : ℝ) by ring, hMl]
  have hsum_A : ∑ k ∈ Finset.range K, ∫⁻ x in A k, g x ∂μ ≤
      4 * (B : ℝ≥0∞) * (rM K) ^ (1 / 2 : ℝ) * ((rM R)⁻¹) ^ (3 / 4 : ℝ) * L ^ (3 / 4 : ℝ) := by
    have hMR_inv : (rM R)⁻¹ * (rM K) ^ (3 / 4 : ℝ) ≤
        (rM K) ^ (1 / 2 : ℝ) * ((rM R)⁻¹) ^ (3 / 4 : ℝ) := by
      have h14_0 : (rM K) ^ (1 / 4 : ℝ) ≠ 0 :=
        (rpow_pos (Nat.cast_pos.2 (radix_pos hmp K)) (hrt K)).ne'
      have h14_t : (rM K) ^ (1 / 4 : ℝ) ≠ ⊤ := rpow_ne_top_of_nonneg (by norm_num) (hrt K)
      have hinv1 : ((rM R)⁻¹) ^ (3 / 4 : ℝ) * ((rM R)⁻¹) ^ (1 / 4 : ℝ) = (rM R)⁻¹ := by
        rw [← rpow_add _ _ (ENNReal.inv_ne_zero.2 (hrt R)) (inv_ne_top.2 (hr0 R)),
          show (3 / 4 : ℝ) + (1 / 4 : ℝ) = 1 by norm_num, rpow_one]
      have hK_sp : (rM K) ^ (1 / 4 : ℝ) * (rM K) ^ (1 / 2 : ℝ) = (rM K) ^ (3 / 4 : ℝ) := by
        rw [← rpow_add _ _ (hr0 K) (hrt K), show (1 / 4 : ℝ) + (1 / 2 : ℝ) = 3 / 4 by norm_num]
      have hle_inv : ((rM R)⁻¹) ^ (1 / 4 : ℝ) ≤ ((rM K) ^ (1 / 4 : ℝ))⁻¹ := by
        rw [← inv_rpow]
        exact rpow_le_rpow (ENNReal.inv_le_inv.2 (Nat.cast_le.2 (radix_le_radix hmp hKR)))
          (by norm_num)
      have h1 : (rM R)⁻¹ * (rM K) ^ (3 / 4 : ℝ) =
          ((rM R)⁻¹) ^ (3 / 4 : ℝ) * (((rM R)⁻¹) ^ (1 / 4 : ℝ) * (rM K) ^ (1 / 4 : ℝ)) *
            (rM K) ^ (1 / 2 : ℝ) := by
        rw [← hK_sp]; conv_lhs => rw [← hinv1]
        ring
      rw [h1]
      exact (by gcongr :
        ((rM R)⁻¹) ^ (3 / 4 : ℝ) * (((rM R)⁻¹) ^ (1 / 4 : ℝ) * (rM K) ^ (1 / 4 : ℝ)) *
          (rM K) ^ (1 / 2 : ℝ) ≤
        ((rM R)⁻¹) ^ (3 / 4 : ℝ) * (((rM K) ^ (1 / 4 : ℝ))⁻¹ * (rM K) ^ (1 / 4 : ℝ)) *
          (rM K) ^ (1 / 2 : ℝ)).trans_eq
        (by rw [ENNReal.inv_mul_cancel h14_0 h14_t, mul_one, mul_comm])
    have h1 : ∑ k ∈ Finset.range K, ∫⁻ x in A k, g x ∂μ ≤
        4 * (B : ℝ≥0∞) * ((rM R)⁻¹ * (rM K) ^ (3 / 4 : ℝ)) * L ^ (3 / 4 : ℝ) :=
      (((sum_le_sum hA).trans_eq (by rw [← sum_mul, ← mul_sum])).trans
        (mul_le_mul' (mul_le_mul' le_rfl (sum_radix_rpow34_le hm K)) le_rfl)).trans_eq (by ring)
    exact (h1.trans (mul_le_mul' (mul_le_mul' le_rfl hMR_inv) le_rfl)).trans_eq (by ring)
  have hsum_D : (∑ k ∈ Finset.range K, ∑ l ∈ Finset.Ico (k + 1) R, ∫⁻ x in D k l, g x ∂μ) ≤
      28 * (B : ℝ≥0∞) * (B : ℝ≥0∞) ^ (3 / 4 : ℝ) * (rM K) ^ (1 / 2 : ℝ) *
        ((rM R)⁻¹) ^ (3 / 4 : ℝ) * L ^ (3 / 4 : ℝ) := by
    have hin : ∀ k ∈ Finset.range K,
        (∑ l ∈ Finset.Ico (k + 1) R, (rM (k + 1)) ^ (3 / 4 : ℝ) * ((rM l) ^ (1 / 4 : ℝ))⁻¹) ≤
          7 * (rM (k + 1)) ^ (1 / 2 : ℝ) := fun k _ ↦ by
      rw [← mul_sum]
      refine (mul_le_mul' le_rfl (sum_Ico_radix_qinv_le hm (k + 1) R)).trans_eq ?_
      have hcan := rpow_mul_inv_eq (hr0 (k + 1)) (hrt (k + 1)) (a := 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [show (1 / 2 : ℝ) + (1 / 4 : ℝ) = 3 / 4 by norm_num] at hcan
      rw [mul_left_comm, hcan]
    have h1 : (∑ k ∈ Finset.range K, ∑ l ∈ Finset.Ico (k + 1) R,
        (rM (k + 1)) ^ (3 / 4 : ℝ) * ((rM l) ^ (1 / 4 : ℝ))⁻¹) ≤
        7 * (4 * (rM K) ^ (1 / 2 : ℝ)) :=
      ((sum_le_sum hin).trans_eq (mul_sum _ _ _).symm).trans
        (mul_le_mul' le_rfl (sum_radix_rpow12_le hm K))
    have hfac : (∑ k ∈ Finset.range K, ∑ l ∈ Finset.Ico (k + 1) R,
        (B : ℝ≥0∞) * (B : ℝ≥0∞) ^ (3 / 4 : ℝ) *
          ((rM (k + 1)) ^ (3 / 4 : ℝ) * ((rM l) ^ (1 / 4 : ℝ))⁻¹) *
          ((rM R)⁻¹) ^ (3 / 4 : ℝ) * L ^ (3 / 4 : ℝ)) =
        (B : ℝ≥0∞) * (B : ℝ≥0∞) ^ (3 / 4 : ℝ) *
          (∑ k ∈ Finset.range K, ∑ l ∈ Finset.Ico (k + 1) R,
            (rM (k + 1)) ^ (3 / 4 : ℝ) * ((rM l) ^ (1 / 4 : ℝ))⁻¹) *
          ((rM R)⁻¹) ^ (3 / 4 : ℝ) * L ^ (3 / 4 : ℝ) := by simp_rw [mul_sum, sum_mul]
    exact (((sum_le_sum fun k hk ↦ sum_le_sum (hD k hk)).trans_eq hfac).trans
      (mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl h1) le_rfl) le_rfl)).trans_eq (by ring)
  exact (((lintegral_mono_set hcov).trans (lintegral_union_le _ _ _)).trans (add_le_add
    (setLInt_biUnion_le (Finset.range K) A g)
    ((setLInt_biUnion_le (Finset.range K) (fun k ↦ ⋃ l ∈ Finset.Ico (k + 1) R, D k l) g).trans
      (sum_le_sum fun k _ ↦ setLInt_biUnion_le (Finset.Ico (k + 1) R) (D k) g)))).trans
    ((add_le_add hsum_A hsum_D).trans_eq (by dsimp only [C]; ring))

end Vilenkin
