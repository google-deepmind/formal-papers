module

public import PaperLib.Analysis.QCalculus.Summation

/-!
# The Rogers--Fine Identity and Dixit--Goswami Summation

Development of $q$-hypergeometric transformation and summation theorems on top of
`TauCeti.qPochhammer`, `TauCeti.qPochhammerInf`, and `QCalculus.Summation`:

1. **The Rogers--Fine identity**: `QCalculus.summable_norm_rogersFine_rhs`,
   `QCalculus.summable_rogersFine_rhs`, `QCalculus.summable_norm_rogersFine_prod_lhs`,
   `QCalculus.summable_rogersFine_prod_lhs`, `QCalculus.summable_norm_rogersFine_lhs`,
   `QCalculus.summable_rogersFine_lhs`, `QCalculus.rogersFine_contiguous`,
   `QCalculus.hasSum_rogersFine_prod`, `QCalculus.tsum_rogersFine_prod`,
   `QCalculus.hasSum_rogersFine`, and `QCalculus.tsum_rogersFine`, proved by one-step difference
   iteration over any complete normed field `𝕜` (with the denominator-free product form valid
   even at $\beta = 0$).
2. **The three-parameter Dixit--Goswami identity**: `QCalculus.dixitGoswami_telescope`,
   `QCalculus.hasSum_dixitGoswami`, `QCalculus.tsum_dixitGoswami`, and the specialization
   `QCalculus.tsum_dixitGoswami_zero_right` recovering `QCalculus.tsum_andrewsSubbaraoVidyasagar`
   at $\gamma = 0$.
3. **Sharpness witnesses**: boundary sharpness witnesses at $\tau = 1$
   (`QCalculus.not_summable_rogersFine_rhs_at_one`,
   `QCalculus.rogersFine_lhs_denom_eq_zero_at_one`).

## Main declarations

* Rogers--Fine identity: `QCalculus.summable_norm_rogersFine_rhs`,
  `QCalculus.summable_rogersFine_rhs`, `QCalculus.summable_norm_rogersFine_prod_lhs`,
  `QCalculus.summable_rogersFine_prod_lhs`, `QCalculus.summable_norm_rogersFine_lhs`,
  `QCalculus.summable_rogersFine_lhs`, `QCalculus.rogersFine_contiguous`,
  `QCalculus.hasSum_rogersFine_prod`, `QCalculus.tsum_rogersFine_prod`,
  `QCalculus.hasSum_rogersFine`, `QCalculus.tsum_rogersFine`.
* Dixit--Goswami identity: `QCalculus.dixitGoswami_telescope`, `QCalculus.hasSum_dixitGoswami`,
  `QCalculus.tsum_dixitGoswami`, `QCalculus.tsum_dixitGoswami_zero_right`.
* Boundary sharpness witnesses: `QCalculus.not_summable_rogersFine_rhs_at_one`,
  `QCalculus.rogersFine_lhs_denom_eq_zero_at_one`.

## References

* George E. Andrews, Mohamed El Bachraoui, Aritram Dhar, Ankush Goswami, Runqiao Li, *Weighted
  partitions with interval restrictions: exact formulas and a bivariate master identity*,
  arXiv:2606.11011 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace QCalculus

/-! ### Common analytic helpers and the Rogers--Fine identity -/

section RogersFine

private lemma norm_mul_lt_one {𝕜 : Type*} [NormedField 𝕜] {x y : 𝕜}
    (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) : ‖x * y‖ < 1 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg x) hy.le).trans_lt hx

private lemma qPochhammer_ne_zero_of_qPochhammerInf_ne_zero {𝕜 : Type*} [NormedField 𝕜]
    [CompleteSpace 𝕜] {a q : 𝕜} (hq : ‖q‖ < 1) (ha : TauCeti.qPochhammerInf a q ≠ 0) (n : ℕ) :
    TauCeti.qPochhammer a q n ≠ 0 := by
  rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq a n] at ha
  exact left_ne_zero_of_mul ha

private lemma exists_bound_inv_qPochhammer {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {a q : 𝕜} (hq : ‖q‖ < 1) (ha : TauCeti.qPochhammerInf a q ≠ 0) :
    ∃ C > (0 : ℝ), ∀ n : ℕ, ‖(TauCeti.qPochhammer a q n)⁻¹‖ ≤ C := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (((TauCeti.tendsto_qPochhammer hq a).inv₀ ha).eventually
      (Metric.ball_mem_nhds (TauCeti.qPochhammerInf a q)⁻¹ one_pos))
  let M : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
    fun n ↦ ‖(TauCeti.qPochhammer a q n)⁻¹‖
  refine ⟨max M (‖(TauCeti.qPochhammerInf a q)⁻¹‖ + 1) + 1, by positivity, fun n ↦ ?_⟩
  by_cases hn : n < N + 1
  · linarith [Finset.le_sup' (f := fun j ↦ ‖(TauCeti.qPochhammer a q j)⁻¹‖)
      (Finset.mem_range.mpr hn), le_max_left M (‖(TauCeti.qPochhammerInf a q)⁻¹‖ + 1)]
  · have hball := hN n (by omega)
    rw [dist_eq_norm] at hball
    linarith [norm_le_norm_sub_add (TauCeti.qPochhammer a q n)⁻¹ (TauCeti.qPochhammerInf a q)⁻¹,
      le_max_right M (‖(TauCeti.qPochhammerInf a q)⁻¹‖ + 1)]

private lemma summable_norm_mul_pow_of_tendsto {𝕜 : Type*} [NormedField 𝕜] {f : ℕ → 𝕜} {L q : 𝕜}
    (hq : ‖q‖ < 1) (hf : Filter.Tendsto f Filter.atTop (nhds L)) :
    Summable fun n : ℕ ↦ ‖f n * q ^ n‖ := by
  refine Summable.of_norm_bounded_eventually_nat
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (‖L‖ + 1)) ?_
  filter_upwards [hf.eventually (Metric.ball_mem_nhds L one_pos)] with n hn
  rw [dist_eq_norm] at hn
  rw [norm_norm, norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (by linarith [norm_le_norm_sub_add (f n) L])
    (pow_nonneg (norm_nonneg q) n)

private lemma nat_sq_sub_eq_mul_pred (n : ℕ) : n ^ 2 - n = (n - 1) * n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.succ_sub_one, sq, Nat.mul_succ, Nat.add_sub_cancel, mul_comm]

private lemma nat_sq_sub_succ (n : ℕ) : (n + 1) ^ 2 - (n + 1) = n ^ 2 - n + 2 * n := by
  have hle : n ≤ n ^ 2 := by nlinarith
  have h1 : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
  omega

private noncomputable def rfRhs {𝕜 : Type*} [NormedField 𝕜] (α β τ q : 𝕜) : 𝕜 :=
  ∑' n : ℕ, TauCeti.qPochhammer α q n / TauCeti.qPochhammer β q n * τ ^ n

private noncomputable def rfProdTerm {𝕜 : Type*} [Field 𝕜] (α β τ q : 𝕜) (n : ℕ) : 𝕜 :=
  TauCeti.qPochhammer α q n * (∏ k ∈ Finset.range n, (β - α * τ * q ^ (k + 1))) *
    (1 - α * τ * q ^ (2 * n)) * τ ^ n * q ^ (n ^ 2 - n) /
    (TauCeti.qPochhammer β q n * TauCeti.qPochhammer τ q (n + 1))

private noncomputable def rfProdCoef {𝕜 : Type*} [Field 𝕜] (α β τ q : 𝕜) (n : ℕ) : 𝕜 :=
  TauCeti.qPochhammer α q n * (∏ k ∈ Finset.range n, (β - α * τ * q ^ (k + 1))) *
    τ ^ n * q ^ (n ^ 2 - n) /
    (TauCeti.qPochhammer β q n * TauCeti.qPochhammer τ q n)

private lemma prod_sub_eq_qPochhammer_mul_pow {K : Type*} [Field K] (α β τ q : K) (hβ0 : β ≠ 0)
    (n : ℕ) :
    (∏ k ∈ Finset.range n, (β - α * τ * q ^ (k + 1))) =
      TauCeti.qPochhammer (α * τ * q / β) q n * β ^ n := by
  have hpow : β ^ n = ∏ _k ∈ Finset.range n, β := by simp
  rw [TauCeti.qPochhammer_def, hpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [pow_succ']
  field_simp [hβ0]

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

/-- Absolute summability of the right-hand side of the Rogers--Fine identity over any complete
normed field `𝕜` for $\lVert q \rVert < 1$, $\lVert \tau \rVert < 1$, and $\beta q^k \ne 1$. -/
theorem summable_norm_rogersFine_rhs (α : 𝕜) {β τ q : 𝕜} (hq : ‖q‖ < 1) (hτ : ‖τ‖ < 1)
    (hβ : ∀ k : ℕ, β * q ^ k ≠ 1) :
    Summable fun n : ℕ ↦ ‖TauCeti.qPochhammer α q n / TauCeti.qPochhammer β q n * τ ^ n‖ :=
  summable_norm_mul_pow_of_tendsto hτ
    ((TauCeti.tendsto_qPochhammer hq α).div (TauCeti.tendsto_qPochhammer hq β)
      (TauCeti.qPochhammerInf_ne_zero hq hβ))

/-- Ordinary summability of the right-hand side of the Rogers--Fine identity over any complete
normed field `𝕜` for $\lVert q \rVert < 1$, $\lVert \tau \rVert < 1$, and $\beta q^k \ne 1$. -/
theorem summable_rogersFine_rhs (α : 𝕜) {β τ q : 𝕜} (hq : ‖q‖ < 1) (hτ : ‖τ‖ < 1)
    (hβ : ∀ k : ℕ, β * q ^ k ≠ 1) :
    Summable fun n : ℕ ↦ TauCeti.qPochhammer α q n / TauCeti.qPochhammer β q n * τ ^ n :=
  (summable_norm_rogersFine_rhs α hq hτ hβ).of_norm

omit [CompleteSpace 𝕜] in
private lemma norm_prod_sub_le (α β τ : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) (n : ℕ) :
    ‖∏ k ∈ Finset.range n, (β - α * τ * q ^ (k + 1))‖ ≤ (‖β‖ + ‖α * τ‖) ^ n := by
  rw [norm_prod]
  calc ∏ k ∈ Finset.range n, ‖β - α * τ * q ^ (k + 1)‖
      ≤ ∏ _k ∈ Finset.range n, (‖β‖ + ‖α * τ‖) := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k _ ↦ ?_
        refine (norm_sub_le β _).trans ?_
        rw [norm_mul, norm_pow]
        exact add_le_add le_rfl
          (mul_le_of_le_one_right (norm_nonneg (α * τ)) (pow_le_one₀ (norm_nonneg q) hq.le))
    _ = (‖β‖ + ‖α * τ‖) ^ n := by simp

omit [CompleteSpace 𝕜] in
private lemma eventually_norm_mul_pow_le_half (r : ℝ) {q : 𝕜} (hq : ‖q‖ < 1) :
    ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ n ∧ r * ‖q‖ ^ (n - 1) ≤ 1 / 2 := by
  have hlim : Filter.Tendsto (fun m : ℕ ↦ r * ‖q‖ ^ m) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).const_mul r
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
    (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  refine Filter.eventually_atTop.mpr ⟨M + 1, fun n hn ↦ ⟨by omega, (hM (n - 1) (by omega)).le⟩⟩

private lemma tendsto_rfProdCoef_zero (α : 𝕜) {β τ q : 𝕜} (hq : ‖q‖ < 1) (hτ : ‖τ‖ < 1)
    (hβ : ∀ k : ℕ, β * q ^ k ≠ 1) :
    Filter.Tendsto (fun n : ℕ ↦ rfProdCoef α β τ q n) Filter.atTop (nhds 0) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ :=
    exists_bound_inv_qPochhammer hq (TauCeti.qPochhammerInf_ne_zero hq hβ)
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := exists_bound_inv_qPochhammer hq
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hτ)
  let C : ℝ := Real.exp (‖α‖ / (1 - ‖q‖)) * C₁ * C₂
  have hbound : ∀ᶠ n : ℕ in Filter.atTop, ‖rfProdCoef α β τ q n‖ ≤ C * (1 / 2 : ℝ) ^ n := by
    filter_upwards [eventually_norm_mul_pow_le_half (𝕜 := 𝕜) ((‖β‖ + ‖α * τ‖) * ‖τ‖) hq] with
      n ⟨_, hn⟩
    dsimp only [rfProdCoef]
    rw [div_eq_mul_inv, mul_inv, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul,
      norm_pow, norm_pow, nat_sq_sub_eq_mul_pred, pow_mul]
    have h1 := norm_qPochhammer_le_exp α hq n
    have h2 := norm_prod_sub_le α β τ hq n
    have h3 := hC₁ n
    have h4 := hC₂ n
    have h5 : ((‖β‖ + ‖α * τ‖) * ‖τ‖ * ‖q‖ ^ (n - 1)) ^ n ≤ (1 / 2 : ℝ) ^ n :=
      pow_le_pow_left₀ (by positivity) hn n
    calc ‖TauCeti.qPochhammer α q n‖ * ‖∏ k ∈ Finset.range n, (β - α * τ * q ^ (k + 1))‖ *
          ‖τ‖ ^ n * (‖q‖ ^ (n - 1)) ^ n *
          (‖(TauCeti.qPochhammer β q n)⁻¹‖ * ‖(TauCeti.qPochhammer τ q n)⁻¹‖)
        ≤ Real.exp (‖α‖ / (1 - ‖q‖)) * (‖β‖ + ‖α * τ‖) ^ n *
            ‖τ‖ ^ n * (‖q‖ ^ (n - 1)) ^ n * (C₁ * C₂) := by gcongr
      _ = C * ((‖β‖ + ‖α * τ‖) * ‖τ‖ * ‖q‖ ^ (n - 1)) ^ n := by
          dsimp only [C]; rw [mul_pow, mul_pow]; ring
      _ ≤ C * (1 / 2 : ℝ) ^ n := by gcongr
  have hhalf : Filter.Tendsto (fun n : ℕ ↦ C * (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul C
  exact tendsto_zero_iff_norm_tendsto_zero.mpr <|
    squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hbound hhalf

/-- Absolute summability of the denominator-free product left-hand side of the Rogers--Fine
identity over any complete normed field `𝕜` for $\lVert q \rVert < 1$, $\lVert \tau \rVert < 1$,
and $\beta q^k \ne 1$. -/
theorem summable_norm_rogersFine_prod_lhs (α : 𝕜) {β τ q : 𝕜} (hq : ‖q‖ < 1) (hτ : ‖τ‖ < 1)
    (hβ : ∀ k : ℕ, β * q ^ k ≠ 1) :
    Summable fun n : ℕ ↦
      ‖TauCeti.qPochhammer α q n * (∏ k ∈ Finset.range n, (β - α * τ * q ^ (k + 1))) *
          (1 - α * τ * q ^ (2 * n)) * τ ^ n * q ^ (n ^ 2 - n) /
          (TauCeti.qPochhammer β q n * TauCeti.qPochhammer τ q (n + 1))‖ := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ :=
    exists_bound_inv_qPochhammer hq (TauCeti.qPochhammerInf_ne_zero hq hβ)
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := exists_bound_inv_qPochhammer hq
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hτ)
  let C : ℝ := Real.exp (‖α‖ / (1 - ‖q‖)) * (1 + ‖α * τ‖) * C₁ * C₂
  refine Summable.of_norm_bounded_eventually_nat
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left C) ?_
  filter_upwards [eventually_norm_mul_pow_le_half (𝕜 := 𝕜) ((‖β‖ + ‖α * τ‖) * ‖τ‖) hq] with
    n ⟨_, hn⟩
  rw [norm_norm, div_eq_mul_inv, mul_inv, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul,
    norm_mul, norm_pow, norm_pow, nat_sq_sub_eq_mul_pred, pow_mul ‖q‖ (n - 1) n]
  have h1 := norm_qPochhammer_le_exp α hq n
  have h2 := norm_prod_sub_le α β τ hq n
  have h3 : ‖1 - α * τ * q ^ (2 * n)‖ ≤ 1 + ‖α * τ‖ := by
    refine (norm_sub_le (1 : 𝕜) _).trans ?_
    rw [norm_one, norm_mul, norm_pow]
    linarith [mul_le_of_le_one_right (norm_nonneg (α * τ))
      (pow_le_one₀ (norm_nonneg q) hq.le : ‖q‖ ^ (2 * n) ≤ 1)]
  have h4 := hC₁ n
  have h5 := hC₂ (n + 1)
  have h6 : ((‖β‖ + ‖α * τ‖) * ‖τ‖ * ‖q‖ ^ (n - 1)) ^ n ≤ (1 / 2 : ℝ) ^ n :=
    pow_le_pow_left₀ (by positivity) hn n
  calc ‖TauCeti.qPochhammer α q n‖ * ‖∏ k ∈ Finset.range n, (β - α * τ * q ^ (k + 1))‖ *
        ‖1 - α * τ * q ^ (2 * n)‖ * ‖τ‖ ^ n * (‖q‖ ^ (n - 1)) ^ n *
        (‖(TauCeti.qPochhammer β q n)⁻¹‖ * ‖(TauCeti.qPochhammer τ q (n + 1))⁻¹‖)
      ≤ Real.exp (‖α‖ / (1 - ‖q‖)) * (‖β‖ + ‖α * τ‖) ^ n * (1 + ‖α * τ‖) *
          ‖τ‖ ^ n * (‖q‖ ^ (n - 1)) ^ n * (C₁ * C₂) := by gcongr
    _ = C * ((‖β‖ + ‖α * τ‖) * ‖τ‖ * ‖q‖ ^ (n - 1)) ^ n := by
        dsimp only [C]; rw [mul_pow, mul_pow]; ring
    _ ≤ C * (1 / 2 : ℝ) ^ n := by gcongr

/-- Ordinary summability of the denominator-free product left-hand side of the Rogers--Fine
identity over any complete normed field `𝕜` for $\lVert q \rVert < 1$, $\lVert \tau \rVert < 1$,
and $\beta q^k \ne 1$. -/
theorem summable_rogersFine_prod_lhs (α : 𝕜) {β τ q : 𝕜} (hq : ‖q‖ < 1) (hτ : ‖τ‖ < 1)
    (hβ : ∀ k : ℕ, β * q ^ k ≠ 1) :
    Summable fun n : ℕ ↦
      TauCeti.qPochhammer α q n * (∏ k ∈ Finset.range n, (β - α * τ * q ^ (k + 1))) *
        (1 - α * τ * q ^ (2 * n)) * τ ^ n * q ^ (n ^ 2 - n) /
        (TauCeti.qPochhammer β q n * TauCeti.qPochhammer τ q (n + 1)) :=
  (summable_norm_rogersFine_prod_lhs α hq hτ hβ).of_norm

/-- Absolute summability of the left-hand side of the Rogers--Fine identity over any complete
normed field `𝕜` for $\lVert q \rVert < 1$, $\lVert \tau \rVert < 1$, and $\beta q^k \ne 1$. -/
theorem summable_norm_rogersFine_lhs (α : 𝕜) {β τ q : 𝕜} (hq : ‖q‖ < 1) (hτ : ‖τ‖ < 1)
    (hβ : ∀ k : ℕ, β * q ^ k ≠ 1) :
    Summable fun n : ℕ ↦
      ‖TauCeti.qPochhammer α q n * TauCeti.qPochhammer (α * τ * q / β) q n *
          (1 - α * τ * q ^ (2 * n)) * β ^ n * τ ^ n * q ^ (n ^ 2 - n) /
          (TauCeti.qPochhammer β q n * TauCeti.qPochhammer τ q (n + 1))‖ := by
  by_cases hβ0 : β = 0
  · subst hβ0
    refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    have hn0 : n ≠ 0 := by simpa using hn
    simp [zero_pow hn0]
  · refine (summable_norm_rogersFine_prod_lhs α hq hτ hβ).congr fun n ↦ ?_
    rw [prod_sub_eq_qPochhammer_mul_pow α β τ q hβ0 n]
    congr 1
    ring

/-- Ordinary summability of the left-hand side of the Rogers--Fine identity over any complete
normed field `𝕜` for $\lVert q \rVert < 1$, $\lVert \tau \rVert < 1$, and $\beta q^k \ne 1$. -/
theorem summable_rogersFine_lhs (α : 𝕜) {β τ q : 𝕜} (hq : ‖q‖ < 1) (hτ : ‖τ‖ < 1)
    (hβ : ∀ k : ℕ, β * q ^ k ≠ 1) :
    Summable fun n : ℕ ↦
      TauCeti.qPochhammer α q n * TauCeti.qPochhammer (α * τ * q / β) q n *
        (1 - α * τ * q ^ (2 * n)) * β ^ n * τ ^ n * q ^ (n ^ 2 - n) /
        (TauCeti.qPochhammer β q n * TauCeti.qPochhammer τ q (n + 1)) :=
  (summable_norm_rogersFine_lhs α hq hτ hβ).of_norm

private lemma rf_shift_zero (α : 𝕜) {β τ q : 𝕜} (hq : ‖q‖ < 1) (hτ : ‖τ‖ < 1)
    (hβ : ∀ k : ℕ, β * q ^ k ≠ 1) :
    rfRhs α β τ q = 1 + (1 - α) * τ / (1 - β) * rfRhs (α * q) (β * q) τ q := by
  have hs := summable_rogersFine_rhs α hq hτ hβ
  have hβ1 : ∀ k : ℕ, β * q * q ^ k ≠ 1 := fun k ↦ by
    rw [mul_assoc, ← pow_succ']; exact hβ (k + 1)
  have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr (by simpa using (hβ 0).symm)
  by_cases hq0 : q = 0
  · subst hq0
    dsimp only [rfRhs]
    rw [hs.tsum_eq_zero_add]
    have hts : (∑' n : ℕ,
        TauCeti.qPochhammer (α * 0) (0 : 𝕜) n / TauCeti.qPochhammer (β * 0) 0 n * τ ^ n) =
        ∑' n : ℕ, τ ^ n := tsum_congr fun n ↦ by
      cases n <;> simp [TauCeti.qPochhammer_base_zero_succ]
    have hsum1 : (∑' n : ℕ,
        TauCeti.qPochhammer α (0 : 𝕜) (n + 1) / TauCeti.qPochhammer β 0 (n + 1) * τ ^ (n + 1)) =
        (1 - α) * τ / (1 - β) * ∑' n : ℕ, τ ^ n := by
      have hterm : ∀ n : ℕ,
          TauCeti.qPochhammer α (0 : 𝕜) (n + 1) / TauCeti.qPochhammer β 0 (n + 1) * τ ^ (n + 1) =
            ((1 - α) * τ / (1 - β)) * τ ^ n := fun n ↦ by
        rw [TauCeti.qPochhammer_base_zero_succ α n, TauCeti.qPochhammer_base_zero_succ β n,
          pow_succ']
        ring
      simp_rw [hterm, tsum_mul_left]
    rw [TauCeti.qPochhammer_zero, TauCeti.qPochhammer_zero, div_one, pow_zero, mul_one, hts,
      hsum1]
  · have hs_shift := summable_rogersFine_rhs (α * q) hq hτ hβ1
    dsimp only [rfRhs]
    rw [hs.tsum_eq_zero_add]
    simp only [TauCeti.qPochhammer_zero, div_one, pow_zero, mul_one]
    congr 1
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hβqn := qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq
      (TauCeti.qPochhammerInf_ne_zero hq hβ1) n
    rw [TauCeti.qPochhammer_succ' α q n, TauCeti.qPochhammer_succ' β q n, pow_succ' τ n]
    field_simp [h1β, hβqn]

private lemma rf_one_minus_tau (α : 𝕜) {β τ q : 𝕜} (hq : ‖q‖ < 1) (hτ : ‖τ‖ < 1)
    (hβ : ∀ k : ℕ, β * q ^ k ≠ 1) :
    (1 - τ) * rfRhs (α * q) (β * q) τ q - (1 - β) =
      (β - α * τ * q) * rfRhs (α * q) (β * q) (τ * q) q := by
  have hβ1 : ∀ k : ℕ, β * q * q ^ k ≠ 1 := fun k ↦ by
    rw [mul_assoc, ← pow_succ']; exact hβ (k + 1)
  have hβ1_inf := TauCeti.qPochhammerInf_ne_zero hq hβ1
  have hτq : ‖τ * q‖ < 1 := norm_mul_lt_one hτ hq
  by_cases hq0 : q = 0
  · subst hq0
    have hL0 : rfRhs (α * 0) (β * 0) τ 0 = (1 - τ)⁻¹ := by
      dsimp only [rfRhs]
      have heq : (fun n : ℕ ↦
          TauCeti.qPochhammer (α * 0) (0 : 𝕜) n / TauCeti.qPochhammer (β * 0) 0 n * τ ^ n) =
          fun n : ℕ ↦ τ ^ n := funext fun n ↦ by
        cases n <;> simp [TauCeti.qPochhammer_base_zero_succ]
      rw [heq, tsum_geometric_of_norm_lt_one hτ]
    have hR0 : rfRhs (α * 0) (β * 0) (τ * 0) 0 = 1 := by
      dsimp only [rfRhs]
      have heq : (fun n : ℕ ↦
          TauCeti.qPochhammer (α * 0) (0 : 𝕜) n / TauCeti.qPochhammer (β * 0) 0 n *
            (τ * 0) ^ n) =
          fun n : ℕ ↦ if n = 0 then (1 : 𝕜) else 0 := funext fun n ↦ by cases n <;> simp
      rw [heq, tsum_ite_eq]
    have h1τ : 1 - τ ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [← h] at hτ
    rw [hL0, hR0, mul_inv_cancel₀ h1τ]
    ring
  · have hs1 := summable_rogersFine_rhs (α * q) hq hτ hβ1
    have hs2 := summable_rogersFine_rhs (α * q) hq hτq hβ1
    have hL : (1 - τ) * rfRhs (α * q) (β * q) τ q - (1 - β) =
        β + ∑' n : ℕ, TauCeti.qPochhammer (α * q) q n / TauCeti.qPochhammer (β * q) q (n + 1) *
          (β - α) * q ^ (n + 1) * τ ^ (n + 1) := by
      have hsplit : (1 - τ) * rfRhs (α * q) (β * q) τ q =
          1 + ∑' n : ℕ, (TauCeti.qPochhammer (α * q) q (n + 1) /
              TauCeti.qPochhammer (β * q) q (n + 1) * τ ^ (n + 1) -
            τ * (TauCeti.qPochhammer (α * q) q n / TauCeti.qPochhammer (β * q) q n * τ ^ n)) := by
        have hs1_shift : Summable fun n : ℕ ↦
            TauCeti.qPochhammer (α * q) q (n + 1) /
              TauCeti.qPochhammer (β * q) q (n + 1) * τ ^ (n + 1) :=
          hs1.comp_injective Nat.succ_injective
        dsimp only [rfRhs]
        rw [sub_mul, one_mul, ← tsum_mul_left, hs1.tsum_eq_zero_add,
          TauCeti.qPochhammer_zero, TauCeti.qPochhammer_zero, div_one, pow_zero, mul_one,
          add_sub_assoc, ← hs1_shift.tsum_sub (hs1.mul_left τ)]
      rw [hsplit]
      have hterm : (∑' n : ℕ, (TauCeti.qPochhammer (α * q) q (n + 1) /
              TauCeti.qPochhammer (β * q) q (n + 1) * τ ^ (n + 1) -
            τ * (TauCeti.qPochhammer (α * q) q n / TauCeti.qPochhammer (β * q) q n * τ ^ n))) =
          ∑' n : ℕ, TauCeti.qPochhammer (α * q) q n / TauCeti.qPochhammer (β * q) q (n + 1) *
            (β - α) * q ^ (n + 1) * τ ^ (n + 1) := by
        refine tsum_congr fun n ↦ ?_
        have hden := qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq hβ1_inf n
        have hden1 := qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq hβ1_inf (n + 1)
        have h1βqn : 1 - β * q * q ^ n ≠ 0 :=
          right_ne_zero_of_mul (TauCeti.qPochhammer_succ (β * q) q n ▸ hden1)
        rw [TauCeti.qPochhammer_succ (α * q) q n, TauCeti.qPochhammer_succ (β * q) q n,
          pow_succ' τ n, pow_succ' q n]
        set A := TauCeti.qPochhammer (α * q) q n
        set B := TauCeti.qPochhammer (β * q) q n
        set t := 1 - β * q * q ^ n
        have hBt : B * t ≠ 0 := mul_ne_zero hden h1βqn
        have heq1 : (A * (1 - α * q * q ^ n) / (B * t) * (τ * τ ^ n) -
              τ * (A / B * τ ^ n)) * (B * t) =
            A * (1 - α * q * q ^ n) * (τ * τ ^ n) - τ * (A * t * τ ^ n) := by
          rw [sub_mul]
          have ha : A * (1 - α * q * q ^ n) / (B * t) * (τ * τ ^ n) * (B * t) =
              A * (1 - α * q * q ^ n) * (τ * τ ^ n) := by
            rw [mul_right_comm _ (τ * τ ^ n), div_mul_cancel₀ _ hBt]
          have hb : τ * (A / B * τ ^ n) * (B * t) = τ * (A * t * τ ^ n) := by
            calc _ = τ * (A / B * B) * t * τ ^ n := by ring
              _ = _ := by rw [div_mul_cancel₀ _ hden]; ring
          rw [ha, hb]
        have heq2 : (A / (B * t) * (β - α) * (q * q ^ n) * (τ * τ ^ n)) * (B * t) =
            A * (β - α) * (q * q ^ n) * (τ * τ ^ n) := by
          calc _ = (A / (B * t) * (B * t)) * (β - α) * (q * q ^ n) * (τ * τ ^ n) := by ring
            _ = _ := by rw [div_mul_cancel₀ _ hBt]
        refine mul_right_cancel₀ hBt ?_
        rw [heq1, heq2]
        dsimp only [t]
        ring
      rw [hterm]
      ring
    have hR : (β - α * τ * q) * rfRhs (α * q) (β * q) (τ * q) q =
        β + ∑' n : ℕ, TauCeti.qPochhammer (α * q) q n / TauCeti.qPochhammer (β * q) q (n + 1) *
          (β - α) * q ^ (n + 1) * τ ^ (n + 1) := by
      have hs2_shift : Summable fun n : ℕ ↦
          TauCeti.qPochhammer (α * q) q (n + 1) /
            TauCeti.qPochhammer (β * q) q (n + 1) * (τ * q) ^ (n + 1) :=
        hs2.comp_injective Nat.succ_injective
      dsimp only [rfRhs]
      rw [sub_mul]
      nth_rw 1 [hs2.tsum_eq_zero_add]
      simp only [TauCeti.qPochhammer_zero, div_one, pow_zero, mul_one]
      rw [mul_add, mul_one, ← tsum_mul_left, ← tsum_mul_left, add_sub_assoc,
        ← (hs2_shift.mul_left β).tsum_sub (hs2.mul_left (α * τ * q))]
      congr 1
      refine tsum_congr fun n ↦ ?_
      have hden := qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq hβ1_inf n
      have hden1 := qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq hβ1_inf (n + 1)
      have h1βqn : 1 - β * q * q ^ n ≠ 0 :=
        right_ne_zero_of_mul (TauCeti.qPochhammer_succ (β * q) q n ▸ hden1)
      rw [TauCeti.qPochhammer_succ (α * q) q n, TauCeti.qPochhammer_succ (β * q) q n,
        pow_succ' (τ * q) n, mul_pow, pow_succ' q n, pow_succ' τ n]
      set A := TauCeti.qPochhammer (α * q) q n
      set B := TauCeti.qPochhammer (β * q) q n
      set t := 1 - β * q * q ^ n
      have hBt : B * t ≠ 0 := mul_ne_zero hden h1βqn
      have heq1 : (β * (A * (1 - α * q * q ^ n) / (B * t) * (τ * q * (τ ^ n * q ^ n))) -
            α * τ * q * (A / B * (τ ^ n * q ^ n))) * (B * t) =
          β * (A * (1 - α * q * q ^ n) * (τ * q * (τ ^ n * q ^ n))) -
            α * τ * q * (A * t * (τ ^ n * q ^ n)) := by
        rw [sub_mul]
        have ha : β * (A * (1 - α * q * q ^ n) / (B * t) * (τ * q * (τ ^ n * q ^ n))) * (B * t) =
            β * (A * (1 - α * q * q ^ n) * (τ * q * (τ ^ n * q ^ n))) := by
          rw [mul_assoc β, mul_right_comm _ (τ * q * (τ ^ n * q ^ n)), div_mul_cancel₀ _ hBt]
        have hb : α * τ * q * (A / B * (τ ^ n * q ^ n)) * (B * t) =
            α * τ * q * (A * t * (τ ^ n * q ^ n)) := by
          calc _ = α * τ * q * (A / B * B) * t * (τ ^ n * q ^ n) := by ring
            _ = _ := by rw [div_mul_cancel₀ _ hden]; ring
        rw [ha, hb]
      have heq2 : (A / (B * t) * (β - α) * (q * q ^ n) * (τ * τ ^ n)) * (B * t) =
          A * (β - α) * (q * q ^ n) * (τ * τ ^ n) := by
        calc _ = (A / (B * t) * (B * t)) * (β - α) * (q * q ^ n) * (τ * τ ^ n) := by ring
          _ = _ := by rw [div_mul_cancel₀ _ hBt]
      refine mul_right_cancel₀ hBt ?_
      rw [heq1, heq2]
      dsimp only [t]
      ring
    rw [hL, hR]

private lemma rogersFine_step (α : 𝕜) {β τ q : 𝕜} (hq : ‖q‖ < 1) (hτ : ‖τ‖ < 1)
    (hβ : ∀ k : ℕ, β * q ^ k ≠ 1) :
    rfRhs α β τ q = (1 - α * τ) / (1 - τ) +
      ((1 - α) * (β - α * τ * q) * τ / ((1 - β) * (1 - τ))) *
        rfRhs (α * q) (β * q) (τ * q) q := by
  have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr (by simpa using (hβ 0).symm)
  have h1τ : 1 - τ ≠ 0 := sub_ne_zero.mpr (fun h ↦ by simp [← h] at hτ)
  have h1 := rf_shift_zero α hq hτ hβ
  have h2 := rf_one_minus_tau α hq hτ hβ
  have hlin : (1 - β) * (1 - τ) * rfRhs α β τ q =
      (1 - β) * (1 - α * τ) +
        (1 - α) * (β - α * τ * q) * τ * rfRhs (α * q) (β * q) (τ * q) q := by
    calc (1 - β) * (1 - τ) * rfRhs α β τ q
        = (1 - β) * (1 - τ) + (1 - α) * τ * ((1 - τ) * rfRhs (α * q) (β * q) τ q) := by
          rw [h1]; field_simp [h1β]
      _ = (1 - β) * (1 - τ) +
            (1 - α) * τ * ((1 - β) + (β - α * τ * q) * rfRhs (α * q) (β * q) (τ * q) q) := by
          rw [← h2]; ring
      _ = _ := by ring
  field_simp [h1β, h1τ]
  linear_combination hlin

/-- One-step contiguous recurrence for the Rogers--Fine series over any complete normed field
`𝕜`, valid for all $\beta \in \mathbb{K}$ (including $\beta = 0$) with $\beta q^k \ne 1$. -/
theorem rogersFine_contiguous (α : 𝕜) {β τ q : 𝕜} (hq : ‖q‖ < 1) (hτ : ‖τ‖ < 1)
    (hβ : ∀ k : ℕ, β * q ^ k ≠ 1) :
    (1 - τ) * (∑' n : ℕ, TauCeti.qPochhammer α q n / TauCeti.qPochhammer β q n * τ ^ n) =
      (1 - α * τ) +
        (1 - α) * (β - α * τ * q) * τ / (1 - β) *
          (∑' n : ℕ, TauCeti.qPochhammer (α * q) q n /
            TauCeti.qPochhammer (β * q) q n * (τ * q) ^ n) := by
  have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr (by simpa using (hβ 0).symm)
  have h1τ : 1 - τ ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [← h] at hτ
  have hstep := rogersFine_step α hq hτ hβ
  change (1 - τ) * rfRhs α β τ q =
    (1 - α * τ) + (1 - α) * (β - α * τ * q) * τ / (1 - β) * rfRhs (α * q) (β * q) (τ * q) q
  rw [hstep]
  field_simp [h1β, h1τ]

private lemma rogersFine_prod_iter (α : 𝕜) {β τ q : 𝕜} (hq : ‖q‖ < 1) (hτ : ‖τ‖ < 1)
    (hβ : ∀ k : ℕ, β * q ^ k ≠ 1) (N : ℕ) :
    rfRhs α β τ q = (∑ n ∈ Finset.range N, rfProdTerm α β τ q n) +
      rfProdCoef α β τ q N * rfRhs (α * q ^ N) (β * q ^ N) (τ * q ^ N) q := by
  induction N with
  | zero => simp [rfProdCoef]
  | succ N ih =>
    have hτN : ‖τ * q ^ N‖ < 1 := by
      rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg τ) (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt hτ
    have hβN : ∀ k : ℕ, β * q ^ N * q ^ k ≠ 1 := fun k ↦ by
      rw [mul_assoc, ← pow_add]; exact hβ (N + k)
    have hβN0 : 1 - β * q ^ N ≠ 0 := sub_ne_zero.mpr (hβ N).symm
    have hτN0 : 1 - τ * q ^ N ≠ 0 :=
      sub_ne_zero.mpr (fun h ↦ by simp [← h] at hτN)
    have hβ_inf := TauCeti.qPochhammerInf_ne_zero hq hβ
    have hτ_inf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hτ
    have hβn_ne := qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq hβ_inf N
    have hτn_ne := qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq hτ_inf N
    have hstep := rogersFine_step (α * q ^ N) hq hτN hβN
    rw [Finset.sum_range_succ, ih, hstep, mul_add, ← add_assoc]
    have hterm_eq : rfProdCoef α β τ q N * ((1 - α * q ^ N * (τ * q ^ N)) / (1 - τ * q ^ N)) =
        rfProdTerm α β τ q N := by
      dsimp only [rfProdCoef, rfProdTerm]
      rw [TauCeti.qPochhammer_succ τ q N,
        show α * q ^ N * (τ * q ^ N) = α * τ * q ^ (2 * N) by
          rw [two_mul, pow_add]; ring]
      field_simp [hβn_ne, hτn_ne, hτN0]
    have hcoef_eq : rfProdCoef α β τ q N *
          (((1 - α * q ^ N) * (β * q ^ N - α * q ^ N * (τ * q ^ N) * q) * (τ * q ^ N)) /
            ((1 - β * q ^ N) * (1 - τ * q ^ N))) *
          rfRhs (α * q ^ N * q) (β * q ^ N * q) (τ * q ^ N * q) q =
        rfProdCoef α β τ q (N + 1) *
          rfRhs (α * q ^ (N + 1)) (β * q ^ (N + 1)) (τ * q ^ (N + 1)) q := by
      rw [show α * q ^ N * q = α * q ^ (N + 1) by rw [pow_succ]; ring,
        show β * q ^ N * q = β * q ^ (N + 1) by rw [pow_succ]; ring,
        show τ * q ^ N * q = τ * q ^ (N + 1) by rw [pow_succ]; ring]
      congr 1
      dsimp only [rfProdCoef]
      rw [TauCeti.qPochhammer_succ α q N, TauCeti.qPochhammer_succ β q N,
        TauCeti.qPochhammer_succ τ q N, Finset.prod_range_succ, pow_succ τ N,
        nat_sq_sub_succ N, pow_add q (N ^ 2 - N) (2 * N), two_mul N, pow_add q N N]
      have hfac : β * q ^ N - α * q ^ N * (τ * q ^ N) * q =
          q ^ N * (β - α * τ * q ^ (N + 1)) := by
        rw [pow_succ]; ring
      rw [hfac]
      field_simp [hβn_ne, hτn_ne, hβN0, hτN0]
    rw [hterm_eq, ← mul_assoc, hcoef_eq]

omit [CompleteSpace 𝕜] in
private lemma norm_inv_qPochhammer_uniform_bound {q : 𝕜} (hq : ‖q‖ < 1) :
    ∃ C > (0 : ℝ), ∀ (w : 𝕜), ‖w‖ ≤ 1 / 2 → ∀ n : ℕ, ‖(TauCeti.qPochhammer w q n)⁻¹‖ ≤ C := by
  have hqnorm : ‖(‖q‖ : ℝ)‖ < 1 := by simpa only [Real.norm_of_nonneg (norm_nonneg q)] using hq
  obtain ⟨C, hC_pos, hC⟩ := exists_bound_inv_qPochhammer (a := (1 / 2 : ℝ)) hqnorm
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqnorm (by norm_num))
  refine ⟨C, hC_pos, fun w hw n ↦ ?_⟩
  have hle : TauCeti.qPochhammer (1 / 2 : ℝ) ‖q‖ n ≤ ‖TauCeti.qPochhammer w q n‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ, norm_mul]
      have h1 : 0 ≤ 1 - (1 / 2 : ℝ) * ‖q‖ ^ n := by
        have hk : (1 / 2 : ℝ) * ‖q‖ ^ n ≤ 1 / 2 :=
          mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (norm_nonneg q) hq.le)
        linarith
      have h2 : 1 - (1 / 2 : ℝ) * ‖q‖ ^ n ≤ ‖1 - w * q ^ n‖ := by
        have hlt : ‖w * q ^ n‖ ≤ (1 / 2 : ℝ) * ‖q‖ ^ n := by
          rw [norm_mul, norm_pow]; gcongr
        linarith [norm_le_norm_sub_add (1 : 𝕜) (w * q ^ n), norm_one (α := 𝕜)]
      exact mul_le_mul ih h2 h1 (norm_nonneg _)
  have hpos : 0 < TauCeti.qPochhammer (1 / 2 : ℝ) ‖q‖ n :=
    TauCeti.qPochhammer_pos (by norm_num) (norm_nonneg q) hq.le n
  rw [norm_inv]
  have hinv_le : ‖TauCeti.qPochhammer w q n‖⁻¹ ≤ (TauCeti.qPochhammer (1 / 2 : ℝ) ‖q‖ n)⁻¹ :=
    inv_anti₀ hpos hle
  have hC' := hC n
  rw [Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)] at hC'
  exact hinv_le.trans hC'

omit [CompleteSpace 𝕜] in
private lemma eventually_norm_rfRhs_le (α β τ : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) (hτ : ‖τ‖ < 1) :
    ∃ M ≥ (0 : ℝ), ∀ᶠ N : ℕ in Filter.atTop,
      ‖rfRhs (α * q ^ N) (β * q ^ N) (τ * q ^ N) q‖ ≤ M := by
  obtain ⟨C, hC_pos, hC⟩ := norm_inv_qPochhammer_uniform_bound (𝕜 := 𝕜) hq
  have hlim : Filter.Tendsto (fun N : ℕ ↦ ‖β * q ^ N‖) Filter.atTop (nhds 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).const_mul β).norm
  have h1q : 0 < 1 - ‖q‖ := sub_pos.mpr hq
  let K : ℝ := Real.exp (‖α‖ / (1 - ‖q‖)) * C
  refine ⟨K / (1 - ‖τ‖), div_nonneg (by positivity) (sub_pos.mpr hτ).le, ?_⟩
  filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with N hN
  have hterm_le (n : ℕ) :
      ‖TauCeti.qPochhammer (α * q ^ N) q n / TauCeti.qPochhammer (β * q ^ N) q n *
        (τ * q ^ N) ^ n‖ ≤ K * ‖τ‖ ^ n := by
    rw [div_eq_mul_inv, norm_mul, norm_mul, norm_pow]
    have h1 : ‖TauCeti.qPochhammer (α * q ^ N) q n‖ ≤ Real.exp (‖α‖ / (1 - ‖q‖)) := by
      refine (norm_qPochhammer_le_exp (α * q ^ N) hq n).trans (Real.exp_le_exp.mpr ?_)
      refine div_le_div_of_nonneg_right ?_ h1q.le
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_right (norm_nonneg α) (pow_le_one₀ (norm_nonneg q) hq.le)
    have h2 : ‖(TauCeti.qPochhammer (β * q ^ N) q n)⁻¹‖ ≤ C := hC (β * q ^ N) hN.le n
    have h3 : ‖τ * q ^ N‖ ^ n ≤ ‖τ‖ ^ n := by
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ n
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_right (norm_nonneg τ) (pow_le_one₀ (norm_nonneg q) hq.le)
    dsimp only [K]
    gcongr
  have hgeom : Summable fun n : ℕ ↦ K * ‖τ‖ ^ n :=
    (summable_geometric_of_lt_one (norm_nonneg τ) hτ).mul_left K
  have hnorm_sum := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hgeom
  refine (norm_tsum_le_tsum_norm hnorm_sum).trans
    ((hnorm_sum.tsum_le_tsum hterm_le hgeom).trans_eq ?_)
  rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg τ) hτ, ← div_eq_mul_inv]

/-- The Rogers--Fine identity (`HasSum`, denominator-free product form) over any complete normed
field `𝕜`, valid for all $\beta \in \mathbb{K}$ (including $\beta = 0$) whenever
$\lVert q \rVert < 1$, $\lVert \tau \rVert < 1$, and $\beta q^k \ne 1$ for all
$k \in \mathbb{N}$. -/
theorem hasSum_rogersFine_prod (α : 𝕜) {β τ q : 𝕜} (hq : ‖q‖ < 1) (hτ : ‖τ‖ < 1)
    (hβ : ∀ k : ℕ, β * q ^ k ≠ 1) :
    HasSum
      (fun n : ℕ ↦
        TauCeti.qPochhammer α q n * (∏ k ∈ Finset.range n, (β - α * τ * q ^ (k + 1))) *
          (1 - α * τ * q ^ (2 * n)) * τ ^ n * q ^ (n ^ 2 - n) /
          (TauCeti.qPochhammer β q n * TauCeti.qPochhammer τ q (n + 1)))
      (∑' n : ℕ, TauCeti.qPochhammer α q n / TauCeti.qPochhammer β q n * τ ^ n) := by
  have hs := summable_rogersFine_prod_lhs α hq hτ hβ
  obtain ⟨M, hM0, hM⟩ := eventually_norm_rfRhs_le α β τ hq hτ
  have hrem_zero : Filter.Tendsto
      (fun N : ℕ ↦ rfProdCoef α β τ q N * rfRhs (α * q ^ N) (β * q ^ N) (τ * q ^ N) q)
      Filter.atTop (nhds 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero'
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa using (tendsto_rfProdCoef_zero α hq hτ hβ).norm.mul_const M)
    filter_upwards [hM] with N hN
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hN (norm_nonneg _)
  have hlim_sum : Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, rfProdTerm α β τ q n)
      Filter.atTop (nhds (rfRhs α β τ q)) := by
    have hsub := (tendsto_const_nhds (x := rfRhs α β τ q)).sub hrem_zero
    rw [sub_zero] at hsub
    refine hsub.congr fun N ↦ ?_
    rw [rogersFine_prod_iter α hq hτ hβ N]
    ring
  have heq : (∑' n : ℕ, rfProdTerm α β τ q n) = rfRhs α β τ q :=
    tendsto_nhds_unique hs.hasSum.tendsto_sum_nat hlim_sum
  dsimp only [rfProdTerm, rfRhs] at heq
  exact heq ▸ hs.hasSum

/-- The Rogers--Fine identity (`tsum`, denominator-free product form) over any complete normed
field `𝕜`, valid for all $\beta \in \mathbb{K}$ (including $\beta = 0$). -/
theorem tsum_rogersFine_prod (α : 𝕜) {β τ q : 𝕜} (hq : ‖q‖ < 1) (hτ : ‖τ‖ < 1)
    (hβ : ∀ k : ℕ, β * q ^ k ≠ 1) :
    (∑' n : ℕ,
        TauCeti.qPochhammer α q n * (∏ k ∈ Finset.range n, (β - α * τ * q ^ (k + 1))) *
          (1 - α * τ * q ^ (2 * n)) * τ ^ n * q ^ (n ^ 2 - n) /
          (TauCeti.qPochhammer β q n * TauCeti.qPochhammer τ q (n + 1))) =
      ∑' n : ℕ, TauCeti.qPochhammer α q n / TauCeti.qPochhammer β q n * τ ^ n :=
  (hasSum_rogersFine_prod α hq hτ hβ).tsum_eq

/-- The Rogers--Fine identity (`HasSum` form) over any complete normed field `𝕜`: for
$\lVert q \rVert < 1$, $\lVert \tau \rVert < 1$, $\beta \ne 0$, and $\beta q^k \ne 1$ for all
$k \in \mathbb{N}$,
$\sum_{n=0}^\infty \frac{(\alpha; q)_n (\alpha \tau q / \beta; q)_n (1 - \alpha \tau q^{2n})
\beta^n \tau^n q^{n^2 - n}}{(\beta; q)_n (\tau; q)_{n+1}} =
\sum_{n=0}^\infty \frac{(\alpha; q)_n}{(\beta; q)_n} \tau^n$. -/
theorem hasSum_rogersFine (α : 𝕜) {β τ q : 𝕜} (hq : ‖q‖ < 1) (hτ : ‖τ‖ < 1) (hβ0 : β ≠ 0)
    (hβ : ∀ k : ℕ, β * q ^ k ≠ 1) :
    HasSum
      (fun n : ℕ ↦
        TauCeti.qPochhammer α q n * TauCeti.qPochhammer (α * τ * q / β) q n *
          (1 - α * τ * q ^ (2 * n)) * β ^ n * τ ^ n * q ^ (n ^ 2 - n) /
          (TauCeti.qPochhammer β q n * TauCeti.qPochhammer τ q (n + 1)))
      (∑' n : ℕ, TauCeti.qPochhammer α q n / TauCeti.qPochhammer β q n * τ ^ n) := by
  refine (hasSum_rogersFine_prod α hq hτ hβ).congr_fun fun n ↦ ?_
  rw [prod_sub_eq_qPochhammer_mul_pow α β τ q hβ0 n]
  ring

/-- The Rogers--Fine identity (`tsum` form) over any complete normed field `𝕜`. -/
theorem tsum_rogersFine (α : 𝕜) {β τ q : 𝕜} (hq : ‖q‖ < 1) (hτ : ‖τ‖ < 1) (hβ0 : β ≠ 0)
    (hβ : ∀ k : ℕ, β * q ^ k ≠ 1) :
    (∑' n : ℕ,
        TauCeti.qPochhammer α q n * TauCeti.qPochhammer (α * τ * q / β) q n *
          (1 - α * τ * q ^ (2 * n)) * β ^ n * τ ^ n * q ^ (n ^ 2 - n) /
          (TauCeti.qPochhammer β q n * TauCeti.qPochhammer τ q (n + 1))) =
      ∑' n : ℕ, TauCeti.qPochhammer α q n / TauCeti.qPochhammer β q n * τ ^ n :=
  (hasSum_rogersFine α hq hτ hβ0 hβ).tsum_eq

end RogersFine

/-! ### Three-parameter Dixit--Goswami summation identity -/

section DixitGoswami

/-- Finite telescoping identity underlying the three-parameter Dixit--Goswami summation over any
field `K`: whenever $\beta \ne 0$, $(\beta; q)_{n+1} \ne 0$, and
$(\alpha \gamma q^2 / \beta; q)_{n+1} \ne 0$,
$\frac{(\alpha; q)_{n+1} (\gamma; q)_{n+1}}{(\beta; q)_n (\alpha \gamma q^2 / \beta; q)_n} -
\frac{(\alpha; q)_{n+2} (\gamma; q)_{n+2}}{(\beta; q)_{n+1} (\alpha \gamma q^2 / \beta; q)_{n+1}}
= -\beta \left(1 - \frac{\alpha q}{\beta}\right) \left(1 - \frac{\gamma q}{\beta}\right)
\frac{(\alpha; q)_{n+1} (\gamma; q)_{n+1} q^n}
{(\beta; q)_{n+1} (\alpha \gamma q^2 / \beta; q)_{n+1}}$. -/
theorem dixitGoswami_telescope {K : Type*} [Field K] {α β γ q : K} (hβ0 : β ≠ 0) (n : ℕ)
    (hβ : TauCeti.qPochhammer β q (n + 1) ≠ 0)
    (hδ : TauCeti.qPochhammer (α * γ * q ^ 2 / β) q (n + 1) ≠ 0) :
    TauCeti.qPochhammer α q (n + 1) * TauCeti.qPochhammer γ q (n + 1) /
          (TauCeti.qPochhammer β q n * TauCeti.qPochhammer (α * γ * q ^ 2 / β) q n) -
        TauCeti.qPochhammer α q (n + 2) * TauCeti.qPochhammer γ q (n + 2) /
          (TauCeti.qPochhammer β q (n + 1) * TauCeti.qPochhammer (α * γ * q ^ 2 / β) q (n + 1)) =
      (-β * (1 - α * q / β) * (1 - γ * q / β)) *
        (TauCeti.qPochhammer α q (n + 1) * TauCeti.qPochhammer γ q (n + 1) /
          (TauCeti.qPochhammer β q (n + 1) * TauCeti.qPochhammer (α * γ * q ^ 2 / β) q (n + 1)) *
          q ^ n) := by
  have hβ_s := TauCeti.qPochhammer_succ β q n
  have hδ_s := TauCeti.qPochhammer_succ (α * γ * q ^ 2 / β) q n
  have hprod_ne : (1 - β * q ^ n) * (1 - α * γ * q ^ 2 / β * q ^ n) ≠ 0 :=
    mul_ne_zero (right_ne_zero_of_mul (hβ_s ▸ hβ)) (right_ne_zero_of_mul (hδ_s ▸ hδ))
  have hdiff : (1 - β * q ^ n) * (1 - α * γ * q ^ 2 / β * q ^ n) -
      (1 - α * q ^ (n + 1)) * (1 - γ * q ^ (n + 1)) =
      (-β * (1 - α * q / β) * (1 - γ * q / β)) * q ^ n := by
    rw [pow_succ' q n]
    field_simp [hβ0]
    ring
  rw [TauCeti.qPochhammer_succ α q (n + 1), TauCeti.qPochhammer_succ γ q (n + 1), hβ_s, hδ_s,
    show TauCeti.qPochhammer β q n * (1 - β * q ^ n) *
        (TauCeti.qPochhammer (α * γ * q ^ 2 / β) q n * (1 - α * γ * q ^ 2 / β * q ^ n)) =
      (TauCeti.qPochhammer β q n * TauCeti.qPochhammer (α * γ * q ^ 2 / β) q n) *
        ((1 - β * q ^ n) * (1 - α * γ * q ^ 2 / β * q ^ n)) by ring,
    ← mul_div_mul_right _ _ hprod_ne, ← sub_div]
  have h1 : (-β * (1 - α * q / β) * (1 - γ * q / β)) *
      (TauCeti.qPochhammer α q (n + 1) * TauCeti.qPochhammer γ q (n + 1) /
        (TauCeti.qPochhammer β q n * TauCeti.qPochhammer (α * γ * q ^ 2 / β) q n *
          ((1 - β * q ^ n) * (1 - α * γ * q ^ 2 / β * q ^ n))) * q ^ n) =
      ((-β * (1 - α * q / β) * (1 - γ * q / β)) *
        (TauCeti.qPochhammer α q (n + 1) * TauCeti.qPochhammer γ q (n + 1)) * q ^ n) /
      (TauCeti.qPochhammer β q n * TauCeti.qPochhammer (α * γ * q ^ 2 / β) q n *
        ((1 - β * q ^ n) * (1 - α * γ * q ^ 2 / β * q ^ n))) := by ring
  rw [h1]
  congr 1
  linear_combination TauCeti.qPochhammer α q (n + 1) * TauCeti.qPochhammer γ q (n + 1) * hdiff

private lemma hasSum_of_telescope {𝕜 : Type*} [NormedField 𝕜]
    {g v : ℕ → 𝕜} {c vinf : 𝕜} (hc : c ≠ 0) (hnorm : Summable fun n : ℕ ↦ ‖g n‖)
    (htel : ∀ n : ℕ, v n - v (n + 1) = c * g n) (hv : Filter.Tendsto v Filter.atTop (nhds vinf)) :
    HasSum g ((v 0 - vinf) / c) := by
  rw [hasSum_iff_tendsto_nat_of_summable_norm hnorm]
  refine ((tendsto_const_nhds.sub hv).div_const c).congr fun N ↦ (eq_div_of_mul_eq hc ?_).symm
  rw [mul_comm, Finset.mul_sum, ← Finset.sum_congr rfl fun n _ ↦ htel n, Finset.sum_range_sub' v N]

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

/-- Three-parameter Dixit--Goswami summation identity (`HasSum` form) over any complete normed
field `𝕜`: for $\lVert q \rVert < 1$, $\beta \ne 0$, $\alpha q \ne \beta$, $\gamma q \ne \beta$,
$(\beta; q)_\infty \ne 0$, and $(\alpha \gamma q^2 / \beta; q)_\infty \ne 0$,
$\sum_{n=0}^\infty \frac{(\alpha; q)_n (\gamma; q)_n}{(\beta; q)_n (\alpha \gamma q^2 / \beta; q)_n}
q^n = \frac{\beta^{-1} q}{(1 - \alpha q / \beta)(1 - \gamma q / \beta)}
\frac{(\alpha; q)_\infty (\gamma; q)_\infty}
{(\beta; q)_\infty (\alpha \gamma q^2 / \beta; q)_\infty}
+ \frac{(1 - q / \beta)(1 - \alpha \gamma q / \beta)}
{(1 - \gamma q / \beta)(1 - \alpha q / \beta)}$. -/
theorem hasSum_dixitGoswami {α β γ q : 𝕜} (hq : ‖q‖ < 1) (hβ0 : β ≠ 0)
    (hαβ : α * q ≠ β) (hγβ : γ * q ≠ β) (hβ : TauCeti.qPochhammerInf β q ≠ 0)
    (hδ : TauCeti.qPochhammerInf (α * γ * q ^ 2 / β) q ≠ 0) :
    HasSum
      (fun n : ℕ ↦
        TauCeti.qPochhammer α q n * TauCeti.qPochhammer γ q n /
          (TauCeti.qPochhammer β q n * TauCeti.qPochhammer (α * γ * q ^ 2 / β) q n) * q ^ n)
      ((β⁻¹ * q) / ((1 - α * q / β) * (1 - γ * q / β)) *
          ((TauCeti.qPochhammerInf α q * TauCeti.qPochhammerInf γ q) /
            (TauCeti.qPochhammerInf β q * TauCeti.qPochhammerInf (α * γ * q ^ 2 / β) q)) +
        ((1 - q / β) * (1 - α * γ * q / β)) / ((1 - γ * q / β) * (1 - α * q / β))) := by
  have h1αβ : 1 - α * q / β ≠ 0 := by
    rw [one_sub_div hβ0]; exact div_ne_zero (sub_ne_zero.mpr hαβ.symm) hβ0
  have h1γβ : 1 - γ * q / β ≠ 0 := by
    rw [one_sub_div hβ0]; exact div_ne_zero (sub_ne_zero.mpr hγβ.symm) hβ0
  by_cases hq0 : q = 0
  · subst hq0
    have hsum : HasSum (fun n : ℕ ↦
        TauCeti.qPochhammer α (0 : 𝕜) n * TauCeti.qPochhammer γ 0 n /
          (TauCeti.qPochhammer β 0 n * TauCeti.qPochhammer (α * γ * 0 ^ 2 / β) 0 n) *
          (0 : 𝕜) ^ n) 1 :=
      (hasSum_ite_eq 0 (1 : 𝕜)).congr_fun fun n ↦ by
        cases n with
        | zero => simp
        | succ n => simp [zero_pow (Nat.succ_ne_zero n)]
    convert hsum using 1
    simp
  · have hc : -β * (1 - α * q / β) * (1 - γ * q / β) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hβ0) h1αβ) h1γβ
    have htail_norm : Summable fun n : ℕ ↦
        ‖TauCeti.qPochhammer α q (n + 1) * TauCeti.qPochhammer γ q (n + 1) /
          (TauCeti.qPochhammer β q (n + 1) * TauCeti.qPochhammer (α * γ * q ^ 2 / β) q (n + 1)) *
          q ^ n‖ :=
      summable_norm_mul_pow_of_tendsto hq
        ((((TauCeti.tendsto_qPochhammer hq α).comp (Filter.tendsto_add_atTop_nat 1)).mul
          ((TauCeti.tendsto_qPochhammer hq γ).comp (Filter.tendsto_add_atTop_nat 1))).div
          (((TauCeti.tendsto_qPochhammer hq β).comp (Filter.tendsto_add_atTop_nat 1)).mul
            ((TauCeti.tendsto_qPochhammer hq (α * γ * q ^ 2 / β)).comp
              (Filter.tendsto_add_atTop_nat 1)))
          (mul_ne_zero hβ hδ))
    have htail : HasSum
        (fun n : ℕ ↦
          TauCeti.qPochhammer α q (n + 1) * TauCeti.qPochhammer γ q (n + 1) /
            (TauCeti.qPochhammer β q (n + 1) * TauCeti.qPochhammer (α * γ * q ^ 2 / β) q (n + 1)) *
            q ^ n)
        (((1 - α) * (1 - γ) -
            (TauCeti.qPochhammerInf α q * TauCeti.qPochhammerInf γ q) /
              (TauCeti.qPochhammerInf β q * TauCeti.qPochhammerInf (α * γ * q ^ 2 / β) q)) /
          (-β * (1 - α * q / β) * (1 - γ * q / β))) := by
      have h := hasSum_of_telescope hc htail_norm
        (v := fun n ↦ TauCeti.qPochhammer α q (n + 1) * TauCeti.qPochhammer γ q (n + 1) /
          (TauCeti.qPochhammer β q n * TauCeti.qPochhammer (α * γ * q ^ 2 / β) q n))
        (fun n ↦ dixitGoswami_telescope hβ0 n
          (qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq hβ (n + 1))
          (qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq hδ (n + 1)))
        ((((TauCeti.tendsto_qPochhammer hq α).comp (Filter.tendsto_add_atTop_nat 1)).mul
          ((TauCeti.tendsto_qPochhammer hq γ).comp (Filter.tendsto_add_atTop_nat 1))).div
          ((TauCeti.tendsto_qPochhammer hq β).mul
            (TauCeti.tendsto_qPochhammer hq (α * γ * q ^ 2 / β)))
          (mul_ne_zero hβ hδ))
      simpa only [zero_add, TauCeti.qPochhammer_one, TauCeti.qPochhammer_zero, mul_one,
        div_one] using h
    have hval : 1 + q * (((1 - α) * (1 - γ) -
          (TauCeti.qPochhammerInf α q * TauCeti.qPochhammerInf γ q) /
            (TauCeti.qPochhammerInf β q * TauCeti.qPochhammerInf (α * γ * q ^ 2 / β) q)) /
          (-β * (1 - α * q / β) * (1 - γ * q / β))) =
        (β⁻¹ * q) / ((1 - α * q / β) * (1 - γ * q / β)) *
          ((TauCeti.qPochhammerInf α q * TauCeti.qPochhammerInf γ q) /
            (TauCeti.qPochhammerInf β q * TauCeti.qPochhammerInf (α * γ * q ^ 2 / β) q)) +
        ((1 - q / β) * (1 - α * γ * q / β)) / ((1 - γ * q / β) * (1 - α * q / β)) := by
      set D : 𝕜 := TauCeti.qPochhammerInf β q * TauCeti.qPochhammerInf (α * γ * q ^ 2 / β) q
      set N : 𝕜 := TauCeti.qPochhammerInf α q * TauCeti.qPochhammerInf γ q
      have hD : D ≠ 0 := mul_ne_zero hβ hδ
      have hc0 : -β * (1 - α * q / β) * (1 - γ * q / β) * D ≠ 0 := mul_ne_zero hc hD
      refine mul_right_cancel₀ hc0 ?_
      have hL : (1 + q * (((1 - α) * (1 - γ) - N / D) /
            (-β * (1 - α * q / β) * (1 - γ * q / β)))) *
            (-β * (1 - α * q / β) * (1 - γ * q / β) * D) =
          (-β * (1 - α * q / β) * (1 - γ * q / β) + q * ((1 - α) * (1 - γ))) * D - q * N := by
        calc _ = (-β * (1 - α * q / β) * (1 - γ * q / β)) * D +
                q * ((((1 - α) * (1 - γ) - N / D) / (-β * (1 - α * q / β) * (1 - γ * q / β)) *
                  (-β * (1 - α * q / β) * (1 - γ * q / β))) * D) := by ring
          _ = (-β * (1 - α * q / β) * (1 - γ * q / β)) * D +
                q * (((1 - α) * (1 - γ)) * D - (N / D * D)) := by
              rw [div_mul_cancel₀ _ hc, sub_mul]
          _ = _ := by rw [div_mul_cancel₀ _ hD]; ring
      have hR : ((β⁻¹ * q) / ((1 - α * q / β) * (1 - γ * q / β)) * (N / D) +
            ((1 - q / β) * (1 - α * γ * q / β)) / ((1 - γ * q / β) * (1 - α * q / β))) *
            (-β * (1 - α * q / β) * (1 - γ * q / β) * D) =
          (-β * ((1 - q / β) * (1 - α * γ * q / β))) * D - q * N := by
        have h1 : (β⁻¹ * q) / ((1 - α * q / β) * (1 - γ * q / β)) * (N / D) *
              (-β * (1 - α * q / β) * (1 - γ * q / β) * D) = -q * N := by
          calc _ = -(β⁻¹ * β) * q * (N / D * D) *
                  (((1 - α * q / β) * (1 - γ * q / β)) / ((1 - α * q / β) * (1 - γ * q / β))) := by
                ring
            _ = -q * N := by
              rw [inv_mul_cancel₀ hβ0, div_mul_cancel₀ _ hD, div_self (mul_ne_zero h1αβ h1γβ)]
              ring
        have h2 : ((1 - q / β) * (1 - α * γ * q / β)) / ((1 - γ * q / β) * (1 - α * q / β)) *
              (-β * (1 - α * q / β) * (1 - γ * q / β) * D) =
            (-β * ((1 - q / β) * (1 - α * γ * q / β))) * D := by
          calc _ = -β * ((1 - q / β) * (1 - α * γ * q / β)) * D *
                  (((1 - γ * q / β) * (1 - α * q / β)) / ((1 - γ * q / β) * (1 - α * q / β))) := by
                ring
            _ = _ := by rw [div_self (mul_ne_zero h1γβ h1αβ), mul_one]
        rw [add_mul, h1, h2]; ring
      rw [hL, hR]
      congr 2
      field_simp [hβ0]
      ring
    rw [← hval]
    refine (hasSum_nat_add_iff' 1 (f := fun n : ℕ ↦
        TauCeti.qPochhammer α q n * TauCeti.qPochhammer γ q n /
          (TauCeti.qPochhammer β q n * TauCeti.qPochhammer (α * γ * q ^ 2 / β) q n) *
          q ^ n)).mp ?_
    simpa only [Finset.sum_range_one, TauCeti.qPochhammer_zero, mul_one, div_one, pow_zero,
      add_sub_cancel_left] using (htail.mul_left q).congr_fun fun n ↦ by rw [pow_succ']; ring

/-- Three-parameter Dixit--Goswami summation identity (`tsum` form) over any complete normed
field `𝕜`. -/
theorem tsum_dixitGoswami {α β γ q : 𝕜} (hq : ‖q‖ < 1) (hβ0 : β ≠ 0)
    (hαβ : α * q ≠ β) (hγβ : γ * q ≠ β) (hβ : TauCeti.qPochhammerInf β q ≠ 0)
    (hδ : TauCeti.qPochhammerInf (α * γ * q ^ 2 / β) q ≠ 0) :
    (∑' n : ℕ,
        TauCeti.qPochhammer α q n * TauCeti.qPochhammer γ q n /
          (TauCeti.qPochhammer β q n * TauCeti.qPochhammer (α * γ * q ^ 2 / β) q n) * q ^ n) =
      (β⁻¹ * q) / ((1 - α * q / β) * (1 - γ * q / β)) *
          ((TauCeti.qPochhammerInf α q * TauCeti.qPochhammerInf γ q) /
            (TauCeti.qPochhammerInf β q * TauCeti.qPochhammerInf (α * γ * q ^ 2 / β) q)) +
        ((1 - q / β) * (1 - α * γ * q / β)) / ((1 - γ * q / β) * (1 - α * q / β)) :=
  (hasSum_dixitGoswami hq hβ0 hαβ hγβ hβ hδ).tsum_eq

/-- Setting $\gamma = 0$ in `QCalculus.tsum_dixitGoswami` recovers
`QCalculus.tsum_andrewsSubbaraoVidyasagar` over any complete normed field `𝕜`. -/
theorem tsum_dixitGoswami_zero_right {a b q : 𝕜} (hq : ‖q‖ < 1) (hb0 : b ≠ 0) (hab : a * q ≠ b)
    (hb : TauCeti.qPochhammerInf b q ≠ 0) :
    (∑' n : ℕ, TauCeti.qPochhammer a q n / TauCeti.qPochhammer b q n * q ^ n) =
      q * TauCeti.qPochhammerInf a q / (b * TauCeti.qPochhammerInf b q * (1 - a * q / b)) +
        (1 - q / b) / (1 - a * q / b) := by
  have h := tsum_dixitGoswami (α := a) (β := b) (γ := (0 : 𝕜)) hq hb0 hab
    (by simpa using hb0.symm) hb (by simp)
  simp only [TauCeti.qPochhammer_zero_left, TauCeti.qPochhammerInf_zero_left, mul_zero,
    zero_mul, zero_div, sub_zero, mul_one] at h
  rw [h]
  field_simp [hb0, hb]

end DixitGoswami

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete convergent nonzero witness for the Rogers--Fine identity over $\mathbb{R}$ at
$(\alpha, \beta, \tau, q) = (1 / 2, -1 / 4, 1 / 2, 1 / 2)$. -/
private theorem hasSum_rogersFine_witness :
    HasSum
      (fun n : ℕ ↦
        TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) n *
          TauCeti.qPochhammer ((1 / 2) * (1 / 2) * (1 / 2) / (-1 / 4)) (1 / 2) n *
          (1 - (1 / 2) * (1 / 2) * (1 / 2) ^ (2 * n)) *
          (-1 / 4) ^ n * (1 / 2) ^ n * (1 / 2) ^ (n ^ 2 - n) /
          (TauCeti.qPochhammer (-1 / 4) (1 / 2) n * TauCeti.qPochhammer (1 / 2) (1 / 2) (n + 1)))
      (∑' n : ℕ,
        TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) n /
          TauCeti.qPochhammer (-1 / 4) (1 / 2) n * (1 / 2) ^ n) ∧
      (∑' n : ℕ,
        TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) n /
          TauCeti.qPochhammer (-1 / 4) (1 / 2) n * (1 / 2) ^ n) ≠ 0 := by
  have hq : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have hβ : ∀ k : ℕ, (-1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k ≠ 1 := fun k ↦ by
    have hp : 0 ≤ (1 / 2 : ℝ) ^ k := pow_nonneg (by norm_num) k
    linarith
  have hsum := hasSum_rogersFine (1 / 2 : ℝ) hq hq (by norm_num) hβ
  have hs := summable_rogersFine_rhs (1 / 2 : ℝ) hq hq hβ
  have hnonneg : ∀ n : ℕ, 0 ≤ TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) n /
      TauCeti.qPochhammer (-1 / 4) (1 / 2) n * (1 / 2 : ℝ) ^ n := fun n ↦ by
    have h1 := TauCeti.qPochhammer_pos (a := (1 / 2 : ℝ)) (q := (1 / 2 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) n
    have h2 := TauCeti.qPochhammer_pos (a := (-1 / 4 : ℝ)) (q := (1 / 2 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) n
    positivity
  have hpos : 0 < ∑' n : ℕ, TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) n /
      TauCeti.qPochhammer (-1 / 4) (1 / 2) n * (1 / 2 : ℝ) ^ n := by
    have hge := hs.le_tsum 0 (fun n _ ↦ hnonneg n)
    simp only [TauCeti.qPochhammer_zero, div_one, pow_zero, mul_one] at hge
    linarith
  exact ⟨hsum, hpos.ne'⟩

/-- Sharpness boundary divergence witness at $\tau = 1$ for the Rogers--Fine right-hand side over
$\mathbb{R}$: at $(\alpha, \beta, \tau, q) = (0, -1 / 2, 1, 1 / 2)$, the series is not summable
since its terms converge to $(-1 / 2; 1 / 2)_\infty^{-1} \ne 0$. -/
theorem not_summable_rogersFine_rhs_at_one :
    ¬ Summable fun n : ℕ ↦
      TauCeti.qPochhammer (0 : ℝ) (1 / 2) n /
        TauCeti.qPochhammer (-1 / 2) (1 / 2) n * (1 : ℝ) ^ n := by
  intro hs
  have hq : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have hβ : TauCeti.qPochhammerInf (-1 / 2 : ℝ) (1 / 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num)
  have hlim : Filter.Tendsto
      (fun n : ℕ ↦ TauCeti.qPochhammer (0 : ℝ) (1 / 2) n /
        TauCeti.qPochhammer (-1 / 2) (1 / 2) n * (1 : ℝ) ^ n)
      Filter.atTop (nhds (1 / TauCeti.qPochhammerInf (-1 / 2 : ℝ) (1 / 2))) := by
    simpa only [Pi.div_def, TauCeti.qPochhammer_zero_left, one_pow, mul_one] using
      (tendsto_const_nhds (x := (1 : ℝ))).div (TauCeti.tendsto_qPochhammer hq (-1 / 2 : ℝ)) hβ
  have hzero := tendsto_nhds_unique hs.tendsto_atTop_zero hlim
  exact one_div_ne_zero hβ hzero.symm

/-- Sharpness boundary pole witness at $\tau = 1$ for the Rogers--Fine left-hand side over
$\mathbb{R}$: at $\tau = 1$, every denominator factor $(\beta; q)_n (\tau; q)_{n+1}$ vanishes
identically because $(1; q)_{n+1} = 0$. -/
theorem rogersFine_lhs_denom_eq_zero_at_one (β q : ℝ) (n : ℕ) :
    TauCeti.qPochhammer β q n * TauCeti.qPochhammer (1 : ℝ) q (n + 1) = 0 := by
  rw [TauCeti.qPochhammer_one_left, mul_zero]

end Witnesses

end QCalculus
