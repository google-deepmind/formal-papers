module

public import PaperLib.MeasureTheory.OptimalTransport.FournierGuillinHaar

/-!
# Fournier–Guillin Dyadic Double-Series Estimates Across Dimensions

Elementary geometric summation lemmas and non-asymptotic bounds on the multiscale dyadic double
series arising in Fournier and Guillin's empirical $1$-Wasserstein convergence rate across all
three Euclidean dimension regimes ($d = 1$, $d = 2$, and $d > 2$):

1. **Multiscale summand** (`MeasureTheory.fournierGuillinTerm`,
   `MeasureTheory.fournierGuillinTerm_def`): the scale-$(k, m)$ balance term
   $2^k \min(2^{-q k - m}, n^{-1/2} 2^{-(q/2)k} 2^{(d/2 - 1)m})$.
2. **Dimension-by-dimension double-series bound**
   (`MeasureTheory.exists_tsum_fournierGuillinTerm_le`): uniform $O(r_{d, q}(n))$ control in
   $d = 1$ (geometric decay in $m$), $d = 2$ (logarithmic factor for $q > 2$, and log-free
   weighted geometric sum for $1 < q < 2$), and $d > 2$ (geometric growth in $m$ balanced at
   $2^{d m} \approx n 2^{-q k}$).
3. **Dyadic Haar series dominance** (`MeasureTheory.exists_tsum_fournierGuillin_dyadic_le`):
   bound on the unnormalized dyadic annulus/cell double series in terms of
   `MeasureTheory.fournierGuillinRate`.

## Main declarations

- `MeasureTheory.fournierGuillinTerm`, `MeasureTheory.fournierGuillinTerm_def`
- `MeasureTheory.exists_tsum_fournierGuillinTerm_le`
- `MeasureTheory.exists_tsum_fournierGuillin_dyadic_le`

## References

* Yichen Zhou, Yanglei Song, Serdar Yüksel, *Robustness to Model Approximation, Model Learning
  From Data, and Sample Complexity in Wasserstein Regular MDPs*, arXiv:2410.14116 (2026) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

section DyadicDoubleSum

private lemma ennreal_sum_add_tsum_nat_add (k : ℕ) (f : ℕ → ℝ≥0∞) :
    (∑ i ∈ Finset.range k, f i) + ∑' i : ℕ, f (i + k) = ∑' i : ℕ, f i :=
  Summable.sum_add_tsum_nat_add' (k := k) CompleteLattice.summable

private lemma exists_pow_le_lt_pow_succ {b x : ℝ} (hb : 1 < b) (hx : 1 ≤ x) :
    ∃ m : ℕ, b ^ m ≤ x ∧ x < b ^ (m + 1) := by
  classical
  have hex : ∃ M : ℕ, x < b ^ M :=
    ((tendsto_atTop.1 (tendsto_pow_atTop_atTop_of_one_lt hb) (x + 1)).exists.imp fun _ hM ↦
      by linarith)
  let M := Nat.find hex
  have hM_lt : x < b ^ M := Nat.find_spec hex
  have hM_pos : 1 ≤ M := by
    by_contra h0
    have hM0 : M = 0 := by omega
    rw [hM0, pow_zero] at hM_lt; linarith
  refine ⟨M - 1, not_lt.1 (Nat.find_min hex (by omega)), ?_⟩
  rwa [Nat.sub_add_cancel hM_pos]

private lemma sum_range_mul_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ j ∈ Finset.range N, (j : ℝ) * r ^ j ≤ 1 / (1 - r) ^ 2 := by
  have h1r : 0 < 1 - r := sub_pos.2 hr1
  have hid : ∀ M : ℕ,
      (1 - r) * (∑ j ∈ Finset.range M, (j : ℝ) * r ^ j) + (M : ℝ) * r ^ M =
        ∑ j ∈ Finset.range M, r ^ (j + 1) := fun M ↦ by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ← ih]
      push_cast; rw [pow_succ]; ring
  have hgeom : ∑ j ∈ Finset.range N, r ^ (j + 1) ≤ 1 / (1 - r) := by
    calc ∑ j ∈ Finset.range N, r ^ (j + 1)
        ≤ ∑ j ∈ Finset.range N, r ^ j := Finset.sum_le_sum fun j _ ↦ by
          rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hr0 j) hr1.le
      _ = (1 - r ^ N) / (1 - r) := by
          rw [geom_sum_eq hr1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
      _ ≤ 1 / (1 - r) := div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 N]) h1r.le
  have hnonneg : 0 ≤ (N : ℝ) * r ^ N := by positivity
  have hmul : (1 - r) * (∑ j ∈ Finset.range N, (j : ℝ) * r ^ j) ≤ 1 / (1 - r) := by
    linarith [hid N, hgeom, hnonneg]
  rw [le_div_iff₀ (pow_pos h1r 2)]
  have hmul2 := mul_le_mul_of_nonneg_left hmul h1r.le
  rw [mul_div_cancel₀ _ h1r.ne'] at hmul2
  nlinarith

private lemma tsum_ofReal_mul_pow {c r : ℝ} (hc : 0 ≤ c) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' j : ℕ, ENNReal.ofReal (c * r ^ j)) = ENNReal.ofReal (c / (1 - r)) := by
  have h1r : 0 < 1 - r := sub_pos.2 hr1
  have hrew : (fun j : ℕ ↦ ENNReal.ofReal (c * r ^ j)) =
      fun j ↦ ENNReal.ofReal c * (ENNReal.ofReal r) ^ j := by
    ext j; rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_pow hr0]
  rw [hrew, ENNReal.tsum_mul_left, ENNReal.tsum_geometric, div_eq_mul_inv,
    ENNReal.ofReal_mul hc, ENNReal.ofReal_inv_of_pos h1r,
    ENNReal.ofReal_sub 1 hr0, ENNReal.ofReal_one]

private lemma sum_range_pow_le_of_lt_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, r ^ k ≤ 1 / (1 - r) := by
  rw [geom_sum_eq hr1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 N]) (sub_pos.2 hr1).le

private lemma sum_range_pow_le_of_one_lt {r : ℝ} (hr1 : 1 < r) (N : ℕ) :
    ∑ k ∈ Finset.range N, r ^ k ≤ r ^ N / (r - 1) := by
  rw [geom_sum_eq hr1.ne']
  exact div_le_div_of_nonneg_right (by linarith) (sub_pos.2 hr1).le

/-- Normalized multiscale summand
`2^k * min (2^{-q k - m}, n^{-1/2} * 2^{-(q/2) k} * 2^{(d/2 - 1) m})` at annulus index `k`,
resolution `m`, and sample size `n`. -/
def fournierGuillinTerm (d : ℕ) (q : ℝ) (n k m : ℕ) : ℝ :=
  (2 : ℝ) ^ k *
    min ((2 : ℝ) ^ (-(q * k)) * (2 : ℝ) ^ (-(m : ℝ)))
        ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (-(q / 2 * k)) *
          (2 : ℝ) ^ (((d : ℝ) / 2 - 1) * (m : ℝ)))

/-- Definitional equation for `MeasureTheory.fournierGuillinTerm`. -/
theorem fournierGuillinTerm_def (d : ℕ) (q : ℝ) (n k m : ℕ) :
    fournierGuillinTerm d q n k m =
      (2 : ℝ) ^ k *
        min ((2 : ℝ) ^ (-(q * k)) * (2 : ℝ) ^ (-(m : ℝ)))
            ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (-(q / 2 * k)) *
              (2 : ℝ) ^ (((d : ℝ) / 2 - 1) * (m : ℝ))) := by
  rw [fournierGuillinTerm]

private lemma fgTerm_k0_data {q : ℝ} (hq0 : 0 < q) {n : ℕ} (hn : 1 ≤ n) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ (n : ℝ) < (2 : ℝ) ^ (q * k₀) ∧
      (∀ k < k₀, 1 ≤ (n : ℝ) * (2 : ℝ) ^ (-(q * k))) ∧
      ∀ {α : ℝ}, 0 < α → (2 : ℝ) ^ (α * k₀) ≤ (2 : ℝ) ^ α * (n : ℝ) ^ (α / q) := by
  have h2q_gt : (1 : ℝ) < (2 : ℝ) ^ q := Real.one_lt_rpow (by norm_num) hq0
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  obtain ⟨k₁, hk₁_le, hk₁_lt⟩ := exists_pow_le_lt_pow_succ h2q_gt hn1
  have hk₁_le' : (2 : ℝ) ^ (q * (k₁ : ℝ)) ≤ (n : ℝ) := by
    simpa only [← Real.rpow_natCast ((2 : ℝ) ^ q), ← Real.rpow_mul zero_le_two] using hk₁_le
  refine ⟨k₁ + 1, Nat.succ_pos _, ?_, ?_, ?_⟩
  · simpa only [← Real.rpow_natCast ((2 : ℝ) ^ q), ← Real.rpow_mul zero_le_two] using hk₁_lt
  · intro k hk
    have hk_le : (k : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast Nat.le_of_lt_succ hk
    have hle1 : (2 : ℝ) ^ (q * k) ≤ (n : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le one_le_two
        (mul_le_mul_of_nonneg_left hk_le hq0.le)).trans hk₁_le'
    rw [Real.rpow_neg zero_le_two, ← div_eq_mul_inv, one_le_div (by positivity)]
    exact hle1
  · intro α hα
    have hstep : (2 : ℝ) ^ (q * ((k₁ + 1 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ q * (n : ℝ) := by
      have hcast : ((k₁ + 1 : ℕ) : ℝ) = (k₁ : ℝ) + 1 := by push_cast; ring
      rw [hcast, mul_add, mul_one, Real.rpow_add two_pos, mul_comm]
      exact mul_le_mul_of_nonneg_left hk₁_le' (by positivity)
    have hpow := Real.rpow_le_rpow (by positivity) hstep (div_nonneg hα.le hq0.le)
    rw [← Real.rpow_mul zero_le_two, Real.mul_rpow (by positivity) (Nat.cast_nonneg n),
      ← Real.rpow_mul zero_le_two] at hpow
    have he1 : q * ((k₁ + 1 : ℕ) : ℝ) * (α / q) = α * ((k₁ + 1 : ℕ) : ℝ) := by field_simp
    have he2 : q * (α / q) = α := by field_simp
    rwa [he1, he2] at hpow

private lemma fgTerm_tail_k {d : ℕ} {q : ℝ} (hq1 : 1 < q) {n : ℕ} (hn : 1 ≤ n)
    {k₀ : ℕ} (hk₀ : (n : ℝ) < (2 : ℝ) ^ (q * k₀)) :
    (∑' j : ℕ, ∑' m : ℕ, ENNReal.ofReal (fournierGuillinTerm d q n (j + k₀) m)) ≤
      ENNReal.ofReal ((2 / (1 - (2 : ℝ) ^ (1 - q))) * (n : ℝ) ^ (-((q - 1) / q))) := by
  have hq0 : 0 < q := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  have hinner : ∀ k : ℕ, (∑' m : ℕ, ENNReal.ofReal (fournierGuillinTerm d q n k m)) ≤
      ENNReal.ofReal (2 * (2 : ℝ) ^ ((1 - q) * k)) := fun k ↦ by
    calc ∑' m : ℕ, ENNReal.ofReal (fournierGuillinTerm d q n k m)
        ≤ ∑' m : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((1 - q) * k) * ((2 : ℝ)⁻¹ ^ m)) := by
          refine tsum_le_tsum fun m ↦ ENNReal.ofReal_le_ofReal ?_
          rw [fournierGuillinTerm_def]
          refine (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans_eq ?_
          have hkm : (2 : ℝ) ^ k * (2 : ℝ) ^ (-(q * k)) = (2 : ℝ) ^ ((1 - q) * k) := by
            rw [← Real.rpow_natCast, ← Real.rpow_add two_pos]; congr 1; ring
          have hm : (2 : ℝ) ^ (-(m : ℝ)) = ((2 : ℝ)⁻¹ ^ m) := by
            rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, inv_pow]
          rw [← mul_assoc, hkm, hm]
      _ = ENNReal.ofReal ((2 : ℝ) ^ ((1 - q) * k) / (1 - (2 : ℝ)⁻¹)) :=
          tsum_ofReal_mul_pow (by positivity) (by norm_num) (by norm_num)
      _ = ENNReal.ofReal (2 * (2 : ℝ) ^ ((1 - q) * k)) := by congr 1; ring
  have hr1 : (2 : ℝ) ^ (1 - q) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hsum_j :
      (∑' j : ℕ, ENNReal.ofReal (2 * (2 : ℝ) ^ ((1 - q) * ((j + k₀ : ℕ) : ℝ)))) =
        ENNReal.ofReal (2 * (2 : ℝ) ^ ((1 - q) * k₀) / (1 - (2 : ℝ) ^ (1 - q))) := by
    have hrew : (fun j : ℕ ↦ ENNReal.ofReal (2 * (2 : ℝ) ^ ((1 - q) * ((j + k₀ : ℕ) : ℝ)))) =
        fun j ↦ ENNReal.ofReal ((2 * (2 : ℝ) ^ ((1 - q) * k₀)) * ((2 : ℝ) ^ (1 - q)) ^ j) := by
      ext j; congr 1
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 - q)), ← Real.rpow_mul zero_le_two, mul_assoc,
        ← Real.rpow_add two_pos]
      congr 2; push_cast; ring
    rw [hrew]; exact tsum_ofReal_mul_pow (by positivity) (by positivity) hr1
  calc ∑' j : ℕ, ∑' m : ℕ, ENNReal.ofReal (fournierGuillinTerm d q n (j + k₀) m)
      ≤ ∑' j : ℕ, ENNReal.ofReal (2 * (2 : ℝ) ^ ((1 - q) * ((j + k₀ : ℕ) : ℝ))) :=
        tsum_le_tsum fun j ↦ hinner (j + k₀)
    _ = ENNReal.ofReal (2 * (2 : ℝ) ^ ((1 - q) * k₀) / (1 - (2 : ℝ) ^ (1 - q))) := hsum_j
    _ ≤ ENNReal.ofReal ((2 / (1 - (2 : ℝ) ^ (1 - q))) * (n : ℝ) ^ (-((q - 1) / q))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hpow_le : (2 : ℝ) ^ ((1 - q) * k₀) ≤ (n : ℝ) ^ (-((q - 1) / q)) := by
          have h1 : ((2 : ℝ) ^ (q * k₀)) ^ (-((q - 1) / q)) ≤ (n : ℝ) ^ (-((q - 1) / q)) :=
            Real.rpow_le_rpow_of_nonpos hn_pos hk₀.le
              (by have : 0 < (q - 1) / q := div_pos (by linarith) hq0; linarith)
          refine le_trans (le_of_eq ?_) h1
          rw [← Real.rpow_mul zero_le_two]; congr 1; field_simp; ring
        have hden : 0 < 1 - (2 : ℝ) ^ (1 - q) := sub_pos.2 hr1
        rw [mul_div_right_comm]
        exact mul_le_mul_of_nonneg_left hpow_le (div_nonneg zero_le_two hden.le)

private lemma fgTerm_tail_m {d : ℕ} {q : ℝ} (n k m₀ : ℕ) :
    (∑' j : ℕ, ENNReal.ofReal (fournierGuillinTerm d q n k (j + (m₀ + 1)))) ≤
      ENNReal.ofReal (2 * (2 : ℝ) ^ k * (2 : ℝ) ^ (-(q * k)) *
        (2 : ℝ) ^ (-((m₀ + 1 : ℕ) : ℝ))) := by
  calc ∑' j : ℕ, ENNReal.ofReal (fournierGuillinTerm d q n k (j + (m₀ + 1)))
      ≤ ∑' j : ℕ, ENNReal.ofReal
          (((2 : ℝ) ^ k * (2 : ℝ) ^ (-(q * k)) * (2 : ℝ) ^ (-((m₀ + 1 : ℕ) : ℝ))) *
            ((2 : ℝ)⁻¹ ^ j)) := by
        refine tsum_le_tsum fun j ↦ ENNReal.ofReal_le_ofReal ?_
        rw [fournierGuillinTerm_def]
        refine (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans_eq ?_
        have hjm : (2 : ℝ) ^ (-((j + (m₀ + 1) : ℕ) : ℝ)) =
            (2 : ℝ) ^ (-((m₀ + 1 : ℕ) : ℝ)) * ((2 : ℝ)⁻¹ ^ j) := by
          rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg zero_le_two, ← Real.rpow_add two_pos]
          congr 1; push_cast; ring
        rw [hjm]; ring
    _ = ENNReal.ofReal (((2 : ℝ) ^ k * (2 : ℝ) ^ (-(q * k)) *
          (2 : ℝ) ^ (-((m₀ + 1 : ℕ) : ℝ))) / (1 - (2 : ℝ)⁻¹)) :=
        tsum_ofReal_mul_pow (by positivity) (by norm_num) (by norm_num)
    _ = ENNReal.ofReal (2 * (2 : ℝ) ^ k * (2 : ℝ) ^ (-(q * k)) *
          (2 : ℝ) ^ (-((m₀ + 1 : ℕ) : ℝ))) := by congr 1; ring

private lemma fgTerm_double_of_head_le {d : ℕ} {q : ℝ} (hq1 : 1 < q)
    {S_fn : ℕ → ℝ} (hS_nonneg : ∀ n, 1 ≤ n → 0 ≤ S_fn n)
    (C_head : ℝ) (hC_head : 0 ≤ C_head) {α : ℝ} (hα_ne : α ≠ 0)
    (hhead_pt : ∀ (n : ℕ), 1 ≤ n → ∀ (k₀ : ℕ),
      (∀ k < k₀, 1 ≤ (n : ℝ) * (2 : ℝ) ^ (-(q * k))) →
      ∀ k < k₀, (∑' m : ℕ, ENNReal.ofReal (fournierGuillinTerm d q n k m)) ≤
        ENNReal.ofReal (C_head * S_fn n * (2 : ℝ) ^ (α * k)))
    (hrate_lt : ∀ (n : ℕ), 1 ≤ n → α < 0 → S_fn n ≤ fournierGuillinRate d q n)
    (hrate_gt : ∀ (n : ℕ), 1 ≤ n → 0 < α →
      S_fn n * (n : ℝ) ^ (α / q) ≤ fournierGuillinRate d q n) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (n : ℕ), 1 ≤ n →
      (∑' k : ℕ, ∑' m : ℕ, ENNReal.ofReal (fournierGuillinTerm d q n k m)) ≤
        ENNReal.ofReal (C₀ * fournierGuillinRate d q n) := by
  have hq0 : 0 < q := by linarith
  let Ctail : ℝ := 2 / (1 - (2 : ℝ) ^ (1 - q))
  have hCtail_pos : 0 < Ctail :=
    div_pos two_pos (sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)))
  have htail_le : ∀ n : ℕ, (n : ℝ) ^ (-((q - 1) / q)) ≤ fournierGuillinRate d q n := fun n ↦ by
    rw [fournierGuillinRate_def]
    split_ifs <;> linarith [show 0 ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) by positivity,
      show 0 ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (1 + (n : ℝ)) from
        mul_nonneg (by positivity) (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])),
      show 0 ≤ (n : ℝ) ^ (-(1 / (d : ℝ))) by positivity]
  let r : ℝ := (2 : ℝ) ^ α
  rcases lt_or_gt_of_ne hα_ne with hα_neg | hα_pos
  · have hr_lt1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hα_neg
    let C1 := C_head * (1 / (1 - r))
    refine ⟨C1 + Ctail + 1, by positivity, fun n hn ↦ ?_⟩
    have hSn := hS_nonneg n hn
    obtain ⟨k₀, _, hk₀_lt, hk_below, _⟩ := fgTerm_k0_data hq0 hn
    rw [← ennreal_sum_add_tsum_nat_add k₀]
    have hhead : (∑ k ∈ Finset.range k₀, ∑' m : ℕ,
          ENNReal.ofReal (fournierGuillinTerm d q n k m)) ≤
        ENNReal.ofReal (C1 * S_fn n) := by
      calc ∑ k ∈ Finset.range k₀, ∑' m : ℕ, ENNReal.ofReal (fournierGuillinTerm d q n k m)
          ≤ ∑ k ∈ Finset.range k₀, ENNReal.ofReal (C_head * S_fn n * r ^ k) :=
            Finset.sum_le_sum fun k hk ↦
              (hhead_pt n hn k₀ hk_below k (Finset.mem_range.1 hk)).trans_eq
                (by congr 2; rw [← Real.rpow_natCast r, ← Real.rpow_mul zero_le_two])
        _ = ENNReal.ofReal (C_head * S_fn n * ∑ k ∈ Finset.range k₀, r ^ k) := by
            rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity), Finset.mul_sum]
        _ ≤ ENNReal.ofReal (C1 * S_fn n) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hsum := sum_range_pow_le_of_lt_one (by positivity) hr_lt1 k₀
            refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_
            dsimp only [C1]; ring
    refine (add_le_add hhead (fgTerm_tail_k hq1 hn hk₀_lt)).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := hrate_lt n hn hα_neg
    have h2 := htail_le n
    have hrate0 := fournierGuillinRate_nonneg d q n
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ C1),
      mul_le_mul_of_nonneg_left h2 hCtail_pos.le]
  · have hr_gt1 : 1 < r := Real.one_lt_rpow one_lt_two hα_pos
    let C1 := C_head * ((2 : ℝ) ^ α / (r - 1))
    refine ⟨C1 + Ctail + 1, by positivity, fun n hn ↦ ?_⟩
    have hSn := hS_nonneg n hn
    obtain ⟨k₀, _, hk₀_lt, hk_below, hpk0⟩ := fgTerm_k0_data hq0 hn
    rw [← ennreal_sum_add_tsum_nat_add k₀]
    have hhead : (∑ k ∈ Finset.range k₀, ∑' m : ℕ,
          ENNReal.ofReal (fournierGuillinTerm d q n k m)) ≤
        ENNReal.ofReal (C1 * (S_fn n * (n : ℝ) ^ (α / q))) := by
      calc ∑ k ∈ Finset.range k₀, ∑' m : ℕ, ENNReal.ofReal (fournierGuillinTerm d q n k m)
          ≤ ∑ k ∈ Finset.range k₀, ENNReal.ofReal (C_head * S_fn n * r ^ k) :=
            Finset.sum_le_sum fun k hk ↦
              (hhead_pt n hn k₀ hk_below k (Finset.mem_range.1 hk)).trans_eq
                (by congr 2; rw [← Real.rpow_natCast r, ← Real.rpow_mul zero_le_two])
        _ = ENNReal.ofReal (C_head * S_fn n * ∑ k ∈ Finset.range k₀, r ^ k) := by
            rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity), Finset.mul_sum]
        _ ≤ ENNReal.ofReal (C1 * (S_fn n * (n : ℝ) ^ (α / q))) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hsum := sum_range_pow_le_of_one_lt hr_gt1 k₀
            have hpk : r ^ k₀ ≤ (2 : ℝ) ^ α * (n : ℝ) ^ (α / q) := by
              rw [← Real.rpow_natCast r, ← Real.rpow_mul zero_le_two]; exact hpk0 hα_pos
            have hmul := mul_le_mul_of_nonneg_left
              (hsum.trans (div_le_div_of_nonneg_right hpk (sub_pos.2 hr_gt1).le))
              (by positivity : 0 ≤ C_head * S_fn n)
            exact hmul.trans_eq (by dsimp only [C1]; ring)
    refine (add_le_add hhead (fgTerm_tail_k hq1 hn hk₀_lt)).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := hrate_gt n hn hα_pos
    have h2 := htail_le n
    have hrate0 := fournierGuillinRate_nonneg d q n
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ C1),
      mul_le_mul_of_nonneg_left h2 hCtail_pos.le]

private lemma fgTerm_double_dimOne {q : ℝ} (hq1 : 1 < q) (hq2 : q ≠ 2) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (n : ℕ), 1 ≤ n →
      (∑' k : ℕ, ∑' m : ℕ, ENNReal.ofReal (fournierGuillinTerm 1 q n k m)) ≤
        ENNReal.ofReal (C₀ * fournierGuillinRate 1 q n) := by
  have hm_r : (2 : ℝ) ^ (-(1 / 2 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  refine fgTerm_double_of_head_le hq1 (S_fn := fun n ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)))
    (fun _ _ ↦ by positivity) (1 / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))) (by positivity)
    (α := 1 - q / 2) (by intro h; apply hq2; linarith) ?_ ?_ ?_
  · intro n _ _ _ k _
    calc ∑' m : ℕ, ENNReal.ofReal (fournierGuillinTerm 1 q n k m)
        ≤ ∑' m : ℕ, ENNReal.ofReal
            (((n : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ ((1 - q / 2) * k)) *
              ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ m) := by
          refine tsum_le_tsum fun m ↦ ENNReal.ofReal_le_ofReal ?_
          rw [fournierGuillinTerm_def]
          refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq ?_
          rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 2 : ℝ))), ← Real.rpow_mul zero_le_two]
          have hk' : (2 : ℝ) ^ k * (2 : ℝ) ^ (-(q / 2 * k)) = (2 : ℝ) ^ ((1 - q / 2) * k) := by
            rw [← Real.rpow_natCast, ← Real.rpow_add two_pos]; congr 1; ring
          have hm' : (((1 : ℕ) : ℝ) / 2 - 1) * (m : ℝ) = -(1 / 2 : ℝ) * (m : ℝ) := by
            push_cast; ring
          rw [hm']
          calc (2 : ℝ) ^ k * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (-(q / 2 * k)) *
                (2 : ℝ) ^ (-(1 / 2 : ℝ) * (m : ℝ)))
              = (n : ℝ) ^ (-(1 / 2 : ℝ)) * ((2 : ℝ) ^ k * (2 : ℝ) ^ (-(q / 2 * k))) *
                  (2 : ℝ) ^ (-(1 / 2 : ℝ) * (m : ℝ)) := by ring
            _ = _ := by rw [hk']
      _ = ENNReal.ofReal (((n : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ ((1 - q / 2) * k)) /
            (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))) :=
          tsum_ofReal_mul_pow (by positivity) (by positivity) hm_r
      _ = _ := by congr 1; ring
  · intro n _ _
    rw [fournierGuillinRate_of_lt_two (by omega)]
    linarith [show 0 ≤ (n : ℝ) ^ (-((q - 1) / q)) by positivity]
  · intro n hn _
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
    rw [← Real.rpow_add hn_pos, fournierGuillinRate_of_lt_two (by omega)]
    have hexp : -(1 / 2 : ℝ) + (1 - q / 2) / q = -((q - 1) / q) := by field_simp; ring
    rw [hexp]; linarith [show 0 ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) by positivity]

private lemma fgTerm_inner_dimTwo {q : ℝ} {n k : ℕ} (hn : 1 ≤ n)
    (hxk : 1 ≤ (n : ℝ) * (2 : ℝ) ^ (-(q * k))) :
    ∃ m : ℕ, (4 : ℝ) ^ m ≤ (n : ℝ) * (2 : ℝ) ^ (-(q * k)) ∧
      (∑' j : ℕ, ENNReal.ofReal (fournierGuillinTerm 2 q n k j)) ≤
        ENNReal.ofReal (((m : ℝ) + 3) * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
          (2 : ℝ) ^ ((1 - q / 2) * k)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  obtain ⟨m, hm_le, hm_lt⟩ := exists_pow_le_lt_pow_succ (b := 4) (by norm_num) hxk
  refine ⟨m, hm_le, ?_⟩
  rw [← ennreal_sum_add_tsum_nat_add (m + 1)]
  have hhead_m : (∑ j ∈ Finset.range (m + 1), ENNReal.ofReal (fournierGuillinTerm 2 q n k j)) ≤
      ENNReal.ofReal (((m : ℝ) + 1) * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
        (2 : ℝ) ^ ((1 - q / 2) * k)) := by
    have hk' : (2 : ℝ) ^ k * (2 : ℝ) ^ (-(q / 2 * k)) = (2 : ℝ) ^ ((1 - q / 2) * k) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add two_pos]; congr 1; ring
    calc ∑ j ∈ Finset.range (m + 1), ENNReal.ofReal (fournierGuillinTerm 2 q n k j)
        ≤ ∑ _j ∈ Finset.range (m + 1),
            ENNReal.ofReal ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ ((1 - q / 2) * k)) := by
          refine Finset.sum_le_sum fun j _ ↦ ENNReal.ofReal_le_ofReal ?_
          rw [fournierGuillinTerm_def]
          refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq ?_
          have h0 : (((2 : ℕ) : ℝ) / 2 - 1) * (j : ℝ) = 0 := by norm_num
          rw [h0, Real.rpow_zero, mul_one]
          calc (2 : ℝ) ^ k * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (-(q / 2 * k)))
              = (n : ℝ) ^ (-(1 / 2 : ℝ)) * ((2 : ℝ) ^ k * (2 : ℝ) ^ (-(q / 2 * k))) := by ring
            _ = _ := by rw [hk']
      _ = ENNReal.ofReal (((m : ℝ) + 1) * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
            (2 : ℝ) ^ ((1 - q / 2) * k)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1; push_cast; ring
  have hpow_le : (2 : ℝ) ^ (-((m + 1 : ℕ) : ℝ)) ≤
      (n : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (q / 2 * k) := by
    have hsq_lt : (n : ℝ) * (2 : ℝ) ^ (-(q * k)) < (2 : ℝ) ^ (2 * (m + 1)) := by
      have h4 : (2 : ℝ) ^ (2 * (m + 1)) = (4 : ℝ) ^ (m + 1) := by rw [pow_mul]; norm_num
      rwa [h4]
    have hle_neg := Real.rpow_le_rpow_of_nonpos (by positivity) hsq_lt.le
      (by norm_num : -(1 / 2 : ℝ) ≤ 0)
    refine le_trans (le_of_eq ?_) (hle_neg.trans_eq ?_)
    · rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; congr 1; push_cast; ring
    · rw [Real.mul_rpow hn_pos.le (by positivity), ← Real.rpow_mul zero_le_two]; congr 2; ring
  have htail_m : (∑' j : ℕ, ENNReal.ofReal (fournierGuillinTerm 2 q n k (j + (m + 1)))) ≤
      ENNReal.ofReal (2 * (n : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ ((1 - q / 2) * k)) := by
    refine (fgTerm_tail_m n k m).trans (ENNReal.ofReal_le_ofReal ?_)
    have hmul := mul_le_mul_of_nonneg_left hpow_le
      (by positivity : 0 ≤ 2 * (2 : ℝ) ^ k * (2 : ℝ) ^ (-(q * k)))
    refine hmul.trans_eq ?_
    have hk' : (2 : ℝ) ^ k * (2 : ℝ) ^ (-(q * k)) * (2 : ℝ) ^ (q / 2 * k) =
        (2 : ℝ) ^ ((1 - q / 2) * k) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]; congr 1; ring
    calc 2 * (2 : ℝ) ^ k * (2 : ℝ) ^ (-(q * k)) *
          ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (q / 2 * k))
        = 2 * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
            ((2 : ℝ) ^ k * (2 : ℝ) ^ (-(q * k)) * (2 : ℝ) ^ (q / 2 * k)) := by ring
      _ = _ := by rw [hk']
  refine (add_le_add hhead_m htail_m).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

private lemma fgTerm_double_dimTwo {q : ℝ} (hq1 : 1 < q) (hq2 : q ≠ 2) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (n : ℕ), 1 ≤ n →
      (∑' k : ℕ, ∑' m : ℕ, ENNReal.ofReal (fournierGuillinTerm 2 q n k m)) ≤
        ENNReal.ofReal (C₀ * fournierGuillinRate 2 q n) := by
  have hq0 : 0 < q := by linarith
  let Ctail : ℝ := 2 / (1 - (2 : ℝ) ^ (1 - q))
  have hCtail_pos : 0 < Ctail :=
    div_pos two_pos (sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)))
  rcases lt_or_gt_of_ne hq2 with hq_lt2 | hq_gt2
  · let α : ℝ := 1 - q / 2
    let s : ℝ := (2 : ℝ) ^ (-α)
    have hs_lt1 : s < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by dsimp [α]; linarith)
    let C2 := (q + 3) * (2 : ℝ) ^ α * (1 / (1 - s) ^ 2)
    refine ⟨C2 + Ctail, by positivity, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
    obtain ⟨k₀, _, hk₀_lt, hk_below, hpk0⟩ := fgTerm_k0_data hq0 hn
    rw [← ennreal_sum_add_tsum_nat_add k₀]
    have hhead : (∑ k ∈ Finset.range k₀, ∑' m : ℕ,
          ENNReal.ofReal (fournierGuillinTerm 2 q n k m)) ≤
        ENNReal.ofReal (C2 * (n : ℝ) ^ (-((q - 1) / q))) := by
      have hk_le : ∀ k ∈ Finset.range k₀,
          (∑' m : ℕ, ENNReal.ofReal (fournierGuillinTerm 2 q n k m)) ≤
            ENNReal.ofReal ((q + 3) * (n : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (α * k₀) *
              (((k₀ - k : ℕ) : ℝ) * s ^ (k₀ - k))) := fun k hk ↦ by
        have hk_lt : k < k₀ := Finset.mem_range.1 hk
        obtain ⟨m, hm_le, hm_bound⟩ := fgTerm_inner_dimTwo hn (hk_below k hk_lt)
        refine hm_bound.trans (ENNReal.ofReal_le_ofReal ?_)
        have hm_le_diff : (m : ℝ) ≤ (q / 2) * ((k₀ - k : ℕ) : ℝ) := by
          have h4m : (2 : ℝ) ^ ((2 : ℝ) * m) < (2 : ℝ) ^ (q * ((k₀ - k : ℕ) : ℝ)) := by
            have h4eq : (2 : ℝ) ^ ((2 : ℝ) * m) = (4 : ℝ) ^ m := by
              rw [Real.rpow_mul zero_le_two, Real.rpow_natCast]; norm_num
            have hdiff : (2 : ℝ) ^ (q * ((k₀ - k : ℕ) : ℝ)) =
                (2 : ℝ) ^ (q * k₀) * (2 : ℝ) ^ (-(q * k)) := by
              rw [← Real.rpow_add two_pos, Nat.cast_sub hk_lt.le]; congr 1; ring
            rw [h4eq, hdiff]
            exact hm_le.trans_lt (mul_lt_mul_of_pos_right hk₀_lt (by positivity))
          linarith [(Real.rpow_lt_rpow_left_iff one_lt_two).1 h4m]
        have hkdiff1 : (1 : ℝ) ≤ ((k₀ - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k₀ - k)
        have hm3 : (m : ℝ) + 3 ≤ (q + 3) * ((k₀ - k : ℕ) : ℝ) := by nlinarith
        have hpow_eq : (2 : ℝ) ^ (α * k) = (2 : ℝ) ^ (α * k₀) * s ^ (k₀ - k) := by
          rw [← Real.rpow_natCast s, ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos,
            Nat.cast_sub hk_lt.le]
          congr 1; ring
        rw [show (1 - q / 2 : ℝ) = α from rfl, hpow_eq]
        linarith [mul_le_mul_of_nonneg_right hm3
          (by positivity : 0 ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) * ((2 : ℝ) ^ (α * k₀) * s ^ (k₀ - k)))]
      calc ∑ k ∈ Finset.range k₀, ∑' m : ℕ, ENNReal.ofReal (fournierGuillinTerm 2 q n k m)
          ≤ ∑ k ∈ Finset.range k₀, ENNReal.ofReal ((q + 3) * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
              (2 : ℝ) ^ (α * k₀) * (((k₀ - k : ℕ) : ℝ) * s ^ (k₀ - k))) :=
            Finset.sum_le_sum hk_le
        _ = ENNReal.ofReal ((q + 3) * (n : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (α * k₀) *
              ∑ k ∈ Finset.range k₀, (((k₀ - k : ℕ) : ℝ) * s ^ (k₀ - k))) := by
            rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity), Finset.mul_sum]
        _ ≤ ENNReal.ofReal (C2 * (n : ℝ) ^ (-((q - 1) / q))) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hsum_s : ∑ k ∈ Finset.range k₀, (((k₀ - k : ℕ) : ℝ) * s ^ (k₀ - k)) ≤
                1 / (1 - s) ^ 2 := by
              have hmap : ∑ k ∈ Finset.range k₀, (((k₀ - k : ℕ) : ℝ) * s ^ (k₀ - k)) =
                  ∑ j ∈ (Finset.range k₀).image (fun k ↦ k₀ - k), (j : ℝ) * s ^ j := by
                rw [Finset.sum_image]; intro a ha b hb hab
                have ha' : a < k₀ := Finset.mem_range.1 (Finset.mem_coe.1 ha)
                have hb' : b < k₀ := Finset.mem_range.1 (Finset.mem_coe.1 hb)
                have hdiff : k₀ - a = k₀ - b := hab
                omega
              have hsub : ∑ j ∈ (Finset.range k₀).image (fun k ↦ k₀ - k), (j : ℝ) * s ^ j ≤
                  ∑ j ∈ Finset.range (k₀ + 1), (j : ℝ) * s ^ j := by
                refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
                intro j hj; obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hj
                exact Finset.mem_range.2 (by have := Finset.mem_range.1 hk; omega)
              exact (hmap ▸ hsub).trans (sum_range_mul_pow_le (by positivity) hs_lt1 (k₀ + 1))
            have hpk := hpk0 (α := α) (by dsimp [α]; linarith)
            have hexp : (n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (α / q) =
                (n : ℝ) ^ (-((q - 1) / q)) := by
              rw [← Real.rpow_add hn_pos]; dsimp [α]; congr 1; field_simp; ring
            calc (q + 3) * (n : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (α * k₀) *
                  ∑ k ∈ Finset.range k₀, (((k₀ - k : ℕ) : ℝ) * s ^ (k₀ - k))
                ≤ (q + 3) * (n : ℝ) ^ (-(1 / 2 : ℝ)) * ((2 : ℝ) ^ α * (n : ℝ) ^ (α / q)) *
                    (1 / (1 - s) ^ 2) := by
                  refine mul_le_mul (mul_le_mul_of_nonneg_left hpk (by positivity)) hsum_s
                    (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
              _ = C2 * (n : ℝ) ^ (-((q - 1) / q)) := by dsimp only [C2]; rw [← hexp]; ring
    refine (add_le_add hhead (fgTerm_tail_k hq1 hn hk₀_lt)).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_; rw [fournierGuillinRate_two]
    have h0 : 0 ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (1 + (n : ℝ)) :=
      mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
    have h0' : 0 ≤ (n : ℝ) ^ (-((q - 1) / q)) := by positivity
    nlinarith [mul_nonneg (by positivity : 0 ≤ C2) h0, mul_nonneg hCtail_pos.le h0]
  · have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    let K_log : ℝ := 1 / (2 * Real.log 2) + 3 / Real.log 2
    have hK_log_pos : 0 < K_log := by positivity
    refine fgTerm_double_of_head_le hq1
      (S_fn := fun n ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (1 + (n : ℝ)))
      (fun n _ ↦ mul_nonneg (by positivity)
        (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])))
      K_log hK_log_pos.le (α := 1 - q / 2) (by linarith) ?_ ?_ ?_
    · intro n hn k₀ hk_below k hk
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      obtain ⟨m, hm_le, hm_bound⟩ := fgTerm_inner_dimTwo hn (hk_below k hk)
      refine hm_bound.trans (ENNReal.ofReal_le_ofReal ?_)
      have hm_log : (m : ℝ) ≤ Real.log (1 + (n : ℝ)) / (2 * Real.log 2) := by
        have h4_le_n : (4 : ℝ) ^ m ≤ (n : ℝ) := hm_le.trans
          (mul_le_of_le_one_right hn_pos.le (Real.rpow_le_one_of_one_le_of_nonpos one_le_two
            (by linarith [mul_nonneg hq0.le (Nat.cast_nonneg (α := ℝ) k)])))
        have h2_2m : (2 : ℝ) ^ ((2 : ℝ) * m) ≤ 1 + (n : ℝ) := by
          calc (2 : ℝ) ^ ((2 : ℝ) * m) = (4 : ℝ) ^ m := by
                rw [Real.rpow_mul zero_le_two, Real.rpow_natCast]; norm_num
            _ ≤ (n : ℝ) := h4_le_n
            _ ≤ 1 + (n : ℝ) := by linarith
        have hlog2 : (2 : ℝ) * m * Real.log 2 ≤ Real.log (1 + (n : ℝ)) := by
          have h := Real.log_le_log (by positivity) h2_2m; rwa [Real.log_rpow two_pos] at h
        rw [le_div_iff₀ (by positivity)]; linarith
      have hlog1 : Real.log 2 ≤ Real.log (1 + (n : ℝ)) := Real.log_le_log two_pos (by linarith)
      have hm3 : (m : ℝ) + 3 ≤ K_log * Real.log (1 + (n : ℝ)) := by
        have h3 : 3 ≤ (3 / Real.log 2) * Real.log (1 + (n : ℝ)) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]; linarith
        dsimp only [K_log]; have : Real.log (1 + (n : ℝ)) / (2 * Real.log 2) =
            (1 / (2 * Real.log 2)) * Real.log (1 + (n : ℝ)) := by ring
        linarith
      linarith [mul_le_mul_of_nonneg_right hm3
        (by positivity : 0 ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ ((1 - q / 2) * k))]
    · intro n _ _
      rw [fournierGuillinRate_two]
      linarith [show 0 ≤ (n : ℝ) ^ (-((q - 1) / q)) by positivity]
    · intro _ _ hα_pos; linarith

private lemma fgTerm_inner_dimGtTwo {d : ℕ} (hd : 2 < d) {q : ℝ} {n k : ℕ} (hn : 1 ≤ n)
    (hxk : 1 ≤ (n : ℝ) * (2 : ℝ) ^ (-(q * k))) :
    (∑' m : ℕ, ENNReal.ofReal (fournierGuillinTerm d q n k m)) ≤
      ENNReal.ofReal ((((2 : ℝ) ^ ((d : ℝ) / 2 - 1) / ((2 : ℝ) ^ ((d : ℝ) / 2 - 1) - 1)) + 2) *
        (n : ℝ) ^ (-(1 / (d : ℝ))) * (2 : ℝ) ^ ((1 - q * (1 - 1 / (d : ℝ))) * k)) := by
  have hd_real : (2 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have h2d_gt : (1 : ℝ) < (2 : ℝ) ^ (d : ℕ) :=
    (by norm_num : (1 : ℝ) < 2 ^ 1).trans_le (pow_le_pow_right₀ one_le_two (by omega))
  let r₁ : ℝ := (2 : ℝ) ^ (((d : ℝ) / 2) - 1)
  have hr₁_gt1 : 1 < r₁ := Real.one_lt_rpow one_lt_two (by linarith)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  obtain ⟨m₀, hm₀_le, hm₀_lt⟩ := exists_pow_le_lt_pow_succ h2d_gt hxk
  have hpow_nat : ∀ m : ℕ, ((2 : ℝ) ^ d) ^ m = (2 : ℝ) ^ ((d : ℝ) * (m : ℝ)) := fun m ↦ by
    rw [← pow_mul, ← Real.rpow_natCast]; congr 1; push_cast; ring
  rw [← ennreal_sum_add_tsum_nat_add (m₀ + 1)]
  have hhead_m : (∑ m ∈ Finset.range (m₀ + 1), ENNReal.ofReal (fournierGuillinTerm d q n k m)) ≤
      ENNReal.ofReal ((r₁ / (r₁ - 1)) * (n : ℝ) ^ (-(1 / (d : ℝ))) *
        (2 : ℝ) ^ ((1 - q * (1 - 1 / (d : ℝ))) * k)) := by
    have hm₀_pow : (2 : ℝ) ^ (((d : ℝ) / 2 - 1) * ((m₀ + 1 : ℕ) : ℝ)) ≤
        r₁ * ((n : ℝ) * (2 : ℝ) ^ (-(q * k))) ^ (1 / 2 - 1 / (d : ℝ)) := by
      have hstep : (2 : ℝ) ^ ((d : ℝ) * (m₀ : ℝ)) ≤ (n : ℝ) * (2 : ℝ) ^ (-(q * k)) := by
        simpa only [hpow_nat] using hm₀_le
      have hexp_nonneg : 0 ≤ 1 / 2 - 1 / (d : ℝ) := by
        rw [sub_nonneg, one_div_le_one_div (by positivity) two_pos]; linarith
      have hpow := Real.rpow_le_rpow (by positivity) hstep hexp_nonneg
      have hlhs : ((2 : ℝ) ^ ((d : ℝ) * (m₀ : ℝ))) ^ (1 / 2 - 1 / (d : ℝ)) =
          (2 : ℝ) ^ (((d : ℝ) / 2 - 1) * (m₀ : ℝ)) := by
        rw [← Real.rpow_mul zero_le_two]; congr 1; field_simp
      have hadd1 : (2 : ℝ) ^ (((d : ℝ) / 2 - 1) * ((m₀ + 1 : ℕ) : ℝ)) =
          r₁ * (2 : ℝ) ^ (((d : ℝ) / 2 - 1) * (m₀ : ℝ)) := by
        dsimp only [r₁]; rw [← Real.rpow_add two_pos]; congr 1; push_cast; ring
      rw [hadd1, ← hlhs]; exact mul_le_mul_of_nonneg_left hpow (by positivity)
    calc ∑ m ∈ Finset.range (m₀ + 1), ENNReal.ofReal (fournierGuillinTerm d q n k m)
        ≤ ∑ m ∈ Finset.range (m₀ + 1), ENNReal.ofReal
            ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ ((1 - q / 2) * k) * r₁ ^ m) := by
          refine Finset.sum_le_sum fun m _ ↦ ENNReal.ofReal_le_ofReal ?_
          rw [fournierGuillinTerm_def]
          refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq ?_
          rw [← Real.rpow_natCast r₁, ← Real.rpow_mul zero_le_two]
          have hk' : (2 : ℝ) ^ k * (2 : ℝ) ^ (-(q / 2 * k)) = (2 : ℝ) ^ ((1 - q / 2) * k) := by
            rw [← Real.rpow_natCast, ← Real.rpow_add two_pos]; congr 1; ring
          calc (2 : ℝ) ^ k * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (-(q / 2 * k)) *
                (2 : ℝ) ^ (((d : ℝ) / 2 - 1) * (m : ℝ)))
              = (n : ℝ) ^ (-(1 / 2 : ℝ)) * ((2 : ℝ) ^ k * (2 : ℝ) ^ (-(q / 2 * k))) *
                  (2 : ℝ) ^ (((d : ℝ) / 2 - 1) * (m : ℝ)) := by ring
            _ = _ := by rw [hk']
      _ = ENNReal.ofReal ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ ((1 - q / 2) * k) *
            ∑ m ∈ Finset.range (m₀ + 1), r₁ ^ m) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity), Finset.mul_sum]
      _ ≤ ENNReal.ofReal ((r₁ / (r₁ - 1)) * (n : ℝ) ^ (-(1 / (d : ℝ))) *
            (2 : ℝ) ^ ((1 - q * (1 - 1 / (d : ℝ))) * k)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hsum := sum_range_pow_le_of_one_lt hr₁_gt1 (m₀ + 1)
          have hr1_eq : r₁ ^ (m₀ + 1) =
              (2 : ℝ) ^ (((d : ℝ) / 2 - 1) * ((m₀ + 1 : ℕ) : ℝ)) := by
            rw [← Real.rpow_natCast r₁, ← Real.rpow_mul zero_le_two]
          have hprod_id :
              (n : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ ((1 - q / 2) * k) *
                ((n : ℝ) * (2 : ℝ) ^ (-(q * k))) ^ (1 / 2 - 1 / (d : ℝ)) =
              (n : ℝ) ^ (-(1 / (d : ℝ))) * (2 : ℝ) ^ ((1 - q * (1 - 1 / (d : ℝ))) * k) := by
            rw [Real.mul_rpow hn_pos.le (by positivity), ← Real.rpow_mul zero_le_two]
            have hn_c : (n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (1 / 2 - 1 / (d : ℝ)) =
                (n : ℝ) ^ (-(1 / (d : ℝ))) := by rw [← Real.rpow_add hn_pos]; congr 1; ring
            have h2_c : (2 : ℝ) ^ ((1 - q / 2) * k) *
                (2 : ℝ) ^ (-(q * k) * (1 / 2 - 1 / (d : ℝ))) =
                (2 : ℝ) ^ ((1 - q * (1 - 1 / (d : ℝ))) * k) := by
              rw [← Real.rpow_add two_pos]; congr 1; ring
            calc (n : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ ((1 - q / 2) * k) *
                  ((n : ℝ) ^ (1 / 2 - 1 / (d : ℝ)) *
                    (2 : ℝ) ^ (-(q * k) * (1 / 2 - 1 / (d : ℝ))))
                = ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (1 / 2 - 1 / (d : ℝ))) *
                    ((2 : ℝ) ^ ((1 - q / 2) * k) *
                      (2 : ℝ) ^ (-(q * k) * (1 / 2 - 1 / (d : ℝ)))) := by ring
              _ = _ := by rw [hn_c, h2_c]
          calc (n : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ ((1 - q / 2) * k) *
                ∑ m ∈ Finset.range (m₀ + 1), r₁ ^ m
              ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ ((1 - q / 2) * k) *
                  (r₁ ^ (m₀ + 1) / (r₁ - 1)) := mul_le_mul_of_nonneg_left hsum (by positivity)
            _ ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ ((1 - q / 2) * k) *
                  ((r₁ * ((n : ℝ) * (2 : ℝ) ^ (-(q * k))) ^ (1 / 2 - 1 / (d : ℝ))) /
                    (r₁ - 1)) := mul_le_mul_of_nonneg_left
                  (div_le_div_of_nonneg_right (hr1_eq ▸ hm₀_pow) (sub_pos.2 hr₁_gt1).le)
                  (by positivity)
            _ = (r₁ / (r₁ - 1)) * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ ((1 - q / 2) * k) *
                  ((n : ℝ) * (2 : ℝ) ^ (-(q * k))) ^ (1 / 2 - 1 / (d : ℝ))) := by ring
            _ = _ := by rw [hprod_id]; ring
  have hm₀_inv : (2 : ℝ) ^ (-((m₀ + 1 : ℕ) : ℝ)) ≤
      ((n : ℝ) * (2 : ℝ) ^ (-(q * k))) ^ (-(1 / (d : ℝ))) := by
    have hlt : (n : ℝ) * (2 : ℝ) ^ (-(q * k)) < (2 : ℝ) ^ ((d : ℝ) * ((m₀ + 1 : ℕ) : ℝ)) := by
      simpa only [hpow_nat] using hm₀_lt
    have hexp_nonpos : -(1 / (d : ℝ)) ≤ 0 := by
      have hd0 : (0 : ℝ) ≤ 1 / (d : ℝ) := by positivity
      linarith
    have hle' := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (n : ℝ) * (2 : ℝ) ^ (-(q * k)))
      hlt.le hexp_nonpos
    refine le_trans (le_of_eq ?_) hle'
    rw [← Real.rpow_mul zero_le_two]; congr 1; field_simp
  have htail_m : (∑' j : ℕ, ENNReal.ofReal (fournierGuillinTerm d q n k (j + (m₀ + 1)))) ≤
      ENNReal.ofReal (2 * (n : ℝ) ^ (-(1 / (d : ℝ))) *
        (2 : ℝ) ^ ((1 - q * (1 - 1 / (d : ℝ))) * k)) := by
    refine (fgTerm_tail_m n k m₀).trans (ENNReal.ofReal_le_ofReal ?_)
    have hmul := mul_le_mul_of_nonneg_left hm₀_inv
      (by positivity : 0 ≤ 2 * (2 : ℝ) ^ k * (2 : ℝ) ^ (-(q * k)))
    refine hmul.trans_eq ?_
    rw [Real.mul_rpow hn_pos.le (by positivity), ← Real.rpow_mul zero_le_two]
    have h2_c : (2 : ℝ) ^ k * (2 : ℝ) ^ (-(q * k)) * (2 : ℝ) ^ (-(q * k) * -(1 / (d : ℝ))) =
        (2 : ℝ) ^ ((1 - q * (1 - 1 / (d : ℝ))) * k) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]; congr 1; ring
    calc 2 * (2 : ℝ) ^ k * (2 : ℝ) ^ (-(q * k)) *
          ((n : ℝ) ^ (-(1 / (d : ℝ))) * (2 : ℝ) ^ (-(q * k) * -(1 / (d : ℝ))))
        = 2 * (n : ℝ) ^ (-(1 / (d : ℝ))) *
            ((2 : ℝ) ^ k * (2 : ℝ) ^ (-(q * k)) * (2 : ℝ) ^ (-(q * k) * -(1 / (d : ℝ)))) := by ring
      _ = _ := by rw [h2_c]
  refine (add_le_add hhead_m htail_m).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by dsimp only [r₁]; ring))

private lemma fgTerm_double_dimGtTwo {d : ℕ} (hd : 2 < d) {q : ℝ} (hq1 : 1 < q)
    (hqd : q ≠ (d : ℝ) / ((d : ℝ) - 1)) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (n : ℕ), 1 ≤ n →
      (∑' k : ℕ, ∑' m : ℕ, ENNReal.ofReal (fournierGuillinTerm d q n k m)) ≤
        ENNReal.ofReal (C₀ * fournierGuillinRate d q n) := by
  have hd_real : (2 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  let r₁ : ℝ := (2 : ℝ) ^ (((d : ℝ) / 2) - 1)
  have hr₁_gt1 : 1 < r₁ := Real.one_lt_rpow one_lt_two (by linarith)
  let C_m : ℝ := (r₁ / (r₁ - 1)) + 2
  have hα_ne : 1 - q * (1 - 1 / (d : ℝ)) ≠ 0 := fun h0 ↦ hqd <| (eq_div_iff hd1_pos.ne').2 <| by
    have hd_ne : (d : ℝ) ≠ 0 := by positivity
    have h1 : q * (1 - 1 / (d : ℝ)) = 1 := by linarith
    have := congrArg (· * (d : ℝ)) h1
    field_simp at this ⊢; linarith
  refine fgTerm_double_of_head_le hq1 (S_fn := fun n ↦ (n : ℝ) ^ (-(1 / (d : ℝ))))
    (fun _ _ ↦ by positivity) C_m (by positivity) hα_ne ?_ ?_ ?_
  · intro n hn _ hk_below k hk
    exact fgTerm_inner_dimGtTwo hd hn (hk_below k hk)
  · intro n _ _
    rw [fournierGuillinRate_of_two_lt hd]
    linarith [show 0 ≤ (n : ℝ) ^ (-((q - 1) / q)) by positivity]
  · intro n hn _
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
    have hd_ne : (d : ℝ) ≠ 0 := by positivity
    rw [← Real.rpow_add hn_pos, fournierGuillinRate_of_two_lt hd]
    have hexp : -(1 / (d : ℝ)) + (1 - q * (1 - 1 / (d : ℝ))) / q = -((q - 1) / q) := by
      field_simp; ring
    rw [hexp]; linarith [show 0 ≤ (n : ℝ) ^ (-(1 / (d : ℝ))) by positivity]

/-- **Dyadic double-series bound for `MeasureTheory.fournierGuillinTerm`.** Whenever `1 ≤ d` and
`(d, q)` satisfies `MeasureTheory.FournierGuillinExponentCond d q`, there exists a constant
`C₀ > 0` depending only on `(d, q)` such that the double series over `(k, m)` is bounded by
`C₀ * fournierGuillinRate d q n` for all `n ≥ 1`. -/
theorem exists_tsum_fournierGuillinTerm_le (d : ℕ) (hd : 1 ≤ d) {q : ℝ}
    (hq : FournierGuillinExponentCond d q) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (n : ℕ), 1 ≤ n →
      (∑' k : ℕ, ∑' m : ℕ, ENNReal.ofReal (fournierGuillinTerm d q n k m)) ≤
        ENNReal.ofReal (C₀ * fournierGuillinRate d q n) := by
  have hq1 : 1 < q := (fournierGuillinExponentCond_iff d q).1 hq |>.1
  rcases (show d = 1 ∨ d = 2 ∨ 2 < d by omega) with rfl | rfl | hd2
  · exact fgTerm_double_dimOne hq1
      (by simpa using (fournierGuillinExponentCond_iff 1 q).1 hq |>.2)
  · exact fgTerm_double_dimTwo hq1
      (by simpa using (fournierGuillinExponentCond_iff 2 q).1 hq |>.2)
  · refine fgTerm_double_dimGtTwo hd2 hq1 ?_
    have hcond := (fournierGuillinExponentCond_iff d q).1 hq |>.2
    split_ifs at hcond with hle <;> [omega; exact hcond]

/-- **Unnormalized dyadic double-series bound** controlling the multiscale
Haar–Kantorovich–Rubinstein upper bound in terms of `MeasureTheory.fournierGuillinRate d q n`. -/
theorem exists_tsum_fournierGuillin_dyadic_le (d : ℕ) (hd : 1 ≤ d) {q : ℝ}
    (hq : FournierGuillinExponentCond d q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 1 ≤ n →
      (∑' k : ℕ, ∑' ℓ : ℕ,
        ENNReal.ofReal
          (Real.sqrt d * (2 : ℝ) ^ k * ((2 : ℝ)⁻¹ ^ (ℓ + 1)) *
            min (2 * ((2 : ℝ) ^ q * (2 : ℝ) ^ (-(q * k))))
                (Real.sqrt ((2 : ℝ) ^ (d * (ℓ + 1))) *
                  Real.sqrt ((2 : ℝ) ^ q * (2 : ℝ) ^ (-(q * k)) / n)))) ≤
        ENNReal.ofReal (C * fournierGuillinRate d q n) := by
  have hq1 : 1 < q := (fournierGuillinExponentCond_iff d q).1 hq |>.1
  let M : ℝ := Real.sqrt d * (2 : ℝ) ^ (q + 1)
  have hM_pos : 0 < M := by positivity
  have hterm_dom : ∀ (n : ℕ), 1 ≤ n → ∀ (k ℓ : ℕ),
      Real.sqrt d * (2 : ℝ) ^ k * ((2 : ℝ)⁻¹ ^ (ℓ + 1)) *
        min (2 * ((2 : ℝ) ^ q * (2 : ℝ) ^ (-(q * k))))
            (Real.sqrt ((2 : ℝ) ^ (d * (ℓ + 1))) *
              Real.sqrt ((2 : ℝ) ^ q * (2 : ℝ) ^ (-(q * k)) / n)) ≤
      M * fournierGuillinTerm d q n k (ℓ + 1) := fun n hn k ℓ ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
    have hinv : ((2 : ℝ)⁻¹ ^ (ℓ + 1)) = (2 : ℝ) ^ (-((ℓ + 1 : ℕ) : ℝ)) := by
      rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg zero_le_two]
    have h2q_half : Real.sqrt ((2 : ℝ) ^ q) ≤ (2 : ℝ) ^ (q + 1) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul zero_le_two]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    have h2q_two : 2 * (2 : ℝ) ^ q = (2 : ℝ) ^ (q + 1) := by
      rw [Real.rpow_add two_pos, Real.rpow_one]; ring
    have hsqrt_d : Real.sqrt ((2 : ℝ) ^ (d * (ℓ + 1))) =
        (2 : ℝ) ^ ((d : ℝ) / 2 * ((ℓ + 1 : ℕ) : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
      congr 1; push_cast; ring
    have hsqrt_k : Real.sqrt ((2 : ℝ) ^ (-(q * k))) = (2 : ℝ) ^ (-(q / 2 * k)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul zero_le_two]; congr 1; ring
    have hsqrt_n : (Real.sqrt (n : ℝ))⁻¹ = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hn_pos.le]
    have hcomb : (2 : ℝ) ^ (-((ℓ + 1 : ℕ) : ℝ)) *
        (2 : ℝ) ^ ((d : ℝ) / 2 * ((ℓ + 1 : ℕ) : ℝ)) =
        (2 : ℝ) ^ (((d : ℝ) / 2 - 1) * ((ℓ + 1 : ℕ) : ℝ)) := by
      rw [← Real.rpow_add two_pos]; congr 1; ring
    have hlhs : Real.sqrt d * (2 : ℝ) ^ k * ((2 : ℝ)⁻¹ ^ (ℓ + 1)) =
        (Real.sqrt d * (2 : ℝ) ^ k) * ((2 : ℝ)⁻¹ ^ (ℓ + 1)) := by ring
    have hrhs : M * fournierGuillinTerm d q n k (ℓ + 1) =
        (Real.sqrt d * (2 : ℝ) ^ k) *
          ((2 : ℝ) ^ (q + 1) *
            min ((2 : ℝ) ^ (-(q * k)) * (2 : ℝ) ^ (-((ℓ + 1 : ℕ) : ℝ)))
              ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (-(q / 2 * k)) *
                (2 : ℝ) ^ (((d : ℝ) / 2 - 1) * ((ℓ + 1 : ℕ) : ℝ)))) := by
      dsimp only [M]; rw [fournierGuillinTerm_def]; ring
    rw [hlhs, hrhs, mul_assoc (Real.sqrt d * (2 : ℝ) ^ k),
      mul_min_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (ℓ + 1)),
      mul_min_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (q + 1))]
    refine mul_le_mul_of_nonneg_left (min_le_min ?_ ?_) (by positivity)
    · rw [hinv, ← h2q_two]; ring_nf; rfl
    · have hprod : ((2 : ℝ)⁻¹ ^ (ℓ + 1)) * (Real.sqrt ((2 : ℝ) ^ (d * (ℓ + 1))) *
          Real.sqrt ((2 : ℝ) ^ q * (2 : ℝ) ^ (-(q * k)) / n)) =
          Real.sqrt ((2 : ℝ) ^ q) * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (-(q / 2 * k)) *
            (2 : ℝ) ^ (((d : ℝ) / 2 - 1) * ((ℓ + 1 : ℕ) : ℝ))) := by
        rw [hinv, hsqrt_d, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), hsqrt_k,
          div_eq_mul_inv (Real.sqrt ((2 : ℝ) ^ q) * (2 : ℝ) ^ (-(q / 2 * k))), hsqrt_n]
        calc (2 : ℝ) ^ (-((ℓ + 1 : ℕ) : ℝ)) *
              ((2 : ℝ) ^ ((d : ℝ) / 2 * ((ℓ + 1 : ℕ) : ℝ)) *
                (Real.sqrt ((2 : ℝ) ^ q) * (2 : ℝ) ^ (-(q / 2 * k)) *
                  (n : ℝ) ^ (-(1 / 2 : ℝ))))
            = ((2 : ℝ) ^ (-((ℓ + 1 : ℕ) : ℝ)) *
                (2 : ℝ) ^ ((d : ℝ) / 2 * ((ℓ + 1 : ℕ) : ℝ))) *
                (Real.sqrt ((2 : ℝ) ^ q) * (2 : ℝ) ^ (-(q / 2 * k)) *
                  (n : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
          _ = _ := by rw [hcomb]; ring
      rw [hprod]; exact mul_le_mul_of_nonneg_right h2q_half (by positivity)
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_tsum_fournierGuillinTerm_le d hd hq
  refine ⟨M * C₀, mul_pos hM_pos hC₀_pos, fun n hn ↦ ?_⟩
  calc ∑' k : ℕ, ∑' ℓ : ℕ,
        ENNReal.ofReal
          (Real.sqrt d * (2 : ℝ) ^ k * ((2 : ℝ)⁻¹ ^ (ℓ + 1)) *
            min (2 * ((2 : ℝ) ^ q * (2 : ℝ) ^ (-(q * k))))
                (Real.sqrt ((2 : ℝ) ^ (d * (ℓ + 1))) *
                  Real.sqrt ((2 : ℝ) ^ q * (2 : ℝ) ^ (-(q * k)) / n)))
      ≤ ∑' k : ℕ, ∑' ℓ : ℕ, ENNReal.ofReal (M * fournierGuillinTerm d q n k (ℓ + 1)) :=
        tsum_le_tsum fun k ↦ tsum_le_tsum fun ℓ ↦ ENNReal.ofReal_le_ofReal (hterm_dom n hn k ℓ)
    _ ≤ ∑' k : ℕ, ∑' m : ℕ, ENNReal.ofReal (M * fournierGuillinTerm d q n k m) := by
        refine tsum_le_tsum fun k ↦ ?_
        rw [← ennreal_sum_add_tsum_nat_add 1
          (fun m ↦ ENNReal.ofReal (M * fournierGuillinTerm d q n k m))]
        exact le_add_self
    _ = ENNReal.ofReal M * ∑' k : ℕ, ∑' m : ℕ, ENNReal.ofReal (fournierGuillinTerm d q n k m) := by
        simp_rw [ENNReal.ofReal_mul hM_pos.le, ENNReal.tsum_mul_left]
    _ ≤ ENNReal.ofReal M * ENNReal.ofReal (C₀ * fournierGuillinRate d q n) := by
        gcongr; exact hC₀ n hn
    _ = ENNReal.ofReal (M * C₀ * fournierGuillinRate d q n) := by
        rw [← ENNReal.ofReal_mul hM_pos.le]; congr 1; dsimp only [M]; ring

end DyadicDoubleSum

end MeasureTheory
