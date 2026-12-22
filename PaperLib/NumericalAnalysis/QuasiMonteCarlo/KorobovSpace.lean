module

public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.FourierBasis
public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.RankOneLattice
public import Mathlib.Analysis.InnerProductSpace.Reproducing

import PaperLib.NumericalAnalysis.QuasiMonteCarlo.ShiftedLattice

/-!
# Weighted Korobov Reproducing Kernel Hilbert Spaces and Hyperbolic Cross Bounds

This module develops weighted Korobov spaces of periodic functions on `[0, 1]^d` with smoothness
parameter `α` and product weights `γ`: real Riemann zeta and partial zeta sums, Korobov product
weights and closed-form reciprocal sums, the weighted Korobov Hilbert space `KorobovSpace d α γ`
with its continuous `L^2([0, 1]^d)` embedding, continuous `1`-periodic Fourier inversion, Parseval
trigonometric-polynomial identities, and canonical `RKHS` structure for `α > 1 / 2`, together with
sharp hyperbolic cross cardinality bounds in terms of both `partialZeta ⌊L⌋₊ q` (`q ≥ 1`) and
`realZeta q` (`q > 1`).

## Main declarations

- `QMC.realZeta`, `QMC.partialZeta`, `QMC.realZeta_le_one_add_inv_sub_one`,
  `QMC.partialZeta_one_le_one_add_log`, `QMC.tendsto_partialZeta_atTop`.
- `QMC.korobovProdWeight`, `QMC.korobovProdWeight_rpow_inv_two_mul`,
  `QMC.summable_inv_korobovProdWeight`,
  `QMC.tsum_inv_korobovProdWeight_eq_prod_min`, `QMC.tsum_inv_korobovProdWeight_le_prod_zeta`,
  `QMC.tsum_inv_korobovProdWeight_eq`.
- `QMC.KorobovSpace`, `QMC.KorobovSpace.coeff`, `QMC.KorobovSpace.toL2`,
  `QMC.KorobovSpace.norm_toL2_sub_trigPolyLp_sq`, `QMC.KorobovSpace.fourierCoeffCube_eq_coeff`,
  `QMC.KorobovSpace.ofCoeff_fourierCoeffCube_apply`, `QMC.KorobovSpace.instRKHS`,
  `QMC.KorobovSpace.kerSection`, `QMC.KorobovSpace.norm_kerSection_sq`,
  `QMC.KorobovSpace.kernel_diag`, `QMC.KorobovSpace.kernel_eq_tsum`.
- `QMC.korobovHyperbolicCross`, `QMC.mem_korobovHyperbolicCross`,
  `QMC.abs_coord_le_floor_of_mem_korobovHyperbolicCross`,
  `QMC.korobovHyperbolicCross_subset_piFinset_Icc_floor`,
  `QMC.card_korobovHyperbolicCross_sub_one_le_sum_zeta`,
  `QMC.card_korobovHyperbolicCross_le_sInf_zeta`,
  `QMC.card_korobovHyperbolicCross_le_sInf_partialZeta`.

## References

* Zexin Pan, Peter Kritzer, Takashi Goda, *$L_2$-approximation using median lattice algorithms*,
  arXiv:2501.15331 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped BigOperators ENNReal InnerProductSpace ComplexConjugate Topology

namespace QMC

/-! ### 1. Real Riemann zeta function and partial zeta sums -/

private lemma realZeta_eq_tsum_rpow_neg (q : ℝ) :
    realZeta q = ∑' n : ℕ, ((n + 1 : ℝ)) ^ (-q) := by
  rw [realZeta_def]
  exact tsum_congr fun n ↦ by rw [← Real.rpow_neg (by positivity), Nat.cast_add, Nat.cast_one]

/-- Summability of `n ↦ (n + 1)^{-q}` for `1 < q`. -/
theorem summable_nat_succ_rpow_neg {q : ℝ} (hq : 1 < q) :
    Summable fun n : ℕ ↦ ((n + 1 : ℝ)) ^ (-q) := by
  simpa only [Nat.cast_add, Nat.cast_one] using
    (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by linarith : -q < -1))

/-- Strict lower bound `1 < ζ(q)` for `1 < q`. -/
theorem one_lt_realZeta {q : ℝ} (hq : 1 < q) : 1 < realZeta q := by
  have hle := (summable_nat_succ_rpow_neg hq).sum_le_tsum ({0, 1} : Finset ℕ)
    fun _ _ ↦ by positivity
  have hsum : (∑ n ∈ ({0, 1} : Finset ℕ), ((n + 1 : ℝ)) ^ (-q)) = 1 + (2 : ℝ) ^ (-q) := by norm_num
  rw [realZeta_eq_tsum_rpow_neg]; linarith [Real.rpow_pos_of_pos two_pos (-q)]

/-- Integral-comparison upper bound `ζ(q) ≤ 1 + 1 / (q - 1)` for `1 < q`. -/
theorem realZeta_le_one_add_inv_sub_one {q : ℝ} (hq : 1 < q) : realZeta q ≤ 1 + 1 / (q - 1) := by
  rw [realZeta_eq_tsum_rpow_neg]
  have hq0 : 0 < q - 1 := sub_pos.mpr hq
  let g : ℝ → ℝ := fun x ↦ -x ^ (1 - q) / (q - 1)
  have hstep : ∀ k : ℕ, ((k + 2 : ℝ)) ^ (-q) ≤ g (k + 2 : ℝ) - g (k + 1 : ℝ) := fun k ↦ by
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hcont : ContinuousOn g (Icc ((k : ℝ) + 1) ((k : ℝ) + 2)) :=
      (ContinuousOn.rpow_const continuousOn_id
        fun x (hx : x ∈ Icc _ _) ↦ Or.inl (hk1.trans_le hx.1).ne').neg.div_const _
    have hderiv : ∀ x ∈ Ioo ((k : ℝ) + 1) ((k : ℝ) + 2), HasDerivAt g (x ^ (-q)) x := fun x hx ↦
      (((Real.hasDerivAt_rpow_const (p := 1 - q) (Or.inl (hk1.trans hx.1).ne')).neg).div_const
        (q - 1)).congr_deriv (by rw [show 1 - q - 1 = -q by ring]; field_simp [hq0.ne']; ring)
    obtain ⟨c, hc, hslope⟩ :=
      exists_hasDerivAt_eq_slope g (fun x ↦ x ^ (-q)) (by linarith) hcont hderiv
    rw [show ((k : ℝ) + 2) - ((k : ℝ) + 1) = 1 by ring, div_one] at hslope
    exact (Real.rpow_le_rpow_of_nonpos (hk1.trans hc.1) hc.2.le (by linarith)).trans_eq hslope
  refine (summable_nat_succ_rpow_neg hq).tsum_le_of_sum_range_le fun M ↦ ?_
  rcases M with _ | K
  · rw [Finset.sum_range_zero]; positivity
  · rw [Finset.sum_range_succ', show (((0 : ℕ) : ℝ) + 1) ^ (-q) = 1 by simp]
    have htel : ∑ k ∈ Finset.range K, (((k + 1 : ℕ) : ℝ) + 1) ^ (-q) ≤
        ∑ k ∈ Finset.range K, (g (k + 2 : ℝ) - g (k + 1 : ℝ)) :=
      Finset.sum_le_sum fun k _ ↦ by
        simpa [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using hstep k
    have hsum_tel : ∑ k ∈ Finset.range K, (g (k + 2 : ℝ) - g (k + 1 : ℝ)) =
        g (K + 1 : ℝ) - g 1 := by
      simpa [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using
        Finset.sum_range_sub (fun k : ℕ ↦ g (k + 1 : ℝ)) K
    have hg1 : -g 1 = 1 / (q - 1) := by dsimp only [g]; rw [Real.one_rpow]; ring
    have hgK : g (K + 1 : ℝ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hq0.le
    linarith

/-- Partial zeta (generalized harmonic) sum `H_N(q) = ∑_{n = 1}^N n^{-q}`. -/
noncomputable def partialZeta (N : ℕ) (q : ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-q)

lemma partialZeta_def (N : ℕ) (q : ℝ) :
    partialZeta N q = ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-q) := rfl

private lemma partialZeta_eq_sum_range (N : ℕ) (q : ℝ) :
    partialZeta N q = ∑ k ∈ Finset.range N, ((k + 1 : ℝ)) ^ (-q) :=
  (Finset.sum_bij (fun k _ ↦ k + 1)
    (fun k hk ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩)
    (fun _ _ _ _ h ↦ by omega)
    (fun n hn ↦ ⟨n - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hn; omega),
      by have := Finset.mem_Icc.mp hn; omega⟩)
    (fun _ _ ↦ by simp [Nat.cast_add])).symm

@[simp] lemma partialZeta_zero (q : ℝ) : partialZeta 0 q = 0 := by simp [partialZeta_eq_sum_range]

@[simp] lemma partialZeta_one (q : ℝ) : partialZeta 1 q = 1 := by simp [partialZeta_eq_sum_range]

/-- For `1 ≤ N`, `1 ≤ partialZeta N q`. -/
theorem one_le_partialZeta {N : ℕ} (hN : 1 ≤ N) (q : ℝ) : 1 ≤ partialZeta N q := by
  simpa [partialZeta_def] using Finset.single_le_sum (f := fun n : ℕ ↦ (n : ℝ) ^ (-q))
    (fun _ _ ↦ by positivity) (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩)

/-- Positivity of `partialZeta N q` for `1 ≤ N`. -/
theorem partialZeta_pos {N : ℕ} (hN : 1 ≤ N) (q : ℝ) : 0 < partialZeta N q :=
  zero_lt_one.trans_le (one_le_partialZeta hN q)

/-- Monotonicity of `partialZeta N q` in `N`. -/
theorem partialZeta_mono_nat {M N : ℕ} (h : M ≤ N) (q : ℝ) : partialZeta M q ≤ partialZeta N q :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right h) fun _ _ _ ↦ by positivity

/-- Antitonicity of `partialZeta N q` in `q`. -/
theorem partialZeta_anti_q {N : ℕ} {q₁ q₂ : ℝ} (h : q₁ ≤ q₂) :
    partialZeta N q₂ ≤ partialZeta N q₁ :=
  Finset.sum_le_sum fun _ hn ↦ Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast (Finset.mem_Icc.mp hn).1) (neg_le_neg h)

/-- Upper bound `partialZeta N q ≤ realZeta q` for `1 < q`. -/
theorem partialZeta_le_realZeta {N : ℕ} {q : ℝ} (hq : 1 < q) : partialZeta N q ≤ realZeta q := by
  rw [partialZeta_eq_sum_range, realZeta_eq_tsum_rpow_neg]
  exact (summable_nat_succ_rpow_neg hq).sum_le_tsum (Finset.range N) fun _ _ ↦ by positivity

/-- Logarithmic upper bound `H_N(1) ≤ 1 + log N` for `1 ≤ N`. -/
theorem partialZeta_one_le_one_add_log {N : ℕ} (hN : 1 ≤ N) :
    partialZeta N 1 ≤ 1 + Real.log (N : ℝ) := by
  refine Nat.le_induction (by simp) (fun m hm ih ↦ ?_) N hN
  rw [partialZeta_eq_sum_range, Finset.sum_range_succ, ← partialZeta_eq_sum_range]
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hm1 hm0)
  rw [inv_div, Real.log_div hm1.ne' hm0.ne', show 1 - (m : ℝ) / ((m : ℝ) + 1) =
    ((m : ℝ) + 1) ^ (-1 : ℝ) by rw [Real.rpow_neg_one]; field_simp [hm1.ne']; ring] at hlog
  push_cast; linarith

/-- Convergence `partialZeta N q → realZeta q` as `N → ∞` for `1 < q`. -/
theorem tendsto_partialZeta_atTop {q : ℝ} (hq : 1 < q) :
    Filter.Tendsto (fun N ↦ partialZeta N q) Filter.atTop (nhds (realZeta q)) := by
  simp_rw [partialZeta_eq_sum_range, realZeta_eq_tsum_rpow_neg]
  exact (summable_nat_succ_rpow_neg hq).hasSum.tendsto_sum_nat

/-! ### 2. Korobov product weights -/

/-- Product Korobov weight `r_{2α, γ}(h) = ∏_{j = 1}^d max(|h_j|^{2α} / γ_j, 1)`. -/
noncomputable def korobovProdWeight {d : ℕ} (α : ℝ) (γ : Fin d → ℝ) (h : Fin d → ℤ) : ℝ :=
  ∏ j : Fin d, max (|(h j : ℝ)| ^ (2 * α) / γ j) 1

lemma korobovProdWeight_def {d : ℕ} (α : ℝ) (γ : Fin d → ℝ) (h : Fin d → ℤ) :
    korobovProdWeight α γ h = ∏ j : Fin d, max (|(h j : ℝ)| ^ (2 * α) / γ j) 1 := rfl

/-- At `h = 0`, `korobovProdWeight α γ 0 = 1` for `0 < α`. -/
theorem korobovProdWeight_zero {d : ℕ} {α : ℝ} (hα : 0 < α) (γ : Fin d → ℝ) :
    korobovProdWeight α γ 0 = 1 :=
  Finset.prod_eq_one fun _ _ ↦ by simp [Real.zero_rpow (mul_pos two_pos hα).ne']

@[simp] lemma korobovProdWeight_neg {d : ℕ} (α : ℝ) (γ : Fin d → ℝ) (h : Fin d → ℤ) :
    korobovProdWeight α γ (-h) = korobovProdWeight α γ h := by simp [korobovProdWeight_def]

/-- Every Korobov weight satisfies `1 ≤ korobovProdWeight α γ h`. -/
theorem one_le_korobovProdWeight {d : ℕ} (α : ℝ) (γ : Fin d → ℝ) (h : Fin d → ℤ) :
    1 ≤ korobovProdWeight α γ h := Finset.one_le_prod₀ fun _ _ ↦ le_max_right _ _

/-- Every Korobov weight is strictly positive. -/
theorem korobovProdWeight_pos {d : ℕ} (α : ℝ) (γ : Fin d → ℝ) (h : Fin d → ℤ) :
    0 < korobovProdWeight α γ h := zero_lt_one.trans_le (one_le_korobovProdWeight α γ h)

private lemma prod_rpow_of_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (p : ℝ) : (∏ i ∈ s, f i) ^ p = ∏ i ∈ s, (f i) ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat, Real.mul_rpow
      (hf a (Finset.mem_insert_self a t)) (Finset.prod_nonneg fun i hi ↦
        hf i (Finset.mem_insert_of_mem hi)), ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Power-rescaling `r_{2α, γ}(h)^{1/(2α)} = r_{1, γ^{1/(2α)}}(h)` for `0 < α`, `γ_j > 0`. -/
theorem korobovProdWeight_rpow_inv_two_mul {d : ℕ} {α : ℝ} (hα : 0 < α) {γ : Fin d → ℝ}
    (hγ : ∀ j, 0 < γ j) (h : Fin d → ℤ) :
    (korobovProdWeight α γ h) ^ (1 / (2 * α)) =
      korobovProdWeight (1 / 2) (fun j ↦ (γ j) ^ (1 / (2 * α))) h := by
  have hp : 0 ≤ 1 / (2 * α) := by positivity
  rw [korobovProdWeight_def, korobovProdWeight_def,
    prod_rpow_of_nonneg Finset.univ (fun _ _ ↦ zero_le_one.trans (le_max_right _ _))]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have ha : 0 ≤ |(h j : ℝ)| ^ (2 * α) / γ j := div_nonneg (by positivity) (hγ j).le
  have hmax : (max (|(h j : ℝ)| ^ (2 * α) / γ j) 1) ^ (1 / (2 * α)) =
      max ((|(h j : ℝ)| ^ (2 * α) / γ j) ^ (1 / (2 * α))) 1 := by
    rcases le_total (|(h j : ℝ)| ^ (2 * α) / γ j) 1 with hle | hge
    · rw [max_eq_right hle, Real.one_rpow,
        max_eq_right ((Real.rpow_le_rpow ha hle hp).trans_eq (Real.one_rpow _))]
    · rw [max_eq_left hge, max_eq_left
        ((Real.one_rpow (1 / (2 * α))).symm.trans_le (Real.rpow_le_rpow zero_le_one hge hp))]
  rw [hmax, Real.div_rpow (by positivity) (hγ j).le, ← Real.rpow_mul (abs_nonneg _),
    mul_one_div_cancel (mul_pos two_pos hα).ne']; norm_num

private lemma summable_and_tsum_pi_prod {d : ℕ} (g : Fin d → ℤ → ℝ)
    (hg_nn : ∀ j k, 0 ≤ g j k) (hg_sum : ∀ j, Summable (g j)) :
    (Summable fun h : Fin d → ℤ ↦ ∏ j : Fin d, g j (h j)) ∧
      (∑' h : Fin d → ℤ, ∏ j : Fin d, g j (h j)) = ∏ j : Fin d, ∑' k : ℤ, g j k := by
  induction d with
  | zero => exact ⟨(hasSum_fintype _).summable, by rw [tsum_fintype]; simp⟩
  | succ n ih =>
    obtain ⟨hs_t, htsum_t⟩ := ih (fun i ↦ g i.succ) (fun i ↦ hg_nn i.succ) (fun i ↦ hg_sum i.succ)
    let e : ℤ × (Fin n → ℤ) ≃ (Fin (n + 1) → ℤ) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2, invFun := fun h ↦ (h 0, Fin.tail h),
        left_inv := fun _ ↦ by simp,
        right_inv := fun h ↦ by ext i; exact Fin.cases rfl (fun _ ↦ rfl) i }
    have hcongr : ∀ p : ℤ × (Fin n → ℤ),
        (∏ j : Fin (n + 1), g j (e p j)) = g 0 p.1 * ∏ i : Fin n, g i.succ (p.2 i) := fun p ↦ by
      simpa [e] using Fin.prod_univ_succ (fun j : Fin (n + 1) ↦ g j (e p j))
    have hprod_nn : ∀ h' : Fin n → ℤ, 0 ≤ ∏ i : Fin n, g i.succ (h' i) :=
      fun h' ↦ Finset.prod_nonneg fun i _ ↦ hg_nn i.succ (h' i)
    have hs_pair := Summable.mul_of_nonneg (hg_sum 0) hs_t (hg_nn 0) hprod_nn
    refine ⟨e.summable_iff.mp (hs_pair.congr fun p ↦ (hcongr p).symm), ?_⟩
    rw [← e.tsum_eq]; simp_rw [hcongr]
    rw [← tsum_mul_tsum_of_summable_norm
      ((hg_sum 0).congr fun k ↦ (Real.norm_of_nonneg (hg_nn 0 k)).symm)
      (hs_t.congr fun h' ↦ (Real.norm_of_nonneg (hprod_nn h')).symm), htsum_t, Fin.prod_univ_succ]

private lemma summable_inv_korobovProdWeight1D {α c : ℝ} (hα : 1 / 2 < α) (hc : 0 < c) :
    Summable fun k : ℤ ↦ (max (|(k : ℝ)| ^ (2 * α) / c) 1)⁻¹ := by
  have hs_pos : Summable fun n : ℕ ↦ (max (|(((n : ℤ) + 1 : ℤ) : ℝ)| ^ (2 * α) / c) 1)⁻¹ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      ((summable_nat_succ_rpow_neg (by linarith : 1 < 2 * α)).mul_left c)
    have hn : 0 < (n : ℝ) + 1 := by positivity
    rw [show (((n : ℤ) + 1 : ℤ) : ℝ) = (n : ℝ) + 1 by push_cast; ring, abs_of_pos hn]
    exact (inv_anti₀ (by positivity) (le_max_left _ _)).trans_eq
      (by rw [inv_div, div_eq_mul_inv, Real.rpow_neg hn.le])
  exact Summable.of_add_one_of_neg_add_one hs_pos
    (hs_pos.congr fun _ ↦ by rw [Int.cast_neg, abs_neg])

/-- Summability of `h ↦ (korobovProdWeight α γ h)⁻¹` on `ℤ^d` for `1 / 2 < α` and `γ_j > 0`. -/
theorem summable_inv_korobovProdWeight {d : ℕ} {α : ℝ} {γ : Fin d → ℝ} (hα : 1 / 2 < α)
    (hγ : ∀ j, 0 < γ j) : Summable fun h : Fin d → ℤ ↦ (korobovProdWeight α γ h)⁻¹ := by
  simp_rw [korobovProdWeight_def, ← Finset.prod_inv_distrib]
  exact (summable_and_tsum_pi_prod _ (fun _ _ ↦ by positivity)
    (fun j ↦ summable_inv_korobovProdWeight1D hα (hγ j))).1

/-- Exact product formula
`∑_{h ∈ ℤ^d} r_{2α, γ}(h)⁻¹ = ∏_{j = 1}^d (1 + 2 ∑_{n = 0}^∞ min(γ_j (n + 1)^{-2α}, 1))`
for `1 / 2 < α` and `∀ j, 0 < γ j`. -/
theorem tsum_inv_korobovProdWeight_eq_prod_min {d : ℕ} {α : ℝ} {γ : Fin d → ℝ} (hα : 1 / 2 < α)
    (hγ : ∀ j, 0 < γ j) :
    (∑' h : Fin d → ℤ, (korobovProdWeight α γ h)⁻¹) =
      ∏ j : Fin d, (1 + 2 * ∑' n : ℕ, min (γ j * ((n + 1 : ℝ)) ^ (-(2 * α))) 1) := by
  have h2α : 1 < 2 * α := by linarith
  simp_rw [korobovProdWeight_def, ← Finset.prod_inv_distrib]
  rw [(summable_and_tsum_pi_prod _ (fun _ _ ↦ by positivity)
    (fun j ↦ summable_inv_korobovProdWeight1D hα (hγ j))).2]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hc0 : 0 < γ j := hγ j
  let w : ℤ → ℝ := fun k ↦ (max (|(k : ℝ)| ^ (2 * α) / γ j) 1)⁻¹
  have hw_pos : ∀ n : ℕ, w ((n : ℤ) + 1) = min (γ j * ((n + 1 : ℝ)) ^ (-(2 * α))) 1 := fun n ↦ by
    dsimp only [w]
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have ha_pos : 0 < ((n : ℝ) + 1) ^ (2 * α) / γ j := div_pos (Real.rpow_pos_of_pos hn1 _) hc0
    have ha_inv : (((n : ℝ) + 1) ^ (2 * α) / γ j)⁻¹ = γ j * ((n + 1 : ℝ)) ^ (-(2 * α)) := by
      rw [inv_div, div_eq_mul_inv, Real.rpow_neg hn1.le]
    rw [show (((n : ℤ) + 1 : ℤ) : ℝ) = (n : ℝ) + 1 by push_cast; ring, abs_of_pos hn1]
    rcases le_total (((n : ℝ) + 1) ^ (2 * α) / γ j) 1 with hle | hge
    · rw [max_eq_right hle, inv_one, ← ha_inv, min_eq_right ((one_le_inv₀ ha_pos).mpr hle)]
    · rw [max_eq_left hge, ← ha_inv, min_eq_left (inv_le_one_of_one_le₀ hge)]
  have hw_neg : ∀ n : ℕ, w (-((n : ℤ) + 1)) = min (γ j * ((n + 1 : ℝ)) ^ (-(2 * α))) 1 := fun n ↦ by
    rw [← hw_pos n]; dsimp only [w]; rw [Int.cast_neg, abs_neg]
  have hw0 : w 0 = 1 := by
    dsimp only [w]; rw [Int.cast_zero, abs_zero, Real.zero_rpow (by positivity), zero_div,
      max_eq_right zero_le_one, inv_one]
  have hs_min : Summable fun n : ℕ ↦ min (γ j * ((n + 1 : ℝ)) ^ (-(2 * α))) 1 :=
    Summable.of_nonneg_of_le (fun _ ↦ le_min (by positivity) zero_le_one)
      (fun _ ↦ min_le_left _ _) ((summable_nat_succ_rpow_neg h2α).mul_left (γ j))
  have hs1 : Summable fun n : ℕ ↦ w ((n : ℤ) + 1) := by simp_rw [hw_pos]; exact hs_min
  have hs2 : Summable fun n : ℕ ↦ w (-((n : ℤ) + 1)) := by simp_rw [hw_neg]; exact hs_min
  change ∑' k : ℤ, w k = _
  rw [tsum_of_add_one_of_neg_add_one hs1 hs2, hw0]
  simp_rw [hw_pos, hw_neg]; ring

/-- Zeta-product upper bound `∑_{h ∈ ℤ^d} r_{2α, γ}(h)⁻¹ ≤ ∏_{j = 1}^d (1 + 2 γ_j ζ(2α))` for
`1 / 2 < α` and arbitrary positive weights `∀ j, 0 < γ j`. -/
theorem tsum_inv_korobovProdWeight_le_prod_zeta {d : ℕ} {α : ℝ} {γ : Fin d → ℝ} (hα : 1 / 2 < α)
    (hγ : ∀ j, 0 < γ j) :
    (∑' h : Fin d → ℤ, (korobovProdWeight α γ h)⁻¹) ≤
      ∏ j : Fin d, (1 + 2 * γ j * realZeta (2 * α)) := by
  have h2α : 1 < 2 * α := by linarith
  rw [tsum_inv_korobovProdWeight_eq_prod_min hα hγ]
  refine Finset.prod_le_prod₀ (fun j _ ↦ ?_) fun j _ ↦ ?_
  · have hc0 : 0 < γ j := hγ j
    exact add_nonneg zero_le_one
      (mul_nonneg zero_le_two (tsum_nonneg fun _ ↦ le_min (by positivity) zero_le_one))
  · have hc0 : 0 < γ j := hγ j
    have hs_min : Summable fun n : ℕ ↦ min (γ j * ((n + 1 : ℝ)) ^ (-(2 * α))) 1 :=
      Summable.of_nonneg_of_le (fun _ ↦ le_min (by positivity) zero_le_one)
        (fun _ ↦ min_le_left _ _) ((summable_nat_succ_rpow_neg h2α).mul_left (γ j))
    have htsum_le : (∑' n : ℕ, min (γ j * ((n + 1 : ℝ)) ^ (-(2 * α))) 1) ≤
        γ j * realZeta (2 * α) :=
      (hs_min.tsum_le_tsum (fun _ ↦ min_le_left _ _)
        ((summable_nat_succ_rpow_neg h2α).mul_left (γ j))).trans_eq
        (by rw [tsum_mul_left, ← realZeta_eq_tsum_rpow_neg])
    linarith

/-- Closed-form sum `∑_{h ∈ ℤ^d} r_{2α, γ}(h)⁻¹ = ∏_{j = 1}^d (1 + 2 γ_j ζ(2α))` for `1 / 2 < α`
and `γ_j ∈ (0, 1]`. -/
theorem tsum_inv_korobovProdWeight_eq {d : ℕ} {α : ℝ} {γ : Fin d → ℝ} (hα : 1 / 2 < α)
    (hγ : ∀ j, γ j ∈ Set.Ioc 0 1) :
    (∑' h : Fin d → ℤ, (korobovProdWeight α γ h)⁻¹) =
      ∏ j : Fin d, (1 + 2 * γ j * realZeta (2 * α)) := by
  rw [tsum_inv_korobovProdWeight_eq_prod_min hα (fun j ↦ (hγ j).1)]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hmin_eq : ∀ n : ℕ,
      min (γ j * ((n + 1 : ℝ)) ^ (-(2 * α))) 1 = γ j * ((n + 1 : ℝ)) ^ (-(2 * α)) := fun n ↦ by
    have hrpow_le : ((n + 1 : ℝ)) ^ (-(2 * α)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith)
    exact min_eq_left ((mul_le_mul (hγ j).2 hrpow_le (by positivity) zero_le_one).trans_eq
      (one_mul 1))
  simp_rw [hmin_eq, tsum_mul_left, ← realZeta_eq_tsum_rpow_neg]; ring

/-! ### 3. Weighted Korobov Reproducing Kernel Hilbert Space -/

/-- Weighted Korobov space `ℋ_{d, α, γ}` of periodic functions on `[0, 1]^d`, represented via its
weighted `ℓ²(ℤ^d, ℂ)` sequence `h ↦ c(h) √(r_{2α, γ}(h))`. -/
@[ext]
structure KorobovSpace (d : ℕ) (α : ℝ) (γ : Fin d → ℝ) where
  /-- Underlying `ℓ²(ℤ^d, ℂ)` vector `h ↦ coeff f h * √(korobovProdWeight α γ h)`. -/
  toWeightedLp : lp (fun _ : Fin d → ℤ ↦ ℂ) 2

namespace KorobovSpace

section AlgebraicAndHilbert

variable {d : ℕ} {α : ℝ} {γ : Fin d → ℝ}

/-- Zero element of `KorobovSpace d α γ`. -/
noncomputable instance instZero : Zero (KorobovSpace d α γ) := ⟨⟨0⟩⟩

/-- Pointwise-in-frequency addition on `KorobovSpace d α γ`. -/
noncomputable instance instAdd : Add (KorobovSpace d α γ) :=
  ⟨fun f g ↦ ⟨f.toWeightedLp + g.toWeightedLp⟩⟩

/-- Additive negation on `KorobovSpace d α γ`. -/
noncomputable instance instNeg : Neg (KorobovSpace d α γ) := ⟨fun f ↦ ⟨-f.toWeightedLp⟩⟩

/-- Subtraction on `KorobovSpace d α γ`. -/
noncomputable instance instSub : Sub (KorobovSpace d α γ) :=
  ⟨fun f g ↦ ⟨f.toWeightedLp - g.toWeightedLp⟩⟩

/-- Natural-number scalar multiplication on `KorobovSpace d α γ`. -/
noncomputable instance instSMulNat : SMul ℕ (KorobovSpace d α γ) := ⟨fun n f ↦ ⟨n • f.toWeightedLp⟩⟩

/-- Integer scalar multiplication on `KorobovSpace d α γ`. -/
noncomputable instance instSMulInt : SMul ℤ (KorobovSpace d α γ) := ⟨fun n f ↦ ⟨n • f.toWeightedLp⟩⟩

/-- Complex scalar multiplication on `KorobovSpace d α γ`. -/
noncomputable instance instSMulComplex : SMul ℂ (KorobovSpace d α γ) :=
  ⟨fun c f ↦ ⟨c • f.toWeightedLp⟩⟩

@[simp] lemma zero_toWeightedLp : (0 : KorobovSpace d α γ).toWeightedLp = 0 := rfl

@[simp] lemma add_toWeightedLp (f g : KorobovSpace d α γ) :
    (f + g).toWeightedLp = f.toWeightedLp + g.toWeightedLp := rfl

@[simp] lemma neg_toWeightedLp (f : KorobovSpace d α γ) : (-f).toWeightedLp = -f.toWeightedLp := rfl

@[simp] lemma sub_toWeightedLp (f g : KorobovSpace d α γ) :
    (f - g).toWeightedLp = f.toWeightedLp - g.toWeightedLp := rfl

@[simp] lemma smul_toWeightedLp (c : ℂ) (f : KorobovSpace d α γ) :
    (c • f).toWeightedLp = c • f.toWeightedLp := rfl

lemma toWeightedLp_injective : Function.Injective (@KorobovSpace.toWeightedLp d α γ) :=
  fun _ _ h ↦ KorobovSpace.ext h

/-- Additive commutative group structure on `KorobovSpace d α γ` induced from `ℓ²(ℤ^d, ℂ)`. -/
noncomputable instance instAddCommGroup : AddCommGroup (KorobovSpace d α γ) :=
  fast_instance% toWeightedLp_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `toWeightedLp` as an additive homomorphism. -/
noncomputable def toWeightedLpAddHom : KorobovSpace d α γ →+ lp (fun _ : Fin d → ℤ ↦ ℂ) 2 :=
  { toFun := KorobovSpace.toWeightedLp, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }

/-- Complex vector space structure on `KorobovSpace d α γ`. -/
noncomputable instance instModuleComplex : Module ℂ (KorobovSpace d α γ) :=
  fast_instance% toWeightedLp_injective.module ℂ toWeightedLpAddHom fun _ _ ↦ rfl

/-- `toWeightedLp` as a `ℂ`-linear map. -/
noncomputable def toWeightedLpLinear : KorobovSpace d α γ →ₗ[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2 :=
  { toFun := KorobovSpace.toWeightedLp, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- Normed additive group structure on `KorobovSpace d α γ` with weighted `ℓ²` norm. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (KorobovSpace d α γ) :=
  fast_instance% NormedAddCommGroup.induced (KorobovSpace d α γ)
    (lp (fun _ : Fin d → ℤ ↦ ℂ) 2) toWeightedLpLinear toWeightedLp_injective

@[simp] lemma norm_eq_norm_toWeightedLp (f : KorobovSpace d α γ) : ‖f‖ = ‖f.toWeightedLp‖ := rfl

/-- Complex normed space structure on `KorobovSpace d α γ`. -/
noncomputable instance instNormedSpaceComplex : NormedSpace ℂ (KorobovSpace d α γ) :=
  ⟨fun c f ↦ norm_smul_le c f.toWeightedLp⟩

/-- Sesquilinear complex inner product space structure on `KorobovSpace d α γ`. -/
noncomputable instance instInnerProductSpace : InnerProductSpace ℂ (KorobovSpace d α γ) where
  inner f g := ⟪f.toWeightedLp, g.toWeightedLp⟫_ℂ
  norm_sq_eq_re_inner f := InnerProductSpace.norm_sq_eq_re_inner f.toWeightedLp
  conj_inner_symm f g := InnerProductSpace.conj_inner_symm f.toWeightedLp g.toWeightedLp
  add_left f g h := InnerProductSpace.add_left f.toWeightedLp g.toWeightedLp h.toWeightedLp
  smul_left f g c := InnerProductSpace.smul_left f.toWeightedLp g.toWeightedLp c

@[simp] lemma inner_eq_inner_toWeightedLp (f g : KorobovSpace d α γ) :
    ⟪f, g⟫_ℂ = ⟪f.toWeightedLp, g.toWeightedLp⟫_ℂ := rfl

/-- Canonical linear isometric equivalence between `KorobovSpace d α γ` and `ℓ²(ℤ^d, ℂ)`. -/
noncomputable def toWeightedLpEquiv : KorobovSpace d α γ ≃ₗᵢ[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2 :=
  { __ := toWeightedLpLinear, invFun := KorobovSpace.mk,
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, norm_map' := fun _ ↦ rfl }

/-- Completeness of `KorobovSpace d α γ` as a complex Hilbert space. -/
instance instCompleteSpace : CompleteSpace (KorobovSpace d α γ) :=
  toWeightedLpEquiv.toIsometryEquiv.completeSpace

/-- The `h`-th formal Fourier coefficient `f.toWeightedLp h / √(r_{2α, γ}(h))`. -/
noncomputable def coeff (f : KorobovSpace d α γ) (h : Fin d → ℤ) : ℂ :=
  f.toWeightedLp h / (Real.sqrt (korobovProdWeight α γ h) : ℂ)

lemma coeff_def (f : KorobovSpace d α γ) (h : Fin d → ℤ) :
    f.coeff h = f.toWeightedLp h / (Real.sqrt (korobovProdWeight α γ h) : ℂ) := rfl

lemma sqrt_korobovProdWeight_ne_zero (h : Fin d → ℤ) :
    (Real.sqrt (korobovProdWeight α γ h) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (korobovProdWeight_pos α γ h)).ne'

private lemma toWeightedLp_apply_eq_coeff_mul_sqrt (f : KorobovSpace d α γ) (h : Fin d → ℤ) :
    f.toWeightedLp h = f.coeff h * (Real.sqrt (korobovProdWeight α γ h) : ℂ) := by
  rw [coeff_def, div_mul_cancel₀ _ (sqrt_korobovProdWeight_ne_zero h)]

@[simp] lemma coeff_zero (h : Fin d → ℤ) : (0 : KorobovSpace d α γ).coeff h = 0 := by
  simp [coeff_def]

@[simp] lemma coeff_add (f g : KorobovSpace d α γ) (h : Fin d → ℤ) :
    (f + g).coeff h = f.coeff h + g.coeff h := by simp [coeff_def, add_div]

@[simp] lemma coeff_neg (f : KorobovSpace d α γ) (h : Fin d → ℤ) :
    (-f).coeff h = -f.coeff h := by simp [coeff_def, neg_div]

@[simp] lemma coeff_sub (f g : KorobovSpace d α γ) (h : Fin d → ℤ) :
    (f - g).coeff h = f.coeff h - g.coeff h := by simp [coeff_def, sub_div]

@[simp] lemma coeff_smul (c : ℂ) (f : KorobovSpace d α γ) (h : Fin d → ℤ) :
    (c • f).coeff h = c * f.coeff h := by simp [coeff_def, mul_div_assoc]

/-- Extensionality of elements in `KorobovSpace d α γ` by their Fourier coefficients. -/
theorem ext_coeff {f g : KorobovSpace d α γ} (h : ∀ k, f.coeff k = g.coeff k) : f = g := by
  ext k; rw [toWeightedLp_apply_eq_coeff_mul_sqrt, toWeightedLp_apply_eq_coeff_mul_sqrt, h k]

private lemma norm_toWeightedLp_apply_sq (f : KorobovSpace d α γ) (h : Fin d → ℤ) :
    ‖f.toWeightedLp h‖ ^ 2 = ‖f.coeff h‖ ^ 2 * korobovProdWeight α γ h := by
  rw [toWeightedLp_apply_eq_coeff_mul_sqrt, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (korobovProdWeight_pos α γ h).le]

/-- Weighted `ℓ²` summability `∑_{h ∈ ℤ^d} ‖f.coeff h‖^2 r_{2α, γ}(h) < ∞`. -/
theorem summable_norm_coeff_sq_mul_korobovProdWeight (f : KorobovSpace d α γ) :
    Summable fun h : Fin d → ℤ ↦ ‖f.coeff h‖ ^ 2 * korobovProdWeight α γ h :=
  ((lp.memℓp f.toWeightedLp).summable (by simp : 0 < (2 : ℝ≥0∞).toReal)).congr fun h ↦ by
    simpa using norm_toWeightedLp_apply_sq f h

/-- Exact Korobov norm-squared Parseval formula `‖f‖^2 = ∑_{h ∈ ℤ^d} ‖f.coeff h‖^2 r_{2α, γ}(h)`. -/
theorem norm_sq_eq_tsum_coeff (f : KorobovSpace d α γ) :
    ‖f‖ ^ 2 = ∑' h : Fin d → ℤ, ‖f.coeff h‖ ^ 2 * korobovProdWeight α γ h := by
  rw [norm_eq_norm_toWeightedLp]
  calc ‖f.toWeightedLp‖ ^ 2 = ‖f.toWeightedLp‖ ^ (2 : ℝ≥0∞).toReal := by norm_cast
    _ = ∑' h : Fin d → ℤ, ‖f.toWeightedLp h‖ ^ (2 : ℝ≥0∞).toReal :=
        lp.norm_rpow_eq_tsum (by simp) f.toWeightedLp
    _ = ∑' h : Fin d → ℤ, ‖f.coeff h‖ ^ 2 * korobovProdWeight α γ h :=
        tsum_congr fun h ↦ by simpa using norm_toWeightedLp_apply_sq f h

/-- Exact Korobov inner product `⟪f, g⟫ = ∑_{h ∈ ℤ^d} conj(f.coeff h) g.coeff h r_{2α, γ}(h)`. -/
theorem inner_eq_tsum_coeff (f g : KorobovSpace d α γ) :
    ⟪f, g⟫_ℂ = ∑' h : Fin d → ℤ, star (f.coeff h) * g.coeff h * (korobovProdWeight α γ h : ℂ) := by
  rw [inner_eq_inner_toWeightedLp, lp.inner_eq_tsum]
  refine tsum_congr fun h ↦ ?_
  rw [RCLike.inner_apply, toWeightedLp_apply_eq_coeff_mul_sqrt f h,
    toWeightedLp_apply_eq_coeff_mul_sqrt g h, map_mul, Complex.conj_ofReal]
  have hsq : ((Real.sqrt (korobovProdWeight α γ h) : ℂ) *
      (Real.sqrt (korobovProdWeight α γ h) : ℂ)) =
      (korobovProdWeight α γ h : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (korobovProdWeight_pos α γ h).le]
  change g.coeff h * (Real.sqrt (korobovProdWeight α γ h) : ℂ) *
      (star (f.coeff h) * (Real.sqrt (korobovProdWeight α γ h) : ℂ)) = _
  linear_combination star (f.coeff h) * g.coeff h * hsq

/-- Pointwise Fourier series evaluation `f(x) = ∑_{h ∈ ℤ^d} f.coeff h * fourierBasisFun h x`. -/
noncomputable def evalFun (f : KorobovSpace d α γ) (x : Fin d → ℝ) : ℂ :=
  ∑' h : Fin d → ℤ, f.coeff h * fourierBasisFun h x

lemma evalFun_def (f : KorobovSpace d α γ) (x : Fin d → ℝ) :
    evalFun f x = ∑' h : Fin d → ℤ, f.coeff h * fourierBasisFun h x := rfl

/-- Unconditional function coercion on `KorobovSpace d α γ` via Fourier series evaluation. -/
noncomputable instance instCoeFun : CoeFun (KorobovSpace d α γ) (fun _ ↦ (Fin d → ℝ) → ℂ) :=
  ⟨evalFun⟩

/-- Pointwise Fourier expansion of `(f : (Fin d → ℝ) → ℂ) x`. -/
theorem apply_eq_tsum (f : KorobovSpace d α γ) (x : Fin d → ℝ) :
    f x = ∑' h : Fin d → ℤ, f.coeff h * fourierBasisFun h x := rfl

/-- Coordinatewise `1`-periodicity `f({x}) = f(x)` of elements in `KorobovSpace d α γ`. -/
theorem apply_fract (f : KorobovSpace d α γ) (x : Fin d → ℝ) :
    f (fun j ↦ Int.fract (x j)) = f x := by simp_rw [apply_eq_tsum, fourierBasisFun_fract]

/-- Coordinatewise `1`-periodicity `f(x + m) = f(x)` under integer shifts `m ∈ ℤ^d`. -/
theorem apply_add_int (f : KorobovSpace d α γ) (x : Fin d → ℝ) (m : Fin d → ℤ) :
    f (x + fun j ↦ (m j : ℝ)) = f x := by simp_rw [apply_eq_tsum, fourierBasisFun_add_int]

/-! #### Unconditional `L^2([0, 1]^d)` embedding and trigonometric polynomial Parseval formulas -/

lemma memℓp_coeff (f : KorobovSpace d α γ) : Memℓp f.coeff 2 :=
  (lp.memℓp f.toWeightedLp).mono' fun h ↦ by
    rw [coeff_def, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_self (norm_nonneg _) (Real.one_le_sqrt.mpr (one_le_korobovProdWeight α γ h))

lemma norm_coeffLp_sq (f : KorobovSpace d α γ) :
    ‖(⟨f.coeff, memℓp_coeff f⟩ : lp (fun _ : Fin d → ℤ ↦ ℂ) 2)‖ ^ 2 =
      ∑' h : Fin d → ℤ, ‖f.coeff h‖ ^ 2 := by
  calc ‖(⟨f.coeff, memℓp_coeff f⟩ : lp _ 2)‖ ^ 2
      = ‖(⟨f.coeff, memℓp_coeff f⟩ : lp _ 2)‖ ^ (2 : ℝ≥0∞).toReal := by norm_cast
    _ = ∑' h : Fin d → ℤ, ‖f.coeff h‖ ^ (2 : ℝ≥0∞).toReal :=
        lp.norm_rpow_eq_tsum (by simp) ⟨f.coeff, memℓp_coeff f⟩
    _ = ∑' h : Fin d → ℤ, ‖f.coeff h‖ ^ 2 := tsum_congr fun _ ↦ by norm_cast

lemma norm_coeffLp_le (f : KorobovSpace d α γ) :
    ‖(⟨f.coeff, memℓp_coeff f⟩ : lp (fun _ : Fin d → ℤ ↦ ℂ) 2)‖ ≤ ‖f‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg f)
  rw [norm_coeffLp_sq, norm_sq_eq_tsum_coeff]
  have hs1 : Summable fun h : Fin d → ℤ ↦ ‖f.coeff h‖ ^ 2 := by
    simpa using (memℓp_coeff f).summable (by simp : 0 < (2 : ℝ≥0∞).toReal)
  exact hs1.tsum_le_tsum
    (fun h ↦ le_mul_of_one_le_right (sq_nonneg _) (one_le_korobovProdWeight α γ h))
    (summable_norm_coeff_sq_mul_korobovProdWeight f)

/-- Unweighted Fourier coefficient map `KorobovSpace d α γ →L[ℂ] ℓ²(ℤ^d, ℂ)`. -/
noncomputable def coeffCLM : KorobovSpace d α γ →L[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨f.coeff, memℓp_coeff f⟩
      map_add' := fun f g ↦ by ext h; exact coeff_add f g h
      map_smul' := fun c f ↦ by ext h; exact coeff_smul c f h }
    1 (fun f ↦ by simpa using norm_coeffLp_le f)

/-- Continuous linear embedding `KorobovSpace d α γ →L[ℂ] Lp ℂ 2 (volume.restrict (unitCube d))`. -/
noncomputable def toL2 : KorobovSpace d α γ →L[ℂ] Lp ℂ 2 (volume.restrict (unitCube d)) :=
  (orthonormal_fourierBasisLp (d := d)).orthogonalFamily.linearIsometry.toContinuousLinearMap.comp
    coeffCLM

private lemma hasSum_toL2 (f : KorobovSpace d α γ) :
    HasSum (fun h : Fin d → ℤ ↦ f.coeff h • fourierBasisLp h) (toL2 f) := by
  simpa [toL2, coeffCLM] using
    (orthonormal_fourierBasisLp (d := d)).orthogonalFamily.hasSum_linearIsometry (coeffCLM f)

/-- Parseval identity `‖toL2 f‖^2 = ∑_{h ∈ ℤ^d} ‖f.coeff h‖^2` for `KorobovSpace.toL2`. -/
theorem norm_toL2_sq (f : KorobovSpace d α γ) :
    ‖toL2 f‖ ^ 2 = ∑' h : Fin d → ℤ, ‖f.coeff h‖ ^ 2 := by
  let Φ := (orthonormal_fourierBasisLp (d := d)).orthogonalFamily.linearIsometry
  change ‖Φ ⟨f.coeff, memℓp_coeff f⟩‖ ^ 2 = _; rw [LinearIsometry.norm_map, norm_coeffLp_sq]

/-- Contractive norm bound `‖toL2 f‖ ≤ ‖f‖` for `KorobovSpace.toL2`. -/
theorem norm_toL2_le (f : KorobovSpace d α γ) : ‖toL2 f‖ ≤ ‖f‖ := by
  let Φ := (orthonormal_fourierBasisLp (d := d)).orthogonalFamily.linearIsometry
  change ‖Φ ⟨f.coeff, memℓp_coeff f⟩‖ ≤ ‖f‖; rw [LinearIsometry.norm_map]; exact norm_coeffLp_le f

/-- Exact `L^2` Parseval decomposition for `toL2 f - trigPolyLp A c`. -/
theorem norm_toL2_sub_trigPolyLp_sq (f : KorobovSpace d α γ) (A : Finset (Fin d → ℤ))
    (c : (Fin d → ℤ) → ℂ) :
    ‖toL2 f - trigPolyLp A c‖ ^ 2 =
      (∑' h : {h : Fin d → ℤ // h ∉ A}, ‖f.coeff h‖ ^ 2) +
        ∑ h ∈ A, ‖c h - f.coeff h‖ ^ 2 := by
  let Φ := (orthonormal_fourierBasisLp (d := d)).orthogonalFamily.linearIsometry
  let p : lp (fun _ : Fin d → ℤ ↦ ℂ) 2 := ∑ h ∈ A, lp.single 2 h (c h)
  have hp_map : Φ p = trigPolyLp A c := by
    simp [Φ, p, map_sum, OrthogonalFamily.linearIsometry_apply_single, trigPolyLp_def]
  have hp_apply : ∀ k : Fin d → ℤ, p k = if k ∈ A then c k else 0 := fun k ↦ by
    classical
    simp only [p, FunLike.coe_sum, Finset.sum_apply, lp.single_apply, Pi.single_apply]
    by_cases hk : k ∈ A
    · rw [Finset.sum_eq_single k (fun b _ hb ↦ by simp [hb.symm])
        (fun hkA ↦ absurd hk hkA)]; simp [hk]
    · rw [Finset.sum_eq_zero fun b hb ↦ by simp [show k ≠ b from fun hkb ↦ hk (hkb ▸ hb)]]
      simp [hk]
  change ‖Φ (coeffCLM f) - trigPolyLp A c‖ ^ 2 = _
  rw [← hp_map, ← map_sub, LinearIsometry.norm_map]
  let D : (Fin d → ℤ) → ℝ := fun k ↦ ‖f.coeff k - (if k ∈ A then c k else 0)‖ ^ 2
  have hpt_eq : ∀ k : Fin d → ℤ, ‖(coeffCLM f - p) k‖ ^ (2 : ℝ≥0∞).toReal = D k := fun k ↦ by
    dsimp only [D]; rw [FunLike.coe_sub, Pi.sub_apply, hp_apply k]
    change ‖f.coeff k - (if k ∈ A then c k else 0)‖ ^ (2 : ℝ≥0∞).toReal = _; norm_cast
  have hnorm_diff : ‖coeffCLM f - p‖ ^ 2 = ∑' k : Fin d → ℤ, D k := by
    calc ‖coeffCLM f - p‖ ^ 2 = ‖coeffCLM f - p‖ ^ (2 : ℝ≥0∞).toReal := by norm_cast
      _ = ∑' k : Fin d → ℤ, ‖(coeffCLM f - p) k‖ ^ (2 : ℝ≥0∞).toReal :=
          lp.norm_rpow_eq_tsum (by simp) (coeffCLM f - p)
      _ = ∑' k : Fin d → ℤ, D k := tsum_congr hpt_eq
  have hs_diff : Summable D :=
    ((lp.memℓp (coeffCLM f - p)).summable (by simp : 0 < (2 : ℝ≥0∞).toReal)).congr hpt_eq
  have hcompl := (A.hasSum_iff_compl.mp hs_diff.hasSum).tsum_eq
  rw [hnorm_diff, show ∑' k : Fin d → ℤ, D k =
      (∑' k : {k : Fin d → ℤ // k ∉ A}, D k.val) + ∑ k ∈ A, D k by linarith]
  exact congrArg₂ (· + ·) (tsum_congr fun k ↦ by dsimp only [D]; simp [k.property])
    (Finset.sum_congr rfl fun k hk ↦ by dsimp only [D]; simp [hk, norm_sub_rev])

/-- Equivalent `L^2` Parseval error identity with `‖toL2 f‖^2 - ∑_{h ∈ A} ‖f.coeff h‖^2`. -/
theorem norm_toL2_sub_trigPolyLp_sq_eq_norm_sq_sub (f : KorobovSpace d α γ)
    (A : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) :
    ‖toL2 f - trigPolyLp A c‖ ^ 2 =
      ‖toL2 f‖ ^ 2 - (∑ h ∈ A, ‖f.coeff h‖ ^ 2) + ∑ h ∈ A, ‖c h - f.coeff h‖ ^ 2 := by
  have hs : Summable fun h : Fin d → ℤ ↦ ‖f.coeff h‖ ^ 2 := by
    simpa using (memℓp_coeff f).summable (by simp : 0 < (2 : ℝ≥0∞).toReal)
  rw [norm_toL2_sub_trigPolyLp_sq, (A.hasSum_iff_compl.mp hs.hasSum).tsum_eq, norm_toL2_sq]

/-! #### Pointwise Fourier convergence, continuity, and cube Fourier recovery (`1 / 2 < α`) -/

/-- Absolute summability `∑_{h ∈ ℤ^d} ‖f.coeff h‖ < ∞` for `1 / 2 < α` and `γ_j > 0`. -/
theorem summable_norm_coeff (hα : 1 / 2 < α) (hγ : ∀ j, 0 < γ j) (f : KorobovSpace d α γ) :
    Summable fun h : Fin d → ℤ ↦ ‖f.coeff h‖ :=
  (summable_and_tsum_sq_le_of_weighted_sq (korobovProdWeight_pos α γ)
    (summable_norm_coeff_sq_mul_korobovProdWeight f) (summable_inv_korobovProdWeight hα hγ)).1

/-- Cauchy–Schwarz bound `(∑_h ‖f.coeff h‖)^2 ≤ ‖f‖^2 * ∑_h r_{2α, γ}(h)⁻¹` for `1 / 2 < α`. -/
theorem tsum_norm_coeff_sq_le (hα : 1 / 2 < α) (hγ : ∀ j, 0 < γ j) (f : KorobovSpace d α γ) :
    (∑' h : Fin d → ℤ, ‖f.coeff h‖) ^ 2 ≤
      ‖f‖ ^ 2 * ∑' h : Fin d → ℤ, (korobovProdWeight α γ h)⁻¹ := by
  rw [norm_sq_eq_tsum_coeff]
  exact (summable_and_tsum_sq_le_of_weighted_sq (korobovProdWeight_pos α γ)
    (summable_norm_coeff_sq_mul_korobovProdWeight f) (summable_inv_korobovProdWeight hα hγ)).2

/-- Continuity of `(f : (Fin d → ℝ) → ℂ)` on `ℝ^d` when `1 / 2 < α` and `γ_j > 0`. -/
theorem continuous_coeFn (hα : 1 / 2 < α) (hγ : ∀ j, 0 < γ j) (f : KorobovSpace d α γ) :
    Continuous (f : (Fin d → ℝ) → ℂ) :=
  continuous_tsum (fun h ↦ continuous_const.mul (continuous_fourierBasisFun h))
    (summable_norm_coeff hα hγ f) fun h x ↦ by rw [norm_mul, norm_fourierBasisFun, mul_one]

private lemma isProbabilityMeasure_restrict_unitCube (d : ℕ) :
    IsProbabilityMeasure ((volume : Measure (Fin d → ℝ)).restrict (unitCube d)) :=
  ⟨by rw [Measure.restrict_apply_univ, unitCube_def, volume_pi_pi]; simp⟩

/-- Almost-everywhere agreement on `unitCube d` between `toL2 f` and `(f : (Fin d → ℝ) → ℂ)` for
`1 / 2 < α` and `γ_j > 0`. -/
theorem coeFn_toL2_ae_eq (hα : 1 / 2 < α) (hγ : ∀ j, 0 < γ j) (f : KorobovSpace d α γ) :
    (toL2 f : (Fin d → ℝ) → ℂ) =ᵐ[volume.restrict (unitCube d)] (f : (Fin d → ℝ) → ℂ) := by
  let μ : Measure (Fin d → ℝ) := volume.restrict (unitCube d)
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_restrict_unitCube d
  have hc : Summable fun h : Fin d → ℤ ↦ ‖f.coeff h‖ := summable_norm_coeff hα hγ f
  have hmem : MemLp (f : (Fin d → ℝ) → ℂ) 2 μ :=
    MemLp.of_bound (continuous_coeFn hα hγ f).aestronglyMeasurable (∑' h : Fin d → ℤ, ‖f.coeff h‖)
      (ae_of_all _ fun x ↦ (norm_tsum_le_tsum_norm
        (hc.congr fun h ↦ by rw [norm_mul, norm_fourierBasisFun, mul_one])).trans_eq
        (tsum_congr fun h ↦ by rw [norm_mul, norm_fourierBasisFun, mul_one]))
  let g : Lp ℂ 2 μ := hmem.toLp (f : (Fin d → ℝ) → ℂ)
  have hpt_tail : ∀ s : Finset (Fin d → ℤ), ∀ x : Fin d → ℝ,
      ‖f x - trigPoly s f.coeff x‖ ≤ (∑' h : Fin d → ℤ, ‖f.coeff h‖) - ∑ h ∈ s, ‖f.coeff h‖ := by
    intro s x
    have hsx : Summable fun h : Fin d → ℤ ↦ f.coeff h * fourierBasisFun h x :=
      Summable.of_norm_bounded hc fun h ↦ by rw [norm_mul, norm_fourierBasisFun, mul_one]
    rw [apply_eq_tsum, trigPoly_def, ← (s.hasSum_iff_compl.mp hsx.hasSum).tsum_eq,
      ← (s.hasSum_iff_compl.mp hc.hasSum).tsum_eq]
    exact (norm_tsum_le_tsum_norm ((hc.subtype _).congr fun h ↦ by
      change ‖f.coeff h.val‖ = ‖f.coeff h.val * fourierBasisFun h.val x‖
      rw [norm_mul, norm_fourierBasisFun, mul_one])).trans_eq
      (tsum_congr fun h ↦ by rw [norm_mul, norm_fourierBasisFun, mul_one])
  have htend_g : Tendsto (fun s : Finset (Fin d → ℤ) ↦ trigPolyLp s f.coeff) atTop (𝓝 g) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have htend0 : Tendsto (fun s : Finset (Fin d → ℤ) ↦
        (∑' h : Fin d → ℤ, ‖f.coeff h‖) - ∑ h ∈ s, ‖f.coeff h‖) atTop (𝓝 0) := by
      simpa [sub_self] using
        (tendsto_const_nhds (x := ∑' h : Fin d → ℤ, ‖f.coeff h‖)).sub hc.hasSum
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun s ↦ ?_) htend0
    have hC : 0 ≤ (∑' h : Fin d → ℤ, ‖f.coeff h‖) - ∑ h ∈ s, ‖f.coeff h‖ :=
      sub_nonneg.mpr (hc.sum_le_tsum s fun _ _ ↦ norm_nonneg _)
    have hae : ∀ᵐ x ∂μ, ‖(trigPolyLp s f.coeff - g : Lp ℂ 2 μ) x‖ ≤
        (∑' h : Fin d → ℤ, ‖f.coeff h‖) - ∑ h ∈ s, ‖f.coeff h‖ := by
      filter_upwards [Lp.coeFn_sub (trigPolyLp s f.coeff) g, coeFn_trigPolyLp s f.coeff,
        hmem.coeFn_toLp] with x hsub htp hg
      rw [hsub, Pi.sub_apply, htp, hg, norm_sub_rev]; exact hpt_tail s x
    have hbound := Lp.norm_le_of_ae_bound (μ := μ) hC hae
    have hμ1 : (measureUnivNNReal μ : ℝ) = 1 := by simp [measureUnivNNReal]
    rwa [hμ1, Real.one_rpow, one_mul] at hbound
  rw [tendsto_nhds_unique (hasSum_toL2 f) htend_g]; exact hmem.coeFn_toLp

/-- Cube Fourier coefficient recovery `fourierCoeffCube f h = f.coeff h` for `1 / 2 < α` and
`γ_j > 0`. -/
theorem fourierCoeffCube_eq_coeff (hα : 1 / 2 < α) (hγ : ∀ j, 0 < γ j)
    (f : KorobovSpace d α γ) (h : Fin d → ℤ) :
    fourierCoeffCube (f : (Fin d → ℝ) → ℂ) h = f.coeff h := by
  rw [fourierCoeffCube_eq_integral_mul_star]
  have hae : (fun x ↦ f x * star (fourierBasisFun h x)) =ᵐ[volume.restrict (unitCube d)]
      fun x ↦ ⟪(fourierBasisLp h : (Fin d → ℝ) → ℂ) x, (toL2 f : (Fin d → ℝ) → ℂ) x⟫_ℂ := by
    filter_upwards [coeFn_fourierBasisLp h, coeFn_toL2_ae_eq hα hγ f] with x hb hf
    rw [hb, hf, RCLike.inner_apply]; rfl
  rw [integral_congr_ae hae, ← L2.inner_def]
  refine ((hasSum_toL2 f).mapL (innerSL ℂ (fourierBasisLp h))).tsum_eq.symm.trans ?_
  have hterm : (fun k : Fin d → ℤ ↦ (innerSL ℂ (fourierBasisLp h)) (f.coeff k • fourierBasisLp k)) =
      fun k : Fin d → ℤ ↦ if k = h then f.coeff h else 0 := by
    ext k; rw [innerSL_apply_apply, inner_smul_right, inner_fourierBasisLp]
    by_cases hk : k = h
    · subst hk; simp
    · simp [hk, Ne.symm hk]
  rw [hterm, tsum_ite_eq]

/-- Bridge between `∫_{[0, 1]^d} ‖f x - trigPoly A c x‖^2 dx` and `‖toL2 f - trigPolyLp A c‖^2`. -/
theorem integral_unitCube_norm_sub_trigPoly_sq (hα : 1 / 2 < α) (hγ : ∀ j, 0 < γ j)
    (f : KorobovSpace d α γ) (A : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) :
    ∫ x in unitCube d, ‖f x - trigPoly A c x‖ ^ 2 = ‖toL2 f - trigPolyLp A c‖ ^ 2 := by
  let u : Lp ℂ 2 (volume.restrict (unitCube d)) := toL2 f - trigPolyLp A c
  have hu_sq : ‖u‖ ^ 2 = ∫ x in unitCube d, ‖(u : (Fin d → ℝ) → ℂ) x‖ ^ 2 := by
    have hre := InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) u
    rw [L2.inner_def] at hre; rw [hre]
    have hint : Integrable (fun x ↦ ⟪(u : (Fin d → ℝ) → ℂ) x, (u : (Fin d → ℝ) → ℂ) x⟫_ℂ)
        (volume.restrict (unitCube d)) := L2.integrable_inner (𝕜 := ℂ) u u
    change Complex.reCLM (∫ a in unitCube d,
      ⟪(u : (Fin d → ℝ) → ℂ) a, (u : (Fin d → ℝ) → ℂ) a⟫_ℂ) = _
    rw [← Complex.reCLM.integral_comp_comm hint]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ inner_self_eq_norm_sq (𝕜 := ℂ) _)
  rw [hu_sq]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (toL2 f) (trigPolyLp A c), coeFn_toL2_ae_eq hα hγ f,
    coeFn_trigPolyLp A c] with x hsub hf htp
  change ‖f x - trigPoly A c x‖ ^ 2 = ‖(toL2 f - trigPolyLp A c : Lp ℂ 2 _) x‖ ^ 2
  rw [hsub, Pi.sub_apply, hf, htp]

/-- Korobov norm-squared in terms of `fourierCoeffCube` for `1 / 2 < α` and `γ_j > 0`. -/
theorem norm_sq_eq_tsum_fourierCoeffCube (hα : 1 / 2 < α) (hγ : ∀ j, 0 < γ j)
    (f : KorobovSpace d α γ) :
    ‖f‖ ^ 2 =
      ∑' h : Fin d → ℤ,
        ‖fourierCoeffCube (f : (Fin d → ℝ) → ℂ) h‖ ^ 2 * korobovProdWeight α γ h := by
  rw [norm_sq_eq_tsum_coeff]; simp_rw [fourierCoeffCube_eq_coeff hα hγ f]

/-! #### Explicit constructors and RKHS instance -/

/-- Construct an element of `KorobovSpace d α γ` from `c` with `∑_h ‖c h‖^2 r_{2α, γ}(h) < ∞`. -/
noncomputable def ofCoeff (c : (Fin d → ℤ) → ℂ)
    (hc : Summable fun h : Fin d → ℤ ↦ ‖c h‖ ^ 2 * korobovProdWeight α γ h) : KorobovSpace d α γ :=
  ⟨⟨fun h ↦ c h * (Real.sqrt (korobovProdWeight α γ h) : ℂ), memℓp_gen <| hc.congr fun h ↦ by
    rw [show (2 : ℝ≥0∞).toReal = (2 : ℕ) by simp, Real.rpow_natCast, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (korobovProdWeight_pos α γ h).le]⟩⟩

@[simp] lemma coeff_ofCoeff (c : (Fin d → ℤ) → ℂ)
    (hc : Summable fun h : Fin d → ℤ ↦ ‖c h‖ ^ 2 * korobovProdWeight α γ h) (h : Fin d → ℤ) :
    (ofCoeff c hc).coeff h = c h :=
  mul_div_cancel_right₀ (c h) (sqrt_korobovProdWeight_ne_zero h)

/-- Continuous `Int.fract`-invariant Fourier inversion in `KorobovSpace d α γ` (`1 / 2 < α`,
`∀ j, 0 < γ j`): if `g : ℝ^d → ℂ` is continuous, invariant under coordinatewise `Int.fract`, and
has finite Korobov norm, then `ofCoeff (fourierCoeffCube g) hg_sum` agrees pointwise with `g`. -/
theorem ofCoeff_fourierCoeffCube_apply_of_fract (hα : 1 / 2 < α) (hγ : ∀ j, 0 < γ j)
    {g : (Fin d → ℝ) → ℂ} (hg_cont : Continuous g)
    (hg_per : ∀ x, g (fun j ↦ Int.fract (x j)) = g x)
    (hg_sum : Summable fun h : Fin d → ℤ ↦ ‖fourierCoeffCube g h‖ ^ 2 * korobovProdWeight α γ h)
    (x : Fin d → ℝ) :
    ofCoeff (fourierCoeffCube g) hg_sum x = g x :=
  congrFun (eq_of_continuous_fract_fourierCoeffCube_eq
    (continuous_coeFn hα hγ _) hg_cont (apply_fract _) hg_per
    fun h ↦ by rw [fourierCoeffCube_eq_coeff hα hγ, coeff_ofCoeff]) x

/-- Continuous coordinatewise `1`-periodic Fourier inversion in `KorobovSpace d α γ` (`1 / 2 < α`,
`∀ j, 0 < γ j`): if `g : ℝ^d → ℂ` is continuous, satisfies `g(x + m) = g(x)` for all `m ∈ ℤ^d`,
and has finite Korobov norm, then `ofCoeff (fourierCoeffCube g) hg_sum` agrees pointwise with
`g` on all of `ℝ^d`. -/
theorem ofCoeff_fourierCoeffCube_apply (hα : 1 / 2 < α) (hγ : ∀ j, 0 < γ j)
    {g : (Fin d → ℝ) → ℂ} (hg_cont : Continuous g)
    (hg_per : ∀ (x : Fin d → ℝ) (m : Fin d → ℤ), g (x + fun j ↦ (m j : ℝ)) = g x)
    (hg_sum : Summable fun h : Fin d → ℤ ↦ ‖fourierCoeffCube g h‖ ^ 2 * korobovProdWeight α γ h)
    (x : Fin d → ℝ) :
    ofCoeff (fourierCoeffCube g) hg_sum x = g x :=
  congrFun (eq_of_continuous_periodic_fourierCoeffCube_eq
    (continuous_coeFn hα hγ _) hg_cont (apply_add_int _) hg_per
    fun h ↦ by rw [fourierCoeffCube_eq_coeff hα hγ, coeff_ofCoeff]) x

/-- Single-frequency element `x ↦ a * fourierBasisFun h₀ x` in `KorobovSpace d α γ`. -/
noncomputable def singleFreq {d : ℕ} (α : ℝ) (γ : Fin d → ℝ) (h₀ : Fin d → ℤ) (a : ℂ) :
    KorobovSpace d α γ := ⟨lp.single 2 h₀ (a * (Real.sqrt (korobovProdWeight α γ h₀) : ℂ))⟩

@[simp] lemma coeff_singleFreq {d : ℕ} (α : ℝ) (γ : Fin d → ℝ) (h₀ : Fin d → ℤ) (a : ℂ)
    (h : Fin d → ℤ) : (singleFreq α γ h₀ a).coeff h = if h = h₀ then a else 0 := by
  rw [coeff_def, singleFreq, lp.single_apply, Pi.single_apply]
  split_ifs with hh
  · subst hh; exact mul_div_cancel_right₀ a (sqrt_korobovProdWeight_ne_zero h)
  · simp

@[simp] lemma singleFreq_apply {d : ℕ} (α : ℝ) (γ : Fin d → ℝ) (h₀ : Fin d → ℤ) (a : ℂ)
    (x : Fin d → ℝ) : singleFreq α γ h₀ a x = a * fourierBasisFun h₀ x := by
  rw [apply_eq_tsum]
  have hterm : (fun h : Fin d → ℤ ↦ (singleFreq α γ h₀ a).coeff h * fourierBasisFun h x) =
      fun h : Fin d → ℤ ↦ if h = h₀ then a * fourierBasisFun h₀ x else 0 := by
    ext h; rw [coeff_singleFreq]; split_ifs with hh <;> simp [hh]
  rw [hterm, tsum_ite_eq]

/-- Exact squared Korobov norm `‖singleFreq α γ h₀ a‖^2 = ‖a‖^2 r_{2α, γ}(h₀)`. -/
theorem norm_singleFreq_sq {d : ℕ} (α : ℝ) (γ : Fin d → ℝ) (h₀ : Fin d → ℤ) (a : ℂ) :
    ‖singleFreq α γ h₀ a‖ ^ 2 = ‖a‖ ^ 2 * korobovProdWeight α γ h₀ := by
  rw [norm_eq_norm_toWeightedLp, singleFreq, lp.norm_single (by norm_num), norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (korobovProdWeight_pos α γ h₀).le]

lemma evalFun_smul (c : ℂ) (f : KorobovSpace d α γ) : evalFun (c • f) = c • evalFun f := by
  ext x; simp only [evalFun_def, Pi.smul_apply, coeff_smul, mul_assoc, smul_eq_mul]
  exact tsum_mul_left

lemma evalFun_add (hα : 1 / 2 < α) (hγ : ∀ j, 0 < γ j) (f g : KorobovSpace d α γ) :
    evalFun (f + g) = evalFun f + evalFun g := by
  ext x; simp only [evalFun_def, Pi.add_apply, coeff_add, add_mul]
  exact (Summable.of_norm_bounded (summable_norm_coeff hα hγ f) fun h ↦ by
      rw [norm_mul, norm_fourierBasisFun, mul_one]).tsum_add
    (Summable.of_norm_bounded (summable_norm_coeff hα hγ g) fun h ↦ by
      rw [norm_mul, norm_fourierBasisFun, mul_one])

lemma continuous_evalFun (hα : 1 / 2 < α) (hγ : ∀ j, 0 < γ j) :
    Continuous (evalFun (d := d) (α := α) (γ := γ)) := by
  refine continuous_pi fun x ↦ ?_
  let Lx : KorobovSpace d α γ →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ evalFun f x,
        map_add' := fun f g ↦ congrFun (evalFun_add hα hγ f g) x,
        map_smul' := fun c f ↦ congrFun (evalFun_smul c f) x }
      (Real.sqrt (∑' h : Fin d → ℤ, (korobovProdWeight α γ h)⁻¹))
      (fun f ↦ by
        have hnorm : ‖evalFun f x‖ ≤ ∑' h : Fin d → ℤ, ‖f.coeff h‖ :=
          (norm_tsum_le_tsum_norm ((summable_norm_coeff hα hγ f).congr fun h ↦ by
            rw [norm_mul, norm_fourierBasisFun, mul_one])).trans_eq
            (tsum_congr fun h ↦ by rw [norm_mul, norm_fourierBasisFun, mul_one])
        have hnn : 0 ≤ ∑' h : Fin d → ℤ, (korobovProdWeight α γ h)⁻¹ :=
          tsum_nonneg fun h ↦ inv_nonneg.mpr (korobovProdWeight_pos α γ h).le
        refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg f))
        rw [mul_pow, Real.sq_sqrt hnn, mul_comm]
        exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans
          (tsum_norm_coeff_sq_le hα hγ f))
  exact Lx.continuous

/-- Reproducing kernel section `K(·, x) ∈ KorobovSpace d α γ`. -/
noncomputable def kerSection (hα : 1 / 2 < α) (hγ : ∀ j, 0 < γ j) (x : Fin d → ℝ) :
    KorobovSpace d α γ :=
  ofCoeff (fun h ↦ star (fourierBasisFun h x) / (korobovProdWeight α γ h : ℂ)) <|
    (summable_inv_korobovProdWeight hα hγ).congr fun h ↦ by
      have hw : 0 < korobovProdWeight α γ h := korobovProdWeight_pos α γ h
      rw [norm_div, norm_star, norm_fourierBasisFun, Complex.norm_real,
        Real.norm_of_nonneg hw.le, div_pow, one_pow]; field_simp [hw.ne']

/-- Reproducing property `⟪kerSection hα hγ x, f⟫ = f x` of `KorobovSpace.kerSection`. -/
theorem inner_kerSection (hα : 1 / 2 < α) (hγ : ∀ j, 0 < γ j) (x : Fin d → ℝ)
    (f : KorobovSpace d α γ) : ⟪kerSection hα hγ x, f⟫_ℂ = f x := by
  rw [inner_eq_tsum_coeff, apply_eq_tsum]
  refine tsum_congr fun h ↦ ?_
  have hw0 : (korobovProdWeight α γ h : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (korobovProdWeight_pos α γ h).ne'
  simp only [kerSection, coeff_ofCoeff]
  change (starRingEnd ℂ) (star (fourierBasisFun h x) / (korobovProdWeight α γ h : ℂ)) *
      f.coeff h * (korobovProdWeight α γ h : ℂ) = f.coeff h * fourierBasisFun h x
  rw [map_div₀, Complex.conj_ofReal, show (starRingEnd ℂ) (star (fourierBasisFun h x)) =
    fourierBasisFun h x from star_star _]; field_simp [hw0]

/-- Squared Korobov norm `‖K_{d, α, γ}(·, y)‖^2 = ∑_{h ∈ ℤ^d} r_{2α, γ}(h)⁻¹` of a kernel
section. -/
theorem norm_kerSection_sq (hα : 1 / 2 < α) (hγ : ∀ j, 0 < γ j) (y : Fin d → ℝ) :
    ‖kerSection hα hγ y‖ ^ 2 = ∑' h : Fin d → ℤ, (korobovProdWeight α γ h)⁻¹ := by
  rw [norm_sq_eq_tsum_coeff]
  refine tsum_congr fun h ↦ ?_
  have hw : 0 < korobovProdWeight α γ h := korobovProdWeight_pos α γ h
  simp only [kerSection, coeff_ofCoeff]
  rw [norm_div, norm_star, norm_fourierBasisFun, Complex.norm_real, Real.norm_of_nonneg hw.le,
    div_pow, one_pow]
  field_simp [hw.ne']

end AlgebraicAndHilbert

section RKHSInstance

/-- Canonical `RKHS` instance on `KorobovSpace d α γ` for `1 / 2 < α` and `∀ j, 0 < γ j`, whose
underlying evaluation coercion is definitionally `KorobovSpace.evalFun`. -/
noncomputable instance instRKHS (d : ℕ) (α : ℝ) (γ : Fin d → ℝ)
    [hα : Fact (1 / 2 < α)] [hγ : Fact (∀ j, 0 < γ j)] :
    RKHS ℂ (KorobovSpace d α γ) (Fin d → ℝ) ℂ where
  coeCLM :=
    { toFun := evalFun, map_add' := evalFun_add hα.out hγ.out, map_smul' := evalFun_smul,
      cont := continuous_evalFun hα.out hγ.out }
  coeCLM_injective := fun f g hfg ↦ ext_coeff fun h ↦ by
    rw [← fourierCoeffCube_eq_coeff hα.out hγ.out f h,
      ← fourierCoeffCube_eq_coeff hα.out hγ.out g h]
    exact congrArg (fun u ↦ fourierCoeffCube u h) hfg

/-- Identification of `RKHS.kerFun (KorobovSpace d α γ) x 1` with `KorobovSpace.kerSection`. -/
theorem kerFun_one (d : ℕ) (α : ℝ) (γ : Fin d → ℝ)
    [hα : Fact (1 / 2 < α)] [hγ : Fact (∀ j, 0 < γ j)] (x : Fin d → ℝ) :
    RKHS.kerFun (KorobovSpace d α γ) x 1 = kerSection hα.out hγ.out x := by
  refine ext_inner_right ℂ fun f ↦ ?_
  rw [RKHS.kerFun_inner, RCLike.inner_apply, map_one, mul_one, inner_kerSection]; rfl

/-- Closed-form Fourier series of the Korobov reproducing kernel. -/
theorem kernel_eq_tsum (d : ℕ) (α : ℝ) (γ : Fin d → ℝ)
    [hα : Fact (1 / 2 < α)] [hγ : Fact (∀ j, 0 < γ j)] (x y : Fin d → ℝ) :
    RKHS.kernel (KorobovSpace d α γ) x y 1 =
      ∑' h : Fin d → ℤ, fourierBasisFun h (x - y) / (korobovProdWeight α γ h : ℂ) := by
  rw [← RKHS.kerFun_apply, kerFun_one]; change (kerSection hα.out hγ.out y : (Fin d → ℝ) → ℂ) x = _
  rw [apply_eq_tsum]; exact tsum_congr fun h ↦ by
    simp only [kerSection, coeff_ofCoeff, fourierBasisFun_sub]; ring

/-- Diagonal identity `K_{d, α, γ}(y, y) = ∑_{h ∈ ℤ^d} r_{2α, γ}(h)⁻¹` for the Korobov reproducing
kernel. -/
theorem kernel_diag (d : ℕ) (α : ℝ) (γ : Fin d → ℝ)
    [hα : Fact (1 / 2 < α)] [hγ : Fact (∀ j, 0 < γ j)] (y : Fin d → ℝ) :
    RKHS.kernel (KorobovSpace d α γ) y y 1 =
      ((∑' h : Fin d → ℤ, (korobovProdWeight α γ h)⁻¹ : ℝ) : ℂ) := by
  rw [kernel_eq_tsum, sub_self, Complex.ofReal_tsum]
  refine tsum_congr fun h ↦ ?_
  have hf0 : fourierBasisFun h (0 : Fin d → ℝ) = 1 := by simp [fourierBasisFun_def]
  rw [hf0, one_div, Complex.ofReal_inv]

end RKHSInstance

end KorobovSpace

/-! ### 4. Hyperbolic cross frequency index sets and cardinality bounds -/

/-- Weighted hyperbolic cross frequency index set
`𝒜_d(L) = {h ∈ ℤ^d : r_{2α, γ}(h) ≤ L^{2α}}`. -/
noncomputable def korobovHyperbolicCross {d : ℕ} (α : ℝ) (γ : Fin d → ℝ) (L : ℝ) :
    Finset (Fin d → ℤ) :=
  let B : Fin d → ℤ := fun j ↦ ↑⌊(max (L ^ (2 * α)) 0 * max (γ j) 0) ^ (1 / (2 * α))⌋₊
  @Finset.filter (Fin d → ℤ) (fun h ↦ korobovProdWeight α γ h ≤ L ^ (2 * α)) (Classical.decPred _)
    (Fintype.piFinset fun j : Fin d ↦ Finset.Icc (-B j) (B j))

lemma korobovHyperbolicCross_def {d : ℕ} (α : ℝ) (γ : Fin d → ℝ) (L : ℝ) :
    korobovHyperbolicCross α γ L =
      let B : Fin d → ℤ := fun j ↦ ↑⌊(max (L ^ (2 * α)) 0 * max (γ j) 0) ^ (1 / (2 * α))⌋₊
      @Finset.filter (Fin d → ℤ) (fun h ↦ korobovProdWeight α γ h ≤ L ^ (2 * α))
        (Classical.decPred _)
        (Fintype.piFinset fun j : Fin d ↦ Finset.Icc (-B j) (B j)) := rfl

/-- Exact membership equivalence for `korobovHyperbolicCross α γ L` (`0 < α`, `γ_j > 0`). -/
@[simp, grind =]
theorem mem_korobovHyperbolicCross {d : ℕ} {α : ℝ} (hα : 0 < α) {γ : Fin d → ℝ}
    (hγ : ∀ j, 0 < γ j) {L : ℝ} {h : Fin d → ℤ} :
    h ∈ korobovHyperbolicCross α γ L ↔ korobovProdWeight α γ h ≤ L ^ (2 * α) := by
  classical
  unfold korobovHyperbolicCross
  convert Finset.mem_filter.trans (and_iff_right_of_imp ?_)
  intro hh; rw [Fintype.mem_piFinset]; intro j
  have hL0 : 0 ≤ L ^ (2 * α) := zero_le_one.trans ((one_le_korobovProdWeight α γ h).trans hh)
  have hfactor : |(h j : ℝ)| ^ (2 * α) / γ j ≤ korobovProdWeight α γ h :=
    Finset.le_prod_max_one (Finset.mem_univ j) (fun i ↦ |(h i : ℝ)| ^ (2 * α) / γ i)
  have hj_pow : |(h j : ℝ)| ^ (2 * α) ≤ L ^ (2 * α) * γ j :=
    (div_le_iff₀ (hγ j)).mp (hfactor.trans hh)
  have h2α : 0 < 2 * α := mul_pos two_pos hα
  have hj_abs : |(h j : ℝ)| ≤ (L ^ (2 * α) * γ j) ^ (1 / (2 * α)) := by
    have hr := Real.rpow_le_rpow (by positivity) hj_pow (by positivity : 0 ≤ 1 / (2 * α))
    rwa [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel h2α.ne', Real.rpow_one] at hr
  have hnat : (h j).natAbs ≤ ⌊(max (L ^ (2 * α)) 0 * max (γ j) 0) ^ (1 / (2 * α))⌋₊ := by
    refine Nat.le_floor ?_
    rw [show (((h j).natAbs : ℕ) : ℝ) = |(h j : ℝ)| by simp, max_eq_left hL0, max_eq_left (hγ j).le]
    exact hj_abs
  have habs_int : |h j| ≤ ↑⌊(max (L ^ (2 * α)) 0 * max (γ j) 0) ^ (1 / (2 * α))⌋₊ := by
    rw [← Int.natCast_natAbs]; exact_mod_cast hnat
  exact Finset.mem_Icc.mpr (abs_le.mp habs_int)

/-- For `1 ≤ L`, the zero frequency belongs to `korobovHyperbolicCross α γ L`. -/
theorem zero_mem_korobovHyperbolicCross {d : ℕ} {α : ℝ} (hα : 0 < α) {γ : Fin d → ℝ}
    (hγ : ∀ j, 0 < γ j) {L : ℝ} (hL : 1 ≤ L) :
    (0 : Fin d → ℤ) ∈ korobovHyperbolicCross α γ L := by
  rw [mem_korobovHyperbolicCross hα hγ, korobovProdWeight_zero hα]
  exact Real.one_le_rpow hL (by positivity)

/-- Sharp real coordinate bound `|h_j| ≤ L` for `h ∈ korobovHyperbolicCross α γ L` when
`γ_j ∈ (0, 1]` and `0 ≤ L`. -/
theorem abs_coord_le_of_mem_korobovHyperbolicCross {d : ℕ} {α : ℝ} (hα : 0 < α)
    {γ : Fin d → ℝ} (hγ : ∀ j, γ j ∈ Set.Ioc 0 1) {L : ℝ} (hL : 0 ≤ L)
    {h : Fin d → ℤ} (hh : h ∈ korobovHyperbolicCross α γ L) (j : Fin d) : |(h j : ℝ)| ≤ L := by
  have hh' := (mem_korobovHyperbolicCross hα (fun i ↦ (hγ i).1)).mp hh
  have h2α : 0 < 2 * α := mul_pos two_pos hα
  have hfactor : |(h j : ℝ)| ^ (2 * α) / γ j ≤ korobovProdWeight α γ h :=
    Finset.le_prod_max_one (Finset.mem_univ j) (fun i ↦ |(h i : ℝ)| ^ (2 * α) / γ i)
  have hj_pow : |(h j : ℝ)| ^ (2 * α) ≤ L ^ (2 * α) :=
    calc |(h j : ℝ)| ^ (2 * α) ≤ korobovProdWeight α γ h * γ j := (div_le_iff₀ (hγ j).1).mp hfactor
      _ ≤ L ^ (2 * α) * 1 := mul_le_mul hh' (hγ j).2 (hγ j).1.le (Real.rpow_nonneg hL _)
      _ = L ^ (2 * α) := mul_one _
  by_contra hgt; push Not at hgt
  exact hj_pow.not_gt (Real.rpow_lt_rpow hL hgt h2α)

/-- Integer floor coordinate bound `|h_j| ≤ ⌊L⌋₊` for `h ∈ korobovHyperbolicCross α γ L` when
`γ_j ∈ (0, 1]` and `0 ≤ L`. -/
theorem abs_coord_le_floor_of_mem_korobovHyperbolicCross {d : ℕ} {α : ℝ} (hα : 0 < α)
    {γ : Fin d → ℝ} (hγ : ∀ j, γ j ∈ Set.Ioc 0 1) {L : ℝ} (hL : 0 ≤ L)
    {h : Fin d → ℤ} (hh : h ∈ korobovHyperbolicCross α γ L) (j : Fin d) :
    |h j| ≤ (⌊L⌋₊ : ℤ) := by
  have hnat : (h j).natAbs ≤ ⌊L⌋₊ := Nat.le_floor
    (by simpa [Int.cast_abs] using abs_coord_le_of_mem_korobovHyperbolicCross hα hγ hL hh j)
  rw [← Int.natCast_natAbs]; exact_mod_cast hnat

/-- Inclusion `𝒜_d(L) ⊆ {-⌊L⌋₊, ..., ⌊L⌋₊}^d` of the weighted hyperbolic cross into the symmetric
integer box of half-width `⌊L⌋₊` when `γ_j ∈ (0, 1]` and `0 ≤ L`. -/
theorem korobovHyperbolicCross_subset_piFinset_Icc_floor {d : ℕ} {α : ℝ} (hα : 0 < α)
    {γ : Fin d → ℝ} (hγ : ∀ j, γ j ∈ Set.Ioc 0 1) {L : ℝ} (hL : 0 ≤ L) :
    korobovHyperbolicCross α γ L ⊆
      Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(⌊L⌋₊ : ℤ)) (⌊L⌋₊ : ℤ) :=
  fun _ hh ↦ Fintype.mem_piFinset.mpr fun j ↦
    Finset.mem_Icc.mpr (abs_le.mp (abs_coord_le_floor_of_mem_korobovHyperbolicCross hα hγ hL hh j))

/-- Coordinate bound `|h_j| < B` for `h ∈ korobovHyperbolicCross α γ L`, `γ_j ∈ (0, 1]`, `L < B`. -/
theorem abs_coord_lt_of_mem_korobovHyperbolicCross {d : ℕ} {α : ℝ} (hα : 0 < α)
    {γ : Fin d → ℝ} (hγ : ∀ j, γ j ∈ Set.Ioc 0 1) {L B : ℝ} (hL : 0 ≤ L) (hLB : L < B)
    {h : Fin d → ℤ} (hh : h ∈ korobovHyperbolicCross α γ L) (j : Fin d) : |(h j : ℝ)| < B :=
  (abs_coord_le_of_mem_korobovHyperbolicCross hα hγ hL hh j).trans_lt hLB

private def nzIcc (N : ℕ) : Finset ℤ := (Finset.Icc (-(N : ℤ)) N).erase 0

private lemma nzIcc_eq_biUnion (N : ℕ) :
    nzIcc N = (Finset.Icc 1 N).biUnion (fun n : ℕ ↦ {(n : ℤ), -(n : ℤ)}) := by
  ext z; simp only [nzIcc, Finset.mem_erase, Finset.mem_Icc, Finset.mem_biUnion, Finset.mem_insert,
    Finset.mem_singleton]
  exact ⟨fun ⟨hz0, _, _⟩ ↦ ⟨z.natAbs, ⟨Int.natAbs_pos.mpr hz0, by omega⟩, by omega⟩,
    by rintro ⟨n, ⟨_, _⟩, rfl | rfl⟩ <;> omega⟩

private lemma pairwiseDisjoint_pair_Icc (N : ℕ) :
    ((Finset.Icc 1 N : Set ℕ)).PairwiseDisjoint (fun n : ℕ ↦ ({(n : ℤ), -(n : ℤ)} : Finset ℤ)) := by
  intro m hm n hn hmn
  simp only [Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton]
  have hm1 := (Finset.mem_Icc.mp hm).1; have hn1 := (Finset.mem_Icc.mp hn).1
  rintro x (hx1 | hx1) (hx2 | hx2) <;> omega

private lemma card_nzIcc (N : ℕ) : (nzIcc N).card = 2 * N := by
  rw [nzIcc_eq_biUnion, Finset.card_biUnion (pairwiseDisjoint_pair_Icc N)]
  have h : ∀ n ∈ Finset.Icc 1 N, ({(n : ℤ), -(n : ℤ)} : Finset ℤ).card = 2 := fun n hn ↦
    Finset.card_pair (by have := (Finset.mem_Icc.mp hn).1; omega)
  rw [Finset.sum_congr rfl h, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul,
    mul_comm]

private lemma sum_nzIcc_natAbs (N : ℕ) (F : ℕ → ℝ) :
    ∑ z ∈ nzIcc N, F z.natAbs = 2 * ∑ n ∈ Finset.Icc 1 N, F n := by
  rw [nzIcc_eq_biUnion, Finset.sum_biUnion (pairwiseDisjoint_pair_Icc N), Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn1 := (Finset.mem_Icc.mp hn).1
  rw [Finset.sum_pair (by omega : (n : ℤ) ≠ -(n : ℤ)), Int.natAbs_neg, Int.natAbs_natCast, two_mul]

private noncomputable def signedCross {d : ℕ} (u : Finset (Fin d)) (K : ℝ) : Finset (Fin d → ℤ) :=
  @Finset.filter (Fin d → ℤ) (fun h ↦ ∏ j ∈ u, |(h j : ℝ)| ≤ K) (Classical.decPred _)
    (Fintype.piFinset fun j : Fin d ↦ if j ∈ u then nzIcc ⌊K⌋₊ else {0})

private lemma mem_signedCross {d : ℕ} {u : Finset (Fin d)} {K : ℝ} {h : Fin d → ℤ} :
    h ∈ signedCross u K ↔ (∀ j, h j ≠ 0 ↔ j ∈ u) ∧ ∏ j ∈ u, |(h j : ℝ)| ≤ K := by
  classical
  unfold signedCross; convert Finset.mem_filter.trans ?_; rw [Fintype.mem_piFinset]
  refine ⟨fun ⟨hbox, hprod⟩ ↦ ⟨fun j ↦ ?_, hprod⟩, fun ⟨hsupp, hprod⟩ ↦ ⟨fun j ↦ ?_, hprod⟩⟩
  · specialize hbox j; by_cases hj : j ∈ u <;> simp_all [nzIcc]
  · by_cases hj : j ∈ u
    · simp only [hj, ↓reduceIte, nzIcc, Finset.mem_erase, Finset.mem_Icc]
      have hle_K : |(h j : ℝ)| ≤ K :=
        ((Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.singleton_subset_iff.mpr hj)
          (fun _ _ ↦ abs_nonneg _) fun i hi _ ↦ by
            exact_mod_cast Int.one_le_abs ((hsupp i).mpr hi)).trans' (by simp)).trans hprod
      have hnat : (h j).natAbs ≤ ⌊K⌋₊ := Nat.le_floor (by simpa [Int.cast_abs] using hle_K)
      have habs : |h j| ≤ (⌊K⌋₊ : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hnat
      exact ⟨(hsupp j).mpr hj, abs_le.mp habs⟩
    · simp [hj, Decidable.not_imp_comm.mp (hsupp j).mp hj]

private lemma card_signedCross_insert {d : ℕ} {j₀ : Fin d} {s : Finset (Fin d)} (hj₀ : j₀ ∉ s)
    (K : ℝ) :
    (signedCross (insert j₀ s) K).card =
      ∑ z ∈ nzIcc ⌊K⌋₊, (signedCross s (K / ((z.natAbs : ℕ) : ℝ))).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := fun h : Fin d → ℤ ↦ h j₀) (t := nzIcc ⌊K⌋₊)]
  · refine Finset.sum_congr rfl fun z hz ↦ ?_
    obtain ⟨hz0, _⟩ := Finset.mem_erase.mp hz
    have hz_pos : (0 : ℝ) < |(z : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hz0)
    refine Finset.card_bij (fun h _ ↦ Function.update h j₀ 0) ?_ ?_ ?_
    · intro h hh
      obtain ⟨hhC, hzj⟩ := Finset.mem_filter.mp hh
      obtain ⟨hsupp, hprod⟩ := mem_signedCross.mp hhC
      rw [Finset.prod_insert hj₀, hzj] at hprod
      refine mem_signedCross.mpr ⟨fun j ↦ ?_, ?_⟩
      · by_cases hj : j = j₀
        · subst hj; simp [hj₀]
        · simp [hsupp j, hj]
      · have hpeq : (∏ j ∈ s, |(Function.update h j₀ 0 j : ℝ)|) = ∏ j ∈ s, |(h j : ℝ)| :=
          Finset.prod_congr rfl fun j hj ↦ by
            rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hj₀)]
        rw [hpeq, show ((z.natAbs : ℕ) : ℝ) = |(z : ℝ)| by simp, le_div_iff₀ hz_pos, mul_comm]
        exact hprod
    · intro h₁ hh₁ h₂ hh₂ heq
      obtain ⟨_, hz₁⟩ := Finset.mem_filter.mp hh₁; obtain ⟨_, hz₂⟩ := Finset.mem_filter.mp hh₂
      ext j; by_cases hj : j = j₀
      · subst hj; exact hz₁.trans hz₂.symm
      · simpa [Function.update_of_ne hj] using congrFun heq j
    · intro h' hh'
      obtain ⟨hsupp', hprod'⟩ := mem_signedCross.mp hh'
      refine ⟨Function.update h' j₀ z, Finset.mem_filter.mpr ⟨mem_signedCross.mpr ⟨fun j ↦ ?_, ?_⟩,
        Function.update_self j₀ z h'⟩, funext fun j ↦ ?_⟩
      · by_cases hj : j = j₀
        · subst hj; simp [hz0]
        · simp [hsupp' j, hj]
      · rw [Finset.prod_insert hj₀, Function.update_self]
        have hpeq : (∏ j ∈ s, |(Function.update h' j₀ z j : ℝ)|) = ∏ j ∈ s, |(h' j : ℝ)| :=
          Finset.prod_congr rfl fun j hj ↦ by
            rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hj₀)]
        rw [hpeq, mul_comm, ← le_div_iff₀ hz_pos]; simpa using hprod'
      · by_cases hj : j = j₀
        · subst hj; simp only [Function.update_self]
          exact (Decidable.not_imp_comm.mp (hsupp' j).mp hj₀).symm
        · simp [hj]
  · intro h hh
    obtain ⟨hsupp, hprod⟩ := mem_signedCross.mp hh
    rw [Finset.prod_insert hj₀] at hprod
    have hz0 : h j₀ ≠ 0 := (hsupp j₀).mpr (Finset.mem_insert_self j₀ s)
    have hz_pos : (0 : ℝ) < |(h j₀ : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hz0)
    have hs_one : (1 : ℝ) ≤ ∏ j ∈ s, |(h j : ℝ)| :=
      Finset.one_le_prod₀ fun j hj ↦ by
        exact_mod_cast Int.one_le_abs ((hsupp j).mpr (Finset.mem_insert_of_mem hj))
    have hnat : (h j₀).natAbs ≤ ⌊K⌋₊ :=
      Nat.le_floor (by simpa using (le_mul_of_one_le_right hz_pos.le hs_one).trans hprod)
    have habs : |h j₀| ≤ (⌊K⌋₊ : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hnat
    exact Finset.mem_erase.mpr ⟨hz0, Finset.mem_Icc.mpr (abs_le.mp habs)⟩

private lemma card_signedCross_le {d : ℕ} {u : Finset (Fin d)} (hu : u.Nonempty) {K : ℝ}
    (hK : 0 ≤ K) {q : ℝ} (hq : 1 ≤ q) :
    ((signedCross u K).card : ℝ) ≤
      (2 : ℝ) ^ u.card * K ^ q * (partialZeta ⌊K⌋₊ q) ^ (u.card - 1) := by
  classical
  induction u using Finset.induction_on generalizing K with
  | empty => exact absurd hu Finset.not_nonempty_empty
  | insert j₀ s hj₀ ih =>
    rcases lt_or_ge K 1 with hK1 | hK1
    · have hempty : signedCross (insert j₀ s) K = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro h hh
        obtain ⟨hsupp, hprod⟩ := mem_signedCross.mp hh
        linarith [Finset.one_le_prod₀ (s := insert j₀ s) (f := fun j ↦ |(h j : ℝ)|)
          fun j hj ↦ by exact_mod_cast Int.one_le_abs ((hsupp j).mpr hj)]
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      have hpz0 : 0 ≤ partialZeta ⌊K⌋₊ q := by
        rw [partialZeta_def]; exact Finset.sum_nonneg fun _ _ ↦ by positivity
      exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hK q)) (pow_nonneg hpz0 _)
    · rw [card_signedCross_insert hj₀ K, Nat.cast_sum, sum_nzIcc_natAbs ⌊K⌋₊
        (fun n ↦ ((signedCross s (K / (n : ℝ))).card : ℝ)), Finset.card_insert_of_notMem hj₀,
        Nat.add_sub_cancel]
      rcases s.eq_empty_or_nonempty with rfl | hs_ne
      · have hcard0 : ∀ n ∈ Finset.Icc 1 ⌊K⌋₊,
            (signedCross (∅ : Finset (Fin d)) (K / (n : ℝ))).card = 1 := fun n hn ↦ by
          have hn_le : (n : ℝ) ≤ K :=
            (by exact_mod_cast (Finset.mem_Icc.mp hn).2 : (n : ℝ) ≤ ⌊K⌋₊).trans (Nat.floor_le hK)
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
          have heq0 : signedCross (∅ : Finset (Fin d)) (K / (n : ℝ)) = {0} := by
            ext h; simp [mem_signedCross, funext_iff, (one_le_div hn_pos).mpr hn_le]
          rw [heq0, Finset.card_singleton]
        have hsum1 : ∑ n ∈ Finset.Icc 1 ⌊K⌋₊,
            ((signedCross (∅ : Finset (Fin d)) (K / (n : ℝ))).card : ℝ) = (⌊K⌋₊ : ℝ) := by
          rw [Finset.sum_congr rfl fun n hn ↦ by rw [hcard0 n hn, Nat.cast_one]]
          simp [Nat.card_Icc]
        rw [hsum1, Finset.card_empty, zero_add, pow_zero, pow_one, mul_one]
        exact mul_le_mul_of_nonneg_left ((Nat.floor_le hK).trans
          ((Real.rpow_one K).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hK1 hq))) zero_le_two
      · have hs_card : s.card - 1 + 1 = s.card :=
          Nat.sub_add_cancel (Finset.Nonempty.card_pos hs_ne)
        calc 2 * ∑ n ∈ Finset.Icc 1 ⌊K⌋₊, ((signedCross s (K / (n : ℝ))).card : ℝ)
            ≤ 2 * ∑ n ∈ Finset.Icc 1 ⌊K⌋₊, (2 : ℝ) ^ s.card * (K / (n : ℝ)) ^ q *
                (partialZeta ⌊K / (n : ℝ)⌋₊ q) ^ (s.card - 1) :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun n _ ↦ ih hs_ne (div_nonneg hK (by positivity))) zero_le_two
          _ ≤ 2 * ∑ n ∈ Finset.Icc 1 ⌊K⌋₊, (2 : ℝ) ^ s.card * (K ^ q * (n : ℝ) ^ (-q)) *
                (partialZeta ⌊K⌋₊ q) ^ (s.card - 1) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n hn ↦ ?_) zero_le_two
              have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
              have hn0 : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans_le hn1
              have hpz : partialZeta ⌊K / (n : ℝ)⌋₊ q ≤ partialZeta ⌊K⌋₊ q :=
                partialZeta_mono_nat (Nat.floor_mono (div_le_self hK hn1)) q
              have hpz_nn : 0 ≤ partialZeta ⌊K / (n : ℝ)⌋₊ q := by
                rw [partialZeta_def]; exact Finset.sum_nonneg fun _ _ ↦ by positivity
              rw [Real.div_rpow hK hn0.le, div_eq_mul_inv, Real.rpow_neg hn0.le]
              exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpz_nn hpz _) (by positivity)
          _ = (2 : ℝ) ^ (s.card + 1) * K ^ q * (partialZeta ⌊K⌋₊ q) ^ s.card := by
              simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, ← partialZeta_def]
              have hp : (partialZeta ⌊K⌋₊ q) ^ s.card =
                  partialZeta ⌊K⌋₊ q * (partialZeta ⌊K⌋₊ q) ^ (s.card - 1) := by
                conv_lhs => rw [← hs_card, pow_succ']
              rw [pow_succ' (2 : ℝ) s.card, hp]; ring

private lemma filter_support_eq_signedCross {d : ℕ} {α : ℝ} (hα : 0 < α)
    {γ : Fin d → ℝ} (hγ : ∀ j, γ j ∈ Set.Ioc 0 1) {L : ℝ} (hL : 0 ≤ L) (u : Finset (Fin d)) :
    (korobovHyperbolicCross α γ L).filter
        (fun h : Fin d → ℤ ↦ (Finset.univ.filter fun j ↦ h j ≠ 0) = u) =
      signedCross u (L * ∏ j ∈ u, (γ j) ^ (1 / (2 * α))) := by
  classical
  let β : Fin d → ℝ := fun j ↦ (γ j) ^ (1 / (2 * α))
  have hβ_pos : ∀ j, 0 < β j := fun j ↦ Real.rpow_pos_of_pos (hγ j).1 _
  have hβ_le : ∀ j, β j ≤ 1 := fun j ↦ Real.rpow_le_one (hγ j).1.le (hγ j).2 (by positivity)
  have h2α : 0 < 2 * α := mul_pos two_pos hα
  ext h; rw [Finset.mem_filter, mem_signedCross, and_comm,
    show ((Finset.univ.filter fun j ↦ h j ≠ 0) = u) ↔ ∀ j, h j ≠ 0 ↔ j ∈ u by simp [Finset.ext_iff]]
  refine and_congr_right fun hsupp ↦ ?_
  rw [mem_korobovHyperbolicCross hα (fun j ↦ (hγ j).1)]
  have hrpow_iff : korobovProdWeight α γ h ≤ L ^ (2 * α) ↔
      (korobovProdWeight α γ h) ^ (1 / (2 * α)) ≤ L :=
    ⟨fun hle ↦ by
      have h1 := Real.rpow_le_rpow (korobovProdWeight_pos α γ h).le hle
        (by positivity : 0 ≤ 1 / (2 * α))
      rwa [← Real.rpow_mul hL, mul_one_div_cancel h2α.ne', Real.rpow_one] at h1,
     fun hle ↦ by
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (korobovProdWeight_pos α γ h).le _) hle h2α.le
      rwa [← Real.rpow_mul (korobovProdWeight_pos α γ h).le, one_div_mul_cancel h2α.ne',
        Real.rpow_one] at h1⟩
  rw [hrpow_iff, korobovProdWeight_rpow_inv_two_mul hα (fun j ↦ (hγ j).1) h]
  have hw_eq : korobovProdWeight (1 / 2) β h = (∏ j ∈ u, |(h j : ℝ)|) / ∏ j ∈ u, β j := by
    rw [korobovProdWeight_def, ← Finset.prod_subset (Finset.subset_univ u)]
    · rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [show (2 : ℝ) * (1 / 2) = 1 by ring, Real.rpow_one]
      exact max_eq_left ((one_le_div (hβ_pos j)).mpr
        ((hβ_le j).trans (by exact_mod_cast Int.one_le_abs ((hsupp j).mpr hj))))
    · intro j _ hjnot; simp [Decidable.not_imp_comm.mp (hsupp j).mp hjnot]
  rw [hw_eq, div_le_iff₀ (Finset.prod_pos fun j _ ↦ hβ_pos j)]

/-- Nonempty-support sum bound on `|𝒜_d(L)| - 1` in terms of `partialZeta ⌊L⌋₊ q` for `1 ≤ q`. -/
theorem card_korobovHyperbolicCross_sub_one_le_sum_partialZeta {d : ℕ} {α : ℝ} (hα : 0 < α)
    {γ : Fin d → ℝ} (hγ : ∀ j, γ j ∈ Set.Ioc 0 1) {L : ℝ} (hL : 1 ≤ L) {q : ℝ} (hq : 1 ≤ q) :
    ((korobovHyperbolicCross α γ L).card : ℝ) - 1 ≤
      ∑ u ∈ (Finset.univ : Finset (Fin d)).powerset.erase ∅,
        (2 : ℝ) ^ u.card * L ^ q * (partialZeta ⌊L⌋₊ q) ^ (u.card - 1) *
          ∏ j ∈ u, (γ j) ^ (q / (2 * α)) := by
  classical
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  let supp : (Fin d → ℤ) → Finset (Fin d) := fun h ↦ Finset.univ.filter fun j ↦ h j ≠ 0
  have hpart : (korobovHyperbolicCross α γ L).card =
      ∑ u ∈ (Finset.univ : Finset (Fin d)).powerset,
        ((korobovHyperbolicCross α γ L).filter fun h ↦ supp h = u).card :=
    Finset.card_eq_sum_card_fiberwise fun h _ ↦ Finset.mem_powerset.mpr (Finset.subset_univ _)
  have hempty_card : ((korobovHyperbolicCross α γ L).filter fun h ↦ supp h = ∅).card = 1 := by
    have heq0 : ((korobovHyperbolicCross α γ L).filter fun h ↦ supp h = ∅) = {0} := by
      ext h; simp only [Finset.mem_filter, Finset.mem_singleton, supp, Finset.filter_eq_empty_iff,
        Finset.mem_univ, forall_true_left, Classical.not_not]
      exact ⟨fun ⟨_, hz⟩ ↦ funext hz, fun hz ↦ ⟨hz ▸ zero_mem_korobovHyperbolicCross hα
        (fun j ↦ (hγ j).1) hL, fun j ↦ by simp [hz]⟩⟩
    rw [heq0, Finset.card_singleton]
  rw [hpart, ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset _), hempty_card,
    Nat.cast_add, Nat.cast_one, Nat.cast_sum, add_sub_cancel_left]
  refine Finset.sum_le_sum fun u hu ↦ ?_
  have hu_ne : u.Nonempty := Finset.ne_empty_iff_nonempty.mp (Finset.mem_erase.mp hu).1
  rw [filter_support_eq_signedCross hα hγ hL0 u]
  let Ku : ℝ := L * ∏ j ∈ u, (γ j) ^ (1 / (2 * α))
  have hprod_nn : 0 ≤ ∏ j ∈ u, (γ j) ^ (1 / (2 * α)) :=
    Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (hγ j).1.le _
  have hKu_le : Ku ≤ L :=
    mul_le_of_le_one_right hL0 (Finset.prod_le_one₀ (fun j _ ↦ Real.rpow_nonneg (hγ j).1.le _)
      fun j _ ↦ Real.rpow_le_one (hγ j).1.le (hγ j).2 (by positivity))
  have hpz_le : partialZeta ⌊Ku⌋₊ q ≤ partialZeta ⌊L⌋₊ q :=
    partialZeta_mono_nat (Nat.floor_mono hKu_le) q
  have hpz_nn : 0 ≤ partialZeta ⌊Ku⌋₊ q := by
    rw [partialZeta_def]; exact Finset.sum_nonneg fun _ _ ↦ by positivity
  have hKu_q : Ku ^ q = L ^ q * ∏ j ∈ u, (γ j) ^ (q / (2 * α)) := by
    dsimp only [Ku]; rw [Real.mul_rpow hL0 hprod_nn,
      prod_rpow_of_nonneg u (fun j _ ↦ Real.rpow_nonneg (hγ j).1.le _) q]
    exact congrArg (L ^ q * ·) (Finset.prod_congr rfl fun j _ ↦ by
      rw [← Real.rpow_mul (hγ j).1.le, one_div_mul_eq_div])
  calc ((signedCross u Ku).card : ℝ)
      ≤ (2 : ℝ) ^ u.card * Ku ^ q * (partialZeta ⌊Ku⌋₊ q) ^ (u.card - 1) :=
        card_signedCross_le hu_ne (mul_nonneg hL0 hprod_nn) hq
    _ ≤ (2 : ℝ) ^ u.card * Ku ^ q * (partialZeta ⌊L⌋₊ q) ^ (u.card - 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpz_nn hpz_le _)
          (mul_nonneg (by positivity) (Real.rpow_nonneg (mul_nonneg hL0 hprod_nn) q))
    _ = (2 : ℝ) ^ u.card * L ^ q * (partialZeta ⌊L⌋₊ q) ^ (u.card - 1) *
          ∏ j ∈ u, (γ j) ^ (q / (2 * α)) := by rw [hKu_q]; ring

/-- Nonempty-support sum bound on `|𝒜_d(L)| - 1` in terms of `realZeta q` for `1 < q`. -/
theorem card_korobovHyperbolicCross_sub_one_le_sum_zeta {d : ℕ} {α : ℝ} (hα : 0 < α)
    {γ : Fin d → ℝ} (hγ : ∀ j, γ j ∈ Set.Ioc 0 1) {L : ℝ} (hL : 1 ≤ L) {q : ℝ} (hq : 1 < q) :
    ((korobovHyperbolicCross α γ L).card : ℝ) - 1 ≤
      ∑ u ∈ (Finset.univ : Finset (Fin d)).powerset.erase ∅,
        (2 : ℝ) ^ u.card * L ^ q * (realZeta q) ^ (u.card - 1) *
          ∏ j ∈ u, (γ j) ^ (q / (2 * α)) := by
  refine (card_korobovHyperbolicCross_sub_one_le_sum_partialZeta hα hγ hL hq.le).trans
    (Finset.sum_le_sum fun u _ ↦ ?_)
  have hpz_nn : 0 ≤ partialZeta ⌊L⌋₊ q := by
    rw [partialZeta_def]; exact Finset.sum_nonneg fun _ _ ↦ by positivity
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hpz_nn (partialZeta_le_realZeta hq) _) (by positivity))
    (Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (hγ j).1.le _)

private lemma sum_powerset_erase_empty_le_div_mul_prod {d : ℕ} (a : Fin d → ℝ)
    (ha : ∀ j, 0 ≤ a j) {L q Z : ℝ} (hL : 0 ≤ L) (hZ : 0 < Z) :
    (∑ u ∈ (Finset.univ : Finset (Fin d)).powerset.erase ∅,
        (2 : ℝ) ^ u.card * L ^ q * Z ^ (u.card - 1) * ∏ j ∈ u, a j) ≤
      (L ^ q / Z) * ∏ j : Fin d, (1 + 2 * a j * Z) := by
  have hterm : ∀ u ∈ (Finset.univ : Finset (Fin d)).powerset.erase ∅,
      (2 : ℝ) ^ u.card * L ^ q * Z ^ (u.card - 1) * (∏ j ∈ u, a j) =
        (L ^ q / Z) * ∏ j ∈ u, (2 * a j * Z) := fun u hu ↦ by
    have hu_ne : u.Nonempty := Finset.ne_empty_iff_nonempty.mp (Finset.mem_erase.mp hu).1
    have hZpow : Z ^ (u.card - 1) * Z = Z ^ u.card := by
      rw [← pow_succ, Nat.sub_add_cancel (Finset.Nonempty.card_pos hu_ne)]
    have hprod_u : (∏ j ∈ u, (2 * a j * Z)) = (2 : ℝ) ^ u.card * (∏ j ∈ u, a j) * Z ^ u.card := by
      simp_rw [mul_assoc, Finset.prod_mul_distrib, Finset.prod_const]
    rw [hprod_u, div_mul_eq_mul_div, eq_div_iff hZ.ne']
    calc (2 : ℝ) ^ u.card * L ^ q * Z ^ (u.card - 1) * (∏ j ∈ u, a j) * Z
        = (2 : ℝ) ^ u.card * L ^ q * (Z ^ (u.card - 1) * Z) * (∏ j ∈ u, a j) := by ring
      _ = L ^ q * ((2 : ℝ) ^ u.card * (∏ j ∈ u, a j) * Z ^ u.card) := by rw [hZpow]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (Real.rpow_nonneg hL q) hZ.le)
  have hexpand : ∏ j : Fin d, (1 + 2 * a j * Z) =
      ∑ u ∈ (Finset.univ : Finset (Fin d)).powerset, ∏ j ∈ u, (2 * a j * Z) := by
    have h := Finset.prod_add (fun j : Fin d ↦ 2 * a j * Z) (fun _ ↦ (1 : ℝ)) Finset.univ
    simp only [Finset.prod_const_one, mul_one] at h
    exact (Finset.prod_congr rfl fun j _ ↦ add_comm 1 (2 * a j * Z)).trans h
  rw [hexpand]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
    fun u _ _ ↦ Finset.prod_nonneg fun j _ ↦ mul_nonneg (mul_nonneg zero_le_two (ha j)) hZ.le

/-- Pointwise hyperbolic cross cardinality bound in terms of `realZeta q` for `1 < q`. -/
theorem card_korobovHyperbolicCross_le_zeta_of_one_lt {d : ℕ} {α : ℝ} (hα : 0 < α)
    {γ : Fin d → ℝ} (hγ : ∀ j, γ j ∈ Set.Ioc 0 1) {L : ℝ} (hL : 1 ≤ L) {q : ℝ} (hq : 1 < q) :
    ((korobovHyperbolicCross α γ L).card : ℝ) ≤
      1 + (L ^ q / realZeta q) * ∏ j : Fin d, (1 + 2 * (γ j) ^ (q / (2 * α)) * realZeta q) := by
  linarith [card_korobovHyperbolicCross_sub_one_le_sum_zeta hα hγ hL hq,
    sum_powerset_erase_empty_le_div_mul_prod (fun j ↦ (γ j) ^ (q / (2 * α)))
      (fun j ↦ Real.rpow_nonneg (hγ j).1.le _) (zero_le_one.trans hL) (realZeta_pos hq) (q := q)]

/-- Infimum hyperbolic cross cardinality bound over `q > 1` in terms of `realZeta`. -/
theorem card_korobovHyperbolicCross_le_sInf_zeta {d : ℕ} {α : ℝ} (hα : 0 < α)
    {γ : Fin d → ℝ} (hγ : ∀ j, γ j ∈ Set.Ioc 0 1) {L : ℝ} (hL : 1 ≤ L) :
    ((korobovHyperbolicCross α γ L).card : ℝ) ≤
      1 + sInf ((fun q : ℝ ↦ (L ^ q / realZeta q) *
        ∏ j : Fin d, (1 + 2 * (γ j) ^ (q / (2 * α)) * realZeta q)) '' Set.Ioi 1) := by
  have hle : ((korobovHyperbolicCross α γ L).card : ℝ) - 1 ≤
      sInf ((fun q : ℝ ↦ (L ^ q / realZeta q) *
        ∏ j : Fin d, (1 + 2 * (γ j) ^ (q / (2 * α)) * realZeta q)) '' Set.Ioi 1) := by
    refine le_csInf ((Set.nonempty_Ioi (a := (1 : ℝ))).image _) ?_
    rintro _ ⟨q, hq, rfl⟩; linarith [card_korobovHyperbolicCross_le_zeta_of_one_lt hα hγ hL hq]
  linarith

/-- Pointwise hyperbolic cross cardinality bound in terms of `partialZeta ⌊L⌋₊ q` for `1 ≤ q`. -/
theorem card_korobovHyperbolicCross_le_partialZeta_of_one_le {d : ℕ} {α : ℝ} (hα : 0 < α)
    {γ : Fin d → ℝ} (hγ : ∀ j, γ j ∈ Set.Ioc 0 1) {L : ℝ} (hL : 1 ≤ L) {q : ℝ} (hq : 1 ≤ q) :
    ((korobovHyperbolicCross α γ L).card : ℝ) ≤
      1 + (L ^ q / partialZeta ⌊L⌋₊ q) *
        ∏ j : Fin d, (1 + 2 * (γ j) ^ (q / (2 * α)) * partialZeta ⌊L⌋₊ q) := by
  have hfloor : 1 ≤ ⌊L⌋₊ := Nat.le_floor (by exact_mod_cast hL)
  linarith [card_korobovHyperbolicCross_sub_one_le_sum_partialZeta hα hγ hL hq,
    sum_powerset_erase_empty_le_div_mul_prod (fun j ↦ (γ j) ^ (q / (2 * α)))
      (fun j ↦ Real.rpow_nonneg (hγ j).1.le _) (zero_le_one.trans hL)
      (partialZeta_pos hfloor q) (q := q)]

/-- Infimum hyperbolic cross cardinality bound over `q ≥ 1` in terms of `partialZeta ⌊L⌋₊ q`. -/
theorem card_korobovHyperbolicCross_le_sInf_partialZeta {d : ℕ} {α : ℝ} (hα : 0 < α)
    {γ : Fin d → ℝ} (hγ : ∀ j, γ j ∈ Set.Ioc 0 1) {L : ℝ} (hL : 1 ≤ L) :
    ((korobovHyperbolicCross α γ L).card : ℝ) ≤
      1 + sInf ((fun q : ℝ ↦ (L ^ q / partialZeta ⌊L⌋₊ q) *
        ∏ j : Fin d, (1 + 2 * (γ j) ^ (q / (2 * α)) * partialZeta ⌊L⌋₊ q)) '' Set.Ici 1) := by
  have hle : ((korobovHyperbolicCross α γ L).card : ℝ) - 1 ≤
      sInf ((fun q : ℝ ↦ (L ^ q / partialZeta ⌊L⌋₊ q) *
        ∏ j : Fin d, (1 + 2 * (γ j) ^ (q / (2 * α)) * partialZeta ⌊L⌋₊ q)) '' Set.Ici 1) := by
    refine le_csInf ((Set.nonempty_Ici (a := (1 : ℝ))).image _) ?_
    rintro _ ⟨q, hq, rfl⟩
    linarith [card_korobovHyperbolicCross_le_partialZeta_of_one_le hα hγ hL hq]
  linarith

/-- Exact univariate unit-weight sanity check: `|𝒜_1(1)| = 3` at `α = 1`, `γ = 1`. -/
theorem card_korobovHyperbolicCross_one_one_one :
    (korobovHyperbolicCross 1 (fun _ : Fin 1 ↦ 1) 1).card = 3 := by
  have heq : korobovHyperbolicCross 1 (fun _ : Fin 1 ↦ 1) 1 =
      {fun _ ↦ -1, fun _ ↦ 0, fun _ ↦ 1} := by
    ext h; rw [mem_korobovHyperbolicCross zero_lt_one (fun _ ↦ zero_lt_one)]
    simp only [korobovProdWeight_def, Fin.prod_univ_one, div_one, Real.one_rpow, max_le_iff, le_rfl,
      and_true, Finset.mem_insert, Finset.mem_singleton]
    rw [show |(h 0 : ℝ)| ^ ((2 : ℝ) * 1) = (h 0 : ℝ) ^ 2 by norm_num [sq_abs]]
    have hint : (h 0 : ℝ) ^ 2 ≤ 1 ↔ h 0 = -1 ∨ h 0 = 0 ∨ h 0 = 1 := by
      rw [← sq_abs, sq_le_one_iff_abs_le_one, abs_abs]
      exact (by exact_mod_cast Iff.rfl : |(h 0 : ℝ)| ≤ 1 ↔ |h 0| ≤ 1).trans (by rw [abs_le]; omega)
    rw [hint]
    refine ⟨fun h3 ↦ ?_, fun h3 ↦ ?_⟩
    · rcases h3 with hm | h0 | hp
      · exact Or.inl (funext fun i ↦ by rw [Fin.eq_zero i, hm])
      · exact Or.inr (Or.inl (funext fun i ↦ by rw [Fin.eq_zero i, h0]))
      · exact Or.inr (Or.inr (funext fun i ↦ by rw [Fin.eq_zero i, hp]))
    · rcases h3 with rfl | rfl | rfl <;> simp
  rw [heq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · intro h01; have := congrFun (Finset.mem_singleton.mp h01) 0; omega
  · intro hm1; rcases Finset.mem_insert.mp hm1 with h1 | h2
    · have := congrFun h1 0; omega
    · have := congrFun (Finset.mem_singleton.mp h2) 0; omega

end QMC
