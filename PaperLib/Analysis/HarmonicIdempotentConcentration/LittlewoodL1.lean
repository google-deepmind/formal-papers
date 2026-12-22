module

public import Mathlib.Analysis.Fourier.AddCircle

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# McGehee–Pigno–Smith Solution of Littlewood's $L^1$ Norm Conjecture

This module proves the quantitative McGehee–Pigno–Smith (1981) $L^1$ lower bound for exponential
sums on `UnitAddCircle` ($\mathbb{T} = \mathbb{R}/\mathbb{Z}$) with strictly increasing integer
frequencies, using only finite trigonometric polynomials:
$$\frac{1}{80} \sum_{j = 0}^{N - 1} \frac{\|c_j\|}{j + 1} \le
  \int_{\mathrm{UnitAddCircle}} \left\|\sum_{j = 0}^{N - 1} c_j e_{n_j}(u)\right\|\,du.$$

The proof partitions $\mathrm{Fin}\,N$ into dyadic blocks $S_k$ of size at most $4^k$, constructs
block trigonometric polynomials $f_k$ with $\|f_k\|_\infty \le 1$ and $\|f_k\|_2 \le 2^{-k}$,
approximates $\|f_k\|$ uniformly from above by real-valued trigonometric polynomials $p_k$ via
`span_fourier_closure_eq_top`, takes the finite nonpositive-frequency analytic projection $h_k$
with $\mathrm{Re}\,h_k = p_k$ and $\|h_k\|_2 \le 3 \cdot 2^{-k}$, and builds the recursive dual
test function $F_{k+1} = F_k e^{-\alpha h_k} + \beta f_k$ ($\alpha = 1/16$, $\beta = 1/20$)
satisfying $\|F_N\|_\infty \le 1$.

## Main declarations

- `AddCircle.mcGeheePignoSmith_l1_lower_bound_const`: the McGehee–Pigno–Smith $L^1$ lower bound
  with explicit absolute constant $1/80$.
-/

@[expose] public section

open MeasureTheory
open scoped ComplexConjugate

namespace AddCircle

section McGeheePignoSmithProof

/-! ### Elementary analytic and combinatorial inequalities -/

private lemma exp_neg_div_16_add_div_20_le_one {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp (-t / 16) + t / 20 ≤ 1 := by
  have h1 : 1 + t / 16 ≤ Real.exp (t / 16) := by
    linarith [Real.add_one_le_exp (t / 16)]
  have h2 : Real.exp (-t / 16) ≤ (1 + t / 16)⁻¹ := by
    rw [neg_div, Real.exp_neg]
    exact inv_anti₀ (by linarith) h1
  have h3 : (1 + t / 16)⁻¹ ≤ 1 - t / 20 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    nlinarith
  linarith

private lemma norm_exp_neg_sub_one_le {z : ℂ} (hz : 0 ≤ z.re) :
    ‖Complex.exp (-z) - 1‖ ≤ ‖z‖ := by
  let φ : ℝ → ℂ := fun t ↦ Complex.exp (-(t : ℂ) * z)
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt φ (Complex.exp (-(t : ℂ) * z) * (-z)) (Set.Icc (0 : ℝ) 1) t := by
    intro t _
    have hmul : HasDerivAt (fun w : ℂ ↦ -w * z) (-z) (t : ℂ) := by
      have h : HasDerivAt (fun w : ℂ ↦ (-w) * z) ((-1 : ℂ) * z) (t : ℂ) :=
        ((hasDerivAt_id (t : ℂ)).neg).mul_const z
      simpa only [neg_one_mul] using h
    exact ((Complex.hasDerivAt_exp (-(t : ℂ) * z)).comp (t : ℂ) hmul).comp_ofReal.hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖Complex.exp (-(t : ℂ) * z) * (-z)‖ ≤ ‖z‖ := by
    intro t ht
    rw [norm_mul, norm_neg, Complex.norm_exp]
    have hre : (-(t : ℂ) * z).re = -t * z.re := by simp
    rw [hre]
    have hexp : Real.exp (-t * z.re) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
    nlinarith [norm_nonneg z]
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbound (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  simpa [φ] using hmvt

private lemma geom_sum_Ico_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (a b : ℕ) :
    (∑ k ∈ Finset.Ico a b, r ^ k) ≤ r ^ a / (1 - r) := by
  have hden : 0 < 1 - r := sub_pos.mpr hr1
  rcases le_or_gt b a with hba | hab
  · rw [Finset.Ico_eq_empty_of_le hba, Finset.sum_empty]
    exact div_nonneg (pow_nonneg hr0 a) hden.le
  · rw [Finset.sum_Ico_eq_sum_range]
    have hmul : (∑ k ∈ Finset.range (b - a), r ^ (a + k)) =
        r ^ a * ∑ k ∈ Finset.range (b - a), r ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ pow_add r a k
    rw [hmul, geom_sum_eq hr1.ne]
    have hquot : (r ^ (b - a) - 1) / (r - 1) ≤ 1 / (1 - r) := by
      have hrew : (r ^ (b - a) - 1) / (r - 1) = (1 - r ^ (b - a)) / (1 - r) := by
        rw [← neg_div_neg_eq]; ring
      rw [hrew]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 (b - a)]) hden.le
    calc r ^ a * ((r ^ (b - a) - 1) / (r - 1))
        ≤ r ^ a * (1 / (1 - r)) := mul_le_mul_of_nonneg_left hquot (pow_nonneg hr0 a)
      _ = r ^ a / (1 - r) := by ring

private noncomputable def unitSign (z : ℂ) : ℂ :=
  if z = 0 then 0 else z / (‖z‖ : ℂ)

private lemma norm_unitSign_le_one (z : ℂ) : ‖unitSign z‖ ≤ 1 := by
  unfold unitSign
  split_ifs with hz
  · simp
  · have hpos : (0 : ℝ) < ‖z‖ := norm_pos_iff.mpr hz
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le, div_self hpos.ne']

private lemma mul_star_unitSign (z : ℂ) : z * star (unitSign z) = (‖z‖ : ℂ) := by
  unfold unitSign
  split_ifs with hz
  · simp [hz]
  · have hnorm_ne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    have hstar : star (z / (‖z‖ : ℂ)) = conj z / (‖z‖ : ℂ) := by
      rw [RCLike.star_def, map_div₀, Complex.conj_ofReal]
    rw [hstar, mul_div_assoc', Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq]
    field_simp [hnorm_ne]

/-! ### Dyadic block partition -/

private def blockStart : ℕ → ℕ
  | 0 => 0
  | k + 1 => blockStart k + 4 ^ k

private lemma three_mul_blockStart_add_one (k : ℕ) : 3 * blockStart k + 1 = 4 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [blockStart, pow_succ]
    omega

private lemma le_blockStart (k : ℕ) : k ≤ blockStart k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    have h4 : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by omega)
    simp only [blockStart]
    omega

private lemma blockStart_mono : Monotone blockStart :=
  monotone_nat_of_le_succ fun k ↦ Nat.le_add_right (blockStart k) (4 ^ k)

private lemma exists_block_mem_of_lt {M m : ℕ} (hm : m < blockStart M) :
    ∃ k < M, blockStart k ≤ m ∧ m < blockStart (k + 1) := by
  induction M with
  | zero => simp [blockStart] at hm
  | succ M ih =>
    by_cases hlt : m < blockStart M
    · obtain ⟨k, hkM, hlo, hhi⟩ := ih hlt
      exact ⟨k, Nat.lt_succ_of_lt hkM, hlo, hhi⟩
    · exact ⟨M, Nat.lt_succ_self M, not_lt.mp hlt, hm⟩

private def blockSet (N k : ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun j : Fin N ↦ blockStart k ≤ j.val ∧ j.val < blockStart (k + 1)

private lemma card_blockSet_le (N k : ℕ) : (blockSet N k).card ≤ 4 ^ k := by
  have hcard : (blockSet N k).card ≤ (Finset.range (4 ^ k)).card := by
    refine Finset.card_le_card_of_injOn (fun j : Fin N ↦ j.val - blockStart k) ?_ ?_
    · intro j hj
      have hj' : blockStart k ≤ j.val ∧ j.val < blockStart (k + 1) := by
        simpa only [blockSet, Finset.mem_filter, Finset.mem_univ, true_and] using
          Finset.mem_coe.mp hj
      have hsucc : blockStart (k + 1) = blockStart k + 4 ^ k := rfl
      simp only [Finset.coe_range, Set.mem_Iio]
      omega
    · intro j₁ hj₁ j₂ hj₂ heq
      simp only [Finset.mem_coe, blockSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
      dsimp only at heq
      ext
      omega
  simpa only [Finset.card_range] using hcard

/-! ### Elementary $L^2$ Cauchy–Schwarz and Minkowski inequalities on `UnitAddCircle` -/

private lemma integrable_haar_of_continuous {E : Type*} [NormedAddCommGroup E]
    {f : UnitAddCircle → E} (hf : Continuous f) :
    Integrable f haarAddCircle :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma integral_mul_le_sqrt_mul_sqrt {f g : UnitAddCircle → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hf0 : ∀ u, 0 ≤ f u) (hg0 : ∀ u, 0 ≤ g u) :
    (∫ u : UnitAddCircle, f u * g u ∂haarAddCircle) ≤
      Real.sqrt (∫ u : UnitAddCircle, f u ^ 2 ∂haarAddCircle) *
        Real.sqrt (∫ u : UnitAddCircle, g u ^ 2 ∂haarAddCircle) := by
  set A : ℝ := ∫ u : UnitAddCircle, f u ^ 2 ∂haarAddCircle
  set B : ℝ := ∫ u : UnitAddCircle, g u ^ 2 ∂haarAddCircle
  set C : ℝ := ∫ u : UnitAddCircle, f u * g u ∂haarAddCircle
  have hA : 0 ≤ A := integral_nonneg fun u ↦ sq_nonneg (f u)
  have hB : 0 ≤ B := integral_nonneg fun u ↦ sq_nonneg (g u)
  have hC : 0 ≤ C := integral_nonneg fun u ↦ mul_nonneg (hf0 u) (hg0 u)
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * C + B := fun t ↦ by
    have hnn : 0 ≤ ∫ u : UnitAddCircle, (t * f u - g u) ^ 2 ∂haarAddCircle :=
      integral_nonneg fun u ↦ sq_nonneg _
    have hexp : (fun u : UnitAddCircle ↦ (t * f u - g u) ^ 2) =
        fun u ↦ (t ^ 2 * f u ^ 2 - 2 * t * (f u * g u)) + g u ^ 2 := by
      ext u; ring
    have hf2 : Integrable (fun u : UnitAddCircle ↦ t ^ 2 * f u ^ 2) haarAddCircle :=
      integrable_haar_of_continuous (continuous_const.mul (hf.pow 2))
    have hfg : Integrable (fun u : UnitAddCircle ↦ 2 * t * (f u * g u)) haarAddCircle :=
      integrable_haar_of_continuous (continuous_const.mul (hf.mul hg))
    have hf2_sub : Integrable (fun u : UnitAddCircle ↦
        t ^ 2 * f u ^ 2 - 2 * t * (f u * g u)) haarAddCircle := hf2.sub hfg
    have hg2 : Integrable (fun u : UnitAddCircle ↦ g u ^ 2) haarAddCircle :=
      integrable_haar_of_continuous (hg.pow 2)
    rw [hexp, integral_add hf2_sub hg2, integral_sub hf2 hfg,
      integral_const_mul, integral_const_mul] at hnn
    exact hnn
  have hsq : C ^ 2 ≤ A * B := by
    rcases hA.eq_or_lt with hA0 | hApos
    · have hC0 : C = 0 := by
        by_contra hCne
        have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hCne)
        have hbad := hquad ((B + 1) / (2 * C))
        rw [← hA0, mul_zero, zero_sub] at hbad
        have hcancel : 2 * ((B + 1) / (2 * C)) * C = B + 1 := by
          field_simp [hCpos.ne']
        linarith
      rw [hC0, ← hA0]
      simp
    · have hmin := hquad (C / A)
      have hmul := mul_nonneg hApos.le hmin
      have hident : A * ((C / A) ^ 2 * A - 2 * (C / A) * C + B) = A * B - C ^ 2 := by
        field_simp [hApos.ne']
        ring
      linarith
  calc C = Real.sqrt (C ^ 2) := (Real.sqrt_sq hC).symm
    _ ≤ Real.sqrt (A * B) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt A * Real.sqrt B := Real.sqrt_mul hA B

private lemma sqrt_integral_sum_sq_le {ι : Type*} (s : Finset ι) (f : ι → UnitAddCircle → ℝ)
    (hcont : ∀ i ∈ s, Continuous (f i)) (hnn : ∀ i ∈ s, ∀ u, 0 ≤ f i u) :
    Real.sqrt (∫ u : UnitAddCircle, (∑ i ∈ s, f i u) ^ 2 ∂haarAddCircle) ≤
      ∑ i ∈ s, Real.sqrt (∫ u : UnitAddCircle, (f i u) ^ 2 ∂haarAddCircle) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_cont : Continuous (f a) := hcont a (Finset.mem_insert_self a s)
    have ha_nn : ∀ u, 0 ≤ f a u := hnn a (Finset.mem_insert_self a s)
    have hs_cont : ∀ i ∈ s, Continuous (f i) := fun i hi ↦
      hcont i (Finset.mem_insert_of_mem hi)
    have hs_nn : ∀ i ∈ s, ∀ u, 0 ≤ f i u := fun i hi ↦
      hnn i (Finset.mem_insert_of_mem hi)
    let g : UnitAddCircle → ℝ := fun u ↦ ∑ i ∈ s, f i u
    have hg_cont : Continuous g := continuous_finsetSum s hs_cont
    have hg_nn : ∀ u, 0 ≤ g u := fun u ↦ Finset.sum_nonneg fun i hi ↦ hs_nn i hi u
    have hstep : (∫ u : UnitAddCircle, (∑ i ∈ insert a s, f i u) ^ 2 ∂haarAddCircle) ≤
        (Real.sqrt (∫ u : UnitAddCircle, (f a u) ^ 2 ∂haarAddCircle) +
          Real.sqrt (∫ u : UnitAddCircle, (g u) ^ 2 ∂haarAddCircle)) ^ 2 := by
      have hexp : (fun u : UnitAddCircle ↦ (∑ i ∈ insert a s, f i u) ^ 2) =
          fun u ↦ (f a u ^ 2 + 2 * (f a u * g u)) + g u ^ 2 := by
        ext u
        rw [Finset.sum_insert ha]
        dsimp only [g]
        ring
      have h1 : Integrable (fun u : UnitAddCircle ↦ f a u ^ 2) haarAddCircle :=
        integrable_haar_of_continuous (ha_cont.pow 2)
      have h2 : Integrable (fun u : UnitAddCircle ↦ 2 * (f a u * g u)) haarAddCircle :=
        integrable_haar_of_continuous (continuous_const.mul (ha_cont.mul hg_cont))
      have h12 : Integrable (fun u : UnitAddCircle ↦
          f a u ^ 2 + 2 * (f a u * g u)) haarAddCircle := h1.add h2
      have h3 : Integrable (fun u : UnitAddCircle ↦ g u ^ 2) haarAddCircle :=
        integrable_haar_of_continuous (hg_cont.pow 2)
      rw [hexp, integral_add h12 h3, integral_add h1 h2, integral_const_mul]
      have hcs := integral_mul_le_sqrt_mul_sqrt ha_cont hg_cont ha_nn hg_nn
      have hsq1 : Real.sqrt (∫ u : UnitAddCircle, f a u ^ 2 ∂haarAddCircle) ^ 2 =
          ∫ u : UnitAddCircle, f a u ^ 2 ∂haarAddCircle :=
        Real.sq_sqrt (integral_nonneg fun u ↦ sq_nonneg _)
      have hsq2 : Real.sqrt (∫ u : UnitAddCircle, g u ^ 2 ∂haarAddCircle) ^ 2 =
          ∫ u : UnitAddCircle, g u ^ 2 ∂haarAddCircle :=
        Real.sq_sqrt (integral_nonneg fun u ↦ sq_nonneg _)
      nlinarith
    have hsqrt : Real.sqrt (∫ u : UnitAddCircle, (∑ i ∈ insert a s, f i u) ^ 2 ∂haarAddCircle) ≤
        Real.sqrt (∫ u : UnitAddCircle, (f a u) ^ 2 ∂haarAddCircle) +
          Real.sqrt (∫ u : UnitAddCircle, (g u) ^ 2 ∂haarAddCircle) := by
      calc Real.sqrt (∫ u : UnitAddCircle, (∑ i ∈ insert a s, f i u) ^ 2 ∂haarAddCircle)
          ≤ Real.sqrt ((Real.sqrt (∫ u : UnitAddCircle, (f a u) ^ 2 ∂haarAddCircle) +
              Real.sqrt (∫ u : UnitAddCircle, (g u) ^ 2 ∂haarAddCircle)) ^ 2) :=
            Real.sqrt_le_sqrt hstep
        _ = Real.sqrt (∫ u : UnitAddCircle, (f a u) ^ 2 ∂haarAddCircle) +
              Real.sqrt (∫ u : UnitAddCircle, (g u) ^ 2 ∂haarAddCircle) :=
            Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rw [Finset.sum_insert ha]
    exact hsqrt.trans (add_le_add le_rfl (ih hs_cont hs_nn))

/-! ### Finite trigonometric polynomials, Parseval, and nonpositive projection -/

private lemma fourierCoeff_mul_fourier (f : UnitAddCircle → ℂ) (m q : ℤ) :
    fourierCoeff (T := 1) (fun u : UnitAddCircle ↦ fourier m u * f u) q =
      fourierCoeff (T := 1) f (q - m) := by
  simp only [fourierCoeff, smul_eq_mul]
  congr 1
  ext u
  rw [← mul_assoc, ← fourier_add]
  congr 3
  ring

private lemma integral_norm_sq_trigPoly (S : Finset ℤ) (a : ℤ → ℂ) :
    (∫ u : UnitAddCircle, ‖∑ r ∈ S, a r * fourier r u‖ ^ 2 ∂haarAddCircle) =
      ∑ r ∈ S, ‖a r‖ ^ 2 := by
  let g : UnitAddCircle → ℂ := fun u ↦ ∑ r ∈ S, a r * fourier r u
  have hg_cont : Continuous g :=
    continuous_finsetSum S fun r _ ↦ continuous_const.mul (fourier r).continuous
  have hpt : ∀ u : UnitAddCircle, (‖g u‖ ^ 2 : ℝ) = (g u * conj (g u)).re := fun u ↦ by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hint_gg : Integrable (fun u : UnitAddCircle ↦ g u * conj (g u)) haarAddCircle :=
    integrable_haar_of_continuous (hg_cont.mul (Complex.continuous_conj.comp hg_cont))
  have hre_int := integral_re hint_gg
  simp only [RCLike.re_to_complex] at hre_int
  change (∫ u : UnitAddCircle, ‖g u‖ ^ 2 ∂haarAddCircle) = _
  simp_rw [hpt]
  rw [hre_int]
  have hexpand : (fun u : UnitAddCircle ↦ g u * conj (g u)) =
      fun u ↦ ∑ r ∈ S, a r * (∑ m ∈ S, conj (a m) * (fourier (-m) u * fourier r u)) := by
    ext u
    dsimp only [g]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_mul, ← fourier_neg]
    ring
  have hint_r : ∀ r ∈ S, Integrable
      (fun u : UnitAddCircle ↦ a r * ∑ m ∈ S, conj (a m) * (fourier (-m) u * fourier r u))
      haarAddCircle := fun r _ ↦
    integrable_haar_of_continuous (continuous_const.mul (continuous_finsetSum S fun m _ ↦
      continuous_const.mul ((fourier (-m)).continuous.mul (fourier r).continuous)))
  rw [hexpand, integral_finsetSum S hint_r]
  have hinner : ∀ r ∈ S,
      (∫ u : UnitAddCircle, a r * ∑ m ∈ S, conj (a m) * (fourier (-m) u * fourier r u)
        ∂haarAddCircle) = ((‖a r‖ ^ 2 : ℝ) : ℂ) := fun r hr ↦ by
    have hint_m : ∀ m ∈ S, Integrable
        (fun u : UnitAddCircle ↦ conj (a m) * (fourier (-m) u * fourier r u))
        haarAddCircle := fun m _ ↦
      integrable_haar_of_continuous (continuous_const.mul
        ((fourier (-m)).continuous.mul (fourier r).continuous))
    rw [integral_const_mul, integral_finsetSum S hint_m]
    have hterm : ∀ m ∈ S,
        (∫ u : UnitAddCircle, conj (a m) * (fourier (-m) u * fourier r u) ∂haarAddCircle) =
          if m = r then conj (a r) else 0 := fun m _ ↦ by
      rw [integral_const_mul]
      have hfc : (∫ u : UnitAddCircle, fourier (-m) u * fourier r u ∂haarAddCircle) =
          fourierCoeff (T := 1) (fourier r) m := by
        simp [fourierCoeff, smul_eq_mul]
      rw [hfc, fourierCoeff_fourier, Pi.single_apply]
      split_ifs with hmr
      · rw [hmr, mul_one]
      · rw [mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' S r]
    simp only [hr, ↓reduceIte, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [Finset.sum_congr rfl hinner, Complex.re_sum]
  simp only [Complex.ofReal_re]

private lemma exists_nonpos_trigPoly_majorant {φ : UnitAddCircle → ℝ}
    (hφ : Continuous φ) (hφ0 : ∀ u, 0 ≤ φ u) {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℕ) (b : ℤ → ℂ),
      (∀ r : ℤ, r < -(M : ℤ) → b r = 0) ∧
      (∀ u : UnitAddCircle,
        φ u ≤ (∑ r ∈ Finset.Icc (-(M : ℤ)) 0, b r * fourier r u).re) ∧
      (∫ u : UnitAddCircle, ‖∑ r ∈ Finset.Icc (-(M : ℤ)) 0, b r * fourier r u‖ ^ 2 ∂haarAddCircle) ≤
        2 * ∫ u : UnitAddCircle, (φ u + ε) ^ 2 ∂haarAddCircle := by
  let ψ : C(UnitAddCircle, ℂ) :=
    ⟨fun u ↦ ((φ u + ε / 2 : ℝ) : ℂ), Complex.continuous_ofReal.comp (hφ.add continuous_const)⟩
  have hmem : ψ ∈ closure (Submodule.span ℂ (Set.range (fourier (T := 1))) :
      Set C(UnitAddCircle, ℂ)) := by
    have htop := span_fourier_closure_eq_top (T := 1)
    have hψ : ψ ∈ (Submodule.span ℂ (Set.range (fourier (T := 1)))).topologicalClosure := by
      rw [htop]; trivial
    exact hψ
  obtain ⟨q, hq_mem, hq_dist⟩ := Metric.mem_closure_iff.mp hmem (ε / 2) (half_pos hε)
  obtain ⟨c, hc_sum⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hq_mem
  let M : ℕ := c.support.sup Int.natAbs
  have hsupp_sub : c.support ⊆ Finset.Icc (-(M : ℤ)) M := by
    intro r hr
    have hle : r.natAbs ≤ M := Finset.le_sup (f := Int.natAbs) hr
    rw [Finset.mem_Icc]
    have h1 : -r ≤ (r.natAbs : ℤ) := by
      simpa only [Int.natAbs_neg] using Int.le_natAbs (a := -r)
    have h2 : r ≤ (r.natAbs : ℤ) := Int.le_natAbs
    omega
  have hq_eval : ∀ u : UnitAddCircle,
      q u = ∑ r ∈ Finset.Icc (-(M : ℤ)) M, c r * fourier r u := fun u ↦ by
    have heq := DFunLike.congr_fun hc_sum.symm u
    rw [Finsupp.sum, FunLike.coe_sum, Finset.sum_apply] at heq
    rw [heq]
    refine Finset.sum_subset hsupp_sub fun r _ hr ↦ ?_
    have hc0 : c r = 0 := Finsupp.notMem_support_iff.mp hr
    simp [hc0]
  let a : ℤ → ℂ := fun r ↦ (c r + conj (c (-r))) / 2
  have ha_symm : ∀ r : ℤ, a (-r) = conj (a r) := fun r ↦ by
    simp only [a, neg_neg, map_div₀, map_add, map_ofNat, Complex.conj_conj, add_comm]
  let p : UnitAddCircle → ℂ := fun u ↦ ∑ r ∈ Finset.Icc (-(M : ℤ)) M, a r * fourier r u
  have hp_eq : ∀ u : UnitAddCircle, p u = ((q u).re : ℂ) := fun u ↦ by
    have hconj_q : conj (q u) = ∑ r ∈ Finset.Icc (-(M : ℤ)) M, conj (c (-r)) * fourier r u := by
      rw [hq_eval u, map_sum]
      have hrew : (∑ r ∈ Finset.Icc (-(M : ℤ)) M, conj (c r * fourier r u)) =
          ∑ r ∈ Finset.Icc (-(M : ℤ)) M, conj (c r) * fourier (-r) u :=
        Finset.sum_congr rfl fun r _ ↦ by rw [map_mul, ← fourier_neg]
      rw [hrew]
      refine Finset.sum_bij (fun r _ ↦ -r) ?_ ?_ ?_ ?_
      · intro r hr; rw [Finset.mem_Icc] at hr ⊢; omega
      · intro r₁ _ r₂ _ h; omega
      · intro r hr; exact ⟨-r, by rw [Finset.mem_Icc] at hr ⊢; omega, neg_neg r⟩
      · intro r _; simp
    have hsum_p : p u = (q u + conj (q u)) / 2 := by
      rw [hconj_q, hq_eval u, ← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun r _ ↦ by
        simp only [a]
        ring
    rw [hsum_p, Complex.add_conj]
    push_cast
    ring
  have hq_re_bounds : ∀ u : UnitAddCircle, φ u ≤ (q u).re ∧ (q u).re ≤ φ u + ε := fun u ↦ by
    have hnorm : ‖ψ u - q u‖ < ε / 2 := by
      calc ‖ψ u - q u‖ = ‖(ψ - q) u‖ := rfl
        _ ≤ ‖ψ - q‖ := ContinuousMap.norm_coe_le_norm (ψ - q) u
        _ = dist ψ q := (dist_eq_norm ψ q).symm
        _ < ε / 2 := hq_dist
    have habs : |(φ u + ε / 2) - (q u).re| < ε / 2 := by
      have hre : (ψ u - q u).re = (φ u + ε / 2) - (q u).re := by simp [ψ]
      calc |(φ u + ε / 2) - (q u).re| = |(ψ u - q u).re| := by rw [hre]
        _ ≤ ‖ψ u - q u‖ := Complex.abs_re_le_norm _
        _ < ε / 2 := hnorm
    rw [abs_lt] at habs
    constructor <;> linarith
  have hIcc_union : Finset.Icc (-(M : ℤ)) M =
      Finset.Icc (-(M : ℤ)) 0 ∪ Finset.Ioc 0 (M : ℤ) := by
    ext r; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  have hIcc_disj : Disjoint (Finset.Icc (-(M : ℤ)) 0) (Finset.Ioc 0 (M : ℤ)) :=
    Finset.disjoint_left.mpr fun r hr1 hr2 ↦ by
      rw [Finset.mem_Icc] at hr1; rw [Finset.mem_Ioc] at hr2; omega
  have hIcc_zero : Finset.Icc (-(M : ℤ)) 0 = insert 0 (Finset.Ico (-(M : ℤ)) 0) := by
    ext r; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
  have hzero_notMem : (0 : ℤ) ∉ Finset.Ico (-(M : ℤ)) 0 := by simp
  let b : ℤ → ℂ := fun r ↦ if r < -(M : ℤ) then 0 else if r = 0 then a 0 else 2 * a r
  have hb0 : b 0 = a 0 := by
    have hnotlt : ¬((0 : ℤ) < -(M : ℤ)) := by omega
    simp only [b, hnotlt, ↓reduceIte]
  refine ⟨M, b, fun r hr ↦ by simp only [b, hr, ↓reduceIte], ?_, ?_⟩
  · intro u
    have hpos_eq : (∑ r ∈ Finset.Ioc 0 (M : ℤ), a r * fourier r u) =
        conj (∑ r ∈ Finset.Ico (-(M : ℤ)) 0, a r * fourier r u) := by
      rw [map_sum]
      refine Finset.sum_bij (fun r _ ↦ -r) ?_ ?_ ?_ ?_
      · intro r hr; rw [Finset.mem_Ioc] at hr; rw [Finset.mem_Ico]; omega
      · intro r₁ _ r₂ _ h; omega
      · intro r hr; exact ⟨-r, by rw [Finset.mem_Ico] at hr; rw [Finset.mem_Ioc]; omega, neg_neg r⟩
      · intro r _
        rw [map_mul, ← ha_symm, ← fourier_neg, neg_neg]
    have hp_re : (p u).re =
        (a 0).re + 2 * (∑ r ∈ Finset.Ico (-(M : ℤ)) 0, a r * fourier r u).re := by
      have hp_split : p u =
          a 0 * fourier 0 u + (∑ r ∈ Finset.Ico (-(M : ℤ)) 0, a r * fourier r u) +
            ∑ r ∈ Finset.Ioc 0 (M : ℤ), a r * fourier r u := by
        dsimp only [p]
        rw [hIcc_union, Finset.sum_union hIcc_disj, hIcc_zero, Finset.sum_insert hzero_notMem]
      rw [hp_split, fourier_zero, mul_one, hpos_eq]
      simp only [Complex.add_re, Complex.conj_re]
      ring
    have hh_re : (∑ r ∈ Finset.Icc (-(M : ℤ)) 0, b r * fourier r u).re =
        (a 0).re + 2 * (∑ r ∈ Finset.Ico (-(M : ℤ)) 0, a r * fourier r u).re := by
      rw [hIcc_zero, Finset.sum_insert hzero_notMem]
      have hneg : (∑ r ∈ Finset.Ico (-(M : ℤ)) 0, b r * fourier r u) =
          2 * ∑ r ∈ Finset.Ico (-(M : ℤ)) 0, a r * fourier r u := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [Finset.mem_Ico] at hr
        have hnotlt : ¬(r < -(M : ℤ)) := by omega
        have hne0 : r ≠ 0 := by omega
        simp only [b, hnotlt, hne0, ↓reduceIte, mul_assoc]
      rw [hb0, fourier_zero, mul_one, hneg, Complex.add_re, Complex.mul_re]
      norm_num
    rw [hh_re, ← hp_re, hp_eq u, Complex.ofReal_re]
    exact (hq_re_bounds u).1
  · rw [integral_norm_sq_trigPoly]
    have hlhs : (∑ r ∈ Finset.Icc (-(M : ℤ)) 0, ‖b r‖ ^ 2) =
        ‖a 0‖ ^ 2 + 4 * ∑ r ∈ Finset.Ico (-(M : ℤ)) 0, ‖a r‖ ^ 2 := by
      rw [hIcc_zero, Finset.sum_insert hzero_notMem, hb0, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_Ico] at hr
      have hnotlt : ¬(r < -(M : ℤ)) := by omega
      have hne0 : r ≠ 0 := by omega
      simp only [b, hnotlt, hne0, ↓reduceIte, norm_mul, Complex.norm_ofNat, mul_pow]
      ring
    have hp_l2 : (∫ u : UnitAddCircle, ‖p u‖ ^ 2 ∂haarAddCircle) =
        ‖a 0‖ ^ 2 + 2 * ∑ r ∈ Finset.Ico (-(M : ℤ)) 0, ‖a r‖ ^ 2 := by
      rw [integral_norm_sq_trigPoly]
      have hsym : (∑ r ∈ Finset.Ioc 0 (M : ℤ), ‖a r‖ ^ 2) =
          ∑ r ∈ Finset.Ico (-(M : ℤ)) 0, ‖a r‖ ^ 2 := by
        refine Finset.sum_bij (fun r _ ↦ -r) ?_ ?_ ?_ ?_
        · intro r hr; rw [Finset.mem_Ioc] at hr; rw [Finset.mem_Ico]; omega
        · intro r₁ _ r₂ _ h; omega
        · intro r hr
          exact ⟨-r, by rw [Finset.mem_Ico] at hr; rw [Finset.mem_Ioc]; omega, neg_neg r⟩
        · intro r _; rw [ha_symm, RCLike.norm_conj]
      rw [hIcc_union, Finset.sum_union hIcc_disj, hIcc_zero, Finset.sum_insert hzero_notMem, hsym]
      ring
    have hp_le_phi : (∫ u : UnitAddCircle, ‖p u‖ ^ 2 ∂haarAddCircle) ≤
        ∫ u : UnitAddCircle, (φ u + ε) ^ 2 ∂haarAddCircle := by
      refine integral_mono
        (integrable_haar_of_continuous ((continuous_finsetSum _ fun r _ ↦
          continuous_const.mul (fourier r).continuous).norm.pow 2))
        (integrable_haar_of_continuous ((hφ.add continuous_const).pow 2))
        fun u ↦ ?_
      rw [hp_eq u, Complex.norm_real, Real.norm_of_nonneg ((hφ0 u).trans (hq_re_bounds u).1)]
      exact sq_le_sq' (by linarith [hφ0 u, (hq_re_bounds u).1]) (hq_re_bounds u).2
    have hcomp : ‖a 0‖ ^ 2 + 4 * ∑ r ∈ Finset.Ico (-(M : ℤ)) 0, ‖a r‖ ^ 2 ≤
        2 * (‖a 0‖ ^ 2 + 2 * ∑ r ∈ Finset.Ico (-(M : ℤ)) 0, ‖a r‖ ^ 2) := by
      nlinarith [sq_nonneg ‖a 0‖]
    linarith

/-! ### Vanishing of positive Fourier coefficients of $\exp(H)$ -/

private lemma fourierCoeff_mul_nonpos_eq_zero {f : UnitAddCircle → ℂ} (hf : Continuous f)
    (hf0 : ∀ q : ℤ, 0 < q → fourierCoeff (T := 1) f q = 0)
    {S : Finset ℤ} (hS : ∀ r ∈ S, r ≤ 0) (a : ℤ → ℂ) {q : ℤ} (hq : 0 < q) :
    fourierCoeff (T := 1) (fun u ↦ f u * ∑ r ∈ S, a r * fourier r u) q = 0 := by
  have hfn : (fun u : UnitAddCircle ↦ f u * ∑ r ∈ S, a r * fourier r u) =
      ∑ r ∈ S, (fun u : UnitAddCircle ↦ a r * (fourier r u * f u)) := by
    ext u
    rw [Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hfn, fourierCoeff_sum S (fun r u ↦ a r * (fourier r u * f u))
    (fun r _ ↦ integrable_haar_of_continuous
      (continuous_const.mul ((fourier r).continuous.mul hf)))]
  rw [Finset.sum_apply]
  refine Finset.sum_eq_zero fun r hr ↦ ?_
  rw [fourierCoeff_const_mul, fourierCoeff_mul_fourier, hf0 (q - r) (by linarith [hS r hr]),
    mul_zero]

private lemma fourierCoeff_pow_nonpos_eq_zero {S : Finset ℤ} (hS : ∀ r ∈ S, r ≤ 0) (a : ℤ → ℂ)
    (d : ℕ) {q : ℤ} (hq : 0 < q) :
    fourierCoeff (T := 1) (fun u ↦ (∑ r ∈ S, a r * fourier r u) ^ d) q = 0 := by
  induction d generalizing q with
  | zero =>
    simp only [pow_zero]
    rw [fourierCoeff_const, Pi.single_eq_of_ne hq.ne']
  | succ d ih =>
    have hpow : (fun u : UnitAddCircle ↦ (∑ r ∈ S, a r * fourier r u) ^ (d + 1)) =
        fun u ↦ (∑ r ∈ S, a r * fourier r u) ^ d * ∑ r ∈ S, a r * fourier r u := by
      ext u; exact pow_succ _ d
    rw [hpow]
    have hcont : Continuous (fun u : UnitAddCircle ↦ (∑ r ∈ S, a r * fourier r u) ^ d) :=
      (continuous_finsetSum S fun r _ ↦ continuous_const.mul (fourier r).continuous).pow d
    exact fourierCoeff_mul_nonpos_eq_zero hcont (fun q' hq' ↦ ih hq') hS a hq

private lemma fourierCoeff_exp_nonpos_eq_zero {S : Finset ℤ} (hS : ∀ r ∈ S, r ≤ 0) (a : ℤ → ℂ)
    {q : ℤ} (hq : 0 < q) :
    fourierCoeff (T := 1) (fun u ↦ Complex.exp (∑ r ∈ S, a r * fourier r u)) q = 0 := by
  let H : UnitAddCircle → ℂ := fun u ↦ ∑ r ∈ S, a r * fourier r u
  let B : ℝ := ∑ r ∈ S, ‖a r‖
  have hH_cont : Continuous H :=
    continuous_finsetSum S fun r _ ↦ continuous_const.mul (fourier r).continuous
  have hH_bound : ∀ u : UnitAddCircle, ‖H u‖ ≤ B := fun u ↦ by
    calc ‖H u‖ ≤ ∑ r ∈ S, ‖a r * fourier r u‖ := norm_sum_le S _
      _ = ∑ r ∈ S, ‖a r‖ := Finset.sum_congr rfl fun r _ ↦ by
        rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one]
  have hexp_tsum : ∀ u : UnitAddCircle,
      fourier (-q) u * Complex.exp (H u) =
        ∑' d : ℕ, fourier (-q) u * (H u ^ d / (d.factorial : ℂ)) := fun u ↦ by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div, ← tsum_mul_left]
  change ∫ u : UnitAddCircle, fourier (-q) u • Complex.exp (H u) ∂haarAddCircle = 0
  simp_rw [smul_eq_mul, hexp_tsum]
  rw [← integral_tsum_of_summable_integral_norm]
  · have hzero : ∀ d : ℕ,
        (∫ u : UnitAddCircle,
          fourier (-q) u * (H u ^ d / (d.factorial : ℂ)) ∂haarAddCircle) = 0 := by
      intro d
      have hterm : (fun u : UnitAddCircle ↦ fourier (-q) u * (H u ^ d / (d.factorial : ℂ))) =
          fun u ↦ ((d.factorial : ℂ)⁻¹) * (fourier (-q) u * H u ^ d) := by
        ext u; ring
      rw [hterm, integral_const_mul]
      have hfc : (∫ u : UnitAddCircle, fourier (-q) u * H u ^ d ∂haarAddCircle) =
          fourierCoeff (T := 1) (fun u ↦ H u ^ d) q := by
        simp [fourierCoeff, smul_eq_mul]
      rw [hfc, fourierCoeff_pow_nonpos_eq_zero hS a d hq, mul_zero]
    simp_rw [hzero, tsum_zero]
  · intro d
    exact integrable_haar_of_continuous
      ((fourier (-q)).continuous.mul ((hH_cont.pow d).div_const _))
  · refine Summable.of_nonneg_of_le (fun d ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun d ↦ ?_)
      (Real.summable_pow_div_factorial B)
    have hle : (∫ u : UnitAddCircle, ‖fourier (-q) u * (H u ^ d / (d.factorial : ℂ))‖
        ∂haarAddCircle) ≤ ∫ _ : UnitAddCircle, (B ^ d / (d.factorial : ℝ)) ∂haarAddCircle := by
      refine integral_mono
        (integrable_haar_of_continuous
          (((fourier (-q)).continuous.mul ((hH_cont.pow d).div_const _)).norm))
        (integrable_const _) fun u ↦ ?_
      rw [norm_mul, fourier_apply, Circle.norm_coe, one_mul, norm_div, norm_pow,
        Complex.norm_natCast]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hH_bound u) d)
        (Nat.cast_nonneg _)
    simpa [Measure.real] using hle

/-! ### Main quantitative McGehee–Pigno–Smith $L^1$ lower bound -/

/-- **Quantitative McGehee–Pigno–Smith $L^1$ lower bound on `UnitAddCircle`** with explicit
absolute constant $1/80$: for every $N \in \mathbb{N}$, strictly increasing
$n : \mathrm{Fin}\,N \to \mathbb{Z}$, and $c : \mathrm{Fin}\,N \to \mathbb{C}$,
$$\frac{1}{80} \sum_{j = 0}^{N - 1} \frac{\|c_j\|}{j + 1} \le
  \int_{\mathrm{UnitAddCircle}} \left\|\sum_{j = 0}^{N - 1} c_j e_{n_j}(u)\right\|\,du.$$ -/
theorem mcGeheePignoSmith_l1_lower_bound_const (N : ℕ) (n : Fin N → ℤ) (c : Fin N → ℂ)
    (hmono : StrictMono n) :
    (1 / 80 : ℝ) * ∑ j : Fin N, ‖c j‖ / ((j : ℕ) + 1 : ℝ) ≤
      ∫ u : UnitAddCircle, ‖∑ j : Fin N, c j * fourier (n j) u‖ := by
  let f : ℕ → UnitAddCircle → ℂ := fun k u ↦
    (((4 : ℝ)⁻¹ ^ k : ℝ) : ℂ) * ∑ j ∈ blockSet N k, unitSign (c j) * fourier (n j) u
  have hf_cont : ∀ k : ℕ, Continuous (f k) := fun k ↦
    continuous_const.mul (continuous_finsetSum _ fun j _ ↦
      continuous_const.mul (fourier (n j)).continuous)
  have hf_norm_le_one : ∀ (k : ℕ) (u : UnitAddCircle), ‖f k u‖ ≤ 1 := fun k u ↦ by
    have h4 : (0 : ℝ) ≤ (4 : ℝ)⁻¹ ^ k := by positivity
    calc ‖f k u‖
        = (4 : ℝ)⁻¹ ^ k * ‖∑ j ∈ blockSet N k, unitSign (c j) * fourier (n j) u‖ := by
          simp only [f, norm_mul, Complex.norm_real, Real.norm_of_nonneg h4]
      _ ≤ (4 : ℝ)⁻¹ ^ k * ∑ j ∈ blockSet N k, ‖unitSign (c j) * fourier (n j) u‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) h4
      _ ≤ (4 : ℝ)⁻¹ ^ k * ∑ _j ∈ blockSet N k, (1 : ℝ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) h4
          rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one]
          exact norm_unitSign_le_one (c j)
      _ = (4 : ℝ)⁻¹ ^ k * ((blockSet N k).card : ℝ) := by simp
      _ ≤ (4 : ℝ)⁻¹ ^ k * ((4 : ℝ) ^ k) := by
          refine mul_le_mul_of_nonneg_left ?_ h4
          exact_mod_cast card_blockSet_le N k
      _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ (by norm_num : (4 : ℝ) ≠ 0), one_pow]
  have hf_coeff : ∀ (k : ℕ) (q : ℤ),
      fourierCoeff (T := 1) (f k) q =
        ∑ j ∈ blockSet N k, if q = n j then (((4 : ℝ)⁻¹ ^ k : ℝ) : ℂ) * unitSign (c j) else 0 := by
    intro k q
    let term : Fin N → UnitAddCircle → ℂ := fun j u ↦
      ((((4 : ℝ)⁻¹ ^ k : ℝ) : ℂ) * unitSign (c j)) * fourier (n j) u
    have hrew : f k = ∑ j ∈ blockSet N k, term j := by
      ext u
      simp only [f, term, Finset.sum_apply, Finset.mul_sum, mul_assoc]
    have hterm_int : ∀ j ∈ blockSet N k, Integrable (term j) haarAddCircle := fun j _ ↦
      integrable_haar_of_continuous (continuous_const.mul (fourier (n j)).continuous)
    rw [hrew, fourierCoeff_sum (blockSet N k) term hterm_int, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [term]
    rw [fourierCoeff_const_mul, fourierCoeff_fourier, Pi.single_apply]
    split_ifs <;> simp
  have hf_coeff_mem : ∀ (k : ℕ) {j : Fin N}, j ∈ blockSet N k →
      fourierCoeff (T := 1) (f k) (n j) = (((4 : ℝ)⁻¹ ^ k : ℝ) : ℂ) * unitSign (c j) := by
    intro k j hj
    rw [hf_coeff, Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      have hne : n j ≠ n i := fun heq ↦ hij (hmono.injective heq.symm)
      simp only [hne, ↓reduceIte]
    · intro hnot; exact absurd hj hnot
  have hf_coeff_not_mem : ∀ (k : ℕ) {j : Fin N}, j ∉ blockSet N k →
      fourierCoeff (T := 1) (f k) (n j) = 0 := by
    intro k j hj
    rw [hf_coeff]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hne : n j ≠ n i := fun heq ↦ hj (hmono.injective heq ▸ hi)
    simp only [hne, ↓reduceIte]
  have hf_l2_sq : ∀ k : ℕ,
      (∫ u : UnitAddCircle, ‖f k u‖ ^ 2 ∂haarAddCircle) ≤ (4 : ℝ)⁻¹ ^ k := by
    intro k
    have h4 : (0 : ℝ) ≤ (4 : ℝ)⁻¹ ^ k := by positivity
    let S_img : Finset ℤ := (blockSet N k).image n
    let coeff : ℤ → ℂ := fun q ↦ fourierCoeff (T := 1) (f k) q
    have hf_trig : ∀ u : UnitAddCircle, f k u = ∑ q ∈ S_img, coeff q * fourier q u := by
      intro u
      rw [Finset.sum_image (fun i _ j _ hij ↦ hmono.injective hij)]
      simp only [f, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [coeff, hf_coeff_mem k hj, mul_assoc]
    simp_rw [hf_trig]
    rw [integral_norm_sq_trigPoly,
      Finset.sum_image (fun i _ j _ hij ↦ hmono.injective hij)]
    calc ∑ j ∈ blockSet N k, ‖coeff (n j)‖ ^ 2
        ≤ ∑ _j ∈ blockSet N k, ((4 : ℝ)⁻¹ ^ k) ^ 2 := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          simp only [coeff, hf_coeff_mem k hj, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg h4]
          have hle : (4 : ℝ)⁻¹ ^ k * ‖unitSign (c j)‖ ≤ (4 : ℝ)⁻¹ ^ k :=
            mul_le_of_le_one_right h4 (norm_unitSign_le_one (c j))
          exact sq_le_sq' (by nlinarith [norm_nonneg (unitSign (c j))]) hle
      _ = ((blockSet N k).card : ℝ) * ((4 : ℝ)⁻¹ ^ k) ^ 2 := by simp
      _ ≤ ((4 : ℝ) ^ k) * ((4 : ℝ)⁻¹ ^ k) ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          exact_mod_cast card_blockSet_le N k
      _ = (4 : ℝ)⁻¹ ^ k := by
          rw [sq, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num : (4 : ℝ) ≠ 0),
            one_pow, one_mul]
  have hf_l2 : ∀ k : ℕ,
      Real.sqrt (∫ u : UnitAddCircle, ‖f k u‖ ^ 2 ∂haarAddCircle) ≤ (2 : ℝ)⁻¹ ^ k := fun k ↦ by
    have h4eq : (4 : ℝ)⁻¹ ^ k = ((2 : ℝ)⁻¹ ^ k) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    calc Real.sqrt (∫ u : UnitAddCircle, ‖f k u‖ ^ 2 ∂haarAddCircle)
        ≤ Real.sqrt (((2 : ℝ)⁻¹ ^ k) ^ 2) := Real.sqrt_le_sqrt (h4eq ▸ hf_l2_sq k)
      _ = (2 : ℝ)⁻¹ ^ k := Real.sqrt_sq (by positivity)
  have hex : ∀ k : ℕ, ∃ (M : ℕ) (b : ℤ → ℂ),
      (∀ r : ℤ, r < -(M : ℤ) → b r = 0) ∧
      (∀ u : UnitAddCircle,
        ‖f k u‖ ≤ (∑ r ∈ Finset.Icc (-(M : ℤ)) 0, b r * fourier r u).re) ∧
      (∫ u : UnitAddCircle, ‖∑ r ∈ Finset.Icc (-(M : ℤ)) 0, b r * fourier r u‖ ^ 2 ∂haarAddCircle) ≤
        2 * ∫ u : UnitAddCircle, (‖f k u‖ + (2 : ℝ)⁻¹ ^ k) ^ 2 ∂haarAddCircle :=
    fun k ↦ exists_nonpos_trigPoly_majorant (hf_cont k).norm (fun _ ↦ norm_nonneg _) (by positivity)
  choose M b hb_zero hh_re hh_l2_raw using hex
  let h : ℕ → UnitAddCircle → ℂ := fun k u ↦
    ∑ r ∈ Finset.Icc (-(M k : ℤ)) 0, b k r * fourier r u
  have hh_cont : ∀ k : ℕ, Continuous (h k) := fun k ↦
    continuous_finsetSum _ fun r _ ↦ continuous_const.mul (fourier r).continuous
  have hh_l2 : ∀ k : ℕ,
      Real.sqrt (∫ u : UnitAddCircle, ‖h k u‖ ^ 2 ∂haarAddCircle) ≤ 3 * (2 : ℝ)⁻¹ ^ k := by
    intro k
    have hsq_pt : ∀ u : UnitAddCircle,
        (‖f k u‖ + (2 : ℝ)⁻¹ ^ k) ^ 2 ≤ 2 * ‖f k u‖ ^ 2 + 2 * ((2 : ℝ)⁻¹ ^ k) ^ 2 := fun u ↦ by
      nlinarith [sq_nonneg (‖f k u‖ - (2 : ℝ)⁻¹ ^ k)]
    have hbound : (∫ u : UnitAddCircle, ‖h k u‖ ^ 2 ∂haarAddCircle) ≤ (3 * (2 : ℝ)⁻¹ ^ k) ^ 2 := by
      have hint_2f : Integrable (fun u : UnitAddCircle ↦ 2 * ‖f k u‖ ^ 2) haarAddCircle :=
        integrable_haar_of_continuous (continuous_const.mul ((hf_cont k).norm.pow 2))
      have hint_le : (∫ u : UnitAddCircle, (‖f k u‖ + (2 : ℝ)⁻¹ ^ k) ^ 2 ∂haarAddCircle) ≤
          ∫ u : UnitAddCircle, (2 * ‖f k u‖ ^ 2 + 2 * ((2 : ℝ)⁻¹ ^ k) ^ 2) ∂haarAddCircle :=
        integral_mono
          (integrable_haar_of_continuous (((hf_cont k).norm.add continuous_const).pow 2))
          (hint_2f.add (integrable_const _))
          hsq_pt
      rw [integral_add hint_2f (integrable_const _), integral_const_mul, integral_const] at hint_le
      have h4eq : ((2 : ℝ)⁻¹ ^ k) ^ 2 = (4 : ℝ)⁻¹ ^ k := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have hvol : haarAddCircle.real (Set.univ : Set UnitAddCircle) = 1 := by
        simp [Measure.real]
      rw [hvol, smul_eq_mul, one_mul, h4eq] at hint_le
      have hraw : (∫ u : UnitAddCircle, ‖h k u‖ ^ 2 ∂haarAddCircle) ≤ 8 * (4 : ℝ)⁻¹ ^ k := by
        have hfk := hf_l2_sq k
        linarith [hh_l2_raw k]
      have h9 : (3 * (2 : ℝ)⁻¹ ^ k) ^ 2 = 9 * (4 : ℝ)⁻¹ ^ k := by
        rw [mul_pow, h4eq]; norm_num
      rw [h9]
      linarith [show (0 : ℝ) ≤ (4 : ℝ)⁻¹ ^ k by positivity]
    calc Real.sqrt (∫ u : UnitAddCircle, ‖h k u‖ ^ 2 ∂haarAddCircle)
        ≤ Real.sqrt ((3 * (2 : ℝ)⁻¹ ^ k) ^ 2) := Real.sqrt_le_sqrt hbound
      _ = 3 * (2 : ℝ)⁻¹ ^ k := Real.sqrt_sq (by positivity)
  let α : ℝ := 1 / 16
  let β : ℝ := 1 / 20
  have hα_nn : 0 ≤ α := by norm_num [α]
  have hβ_nn : 0 ≤ β := by norm_num [β]
  let F : ℕ → UnitAddCircle → ℂ := Nat.rec (fun _ ↦ 0) fun k prev u ↦
    prev u * Complex.exp (-(α : ℂ) * h k u) + (β : ℂ) * f k u
  have hF_cont : ∀ m : ℕ, Continuous (F m) := fun m ↦ by
    induction m with
    | zero => exact continuous_const
    | succ k ih =>
      exact (ih.mul (Complex.continuous_exp.comp (continuous_const.mul (hh_cont k)))).add
        (continuous_const.mul (hf_cont k))
  have hF_norm_le_one : ∀ (m : ℕ) (u : UnitAddCircle), ‖F m u‖ ≤ 1 := fun m u ↦ by
    induction m with
    | zero => simp [F]
    | succ k ih =>
      change ‖F k u * Complex.exp (-(α : ℂ) * h k u) + (β : ℂ) * f k u‖ ≤ 1
      have hre : (-(α : ℂ) * h k u).re = -α * (h k u).re := by simp
      have hexp_le : ‖Complex.exp (-(α : ℂ) * h k u)‖ ≤ Real.exp (-‖f k u‖ / 16) := by
        rw [Complex.norm_exp, hre]
        refine Real.exp_le_exp.mpr ?_
        have hre_ge := hh_re k u
        change ‖f k u‖ ≤ (h k u).re at hre_ge
        simp only [α]
        linarith
      calc ‖F k u * Complex.exp (-(α : ℂ) * h k u) + (β : ℂ) * f k u‖
          ≤ ‖F k u * Complex.exp (-(α : ℂ) * h k u)‖ + ‖(β : ℂ) * f k u‖ := norm_add_le _ _
        _ = ‖F k u‖ * ‖Complex.exp (-(α : ℂ) * h k u)‖ + β * ‖f k u‖ := by
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ_nn]
        _ ≤ 1 * Real.exp (-‖f k u‖ / 16) + ‖f k u‖ / 20 := by
            have hprod : ‖F k u‖ * ‖Complex.exp (-(α : ℂ) * h k u)‖ ≤
                1 * Real.exp (-‖f k u‖ / 16) :=
              mul_le_mul ih hexp_le (norm_nonneg _) zero_le_one
            simp only [β]
            linarith
        _ ≤ 1 := by
            rw [one_mul]
            exact exp_neg_div_16_add_div_20_le_one (norm_nonneg _) (hf_norm_le_one k u)
  have hF_closed : ∀ (m : ℕ) (u : UnitAddCircle),
      F m u = (β : ℂ) * ∑ ℓ ∈ Finset.range m,
        f ℓ u * Complex.exp (-(α : ℂ) * ∑ r ∈ Finset.Ico (ℓ + 1) m, h r u) := by
    intro m u
    induction m with
    | zero => simp [F]
    | succ m ih =>
      change F m u * Complex.exp (-(α : ℂ) * h m u) + (β : ℂ) * f m u = _
      rw [ih, Finset.sum_range_succ, mul_add]
      congr 1
      · rw [mul_assoc, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
        rw [Finset.mem_range] at hℓ
        rw [mul_assoc, ← Complex.exp_add, ← mul_add,
          ← Finset.sum_Ico_succ_top (by omega : ℓ + 1 ≤ m)]
      · simp
  let E : ℕ → UnitAddCircle → ℂ := fun ℓ u ↦
    Complex.exp (-(α : ℂ) * ∑ r ∈ Finset.Ico (ℓ + 1) N, h r u)
  have hE_cont : ∀ ℓ : ℕ, Continuous (E ℓ) := fun ℓ ↦
    Complex.continuous_exp.comp
      (continuous_const.mul (continuous_finsetSum _ fun r _ ↦ hh_cont r))
  have hE_nonpos : ∀ (ℓ : ℕ) (q : ℤ), 0 < q → fourierCoeff (T := 1) (E ℓ) q = 0 := by
    intro ℓ q hq
    let Mmax : ℕ := (Finset.Ico (ℓ + 1) N).sup M
    let B : ℤ → ℂ := fun m ↦ -(α : ℂ) * ∑ r ∈ Finset.Ico (ℓ + 1) N, b r m
    have hH_eq : ∀ u : UnitAddCircle,
        -(α : ℂ) * (∑ r ∈ Finset.Ico (ℓ + 1) N, h r u) =
          ∑ m ∈ Finset.Icc (-(Mmax : ℤ)) 0, B m * fourier m u := fun u ↦ by
      have hsub : ∀ r ∈ Finset.Ico (ℓ + 1) N,
          h r u = ∑ m ∈ Finset.Icc (-(Mmax : ℤ)) 0, b r m * fourier m u := fun r hr ↦ by
        have hle : M r ≤ Mmax := Finset.le_sup (f := M) hr
        refine Finset.sum_subset (fun m hm ↦ ?_) (fun m hm hnot ↦ ?_)
        · rw [Finset.mem_Icc] at hm ⊢; omega
        · rw [Finset.mem_Icc] at hm hnot
          have hlt : m < -(M r : ℤ) := by omega
          simp [hb_zero r m hlt]
      rw [Finset.sum_congr rfl hsub, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [B, Finset.sum_mul, mul_assoc]
    have hE_eq : E ℓ = fun u ↦ Complex.exp (∑ m ∈ Finset.Icc (-(Mmax : ℤ)) 0, B m * fourier m u) :=
      funext fun u ↦ congr_arg Complex.exp (hH_eq u)
    rw [hE_eq]
    exact fourierCoeff_exp_nonpos_eq_zero (fun m hm ↦ (Finset.mem_Icc.mp hm).2) B hq
  have hE_sub_one_l2 : ∀ ℓ : ℕ,
      Real.sqrt (∫ u : UnitAddCircle, ‖E ℓ u - 1‖ ^ 2 ∂haarAddCircle) ≤
        (3 / 16 : ℝ) * (2 : ℝ)⁻¹ ^ ℓ := by
    intro ℓ
    have hpt : ∀ u : UnitAddCircle,
        ‖E ℓ u - 1‖ ≤ ∑ r ∈ Finset.Ico (ℓ + 1) N, α * ‖h r u‖ := fun u ↦ by
      let z : ℂ := (α : ℂ) * ∑ r ∈ Finset.Ico (ℓ + 1) N, h r u
      have hz_re : 0 ≤ z.re := by
        have hre : z.re = α * ∑ r ∈ Finset.Ico (ℓ + 1) N, (h r u).re := by
          simp [z, Complex.re_sum]
        rw [hre]
        exact mul_nonneg hα_nn (Finset.sum_nonneg fun r _ ↦
          (norm_nonneg (f r u)).trans (hh_re r u))
      have hneg : -(α : ℂ) * ∑ r ∈ Finset.Ico (ℓ + 1) N, h r u = -z := by
        simp [z]
      calc ‖E ℓ u - 1‖ = ‖Complex.exp (-z) - 1‖ := by simp only [E, hneg]
        _ ≤ ‖z‖ := norm_exp_neg_sub_one_le hz_re
        _ = α * ‖∑ r ∈ Finset.Ico (ℓ + 1) N, h r u‖ := by
            simp only [z, norm_mul, Complex.norm_real, Real.norm_of_nonneg hα_nn]
        _ ≤ α * ∑ r ∈ Finset.Ico (ℓ + 1) N, ‖h r u‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) hα_nn
        _ = ∑ r ∈ Finset.Ico (ℓ + 1) N, α * ‖h r u‖ := Finset.mul_sum _ _ _
    have hint_le : (∫ u : UnitAddCircle, ‖E ℓ u - 1‖ ^ 2 ∂haarAddCircle) ≤
        ∫ u : UnitAddCircle, (∑ r ∈ Finset.Ico (ℓ + 1) N, α * ‖h r u‖) ^ 2 ∂haarAddCircle :=
      integral_mono
        (integrable_haar_of_continuous (((hE_cont ℓ).sub continuous_const).norm.pow 2))
        (integrable_haar_of_continuous ((continuous_finsetSum _ fun r _ ↦
          continuous_const.mul (hh_cont r).norm).pow 2))
        fun u ↦ sq_le_sq' (by linarith [norm_nonneg (E ℓ u - 1), hpt u]) (hpt u)
    have hmink := sqrt_integral_sum_sq_le (Finset.Ico (ℓ + 1) N)
      (fun r u ↦ α * ‖h r u‖)
      (fun r _ ↦ continuous_const.mul (hh_cont r).norm)
      (fun r _ u ↦ mul_nonneg hα_nn (norm_nonneg _))
    have hterm : ∀ r ∈ Finset.Ico (ℓ + 1) N,
        Real.sqrt (∫ u : UnitAddCircle, (α * ‖h r u‖) ^ 2 ∂haarAddCircle) ≤
          (3 / 16 : ℝ) * (2 : ℝ)⁻¹ ^ r := fun r _ ↦ by
      have hsq : (fun u : UnitAddCircle ↦ (α * ‖h r u‖) ^ 2) =
          fun u ↦ α ^ 2 * ‖h r u‖ ^ 2 := funext fun u ↦ mul_pow α ‖h r u‖ 2
      rw [hsq, integral_const_mul, Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq hα_nn]
      calc α * Real.sqrt (∫ u : UnitAddCircle, ‖h r u‖ ^ 2 ∂haarAddCircle)
          ≤ α * (3 * (2 : ℝ)⁻¹ ^ r) := mul_le_mul_of_nonneg_left (hh_l2 r) hα_nn
        _ = (3 / 16 : ℝ) * (2 : ℝ)⁻¹ ^ r := by simp only [α]; ring
    have hgeom := geom_sum_Ico_le (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num) (ℓ + 1) N
    calc Real.sqrt (∫ u : UnitAddCircle, ‖E ℓ u - 1‖ ^ 2 ∂haarAddCircle)
        ≤ Real.sqrt (∫ u : UnitAddCircle, (∑ r ∈ Finset.Ico (ℓ + 1) N, α * ‖h r u‖) ^ 2
            ∂haarAddCircle) := Real.sqrt_le_sqrt hint_le
      _ ≤ ∑ r ∈ Finset.Ico (ℓ + 1) N,
            Real.sqrt (∫ u : UnitAddCircle, (α * ‖h r u‖) ^ 2 ∂haarAddCircle) := hmink
      _ ≤ ∑ r ∈ Finset.Ico (ℓ + 1) N, (3 / 16 : ℝ) * (2 : ℝ)⁻¹ ^ r := Finset.sum_le_sum hterm
      _ = (3 / 16 : ℝ) * ∑ r ∈ Finset.Ico (ℓ + 1) N, (2 : ℝ)⁻¹ ^ r := (Finset.mul_sum _ _ _).symm
      _ ≤ (3 / 16 : ℝ) * ((2 : ℝ)⁻¹ ^ (ℓ + 1) / (1 - (2 : ℝ)⁻¹)) :=
          mul_le_mul_of_nonneg_left hgeom (by norm_num)
      _ = (3 / 16 : ℝ) * (2 : ℝ)⁻¹ ^ ℓ := by rw [pow_succ]; ring
  have hpointwise_coeff : ∀ j : Fin N,
      (1 / 80 : ℝ) * (‖c j‖ / ((j : ℕ) + 1 : ℝ)) ≤
        (c j * star (fourierCoeff (T := 1) (F N) (n j))).re := by
    intro j
    have hj_lt : j.val < blockStart N := lt_of_lt_of_le j.isLt (le_blockStart N)
    obtain ⟨k, hkN, hjk_lo, hjk_hi⟩ := exists_block_mem_of_lt hj_lt
    have hj_mem : j ∈ blockSet N k := by
      simp only [blockSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hjk_lo, hjk_hi⟩
    have hlow_zero : ∀ ℓ ∈ Finset.range k,
        fourierCoeff (T := 1) (fun u ↦ f ℓ u * E ℓ u) (n j) = 0 := by
      intro ℓ hℓ
      rw [Finset.mem_range] at hℓ
      let term : Fin N → UnitAddCircle → ℂ := fun i u ↦
        ((((4 : ℝ)⁻¹ ^ ℓ : ℝ) : ℂ) * unitSign (c i)) * (fourier (n i) u * E ℓ u)
      have hfn : (fun u : UnitAddCircle ↦ f ℓ u * E ℓ u) = ∑ i ∈ blockSet N ℓ, term i := by
        ext u
        simp only [f, term, Finset.sum_apply, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      have hterm_int : ∀ i ∈ blockSet N ℓ, Integrable (term i) haarAddCircle := fun i _ ↦
        integrable_haar_of_continuous (continuous_const.mul ((fourier (n i)).continuous.mul
          (hE_cont ℓ)))
      rw [hfn, fourierCoeff_sum (blockSet N ℓ) term hterm_int, Finset.sum_apply]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      dsimp only [term]
      rw [fourierCoeff_const_mul, fourierCoeff_mul_fourier]
      simp only [blockSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hi_lt_j : i < j := by
        have hstep : blockStart (ℓ + 1) ≤ blockStart k := blockStart_mono (by omega)
        exact Fin.lt_def.mpr (by omega)
      have hpos : 0 < n j - n i := sub_pos.mpr (hmono hi_lt_j)
      rw [hE_nonpos ℓ (n j - n i) hpos, mul_zero]
    have hcoeff_F : fourierCoeff (T := 1) (F N) (n j) =
        (β : ℂ) * (((4 : ℝ)⁻¹ ^ k : ℝ) : ℂ) * unitSign (c j) +
          (β : ℂ) * ∑ ℓ ∈ Finset.Ico k N,
            fourierCoeff (T := 1) (fun u ↦ f ℓ u * (E ℓ u - 1)) (n j) := by
      let prod : ℕ → UnitAddCircle → ℂ := fun ℓ u ↦ f ℓ u * E ℓ u
      have hF_eq : F N = fun u ↦ (β : ℂ) * ∑ ℓ ∈ Finset.range N, prod ℓ u :=
        funext fun u ↦ hF_closed N u
      rw [hF_eq, fourierCoeff_const_mul]
      have hsum_fn : (fun u : UnitAddCircle ↦ ∑ ℓ ∈ Finset.range N, prod ℓ u) =
          ∑ ℓ ∈ Finset.range N, prod ℓ := by
        ext u; simp
      have hprod_int : ∀ ℓ ∈ Finset.range N, Integrable (prod ℓ) haarAddCircle := fun ℓ _ ↦
        integrable_haar_of_continuous ((hf_cont ℓ).mul (hE_cont ℓ))
      rw [hsum_fn, fourierCoeff_sum (Finset.range N) prod hprod_int, Finset.sum_apply]
      have hsplit : Finset.range N = Finset.range k ∪ Finset.Ico k N := by
        ext ℓ; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range k) (Finset.Ico k N) :=
        Finset.disjoint_left.mpr fun ℓ h1 h2 ↦ by
          rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
      rw [hsplit, Finset.sum_union hdisj, Finset.sum_eq_zero hlow_zero, zero_add]
      have hdecomp : ∀ ℓ ∈ Finset.Ico k N,
          fourierCoeff (T := 1) (prod ℓ) (n j) =
            fourierCoeff (T := 1) (f ℓ) (n j) +
              fourierCoeff (T := 1) (fun u ↦ f ℓ u * (E ℓ u - 1)) (n j) := fun ℓ _ ↦ by
        let err : UnitAddCircle → ℂ := fun u ↦ f ℓ u * (E ℓ u - 1)
        have herr_int : Integrable err haarAddCircle :=
          integrable_haar_of_continuous ((hf_cont ℓ).mul ((hE_cont ℓ).sub continuous_const))
        have hadd : prod ℓ = f ℓ + err := by
          ext u; simp only [prod, err, Pi.add_apply]; ring
        rw [hadd, fourierCoeff_add (integrable_haar_of_continuous (hf_cont ℓ)) herr_int,
          Pi.add_apply]
      rw [Finset.sum_congr rfl hdecomp, Finset.sum_add_distrib]
      have hmain : (∑ ℓ ∈ Finset.Ico k N, fourierCoeff (T := 1) (f ℓ) (n j)) =
          (((4 : ℝ)⁻¹ ^ k : ℝ) : ℂ) * unitSign (c j) := by
        rw [Finset.sum_eq_single k]
        · exact hf_coeff_mem k hj_mem
        · intro ℓ hℓ hℓk
          rw [Finset.mem_Ico] at hℓ
          have hnotmem : j ∉ blockSet N ℓ := by
            simp only [blockSet, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt]
            intro hge
            have hstep : blockStart (k + 1) ≤ blockStart ℓ := blockStart_mono (by omega)
            omega
          exact hf_coeff_not_mem ℓ hnotmem
        · intro hnot
          exact absurd (Finset.mem_Ico.mpr ⟨le_rfl, hkN⟩) hnot
      rw [hmain]
      ring
    have herr_term : ∀ ℓ ∈ Finset.Ico k N,
        ‖fourierCoeff (T := 1) (fun u ↦ f ℓ u * (E ℓ u - 1)) (n j)‖ ≤
          (3 / 16 : ℝ) * (4 : ℝ)⁻¹ ^ ℓ := fun ℓ _ ↦ by
      have h1 : ‖fourierCoeff (T := 1) (fun u ↦ f ℓ u * (E ℓ u - 1)) (n j)‖ ≤
          ∫ u : UnitAddCircle, ‖f ℓ u‖ * ‖E ℓ u - 1‖ ∂haarAddCircle := by
        calc ‖fourierCoeff (T := 1) (fun u ↦ f ℓ u * (E ℓ u - 1)) (n j)‖
            = ‖∫ u : UnitAddCircle, fourier (-(n j)) u * (f ℓ u * (E ℓ u - 1)) ∂haarAddCircle‖ := by
              simp [fourierCoeff, smul_eq_mul]
          _ ≤ ∫ u : UnitAddCircle, ‖fourier (-(n j)) u * (f ℓ u * (E ℓ u - 1))‖ ∂haarAddCircle :=
              norm_integral_le_integral_norm _
          _ = ∫ u : UnitAddCircle, ‖f ℓ u‖ * ‖E ℓ u - 1‖ ∂haarAddCircle := by
              refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
              dsimp only
              rw [norm_mul, norm_mul, fourier_apply, Circle.norm_coe, one_mul]
      have hE_sub_cont : Continuous (fun u : UnitAddCircle ↦ ‖E ℓ u - 1‖) :=
        ((hE_cont ℓ).sub continuous_const).norm
      have hcs : (∫ u : UnitAddCircle, ‖f ℓ u‖ * ‖E ℓ u - 1‖ ∂haarAddCircle) ≤
          Real.sqrt (∫ u : UnitAddCircle, ‖f ℓ u‖ ^ 2 ∂haarAddCircle) *
            Real.sqrt (∫ u : UnitAddCircle, ‖E ℓ u - 1‖ ^ 2 ∂haarAddCircle) :=
        integral_mul_le_sqrt_mul_sqrt (hf_cont ℓ).norm hE_sub_cont
          (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
      have hprod : Real.sqrt (∫ u : UnitAddCircle, ‖f ℓ u‖ ^ 2 ∂haarAddCircle) *
            Real.sqrt (∫ u : UnitAddCircle, ‖E ℓ u - 1‖ ^ 2 ∂haarAddCircle) ≤
          (2 : ℝ)⁻¹ ^ ℓ * ((3 / 16 : ℝ) * (2 : ℝ)⁻¹ ^ ℓ) :=
        mul_le_mul (hf_l2 ℓ) (hE_sub_one_l2 ℓ) (Real.sqrt_nonneg _) (by positivity)
      have h4eq :
          (2 : ℝ)⁻¹ ^ ℓ * ((3 / 16 : ℝ) * (2 : ℝ)⁻¹ ^ ℓ) = (3 / 16 : ℝ) * (4 : ℝ)⁻¹ ^ ℓ := by
        have hsq : (2 : ℝ)⁻¹ ^ ℓ * (2 : ℝ)⁻¹ ^ ℓ = (4 : ℝ)⁻¹ ^ ℓ := by
          rw [← mul_pow]; norm_num
        linarith
      exact h1.trans (hcs.trans (hprod.trans h4eq.le))
    have herr_sum : ‖fourierCoeff (T := 1) (F N) (n j) -
        (β : ℂ) * (((4 : ℝ)⁻¹ ^ k : ℝ) : ℂ) * unitSign (c j)‖ ≤ (1 / 80 : ℝ) * (4 : ℝ)⁻¹ ^ k := by
      have hdiff : fourierCoeff (T := 1) (F N) (n j) -
          (β : ℂ) * (((4 : ℝ)⁻¹ ^ k : ℝ) : ℂ) * unitSign (c j) =
          (β : ℂ) * ∑ ℓ ∈ Finset.Ico k N,
            fourierCoeff (T := 1) (fun u ↦ f ℓ u * (E ℓ u - 1)) (n j) := by
        rw [hcoeff_F]; ring
      rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ_nn]
      have hgeom := geom_sum_Ico_le (r := (4 : ℝ)⁻¹) (by norm_num) (by norm_num) k N
      calc β * ‖∑ ℓ ∈ Finset.Ico k N,
              fourierCoeff (T := 1) (fun u ↦ f ℓ u * (E ℓ u - 1)) (n j)‖
          ≤ β * ∑ ℓ ∈ Finset.Ico k N,
              ‖fourierCoeff (T := 1) (fun u ↦ f ℓ u * (E ℓ u - 1)) (n j)‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) hβ_nn
        _ ≤ β * ∑ ℓ ∈ Finset.Ico k N, (3 / 16 : ℝ) * (4 : ℝ)⁻¹ ^ ℓ :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum herr_term) hβ_nn
        _ = (3 / 320 : ℝ) * ∑ ℓ ∈ Finset.Ico k N, (4 : ℝ)⁻¹ ^ ℓ := by
            rw [← Finset.mul_sum]; simp only [β]; ring
        _ ≤ (3 / 320 : ℝ) * ((4 : ℝ)⁻¹ ^ k / (1 - (4 : ℝ)⁻¹)) :=
            mul_le_mul_of_nonneg_left hgeom (by norm_num)
        _ = (1 / 80 : ℝ) * (4 : ℝ)⁻¹ ^ k := by ring
    let w₀ : ℂ := (β : ℂ) * (((4 : ℝ)⁻¹ ^ k : ℝ) : ℂ) * unitSign (c j)
    let δ : ℂ := fourierCoeff (T := 1) (F N) (n j) - w₀
    have hsplit_re : (c j * star (fourierCoeff (T := 1) (F N) (n j))).re =
        β * (4 : ℝ)⁻¹ ^ k * ‖c j‖ + (c j * star δ).re := by
      have hw : fourierCoeff (T := 1) (F N) (n j) = w₀ + δ := by simp [δ]
      rw [hw, star_add, mul_add, Complex.add_re]
      congr 1
      have hstar_w0 : star w₀ = (β : ℂ) * (((4 : ℝ)⁻¹ ^ k : ℝ) : ℂ) * star (unitSign (c j)) := by
        simp [w₀, RCLike.star_def]
      rw [hstar_w0, show c j * ((β : ℂ) * (((4 : ℝ)⁻¹ ^ k : ℝ) : ℂ) * star (unitSign (c j))) =
          (β : ℂ) * (((4 : ℝ)⁻¹ ^ k : ℝ) : ℂ) * (c j * star (unitSign (c j))) by ring,
        mul_star_unitSign]
      norm_cast
    have herr_re : -(1 / 80 : ℝ) * (4 : ℝ)⁻¹ ^ k * ‖c j‖ ≤ (c j * star δ).re := by
      have habs : |(c j * star δ).re| ≤ (1 / 80 : ℝ) * (4 : ℝ)⁻¹ ^ k * ‖c j‖ := by
        calc |(c j * star δ).re| ≤ ‖c j * star δ‖ := Complex.abs_re_le_norm _
          _ = ‖c j‖ * ‖δ‖ := by rw [norm_mul, norm_star]
          _ ≤ ‖c j‖ * ((1 / 80 : ℝ) * (4 : ℝ)⁻¹ ^ k) :=
              mul_le_mul_of_nonneg_left herr_sum (norm_nonneg _)
          _ = (1 / 80 : ℝ) * (4 : ℝ)⁻¹ ^ k * ‖c j‖ := by ring
      linarith [(abs_le.mp habs).1]
    have h380 : (3 / 80 : ℝ) * (4 : ℝ)⁻¹ ^ k * ‖c j‖ ≤
        (c j * star (fourierCoeff (T := 1) (F N) (n j))).re := by
      rw [hsplit_re]
      simp only [β]
      linarith
    have h4k_le : (4 : ℝ) ^ k ≤ 3 * ((j : ℕ) + 1 : ℝ) := by
      have hnat : 4 ^ k ≤ 3 * (j.val + 1) := by
        have h3 := three_mul_blockStart_add_one k
        omega
      exact_mod_cast hnat
    have hinv_le : 1 / (3 * ((j : ℕ) + 1 : ℝ)) ≤ (4 : ℝ)⁻¹ ^ k := by
      rw [inv_pow, one_div]
      exact inv_anti₀ (by positivity) h4k_le
    have hfinal_j : (1 / 80 : ℝ) * (‖c j‖ / ((j : ℕ) + 1 : ℝ)) ≤
        (3 / 80 : ℝ) * (4 : ℝ)⁻¹ ^ k * ‖c j‖ := by
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hinv_le (by norm_num : (0 : ℝ) ≤ 3 / 80)) (norm_nonneg (c j))
      have hpos : ((j : ℕ) + 1 : ℝ) ≠ 0 := by positivity
      have hsimp : (3 / 80 : ℝ) * (1 / (3 * ((j : ℕ) + 1 : ℝ))) * ‖c j‖ =
          (1 / 80 : ℝ) * (‖c j‖ / ((j : ℕ) + 1 : ℝ)) := by
        field_simp [hpos]
      rwa [hsimp] at hmul
    exact hfinal_j.trans h380
  let g : UnitAddCircle → ℂ := fun u ↦ ∑ j : Fin N, c j * fourier (n j) u
  have hg_cont : Continuous g :=
    continuous_finsetSum _ fun j _ ↦ continuous_const.mul (fourier (n j)).continuous
  have hduality : (∑ j : Fin N, (c j * star (fourierCoeff (T := 1) (F N) (n j))).re) =
      ∫ u : UnitAddCircle, (g u * star (F N u)).re ∂haarAddCircle := by
    have hint_gF : Integrable (fun u : UnitAddCircle ↦ g u * star (F N u)) haarAddCircle :=
      integrable_haar_of_continuous (hg_cont.mul (Complex.continuous_conj.comp (hF_cont N)))
    have hre_int := integral_re hint_gF
    simp only [RCLike.re_to_complex] at hre_int
    rw [← Complex.re_sum, hre_int]
    congr 1
    have hexp : (fun u : UnitAddCircle ↦ g u * star (F N u)) =
        fun u ↦ ∑ j : Fin N, c j * (fourier (n j) u * star (F N u)) := by
      ext u
      simp only [g, Finset.sum_mul, mul_assoc]
    have hint_j : ∀ j ∈ (Finset.univ : Finset (Fin N)), Integrable
        (fun u : UnitAddCircle ↦ c j * (fourier (n j) u * star (F N u))) haarAddCircle :=
      fun j _ ↦ integrable_haar_of_continuous (continuous_const.mul
        ((fourier (n j)).continuous.mul (Complex.continuous_conj.comp (hF_cont N))))
    rw [hexp, integral_finsetSum Finset.univ hint_j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul]
    congr 1
    rw [RCLike.star_def, fourierCoeff, ← integral_conj]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only
    rw [smul_eq_mul, map_mul, ← fourier_neg, neg_neg]
  have hint_le : (∫ u : UnitAddCircle, (g u * star (F N u)).re ∂haarAddCircle) ≤
      ∫ u : UnitAddCircle, ‖g u‖ ∂haarAddCircle := by
    refine integral_mono
      (integrable_haar_of_continuous (Complex.continuous_re.comp
        (hg_cont.mul (Complex.continuous_conj.comp (hF_cont N)))))
      (integrable_haar_of_continuous hg_cont.norm) fun u ↦ ?_
    calc (g u * star (F N u)).re
        ≤ ‖g u * star (F N u)‖ := Complex.re_le_norm _
      _ = ‖g u‖ * ‖F N u‖ := by rw [norm_mul, norm_star]
      _ ≤ ‖g u‖ * 1 := mul_le_mul_of_nonneg_left (hF_norm_le_one N u) (norm_nonneg _)
      _ = ‖g u‖ := mul_one _
  have hhaar := integral_haarAddCircle (T := 1) (f := fun u : UnitAddCircle ↦ ‖g u‖)
  rw [inv_one, one_smul] at hhaar
  calc (1 / 80 : ℝ) * ∑ j : Fin N, ‖c j‖ / ((j : ℕ) + 1 : ℝ)
      = ∑ j : Fin N, (1 / 80 : ℝ) * (‖c j‖ / ((j : ℕ) + 1 : ℝ)) := Finset.mul_sum _ _ _
    _ ≤ ∑ j : Fin N, (c j * star (fourierCoeff (T := 1) (F N) (n j))).re :=
        Finset.sum_le_sum fun j _ ↦ hpointwise_coeff j
    _ = ∫ u : UnitAddCircle, (g u * star (F N u)).re ∂haarAddCircle := hduality
    _ ≤ ∫ u : UnitAddCircle, ‖g u‖ ∂haarAddCircle := hint_le
    _ = ∫ u : UnitAddCircle, ‖∑ j : Fin N, c j * fourier (n j) u‖ := hhaar

end McGeheePignoSmithProof

end AddCircle
