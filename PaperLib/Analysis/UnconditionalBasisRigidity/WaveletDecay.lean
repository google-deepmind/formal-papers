module

public import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscWavelet

/-!
# Analytic Wavelet Polynomials, Two-Packet Spatial Decay, and Derivative Pairing

This module constructs the analytic wavelet trigonometric polynomials `waveletPoly N I`,
proves exact $L^2(\mathbb{T})$ orthonormality and finite monomial expansion, establishes
uniform $N$-decay for the two-packet decomposition `waveletPos` + `waveletNeg` and for
the derivative-weighted dual kernels `waveletDualPos/Neg`, and proves the radial derivative
pairing identity `integral_poly_mul_star_packet_eq_deriv`.
-/

@[expose] public section

namespace WaveletDecay

open Complex Real Finset SmoothRamp PolydiscHardy PolydiscWavelet

/-! ### Section 1: Analytic wavelet polynomials, $L^2(\mathbb{T})$ orthonormality, and expansion -/

/-- Analytic wavelet trigonometric polynomial `waveletPoly N I z`. -/
noncomputable def waveletPoly (N : ℕ) (I : DyadicInterval) (z : ℂ) : ℂ :=
  ∑ n ∈ range (waveletSupportEnd I.level), (waveletCoeff N I n : ℂ) * z ^ n

theorem differentiable_waveletPoly (N : ℕ) (I : DyadicInterval) :
    Differentiable ℂ (waveletPoly N I) := by
  unfold waveletPoly
  exact Differentiable.fun_sum fun n _ ↦ (differentiable_id.pow n).const_mul _

theorem continuous_waveletPoly (N : ℕ) (I : DyadicInterval) :
    Continuous (waveletPoly N I) :=
  (differentiable_waveletPoly N I).continuous

theorem waveletPoly_eq_sum_of_le (N : ℕ) (I : DyadicInterval) {M : ℕ}
    (hM : waveletSupportEnd I.level ≤ M) (z : ℂ) :
    waveletPoly N I z = ∑ n ∈ range M, (waveletCoeff N I n : ℂ) * z ^ n := by
  unfold waveletPoly
  exact sum_subset (range_mono hM) fun n _ hnot ↦ by
    rw [mem_range, not_lt] at hnot
    simp [waveletCoeff_eq_zero_of_ge hnot]

/-- Orthogonality of complex exponentials `cexp (2πi m θ)` on `[0, 1]`. -/
theorem integral_exp_mul_star_exp (m n : ℕ) :
    ∫ θ in (0 : ℝ)..1,
      Complex.exp (2 * π * I * (m : ℂ) * (θ : ℂ)) *
        star (Complex.exp (2 * π * I * (n : ℂ) * (θ : ℂ))) =
      if m = n then 1 else 0 := by
  have hstar : ∀ θ : ℝ,
      Complex.exp (2 * π * I * (m : ℂ) * (θ : ℂ)) *
        star (Complex.exp (2 * π * I * (n : ℂ) * (θ : ℂ))) =
      Complex.exp ((2 * π * I * ((m : ℤ) - (n : ℤ) : ℤ)) * (θ : ℂ)) := by
    intro θ
    rw [RCLike.star_def, ← Complex.exp_conj]
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  simp_rw [hstar]
  split_ifs with hmn
  · subst hmn; simp
  · have hc : (2 * π * I * ((m : ℤ) - (n : ℤ) : ℤ) : ℂ) ≠ 0 := by
      have hne : ((m : ℤ) - (n : ℤ) : ℤ) ≠ 0 := by omega
      have hneC : (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hne
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero) hneC
    rw [integral_exp_mul_complex hc]
    have h1 : Complex.exp (2 * π * I * ((m : ℤ) - (n : ℤ) : ℤ) * (1 : ℝ)) = 1 := by
      rw [Complex.ofReal_one, mul_one, mul_comm]
      exact Complex.exp_int_mul_two_pi_mul_I ((m : ℤ) - (n : ℤ))
    rw [h1, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, zero_div]

theorem integral_waveletPoly_mul_star (N : ℕ) (I J : DyadicInterval) :
    ∫ θ in (0 : ℝ)..1,
      waveletPoly N I (Complex.exp (2 * π * Complex.I * (θ : ℂ))) *
        star (waveletPoly N J (Complex.exp (2 * π * Complex.I * (θ : ℂ)))) =
      if I = J then 1 else 0 := by
  set M := waveletSupportEnd (max I.level J.level)
  have hI : waveletSupportEnd I.level ≤ M := waveletSupportEnd_mono (le_max_left _ _)
  have hJ : waveletSupportEnd J.level ≤ M := waveletSupportEnd_mono (le_max_right _ _)
  have hexp_pow : ∀ (n : ℕ) (θ : ℝ),
      Complex.exp (2 * π * Complex.I * (θ : ℂ)) ^ n =
        Complex.exp (2 * π * Complex.I * (n : ℂ) * (θ : ℂ)) := by
    intro n θ; rw [← Complex.exp_natCast_mul]; congr 1; ring
  have hrew : ∀ θ : ℝ,
      waveletPoly N I (Complex.exp (2 * π * Complex.I * (θ : ℂ))) *
        star (waveletPoly N J (Complex.exp (2 * π * Complex.I * (θ : ℂ)))) =
      ∑ m ∈ range M, ∑ n ∈ range M,
        ((waveletCoeff N I m * waveletCoeff N J n : ℝ) : ℂ) *
          (Complex.exp (2 * π * Complex.I * (m : ℂ) * (θ : ℂ)) *
            star (Complex.exp (2 * π * Complex.I * (n : ℂ) * (θ : ℂ)))) := by
    intro θ
    rw [waveletPoly_eq_sum_of_le N I hI, waveletPoly_eq_sum_of_le N J hJ, star_sum, sum_mul]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun n _ ↦ ?_
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, hexp_pow m θ, hexp_pow n θ]
    push_cast; ring
  simp_rw [hrew]
  rw [intervalIntegral.integral_finsetSum fun m _ ↦
    Continuous.intervalIntegrable (by fun_prop) 0 1]
  have hinner : ∀ m ∈ range M,
      ∫ θ in (0 : ℝ)..1,
        ∑ n ∈ range M, ((waveletCoeff N I m * waveletCoeff N J n : ℝ) : ℂ) *
          (Complex.exp (2 * π * Complex.I * (m : ℂ) * (θ : ℂ)) *
            star (Complex.exp (2 * π * Complex.I * (n : ℂ) * (θ : ℂ)))) =
      ((waveletCoeff N I m * waveletCoeff N J m : ℝ) : ℂ) := by
    intro m hm
    rw [intervalIntegral.integral_finsetSum fun n _ ↦
      Continuous.intervalIntegrable (by fun_prop) 0 1]
    simp_rw [intervalIntegral.integral_const_mul, integral_exp_mul_star_exp, mul_ite, mul_one,
      mul_zero]
    rw [sum_ite_eq _ m]; simp [hm]
  rw [sum_congr rfl hinner, ← Complex.ofReal_sum, waveletCoeff_orthonormal N I J le_rfl]
  split_ifs <;> simp

theorem integral_exp_pow_mul_star_waveletPoly (N : ℕ) (I : DyadicInterval) (n : ℕ) :
    ∫ θ in (0 : ℝ)..1,
      Complex.exp (2 * π * Complex.I * (θ : ℂ)) ^ n *
        star (waveletPoly N I (Complex.exp (2 * π * Complex.I * (θ : ℂ)))) =
      (waveletCoeff N I n : ℂ) := by
  set M := max (waveletSupportEnd I.level) (n + 1)
  have hexp_pow : ∀ (m : ℕ) (θ : ℝ),
      Complex.exp (2 * π * Complex.I * (θ : ℂ)) ^ m =
        Complex.exp (2 * π * Complex.I * (m : ℂ) * (θ : ℂ)) := by
    intro m θ; rw [← Complex.exp_natCast_mul]; congr 1; ring
  have hrew : ∀ θ : ℝ,
      Complex.exp (2 * π * Complex.I * (θ : ℂ)) ^ n *
        star (waveletPoly N I (Complex.exp (2 * π * Complex.I * (θ : ℂ)))) =
      ∑ m ∈ range M, (waveletCoeff N I m : ℂ) *
        (Complex.exp (2 * π * Complex.I * (n : ℂ) * (θ : ℂ)) *
          star (Complex.exp (2 * π * Complex.I * (m : ℂ) * (θ : ℂ)))) := by
    intro θ
    rw [waveletPoly_eq_sum_of_le N I (le_max_left _ _), star_sum, mul_sum]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, hexp_pow n θ, hexp_pow m θ]; ring
  simp_rw [hrew]
  rw [intervalIntegral.integral_finsetSum fun m _ ↦
    Continuous.intervalIntegrable (by fun_prop) 0 1]
  simp_rw [intervalIntegral.integral_const_mul, integral_exp_mul_star_exp, mul_ite, mul_one,
    mul_zero]
  rw [sum_ite_eq _ n]
  simp [mem_range, show n < M by omega]

/-- Exact finite expansion of every monomial `z ^ n` in the wavelet basis. -/
theorem monomial_eq_sum_waveletPoly (N n : ℕ) (z : ℂ) :
    z ^ n = ∑ I ∈ dyadicIntervalsUpTo (n + 1),
      (waveletCoeff N I n : ℂ) * waveletPoly N I z := by
  set K := n + 1
  set M := waveletSupportEnd K
  have hrew : ∀ I ∈ dyadicIntervalsUpTo K,
      (waveletCoeff N I n : ℂ) * waveletPoly N I z =
        ∑ m ∈ range M, ((waveletCoeff N I n * waveletCoeff N I m : ℝ) : ℂ) * z ^ m := by
    intro I hI
    have hIv : I.level ≤ K := mem_dyadicIntervalsUpTo_iff.mp hI
    rw [waveletPoly_eq_sum_of_le N I (waveletSupportEnd_mono hIv), mul_sum]
    refine sum_congr rfl fun m _ ↦ ?_
    push_cast; ring
  rw [sum_congr rfl hrew, sum_comm]
  have hinner : ∀ m ∈ range M,
      ∑ I ∈ dyadicIntervalsUpTo K,
          ((waveletCoeff N I n * waveletCoeff N I m : ℝ) : ℂ) * z ^ m =
        if n = m then z ^ m else 0 := by
    intro m _
    rw [← sum_mul, ← Complex.ofReal_sum,
      waveletCoeff_complete N (show blockOf n + 1 ≤ K by have := blockOf_le_self n; omega)]
    split_ifs <;> simp
  rw [sum_congr rfl hinner, sum_ite_eq _ n]
  have hn_lt : n < M := by
    have h1 := lt_blockStart_succ_of_blockOf n
    have h2 : blockStart (blockOf n + 1) ≤ blockStart (K + 1) :=
      blockStart_mono (by have := blockOf_le_self n; omega)
    have h3 := blockStart_succ_le_waveletSupportEnd K
    omega
  simp [mem_range, hn_lt]

/-! ### Section 2: Smooth bell bounds, dual bell, two-packet split, and $N$-decay -/

/-- Uniform `HasDerivChain` bound for rescaled bell `u ↦ bell N j (2^j * u)` (`j ≥ 2`). -/
theorem exists_hasDerivChain_rescaled_bell (N : ℕ) :
    ∃ M : ℕ → ℝ, (∀ k ≤ N, 0 ≤ M k) ∧ ∀ j : ℕ, 2 ≤ j →
      HasDerivChain N (fun u ↦ bell N j ((2 ^ j : ℝ) * u)) M := by
  obtain ⟨Mb, hMb⟩ := exists_hasDerivChain_betaRamp N
  have hchain : ∀ j : ℕ, 2 ≤ j →
      HasDerivChain N (fun u ↦ bell N j ((2 ^ j : ℝ) * u))
        (leibnizBound (fun k ↦ |(2 : ℝ)| ^ k * Mb k) (fun k ↦ |(-1 : ℝ)| ^ k * Mb k)) := by
    intro j hj
    have hs_ne : (2 ^ j : ℝ) ≠ 0 := by positivity
    have ha : (blockStart j : ℝ) = (2 ^ j : ℝ) - 1 := by
      rw [blockStart_eq_pow_sub_one]; have : 1 ≤ 2 ^ j := Nat.one_le_pow _ _ two_pos
      rw [Nat.cast_sub this]; simp
    have ha1 : (blockStart (j + 1) : ℝ) = 2 * (2 ^ j : ℝ) - 1 := by
      rw [blockStart_eq_pow_sub_one]; have : 1 ≤ 2 ^ (j + 1) := Nat.one_le_pow _ _ two_pos
      rw [Nat.cast_sub this, pow_succ]; push_cast; ring
    have hr : (foldRadius j : ℝ) = (2 ^ j : ℝ) / 4 := by
      rw [foldRadius_eq_of_ge_two hj]
      have hpow : 2 ^ j = 4 * 2 ^ (j - 2) := by
        rw [show j = 2 + (j - 2) by omega, pow_add]; norm_num
      have hpowR : (2 ^ j : ℝ) = 4 * ((2 ^ (j - 2) : ℕ) : ℝ) := by exact_mod_cast hpow
      linarith
    have hr1 : (foldRadius (j + 1) : ℝ) = (2 ^ j : ℝ) / 2 := by
      rw [foldRadius_eq_of_ge_two (by omega)]
      have hpow : 2 ^ j = 2 * 2 ^ (j + 1 - 2) := by
        rw [show j + 1 - 2 = j - 1 by omega, show j = 1 + (j - 1) by omega, pow_add]; norm_num
      have hpowR : (2 ^ j : ℝ) = 2 * ((2 ^ (j + 1 - 2) : ℕ) : ℝ) := by exact_mod_cast hpow
      linarith
    have hEq : (fun u ↦ bell N j ((2 ^ j : ℝ) * u)) =
        fun u ↦ betaRamp N (2 * u + (3 / (2 ^ j : ℝ) - 3 / 2)) *
          betaRamp N ((-1) * u + (5 / 2 - 3 / (2 * (2 ^ j : ℝ)))) := by
      ext u; rw [bell_def, ha, ha1, hr, hr1]
      congr 2 <;> (field_simp [hs_ne]; ring)
    rw [hEq]
    exact (hMb.comp_affine 2 (3 / (2 ^ j : ℝ) - 3 / 2)).mul
      (hMb.comp_affine (-1) (5 / 2 - 3 / (2 * (2 ^ j : ℝ))))
  exact ⟨_, fun k hk ↦ (hchain 2 le_rfl).nonneg k hk, hchain⟩

/-- Derivative-weighted smooth dual bell `dualBell N j r x` for `j ≥ 2` and `r ∈ (0, 1)`. -/
noncomputable def dualBell (N j : ℕ) (r x : ℝ) : ℝ :=
  (2 ^ j : ℝ)⁻¹ *
    if x / (2 ^ j : ℝ) ∈ Set.Ioo (1 / 4 : ℝ) 3 then
      bell N j x * ((x / (2 ^ j : ℝ))⁻¹ * Real.exp ((-(Real.log r)) * x))
    else 0

theorem dualBell_eq_zero_of_bell_zero {N j : ℕ} {r x : ℝ} (h : bell N j x = 0) :
    dualBell N j r x = 0 := by
  unfold dualBell; split_ifs <;> simp [h]

theorem dualBell_eq_bell_div {N j : ℕ} (hj : 2 ≤ j) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    dualBell N j r (n : ℝ) = bell N j (n : ℝ) * ((n : ℝ) * r ^ n)⁻¹ := by
  by_cases hb : bell N j (n : ℝ) = 0
  · rw [dualBell_eq_zero_of_bell_zero hb, hb, zero_mul]
  · have hlo : 3 / 8 * (2 ^ j : ℝ) < (n : ℝ) := by
      by_contra h; exact hb (bell_eq_zero_of_le hj (not_lt.mp h))
    have hhi : (n : ℝ) < 5 / 2 * (2 ^ j : ℝ) := by
      by_contra h; exact hb (bell_eq_zero_of_ge hj (not_lt.mp h))
    have hs : (0 : ℝ) < (2 ^ j : ℝ) := by positivity
    have hmem : (n : ℝ) / (2 ^ j : ℝ) ∈ Set.Ioo (1 / 4 : ℝ) 3 := by
      constructor
      · rw [lt_div_iff₀ hs]; linarith
      · rw [div_lt_iff₀ hs]; linarith
    unfold dualBell
    simp only [hmem, ↓reduceIte]
    have hexp : Real.exp (-(Real.log r) * (n : ℝ)) = (r ^ n)⁻¹ := by
      rw [neg_mul, Real.exp_neg, mul_comm, Real.exp_natCast_mul, Real.exp_log hr]
    rw [hexp]
    have hn0 : (n : ℝ) ≠ 0 := by linarith
    field_simp [hs.ne', hn0]

theorem exists_hasDerivChain_dualBell (N : ℕ) :
    ∃ M : ℕ → ℝ, (∀ k ≤ N, 0 ≤ M k) ∧ ∀ j : ℕ, 2 ≤ j →
      ∀ r ∈ Set.Icc (1 - (2 ^ j : ℝ)⁻¹) (1 - (2 ^ (j + 1) : ℝ)⁻¹),
        HasDerivChain N (dualBell N j r)
          (fun k ↦ (2 ^ j : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) * M k) := by
  obtain ⟨Mb, _, hMb⟩ := exists_hasDerivChain_rescaled_bell N
  let M_g : ℕ → ℝ := leibnizBound (fun k ↦ (k.factorial : ℝ) * 4 ^ (k + 1))
    (fun k ↦ 2 ^ k * Real.exp 6)
  let M_res : ℕ → ℝ := leibnizBound Mb M_g
  have hchain : ∀ j : ℕ, 2 ≤ j →
      ∀ r ∈ Set.Icc (1 - (2 ^ j : ℝ)⁻¹) (1 - (2 ^ (j + 1) : ℝ)⁻¹),
        HasDerivChain N (dualBell N j r)
          (fun k ↦ (2 ^ j : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) * M_res k) := by
    intro j hj r hr
    have hs : (0 : ℝ) < (2 ^ j : ℝ) := by positivity
    have hs4 : (4 : ℝ) ≤ (2 ^ j : ℝ) := by
      have : 4 ≤ 2 ^ j := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ j := Nat.pow_le_pow_right two_pos hj
      exact_mod_cast this
    have hr_lo : 1 / 2 ≤ r := by
      have : (2 ^ j : ℝ)⁻¹ ≤ 1 / 4 := by
        rw [inv_le_comm₀ hs (by norm_num)]; linarith
      linarith [hr.1]
    have hr_hi : r < 1 := by
      have : (0 : ℝ) < (2 ^ (j + 1) : ℝ)⁻¹ := by positivity
      linarith [hr.2]
    set c : ℝ := (2 ^ j : ℝ) * (-Real.log r)
    have hc0 : 0 ≤ c := mul_nonneg hs.le (neg_nonneg.mpr (Real.log_nonpos (by linarith) hr_hi.le))
    have hc2 : c ≤ 2 := by
      -- Since `1 - t ≤ r` with `t = (2^j)⁻¹ ≤ 1/2`, `(1 - t) * exp (2 * t) ≥ 1`.
      set t : ℝ := (2 ^ j : ℝ)⁻¹
      have ht0 : 0 ≤ t := by positivity
      have ht_half : t ≤ 1 / 2 := by
        change (2 ^ j : ℝ)⁻¹ ≤ 1 / 2
        rw [one_div, inv_le_inv₀ hs two_pos]; linarith
      have hexp_ge : 1 ≤ r * Real.exp (2 * t) := by
        have h1 : 1 + 2 * t ≤ Real.exp (2 * t) := by linarith [Real.add_one_le_exp (2 * t)]
        have h2 : 1 - t ≤ r := hr.1
        have h3 : 1 ≤ (1 - t) * (1 + 2 * t) := by nlinarith
        have h4 : (1 - t) * (1 + 2 * t) ≤ r * Real.exp (2 * t) :=
          mul_le_mul h2 h1 (by linarith) (by linarith)
        linarith
      have hlog : -Real.log r ≤ 2 * t := by
        have h1 : (0 : ℝ) ≤ Real.log (r * Real.exp (2 * t)) := Real.log_nonneg hexp_ge
        rw [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp] at h1
        linarith
      have : c ≤ (2 ^ j : ℝ) * (2 * t) := mul_le_mul_of_nonneg_left hlog hs.le
      have hsimp : (2 ^ j : ℝ) * (2 * t) = 2 := by
        simp only [t]; field_simp [hs.ne']
      linarith
    have hprod :
        HasDerivChain N
          (fun u ↦ if u ∈ Set.Ioo (1 / 4 : ℝ) 3 then
            bell N j ((2 ^ j : ℝ) * u) * (u⁻¹ * Real.exp (c * u)) else 0)
          M_res := by
      refine HasDerivChain.mul_of_support_subset (a' := 1 / 4) (a := 3 / 8) (b := 5 / 2) (b' := 3)
        (by norm_num) (by norm_num) (by norm_num) (hMb j hj) ?_
        ((hasDerivChainOn_inv N).mul (hasDerivChainOn_exp_mul N hc0 hc2))
      intro u hu
      rcases hu with hlo | hhi
      · exact bell_eq_zero_of_le hj (by nlinarith)
      · exact bell_eq_zero_of_ge hj (by nlinarith)
    have hcomp := (hprod.comp_affine (2 ^ j : ℝ)⁻¹ 0).const_mul (2 ^ j : ℝ)⁻¹
    have hfun : (fun x : ℝ ↦ (2 ^ j : ℝ)⁻¹ *
          (if (2 ^ j : ℝ)⁻¹ * x + 0 ∈ Set.Ioo (1 / 4 : ℝ) 3 then
            bell N j ((2 ^ j : ℝ) * ((2 ^ j : ℝ)⁻¹ * x + 0)) *
              (((2 ^ j : ℝ)⁻¹ * x + 0)⁻¹ * Real.exp (c * ((2 ^ j : ℝ)⁻¹ * x + 0)))
          else 0)) = dualBell N j r := by
      ext x; unfold dualBell
      have hmul : (2 ^ j : ℝ)⁻¹ * x = x / (2 ^ j : ℝ) := inv_mul_eq_div _ _
      simp only [add_zero, hmul, mul_div_cancel₀ _ hs.ne']
      have hc_eq : c * (x / (2 ^ j : ℝ)) = (-Real.log r) * x := by
        simp only [c]; field_simp [hs.ne']
      rw [hc_eq]
    rw [hfun] at hcomp
    refine hcomp.mono fun k _ ↦ ?_
    rw [abs_of_pos (inv_pos.mpr hs), zpow_neg, zpow_natCast, pow_succ', inv_mul_eq_div,
      div_eq_mul_inv, inv_pow]
    ring_nf; exact le_rfl
  refine ⟨M_res, fun k hk ↦ ?_, hchain⟩
  have hnn := (hchain 2 le_rfl (3 / 4) (by norm_num)).nonneg k hk
  exact nonneg_of_mul_nonneg_right hnn (by positivity)

/-- Half-interval center `((k + 1/2) / 2^{j+1}) ∈ (0, 1/2)` of `I : DyadicInterval`. -/
noncomputable def halfCenter (I : DyadicInterval) : ℝ :=
  ((I.pos.val : ℝ) + 1 / 2) / (2 ^ (I.level + 1) : ℝ)

theorem halfCenter_mem_Ioo (I : DyadicInterval) :
    0 < halfCenter I ∧ halfCenter I < 1 / 2 := by
  unfold halfCenter
  have hpos : (0 : ℝ) < (2 ^ (I.level + 1) : ℝ) := by positivity
  have hlt : (I.pos.val : ℝ) + 1 ≤ (2 ^ I.level : ℝ) := by exact_mod_cast I.pos.isLt
  constructor
  · exact div_pos (by positivity) hpos
  · rw [div_lt_iff₀ hpos, pow_succ]; linarith

/-- Phase prefactor for the `+` (mirror) and `-` (direct) packets of level `j ≥ 2`. -/
noncomputable def packetPhase (I : DyadicInterval) (sgn : ℝ) : ℂ :=
  ((Real.sqrt (2 / (2 ^ I.level : ℝ)) / 2 : ℝ) : ℂ) *
    Complex.exp (2 * π * Complex.I *
      ((sgn * halfCenter I * (-(blockStart I.level : ℝ) + 1 / 2) : ℝ) : ℂ))

@[simp] theorem norm_packetPhase (I : DyadicInterval) (sgn : ℝ) :
    ‖packetPhase I sgn‖ = Real.sqrt (2 / (2 ^ I.level : ℝ)) / 2 := by
  unfold packetPhase
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    show 2 * π * Complex.I *
        ((sgn * halfCenter I * (-(blockStart I.level : ℝ) + 1 / 2) : ℝ) : ℂ) =
      ((2 * π * (sgn * halfCenter I * (-(blockStart I.level : ℝ) + 1 / 2)) : ℝ) : ℂ) *
        Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Mirror spatial packet `waveletPos N I θ` (localized at `1 - halfCenter I`). -/
noncomputable def waveletPos (N : ℕ) (I : DyadicInterval) (θ : ℝ) : ℂ :=
  if 2 ≤ I.level then
    packetPhase I 1 *
      ∑ n ∈ range (waveletSupportEnd I.level),
        (bell N I.level (n : ℝ) : ℂ) *
          Complex.exp (2 * π * Complex.I * (n : ℂ) * ((θ + halfCenter I : ℝ) : ℂ))
  else
    (1 / 2 : ℂ) * waveletPoly N I (Complex.exp (2 * π * Complex.I * (θ : ℂ)))

/-- Direct spatial packet `waveletNeg N I θ` (localized at `halfCenter I`). -/
noncomputable def waveletNeg (N : ℕ) (I : DyadicInterval) (θ : ℝ) : ℂ :=
  if 2 ≤ I.level then
    packetPhase I (-1) *
      ∑ n ∈ range (waveletSupportEnd I.level),
        (bell N I.level (n : ℝ) : ℂ) *
          Complex.exp (2 * π * Complex.I * (n : ℂ) * ((θ - halfCenter I : ℝ) : ℂ))
  else
    (1 / 2 : ℂ) * waveletPoly N I (Complex.exp (2 * π * Complex.I * (θ : ℂ)))

theorem continuous_waveletPos (N : ℕ) (I : DyadicInterval) : Continuous (waveletPos N I) := by
  unfold waveletPos
  split_ifs
  · fun_prop
  · exact continuous_const.mul ((continuous_waveletPoly N I).comp (by fun_prop))

theorem continuous_waveletNeg (N : ℕ) (I : DyadicInterval) : Continuous (waveletNeg N I) := by
  unfold waveletNeg
  split_ifs
  · fun_prop
  · exact continuous_const.mul ((continuous_waveletPoly N I).comp (by fun_prop))

/-- Exact two-packet decomposition of every analytic wavelet `waveletPoly N I`. -/
theorem waveletPoly_eq_pos_add_neg (N : ℕ) (I : DyadicInterval) (θ : ℝ) :
    waveletPoly N I (Complex.exp (2 * π * Complex.I * (θ : ℂ))) =
      waveletPos N I θ + waveletNeg N I θ := by
  unfold waveletPos waveletNeg
  split_ifs with hI
  · unfold waveletPoly packetPhase
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun n _ ↦ ?_
    rw [waveletCoeff_eq_bell_mul_dct4Z hI n, dct4Z_def]
    set φ : ℝ := π / (2 ^ I.level : ℝ) * ((I.pos.val : ℝ) + 1 / 2) *
        ((n : ℝ) - (blockStart I.level : ℝ) + 1 / 2)
    have hφ_eq :
        φ = 2 * π * halfCenter I * ((n : ℝ) - (blockStart I.level : ℝ) + 1 / 2) := by
      simp only [φ, halfCenter, pow_succ]; field_simp
    have hcos : (Real.cos φ : ℂ) =
        (Complex.exp ((φ : ℂ) * Complex.I) + Complex.exp (-((φ : ℂ) * Complex.I))) / 2 := by
      rw [Complex.ofReal_cos, Complex.cos, neg_mul]
    have hexp_pow : Complex.exp (2 * π * Complex.I * (θ : ℂ)) ^ n =
        Complex.exp (2 * π * Complex.I * (n : ℂ) * (θ : ℂ)) := by
      rw [← Complex.exp_natCast_mul]; congr 1; ring
    have hcast_idx : ((((n : ℤ) - (blockStart I.level : ℤ) : ℤ) : ℝ) + 1 / 2) =
        (n : ℝ) - (blockStart I.level : ℝ) + 1 / 2 := by push_cast; ring
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    rw [hcast_idx, hexp_pow, Complex.ofReal_mul, Complex.ofReal_mul, hcos]
    have hE1 :
        Complex.exp (2 * π * Complex.I *
            ((1 * halfCenter I * (-(blockStart I.level : ℝ) + 1 / 2) : ℝ) : ℂ)) *
          Complex.exp (2 * π * Complex.I * (n : ℂ) * ((θ + halfCenter I : ℝ) : ℂ)) =
        Complex.exp ((φ : ℂ) * Complex.I) *
          Complex.exp (2 * π * Complex.I * (n : ℂ) * (θ : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add, hφ_eq]; congr 1; push_cast; ring
    have hE2 :
        Complex.exp (2 * π * Complex.I *
            ((-1 * halfCenter I * (-(blockStart I.level : ℝ) + 1 / 2) : ℝ) : ℂ)) *
          Complex.exp (2 * π * Complex.I * (n : ℂ) * ((θ - halfCenter I : ℝ) : ℂ)) =
        Complex.exp (-((φ : ℂ) * Complex.I)) *
          Complex.exp (2 * π * Complex.I * (n : ℂ) * (θ : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add, hφ_eq]; congr 1; push_cast; ring
    calc (bell N I.level (n : ℝ) : ℂ) *
          ((Real.sqrt (2 / (2 ^ I.level : ℝ)) : ℂ) *
            ((Complex.exp ((φ : ℂ) * Complex.I) +
              Complex.exp (-((φ : ℂ) * Complex.I))) / 2)) *
          Complex.exp (2 * π * Complex.I * (n : ℂ) * (θ : ℂ))
        = ((Real.sqrt (2 / (2 ^ I.level : ℝ)) / 2 : ℝ) : ℂ) *
            (bell N I.level (n : ℝ) : ℂ) *
            (Complex.exp ((φ : ℂ) * Complex.I) *
                Complex.exp (2 * π * Complex.I * (n : ℂ) * (θ : ℂ)) +
              Complex.exp (-((φ : ℂ) * Complex.I)) *
                Complex.exp (2 * π * Complex.I * (n : ℂ) * (θ : ℂ))) := by
          push_cast; ring
      _ = _ := by rw [← hE1, ← hE2]; ring
  · ring

/-- Helper converting a `range M` Fourier sum to `Finset.Ico 0 M` on `ℤ` and applying `N`-fold
summation by parts. -/
private lemma norm_nat_fourierSum_le_of_chain {N M : ℕ} {g : ℝ → ℝ} {Mg : ℕ → ℝ}
    (hg : HasDerivChain N g Mg) (hsupp : ∀ n : ℤ, n < 0 ∨ (M : ℤ) ≤ n → g (n : ℝ) = 0)
    {L : ℝ} (hL : 0 < L) (ω : ℝ) :
    ‖∑ n ∈ range M,
        (g (n : ℝ) : ℂ) * Complex.exp (2 * π * Complex.I * (n : ℂ) * (ω : ℂ))‖ ≤
      2 ^ N * ((M : ℝ) * Mg 0 + (L / 4) ^ N * ((M + N : ℕ) : ℝ) * Mg N) *
        (1 + L * torusDist ω 0) ^ (-(N : ℝ)) := by
  have hpos : 0 < 1 + L * torusDist ω 0 := by linarith [mul_nonneg hL.le (torusDist_nonneg ω 0)]
  have hsum_eq :
      ∑ n ∈ range M,
        (g (n : ℝ) : ℂ) * Complex.exp (2 * π * Complex.I * (n : ℂ) * (ω : ℂ)) =
      ∑ n ∈ Finset.Ico (0 : ℤ) (M : ℤ),
        (g (n : ℝ) : ℂ) * Complex.exp (2 * π * Complex.I * (n : ℂ) * (ω : ℂ)) := by
    refine sum_bij (fun n _ ↦ (n : ℤ))
      (fun n hn ↦ by rw [mem_range] at hn; rw [Finset.mem_Ico]; omega)
      (fun _ _ _ _ h ↦ Int.ofNat.inj h)
      (fun m hm ↦ ⟨m.toNat, by rw [Finset.mem_Ico] at hm; rw [mem_range]; omega,
        by rw [Finset.mem_Ico] at hm; omega⟩)
      (fun _ _ ↦ by simp)
  rw [hsum_eq]
  have hdec :=
    norm_fourierSum_mul_decay N (A := 0) (B := M) (f := fun n : ℤ ↦ g (n : ℝ)) hsupp hL ω
  have hS0 : ∑ n ∈ Finset.Ico (0 : ℤ) (M : ℤ), |g (n : ℝ)| ≤ (M : ℝ) * Mg 0 := by
    calc ∑ n ∈ Finset.Ico (0 : ℤ) (M : ℤ), |g (n : ℝ)|
        ≤ ∑ _n ∈ Finset.Ico (0 : ℤ) (M : ℤ), Mg 0 :=
          sum_le_sum fun n _ ↦ hg.bound_zero (n : ℝ)
      _ = (M : ℝ) * Mg 0 := by simp [Int.card_Ico]
  have hSN : ∑ n ∈ Finset.Ico ((0 : ℤ) - (N : ℤ)) (M : ℤ),
      |fwdDiff N (fun m : ℤ ↦ g (m : ℝ)) n| ≤ ((M + N : ℕ) : ℝ) * Mg N := by
    calc ∑ n ∈ Finset.Ico ((0 : ℤ) - (N : ℤ)) (M : ℤ),
          |fwdDiff N (fun m : ℤ ↦ g (m : ℝ)) n|
        ≤ ∑ _n ∈ Finset.Ico ((0 : ℤ) - (N : ℤ)) (M : ℤ), Mg N :=
          sum_le_sum fun n _ ↦ hg.abs_fwdDiff_le n
      _ = ((M + N : ℕ) : ℝ) * Mg N := by
          rw [sum_const, nsmul_eq_mul, Int.card_Ico]
          congr 1; exact_mod_cast (by omega : ((M : ℤ) - (0 - (N : ℤ))).toNat = M + N)
  have htot :
      (1 + L * torusDist ω 0) ^ N *
        ‖∑ n ∈ Finset.Ico (0 : ℤ) (M : ℤ),
          (g (n : ℝ) : ℂ) * Complex.exp (2 * π * Complex.I * (n : ℂ) * (ω : ℂ))‖ ≤
      2 ^ N * ((M : ℝ) * Mg 0 + (L / 4) ^ N * ((M + N : ℕ) : ℝ) * Mg N) := by
    refine hdec.trans (mul_le_mul_of_nonneg_left (add_le_add hS0 ?_) (by positivity))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hSN (by positivity)
  rw [Real.rpow_neg hpos.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hpos N),
    mul_comm]
  exact htot

/-- Uniform two-packet $N$-decay for all `I : DyadicInterval` and `θ : ℝ`. -/
theorem exists_wavelet_decay (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (I : DyadicInterval) (θ : ℝ),
      ‖waveletNeg N I θ‖ ≤ C * (2 ^ I.level : ℝ) ^ (1 / 2 : ℝ) *
        (1 + (2 ^ I.level : ℝ) * torusDist θ (halfCenter I)) ^ (-(N : ℝ)) ∧
      ‖waveletPos N I θ‖ ≤ C * (2 ^ I.level : ℝ) ^ (1 / 2 : ℝ) *
        (1 + (2 ^ I.level : ℝ) * torusDist θ (1 - halfCenter I)) ^ (-(N : ℝ)) := by
  obtain ⟨Mb, hMb_nn, hMb⟩ := exists_hasDerivChain_rescaled_bell N
  -- Constant for `j ≥ 2`:
  set C_hi : ℝ := Real.sqrt 2 / 2 * (2 ^ N * (3 * Mb 0 + (1 / 4 : ℝ) ^ N * (3 + N) * Mb N)) + 1
  -- Constant for `j < 2` (`j = 0, 1`, finitely many wavelets):
  set C_lo : ℝ := 2 ^ N * (∑ I ∈ dyadicIntervalsUpTo 1,
      ∑ n ∈ range (waveletSupportEnd I.level), |waveletCoeff N I n|) + 1
  refine ⟨max C_hi C_lo, lt_of_lt_of_le (by positivity) (le_max_right _ _), fun I θ ↦ ?_⟩
  by_cases hI : 2 ≤ I.level
  · set s : ℝ := (2 ^ I.level : ℝ)
    have hs : 0 < s := by positivity
    have hs1 : 1 ≤ s := by
      change (1 : ℝ) ≤ (2 ^ I.level : ℝ)
      exact_mod_cast (Nat.one_le_pow I.level 2 two_pos)
    have hM_le : (waveletSupportEnd I.level : ℝ) ≤ 3 * s := waveletSupportEnd_le_three_mul hI
    have hbell_chain :
        HasDerivChain N (bell N I.level) (fun k ↦ s ^ (-(k : ℤ)) * Mb k) := by
      have h1 := (hMb I.level hI).comp_affine s⁻¹ 0
      have hfun : (fun x : ℝ ↦ bell N I.level (s * (s⁻¹ * x + 0))) = bell N I.level := by
        ext x; rw [add_zero, mul_inv_cancel_left₀ hs.ne']
      rw [hfun] at h1
      refine h1.mono fun k _ ↦ ?_
      rw [abs_of_pos (inv_pos.mpr hs), zpow_neg, zpow_natCast, inv_pow]
    have hsupp : ∀ n : ℤ, n < 0 ∨ (waveletSupportEnd I.level : ℤ) ≤ n →
        bell N I.level (n : ℝ) = 0 := by
      intro n hn
      rcases hn with hneg | hge
      · exact bell_eq_zero_of_le hI (by
          have : (n : ℝ) ≤ 0 := by exact_mod_cast hneg.le
          linarith)
      · exact bell_eq_zero_of_ge_supportEnd hI hge
    have hbound_ω : ∀ (sgn ω : ℝ),
        ‖packetPhase I sgn *
          ∑ n ∈ range (waveletSupportEnd I.level),
            (bell N I.level (n : ℝ) : ℂ) *
              Complex.exp (2 * π * Complex.I * (n : ℂ) * (ω : ℂ))‖ ≤
        max C_hi C_lo * s ^ (1 / 2 : ℝ) * (1 + s * torusDist ω 0) ^ (-(N : ℝ)) := by
      intro sgn ω
      rw [norm_mul, norm_packetPhase]
      have hmain := norm_nat_fourierSum_le_of_chain hbell_chain hsupp hs ω
      have hfac1 :
          (waveletSupportEnd I.level : ℝ) * (s ^ (-(0 : ℤ)) * Mb 0) ≤ s * (3 * Mb 0) := by
        simp only [neg_zero, zpow_zero, one_mul]
        nlinarith [hMb_nn 0 (Nat.zero_le N)]
      have hfac2 : (s / 4) ^ N * (((waveletSupportEnd I.level + N : ℕ) : ℝ) *
          (s ^ (-(N : ℤ)) * Mb N)) ≤ s * ((1 / 4 : ℝ) ^ N * (3 + N) * Mb N) := by
        have hMN : ((waveletSupportEnd I.level + N : ℕ) : ℝ) ≤ (3 + (N : ℝ)) * s := by
          push_cast; nlinarith
        have hpow : (s / 4) ^ N * s ^ (-(N : ℤ)) = (1 / 4 : ℝ) ^ N := by
          rw [div_eq_mul_inv, mul_pow, zpow_neg, zpow_natCast, mul_comm (s ^ N), mul_assoc,
            mul_inv_cancel₀ (pow_ne_zero N hs.ne'), mul_one, one_div]
        have hMbN : 0 ≤ Mb N := hMb_nn N le_rfl
        have hstep : (s / 4) ^ N * (((waveletSupportEnd I.level + N : ℕ) : ℝ) *
            (s ^ (-(N : ℤ)) * Mb N)) =
            ((waveletSupportEnd I.level + N : ℕ) : ℝ) * ((1 / 4 : ℝ) ^ N * Mb N) := by
          rw [← mul_assoc, mul_comm ((s / 4) ^ N), mul_assoc, ← mul_assoc ((s / 4) ^ N), hpow]
        rw [hstep]
        have hnn : 0 ≤ (1 / 4 : ℝ) ^ N * Mb N := by positivity
        nlinarith
      have hsqrt_s : Real.sqrt (2 / s) / 2 * s = Real.sqrt 2 / 2 * s ^ (1 / 2 : ℝ) := by
        rw [Real.sqrt_div zero_le_two, Real.sqrt_eq_rpow s]
        have hs_pos' : 0 < s ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hs _
        have hsq : s ^ (1 / 2 : ℝ) * s ^ (1 / 2 : ℝ) = s := by
          rw [← Real.rpow_add hs]; norm_num
        field_simp [hs_pos'.ne']
        rw [sq, hsq]
      have hdecay_nn : 0 ≤ (1 + s * torusDist ω 0) ^ (-(N : ℝ)) :=
        Real.rpow_nonneg (by linarith [mul_nonneg hs.le (torusDist_nonneg ω 0)]) _
      have hC_le : Real.sqrt 2 / 2 * (2 ^ N * (3 * Mb 0 + (1 / 4 : ℝ) ^ N * (3 + N) * Mb N)) ≤
          max C_hi C_lo := le_trans (by dsimp only [C_hi]; linarith) (le_max_left _ _)
      calc Real.sqrt (2 / s) / 2 *
            ‖∑ n ∈ range (waveletSupportEnd I.level),
              (bell N I.level (n : ℝ) : ℂ) *
                Complex.exp (2 * π * Complex.I * (n : ℂ) * (ω : ℂ))‖
          ≤ Real.sqrt (2 / s) / 2 *
              (2 ^ N * ((waveletSupportEnd I.level : ℝ) * (s ^ (-(0 : ℤ)) * Mb 0) +
                (s / 4) ^ N * ((waveletSupportEnd I.level + N : ℕ) : ℝ) *
                  (s ^ (-(N : ℤ)) * Mb N)) *
                (1 + s * torusDist ω 0) ^ (-(N : ℝ))) :=
            mul_le_mul_of_nonneg_left hmain (by positivity)
        _ ≤ Real.sqrt (2 / s) / 2 *
              (2 ^ N * (s * (3 * Mb 0) + s * ((1 / 4 : ℝ) ^ N * (3 + N) * Mb N)) *
                (1 + s * torusDist ω 0) ^ (-(N : ℝ))) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (add_le_add hfac1 (by rwa [mul_assoc])) (by positivity))
              hdecay_nn) (by positivity)
        _ = (Real.sqrt 2 / 2 * (2 ^ N * (3 * Mb 0 + (1 / 4 : ℝ) ^ N * (3 + N) * Mb N))) *
              s ^ (1 / 2 : ℝ) * (1 + s * torusDist ω 0) ^ (-(N : ℝ)) := by
            calc Real.sqrt (2 / s) / 2 *
                  (2 ^ N * (s * (3 * Mb 0) + s * ((1 / 4 : ℝ) ^ N * (3 + N) * Mb N)) *
                    (1 + s * torusDist ω 0) ^ (-(N : ℝ)))
                = (Real.sqrt (2 / s) / 2 * s) *
                    (2 ^ N * (3 * Mb 0 + (1 / 4 : ℝ) ^ N * (3 + N) * Mb N)) *
                    (1 + s * torusDist ω 0) ^ (-(N : ℝ)) := by ring
              _ = _ := by rw [hsqrt_s]; ring
        _ ≤ max C_hi C_lo * s ^ (1 / 2 : ℝ) * (1 + s * torusDist ω 0) ^ (-(N : ℝ)) := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hs.le _)) hdecay_nn
    constructor
    · unfold waveletNeg; simp only [hI, ↓reduceIte]
      simpa [torusDist_sub_zero] using hbound_ω (-1) (θ - halfCenter I)
    · unfold waveletPos; simp only [hI, ↓reduceIte]
      simpa [torusDist_add_zero_eq_sub_neg] using hbound_ω 1 (θ + halfCenter I)
  · -- Low frequency levels `I.level < 2` (`I.level = 0` or `1`)
    have hI1 : I.level ≤ 1 := by omega
    have hI_mem : I ∈ dyadicIntervalsUpTo 1 := mem_dyadicIntervalsUpTo_iff.mpr hI1
    have hpoly_le : ‖waveletPoly N I (Complex.exp (2 * π * Complex.I * (θ : ℂ)))‖ ≤
        ∑ n ∈ range (waveletSupportEnd I.level), |waveletCoeff N I n| := by
      unfold waveletPoly
      refine (norm_sum_le _ _).trans (sum_le_sum fun n _ ↦ ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow,
        show 2 * π * Complex.I * (θ : ℂ) = ((2 * π * θ : ℝ) : ℂ) * Complex.I by
          push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_pow, mul_one]
    have hsum_le : ∑ n ∈ range (waveletSupportEnd I.level), |waveletCoeff N I n| ≤
        ∑ J ∈ dyadicIntervalsUpTo 1, ∑ n ∈ range (waveletSupportEnd J.level),
          |waveletCoeff N J n| := by
      have h1 : ∑ n ∈ range (waveletSupportEnd I.level), |waveletCoeff N I n| =
          ∑ J ∈ ({I} : Finset DyadicInterval),
            ∑ n ∈ range (waveletSupportEnd J.level), |waveletCoeff N J n| := by simp
      rw [h1]
      exact sum_le_sum_of_subset_of_nonneg (singleton_subset_iff.mpr hI_mem)
        fun J _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _
    have hs_ge1 : (1 : ℝ) ≤ (2 ^ I.level : ℝ) ^ (1 / 2 : ℝ) := by
      have : (1 : ℝ) ≤ (2 ^ I.level : ℝ) := by
        exact_mod_cast (Nat.one_le_pow I.level 2 two_pos)
      exact Real.one_le_rpow this (by norm_num)
    have hdec_ge : ∀ d : ℝ, 0 ≤ d → d ≤ 1 / 2 →
        (2 : ℝ) ^ (-(N : ℝ)) ≤ (1 + (2 ^ I.level : ℝ) * d) ^ (-(N : ℝ)) := by
      intro d hd0 hd1
      have hs2 : (2 ^ I.level : ℝ) ≤ 2 := by
        have : 2 ^ I.level ≤ 2 ^ 1 := Nat.pow_le_pow_right two_pos hI1
        exact_mod_cast this
      have hpos : 0 < 1 + (2 ^ I.level : ℝ) * d := by
        nlinarith [show (0 : ℝ) ≤ 2 ^ I.level by positivity]
      have hle2 : 1 + (2 ^ I.level : ℝ) * d ≤ 2 := by nlinarith
      rw [Real.rpow_neg zero_le_two, Real.rpow_neg hpos.le, Real.rpow_natCast, Real.rpow_natCast]
      exact inv_anti₀ (pow_pos hpos N) (pow_le_pow_left₀ hpos.le hle2 N)
    have hcommon : ∀ d : ℝ, 0 ≤ d → d ≤ 1 / 2 →
        ‖(1 / 2 : ℂ) * waveletPoly N I (Complex.exp (2 * π * Complex.I * (θ : ℂ)))‖ ≤
          max C_hi C_lo * (2 ^ I.level : ℝ) ^ (1 / 2 : ℝ) *
            (1 + (2 ^ I.level : ℝ) * d) ^ (-(N : ℝ)) := by
      intro d hd0 hd1
      have h1 :
          ‖(1 / 2 : ℂ) * waveletPoly N I (Complex.exp (2 * π * Complex.I * (θ : ℂ)))‖ ≤
          ∑ J ∈ dyadicIntervalsUpTo 1, ∑ n ∈ range (waveletSupportEnd J.level),
            |waveletCoeff N J n| := by
        rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
        have hnn : 0 ≤ ∑ n ∈ range (waveletSupportEnd I.level), |waveletCoeff N I n| :=
          sum_nonneg fun _ _ ↦ abs_nonneg _
        linarith
      have hC_ge : 2 ^ N * (∑ J ∈ dyadicIntervalsUpTo 1,
          ∑ n ∈ range (waveletSupportEnd J.level), |waveletCoeff N J n|) ≤ max C_hi C_lo :=
        le_trans (by linarith) (le_max_right _ _)
      have h2N : (2 : ℝ) ^ N * (2 : ℝ) ^ (-(N : ℝ)) = 1 := by
        rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, mul_inv_cancel₀ (by positivity)]
      calc ‖(1 / 2 : ℂ) * waveletPoly N I (Complex.exp (2 * π * Complex.I * (θ : ℂ)))‖
          ≤ ∑ J ∈ dyadicIntervalsUpTo 1, ∑ n ∈ range (waveletSupportEnd J.level),
              |waveletCoeff N J n| := h1
        _ = (2 ^ N * ∑ J ∈ dyadicIntervalsUpTo 1, ∑ n ∈ range (waveletSupportEnd J.level),
              |waveletCoeff N J n|) * 1 * (2 : ℝ) ^ (-(N : ℝ)) := by
            rw [mul_one, mul_comm (2 ^ N : ℝ), mul_assoc, h2N, mul_one]
        _ ≤ max C_hi C_lo * (2 ^ I.level : ℝ) ^ (1 / 2 : ℝ) *
              (1 + (2 ^ I.level : ℝ) * d) ^ (-(N : ℝ)) := by
            refine mul_le_mul
              (mul_le_mul hC_ge hs_ge1 zero_le_one (le_trans (by positivity) (le_max_right _ _)))
              (hdec_ge d hd0 hd1) (Real.rpow_nonneg zero_le_two _)
              (mul_nonneg (le_trans (by positivity) (le_max_right _ _)) (by linarith))
    constructor
    · unfold waveletNeg; simp only [hI, ↓reduceIte]
      exact hcommon _ (torusDist_nonneg _ _) (torusDist_le_half _ _)
    · unfold waveletPos; simp only [hI, ↓reduceIte]
      exact hcommon _ (torusDist_nonneg _ _) (torusDist_le_half _ _)

/-- Derivative-weighted mirror dual kernel `waveletDualPos N I r θ` for `I.level ≥ 2`. -/
noncomputable def waveletDualPos (N : ℕ) (I : DyadicInterval) (r θ : ℝ) : ℂ :=
  packetPhase I 1 *
    ∑ n ∈ range (waveletSupportEnd I.level),
      (dualBell N I.level r (n : ℝ) : ℂ) *
        Complex.exp (2 * π * Complex.I * (n : ℂ) * ((θ + halfCenter I : ℝ) : ℂ))

/-- Derivative-weighted direct dual kernel `waveletDualNeg N I r θ` for `I.level ≥ 2`. -/
noncomputable def waveletDualNeg (N : ℕ) (I : DyadicInterval) (r θ : ℝ) : ℂ :=
  packetPhase I (-1) *
    ∑ n ∈ range (waveletSupportEnd I.level),
      (dualBell N I.level r (n : ℝ) : ℂ) *
        Complex.exp (2 * π * Complex.I * (n : ℂ) * ((θ - halfCenter I : ℝ) : ℂ))

theorem continuous_waveletDualPos (N : ℕ) (I : DyadicInterval) (r : ℝ) :
    Continuous (waveletDualPos N I r) := by
  unfold waveletDualPos; fun_prop

theorem continuous_waveletDualNeg (N : ℕ) (I : DyadicInterval) (r : ℝ) :
    Continuous (waveletDualNeg N I r) := by
  unfold waveletDualNeg; fun_prop

/-- Uniform two-packet $N$-decay for the derivative-weighted dual kernels (`I.level ≥ 2`). -/
theorem exists_waveletDual_decay (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (I : DyadicInterval), 2 ≤ I.level →
      ∀ r ∈ Set.Icc (1 - (2 ^ I.level : ℝ)⁻¹) (1 - (2 ^ (I.level + 1) : ℝ)⁻¹), ∀ θ : ℝ,
        ‖waveletDualNeg N I r θ‖ ≤ C * (2 ^ I.level : ℝ) ^ (-(1 / 2 : ℝ)) *
          (1 + (2 ^ I.level : ℝ) * torusDist θ (halfCenter I)) ^ (-(N : ℝ)) ∧
        ‖waveletDualPos N I r θ‖ ≤ C * (2 ^ I.level : ℝ) ^ (-(1 / 2 : ℝ)) *
          (1 + (2 ^ I.level : ℝ) * torusDist θ (1 - halfCenter I)) ^ (-(N : ℝ)) := by
  obtain ⟨Md, hMd_nn, hMd⟩ := exists_hasDerivChain_dualBell N
  set C : ℝ := Real.sqrt 2 / 2 * (2 ^ N * (3 * Md 0 + (1 / 4 : ℝ) ^ N * (3 + N) * Md N)) + 1
  refine ⟨C, by
    have h1 : 0 ≤ Md 0 := hMd_nn 0 (Nat.zero_le N)
    have h2 : 0 ≤ Md N := hMd_nn N le_rfl
    have h3 :
        0 ≤ Real.sqrt 2 / 2 * (2 ^ N * (3 * Md 0 + (1 / 4 : ℝ) ^ N * (3 + N) * Md N)) := by
      positivity
    dsimp only [C]; linarith, fun I hI r hr θ ↦ ?_⟩
  set s : ℝ := (2 ^ I.level : ℝ)
  have hs : 0 < s := by positivity
  have hs1 : 1 ≤ s := by
    change (1 : ℝ) ≤ (2 ^ I.level : ℝ)
    exact_mod_cast (Nat.one_le_pow I.level 2 two_pos)
  have hM_le : (waveletSupportEnd I.level : ℝ) ≤ 3 * s := waveletSupportEnd_le_three_mul hI
  have hchain := hMd I.level hI r hr
  have hsupp : ∀ n : ℤ, n < 0 ∨ (waveletSupportEnd I.level : ℤ) ≤ n →
      dualBell N I.level r (n : ℝ) = 0 := by
    intro n hn
    refine dualBell_eq_zero_of_bell_zero ?_
    rcases hn with hneg | hge
    · exact bell_eq_zero_of_le hI (by
        have : (n : ℝ) ≤ 0 := by exact_mod_cast hneg.le
        linarith)
    · exact bell_eq_zero_of_ge_supportEnd hI hge
  have hbound_ω : ∀ (sgn ω : ℝ),
      ‖packetPhase I sgn *
        ∑ n ∈ range (waveletSupportEnd I.level),
          (dualBell N I.level r (n : ℝ) : ℂ) *
            Complex.exp (2 * π * Complex.I * (n : ℂ) * (ω : ℂ))‖ ≤
      C * s ^ (-(1 / 2 : ℝ)) * (1 + s * torusDist ω 0) ^ (-(N : ℝ)) := by
    intro sgn ω
    rw [norm_mul, norm_packetPhase]
    have hmain := norm_nat_fourierSum_le_of_chain hchain hsupp hs ω
    have hfac1 : (waveletSupportEnd I.level : ℝ) * (s ^ (-((0 + 1 : ℕ) : ℤ)) * Md 0) ≤
        3 * Md 0 := by
      have h0 : 0 ≤ Md 0 := hMd_nn 0 (Nat.zero_le N)
      rw [Nat.zero_add, Nat.cast_one, zpow_neg_one, ← mul_assoc]
      have hle : (waveletSupportEnd I.level : ℝ) * s⁻¹ ≤ 3 := by
        rw [mul_inv_le_iff₀ hs]; exact hM_le
      nlinarith
    have hfac2 : (s / 4) ^ N * (((waveletSupportEnd I.level + N : ℕ) : ℝ) *
        (s ^ (-((N + 1 : ℕ) : ℤ)) * Md N)) ≤ (1 / 4 : ℝ) ^ N * (3 + N) * Md N := by
      have hMN : ((waveletSupportEnd I.level + N : ℕ) : ℝ) ≤ (3 + (N : ℝ)) * s := by
        push_cast; nlinarith
      have hpow : (s / 4) ^ N * s ^ (-((N + 1 : ℕ) : ℤ)) = (1 / 4 : ℝ) ^ N * s⁻¹ := by
        rw [div_eq_mul_inv, mul_pow, zpow_neg, zpow_natCast, pow_succ, mul_inv,
          mul_comm (s ^ N), mul_assoc, ← mul_assoc (s ^ N),
          mul_inv_cancel₀ (pow_ne_zero N hs.ne'), one_mul, one_div]
      have hstep : (s / 4) ^ N * (((waveletSupportEnd I.level + N : ℕ) : ℝ) *
          (s ^ (-((N + 1 : ℕ) : ℤ)) * Md N)) =
          (((waveletSupportEnd I.level + N : ℕ) : ℝ) * s⁻¹) *
            ((1 / 4 : ℝ) ^ N * Md N) := by
        calc (s / 4) ^ N * (((waveletSupportEnd I.level + N : ℕ) : ℝ) *
              (s ^ (-((N + 1 : ℕ) : ℤ)) * Md N))
            = ((waveletSupportEnd I.level + N : ℕ) : ℝ) *
                (((s / 4) ^ N * s ^ (-((N + 1 : ℕ) : ℤ))) * Md N) := by ring
          _ = _ := by rw [hpow]; ring
      rw [hstep]
      have hle : ((waveletSupportEnd I.level + N : ℕ) : ℝ) * s⁻¹ ≤ 3 + (N : ℝ) := by
        rw [mul_inv_le_iff₀ hs]; exact hMN
      have hnn : 0 ≤ (1 / 4 : ℝ) ^ N * Md N := mul_nonneg (by positivity) (hMd_nn N le_rfl)
      nlinarith
    have hsqrt_s : Real.sqrt (2 / s) / 2 = Real.sqrt 2 / 2 * s ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_div zero_le_two, Real.sqrt_eq_rpow s, Real.rpow_neg hs.le]; ring
    have hdecay_nn : 0 ≤ (1 + s * torusDist ω 0) ^ (-(N : ℝ)) :=
      Real.rpow_nonneg (by linarith [mul_nonneg hs.le (torusDist_nonneg ω 0)]) _
    calc Real.sqrt (2 / s) / 2 *
          ‖∑ n ∈ range (waveletSupportEnd I.level),
            (dualBell N I.level r (n : ℝ) : ℂ) *
              Complex.exp (2 * π * Complex.I * (n : ℂ) * (ω : ℂ))‖
        ≤ Real.sqrt (2 / s) / 2 *
            (2 ^ N * ((waveletSupportEnd I.level : ℝ) * (s ^ (-((0 + 1 : ℕ) : ℤ)) * Md 0) +
              (s / 4) ^ N * ((waveletSupportEnd I.level + N : ℕ) : ℝ) *
                (s ^ (-((N + 1 : ℕ) : ℤ)) * Md N)) *
              (1 + s * torusDist ω 0) ^ (-(N : ℝ))) :=
          mul_le_mul_of_nonneg_left hmain (by positivity)
      _ ≤ Real.sqrt (2 / s) / 2 *
            (2 ^ N * (3 * Md 0 + (1 / 4 : ℝ) ^ N * (3 + N) * Md N) *
              (1 + s * torusDist ω 0) ^ (-(N : ℝ))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (add_le_add hfac1 (by rwa [mul_assoc])) (by positivity))
            hdecay_nn) (by positivity)
      _ = (Real.sqrt 2 / 2 * (2 ^ N * (3 * Md 0 + (1 / 4 : ℝ) ^ N * (3 + N) * Md N))) *
            s ^ (-(1 / 2 : ℝ)) * (1 + s * torusDist ω 0) ^ (-(N : ℝ)) := by
          rw [hsqrt_s]; ring
      _ ≤ C * s ^ (-(1 / 2 : ℝ)) * (1 + s * torusDist ω 0) ^ (-(N : ℝ)) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith)
              (Real.rpow_nonneg hs.le _)) hdecay_nn
  constructor
  · unfold waveletDualNeg
    simpa [torusDist_sub_zero] using hbound_ω (-1) (θ - halfCenter I)
  · unfold waveletDualPos
    simpa [torusDist_add_zero_eq_sub_neg] using hbound_ω 1 (θ + halfCenter I)

/-- Exact derivative pairing for a polynomial `∑ m < M, a m * z ^ m` against `waveletNeg` and
`waveletPos` (`I.level ≥ 2`, `r > 0`). -/
theorem integral_poly_mul_star_packet_eq_deriv (N : ℕ) {I : DyadicInterval} (hI : 2 ≤ I.level)
    {r : ℝ} (hr : 0 < r) (sgn : ℝ) (M : ℕ) (a : ℕ → ℂ) :
    ∫ θ in (0 : ℝ)..1,
      (∑ m ∈ range M, a m * Complex.exp (2 * π * Complex.I * (θ : ℂ)) ^ m) *
        star (packetPhase I sgn *
          ∑ n ∈ range (waveletSupportEnd I.level),
            (bell N I.level (n : ℝ) : ℂ) *
              Complex.exp (2 * π * Complex.I * (n : ℂ) *
                ((θ + sgn * halfCenter I : ℝ) : ℂ))) =
    ∫ θ in (0 : ℝ)..1,
      (∑ m ∈ range M,
          a m * (m : ℂ) * ((r : ℂ) * Complex.exp (2 * π * Complex.I * (θ : ℂ))) ^ m) *
        star (packetPhase I sgn *
          ∑ n ∈ range (waveletSupportEnd I.level),
            (dualBell N I.level r (n : ℝ) : ℂ) *
              Complex.exp (2 * π * Complex.I * (n : ℂ) *
                ((θ + sgn * halfCenter I : ℝ) : ℂ))) := by
  have hsingle : ∀ (g : ℕ → ℝ) (b : ℕ → ℂ),
      ∫ θ in (0 : ℝ)..1,
        (∑ m ∈ range M, b m * Complex.exp (2 * π * Complex.I * (θ : ℂ)) ^ m) *
          star (packetPhase I sgn *
            ∑ n ∈ range (waveletSupportEnd I.level),
              (g n : ℂ) *
                Complex.exp (2 * π * Complex.I * (n : ℂ) *
                  ((θ + sgn * halfCenter I : ℝ) : ℂ))) =
      star (packetPhase I sgn) *
        ∑ m ∈ range M, ∑ n ∈ range (waveletSupportEnd I.level),
          if m = n then
            b m * (g n : ℂ) *
              star (Complex.exp (2 * π * Complex.I * (n : ℂ) *
                ((sgn * halfCenter I : ℝ) : ℂ)))
          else 0 := by
    intro g b
    have hexp_split : ∀ (n : ℕ) (θ : ℝ),
        Complex.exp (2 * π * Complex.I * (n : ℂ) * ((θ + sgn * halfCenter I : ℝ) : ℂ)) =
        Complex.exp (2 * π * Complex.I * (n : ℂ) * (θ : ℂ)) *
          Complex.exp (2 * π * Complex.I * (n : ℂ) * ((sgn * halfCenter I : ℝ) : ℂ)) := by
      intro n θ; rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hrew : ∀ θ : ℝ,
        (∑ m ∈ range M, b m * Complex.exp (2 * π * Complex.I * (θ : ℂ)) ^ m) *
          star (packetPhase I sgn *
            ∑ n ∈ range (waveletSupportEnd I.level),
              (g n : ℂ) *
                Complex.exp (2 * π * Complex.I * (n : ℂ) *
                  ((θ + sgn * halfCenter I : ℝ) : ℂ))) =
        star (packetPhase I sgn) *
          ∑ m ∈ range M, ∑ n ∈ range (waveletSupportEnd I.level),
            (b m * (g n : ℂ) *
              star (Complex.exp (2 * π * Complex.I * (n : ℂ) *
                ((sgn * halfCenter I : ℝ) : ℂ)))) *
              (Complex.exp (2 * π * Complex.I * (m : ℂ) * (θ : ℂ)) *
                star (Complex.exp (2 * π * Complex.I * (n : ℂ) * (θ : ℂ)))) := by
      intro θ
      rw [star_mul', star_sum, mul_sum, sum_mul]
      conv_rhs => rw [mul_sum]
      refine sum_congr rfl fun m _ ↦ ?_
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun n _ ↦ ?_
      rw [hexp_split n θ, star_mul', star_mul', Complex.star_def, Complex.conj_ofReal,
        ← Complex.exp_natCast_mul]
      have hpow : (m : ℂ) * (2 * π * Complex.I * (θ : ℂ)) =
          2 * π * Complex.I * (m : ℂ) * (θ : ℂ) := by ring
      rw [hpow]; ring
    simp_rw [hrew]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum fun m _ ↦
        Continuous.intervalIntegrable (by fun_prop) 0 1]
    congr 1
    refine sum_congr rfl fun m _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum fun n _ ↦
      Continuous.intervalIntegrable (by fun_prop) 0 1]
    refine sum_congr rfl fun n _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, integral_exp_mul_star_exp, mul_ite, mul_one, mul_zero]
  have hRHS_rew : ∀ θ : ℝ,
      ∑ m ∈ range M,
          a m * (m : ℂ) * ((r : ℂ) * Complex.exp (2 * π * Complex.I * (θ : ℂ))) ^ m =
      ∑ m ∈ range M, (a m * (m : ℂ) * (r : ℂ) ^ m) *
        Complex.exp (2 * π * Complex.I * (θ : ℂ)) ^ m := by
    intro θ; refine sum_congr rfl fun m _ ↦ ?_; rw [mul_pow]; ring
  simp_rw [hRHS_rew]
  rw [hsingle (fun n ↦ bell N I.level (n : ℝ)) a,
    hsingle (fun n ↦ dualBell N I.level r (n : ℝ)) (fun m ↦ a m * (m : ℂ) * (r : ℂ) ^ m)]
  congr 1
  refine sum_congr rfl fun m _ ↦ sum_congr rfl fun n _ ↦ ?_
  split_ifs with hmn
  · subst hmn
    rw [dualBell_eq_bell_div hI hr m]
    by_cases hm0 : m = 0
    · subst hm0
      have hb0 : bell N I.level 0 = 0 :=
        bell_eq_zero_of_le hI (by positivity)
      simp [hb0]
    · have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
      have hrp : (r ^ m : ℝ) ≠ 0 := pow_ne_zero m hr.ne'
      have hcancel :
          ((m : ℂ) * (r : ℂ) ^ m) * ((((m : ℝ) * r ^ m)⁻¹ : ℝ) : ℂ) = 1 := by
        push_cast; field_simp [Complex.ofReal_ne_zero.mpr hmR, Complex.ofReal_ne_zero.mpr hr.ne']
      calc a m * (bell N I.level (m : ℝ) : ℂ) *
            star (Complex.exp (2 * π * Complex.I * (m : ℂ) * ((sgn * halfCenter I : ℝ) : ℂ)))
          = a m * (((m : ℂ) * (r : ℂ) ^ m) * ((((m : ℝ) * r ^ m)⁻¹ : ℝ) : ℂ)) *
              (bell N I.level (m : ℝ) : ℂ) *
              star (Complex.exp (2 * π * Complex.I * (m : ℂ) *
                ((sgn * halfCenter I : ℝ) : ℂ))) := by
            rw [hcancel, mul_one]
        _ = _ := by push_cast; ring
  · rfl

end WaveletDecay
