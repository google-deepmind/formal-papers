module

public import PaperLib.Analysis.Polynomial.BernsteinLax

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Complex Fejér–Riesz Spectral Factorization

Unit-circle conjugate-reciprocal symmetry, complex and real Fejér–Riesz spectral factorization on
$\mathbb{C}[X]$, $\mathbb{R}[X]$, and Laurent/trigonometric sums on the unit circle, Fourier
orthogonality, and Toeplitz autocorrelation factorization:

## Main declarations

- `Polynomial.star_exp_phase_mul_eval_of_conjReverse`,
  `Polynomial.im_exp_phase_mul_eval_of_conjReverse`: unit-circle reality of the phase-centered
  evaluation $e^{-i N \theta} R(e^{i \theta})$ for conjugate-reciprocal polynomials satisfying
  $R^{*, 2N} = R$.
- `Polynomial.exp_phase_mul_eval_mul_conjReverse`: squared-modulus factorization identity
  $e^{-i d \theta} (F \cdot F^{*, d})(e^{i \theta}) = |F(e^{i \theta})|^2$.
- `Polynomial.exists_complex_fejerRiesz_factorization`,
  `Polynomial.exists_complex_fejerRiesz_factorization_unitCircle`,
  `Polynomial.exists_laurent_fejerRiesz_factorization_unitCircle`: complex Fejér–Riesz spectral
  factorization for polynomials and Laurent sums nonnegative on the unit circle $|z| = 1$.
- `Polynomial.exists_real_complex_fejerRiesz_factorization`: real-coefficient polynomial
  Fejér–Riesz spectral factorization yielding $p \in \mathbb{R}[X]$ when $R \in \mathbb{R}[X]$.
- `Polynomial.unitCircleTrigSum`, `Polynomial.unitCircleTrigSum_def`,
  `Polynomial.unitCircleTrigSum_apply`, `Polynomial.continuous_unitCircleTrigSum`,
  `Polynomial.integral_unitCircleTrigSum_mul_exp`, `Polynomial.unitCircleTrigSum_im_eq_zero_iff`:
  unit-circle trigonometric sums, Fourier orthogonality on $[0, 2\pi]$, and Hermitian symmetry of
  real-valued trigonometric sums.
- `Polynomial.exists_trig_fejerRiesz_factorization`,
  `Polynomial.exists_real_trig_fejerRiesz_factorization`: trigonometric Fejér–Riesz factorization
  of nonnegative complex or real-coefficient trigonometric polynomials into $|p(e^{it})|^2$ with
  Toeplitz autocorrelation identities.
- `Polynomial.unitCircleTrigSum_one_add_cos_nonneg`, `Polynomial.not_exists_fejerRiesz_cos`:
  explicit positive witness $1 + \cos t = |(1 + e^{it}) / \sqrt{2}|^2$ and negative nonnegativity
  witness $\cos t$.

## References

* Benjamin Bedert, *On the zeros of reciprocal Littlewood polynomials*, arXiv:2312.04454 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped Polynomial Real

namespace Polynomial

section Helpers

private lemma natDegree_le_of_forall_coeff_gt_eq_zero {p : ℂ[X]} {n : ℕ}
    (h : ∀ k > n, p.coeff k = 0) : p.natDegree ≤ n :=
  natDegree_le_iff_coeff_eq_zero.mpr h

private lemma injOn_exp_Ioo (θ : ℝ) :
    Set.InjOn (fun t : ℝ ↦ Complex.exp (t * Complex.I)) (Set.Ioo θ (θ + 1)) := by
  intro t₁ ht₁ t₂ ht₂ heq
  dsimp only at heq
  rw [← sub_eq_zero]
  have hdiv : Complex.exp ((t₁ - t₂) * Complex.I) = 1 := by
    rw [sub_mul, Complex.exp_sub, heq, div_self (Complex.exp_ne_zero _)]
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hdiv
  have him := congr_arg Complex.im hm
  rw [← Complex.ofReal_sub, Complex.mul_I_im, Complex.ofReal_re] at him
  have him2 : t₁ - t₂ = (m : ℝ) * (2 * Real.pi) := by
    simpa [Complex.mul_im, Complex.intCast_re, Complex.intCast_im] using him
  have hlt : |t₁ - t₂| < 2 * Real.pi := by
    have h1 : |t₁ - t₂| < 1 :=
      abs_sub_lt_iff.mpr ⟨by linarith [ht₁.2, ht₂.1], by linarith [ht₁.1, ht₂.2]⟩
    linarith [Real.two_le_pi]
  have hm0 : m = 0 := by
    by_contra hm_ne
    have habs : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm_ne
    have h1 : 2 * Real.pi ≤ |t₁ - t₂| := by
      rw [him2, abs_mul, abs_of_pos Real.two_pi_pos]
      nlinarith [Real.two_pi_pos]
    linarith
  rw [hm0, Int.cast_zero, zero_mul] at him2
  exact him2

private lemma infinite_range_exp_I :
    (Set.range fun t : ℝ ↦ Complex.exp (t * Complex.I)).Infinite :=
  ((Set.Ioo_infinite (lt_add_one (0 : ℝ))).image (injOn_exp_Ioo 0)).mono
    (Set.image_subset_range _ _)

private lemma nonneg_of_continuous_exp_ne_zero {h : ℝ → ℝ} (hcont : Continuous h)
    {Q : ℂ[X]} (hQ : Q ≠ 0)
    (hne : ∀ θ : ℝ, Q.eval (Complex.exp (θ * Complex.I)) ≠ 0 → 0 ≤ h θ) :
    ∀ θ : ℝ, 0 ≤ h θ := by
  intro θ
  by_cases hθ : Q.eval (Complex.exp (θ * Complex.I)) ≠ 0
  · exact hne θ hθ
  let bad : Set ℝ :=
    (fun t : ℝ ↦ Complex.exp (t * Complex.I)) ⁻¹' (Q.roots.toFinset : Set ℂ) ∩
      Set.Ioo θ (θ + 1)
  have hbad_img : (fun t : ℝ ↦ Complex.exp (t * Complex.I)) '' bad ⊆
      (Q.roots.toFinset : Set ℂ) := Set.image_subset_iff.mpr Set.inter_subset_left
  have hbad_fin : bad.Finite :=
    (Q.roots.toFinset.finite_toSet.subset hbad_img).of_finite_image
      ((injOn_exp_Ioo θ).mono Set.inter_subset_right)
  have hpick : ∀ n : ℕ, ∃ t ∈ Set.Ioo θ (θ + 1 / ((n : ℝ) + 1)), t ∉ bad := fun n ↦
    ((Set.Ioo_infinite (lt_add_of_pos_right θ (by positivity))).sdiff hbad_fin).nonempty
  choose t ht_mem ht_nbad using hpick
  have ht_pos : ∀ n : ℕ, 0 ≤ h (t n) := fun n ↦ by
    apply hne (t n)
    intro h0
    apply ht_nbad n
    refine ⟨?_, ?_⟩
    · simp only [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset, mem_roots hQ,
        IsRoot.def]
      exact h0
    · have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      exact ⟨(ht_mem n).1, (ht_mem n).2.trans_le (by linarith)⟩
  have hlim_rhs : Filter.Tendsto (fun n : ℕ ↦ θ + 1 / ((n : ℝ) + 1))
      Filter.atTop (nhds (θ + 0)) :=
    Filter.Tendsto.add tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat
  rw [add_zero] at hlim_rhs
  have ht_tend : Filter.Tendsto t Filter.atTop (nhds θ) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_rhs
      (fun n ↦ (ht_mem n).1.le) (fun n ↦ (ht_mem n).2.le)
  exact ge_of_tendsto ((hcont.tendsto θ).comp ht_tend) (Filter.Eventually.of_forall ht_pos)

private lemma dvd_sq_of_eval_and_deriv_eq_zero {P : ℂ[X]} {r : ℂ}
    (h0 : P.eval r = 0) (h1 : P.derivative.eval r = 0) : (X - C r) ^ 2 ∣ P := by
  obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.mpr h0
  have hd : P.derivative = Q + (X - C r) * Q.derivative := by
    rw [hQ, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul]
  have hQr : Q.eval r = 0 := by simpa [h1] using (congr_arg (eval r) hd).symm
  obtain ⟨S, hS⟩ := dvd_iff_isRoot.mpr hQr
  exact ⟨S, by rw [hQ, hS]; ring⟩

end Helpers

/-! ### Unit-Circle Conjugate-Reciprocal Symmetry and Complex Fejér–Riesz Factorization -/

section ComplexFejerRiesz

/-- For a conjugate-reciprocal polynomial `R` satisfying `R.conjReverse (2 * N) = R` with vanishing
coefficients above `2 * N`, the phase-centered evaluation
$e^{-i N \theta} R(e^{i \theta})$ is fixed by complex conjugation. -/
theorem star_exp_phase_mul_eval_of_conjReverse {N : ℕ} {R : ℂ[X]}
    (hdeg : ∀ j > 2 * N, R.coeff j = 0) (hrev : R.conjReverse (2 * N) = R) (θ : ℝ) :
    starRingEnd ℂ (Complex.exp (-(N : ℂ) * θ * Complex.I) *
        R.eval (Complex.exp (θ * Complex.I))) =
      Complex.exp (-(N : ℂ) * θ * Complex.I) * R.eval (Complex.exp (θ * Complex.I)) := by
  have hnorm : ‖Complex.exp (θ * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hev := eval_conjReverse_of_norm_eq_one hdeg hnorm
  rw [hrev] at hev
  have hpow : Complex.exp (θ * Complex.I) ^ (2 * N) =
      Complex.exp ((2 * N : ℂ) * θ * Complex.I) := by
    rw [← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  rw [hpow] at hev
  have hstar_eval : starRingEnd ℂ (R.eval (Complex.exp (θ * Complex.I))) =
      Complex.exp (-(2 * N : ℂ) * θ * Complex.I) * R.eval (Complex.exp (θ * Complex.I)) := by
    have hmul := congrArg (Complex.exp (-(2 * N : ℂ) * θ * Complex.I) * ·) hev.symm
    have hphase : Complex.exp (-(2 * N : ℂ) * θ * Complex.I) *
        Complex.exp ((2 * N : ℂ) * θ * Complex.I) = 1 := by
      rw [← Complex.exp_add]
      simp [mul_comm]
    rw [← mul_assoc, hphase, one_mul] at hmul
    exact hmul
  have hstar_exp : starRingEnd ℂ (Complex.exp (-(N : ℂ) * θ * Complex.I)) =
      Complex.exp ((N : ℂ) * θ * Complex.I) := by
    rw [← Complex.exp_conj]
    congr 1
    simp [mul_comm]
  rw [map_mul, hstar_exp, hstar_eval, ← mul_assoc, ← Complex.exp_add]
  congr 2
  ring

/-- For a conjugate-reciprocal polynomial `R` satisfying `R.conjReverse (2 * N) = R` with vanishing
coefficients above `2 * N`, the phase-centered evaluation
$e^{-i N \theta} R(e^{i \theta})$ is real (has zero imaginary part). -/
theorem im_exp_phase_mul_eval_of_conjReverse {N : ℕ} {R : ℂ[X]}
    (hdeg : ∀ j > 2 * N, R.coeff j = 0) (hrev : R.conjReverse (2 * N) = R) (θ : ℝ) :
    (Complex.exp (-(N : ℂ) * θ * Complex.I) * R.eval (Complex.exp (θ * Complex.I))).im = 0 := by
  have him := congrArg Complex.im (star_exp_phase_mul_eval_of_conjReverse hdeg hrev θ)
  rw [Complex.conj_im] at him
  linarith

/-- Squared-modulus evaluation of $F \cdot F^{*, d}$ on the unit circle: if all coefficients of
`F : ℂ[X]` above `d` vanish, then
$e^{-i d \theta} (F \cdot F^{*, d})(e^{i \theta}) = |F(e^{i \theta})|^2$. -/
theorem exp_phase_mul_eval_mul_conjReverse {d : ℕ} {F : ℂ[X]}
    (hdeg : ∀ j > d, F.coeff j = 0) (θ : ℝ) :
    Complex.exp (-(d : ℂ) * θ * Complex.I) *
        (F * F.conjReverse d).eval (Complex.exp (θ * Complex.I)) =
      ((‖F.eval (Complex.exp (θ * Complex.I))‖ ^ 2 : ℝ) : ℂ) := by
  rw [eval_mul, eval_conjReverse_of_norm_eq_one hdeg (Complex.norm_exp_ofReal_mul_I θ)]
  have hpow : Complex.exp (θ * Complex.I) ^ d = Complex.exp ((d : ℂ) * θ * Complex.I) := by
    rw [← Complex.exp_natCast_mul]
    congr 1
    ring
  have hphase : Complex.exp (-(d : ℂ) * θ * Complex.I) *
      Complex.exp ((d : ℂ) * θ * Complex.I) = 1 := by
    rw [← Complex.exp_add]
    simp [mul_comm]
  rw [hpow]
  calc Complex.exp (-(d : ℂ) * θ * Complex.I) *
        (F.eval (Complex.exp (θ * Complex.I)) *
          (Complex.exp ((d : ℂ) * θ * Complex.I) *
            starRingEnd ℂ (F.eval (Complex.exp (θ * Complex.I)))))
      = (Complex.exp (-(d : ℂ) * θ * Complex.I) * Complex.exp ((d : ℂ) * θ * Complex.I)) *
          (F.eval (Complex.exp (θ * Complex.I)) *
            starRingEnd ℂ (F.eval (Complex.exp (θ * Complex.I)))) := by ring
    _ = ((‖F.eval (Complex.exp (θ * Complex.I))‖ ^ 2 : ℝ) : ℂ) := by
      rw [hphase, one_mul, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

private lemma deriv_eq_zero_of_unitCircle_nonneg {N : ℕ} {R : ℂ[X]}
    (hdeg : ∀ j > 2 * N, R.coeff j = 0) (hrev : R.conjReverse (2 * N) = R)
    (hpos : ∀ θ : ℝ, 0 ≤
      (Complex.exp (-(N : ℂ) * θ * Complex.I) * R.eval (Complex.exp (θ * Complex.I))).re)
    {z : ℂ} (hnorm : ‖z‖ = 1) (hz_eval : R.eval z = 0) : R.derivative.eval z = 0 := by
  let θ₀ : ℝ := z.arg
  have hz_exp : Complex.exp (θ₀ * Complex.I) = z := by
    simpa [θ₀, hnorm] using Complex.norm_mul_exp_arg_mul_I z
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  let g : ℝ → ℂ := fun θ ↦
    Complex.exp (-(N : ℂ) * θ * Complex.I) * R.eval (Complex.exp (θ * Complex.I))
  let f : ℝ → ℝ := fun θ ↦ (g θ).re
  have hg_real : ∀ θ : ℝ, g θ = (f θ : ℂ) := fun θ ↦
    Complex.ext rfl (im_exp_phase_mul_eval_of_conjReverse hdeg hrev θ)
  have hf_min : IsLocalMin f θ₀ := Filter.Eventually.of_forall fun θ ↦ by
    change f θ₀ ≤ f θ
    have h0 : f θ₀ = 0 := by simp [f, g, hz_exp, hz_eval]
    rw [h0]
    exact hpos θ
  have hf_deriv0 : deriv f θ₀ = 0 := hf_min.deriv_eq_zero
  let h1' : ℂ := (-(N : ℂ) * Complex.I) * Complex.exp (-(N : ℂ) * θ₀ * Complex.I)
  let h2' : ℂ := R.derivative.eval (Complex.exp (θ₀ * Complex.I)) *
    (Complex.I * Complex.exp (θ₀ * Complex.I))
  have hofR : HasDerivAt (fun θ : ℝ ↦ (θ : ℂ)) 1 θ₀ := by
    simpa using (hasDerivAt_id θ₀).ofReal_comp
  have hg_hd : HasDerivAt g (h1' * R.eval (Complex.exp (θ₀ * Complex.I)) +
      Complex.exp (-(N : ℂ) * θ₀ * Complex.I) * h2') θ₀ := by
    have hd1 : HasDerivAt (fun θ : ℝ ↦ Complex.exp (-(N : ℂ) * (θ : ℂ) * Complex.I)) h1' θ₀ := by
      convert ((hofR.const_mul (-(N : ℂ))).mul_const Complex.I).cexp using 1
      ring
    have hd2 : HasDerivAt (fun θ : ℝ ↦ R.eval (Complex.exp ((θ : ℂ) * Complex.I))) h2' θ₀ := by
      have hexp : HasDerivAt (fun θ : ℝ ↦ Complex.exp ((θ : ℂ) * Complex.I))
          (Complex.I * Complex.exp (θ₀ * Complex.I)) θ₀ := by
        convert (hofR.mul_const Complex.I).cexp using 1
        ring
      have hcomp := (Polynomial.hasDerivAt R (Complex.exp (θ₀ * Complex.I))).comp θ₀ hexp
      convert hcomp using 1
      rfl
    exact hd1.mul hd2
  have hf_hd : HasDerivAt f 0 θ₀ := by
    rw [← hf_deriv0]
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ₀ hg_hd).differentiableAt.hasDerivAt
  have hg_hd0 : HasDerivAt g 0 θ₀ := by
    convert hf_hd.ofReal_comp using 1
    ext θ
    exact hg_real θ
  have huniq := hg_hd.unique hg_hd0
  rw [hz_exp, hz_eval, mul_zero, zero_add] at huniq
  have hmul0 : R.derivative.eval z *
      (Complex.exp (-(N : ℂ) * θ₀ * Complex.I) * (Complex.I * z)) = 0 := by
    calc R.derivative.eval z * (Complex.exp (-(N : ℂ) * θ₀ * Complex.I) * (Complex.I * z))
        = Complex.exp (-(N : ℂ) * θ₀ * Complex.I) * h2' := by simp [h2', hz_exp]; ring
      _ = 0 := huniq
  exact (mul_eq_zero.mp hmul0).resolve_right
    (mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero Complex.I_ne_zero hz0))

private lemma fejerRiesz_inductive_prep_gen {k m : ℕ} (hm : m ≤ k) {R F R1 : ℂ[X]}
    (hR_ne : R ≠ 0) (hR_deg : ∀ j > 2 * k, R.coeff j = 0) (hR_rev : R.conjReverse (2 * k) = R)
    (hF_deg : ∀ j > m, F.coeff j = 0) (hF_ne : F ≠ 0)
    (hQ_deg : (F * F.conjReverse m).natDegree = 2 * m)
    (hRR1 : R = (F * F.conjReverse m) * R1)
    (hpos : ∀ θ : ℝ, 0 ≤
      (Complex.exp (-(k : ℂ) * θ * Complex.I) * R.eval (Complex.exp (θ * Complex.I))).re) :
    (∀ j > 2 * (k - m), R1.coeff j = 0) ∧ R1.conjReverse (2 * (k - m)) = R1 ∧
      ∀ θ : ℝ, 0 ≤
        (Complex.exp (-((k - m : ℕ) : ℂ) * θ * Complex.I) *
          R1.eval (Complex.exp (θ * Complex.I))).re := by
  let Q := F * F.conjReverse m
  have hQ_ne : Q ≠ 0 := fun h ↦ hR_ne (by dsimp [Q] at h; rw [hRR1, h, zero_mul])
  have hR1_ne : R1 ≠ 0 := fun h ↦ hR_ne (by rw [hRR1, h, mul_zero])
  have hR_nd : R.natDegree ≤ 2 * k := natDegree_le_of_forall_coeff_gt_eq_zero hR_deg
  have hnd : R.natDegree = 2 * m + R1.natDegree := by
    rw [hRR1, natDegree_mul hQ_ne hR1_ne, hQ_deg]
  have hR1_nd : R1.natDegree ≤ 2 * (k - m) := by omega
  have hR1_deg : ∀ j > 2 * (k - m), R1.coeff j = 0 := fun j hj ↦
    coeff_eq_zero_of_natDegree_lt (hR1_nd.trans_lt hj)
  have hF_rev_deg : ∀ j > m, (F.conjReverse m).coeff j = 0 := fun _ hj ↦
    coeff_conjReverse_eq_zero_of_gt hj
  have hQ_coeff_deg : ∀ j > 2 * m, Q.coeff j = 0 := fun j hj ↦
    coeff_eq_zero_of_natDegree_lt (hQ_deg.le.trans_lt hj)
  have hQ_rev : Q.conjReverse (2 * m) = Q := by
    dsimp [Q]
    rw [show (2 * m : ℕ) = m + m by omega, conjReverse_mul hF_deg hF_rev_deg,
      conjReverse_conjReverse hF_deg, mul_comm]
  have hR1_rev : R1.conjReverse (2 * (k - m)) = R1 := by
    have heq : Q * R1.conjReverse (2 * (k - m)) = Q * R1 := by
      calc Q * R1.conjReverse (2 * (k - m))
          = Q.conjReverse (2 * m) * R1.conjReverse (2 * (k - m)) := by rw [hQ_rev]
        _ = (Q * R1).conjReverse (2 * m + 2 * (k - m)) :=
            (conjReverse_mul hQ_coeff_deg hR1_deg).symm
        _ = R.conjReverse (2 * k) := by
            rw [← hRR1, show 2 * m + 2 * (k - m) = 2 * k by omega]
        _ = Q * R1 := hR_rev.trans hRR1
    exact mul_left_cancel₀ hQ_ne heq
  have hcont : Continuous (fun θ : ℝ ↦
      (Complex.exp (-((k - m : ℕ) : ℂ) * θ * Complex.I) *
        R1.eval (Complex.exp (θ * Complex.I))).re) := by
    fun_prop
  have hR1_pos : ∀ θ : ℝ, 0 ≤
      (Complex.exp (-((k - m : ℕ) : ℂ) * θ * Complex.I) *
        R1.eval (Complex.exp (θ * Complex.I))).re := by
    refine nonneg_of_continuous_exp_ne_zero hcont hF_ne ?_
    intro θ hFne
    have hfac : Complex.exp (-(k : ℂ) * θ * Complex.I) *
        R.eval (Complex.exp (θ * Complex.I)) =
        ((‖F.eval (Complex.exp (θ * Complex.I))‖ ^ 2 : ℝ) : ℂ) *
          (Complex.exp (-((k - m : ℕ) : ℂ) * θ * Complex.I) *
            R1.eval (Complex.exp (θ * Complex.I))) := by
      rw [hRR1, eval_mul, ← exp_phase_mul_eval_mul_conjReverse hF_deg θ]
      have hexp_split : Complex.exp (-(k : ℂ) * θ * Complex.I) =
          Complex.exp (-(m : ℂ) * θ * Complex.I) *
            Complex.exp (-((k - m : ℕ) : ℂ) * θ * Complex.I) := by
        rw [← Complex.exp_add]
        congr 1
        rw [Nat.cast_sub hm]
        ring
      rw [hexp_split]
      ring
    have hre := congrArg Complex.re hfac
    rw [Complex.re_ofReal_mul] at hre
    exact nonneg_of_mul_nonneg_right (hre ▸ hpos θ) (sq_pos_of_pos (norm_pos_iff.mpr hFne))
  exact ⟨hR1_deg, hR1_rev, hR1_pos⟩

private lemma fejerRiesz_linear_factor {N : ℕ} {R : ℂ[X]}
    (hdeg : ∀ j > 2 * N, R.coeff j = 0) (hrev : R.conjReverse (2 * N) = R)
    (hpos : ∀ θ : ℝ, 0 ≤
      (Complex.exp (-(N : ℂ) * θ * Complex.I) * R.eval (Complex.exp (θ * Complex.I))).re)
    {z : ℂ} (hz0 : z ≠ 0) (hz_eval : R.eval z = 0) :
    let F : ℂ[X] := X - C z
    F ≠ 0 ∧ (∀ j > 1, F.coeff j = 0) ∧ (F * F.conjReverse 1).natDegree = 2 * 1 ∧
      ∃ R1 : ℂ[X], R = (F * F.conjReverse 1) * R1 := by
  intro F
  have hF_ne : F ≠ 0 := X_sub_C_ne_zero z
  have hF_deg : ∀ j > 1, F.coeff j = 0 := fun j hj ↦
    coeff_eq_zero_of_natDegree_lt ((natDegree_X_sub_C_le z).trans_lt hj)
  have hF_rev_eq : F.conjReverse 1 = 1 - C (starRingEnd ℂ z) * X := by
    dsimp only [F]
    have hX : (X : ℂ[X]).conjReverse 1 = 1 := by
      simpa using conjReverse_X_pow (n := 1) (k := 1) le_rfl
    rw [conjReverse_sub, hX, conjReverse_C, ← C_mul_X_eq_monomial]
  have hF_rev_deg : (F.conjReverse 1).natDegree = 1 := by
    rw [hF_rev_eq, show (1 - C (starRingEnd ℂ z) * X : ℂ[X]) =
      C (-starRingEnd ℂ z) * X + 1 by simp; ring]
    rw [natDegree_add_eq_left_of_natDegree_lt]
    · exact natDegree_C_mul_X (-starRingEnd ℂ z) (neg_ne_zero.mpr (star_ne_zero.mpr hz0))
    · rw [natDegree_C_mul_X (-starRingEnd ℂ z) (neg_ne_zero.mpr (star_ne_zero.mpr hz0))]
      simp
  have hQ_deg : (F * F.conjReverse 1).natDegree = 2 * 1 := by
    have hrev_ne : F.conjReverse 1 ≠ 0 := fun h ↦ by
      rw [h, natDegree_zero] at hF_rev_deg; omega
    rw [natDegree_mul hF_ne hrev_ne, natDegree_X_sub_C, hF_rev_deg]
  refine ⟨hF_ne, hF_deg, hQ_deg, ?_⟩
  by_cases hnorm : ‖z‖ = 1
  · have hz_deriv0 := deriv_eq_zero_of_unitCircle_nonneg hdeg hrev hpos hnorm hz_eval
    obtain ⟨S, hS⟩ := dvd_sq_of_eval_and_deriv_eq_zero hz_eval hz_deriv0
    have hzz : starRingEnd ℂ z * z = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm, one_pow,
        Complex.ofReal_one]
    have hF_rev_fac : F.conjReverse 1 = -C (starRingEnd ℂ z) * F := by
      rw [hF_rev_eq]; dsimp only [F]
      rw [mul_sub, neg_mul, neg_mul, ← C_mul, hzz, C_1]; ring
    refine ⟨-C z * S, ?_⟩
    rw [hS, hF_rev_fac]
    have hczz : C (starRingEnd ℂ z) * C z = 1 := by rw [← C_mul, hzz, C_1]
    calc (X - C z) ^ 2 * S = F * F * S * (C (starRingEnd ℂ z) * C z) := by
          rw [hczz, mul_one]; ring
      _ = F * (-C (starRingEnd ℂ z) * F) * (-C z * S) := by ring
  · have hz_inv : R.eval (starRingEnd ℂ z)⁻¹ = 0 := by
      rw [← eval_conjReverse_eq_zero_iff hdeg hz0, hrev]; exact hz_eval
    have hne_inv : z ≠ (starRingEnd ℂ z)⁻¹ := by
      intro heq
      have hmul := congrArg (starRingEnd ℂ z * ·) heq
      have hzbar : starRingEnd ℂ z ≠ 0 := mt (map_eq_zero (starRingEnd ℂ)).mp hz0
      rw [mul_inv_cancel₀ hzbar, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq] at hmul
      have hsq : ‖z‖ ^ 2 = 1 := Complex.ofReal_injective (hmul.trans Complex.ofReal_one.symm)
      exact hnorm (by nlinarith [norm_nonneg z])
    have hcop : IsCoprime (X - C z) (X - C (starRingEnd ℂ z)⁻¹) :=
      isCoprime_X_sub_C_of_isUnit_sub <| isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne_inv)
    obtain ⟨S, hS⟩ := hcop.mul_dvd (dvd_iff_isRoot.mpr hz_eval) (dvd_iff_isRoot.mpr hz_inv)
    have hzbar : starRingEnd ℂ z ≠ 0 := mt (map_eq_zero (starRingEnd ℂ)).mp hz0
    have hzz : starRingEnd ℂ z * (starRingEnd ℂ z)⁻¹ = 1 := mul_inv_cancel₀ hzbar
    have hF_rev_fac :
        F.conjReverse 1 = -C (starRingEnd ℂ z) * (X - C (starRingEnd ℂ z)⁻¹) := by
      rw [hF_rev_eq, mul_sub, neg_mul, neg_mul, ← C_mul, hzz, C_1]; ring
    refine ⟨-C (starRingEnd ℂ z)⁻¹ * S, ?_⟩
    rw [hS, hF_rev_fac]
    have hczz : C (starRingEnd ℂ z) * C (starRingEnd ℂ z)⁻¹ = 1 := by rw [← C_mul, hzz, C_1]
    calc (X - C z) * (X - C (starRingEnd ℂ z)⁻¹) * S
        = F * (X - C (starRingEnd ℂ z)⁻¹) * S *
            (C (starRingEnd ℂ z) * C (starRingEnd ℂ z)⁻¹) := by rw [hczz, mul_one]
      _ = F * (-C (starRingEnd ℂ z) * (X - C (starRingEnd ℂ z)⁻¹)) *
            (-C (starRingEnd ℂ z)⁻¹ * S) := by ring

/-- **Complex Fejér–Riesz spectral factorization:** if $R \in \mathbb{C}[X]$ has coefficients
vanishing above $2 N$, satisfies $R^{*, 2N} = R$, and obeys
$\mathrm{Re}(e^{-i N \theta} R(e^{i \theta})) \ge 0$ for all $\theta \in \mathbb{R}$, then there
exists $p \in \mathbb{C}[X]$ with $\deg p \le N$ such that
$\mathrm{Re}(e^{-i N \theta} R(e^{i \theta})) = |p(e^{i \theta})|^2$ for all
$\theta \in \mathbb{R}$. -/
theorem exists_complex_fejerRiesz_factorization :
    ∀ (N : ℕ) (R : ℂ[X]),
      (∀ j > 2 * N, R.coeff j = 0) →
      R.conjReverse (2 * N) = R →
      (∀ θ : ℝ, 0 ≤
        (Complex.exp (-(N : ℂ) * θ * Complex.I) * R.eval (Complex.exp (θ * Complex.I))).re) →
      ∃ p : ℂ[X], p.natDegree ≤ N ∧ ∀ θ : ℝ,
        (Complex.exp (-(N : ℂ) * θ * Complex.I) * R.eval (Complex.exp (θ * Complex.I))).re =
          ‖p.eval (Complex.exp (θ * Complex.I))‖ ^ 2
  | 0, R, hdeg, hrev, hpos => by
    have hnd : R.natDegree = 0 :=
      Nat.eq_zero_of_le_zero (natDegree_le_of_forall_coeff_gt_eq_zero (by simpa using hdeg))
    let c0 : ℂ := R.coeff 0
    have hRc : R = C c0 := eq_C_of_natDegree_eq_zero hnd
    have hc0_im : c0.im = 0 := by
      have him := im_exp_phase_mul_eval_of_conjReverse hdeg hrev 0
      simpa [hRc] using him
    have hc0_re : 0 ≤ c0.re := by
      have hp := hpos 0
      simpa [hRc] using hp
    refine ⟨C ((Real.sqrt c0.re : ℝ) : ℂ), by simp, fun θ ↦ ?_⟩
    rw [hRc]
    simp only [Nat.cast_zero, neg_zero, zero_mul, Complex.exp_zero, one_mul, eval_C,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hc0_re]
  | k + 1, R, hdeg, hrev, hpos => by
    by_cases hR0 : R = 0
    · exact ⟨0, by simp, fun θ ↦ by simp [hR0]⟩
    have hR_deg_pos : 0 < R.natDegree := by
      by_contra! hle
      have hRc : R = C (R.coeff 0) := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hle)
      have hrev0 := congrArg (fun p : ℂ[X] ↦ p.coeff (2 * (k + 1))) hrev
      rw [coeff_conjReverse, ite_eq_left le_rfl, Nat.sub_self, hRc] at hrev0
      simp only [coeff_C_of_ne_zero (by omega : 2 * (k + 1) ≠ 0), coeff_C_zero, map_eq_zero]
        at hrev0
      exact hR0 (by rw [hRc, hrev0, C_0])
    have hR_deg : 0 < R.degree := natDegree_pos_iff_degree_pos.mp hR_deg_pos
    obtain ⟨z, hz⟩ := Complex.exists_root hR_deg
    have hz_eval : R.eval z = 0 := hz
    by_cases hz0 : z = 0
    · subst hz0
      have hc0 : R.coeff 0 = 0 := by simpa [coeff_zero_eq_eval_zero] using hz_eval
      have hc2k : R.coeff (2 * (k + 1)) = 0 := by
        have h := congrArg (fun p : ℂ[X] ↦ p.coeff (2 * (k + 1))) hrev
        rw [coeff_conjReverse, ite_eq_left le_rfl, Nat.sub_self, hc0, map_zero] at h
        exact h.symm
      obtain ⟨R0, hR0eq⟩ := dvd_iff_isRoot.mpr hz
      simp only [C_0, sub_zero] at hR0eq
      have hR0_deg : ∀ j > 2 * k, R0.coeff j = 0 := fun j hj ↦ by
        have hcoeff : R.coeff (j + 1) = R0.coeff j := by
          rw [hR0eq, coeff_X_mul]
        rw [← hcoeff]
        rcases eq_or_lt_of_le (show 2 * (k + 1) ≤ j + 1 by omega) with heq | hgt
        · exact heq ▸ hc2k
        · exact hdeg (j + 1) hgt
      have hR0_rev : R0.conjReverse (2 * k) = R0 := by
        ext j
        rw [coeff_conjReverse]
        split_ifs with hj
        · have hsub : 2 * (k + 1) - (j + 1) = 2 * k - j + 1 := by omega
          have h1 : R0.coeff (2 * k - j) = R.coeff (2 * (k + 1) - (j + 1)) := by
            rw [hsub, hR0eq, coeff_X_mul]
          have h2 := congrArg (fun p : ℂ[X] ↦ p.coeff (j + 1)) hrev
          rw [coeff_conjReverse, ite_eq_left (by omega)] at h2
          rw [h1, h2, hR0eq, coeff_X_mul]
        · exact (hR0_deg j (by omega)).symm
      have hphase (θ : ℝ) : Complex.exp (-((k + 1 : ℕ) : ℂ) * θ * Complex.I) *
          R.eval (Complex.exp (θ * Complex.I)) =
          Complex.exp (-(k : ℂ) * θ * Complex.I) * R0.eval (Complex.exp (θ * Complex.I)) := by
        rw [hR0eq, eval_mul, eval_X, ← mul_assoc, ← Complex.exp_add]
        congr 2
        push_cast
        ring
      obtain ⟨p0, hp0_deg, hp0⟩ := exists_complex_fejerRiesz_factorization k R0 hR0_deg hR0_rev
        fun θ ↦ by simpa only [← hphase θ] using hpos θ
      exact ⟨p0, hp0_deg.trans (Nat.le_succ k), fun θ ↦ by rw [hphase θ, hp0 θ]⟩
    · let F : ℂ[X] := X - C z
      obtain ⟨hF_ne, hF_deg, hQ_deg, R1, hRR1⟩ :=
        fejerRiesz_linear_factor hdeg hrev hpos hz0 hz_eval
      obtain ⟨hR1_deg, hR1_rev, hR1_pos⟩ :=
        fejerRiesz_inductive_prep_gen (k := k + 1) (m := 1) (by omega) hR0 hdeg hrev hF_deg
          hF_ne hQ_deg hRR1 hpos
      simp only [Nat.add_sub_cancel] at hR1_deg hR1_rev hR1_pos
      obtain ⟨p1, hp1_deg, hp1⟩ :=
        exists_complex_fejerRiesz_factorization k R1 hR1_deg hR1_rev hR1_pos
      refine ⟨F * p1, natDegree_mul_le.trans (by
        have hFd : F.natDegree ≤ 1 := natDegree_X_sub_C_le z
        omega), fun θ ↦ ?_⟩
      have hfac : Complex.exp (-((k + 1 : ℕ) : ℂ) * θ * Complex.I) *
          R.eval (Complex.exp (θ * Complex.I)) =
          ((‖F.eval (Complex.exp (θ * Complex.I))‖ ^ 2 : ℝ) : ℂ) *
            (Complex.exp (-(k : ℂ) * θ * Complex.I) * R1.eval (Complex.exp (θ * Complex.I))) := by
        rw [hRR1, eval_mul, ← exp_phase_mul_eval_mul_conjReverse hF_deg θ]
        have hexp_split : Complex.exp (-((k + 1 : ℕ) : ℂ) * θ * Complex.I) =
            Complex.exp (-(1 : ℂ) * θ * Complex.I) * Complex.exp (-(k : ℂ) * θ * Complex.I) := by
          rw [← Complex.exp_add]
          congr 1
          push_cast
          ring
        rw [hexp_split, Nat.cast_one]
        ring
      rw [hfac, Complex.re_ofReal_mul, hp1 θ, eval_mul, norm_mul, mul_pow]

private lemma exp_I_mul_arg_eq_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    Complex.exp (z.arg * Complex.I) = z := by
  have h := Complex.norm_mul_exp_arg_mul_I z
  rw [hz, Complex.ofReal_one, one_mul] at h
  exact h

/-- **Complex Fejér–Riesz spectral factorization on the unit circle:** if $R \in \mathbb{C}[X]$
has degree at most $2 d$ and $z^{-d} R(z)$ is real and nonnegative for all $z \in \mathbb{C}$ with
$|z| = 1$, then there exists $Q \in \mathbb{C}[X]$ with $\deg Q \le d$ such that
$z^{-d} R(z) = |Q(z)|^2$ and $|Q(z)|^2 = |R(z)|$ for all $|z| = 1$. -/
theorem exists_complex_fejerRiesz_factorization_unitCircle (d : ℕ) (R : ℂ[X])
    (hdeg : R.natDegree ≤ 2 * d)
    (hreal : ∀ z : ℂ, ‖z‖ = 1 → (z ^ (-(d : ℤ)) * R.eval z).im = 0)
    (hnonneg : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ (z ^ (-(d : ℤ)) * R.eval z).re) :
    ∃ Q : ℂ[X], Q.natDegree ≤ d ∧
      (∀ z : ℂ, ‖z‖ = 1 → z ^ (-(d : ℤ)) * R.eval z = ((‖Q.eval z‖ ^ 2 : ℝ) : ℂ)) ∧
      (∀ z : ℂ, ‖z‖ = 1 → ‖Q.eval z‖ ^ 2 = ‖R.eval z‖) := by
  have hdeg' : ∀ j > 2 * d, R.coeff j = 0 := fun j hj ↦
    coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hj)
  have hrev : R.conjReverse (2 * d) = R := by
    refine eq_of_infinite_eval_eq (R.conjReverse (2 * d)) R (infinite_range_exp_I.mono ?_)
    rintro _ ⟨θ, rfl⟩
    rw [Set.mem_ofPred_eq]
    set z : ℂ := Complex.exp (θ * Complex.I)
    have hz : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    have hz_ne : z ≠ 0 := Complex.exp_ne_zero _
    have hz_star : starRingEnd ℂ z = z⁻¹ := by
      have h := Complex.mul_conj z
      rw [Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one] at h
      exact eq_inv_of_mul_eq_one_right h
    have him : (z ^ (-(d : ℤ)) * R.eval z).im = 0 := hreal z hz
    have hconj : starRingEnd ℂ (z ^ (-(d : ℤ)) * R.eval z) = z ^ (-(d : ℤ)) * R.eval z :=
      Complex.ext rfl (by rw [Complex.conj_im, him, neg_zero])
    rw [map_mul, map_zpow₀, hz_star, inv_zpow, ← zpow_neg, neg_neg] at hconj
    rw [eval_conjReverse_of_norm_eq_one hdeg' hz]
    have hmul := congrArg (z ^ (d : ℤ) * ·) hconj
    have hz2d : (z ^ (2 * d) : ℂ) = z ^ (d : ℤ) * z ^ (d : ℤ) := by
      rw [← zpow_natCast, ← zpow_add₀ hz_ne]; congr 1; omega
    have hz0d : z ^ (d : ℤ) * z ^ (-(d : ℤ)) = 1 := by
      rw [← zpow_add₀ hz_ne, add_neg_cancel, zpow_zero]
    rw [← mul_assoc, ← hz2d] at hmul
    rw [← mul_assoc, hz0d, one_mul] at hmul
    exact hmul
  have hnonneg_exp : ∀ θ : ℝ, 0 ≤
      (Complex.exp (-(d : ℂ) * θ * Complex.I) * R.eval (Complex.exp (θ * Complex.I))).re := by
    intro θ
    have hexp_zpow : Complex.exp (θ * Complex.I) ^ (-(d : ℤ)) =
        Complex.exp (-(d : ℂ) * θ * Complex.I) := by
      rw [zpow_neg, zpow_natCast, ← Complex.exp_natCast_mul, ← Complex.exp_neg]
      congr 1; ring
    rw [← hexp_zpow]
    exact hnonneg _ (Complex.norm_exp_ofReal_mul_I θ)
  obtain ⟨Q, hQ_deg, hQ_exp⟩ := exists_complex_fejerRiesz_factorization d R hdeg' hrev hnonneg_exp
  have hQ_eq (z : ℂ) (hz : ‖z‖ = 1) :
      z ^ (-(d : ℤ)) * R.eval z = ((‖Q.eval z‖ ^ 2 : ℝ) : ℂ) := by
    have hz_exp : Complex.exp (z.arg * Complex.I) = z := exp_I_mul_arg_eq_of_norm_eq_one hz
    have hexp_zpow : Complex.exp (z.arg * Complex.I) ^ (-(d : ℤ)) =
        Complex.exp (-(d : ℂ) * z.arg * Complex.I) := by
      rw [zpow_neg, zpow_natCast, ← Complex.exp_natCast_mul, ← Complex.exp_neg]
      congr 1; ring
    apply Complex.ext
    · rw [Complex.ofReal_re, ← hz_exp, hexp_zpow]
      exact hQ_exp z.arg
    · rw [Complex.ofReal_im]
      exact hreal z hz
  refine ⟨Q, hQ_deg, hQ_eq, fun z hz ↦ ?_⟩
  have hnorm_eq := congrArg norm (hQ_eq z hz)
  rw [norm_mul, norm_zpow, hz, one_zpow, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg _)] at hnorm_eq
  exact hnorm_eq.symm

/-- **Laurent Fejér–Riesz spectral factorization on the unit circle:** if a complex Laurent
polynomial $\sum_{k = -d}^d c_k z^k$ is real and nonnegative for all $z \in \mathbb{C}$ with
$|z| = 1$, then there exists $Q \in \mathbb{C}[X]$ with $\deg Q \le d$ such that
$\sum_{k = -d}^d c_k z^k = |Q(z)|^2$ and $|Q(z)|^2 = \left|\sum_{k = -d}^d c_k z^k\right|$
for all $|z| = 1$. -/
theorem exists_laurent_fejerRiesz_factorization_unitCircle (d : ℕ) (c : ℤ → ℂ)
    (hreal : ∀ z : ℂ, ‖z‖ = 1 →
      (∑ k ∈ Finset.Icc (-(d : ℤ)) d, c k * z ^ k).im = 0)
    (hnonneg : ∀ z : ℂ, ‖z‖ = 1 →
      0 ≤ (∑ k ∈ Finset.Icc (-(d : ℤ)) d, c k * z ^ k).re) :
    ∃ Q : ℂ[X], Q.natDegree ≤ d ∧
      (∀ z : ℂ, ‖z‖ = 1 →
        ∑ k ∈ Finset.Icc (-(d : ℤ)) d, c k * z ^ k = ((‖Q.eval z‖ ^ 2 : ℝ) : ℂ)) ∧
      (∀ z : ℂ, ‖z‖ = 1 →
        ‖Q.eval z‖ ^ 2 = ‖∑ k ∈ Finset.Icc (-(d : ℤ)) d, c k * z ^ k‖) := by
  let R : ℂ[X] := ∑ k ∈ Finset.range (2 * d + 1), monomial k (c ((k : ℤ) - d))
  have hR_deg : R.natDegree ≤ 2 * d := by
    dsimp only [R]
    refine natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    exact (natDegree_monomial_le _).trans (by omega)
  have hR_eval (z : ℂ) (hz : ‖z‖ = 1) :
      z ^ (-(d : ℤ)) * R.eval z = ∑ k ∈ Finset.Icc (-(d : ℤ)) d, c k * z ^ k := by
    have hz_ne : z ≠ 0 := by intro h; rw [h, norm_zero] at hz; norm_num at hz
    dsimp only [R]
    rw [eval_finsetSum, Finset.mul_sum]
    refine Finset.sum_bij (fun k _ ↦ (k : ℤ) - d) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_range] at hk; exact Finset.mem_Icc.mpr (by omega)
    · intro a _ b _ hab; omega
    · intro n hn; rw [Finset.mem_Icc] at hn
      refine ⟨(n + d).toNat, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k _
      rw [eval_monomial]
      have hzpow : z ^ (-(d : ℤ)) * z ^ (k : ℕ) = z ^ ((k : ℤ) - d) := by
        rw [← zpow_natCast, ← zpow_add₀ hz_ne]; congr 1; omega
      calc z ^ (-(d : ℤ)) * (c ((k : ℤ) - d) * z ^ k)
          = c ((k : ℤ) - d) * (z ^ (-(d : ℤ)) * z ^ k) := by ring
        _ = c ((k : ℤ) - d) * z ^ ((k : ℤ) - d) := by rw [hzpow]
  obtain ⟨Q, hQ_deg, hQ1, hQ2⟩ := exists_complex_fejerRiesz_factorization_unitCircle d R hR_deg
    (fun z hz ↦ by rw [hR_eval z hz]; exact hreal z hz)
    (fun z hz ↦ by rw [hR_eval z hz]; exact hnonneg z hz)
  refine ⟨Q, hQ_deg, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rw [← hR_eval z hz]; exact hQ1 z hz
  · have hnorm : ‖z ^ (-(d : ℤ)) * R.eval z‖ = ‖R.eval z‖ := by
      rw [norm_mul, norm_zpow, hz, one_zpow, one_mul]
    rw [← hR_eval z hz, hnorm]; exact hQ2 z hz

private lemma map_star_conjReverse (m : ℕ) (F : ℂ[X]) (hF : F.map (starRingEnd ℂ) = F) :
    (F.conjReverse m).map (starRingEnd ℂ) = F.conjReverse m := by
  ext j
  rw [coeff_map, coeff_conjReverse]
  split_ifs with hj
  · have hc := congrArg (fun p : ℂ[X] ↦ p.coeff (m - j)) hF
    rw [coeff_map] at hc
    rw [Complex.conj_conj]
    exact hc.symm
  · simp

private lemma real_coeff_of_mul_map_star {Q R S : ℂ[X]} (hQ : Q ≠ 0)
    (hQm : Q.map (starRingEnd ℂ) = Q) (hRm : R.map (starRingEnd ℂ) = R) (h : R = Q * S) :
    S.map (starRingEnd ℂ) = S := by
  have heq : Q * S.map (starRingEnd ℂ) = Q * S := by
    calc Q * S.map (starRingEnd ℂ)
        = Q.map (starRingEnd ℂ) * S.map (starRingEnd ℂ) := by rw [hQm]
      _ = (Q * S).map (starRingEnd ℂ) := (Polynomial.map_mul (starRingEnd ℂ)).symm
      _ = R.map (starRingEnd ℂ) := by rw [← h]
      _ = Q * S := hRm.trans h
  exact mul_left_cancel₀ hQ heq

private lemma exists_real_complex_fejerRiesz_aux :
    ∀ N : ℕ, ∀ R : ℂ[X],
      (∀ j > 2 * N, R.coeff j = 0) →
      R.conjReverse (2 * N) = R →
      R.map (starRingEnd ℂ) = R →
      (∀ θ : ℝ, 0 ≤
        (Complex.exp (-(N : ℂ) * θ * Complex.I) * R.eval (Complex.exp (θ * Complex.I))).re) →
      ∃ p : ℂ[X], p.natDegree ≤ N ∧ p.map (starRingEnd ℂ) = p ∧ ∀ θ : ℝ,
        (Complex.exp (-(N : ℂ) * θ * Complex.I) * R.eval (Complex.exp (θ * Complex.I))).re =
          ‖p.eval (Complex.exp (θ * Complex.I))‖ ^ 2 := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro R hdeg hrev hRreal hpos
    rcases eq_or_ne N 0 with rfl | hN0
    · have hnd : R.natDegree = 0 :=
        Nat.eq_zero_of_le_zero (natDegree_le_of_forall_coeff_gt_eq_zero (by simpa using hdeg))
      let c0 : ℂ := R.coeff 0
      have hRc : R = C c0 := eq_C_of_natDegree_eq_zero hnd
      have hc0_im : c0.im = 0 := by
        have h1 := congrArg (fun p : ℂ[X] ↦ p.coeff 0) hRreal
        rw [coeff_map] at h1
        have him := congrArg Complex.im h1
        rw [Complex.conj_im] at him
        linarith
      have hc0_re : 0 ≤ c0.re := by
        have hp := hpos 0
        simpa [hRc] using hp
      refine ⟨C ((Real.sqrt c0.re : ℝ) : ℂ), by simp, by ext j; simp, fun θ ↦ ?_⟩
      rw [hRc]
      simp only [Nat.cast_zero, neg_zero, zero_mul, Complex.exp_zero, one_mul, eval_C,
        Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hc0_re]
    · by_cases hR0 : R = 0
      · exact ⟨0, by simp, by simp, fun θ ↦ by simp [hR0]⟩
      obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
      have hR_deg_pos : 0 < R.natDegree := by
        by_contra! hle
        have hRc : R = C (R.coeff 0) := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hle)
        have hrev0 := congrArg (fun p : ℂ[X] ↦ p.coeff (2 * (k + 1))) hrev
        rw [coeff_conjReverse, ite_eq_left le_rfl, Nat.sub_self, hRc] at hrev0
        simp only [coeff_C_of_ne_zero (by omega : 2 * (k + 1) ≠ 0), coeff_C_zero, map_eq_zero]
          at hrev0
        exact hR0 (by rw [hRc, hrev0, C_0])
      have hR_deg : 0 < R.degree := natDegree_pos_iff_degree_pos.mp hR_deg_pos
      obtain ⟨z, hz⟩ := Complex.exists_root hR_deg
      have hz_eval : R.eval z = 0 := hz
      by_cases hz0 : z = 0
      · subst hz0
        have hc0 : R.coeff 0 = 0 := by simpa [coeff_zero_eq_eval_zero] using hz_eval
        have hc2k : R.coeff (2 * (k + 1)) = 0 := by
          have h := congrArg (fun p : ℂ[X] ↦ p.coeff (2 * (k + 1))) hrev
          rw [coeff_conjReverse, ite_eq_left le_rfl, Nat.sub_self, hc0, map_zero] at h
          exact h.symm
        obtain ⟨R0, hR0eq⟩ := dvd_iff_isRoot.mpr hz
        simp only [C_0, sub_zero] at hR0eq
        have hR0_deg : ∀ j > 2 * k, R0.coeff j = 0 := fun j hj ↦ by
          have hcoeff : R.coeff (j + 1) = R0.coeff j := by rw [hR0eq, coeff_X_mul]
          rw [← hcoeff]
          rcases eq_or_lt_of_le (show 2 * (k + 1) ≤ j + 1 by omega) with heq | hgt
          · exact heq ▸ hc2k
          · exact hdeg (j + 1) hgt
        have hR0_rev : R0.conjReverse (2 * k) = R0 := by
          ext j
          rw [coeff_conjReverse]
          split_ifs with hj
          · have hsub : 2 * (k + 1) - (j + 1) = 2 * k - j + 1 := by omega
            have h1 : R0.coeff (2 * k - j) = R.coeff (2 * (k + 1) - (j + 1)) := by
              rw [hsub, hR0eq, coeff_X_mul]
            have h2 := congrArg (fun p : ℂ[X] ↦ p.coeff (j + 1)) hrev
            rw [coeff_conjReverse, ite_eq_left (by omega)] at h2
            rw [h1, h2, hR0eq, coeff_X_mul]
          · exact (hR0_deg j (by omega)).symm
        have hR0_real : R0.map (starRingEnd ℂ) = R0 :=
          real_coeff_of_mul_map_star X_ne_zero (by simp) hRreal hR0eq
        have hphase (θ : ℝ) : Complex.exp (-((k + 1 : ℕ) : ℂ) * θ * Complex.I) *
            R.eval (Complex.exp (θ * Complex.I)) =
            Complex.exp (-(k : ℂ) * θ * Complex.I) * R0.eval (Complex.exp (θ * Complex.I)) := by
          rw [hR0eq, eval_mul, eval_X, ← mul_assoc, ← Complex.exp_add]
          congr 2; push_cast; ring
        obtain ⟨p0, hp0_deg, hp0_real, hp0⟩ := ih k (by omega) R0 hR0_deg hR0_rev hR0_real
          fun θ ↦ by simpa only [← hphase θ] using hpos θ
        exact ⟨p0, hp0_deg.trans (Nat.le_succ k), hp0_real, fun θ ↦ by rw [hphase θ, hp0 θ]⟩
      · by_cases hzim : z.im = 0
        · let F : ℂ[X] := X - C z
          obtain ⟨hF_ne, hF_deg, hQ_deg, R1, hRR1⟩ :=
            fejerRiesz_linear_factor hdeg hrev hpos hz0 hz_eval
          have hF_real : F.map (starRingEnd ℂ) = F := by
            have hz_conj : starRingEnd ℂ z = z := Complex.ext rfl (by simp [hzim])
            simp [F, hz_conj]
          have hQ_ne : F * F.conjReverse 1 ≠ 0 := fun h ↦ hR0 (by rw [hRR1, h, zero_mul])
          have hQ_real : (F * F.conjReverse 1).map (starRingEnd ℂ) = F * F.conjReverse 1 := by
            rw [Polynomial.map_mul, hF_real, map_star_conjReverse 1 F hF_real]
          have hR1_real : R1.map (starRingEnd ℂ) = R1 :=
            real_coeff_of_mul_map_star hQ_ne hQ_real hRreal hRR1
          obtain ⟨hR1_deg, hR1_rev, hR1_pos⟩ :=
            fejerRiesz_inductive_prep_gen (k := k + 1) (m := 1) (by omega) hR0 hdeg hrev hF_deg
              hF_ne hQ_deg hRR1 hpos
          simp only [Nat.add_sub_cancel] at hR1_deg hR1_rev hR1_pos
          obtain ⟨p1, hp1_deg, hp1_real, hp1⟩ :=
            ih k (by omega) R1 hR1_deg hR1_rev hR1_real hR1_pos
          refine ⟨F * p1, natDegree_mul_le.trans (by
            have hFd : F.natDegree ≤ 1 := natDegree_X_sub_C_le z
            omega), by rw [Polynomial.map_mul, hF_real, hp1_real], fun θ ↦ ?_⟩
          have hfac : Complex.exp (-((k + 1 : ℕ) : ℂ) * θ * Complex.I) *
              R.eval (Complex.exp (θ * Complex.I)) =
              ((‖F.eval (Complex.exp (θ * Complex.I))‖ ^ 2 : ℝ) : ℂ) *
                (Complex.exp (-(k : ℂ) * θ * Complex.I) *
                  R1.eval (Complex.exp (θ * Complex.I))) := by
            rw [hRR1, eval_mul, ← exp_phase_mul_eval_mul_conjReverse hF_deg θ]
            have hexp_split : Complex.exp (-((k + 1 : ℕ) : ℂ) * θ * Complex.I) =
                Complex.exp (-(1 : ℂ) * θ * Complex.I) *
                  Complex.exp (-(k : ℂ) * θ * Complex.I) := by
              rw [← Complex.exp_add]; congr 1; push_cast; ring
            rw [hexp_split, Nat.cast_one]
            ring
          rw [hfac, Complex.re_ofReal_mul, hp1 θ, ← mul_pow, ← norm_mul, ← eval_mul]
        · let zbar : ℂ := starRingEnd ℂ z
          have hzbar_ne : zbar ≠ 0 := mt (map_eq_zero (starRingEnd ℂ)).mp hz0
          have hz_ne_zbar : z ≠ zbar := fun h ↦ by
            have him := congrArg Complex.im h
            simp only [zbar, Complex.conj_im] at him
            exact hzim (by linarith)
          have hzbar_eval : R.eval zbar = 0 := by
            have hconj : (R.map (starRingEnd ℂ)).eval zbar = starRingEnd ℂ (R.eval z) := by
              rw [eval_map, eval₂_hom]
            rw [hRreal, hz_eval, map_zero] at hconj
            exact hconj
          let F : ℂ[X] := (X - C z) * (X - C zbar)
          have hF_ne : F ≠ 0 := mul_ne_zero (X_sub_C_ne_zero z) (X_sub_C_ne_zero zbar)
          have hF_deg : ∀ j > 2, F.coeff j = 0 := fun j hj ↦ by
            have hnd : F.natDegree ≤ 2 := natDegree_mul_le.trans <| by
              have h1 := natDegree_X_sub_C_le z
              have h2 := natDegree_X_sub_C_le zbar
              omega
            exact coeff_eq_zero_of_natDegree_lt (hnd.trans_lt hj)
          have hF_real : F.map (starRingEnd ℂ) = F := by
            simp only [F, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X,
              Polynomial.map_C]
            have hzz : starRingEnd ℂ zbar = z := Complex.conj_conj z
            rw [hzz, mul_comm]
          have hF_rev_eq : F.conjReverse 2 = (1 - C zbar * X) * (1 - C z * X) := by
            have h1_deg : ∀ j > 1, (X - C z).coeff j = 0 := fun j hj ↦
              coeff_eq_zero_of_natDegree_lt ((natDegree_X_sub_C_le z).trans_lt hj)
            have h2_deg : ∀ j > 1, (X - C zbar).coeff j = 0 := fun j hj ↦
              coeff_eq_zero_of_natDegree_lt ((natDegree_X_sub_C_le zbar).trans_lt hj)
            have hrev1 : (X - C z).conjReverse 1 = 1 - C zbar * X := by
              have hX : (X : ℂ[X]).conjReverse 1 = 1 := by
                simpa using conjReverse_X_pow (n := 1) (k := 1) le_rfl
              rw [conjReverse_sub, hX, conjReverse_C, ← C_mul_X_eq_monomial]
            have hrev2 : (X - C zbar).conjReverse 1 = 1 - C z * X := by
              have hX : (X : ℂ[X]).conjReverse 1 = 1 := by
                simpa using conjReverse_X_pow (n := 1) (k := 1) le_rfl
              rw [conjReverse_sub, hX, conjReverse_C, Complex.conj_conj, ← C_mul_X_eq_monomial]
            dsimp only [F]
            rw [show (2 : ℕ) = 1 + 1 by rfl, conjReverse_mul h1_deg h2_deg, hrev1, hrev2]
          have hF_nd : F.natDegree = 2 := by
            dsimp only [F]
            rw [natDegree_mul (X_sub_C_ne_zero z) (X_sub_C_ne_zero zbar),
              natDegree_X_sub_C, natDegree_X_sub_C]
          have hF_rev_nd : (F.conjReverse 2).natDegree = 2 := by
            have hnd1 : (1 - C zbar * X : ℂ[X]).natDegree = 1 := by
              rw [show (1 - C zbar * X : ℂ[X]) = C (-zbar) * X + 1 by simp; ring]
              rw [natDegree_add_eq_left_of_natDegree_lt]
              · exact natDegree_C_mul_X (-zbar) (neg_ne_zero.mpr hzbar_ne)
              · rw [natDegree_C_mul_X (-zbar) (neg_ne_zero.mpr hzbar_ne)]; simp
            have hnd2 : (1 - C z * X : ℂ[X]).natDegree = 1 := by
              rw [show (1 - C z * X : ℂ[X]) = C (-z) * X + 1 by simp; ring]
              rw [natDegree_add_eq_left_of_natDegree_lt]
              · exact natDegree_C_mul_X (-z) (neg_ne_zero.mpr hz0)
              · rw [natDegree_C_mul_X (-z) (neg_ne_zero.mpr hz0)]; simp
            have hne1 : (1 - C zbar * X : ℂ[X]) ≠ 0 := fun h ↦ by
              rw [h, natDegree_zero] at hnd1; omega
            have hne2 : (1 - C z * X : ℂ[X]) ≠ 0 := fun h ↦ by
              rw [h, natDegree_zero] at hnd2; omega
            rw [hF_rev_eq, natDegree_mul hne1 hne2, hnd1, hnd2]
          have hQ_deg : (F * F.conjReverse 2).natDegree = 2 * 2 := by
            have hrev_ne : F.conjReverse 2 ≠ 0 := fun h ↦ by
              rw [h, natDegree_zero] at hF_rev_nd; omega
            rw [natDegree_mul hF_ne hrev_ne, hF_nd, hF_rev_nd]
          have hRR2_exists : ∃ R2 : ℂ[X], R = (F * F.conjReverse 2) * R2 := by
            by_cases hnorm : ‖z‖ = 1
            · have hnorm_bar : ‖zbar‖ = 1 := by simpa [zbar] using hnorm
              have hz_d0 := deriv_eq_zero_of_unitCircle_nonneg hdeg hrev hpos hnorm hz_eval
              have hzbar_d0 :=
                deriv_eq_zero_of_unitCircle_nonneg hdeg hrev hpos hnorm_bar hzbar_eval
              have hdv1 := dvd_sq_of_eval_and_deriv_eq_zero hz_eval hz_d0
              have hdv2 := dvd_sq_of_eval_and_deriv_eq_zero hzbar_eval hzbar_d0
              have hcop : IsCoprime ((X - C z) ^ 2) ((X - C zbar) ^ 2) :=
                (isCoprime_X_sub_C_of_isUnit_sub <|
                  isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hz_ne_zbar)).pow
              obtain ⟨S, hS⟩ := hcop.mul_dvd hdv1 hdv2
              have hzz : zbar * z = 1 := by
                rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm, one_pow,
                  Complex.ofReal_one]
              have hF_rev_fac : F.conjReverse 2 = F := by
                rw [hF_rev_eq]
                have h1 : 1 - C zbar * X = -C zbar * (X - C z) := by
                  rw [mul_sub, neg_mul, neg_mul, ← C_mul, hzz, C_1]; ring
                have h2 : 1 - C z * X = -C z * (X - C zbar) := by
                  rw [mul_sub, neg_mul, neg_mul, ← C_mul, mul_comm z zbar, hzz, C_1]; ring
                rw [h1, h2]
                have hczz : C zbar * C z = 1 := by rw [← C_mul, hzz, C_1]
                calc (-C zbar * (X - C z)) * (-C z * (X - C zbar))
                    = (C zbar * C z) * F := by dsimp [F]; ring
                  _ = F := by rw [hczz, one_mul]
              refine ⟨S, ?_⟩
              rw [hF_rev_fac, hS]
              dsimp only [F]; ring
            · have hz_inv : R.eval zbar⁻¹ = 0 := by
                rw [← eval_conjReverse_eq_zero_iff hdeg hz0, hrev]; exact hz_eval
              have hzbar_inv : R.eval z⁻¹ = 0 := by
                have heq : (starRingEnd ℂ zbar)⁻¹ = z⁻¹ := by simp [zbar]
                rw [← heq, ← eval_conjReverse_eq_zero_iff hdeg hzbar_ne, hrev]; exact hzbar_eval
              have hne_zw : z ≠ zbar⁻¹ := by
                intro heq
                have hmul := congrArg (zbar * ·) heq
                rw [mul_inv_cancel₀ hzbar_ne, mul_comm, Complex.mul_conj,
                  Complex.normSq_eq_norm_sq] at hmul
                have hsq : ‖z‖ ^ 2 = 1 :=
                  Complex.ofReal_injective (hmul.trans Complex.ofReal_one.symm)
                exact hnorm (by nlinarith [norm_nonneg z])
              have hne_zzinv : z ≠ z⁻¹ := by
                intro heq
                have hmul : z * z = 1 := by
                  calc z * z = z * z⁻¹ := by nth_rw 2 [heq]
                    _ = 1 := mul_inv_cancel₀ hz0
                have hsq : (z - 1) * (z + 1) = 0 := by linear_combination hmul
                rcases mul_eq_zero.mp hsq with h1 | h1
                · have : z = 1 := sub_eq_zero.mp h1; subst this; simp at hzim
                · have : z = -1 := eq_neg_of_add_eq_zero_left h1; subst this; simp at hzim
              have hne_zbar_w : zbar ≠ zbar⁻¹ := fun h ↦
                hne_zzinv (by
                  have h1 := congrArg (starRingEnd ℂ) h
                  simpa [zbar] using h1)
              have hne_zbar_zinv : zbar ≠ z⁻¹ := fun h ↦
                hne_zw (by
                  have h1 := congrArg (starRingEnd ℂ) h
                  simpa [zbar] using h1)
              have hne_w_zinv : zbar⁻¹ ≠ z⁻¹ := fun h ↦
                hz_ne_zbar (inv_inj.mp h).symm
              have hcop1 : IsCoprime (X - C z) (X - C zbar) :=
                isCoprime_X_sub_C_of_isUnit_sub <|
                  isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hz_ne_zbar)
              have hcop2 : IsCoprime F (X - C zbar⁻¹) :=
                IsCoprime.mul_left
                  (isCoprime_X_sub_C_of_isUnit_sub <|
                    isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne_zw))
                  (isCoprime_X_sub_C_of_isUnit_sub <|
                    isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne_zbar_w))
              have hcop3 : IsCoprime (F * (X - C zbar⁻¹)) (X - C z⁻¹) :=
                IsCoprime.mul_left
                  (IsCoprime.mul_left
                    (isCoprime_X_sub_C_of_isUnit_sub <|
                      isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne_zzinv))
                    (isCoprime_X_sub_C_of_isUnit_sub <|
                      isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne_zbar_zinv)))
                  (isCoprime_X_sub_C_of_isUnit_sub <|
                    isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne_w_zinv))
              have hdvd12 : F ∣ R := hcop1.mul_dvd (dvd_iff_isRoot.mpr hz_eval)
                (dvd_iff_isRoot.mpr hzbar_eval)
              have hdvd123 : F * (X - C zbar⁻¹) ∣ R :=
                hcop2.mul_dvd hdvd12 (dvd_iff_isRoot.mpr hz_inv)
              obtain ⟨S, hS⟩ := hcop3.mul_dvd hdvd123 (dvd_iff_isRoot.mpr hzbar_inv)
              have h1 : 1 - C zbar * X = -C zbar * (X - C zbar⁻¹) := by
                rw [mul_sub, neg_mul, neg_mul, ← C_mul, mul_inv_cancel₀ hzbar_ne, C_1]; ring
              have h2 : 1 - C z * X = -C z * (X - C z⁻¹) := by
                rw [mul_sub, neg_mul, neg_mul, ← C_mul, mul_inv_cancel₀ hz0, C_1]; ring
              have hzz_ne : zbar * z ≠ 0 := mul_ne_zero hzbar_ne hz0
              refine ⟨C (zbar * z)⁻¹ * S, ?_⟩
              rw [hS, hF_rev_eq, h1, h2]
              have hczz : C zbar * C z * C (zbar * z)⁻¹ = 1 := by
                rw [← C_mul, ← C_mul, mul_inv_cancel₀ hzz_ne, C_1]
              calc F * (X - C zbar⁻¹) * (X - C z⁻¹) * S
                  = F * (X - C zbar⁻¹) * (X - C z⁻¹) * S *
                      (C zbar * C z * C (zbar * z)⁻¹) := by
                    rw [hczz, mul_one]
                _ = F * ((-C zbar * (X - C zbar⁻¹)) * (-C z * (X - C z⁻¹))) *
                      (C (zbar * z)⁻¹ * S) := by ring
          obtain ⟨R2, hRR2⟩ := hRR2_exists
          have hQ_ne : F * F.conjReverse 2 ≠ 0 := fun h ↦ hR0 (by rw [hRR2, h, zero_mul])
          have hR2_ne : R2 ≠ 0 := fun h ↦ hR0 (by rw [hRR2, h, mul_zero])
          have hk_ge1 : 1 ≤ k := by
            have hnd_R : R.natDegree ≤ 2 * (k + 1) := natDegree_le_of_forall_coeff_gt_eq_zero hdeg
            have hnd_eq : R.natDegree = 4 + R2.natDegree := by
              rw [hRR2, natDegree_mul hQ_ne hR2_ne, hQ_deg]
            omega
          have hQ_real : (F * F.conjReverse 2).map (starRingEnd ℂ) = F * F.conjReverse 2 := by
            rw [Polynomial.map_mul, hF_real, map_star_conjReverse 2 F hF_real]
          have hR2_real : R2.map (starRingEnd ℂ) = R2 :=
            real_coeff_of_mul_map_star hQ_ne hQ_real hRreal hRR2
          obtain ⟨hR2_deg, hR2_rev, hR2_pos⟩ :=
            fejerRiesz_inductive_prep_gen (k := k + 1) (m := 2) (by omega) hR0 hdeg hrev hF_deg
              hF_ne hQ_deg hRR2 hpos
          obtain ⟨p2, hp2_deg, hp2_real, hp2⟩ :=
            ih (k + 1 - 2) (by omega) R2 hR2_deg hR2_rev hR2_real hR2_pos
          refine ⟨F * p2, natDegree_mul_le.trans (by
            have hFd : F.natDegree = 2 := hF_nd
            omega), by rw [Polynomial.map_mul, hF_real, hp2_real], fun θ ↦ ?_⟩
          have hfac : Complex.exp (-((k + 1 : ℕ) : ℂ) * θ * Complex.I) *
              R.eval (Complex.exp (θ * Complex.I)) =
              ((‖F.eval (Complex.exp (θ * Complex.I))‖ ^ 2 : ℝ) : ℂ) *
                (Complex.exp (-((k + 1 - 2 : ℕ) : ℂ) * θ * Complex.I) *
                  R2.eval (Complex.exp (θ * Complex.I))) := by
            rw [hRR2, eval_mul, ← exp_phase_mul_eval_mul_conjReverse hF_deg θ]
            have hexp_split : Complex.exp (-((k + 1 : ℕ) : ℂ) * θ * Complex.I) =
                Complex.exp (-((2 : ℕ) : ℂ) * θ * Complex.I) *
                  Complex.exp (-((k + 1 - 2 : ℕ) : ℂ) * θ * Complex.I) := by
              rw [← Complex.exp_add]
              congr 1
              have hsub : ((k + 1 - 2 : ℕ) : ℂ) = ((k + 1 : ℕ) : ℂ) - 2 := by
                rw [Nat.cast_sub (by omega)]; push_cast; ring
              rw [hsub, Nat.cast_ofNat]
              ring
            rw [hexp_split]
            ring
          rw [hfac, Complex.re_ofReal_mul, hp2 θ, ← mul_pow, ← norm_mul, ← eval_mul]

private lemma extract_realPoly_of_map_star {N : ℕ} {pC : ℂ[X]} (hp_deg : pC.natDegree ≤ N)
    (hp_real : pC.map (starRingEnd ℂ) = pC) :
    ∃ p : ℝ[X], p.natDegree ≤ N ∧ p.map (algebraMap ℝ ℂ) = pC := by
  let p : ℝ[X] := ∑ j ∈ Finset.range (N + 1), monomial j (pC.coeff j).re
  have hp_map : p.map (algebraMap ℝ ℂ) = pC := by
    ext k
    rw [coeff_map, Complex.coe_algebraMap]
    dsimp only [p]
    rw [finsetSum_coeff]
    simp_rw [coeff_monomial_apply]
    by_cases hk : k ≤ N
    · rw [Finset.sum_ite_eq (Finset.range (N + 1)) k,
        ite_eq_left (Finset.mem_range.mpr (by omega))]
      have hconj := congrArg (fun f : ℂ[X] ↦ f.coeff k) hp_real
      rw [coeff_map] at hconj
      have him : (pC.coeff k).im = 0 := by
        have hi := congrArg Complex.im hconj
        rw [Complex.conj_im] at hi
        linarith
      exact Complex.ext rfl him.symm
    · have hk_gt : N < k := by omega
      have h0 : pC.coeff k = 0 := coeff_eq_zero_of_natDegree_lt (hp_deg.trans_lt hk_gt)
      rw [Finset.sum_eq_zero (fun j hj ↦ ite_eq_right (by rw [Finset.mem_range] at hj; omega)), h0,
        Complex.ofReal_zero]
  refine ⟨p, ?_, hp_map⟩
  refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
  have h1 := congrArg (fun f : ℂ[X] ↦ f.coeff k) hp_map
  rw [coeff_map, Complex.coe_algebraMap,
    coeff_eq_zero_of_natDegree_lt (hp_deg.trans_lt hk)] at h1
  exact Complex.ofReal_eq_zero.mp h1

/-- **Real-coefficient Fejér–Riesz spectral factorization:** if $R \in \mathbb{R}[X]$ has
coefficients vanishing above $2N$, satisfies $R_{2N - j} = R_j$ for $j \le 2N$, and obeys
$\mathrm{Re}\bigl(e^{-i N \theta} R(e^{i\theta})\bigr) \ge 0$ for all $\theta \in \mathbb{R}$, then
there exists a real polynomial $p \in \mathbb{R}[X]$ with $\deg p \le N$ such that
$\mathrm{Re}\bigl(e^{-i N \theta} R(e^{i\theta})\bigr) = |p(e^{i\theta})|^2$ for all
$\theta \in \mathbb{R}$. -/
theorem exists_real_complex_fejerRiesz_factorization (N : ℕ) (R : ℝ[X])
    (hdeg : ∀ j > 2 * N, R.coeff j = 0)
    (hrev : ∀ j ≤ 2 * N, R.coeff (2 * N - j) = R.coeff j)
    (hnonneg : ∀ θ : ℝ, 0 ≤
      (Complex.exp (-(N : ℂ) * θ * Complex.I) *
        (R.map (algebraMap ℝ ℂ)).eval (Complex.exp (θ * Complex.I))).re) :
    ∃ p : ℝ[X], p.natDegree ≤ N ∧ ∀ θ : ℝ,
      (Complex.exp (-(N : ℂ) * θ * Complex.I) *
        (R.map (algebraMap ℝ ℂ)).eval (Complex.exp (θ * Complex.I))).re =
        ‖(p.map (algebraMap ℝ ℂ)).eval (Complex.exp (θ * Complex.I))‖ ^ 2 := by
  let RC : ℂ[X] := R.map (algebraMap ℝ ℂ)
  have hRC_deg : ∀ j > 2 * N, RC.coeff j = 0 := fun j hj ↦ by
    simp [RC, coeff_map, hdeg j hj]
  have hRC_rev : RC.conjReverse (2 * N) = RC := by
    ext j
    rw [coeff_conjReverse]
    split_ifs with hj
    · simp only [RC, coeff_map, Complex.coe_algebraMap, Complex.conj_ofReal, hrev j hj]
    · exact (hRC_deg j (by omega)).symm
  have hRC_real : RC.map (starRingEnd ℂ) = RC := by
    ext j
    simp [RC]
  obtain ⟨pC, hpC_deg, hpC_real, hpC⟩ :=
    exists_real_complex_fejerRiesz_aux N RC hRC_deg hRC_rev hRC_real hnonneg
  obtain ⟨p, hp_deg, hp_map⟩ := extract_realPoly_of_map_star hpC_deg hpC_real
  exact ⟨p, hp_deg, fun θ ↦ by rw [hp_map]; exact hpC θ⟩

end ComplexFejerRiesz

/-! ### Trigonometric Polynomials, Fourier Orthogonality, and Toeplitz Factorization -/

section TrigFejerRiesz

/-- Unit-circle trigonometric polynomial of degree at most `N`:
$T(t) = \sum_{n = -N}^{N} c_n e^{i n t}$. -/
def unitCircleTrigSum (N : ℕ) (c : ℤ → ℂ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc (-(N : ℤ)) N, c n * Complex.exp ((n : ℂ) * t * Complex.I)

/-- Unfolding equation for `Polynomial.unitCircleTrigSum`. -/
theorem unitCircleTrigSum_def (N : ℕ) (c : ℤ → ℂ) :
    unitCircleTrigSum N c = fun t : ℝ ↦
      ∑ n ∈ Finset.Icc (-(N : ℤ)) N, c n * Complex.exp ((n : ℂ) * t * Complex.I) :=
  rfl

/-- Pointwise evaluation formula for `Polynomial.unitCircleTrigSum`. -/
@[simp, grind =] theorem unitCircleTrigSum_apply (N : ℕ) (c : ℤ → ℂ) (t : ℝ) :
    unitCircleTrigSum N c t =
      ∑ n ∈ Finset.Icc (-(N : ℤ)) N, c n * Complex.exp ((n : ℂ) * t * Complex.I) :=
  rfl

/-- Continuity of `Polynomial.unitCircleTrigSum N c`. -/
@[fun_prop] theorem continuous_unitCircleTrigSum (N : ℕ) (c : ℤ → ℂ) :
    Continuous (unitCircleTrigSum N c) := by
  simp only [unitCircleTrigSum_def]
  fun_prop

private lemma integral_exp_int_mul_I (k : ℤ) :
    ∫ t in (0 : ℝ)..2 * Real.pi, Complex.exp ((k : ℂ) * t * Complex.I) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hk
  · subst hk
    simp
  · have hc : (k : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero
    have heq : (fun t : ℝ ↦ Complex.exp ((k : ℂ) * t * Complex.I)) =
        fun t : ℝ ↦ Complex.exp (((k : ℂ) * Complex.I) * t) := by
      ext t
      congr 1
      ring
    rw [heq, integral_exp_mul_complex hc]
    have h2pi : Complex.exp ((k : ℂ) * Complex.I * (2 * (Real.pi : ℂ))) = 1 := by
      rw [show (k : ℂ) * Complex.I * (2 * (Real.pi : ℂ)) =
        k * (2 * Real.pi * Complex.I) by ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    simp [h2pi]

/-- Fourier orthogonality on `[0, 2 * Real.pi]` for `Polynomial.unitCircleTrigSum`: integrating
`unitCircleTrigSum N c t * Complex.exp (-(m : ℂ) * t * Complex.I)` over `[0, 2 * π]` yields
`(2 * π : ℂ) * c m` when `-N ≤ m ≤ N` and `0` otherwise. -/
theorem integral_unitCircleTrigSum_mul_exp (N : ℕ) (c : ℤ → ℂ) (m : ℤ) :
    ∫ t in (0 : ℝ)..2 * Real.pi,
        unitCircleTrigSum N c t * Complex.exp (-(m : ℂ) * t * Complex.I) =
      if m ∈ Finset.Icc (-(N : ℤ)) N then (2 * Real.pi : ℂ) * c m else 0 := by
  simp only [unitCircleTrigSum_apply, Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum (f := fun n (t : ℝ) ↦
      c n * Complex.exp ((n : ℂ) * t * Complex.I) * Complex.exp (-(m : ℂ) * t * Complex.I))
    fun n _ ↦ ((continuous_const.mul (by fun_prop)).mul (by fun_prop)).intervalIntegrable _ _]
  have hterm (n : ℤ) :
      ∫ t in (0 : ℝ)..2 * Real.pi,
          c n * Complex.exp ((n : ℂ) * t * Complex.I) * Complex.exp (-(m : ℂ) * t * Complex.I) =
        if n = m then (2 * Real.pi : ℂ) * c m else 0 := by
    have heq : (fun t : ℝ ↦
        c n * Complex.exp ((n : ℂ) * t * Complex.I) * Complex.exp (-(m : ℂ) * t * Complex.I)) =
        fun t : ℝ ↦ c n * Complex.exp (((n - m : ℤ) : ℂ) * t * Complex.I) := by
      ext t
      rw [mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [heq, intervalIntegral.integral_const_mul, integral_exp_int_mul_I (n - m)]
    by_cases hnm : n = m
    · subst hnm
      simp [mul_comm]
    · have hsub : n - m ≠ 0 := sub_ne_zero.mpr hnm
      simp [hnm, hsub]
  simp_rw [hterm]
  by_cases hm : m ∈ Finset.Icc (-(N : ℤ)) N
  · rw [ite_eq_left hm, Finset.sum_ite_eq' (Finset.Icc (-(N : ℤ)) N) m, ite_eq_left hm]
  · rw [ite_eq_right hm]
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    by_cases hnm : n = m
    · exact absurd (hnm ▸ hn) hm
    · simp [hnm]

/-- A unit-circle trigonometric sum `unitCircleTrigSum N c t` is real-valued for all `t : ℝ` if
and only if its Fourier coefficients satisfy Hermitian symmetry
`c (-n) = starRingEnd ℂ (c n)` on `[-N, N]`. -/
theorem unitCircleTrigSum_im_eq_zero_iff (N : ℕ) (c : ℤ → ℂ) :
    (∀ t : ℝ, (unitCircleTrigSum N c t).im = 0) ↔
      ∀ n ∈ Finset.Icc (-(N : ℤ)) N, c (-n) = starRingEnd ℂ (c n) := by
  let c' : ℤ → ℂ := fun m ↦ starRingEnd ℂ (c (-m))
  have hstar (t : ℝ) : starRingEnd ℂ (unitCircleTrigSum N c t) = unitCircleTrigSum N c' t := by
    simp only [unitCircleTrigSum_apply, map_sum, map_mul]
    refine Finset.sum_bij (fun n _ ↦ -n) ?_ ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_Icc] at hn ⊢
      omega
    · intro a _ b _ hab
      exact neg_inj.mp hab
    · intro m hm
      refine ⟨-m, ?_, neg_neg m⟩
      simp only [Finset.mem_Icc] at hm ⊢
      omega
    · intro n _
      dsimp only [c']
      rw [neg_neg, ← Complex.exp_conj]
      congr 2
      simp [mul_comm]
  constructor
  · intro him n hn
    have heq : unitCircleTrigSum N c' = unitCircleTrigSum N c := by
      ext t
      rw [← hstar t]
      exact Complex.ext rfl (by rw [Complex.conj_im, him t, neg_zero])
    have hint := congrArg (fun f : ℝ → ℂ ↦
      ∫ t in (0 : ℝ)..2 * Real.pi, f t * Complex.exp (-(n : ℂ) * t * Complex.I)) heq
    simp only [integral_unitCircleTrigSum_mul_exp, ite_eq_left hn] at hint
    have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by
      exact_mod_cast (mul_ne_zero two_ne_zero Real.pi_ne_zero)
    have hcn : c' n = c n := mul_left_cancel₀ h2pi hint
    have hconj := congrArg (starRingEnd ℂ) hcn
    simpa [c'] using hconj
  · intro hsymm t
    have heq : unitCircleTrigSum N c' t = unitCircleTrigSum N c t := by
      simp only [unitCircleTrigSum_apply]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      dsimp only [c']
      rw [hsymm n hn, Complex.conj_conj]
    have hst : starRingEnd ℂ (unitCircleTrigSum N c t) = unitCircleTrigSum N c t := by
      rw [hstar t, heq]
    have him := congrArg Complex.im hst
    rw [Complex.conj_im] at him
    linarith

private lemma coeff_mul_conjReverse_add {N : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ N) {n : ℕ}
    (hn : n ≤ N) :
    (p * p.conjReverse N).coeff (N + n) =
      ∑ j ∈ Finset.range (N - n + 1), p.coeff (j + n) * starRingEnd ℂ (p.coeff j) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hsub : Finset.Ico n (N + 1) ⊆ Finset.range (N + n + 1) := fun i hi ↦ by
    rw [Finset.mem_Ico] at hi
    exact Finset.mem_range.mpr (by omega)
  rw [← Finset.sum_subset hsub fun i hi hni ↦ ?_]
  · symm
    refine Finset.sum_bij (fun j _ ↦ j + n) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_range] at hj
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · intro a _ b _ hab
      omega
    · intro i hi
      rw [Finset.mem_Ico] at hi
      exact ⟨i - n, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j hj
      rw [Finset.mem_range] at hj
      rw [coeff_conjReverse, ite_eq_left (by omega), show N - (N + n - (j + n)) = j by omega]
  · rw [Finset.mem_range] at hi
    rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hni
    rcases hni with hlt | hgt
    · rw [coeff_conjReverse_eq_zero_of_gt (by omega), mul_zero]
    · rw [coeff_eq_zero_of_natDegree_lt (hp.trans_lt (by omega)), zero_mul]

private lemma coeff_mul_conjReverse_sub {N : ℕ} (p : ℂ[X]) {n : ℕ} (hn : n ≤ N) :
    (p * p.conjReverse N).coeff (N - n) =
      ∑ j ∈ Finset.range (N - n + 1), p.coeff j * starRingEnd ℂ (p.coeff (j + n)) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  rw [coeff_conjReverse, ite_eq_left (by omega), show N - (N - n - j) = j + n by omega]

/-- **Trigonometric Fejér–Riesz spectral factorization:** if a degree-$\le N$ unit-circle
trigonometric polynomial $T(t) = \sum_{n = -N}^{N} c_n e^{i n t}$ is real-valued and nonnegative
for all $t \in \mathbb{R}$, then there exists $p \in \mathbb{C}[X]$ with $\deg p \le N$ such that
$T(t) = |p(e^{it})|^2$ for all $t \in \mathbb{R}$ and $c_n$ is given by the Toeplitz
autocorrelation sum of the coefficients of $p$ for every $-N \le n \le N$. -/
theorem exists_trig_fejerRiesz_factorization {N : ℕ} {c : ℤ → ℂ}
    (him : ∀ t : ℝ, (unitCircleTrigSum N c t).im = 0)
    (hnonneg : ∀ t : ℝ, 0 ≤ (unitCircleTrigSum N c t).re) :
    ∃ p : ℂ[X], p.natDegree ≤ N ∧
      (∀ t : ℝ, (unitCircleTrigSum N c t).re = ‖p.eval (Complex.exp (t * Complex.I))‖ ^ 2) ∧
      (∀ n : ℕ, n ≤ N →
        c (n : ℤ) = ∑ j ∈ Finset.range (N - n + 1),
          p.coeff (j + n) * starRingEnd ℂ (p.coeff j)) ∧
      (∀ n : ℕ, n ≤ N →
        c (-(n : ℤ)) = ∑ j ∈ Finset.range (N - n + 1),
          p.coeff j * starRingEnd ℂ (p.coeff (j + n))) := by
  let R : ℂ[X] := ∑ k ∈ Finset.range (2 * N + 1), monomial k (c ((k : ℤ) - N))
  have hR_deg : ∀ j > 2 * N, R.coeff j = 0 := fun j hj ↦ by
    dsimp only [R]
    rw [finsetSum_coeff]
    exact Finset.sum_eq_zero fun k hk ↦ by
      rw [Finset.mem_range] at hk
      rw [coeff_monomial, Finsupp.single_apply, ite_eq_right (by omega)]
  have hR_coeff (k : ℕ) (hk : k ≤ 2 * N) : R.coeff k = c ((k : ℤ) - N) := by
    dsimp only [R]
    rw [finsetSum_coeff]
    simp_rw [coeff_monomial, Finsupp.single_apply]
    rw [Finset.sum_ite_eq (Finset.range (2 * N + 1)) k,
      ite_eq_left (Finset.mem_range.mpr (by omega))]
  have hsymm := (unitCircleTrigSum_im_eq_zero_iff N c).mp him
  have hR_rev : R.conjReverse (2 * N) = R := by
    ext j
    rw [coeff_conjReverse]
    split_ifs with hj
    · rw [hR_coeff (2 * N - j) (by omega), hR_coeff j hj]
      have hmem : (j : ℤ) - N ∈ Finset.Icc (-(N : ℤ)) N := Finset.mem_Icc.mpr (by omega)
      have hneg : (((2 * N - j : ℕ) : ℤ) - N) = -((j : ℤ) - N) := by omega
      rw [hneg, hsymm _ hmem, Complex.conj_conj]
    · exact (hR_deg j (by omega)).symm
  have hR_eval (t : ℝ) :
      Complex.exp (-(N : ℂ) * t * Complex.I) * R.eval (Complex.exp (t * Complex.I)) =
        unitCircleTrigSum N c t := by
    dsimp only [R, unitCircleTrigSum]
    rw [eval_finsetSum, Finset.mul_sum]
    refine Finset.sum_bij (fun k _ ↦ (k : ℤ) - N) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_range] at hk
      exact Finset.mem_Icc.mpr (by omega)
    · intro a _ b _ hab
      omega
    · intro n hn
      rw [Finset.mem_Icc] at hn
      refine ⟨(n + N).toNat, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k _
      rw [eval_monomial]
      have hpow : Complex.exp (-(N : ℂ) * t * Complex.I) *
          (c ((k : ℤ) - N) * Complex.exp (t * Complex.I) ^ k) =
          c ((k : ℤ) - N) * Complex.exp ((((k : ℤ) - N : ℤ) : ℂ) * t * Complex.I) := by
        rw [← Complex.exp_natCast_mul]
        have hexp : Complex.exp (-(N : ℂ) * t * Complex.I) *
            Complex.exp ((k : ℂ) * (t * Complex.I)) =
            Complex.exp ((((k : ℤ) - N : ℤ) : ℂ) * t * Complex.I) := by
          rw [← Complex.exp_add]
          congr 1
          push_cast
          ring
        calc Complex.exp (-(N : ℂ) * t * Complex.I) *
              (c ((k : ℤ) - N) * Complex.exp ((k : ℂ) * (t * Complex.I)))
            = c ((k : ℤ) - N) * (Complex.exp (-(N : ℂ) * t * Complex.I) *
                Complex.exp ((k : ℂ) * (t * Complex.I))) := by ring
          _ = c ((k : ℤ) - N) * Complex.exp ((((k : ℤ) - N : ℤ) : ℂ) * t * Complex.I) := by
              rw [hexp]
      exact hpow
  have hR_nonneg : ∀ t : ℝ, 0 ≤
      (Complex.exp (-(N : ℂ) * t * Complex.I) * R.eval (Complex.exp (t * Complex.I))).re :=
    fun t ↦ by rw [hR_eval t]; exact hnonneg t
  obtain ⟨p, hp_deg, hp⟩ := exists_complex_fejerRiesz_factorization N R hR_deg hR_rev hR_nonneg
  have hp_re (t : ℝ) :
      (unitCircleTrigSum N c t).re = ‖p.eval (Complex.exp (t * Complex.I))‖ ^ 2 := by
    rw [← hR_eval t]
    exact hp t
  have hp_coeff_deg : ∀ j > N, p.coeff j = 0 := fun j hj ↦
    coeff_eq_zero_of_natDegree_lt (hp_deg.trans_lt hj)
  have hpoly : R = p * p.conjReverse N := by
    refine eq_of_infinite_eval_eq R (p * p.conjReverse N) (infinite_range_exp_I.mono ?_)
    rintro _ ⟨t, rfl⟩
    rw [Set.mem_ofPred_eq]
    have hlhs : Complex.exp (-(N : ℂ) * t * Complex.I) * R.eval (Complex.exp (t * Complex.I)) =
        ((‖p.eval (Complex.exp (t * Complex.I))‖ ^ 2 : ℝ) : ℂ) := by
      rw [hR_eval t]
      exact Complex.ext (hp_re t) (by rw [him t, Complex.ofReal_im])
    have hrhs := exp_phase_mul_eval_mul_conjReverse hp_coeff_deg t
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) (hlhs.trans hrhs.symm)
  refine ⟨p, hp_deg, hp_re, fun n hn ↦ ?_, fun n hn ↦ ?_⟩
  · have h1 := hR_coeff (N + n) (by omega)
    rw [show ((N + n : ℕ) : ℤ) - N = (n : ℤ) by omega, hpoly] at h1
    exact h1.symm.trans (coeff_mul_conjReverse_add hp_deg hn)
  · have h1 := hR_coeff (N - n) (by omega)
    rw [show ((N - n : ℕ) : ℤ) - N = -(n : ℤ) by omega, hpoly] at h1
    exact h1.symm.trans (coeff_mul_conjReverse_sub p hn)

/-- **Real-coefficient trigonometric Fejér–Riesz spectral factorization:** if a degree-$\le N$
symmetric real-coefficient trigonometric polynomial $T(t) = \sum_{n = -N}^N c_n e^{i n t}$
($c_{-n} = c_n \in \mathbb{R}$) is nonnegative for all $t \in \mathbb{R}$, then there exists a real
polynomial $p \in \mathbb{R}[X]$ with $\deg p \le N$ such that $T(t) = |p(e^{it})|^2$ for all
$t \in \mathbb{R}$ and $c_n = \sum_{j = 0}^{N - n} p_{j + n} p_j$ for $0 \le n \le N$. -/
theorem exists_real_trig_fejerRiesz_factorization {N : ℕ} {c : ℤ → ℝ}
    (hsymm : ∀ n ∈ Finset.Icc (-(N : ℤ)) N, c (-n) = c n)
    (hnonneg : ∀ t : ℝ, 0 ≤ (unitCircleTrigSum N (fun n ↦ (c n : ℂ)) t).re) :
    ∃ p : ℝ[X], p.natDegree ≤ N ∧
      (∀ t : ℝ, (unitCircleTrigSum N (fun n ↦ (c n : ℂ)) t).re =
        ‖(p.map (algebraMap ℝ ℂ)).eval (Complex.exp (t * Complex.I))‖ ^ 2) ∧
      (∀ n : ℕ, n ≤ N →
        c (n : ℤ) = ∑ j ∈ Finset.range (N - n + 1), p.coeff (j + n) * p.coeff j) := by
  let R : ℝ[X] := ∑ k ∈ Finset.range (2 * N + 1), monomial k (c ((k : ℤ) - N))
  have hR_deg : ∀ j > 2 * N, R.coeff j = 0 := fun j hj ↦ by
    dsimp only [R]
    rw [finsetSum_coeff]
    exact Finset.sum_eq_zero fun k hk ↦ by
      rw [Finset.mem_range] at hk
      rw [coeff_monomial, Finsupp.single_apply, ite_eq_right (by omega)]
  have hR_coeff (k : ℕ) (hk : k ≤ 2 * N) : R.coeff k = c ((k : ℤ) - N) := by
    dsimp only [R]
    rw [finsetSum_coeff]
    simp_rw [coeff_monomial, Finsupp.single_apply]
    rw [Finset.sum_ite_eq (Finset.range (2 * N + 1)) k,
      ite_eq_left (Finset.mem_range.mpr (by omega))]
  have hR_rev : ∀ j ≤ 2 * N, R.coeff (2 * N - j) = R.coeff j := fun j hj ↦ by
    rw [hR_coeff (2 * N - j) (by omega), hR_coeff j hj]
    have hmem : (j : ℤ) - N ∈ Finset.Icc (-(N : ℤ)) N := Finset.mem_Icc.mpr (by omega)
    rw [show (((2 * N - j : ℕ) : ℤ) - N) = -((j : ℤ) - N) by omega, hsymm _ hmem]
  have him : ∀ t : ℝ, (unitCircleTrigSum N (fun n ↦ (c n : ℂ)) t).im = 0 := by
    rw [unitCircleTrigSum_im_eq_zero_iff]
    intro n hn
    simp [hsymm n hn]
  have hR_eval (t : ℝ) :
      Complex.exp (-(N : ℂ) * t * Complex.I) *
          (R.map (algebraMap ℝ ℂ)).eval (Complex.exp (t * Complex.I)) =
        unitCircleTrigSum N (fun n ↦ (c n : ℂ)) t := by
    dsimp only [R, unitCircleTrigSum]
    rw [Polynomial.map_sum, eval_finsetSum, Finset.mul_sum]
    refine Finset.sum_bij (fun k _ ↦ (k : ℤ) - N) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_range] at hk; exact Finset.mem_Icc.mpr (by omega)
    · intro a _ b _ hab; omega
    · intro n hn; rw [Finset.mem_Icc] at hn
      refine ⟨(n + N).toNat, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k _
      rw [map_monomial, eval_monomial, Complex.coe_algebraMap, ← Complex.exp_natCast_mul]
      have hexp : Complex.exp (-(N : ℂ) * t * Complex.I) *
          Complex.exp ((k : ℂ) * (t * Complex.I)) =
          Complex.exp ((((k : ℤ) - N : ℤ) : ℂ) * t * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      calc Complex.exp (-(N : ℂ) * t * Complex.I) *
            (((c ((k : ℤ) - N) : ℝ) : ℂ) * Complex.exp ((k : ℂ) * (t * Complex.I)))
          = ((c ((k : ℤ) - N) : ℝ) : ℂ) * (Complex.exp (-(N : ℂ) * t * Complex.I) *
              Complex.exp ((k : ℂ) * (t * Complex.I))) := by ring
        _ = ((c ((k : ℤ) - N) : ℝ) : ℂ) *
              Complex.exp ((((k : ℤ) - N : ℤ) : ℂ) * t * Complex.I) := by rw [hexp]
  have hR_nonneg : ∀ t : ℝ, 0 ≤
      (Complex.exp (-(N : ℂ) * t * Complex.I) *
        (R.map (algebraMap ℝ ℂ)).eval (Complex.exp (t * Complex.I))).re :=
    fun t ↦ by rw [hR_eval t]; exact hnonneg t
  obtain ⟨p, hp_deg, hp⟩ := exists_real_complex_fejerRiesz_factorization N R hR_deg hR_rev hR_nonneg
  let pC : ℂ[X] := p.map (algebraMap ℝ ℂ)
  have hpC_deg : pC.natDegree ≤ N := natDegree_map_le.trans hp_deg
  have hpC_coeff_deg : ∀ j > N, pC.coeff j = 0 := fun j hj ↦
    coeff_eq_zero_of_natDegree_lt (hpC_deg.trans_lt hj)
  have hp_re (t : ℝ) : (unitCircleTrigSum N (fun n ↦ (c n : ℂ)) t).re =
      ‖pC.eval (Complex.exp (t * Complex.I))‖ ^ 2 := by
    rw [← hR_eval t]; exact hp t
  have hpoly : R.map (algebraMap ℝ ℂ) = pC * pC.conjReverse N := by
    refine eq_of_infinite_eval_eq (R.map (algebraMap ℝ ℂ)) (pC * pC.conjReverse N)
      (infinite_range_exp_I.mono ?_)
    rintro _ ⟨t, rfl⟩
    rw [Set.mem_ofPred_eq]
    have hlhs : Complex.exp (-(N : ℂ) * t * Complex.I) *
        (R.map (algebraMap ℝ ℂ)).eval (Complex.exp (t * Complex.I)) =
        ((‖pC.eval (Complex.exp (t * Complex.I))‖ ^ 2 : ℝ) : ℂ) := by
      rw [hR_eval t]; exact Complex.ext (hp_re t) (by rw [him t, Complex.ofReal_im])
    have hrhs := exp_phase_mul_eval_mul_conjReverse hpC_coeff_deg t
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) (hlhs.trans hrhs.symm)
  refine ⟨p, hp_deg, hp_re, fun n hn ↦ ?_⟩
  have h1 := congrArg (algebraMap ℝ ℂ) (hR_coeff (N + n) (by omega))
  rw [show ((N + n : ℕ) : ℤ) - N = (n : ℤ) by omega, ← coeff_map, hpoly,
    coeff_mul_conjReverse_add hpC_deg hn] at h1
  have h1' : ((c (n : ℤ) : ℝ) : ℂ) =
      (((∑ j ∈ Finset.range (N - n + 1), p.coeff (j + n) * p.coeff j : ℝ) : ℝ) : ℂ) := by
    simpa [pC, coeff_map] using h1.symm
  exact Complex.ofReal_injective h1'

end TrigFejerRiesz

/-! ### Concrete Positive and Negative Spectral Factorization Witnesses -/

section Witnesses

/-- Positive witness for `Polynomial.exists_trig_fejerRiesz_factorization`: the nonnegative
trigonometric polynomial $1 + \cos t = \frac{1}{2} e^{-it} + 1 + \frac{1}{2} e^{it}$ factors as
$|(1 + e^{it}) / \sqrt{2}|^2$ with spectral factor $p(X) = \frac{1}{\sqrt{2}}(1 + X)$. -/
theorem unitCircleTrigSum_one_add_cos_nonneg :
    let c : ℤ → ℂ := fun n ↦ if n = 0 then 1 else if n = 1 ∨ n = -1 then 1 / 2 else 0
    let p : ℂ[X] := C (((√2)⁻¹ : ℝ) : ℂ) * (1 + X)
    (∀ t : ℝ, unitCircleTrigSum 1 c t = ((1 + Real.cos t : ℝ) : ℂ)) ∧
      (∀ t : ℝ, (unitCircleTrigSum 1 c t).im = 0) ∧
      (∀ t : ℝ, 0 ≤ (unitCircleTrigSum 1 c t).re) ∧
      p.natDegree ≤ 1 ∧
      (∀ t : ℝ, (unitCircleTrigSum 1 c t).re =
        ‖p.eval (Complex.exp (t * Complex.I))‖ ^ 2) := by
  intro c p
  have htrig : ∀ t : ℝ, unitCircleTrigSum 1 c t = ((1 + Real.cos t : ℝ) : ℂ) := fun t ↦ by
    have hIcc : Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} := by decide
    rw [unitCircleTrigSum_apply, Nat.cast_one, hIcc]
    have hsum : ∑ n ∈ ({-1, 0, 1} : Finset ℤ), c n * Complex.exp ((n : ℂ) * t * Complex.I) =
        (1 / 2 : ℂ) * Complex.exp (-(t * Complex.I)) + 1 +
          (1 / 2 : ℂ) * Complex.exp (t * Complex.I) := by
      simp [c]
      ring
    rw [hsum]
    apply Complex.ext
    · rw [Complex.ofReal_re]
      have hneg : (-(t * Complex.I) : ℂ) = ((-t : ℝ) : ℂ) * Complex.I := by push_cast; ring
      simp only [Complex.add_re, Complex.mul_re, Complex.div_ofNat_re, Complex.one_re,
        Complex.div_ofNat_im, Complex.one_im, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, hneg, Real.cos_neg]
      ring
    · rw [Complex.ofReal_im]
      have hneg : (-(t * Complex.I) : ℂ) = ((-t : ℝ) : ℂ) * Complex.I := by push_cast; ring
      simp only [Complex.add_im, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
        Complex.one_re, Complex.one_im, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, hneg, Real.sin_neg]
      ring
  refine ⟨htrig, fun t ↦ by rw [htrig t, Complex.ofReal_im],
    fun t ↦ by rw [htrig t, Complex.ofReal_re]; linarith [Real.neg_one_le_cos t], ?_, fun t ↦ ?_⟩
  · dsimp only [p]
    compute_degree!
  · rw [htrig t, Complex.ofReal_re]
    dsimp only [p]
    rw [eval_mul, eval_C, eval_add, eval_one, eval_X, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), mul_pow, inv_pow, Real.sq_sqrt (by norm_num)]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.exp_ofReal_mul_I_re, Complex.add_im,
      Complex.one_im, Complex.exp_ofReal_mul_I_im, zero_add]
    have htrig_id := Real.cos_sq_add_sin_sq t
    linarith

/-- Negative witness showing that nonnegativity cannot be dropped from
`Polynomial.exists_trig_fejerRiesz_factorization`: $\cos t$ cannot equal $|p(e^{it})|^2$ for all
$t \in \mathbb{R}$ for any $p \in \mathbb{C}[X]$, since $\cos \pi = -1 < 0$. -/
theorem not_exists_fejerRiesz_cos :
    ¬ ∃ p : ℂ[X], ∀ t : ℝ, Real.cos t = ‖p.eval (Complex.exp (t * Complex.I))‖ ^ 2 := by
  rintro ⟨p, hp⟩
  have h := hp Real.pi
  rw [Real.cos_pi] at h
  linarith [sq_nonneg ‖p.eval (Complex.exp (Real.pi * Complex.I))‖]

end Witnesses

end Polynomial

end
