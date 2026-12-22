module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.LinearAlgebra.Complex.Module

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Real Fejér–Riesz Spectral Factorization and Positive-Real Harmonic Principle

Complex-polynomial and harmonic-analysis infrastructure for spectral
factorization on the unit circle and exterior positive-real continuation:

## Main declarations

- `Polynomial.revPoly`, `Polynomial.coeff_revPoly_le`, `Polynomial.coeff_revPoly_gt`,
  `Polynomial.natDegree_revPoly_le`, `Polynomial.revPoly_revPoly`, `Polynomial.revPoly_mul`,
  `Polynomial.revPoly_add`, `Polynomial.revPoly_smul`, `Polynomial.aeval_mul_revPoly_exp_I`,
  `Polynomial.exp_phase_symm_form`, `Polynomial.sum_diag_coeff_eq_coeff_mul_revPoly`:
  degree-$k$ reciprocal polynomial $P^{\mathrm{rev}}(z) = z^k P(z^{-1})$ and its Toeplitz
  diagonal-sum identity.
- `Polynomial.injOn_exp_Ioo`: injectivity of $\theta \mapsto e^{i\theta}$ on unit-length
  open intervals.
- `Polynomial.exists_real_fejerRiesz_factorization`: real Fejér–Riesz spectral factorization of
  $\mathrm{Re}(P(e^{i\theta})\overline{Q(e^{i\theta})}) \ge 0$ into $|\delta(e^{i\theta})|^2$.
- `Polynomial.re_div_pos_of_unitCircle_nonneg`: exterior positive-real harmonic principle on
  $\{|\zeta| > 1\}$ from non-negativity on the unit circle and positivity at $\infty$.

## References

* Fukeng Huang, Jie Shen, *On a new class of BDF and IMEX schemes for parabolic type equations*,
  arXiv:2405.00300 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Polynomial

section FejerRiesz

/-- Degree-$k$ reciprocal (reversed) polynomial $P^{\mathrm{rev}}(X) = \sum_{j=0}^k P_j X^{k-j}$,
satisfying $P^{\mathrm{rev}}(z) = z^k P(z^{-1})$ whenever $\deg P \le k$ and $z \ne 0$. -/
noncomputable def revPoly (k : ℕ) (P : ℝ[X]) : ℝ[X] :=
  ∑ j ∈ Finset.range (k + 1), C (P.coeff j) * X ^ (k - j)

/-- Coefficient of `revPoly k P` at degree `m ≤ k`: `(revPoly k P).coeff m = P.coeff (k - m)`. -/
lemma coeff_revPoly_le (k : ℕ) (P : ℝ[X]) {m : ℕ} (hm : m ≤ k) :
    (revPoly k P).coeff m = P.coeff (k - m) := by
  rw [revPoly, finsetSum_coeff]; simp only [coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_single (k - m)]
  · simp [show k - (k - m) = m by omega]
  · intro j hj hne
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp [show m ≠ k - j by omega]
  · intro hmem; exact False.elim (hmem (Finset.mem_range.mpr (by omega)))

/-- Coefficient of `revPoly k P` vanishes above degree `k`. -/
lemma coeff_revPoly_gt (k : ℕ) (P : ℝ[X]) {m : ℕ} (hm : k < m) :
    (revPoly k P).coeff m = 0 := by
  rw [revPoly, finsetSum_coeff]
  exact Finset.sum_eq_zero fun j hj ↦ by
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp [coeff_C_mul, coeff_X_pow, show m ≠ k - j by omega]

/-- Degree bound for the reciprocal polynomial: `(revPoly k P).natDegree ≤ k`. -/
lemma natDegree_revPoly_le (k : ℕ) (P : ℝ[X]) : (revPoly k P).natDegree ≤ k :=
  natDegree_le_iff_coeff_eq_zero.mpr fun _ hm ↦ coeff_revPoly_gt k P hm

/-- Double reversal involution when `P.natDegree ≤ k`. -/
lemma revPoly_revPoly {k : ℕ} {P : ℝ[X]} (hP : P.natDegree ≤ k) :
    revPoly k (revPoly k P) = P := by
  ext m; by_cases hm : m ≤ k
  · rw [coeff_revPoly_le k _ hm, coeff_revPoly_le k P (by omega), show k - (k - m) = m by omega]
  · rw [coeff_revPoly_gt k _ (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]

private lemma aeval_revPoly_ne_zero (k : ℕ) (P : ℝ[X]) (hP : P.natDegree ≤ k) {z : ℂ}
    (hz : z ≠ 0) : aeval z (revPoly k P) = z ^ k * aeval z⁻¹ P := by
  rw [revPoly, map_sum]
  have hPsum : P = ∑ j ∈ Finset.range (k + 1), C (P.coeff j) * X ^ j := by
    simpa [C_mul_X_pow_eq_monomial] using as_sum_range' P (k + 1) (Nat.lt_succ_of_le hP)
  conv_rhs => rw [hPsum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp only [map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, Complex.real_smul, mul_one,
    map_pow, aeval_X, inv_pow]
  rw [show z ^ k * ((P.coeff j : ℂ) * (z ^ j)⁻¹) = (P.coeff j : ℂ) * (z ^ k * (z ^ j)⁻¹) by ring,
    ← pow_sub₀ _ hz hjk]

private lemma aeval_coe_real (P : ℝ[X]) (s : ℝ) : ((P.eval s : ℝ) : ℂ) = aeval (s : ℂ) P := by
  simp [aeval_def, eval₂_eq_sum_range, eval_eq_sum_range]

private lemma eval_map_ofReal (P : ℝ[X]) (z : ℂ) : (P.map (algebraMap ℝ ℂ)).eval z = aeval z P := by
  rw [eval_map, ← aeval_def]

private lemma eval_revPoly_ne_zero_real (k : ℕ) (P : ℝ[X]) (hP : P.natDegree ≤ k) {x : ℝ}
    (hx : x ≠ 0) : (revPoly k P).eval x = x ^ k * P.eval x⁻¹ := Complex.ofReal_injective <| by
  have hxℂ : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  rw [aeval_coe_real, aeval_revPoly_ne_zero k P hP hxℂ, Complex.ofReal_mul, Complex.ofReal_pow,
    aeval_coe_real, Complex.ofReal_inv]

/-- Multiplicativity of reciprocal polynomials:
`revPoly (a + b) (P * Q) = revPoly a P * revPoly b Q`. -/
lemma revPoly_mul {a b : ℕ} {P Q : ℝ[X]} (hP : P.natDegree ≤ a) (hQ : Q.natDegree ≤ b) :
    revPoly (a + b) (P * Q) = revPoly a P * revPoly b Q := by
  refine Polynomial.eq_of_infinite_eval_eq _ _ ((Set.Ici_infinite (1 : ℝ)).mono fun x hx ↦ ?_)
  have hx0 : x ≠ 0 := by have : 1 ≤ x := hx; linarith
  have hPQ : (P * Q).natDegree ≤ a + b := natDegree_mul_le.trans (add_le_add hP hQ)
  simp only [Set.mem_ofPred_eq, eval_mul]
  rw [eval_revPoly_ne_zero_real (a + b) (P * Q) hPQ hx0,
    eval_revPoly_ne_zero_real a P hP hx0, eval_revPoly_ne_zero_real b Q hQ hx0, eval_mul,
    pow_add]; ring

/-- Additivity of `revPoly`. -/
lemma revPoly_add (k : ℕ) (P Q : ℝ[X]) : revPoly k (P + Q) = revPoly k P + revPoly k Q := by
  simp only [revPoly, coeff_add, map_add, add_mul, Finset.sum_add_distrib]

/-- Scalar-polynomial compatibility of `revPoly`. -/
lemma revPoly_smul (k : ℕ) (c : ℝ) (P : ℝ[X]) : revPoly k (C c * P) = C c * revPoly k P := by
  simp only [revPoly, coeff_C_mul, map_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma aeval_real_conj (P : ℝ[X]) (z : ℂ) : aeval (star z) P = star (aeval z P) := by
  simp only [Complex.star_def, aeval_def, eval₂_eq_sum_range, map_sum, map_mul, map_pow,
    Algebra.algebraMap_eq_smul_one, Complex.real_smul, mul_one, Complex.conj_ofReal]

private lemma aeval_revPoly_exp_I (k : ℕ) (P : ℝ[X]) (hP : P.natDegree ≤ k) (θ : ℝ) :
    aeval (Complex.exp (θ * Complex.I)) (revPoly k P) =
      Complex.exp ((k : ℂ) * θ * Complex.I) * star (aeval (Complex.exp (θ * Complex.I)) P) := by
  rw [aeval_revPoly_ne_zero k P hP (Complex.exp_ne_zero _)]
  have hinv : (Complex.exp (θ * Complex.I))⁻¹ = star (Complex.exp (θ * Complex.I)) := by
    rw [Complex.star_def, ← Complex.exp_conj]; simp [← Complex.exp_neg]
  rw [hinv, aeval_real_conj, ← Complex.exp_natCast_mul]; congr 2; ring

/-- Squared-modulus evaluation of `F * revPoly d F` on the unit circle. -/
lemma aeval_mul_revPoly_exp_I (d : ℕ) (F : ℝ[X]) (hF : F.natDegree ≤ d) (θ : ℝ) :
    Complex.exp (-(d : ℂ) * θ * Complex.I) *
        aeval (Complex.exp (θ * Complex.I)) (F * revPoly d F) =
      ((‖aeval (Complex.exp (θ * Complex.I)) F‖ ^ 2 : ℝ) : ℂ) := by
  rw [map_mul, aeval_revPoly_exp_I d F hF θ]
  have hphase : Complex.exp (-(d : ℂ) * θ * Complex.I) *
      Complex.exp ((d : ℂ) * θ * Complex.I) = 1 := by
    rw [← Complex.exp_add]; simp [mul_comm]
  rw [show Complex.exp (-(d : ℂ) * θ * Complex.I) *
      (aeval (Complex.exp (θ * Complex.I)) F * (Complex.exp ((d : ℂ) * θ * Complex.I) *
        star (aeval (Complex.exp (θ * Complex.I)) F))) =
      (Complex.exp (-(d : ℂ) * θ * Complex.I) * Complex.exp ((d : ℂ) * θ * Complex.I)) *
        (aeval (Complex.exp (θ * Complex.I)) F *
          star (aeval (Complex.exp (θ * Complex.I)) F)) by ring,
    hphase, one_mul, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.ofReal_pow]

/-- Unit-circle evaluation of the symmetrized palindromic polynomial
$\frac{1}{2}(P Q^{\mathrm{rev}} + Q P^{\mathrm{rev}})$. -/
lemma exp_phase_symm_form (k : ℕ) (P Q : ℝ[X]) (hP : P.natDegree ≤ k) (hQ : Q.natDegree ≤ k)
    (θ : ℝ) :
    Complex.exp (-(k : ℂ) * θ * Complex.I) *
        aeval (Complex.exp (θ * Complex.I))
          (C (1 / 2 : ℝ) * (P * revPoly k Q + Q * revPoly k P)) =
      (((aeval (Complex.exp (θ * Complex.I)) P *
        star (aeval (Complex.exp (θ * Complex.I)) Q)).re : ℝ) : ℂ) := by
  simp only [map_mul, map_add, aeval_C, Algebra.algebraMap_eq_smul_one, Complex.real_smul, mul_one]
  rw [aeval_revPoly_exp_I k Q hQ θ, aeval_revPoly_exp_I k P hP θ]
  have hphase : Complex.exp (-(k : ℂ) * θ * Complex.I) *
      Complex.exp ((k : ℂ) * θ * Complex.I) = 1 := by
    rw [← Complex.exp_add]; simp [mul_comm]
  set u := aeval (Complex.exp (θ * Complex.I)) P
  set v := aeval (Complex.exp (θ * Complex.I)) Q
  have h1 : Complex.exp (-(k : ℂ) * θ * Complex.I) *
      (((1 / 2 : ℝ) : ℂ) * (u * (Complex.exp ((k : ℂ) * θ * Complex.I) * star v) +
        v * (Complex.exp ((k : ℂ) * θ * Complex.I) * star u))) =
      (1 / 2 : ℂ) * ((u * star v) + star (u * star v)) := by
    push_cast
    calc _ = (1 / 2 : ℂ) *
          ((Complex.exp (-(k : ℂ) * θ * Complex.I) * Complex.exp ((k : ℂ) * θ * Complex.I)) *
            (u * star v + star u * v)) := by ring
      _ = (1 / 2 : ℂ) * (u * star v + star u * v) := by rw [hphase, one_mul]
      _ = (1 / 2 : ℂ) * (u * star v + star (u * star v)) := by rw [star_mul, star_star, mul_comm v]
  rw [h1]; apply Complex.ext <;> simp <;> ring

/-- Toeplitz diagonal sum of products of coefficients equals the corresponding coefficient of
`P * revPoly k Q`. -/
lemma sum_diag_coeff_eq_coeff_mul_revPoly {k : ℕ} {P Q : ℝ[X]} (hP : P.natDegree ≤ k)
    {d : ℤ} (hd1 : -(k : ℤ) ≤ d) :
    ∑ p ∈ Finset.range (k + 1), ∑ q ∈ Finset.range (k + 1),
        (if (p : ℤ) - (q : ℤ) = d then P.coeff p * Q.coeff q else 0) =
      (P * revPoly k Q).coeff (d + k).toNat := by
  let m : ℕ := (d + k).toNat
  have hm_eq : (m : ℤ) = d + k := Int.toNat_of_nonneg (by omega)
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hsplit : ∑ p ∈ Finset.range (k + 1), ∑ q ∈ Finset.range (k + 1),
      (if (p : ℤ) - (q : ℤ) = d then P.coeff p * Q.coeff q else 0) =
      ∑ p ∈ Finset.range (k + 1),
        if p ≤ m ∧ m - p ≤ k then P.coeff p * Q.coeff (k - (m - p)) else 0 := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hpk : p ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    by_cases hpm : p ≤ m ∧ m - p ≤ k
    · rw [ite_eq_left hpm, Finset.sum_eq_single (k - (m - p))]
      · rw [ite_eq_left (by omega)]
      · intro q _ hne; rw [ite_eq_right (by omega)]
      · intro hmem; exact False.elim (hmem (Finset.mem_range.mpr (by omega)))
    · rw [ite_eq_right hpm]
      exact Finset.sum_eq_zero fun q hq ↦ by
        have hqk : q ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
        rw [ite_eq_right (by omega)]
  rw [hsplit]
  have hpad1 : ∑ p ∈ Finset.range (k + 1),
      (if p ≤ m ∧ m - p ≤ k then P.coeff p * Q.coeff (k - (m - p)) else 0) =
      ∑ p ∈ Finset.range (max (k + 1) (m + 1)),
        if p ≤ m ∧ m - p ≤ k then P.coeff p * Q.coeff (k - (m - p)) else 0 := by
    refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun p _ hp2 ↦ ?_
    simp only [Finset.mem_range, not_lt] at hp2
    rw [if_ctx_congr Iff.rfl (fun _ ↦ by
      rw [coeff_eq_zero_of_natDegree_lt (hP.trans_lt hp2), zero_mul]) (fun _ ↦ rfl), ite_self]
  have hpad2 : ∑ p ∈ Finset.range (m + 1), P.coeff p * (revPoly k Q).coeff (m - p) =
      ∑ p ∈ Finset.range (max (k + 1) (m + 1)),
        if p ≤ m ∧ m - p ≤ k then P.coeff p * Q.coeff (k - (m - p)) else 0 := by
    rw [← Finset.sum_subset (Finset.range_mono (le_max_right (k + 1) (m + 1))) ?_]
    · refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hpm : p ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
      by_cases hmk : m - p ≤ k
      · rw [ite_eq_left ⟨hpm, hmk⟩, coeff_revPoly_le k Q hmk]
      · rw [ite_eq_right (by omega), coeff_revPoly_gt k Q (by omega), mul_zero]
    · intro p _ hp2; simp only [Finset.mem_range, not_lt] at hp2
      rw [ite_eq_right (by omega)]
  exact hpad1.trans hpad2.symm

/-- Injectivity of $\theta \mapsto e^{i\theta}$ on open intervals `(θ, θ + 1)`. -/
lemma injOn_exp_Ioo (θ : ℝ) :
    Set.InjOn (fun t : ℝ ↦ Complex.exp (t * Complex.I)) (Set.Ioo θ (θ + 1)) := by
  intro t₁ ht₁ t₂ ht₂ heq; dsimp only at heq
  rw [← sub_eq_zero]
  have hdiv : Complex.exp ((t₁ - t₂) * Complex.I) = 1 := by
    rw [sub_mul, Complex.exp_sub, heq, div_self (Complex.exp_ne_zero _)]
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hdiv
  have him := congr_arg Complex.im hm
  rw [← Complex.ofReal_sub, Complex.mul_I_im, Complex.ofReal_re] at him
  have him2 : t₁ - t₂ = (m : ℝ) * (2 * Real.pi) := by
    simpa [Complex.mul_im, Complex.intCast_re, Complex.intCast_im] using him
  have hlt : |t₁ - t₂| < 2 * Real.pi := by
    have : |t₁ - t₂| < 1 :=
      abs_sub_lt_iff.mpr ⟨by linarith [ht₁.2, ht₂.1], by linarith [ht₁.1, ht₂.2]⟩
    linarith [Real.two_le_pi]
  have hm0 : m = 0 := by
    by_contra hm_ne
    have habs : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm_ne
    have h1 : 2 * Real.pi ≤ |t₁ - t₂| := by
      rw [him2, abs_mul, abs_of_pos Real.two_pi_pos]; nlinarith [Real.two_pi_pos]
    linarith
  rw [hm0, Int.cast_zero, zero_mul] at him2; exact him2

private lemma dvd_sq_of_eval_and_deriv_eq_zero {𝕜 : Type*} [Field 𝕜] {P : 𝕜[X]} {r : 𝕜}
    (h0 : P.eval r = 0) (h1 : P.derivative.eval r = 0) : (X - C r) ^ 2 ∣ P := by
  obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.mpr h0
  have hd : P.derivative = Q + (X - C r) * Q.derivative := by
    rw [hQ, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul]
  have hQr : Q.eval r = 0 := by simpa [h1] using (congr_arg (eval r) hd).symm
  obtain ⟨S, hS⟩ := dvd_iff_isRoot.mpr hQr
  exact ⟨S, by rw [hQ, hS]; ring⟩

private lemma continuous_exp_phase_mul_re (m : ℕ) (R : ℝ[X]) :
    Continuous (fun θ : ℝ ↦
      (Complex.exp (-(m : ℂ) * θ * Complex.I) * aeval (Complex.exp (θ * Complex.I)) R).re) := by
  refine Complex.continuous_re.comp <| Continuous.mul (by fun_prop) ?_
  have h1 : (fun θ : ℝ ↦ aeval (Complex.exp (θ * Complex.I)) R) =
      (fun z : ℂ ↦ (R.map (algebraMap ℝ ℂ)).eval z) ∘
        (fun θ : ℝ ↦ Complex.exp (θ * Complex.I)) := by
    ext θ; exact (eval_map_ofReal R _).symm
  rw [h1]; exact (R.map (algebraMap ℝ ℂ)).continuous.comp (by fun_prop)

private lemma nonneg_of_continuous_exp_ne_zero {h : ℝ → ℝ} (hcont : Continuous h)
    {Q : ℝ[X]} (hQ : Q ≠ 0)
    (hne : ∀ θ : ℝ, aeval (Complex.exp (θ * Complex.I)) Q ≠ 0 → 0 ≤ h θ) :
    ∀ θ : ℝ, 0 ≤ h θ := by
  intro θ
  by_cases hθ : aeval (Complex.exp (θ * Complex.I)) Q ≠ 0
  · exact hne θ hθ
  let Qℂ : ℂ[X] := Q.map (algebraMap ℝ ℂ)
  have hQℂ : Qℂ ≠ 0 := Polynomial.map_ne_zero hQ
  let bad : Set ℝ :=
    (fun t : ℝ ↦ Complex.exp (t * Complex.I)) ⁻¹' (Qℂ.roots.toFinset : Set ℂ) ∩
      Set.Ioo θ (θ + 1)
  have hbad_img : (fun t : ℝ ↦ Complex.exp (t * Complex.I)) '' bad ⊆
      (Qℂ.roots.toFinset : Set ℂ) := Set.image_subset_iff.mpr Set.inter_subset_left
  have hbad_fin : bad.Finite :=
    (Qℂ.roots.toFinset.finite_toSet.subset hbad_img).of_finite_image
      ((injOn_exp_Ioo θ).mono Set.inter_subset_right)
  have hpick : ∀ n : ℕ, ∃ t ∈ Set.Ioo θ (θ + 1 / ((n : ℝ) + 1)), t ∉ bad := fun n ↦
    ((Set.Ioo_infinite (lt_add_of_pos_right θ (by positivity))).sdiff hbad_fin).nonempty
  choose t ht_mem ht_nbad using hpick
  have ht_pos : ∀ n : ℕ, 0 ≤ h (t n) := fun n ↦ by
    apply hne (t n); intro h0; apply ht_nbad n; refine ⟨?_, ?_⟩
    · simp only [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset, mem_roots hQℂ,
        IsRoot.def, Qℂ, eval_map_ofReal]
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

private lemma deriv_eq_zero_of_unitCircle_nonneg {k : ℕ} {R : ℝ[X]} (hdeg : R.natDegree ≤ 2 * k)
    (hrev : revPoly (2 * k) R = R)
    (hpos : ∀ θ : ℝ, 0 ≤
      (Complex.exp (-(k : ℂ) * θ * Complex.I) * aeval (Complex.exp (θ * Complex.I)) R).re)
    {z : ℂ} (hnorm : ‖z‖ = 1) (hz_eval : aeval z R = 0) : aeval z R.derivative = 0 := by
  let θ₀ := z.arg
  have hz_exp : Complex.exp (θ₀ * Complex.I) = z := by
    simpa [θ₀, hnorm] using Complex.norm_mul_exp_arg_mul_I z
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  let f : ℝ → ℝ := fun θ ↦
    (Complex.exp (-(k : ℂ) * θ * Complex.I) * aeval (Complex.exp (θ * Complex.I)) R).re
  let g : ℝ → ℂ := fun θ ↦
    Complex.exp (-(k : ℂ) * θ * Complex.I) * aeval (Complex.exp (θ * Complex.I)) R
  have hg_real : ∀ θ : ℝ, g θ = (f θ : ℂ) := fun θ ↦ by
    apply Complex.ext_iff.mpr; refine ⟨rfl, ?_⟩
    have hconj : star (g θ) = g θ := by
      dsimp [g]; simp only [map_mul]
      have h1 : (starRingEnd ℂ) (-(k : ℂ) * ↑θ * Complex.I) = (k : ℂ) * ↑θ * Complex.I := by
        simp [mul_comm]
      rw [← Complex.exp_conj, h1, ← Complex.star_def, ← aeval_real_conj, Complex.star_def,
        ← Complex.exp_conj, show (starRingEnd ℂ) (↑θ * Complex.I) = -(↑θ * Complex.I) by simp]
      have hrev_ev := congr_arg (aeval (Complex.exp (θ * Complex.I))) hrev
      rw [aeval_revPoly_ne_zero (2 * k) R hdeg (Complex.exp_ne_zero _), ← Complex.exp_neg,
        ← Complex.exp_natCast_mul] at hrev_ev
      rw [← hrev_ev, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    have him := congr_arg Complex.im hconj
    rw [Complex.star_def, Complex.conj_im] at him
    change (g θ).im = ((f θ : ℂ)).im; rw [Complex.ofReal_im]; linarith
  have hf_min : IsLocalMin f θ₀ := Filter.Eventually.of_forall fun θ ↦ by
    change f θ₀ ≤ f θ
    have h0 : f θ₀ = 0 := by simp [f, hz_exp, hz_eval]
    rw [h0]; exact hpos θ
  have hf_deriv0 : deriv f θ₀ = 0 := hf_min.deriv_eq_zero
  let h1' : ℂ := (-(k : ℂ) * Complex.I) * Complex.exp (-(k : ℂ) * θ₀ * Complex.I)
  let h2' : ℂ := aeval (Complex.exp (θ₀ * Complex.I)) R.derivative *
    (Complex.I * Complex.exp (θ₀ * Complex.I))
  have hofR : HasDerivAt (fun θ : ℝ ↦ (θ : ℂ)) 1 θ₀ := by
    simpa using (hasDerivAt_id θ₀).ofReal_comp
  have hg_hd : HasDerivAt g (h1' * aeval (Complex.exp (θ₀ * Complex.I)) R +
      Complex.exp (-(k : ℂ) * θ₀ * Complex.I) * h2') θ₀ := by
    have hd1 : HasDerivAt (fun θ : ℝ ↦ Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I)) h1' θ₀ := by
      convert ((hofR.const_mul (-(k : ℂ))).mul_const Complex.I).cexp using 1; ring
    have hd2 : HasDerivAt (fun θ : ℝ ↦ aeval (Complex.exp ((θ : ℂ) * Complex.I)) R) h2' θ₀ := by
      have hexp : HasDerivAt (fun θ : ℝ ↦ Complex.exp ((θ : ℂ) * Complex.I))
          (Complex.I * Complex.exp (θ₀ * Complex.I)) θ₀ := by
        convert (hofR.mul_const Complex.I).cexp using 1; ring
      have hcomp :=
        ((R.map (algebraMap ℝ ℂ)).hasDerivAt (Complex.exp (θ₀ * Complex.I))).comp θ₀ hexp
      convert hcomp using 1
      · ext θ; exact (eval_map_ofReal R _).symm
      · simp [h2', derivative_map]
    exact hd1.mul hd2
  have hf_hd : HasDerivAt f 0 θ₀ := by
    rw [← hf_deriv0]
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ₀ hg_hd).differentiableAt.hasDerivAt
  have hg_hd0 : HasDerivAt g 0 θ₀ := by
    convert hf_hd.ofReal_comp using 1; ext θ; exact hg_real θ
  have huniq := hg_hd.unique hg_hd0
  rw [hz_exp, hz_eval, mul_zero, zero_add] at huniq
  have hmul0 : aeval z R.derivative *
      (Complex.exp (-(k : ℂ) * θ₀ * Complex.I) * (Complex.I * z)) = 0 := by
    calc _ = Complex.exp (-(k : ℂ) * θ₀ * Complex.I) * h2' := by simp [h2', hz_exp]; ring
      _ = 0 := huniq
  exact (mul_eq_zero.mp hmul0).resolve_right
    (mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero Complex.I_ne_zero hz0))

private lemma fejerRiesz_inductive_prep {k d : ℕ} {R F R1 : ℝ[X]} (hR_ne : R ≠ 0)
    (hR_deg : R.natDegree ≤ 2 * k) (hR_rev : revPoly (2 * k) R = R)
    (hF_deg : F.natDegree ≤ d) (hF_ne : F ≠ 0)
    (hQ_deg : (F * revPoly d F).natDegree = 2 * d) (hRR1 : R = (F * revPoly d F) * R1)
    (hpos : ∀ θ : ℝ, 0 ≤
      (Complex.exp (-(k : ℂ) * θ * Complex.I) * aeval (Complex.exp (θ * Complex.I)) R).re) :
    d ≤ k ∧ R1.natDegree ≤ 2 * (k - d) ∧ revPoly (2 * (k - d)) R1 = R1 ∧
      ∀ θ : ℝ, 0 ≤
        (Complex.exp (-((k - d : ℕ) : ℂ) * θ * Complex.I) *
          aeval (Complex.exp (θ * Complex.I)) R1).re := by
  let Q := F * revPoly d F
  have hQ_ne : Q ≠ 0 := fun h ↦ hR_ne (by dsimp [Q] at h; rw [hRR1, h, zero_mul])
  have hR1_ne : R1 ≠ 0 := fun h ↦ hR_ne (by rw [hRR1, h, mul_zero])
  have hnd : R.natDegree = 2 * d + R1.natDegree := by
    rw [hRR1, natDegree_mul hQ_ne hR1_ne, hQ_deg]
  have hdk : d ≤ k := by omega
  have hR1_deg : R1.natDegree ≤ 2 * (k - d) := by omega
  have hQ_rev : revPoly (2 * d) Q = Q := by
    dsimp [Q]; rw [show 2 * d = d + d by omega, revPoly_mul hF_deg (natDegree_revPoly_le d F),
      revPoly_revPoly hF_deg, mul_comm]
  have hR1_rev : revPoly (2 * (k - d)) R1 = R1 := by
    have heq : Q * revPoly (2 * (k - d)) R1 = Q * R1 := by
      calc Q * revPoly (2 * (k - d)) R1
          = revPoly (2 * d) Q * revPoly (2 * (k - d)) R1 := by rw [hQ_rev]
        _ = revPoly (2 * d + 2 * (k - d)) (Q * R1) := (revPoly_mul hQ_deg.le hR1_deg).symm
        _ = revPoly (2 * k) R := by rw [← hRR1, show 2 * d + 2 * (k - d) = 2 * k by omega]
        _ = Q * R1 := hR_rev.trans hRR1
    exact mul_left_cancel₀ hQ_ne heq
  have hR1_pos : ∀ θ : ℝ, 0 ≤
      (Complex.exp (-((k - d : ℕ) : ℂ) * θ * Complex.I) *
        aeval (Complex.exp (θ * Complex.I)) R1).re := by
    refine nonneg_of_continuous_exp_ne_zero (continuous_exp_phase_mul_re (k - d) R1) hF_ne ?_
    intro θ hFne
    have hfac : Complex.exp (-(k : ℂ) * θ * Complex.I) *
        aeval (Complex.exp (θ * Complex.I)) R =
        ((‖aeval (Complex.exp (θ * Complex.I)) F‖ ^ 2 : ℝ) : ℂ) *
          (Complex.exp (-((k - d : ℕ) : ℂ) * θ * Complex.I) *
            aeval (Complex.exp (θ * Complex.I)) R1) := by
      rw [hRR1, map_mul, ← aeval_mul_revPoly_exp_I d F hF_deg θ]
      have hexp_split : Complex.exp (-(k : ℂ) * θ * Complex.I) =
          Complex.exp (-(d : ℂ) * θ * Complex.I) *
            Complex.exp (-((k - d : ℕ) : ℂ) * θ * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; rw [Nat.cast_sub hdk]; ring
      rw [hexp_split]; ring
    have hre := congr_arg Complex.re hfac; rw [Complex.re_ofReal_mul] at hre
    exact nonneg_of_mul_nonneg_right (hre ▸ hpos θ) (sq_pos_of_pos (norm_pos_iff.mpr hFne))
  exact ⟨hdk, hR1_deg, hR1_rev, hR1_pos⟩

private lemma fejerRiesz_inductive_finish {k d : ℕ} {R F R1 δ1 : ℝ[X]} (hdk : d ≤ k)
    (hF_deg : F.natDegree ≤ d) (hRR1 : R = (F * revPoly d F) * R1) (hδ1_deg : δ1.natDegree ≤ k - d)
    (hδ1 : ∀ θ : ℝ, (Complex.exp (-((k - d : ℕ) : ℂ) * θ * Complex.I) *
      aeval (Complex.exp (θ * Complex.I)) R1).re = ‖aeval (Complex.exp (θ * Complex.I)) δ1‖ ^ 2) :
    (F * δ1).natDegree ≤ k ∧ ∀ θ : ℝ,
      (Complex.exp (-(k : ℂ) * θ * Complex.I) * aeval (Complex.exp (θ * Complex.I)) R).re =
        ‖aeval (Complex.exp (θ * Complex.I)) (F * δ1)‖ ^ 2 := by
  refine ⟨natDegree_mul_le.trans (by omega), fun θ ↦ ?_⟩
  have hfac : Complex.exp (-(k : ℂ) * θ * Complex.I) *
      aeval (Complex.exp (θ * Complex.I)) R =
      ((‖aeval (Complex.exp (θ * Complex.I)) F‖ ^ 2 : ℝ) : ℂ) *
        (Complex.exp (-((k - d : ℕ) : ℂ) * θ * Complex.I) *
          aeval (Complex.exp (θ * Complex.I)) R1) := by
    rw [hRR1, map_mul, ← aeval_mul_revPoly_exp_I d F hF_deg θ]
    have hexp_split : Complex.exp (-(k : ℂ) * θ * Complex.I) =
        Complex.exp (-(d : ℂ) * θ * Complex.I) *
          Complex.exp (-((k - d : ℕ) : ℂ) * θ * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; rw [Nat.cast_sub hdk]; ring
    rw [hexp_split]; ring
  rw [hfac, Complex.re_ofReal_mul, hδ1 θ, map_mul, norm_mul, mul_pow]

private lemma quad_factor_over_complex (z : ℂ) :
    (X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2)).map (algebraMap ℝ ℂ) =
      (X - C z) * (X - C (star z)) := by
  have hz_add : z + star z = ((2 * z.re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp; ring
  have hz_mul : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hrhs : (X - C z) * (X - C (star z)) = X ^ 2 - C (z + star z) * X + C (z * star z) := by
    rw [map_add, map_mul]; ring
  rw [hrhs, hz_add, hz_mul]
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul,
    Polynomial.map_X, Polynomial.map_C, Complex.coe_algebraMap]

private lemma revPoly_two_quad (a b c : ℝ) :
    revPoly 2 (C a * X ^ 2 + C b * X + C c) = C c * X ^ 2 + C b * X + C a := by
  ext m; rcases Nat.lt_or_ge 2 m with hm | hm
  · rw [coeff_revPoly_gt 2 _ hm]
    have hdeg : (C c * X ^ 2 + C b * X + C a : ℝ[X]).natDegree ≤ 2 := by compute_degree!
    exact (coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hm)).symm
  · interval_cases m <;>
      simp [coeff_revPoly_le 2 _ (by omega), coeff_X_pow]

private lemma exists_fejerRiesz_of_palindromic :
    ∀ (k : ℕ) (R : ℝ[X]), R.natDegree ≤ 2 * k → revPoly (2 * k) R = R →
      (∀ θ : ℝ, 0 ≤
        (Complex.exp (-(k : ℂ) * θ * Complex.I) * aeval (Complex.exp (θ * Complex.I)) R).re) →
      ∃ δ : ℝ[X], δ.natDegree ≤ k ∧ ∀ θ : ℝ,
        (Complex.exp (-(k : ℂ) * θ * Complex.I) * aeval (Complex.exp (θ * Complex.I)) R).re =
          ‖aeval (Complex.exp (θ * Complex.I)) δ‖ ^ 2
  | k, R, hdeg, hrev, hpos => by
    by_cases hR0 : R = 0
    · exact ⟨0, by simp, fun θ ↦ by simp [hR0]⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hRdeg : R.natDegree = 0 := by omega
      let c0 : ℝ := R.coeff 0
      have hRc : R = C c0 := eq_C_of_natDegree_eq_zero hRdeg
      have h0 : 0 ≤ c0 := by
        have hp := hpos 0; rw [hRc] at hp; simpa using hp
      refine ⟨C (Real.sqrt c0), by simp, fun θ ↦ ?_⟩
      rw [hRc]
      have hL : Complex.exp (-((0 : ℕ) : ℂ) * (θ : ℂ) * Complex.I) *
          aeval (Complex.exp ((θ : ℂ) * Complex.I)) (C c0) = (c0 : ℂ) := by simp
      have hR' : aeval (Complex.exp ((θ : ℂ) * Complex.I)) (C (Real.sqrt c0)) =
          ((Real.sqrt c0 : ℝ) : ℂ) := by simp
      rw [hL, Complex.ofReal_re, hR', Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt h0]
    have hR_deg_pos : 0 < R.natDegree := by
      by_contra! hle
      have hRc : R = C (R.coeff 0) := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hle)
      have hrev0 := congr_arg (fun p : ℝ[X] ↦ p.coeff (2 * k)) hrev
      rw [coeff_revPoly_le (2 * k) R le_rfl, Nat.sub_self, hRc] at hrev0
      simp only [coeff_C_of_ne_zero (by omega : 2 * k ≠ 0), coeff_C_zero] at hrev0
      exact hR0 (by rw [hRc, hrev0, C_0])
    let Rℂ : ℂ[X] := R.map (algebraMap ℝ ℂ)
    have hRℂ_deg : 0 < Rℂ.degree := by
      rw [degree_map_eq_of_injective (RingHom.injective _), degree_eq_natDegree hR0]
      exact_mod_cast hR_deg_pos
    obtain ⟨z, hz⟩ := Complex.exists_root hRℂ_deg
    have hz_eval : aeval z R = 0 := by simpa [Rℂ, eval_map_ofReal] using hz
    by_cases hz0 : z = 0
    · subst hz0
      have hc0 : R.coeff 0 = 0 := by simpa [aeval_def, eval₂_at_zero] using hz_eval
      have hc2k : R.coeff (2 * k) = 0 := by
        have h := congr_arg (fun p : ℝ[X] ↦ p.coeff (2 * k)) hrev
        rw [coeff_revPoly_le (2 * k) R le_rfl, Nat.sub_self, hc0] at h; exact h.symm
      obtain ⟨R0, hR0eq⟩ := dvd_iff_isRoot.mpr
        (show R.eval 0 = 0 by rw [← coeff_zero_eq_eval_zero]; exact hc0)
      simp only [C_0, sub_zero] at hR0eq
      have hR0_ne : R0 ≠ 0 := fun h ↦ hR0 (by rw [hR0eq, h, mul_zero])
      have hR_deg_le : R.natDegree ≤ 2 * k - 1 := by
        refine natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_
        rcases eq_or_lt_of_le (show 2 * k ≤ m by omega) with rfl | hgt
        · exact hc2k
        · exact coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hgt)
      have hR0_deg : R0.natDegree ≤ 2 * (k - 1) := by
        have hnd : R.natDegree = 1 + R0.natDegree := by rw [hR0eq, natDegree_X_mul hR0_ne]; omega
        omega
      have hR0_rev : revPoly (2 * (k - 1)) R0 = R0 := by
        have hmul : revPoly (2 * k) (X * R0) = X * revPoly (2 * (k - 1)) R0 := by
          refine Polynomial.eq_of_infinite_eval_eq _ _
            ((Set.Ici_infinite (1 : ℝ)).mono fun x hx ↦ ?_)
          have hx0 : x ≠ 0 := by have : 1 ≤ x := hx; linarith
          simp only [Set.mem_ofPred_eq, eval_mul, eval_X]
          rw [eval_revPoly_ne_zero_real (2 * k) (X * R0) (hR0eq ▸ hdeg) hx0,
            eval_revPoly_ne_zero_real (2 * (k - 1)) R0 hR0_deg hx0, eval_mul, eval_X,
            show 2 * k = 1 + 1 + 2 * (k - 1) by omega, pow_add, pow_add, pow_one]
          field_simp [hx0]
        exact mul_left_cancel₀ X_ne_zero (by rw [← hmul, ← hR0eq, hrev])
      have hphase (θ : ℝ) : Complex.exp (-(k : ℂ) * θ * Complex.I) *
          aeval (Complex.exp (θ * Complex.I)) R =
          Complex.exp (-((k - 1 : ℕ) : ℂ) * θ * Complex.I) *
            aeval (Complex.exp (θ * Complex.I)) R0 := by
        rw [hR0eq, map_mul, aeval_X, ← mul_assoc, ← Complex.exp_add]
        congr 2; rw [Nat.cast_sub hk]; ring
      obtain ⟨δ0, hδ0_deg, hδ0⟩ := exists_fejerRiesz_of_palindromic (k - 1) R0 hR0_deg hR0_rev
        fun θ ↦ by simpa only [← hphase θ] using hpos θ
      exact ⟨δ0, hδ0_deg.trans (Nat.sub_le k 1), fun θ ↦ by rw [hphase θ, hδ0 θ]⟩
    have hR_inv : aeval z⁻¹ R = 0 := by
      have h := congr_arg (aeval z) hrev
      rw [aeval_revPoly_ne_zero (2 * k) R hdeg hz0, hz_eval] at h
      exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero (2 * k) hz0)
    by_cases hnorm : ‖z‖ = 1
    · have hz_deriv0 := deriv_eq_zero_of_unitCircle_nonneg hdeg hrev hpos hnorm hz_eval
      by_cases hzim : z.im = 0
      · let s : ℝ := z.re
        have hsz : (s : ℂ) = z := Complex.ext rfl hzim.symm
        have hs_sq : s ^ 2 = 1 := by
          rw [← sq_abs, ← Real.norm_eq_abs, ← Complex.norm_real, hsz, hnorm, one_pow]
        have hs0 : R.eval s = 0 := Complex.ofReal_injective <| by
          rw [aeval_coe_real, hsz, hz_eval, Complex.ofReal_zero]
        have hs1 : R.derivative.eval s = 0 := Complex.ofReal_injective <| by
          rw [aeval_coe_real, hsz, hz_deriv0, Complex.ofReal_zero]
        obtain ⟨Q1, hQ1⟩ := dvd_sq_of_eval_and_deriv_eq_zero hs0 hs1
        let F : ℝ[X] := X - C s
        have hF_rev : revPoly 1 F = -C s * F := by
          ext m; rcases Nat.lt_trichotomy m 1 with hm | rfl | hm
          · obtain rfl : m = 0 := by omega
            rw [coeff_revPoly_le 1 _ (by omega)]; simp [F, ← sq, hs_sq]
          · rw [coeff_revPoly_le 1 _ le_rfl]; simp [F]
          · rw [coeff_revPoly_gt 1 _ hm, neg_mul, coeff_neg, coeff_C_mul]
            have hdegF : F.natDegree ≤ 1 := natDegree_X_sub_C_le s
            simp [coeff_eq_zero_of_natDegree_lt (hdegF.trans_lt hm)]
        let R1 : ℝ[X] := -C s * Q1
        have hRR1 : R = (F * revPoly 1 F) * R1 := by
          dsimp [R1]; rw [hQ1, hF_rev]
          have hcs2 : C s ^ 2 = 1 := by rw [← map_pow, hs_sq, map_one]
          calc (X - C s) ^ 2 * Q1 = F * F * Q1 * C s ^ 2 := by rw [hcs2]; ring
            _ = F * (-C s * F) * (-C s * Q1) := by ring
        have hQ_deg : (F * revPoly 1 F).natDegree = 2 * 1 := by
          have hsne : -s ≠ 0 := by nlinarith [hs_sq]
          rw [hF_rev, show F * (-C s * F) = C (-s) * F ^ 2 by simp; ring,
            natDegree_C_mul hsne, (monic_X_sub_C s).natDegree_pow, natDegree_X_sub_C]
        obtain ⟨hdk, hR1_deg, hR1_rev, hR1_pos⟩ := fejerRiesz_inductive_prep hR0 hdeg hrev
          (natDegree_X_sub_C_le s) (X_sub_C_ne_zero s) hQ_deg hRR1 hpos
        obtain ⟨δ1, hδ1_deg, hδ1⟩ :=
          exists_fejerRiesz_of_palindromic (k - 1) R1 hR1_deg hR1_rev hR1_pos
        exact ⟨F * δ1, fejerRiesz_inductive_finish hdk (natDegree_X_sub_C_le s) hRR1 hδ1_deg hδ1⟩
      · have hz_conj_ne : z ≠ star z := fun h ↦ hzim (by
          have := congr_arg Complex.im h; simp at this; linarith)
        let F : ℝ[X] := C 1 * X ^ 2 + C (-(2 * z.re)) * X + C 1
        have hF_eq : F = X ^ 2 - C (2 * z.re) * X + 1 := by
          simp only [F, map_one, one_mul, map_neg, neg_mul]; ring
        have hF_map : F.map (algebraMap ℝ ℂ) = (X - C z) * (X - C (star z)) := by
          simpa [hF_eq, hnorm] using quad_factor_over_complex z
        have hF_deg : F.natDegree = 2 := by
          have h1 : (F.map (algebraMap ℝ ℂ)).natDegree = 2 := by
            rw [hF_map, (monic_X_sub_C z).natDegree_mul (monic_X_sub_C (star z)),
              natDegree_X_sub_C, natDegree_X_sub_C]
          rwa [natDegree_map_eq_of_injective (RingHom.injective _)] at h1
        have hF_ne : F ≠ 0 := fun h ↦ by rw [h, natDegree_zero] at hF_deg; omega
        have hF_rev : revPoly 2 F = F := revPoly_two_quad 1 (-(2 * z.re)) 1
        have hdvd1 : (X - C z) ^ 2 ∣ Rℂ := dvd_sq_of_eval_and_deriv_eq_zero
          (by rw [eval_map_ofReal]; exact hz_eval)
          (by rw [derivative_map, eval_map_ofReal]; exact hz_deriv0)
        have hdvd2 : (X - C (star z)) ^ 2 ∣ Rℂ := dvd_sq_of_eval_and_deriv_eq_zero
          (by rw [eval_map_ofReal, aeval_real_conj, hz_eval, star_zero])
          (by rw [derivative_map, eval_map_ofReal, aeval_real_conj, hz_deriv0, star_zero])
        have hcop : IsCoprime ((X - C z) ^ 2) ((X - C (star z)) ^ 2) :=
          (isCoprime_X_sub_C_of_isUnit_sub <|
            isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hz_conj_ne)).pow
        have hdvd_sqℂ : (F * revPoly 2 F).map (algebraMap ℝ ℂ) ∣ Rℂ := by
          rw [hF_rev, Polynomial.map_mul, hF_map, ← sq, mul_pow]; exact hcop.mul_dvd hdvd1 hdvd2
        obtain ⟨R1, hRR1⟩ := (Polynomial.map_dvd_map' (algebraMap ℝ ℂ)).mp hdvd_sqℂ
        have hQ_deg : (F * revPoly 2 F).natDegree = 2 * 2 := by
          rw [hF_rev, natDegree_mul hF_ne hF_ne, hF_deg]
        obtain ⟨hdk, hR1_deg, hR1_rev, hR1_pos⟩ :=
          fejerRiesz_inductive_prep hR0 hdeg hrev hF_deg.le hF_ne hQ_deg hRR1 hpos
        obtain ⟨δ1, hδ1_deg, hδ1⟩ :=
          exists_fejerRiesz_of_palindromic (k - 2) R1 hR1_deg hR1_rev hR1_pos
        exact ⟨F * δ1, fejerRiesz_inductive_finish hdk hF_deg.le hRR1 hδ1_deg hδ1⟩
    · by_cases hzim : z.im = 0
      · let r : ℝ := z.re
        have hrz : (r : ℂ) = z := Complex.ext rfl hzim.symm
        have hr0 : r ≠ 0 := fun h ↦ hz0 (by rw [← hrz, h, Complex.ofReal_zero])
        have hr_norm : |r| ≠ 1 := fun h ↦ hnorm (by simpa [← hrz, Complex.norm_real] using h)
        have hr_inv_ne : r ≠ r⁻¹ := fun h ↦ hr_norm (by
          have hsq : r ^ 2 = 1 := by
            calc r ^ 2 = r * r := sq r
              _ = r * r⁻¹ := by nth_rw 2 [h]
              _ = 1 := mul_inv_cancel₀ hr0
          rw [← sq_abs] at hsq; nlinarith [abs_nonneg r])
        have hcop : IsCoprime (X - C r) (X - C r⁻¹) :=
          isCoprime_X_sub_C_of_isUnit_sub <| isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hr_inv_ne)
        have hdvd1 : X - C r ∣ R := dvd_iff_isRoot.mpr <| Complex.ofReal_injective <| by
          rw [aeval_coe_real, hrz, hz_eval, Complex.ofReal_zero]
        have hdvd2 : X - C r⁻¹ ∣ R := dvd_iff_isRoot.mpr <| Complex.ofReal_injective <| by
          rw [aeval_coe_real, Complex.ofReal_inv, hrz, hR_inv, Complex.ofReal_zero]
        let F : ℝ[X] := X - C r
        have hF_rev : revPoly 1 F = 1 - C r * X := by
          ext m; rcases Nat.lt_trichotomy m 1 with hm | rfl | hm
          · obtain rfl : m = 0 := by omega
            rw [coeff_revPoly_le 1 _ (by omega)]; simp [F]
          · rw [coeff_revPoly_le 1 _ le_rfl]; simp [F, coeff_one]
          · rw [coeff_revPoly_gt 1 _ hm]
            have hdeg_le : (1 - C r * X : ℝ[X]).natDegree ≤ 1 := by compute_degree!
            rw [coeff_eq_zero_of_natDegree_lt (hdeg_le.trans_lt hm)]
        obtain ⟨S, hS⟩ := hcop.mul_dvd hdvd1 hdvd2
        have hRR1 : R = (F * revPoly 1 F) * (-C r⁻¹ * S) := by
          have hrr : C r * C r⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hr0, map_one]
          have hfac : 1 - C r * X = C r * (C r⁻¹ - X) := by rw [mul_sub, hrr]
          rw [hS, hF_rev, hfac]
          calc (X - C r) * (X - C r⁻¹) * S
              = (X - C r) * (C r * C r⁻¹) * (X - C r⁻¹) * S := by rw [hrr]; ring
            _ = F * (C r * (C r⁻¹ - X)) * (-C r⁻¹ * S) := by ring
        have hrev_deg : (revPoly 1 F).natDegree = 1 := by
          rw [hF_rev, show (1 - C r * X : ℝ[X]) = C (-r) * X + 1 by simp; ring]
          rw [natDegree_add_eq_left_of_natDegree_lt]
          · exact natDegree_C_mul_X (-r) (neg_ne_zero.mpr hr0)
          · rw [natDegree_C_mul_X (-r) (neg_ne_zero.mpr hr0)]; simp
        have hQ_deg : (F * revPoly 1 F).natDegree = 2 * 1 := by
          have hrev_ne : revPoly 1 F ≠ 0 := fun h ↦ by rw [h, natDegree_zero] at hrev_deg; omega
          rw [natDegree_mul (X_sub_C_ne_zero r) hrev_ne, natDegree_X_sub_C, hrev_deg]
        obtain ⟨hdk, hR1_deg, hR1_rev, hR1_pos⟩ := fejerRiesz_inductive_prep hR0 hdeg hrev
          (natDegree_X_sub_C_le r) (X_sub_C_ne_zero r) hQ_deg hRR1 hpos
        obtain ⟨δ1, hδ1_deg, hδ1⟩ :=
          exists_fejerRiesz_of_palindromic (k - 1) (-C r⁻¹ * S) hR1_deg hR1_rev hR1_pos
        exact ⟨F * δ1, fejerRiesz_inductive_finish hdk (natDegree_X_sub_C_le r) hRR1 hδ1_deg hδ1⟩
      · have hz_conj_ne : z ≠ star z := fun h ↦ hzim (by
          have := congr_arg Complex.im h; simp at this; linarith)
        have hnorm_inv_ne : ‖z⁻¹‖ ≠ ‖z‖ := by
          rw [norm_inv]; intro h
          have hsq : ‖z‖ ^ 2 = 1 := by
            calc ‖z‖ ^ 2 = ‖z‖ * ‖z‖ := sq _
              _ = ‖z‖ * ‖z‖⁻¹ := by nth_rw 2 [h.symm]
              _ = 1 := mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz0)
          exact hnorm (by nlinarith [norm_nonneg z])
        have hne1 : z ≠ z⁻¹ := fun h ↦ hnorm_inv_ne (by rw [← h])
        have hne2 : z ≠ (star z)⁻¹ := fun h ↦ hnorm_inv_ne <| by
          simpa [norm_inv, Complex.norm_conj] using congr_arg norm h.symm
        have hne3 : star z ≠ z⁻¹ := fun h ↦ hnorm_inv_ne <| by
          simpa [norm_inv, Complex.norm_conj] using congr_arg norm h.symm
        have hne4 : star z ≠ (star z)⁻¹ := fun h ↦ hnorm_inv_ne <| by
          simpa [norm_inv, Complex.norm_conj] using congr_arg norm h.symm
        let F : ℝ[X] := C 1 * X ^ 2 + C (-(2 * z.re)) * X + C (‖z‖ ^ 2)
        have hF_eq : F = X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2) := by
          simp only [F, map_one, one_mul, map_neg, neg_mul]; ring
        have hF_map : F.map (algebraMap ℝ ℂ) = (X - C z) * (X - C (star z)) := by
          rw [hF_eq]; exact quad_factor_over_complex z
        have hF_deg : F.natDegree = 2 := by
          have h1 : (F.map (algebraMap ℝ ℂ)).natDegree = 2 := by
            rw [hF_map, (monic_X_sub_C z).natDegree_mul (monic_X_sub_C (star z)),
              natDegree_X_sub_C, natDegree_X_sub_C]
          rwa [natDegree_map_eq_of_injective (RingHom.injective _)] at h1
        have hF_ne : F ≠ 0 := fun h ↦ by rw [h, natDegree_zero] at hF_deg; omega
        have hF_rev_eq : revPoly 2 F = C (‖z‖ ^ 2) * X ^ 2 - C (2 * z.re) * X + 1 := by
          rw [revPoly_two_quad 1 (-(2 * z.re)) (‖z‖ ^ 2)]
          simp only [map_neg, neg_mul, map_one]; ring
        have hF_rev_map : (revPoly 2 F).map (algebraMap ℝ ℂ) =
            C (z * star z) * (X - C z⁻¹) * (X - C (star z)⁻¹) := by
          have hz_mul : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
          have hz_add : z + star z = ((2 * z.re : ℝ) : ℂ) := by
            apply Complex.ext <;> simp; ring
          have hzz : z * star z * z⁻¹ = star z := by
            rw [mul_comm z, mul_assoc, mul_inv_cancel₀ hz0, mul_one]
          have hzs : z * star z * (star z)⁻¹ = z := by
            rw [mul_assoc, mul_inv_cancel₀ (star_ne_zero.mpr hz0), mul_one]
          have hzzs : z * star z * (z⁻¹ * (star z)⁻¹) = 1 := by
            rw [mul_assoc, ← mul_assoc (star z), mul_comm (star z) z⁻¹, mul_assoc z⁻¹,
              mul_inv_cancel₀ (star_ne_zero.mpr hz0), mul_one, mul_inv_cancel₀ hz0]
          have h1 : C (z * star z) * (X - C z⁻¹) * (X - C (star z)⁻¹) =
              C (z * star z) * X ^ 2 - C (z + star z) * X + 1 := by
            calc C (z * star z) * (X - C z⁻¹) * (X - C (star z)⁻¹)
                = C (z * star z) * X ^ 2 -
                    (C (z * star z) * C z⁻¹ + C (z * star z) * C (star z)⁻¹) * X +
                    C (z * star z) * (C z⁻¹ * C (star z)⁻¹) := by ring
              _ = C (z * star z) * X ^ 2 - C (z + star z) * X + 1 := by
                  simp only [← map_mul, ← map_add, hzz, hzs, hzzs, add_comm (star z) z, map_one]
          rw [h1, hF_rev_eq, hz_mul, hz_add]
          simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
            Polynomial.map_C, Polynomial.map_X, Polynomial.map_one, Complex.coe_algebraMap]
        have hcop_fn : ∀ {a b : ℂ}, a ≠ b → IsCoprime (X - C a) (X - C b) := fun {a b} hab ↦
          isCoprime_X_sub_C_of_isUnit_sub <| isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hab)
        have hd12 : (X - C z) * (X - C (star z)) ∣ Rℂ := (hcop_fn hz_conj_ne).mul_dvd
          (dvd_iff_isRoot.mpr (by rw [IsRoot.def, eval_map_ofReal]; exact hz_eval))
          (dvd_iff_isRoot.mpr
            (by rw [IsRoot.def, eval_map_ofReal, aeval_real_conj, hz_eval, star_zero]))
        have hd34 : (X - C z⁻¹) * (X - C (star z)⁻¹) ∣ Rℂ :=
          (hcop_fn (fun h ↦ hz_conj_ne (inv_injective h))).mul_dvd
            (dvd_iff_isRoot.mpr (by rw [IsRoot.def, eval_map_ofReal]; exact hR_inv))
            (dvd_iff_isRoot.mpr (by
              rw [IsRoot.def, eval_map_ofReal, ← star_inv₀, aeval_real_conj, hR_inv, star_zero]))
        have hdvdℂ : (F * revPoly 2 F).map (algebraMap ℝ ℂ) ∣ Rℂ := by
          obtain ⟨S, hS⟩ := (((hcop_fn hne1).mul_right (hcop_fn hne2)).mul_left
            ((hcop_fn hne3).mul_right (hcop_fn hne4))).mul_dvd hd12 hd34
          have hczs : C (z * star z) * C (z * star z)⁻¹ = 1 := by
            rw [← map_mul, mul_inv_cancel₀ (mul_ne_zero hz0 (star_ne_zero.mpr hz0)), map_one]
          refine ⟨C (z * star z)⁻¹ * S, ?_⟩
          rw [Polynomial.map_mul, hF_map, hF_rev_map, hS]
          calc ((X - C z) * (X - C (star z))) * ((X - C z⁻¹) * (X - C (star z)⁻¹)) * S
              = C (z * star z) * C (z * star z)⁻¹ *
                  (((X - C z) * (X - C (star z))) * ((X - C z⁻¹) * (X - C (star z)⁻¹)) * S) := by
                rw [hczs, one_mul]
            _ = _ := by ring
        obtain ⟨R1, hRR1⟩ := (Polynomial.map_dvd_map' (algebraMap ℝ ℂ)).mp hdvdℂ
        have hrev_deg : (revPoly 2 F).natDegree = 2 := by
          rw [hF_rev_eq]
          have hnz : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz0)
          rw [show C (‖z‖ ^ 2) * X ^ 2 - C (2 * z.re) * X + 1 =
              C (‖z‖ ^ 2) * X ^ 2 + (-C (2 * z.re) * X + 1) by ring]
          rw [natDegree_add_eq_left_of_natDegree_lt]
          · exact natDegree_C_mul_X_pow 2 (‖z‖ ^ 2) hnz
          · rw [natDegree_C_mul_X_pow 2 (‖z‖ ^ 2) hnz]; compute_degree!
        have hQ_deg : (F * revPoly 2 F).natDegree = 2 * 2 := by
          have hrev_ne : revPoly 2 F ≠ 0 := fun h ↦ by rw [h, natDegree_zero] at hrev_deg; omega
          rw [natDegree_mul hF_ne hrev_ne, hF_deg, hrev_deg]
        obtain ⟨hdk, hR1_deg, hR1_rev, hR1_pos⟩ :=
          fejerRiesz_inductive_prep hR0 hdeg hrev hF_deg.le hF_ne hQ_deg hRR1 hpos
        obtain ⟨δ1, hδ1_deg, hδ1⟩ :=
          exists_fejerRiesz_of_palindromic (k - 2) R1 hR1_deg hR1_rev hR1_pos
        exact ⟨F * δ1, fejerRiesz_inductive_finish hdk hF_deg.le hRR1 hδ1_deg hδ1⟩

/-- **Real Fejér–Riesz spectral factorization:** if $P, Q \in \mathbb{R}[X]$ have degree at most
$k$ and $\mathrm{Re}(P(e^{i\theta}) \overline{Q(e^{i\theta})}) \ge 0$ for all
$\theta \in \mathbb{R}$, then there exists $\delta \in \mathbb{R}[X]$ with $\deg \delta \le k$
such that $\mathrm{Re}(P(e^{i\theta}) \overline{Q(e^{i\theta})}) = |\delta(e^{i\theta})|^2$ for
all $\theta \in \mathbb{R}$. -/
theorem exists_real_fejerRiesz_factorization {k : ℕ} {P Q : ℝ[X]} (hP : P.natDegree ≤ k)
    (hQ : Q.natDegree ≤ k)
    (hnonneg : ∀ θ : ℝ, 0 ≤
      (aeval (Complex.exp (θ * Complex.I)) P * star (aeval (Complex.exp (θ * Complex.I)) Q)).re) :
    ∃ δ : ℝ[X], δ.natDegree ≤ k ∧ ∀ θ : ℝ,
      (aeval (Complex.exp (θ * Complex.I)) P * star (aeval (Complex.exp (θ * Complex.I)) Q)).re =
        ‖aeval (Complex.exp (θ * Complex.I)) δ‖ ^ 2 := by
  let R : ℝ[X] := C (1 / 2 : ℝ) * (P * revPoly k Q + Q * revPoly k P)
  have hR_deg : R.natDegree ≤ 2 * k := by
    refine (natDegree_C_mul_le _ _).trans <| (natDegree_add_le _ _).trans <| max_le ?_ ?_
    · exact natDegree_mul_le.trans (by linarith [natDegree_revPoly_le k Q])
    · exact natDegree_mul_le.trans (by linarith [natDegree_revPoly_le k P])
  have hR_rev : revPoly (2 * k) R = R := by
    dsimp [R]; rw [revPoly_smul, revPoly_add, show 2 * k = k + k by omega,
      revPoly_mul hP (natDegree_revPoly_le k Q), revPoly_mul hQ (natDegree_revPoly_le k P),
      revPoly_revPoly hQ, revPoly_revPoly hP, mul_comm Q, mul_comm P, add_comm]
  have hR_re (θ : ℝ) :
      (Complex.exp (-(k : ℂ) * θ * Complex.I) * aeval (Complex.exp (θ * Complex.I)) R).re =
        (aeval (Complex.exp (θ * Complex.I)) P *
          star (aeval (Complex.exp (θ * Complex.I)) Q)).re := by
    rw [show R = C (1 / 2 : ℝ) * (P * revPoly k Q + Q * revPoly k P) from rfl,
      exp_phase_symm_form k P Q hP hQ θ, Complex.ofReal_re]
  obtain ⟨δ, hδ_deg, hδ⟩ :=
    exists_fejerRiesz_of_palindromic k R hR_deg hR_rev fun θ ↦ by rw [hR_re θ]; exact hnonneg θ
  exact ⟨δ, hδ_deg, fun θ ↦ by rw [← hR_re θ, hδ θ]⟩

/-- **Exterior positive-real harmonic principle:** if $P, Q \in \mathbb{R}[X]$ satisfy
$\deg P \le \deg Q$, $Q \ne 0$, $P_{\deg Q} / \mathrm{lc}(Q) > 0$, $Q(\zeta) \ne 0$ for all
$|\zeta| \ge 1$, and $\mathrm{Re}(P(e^{i\theta}) \overline{Q(e^{i\theta})}) \ge 0$ for all
$\theta \in \mathbb{R}$, then $\mathrm{Re}(P(\zeta) / Q(\zeta)) > 0$ for all $|\zeta| > 1$. -/
theorem re_div_pos_of_unitCircle_nonneg {P Q : ℝ[X]} (hdeg : P.natDegree ≤ Q.natDegree)
    (hQ0 : Q ≠ 0) (hlead : 0 < P.coeff Q.natDegree / Q.leadingCoeff)
    (hQnz : ∀ ζ : ℂ, 1 ≤ ‖ζ‖ → aeval ζ Q ≠ 0)
    (hcirc : ∀ θ : ℝ, 0 ≤
      (aeval (Complex.exp (θ * Complex.I)) P * star (aeval (Complex.exp (θ * Complex.I)) Q)).re) :
    ∀ ζ : ℂ, 1 < ‖ζ‖ → 0 < (aeval ζ P / aeval ζ Q).re := by
  let d := Q.natDegree
  let Phat := revPoly d P
  let Qhat := revPoly d Q
  let F : ℂ → ℂ := fun w ↦ aeval w Phat / aeval w Qhat
  have hQhat_nz : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, aeval w Qhat ≠ 0 := by
    intro w hw; rw [Metric.mem_closedBall, dist_zero_right] at hw
    by_cases hw0 : w = 0
    · subst hw0
      have hc : (Qhat.coeff 0 : ℂ) ≠ 0 := by
        simpa [Qhat, coeff_revPoly_le d Q (Nat.zero_le d)] using
          Complex.ofReal_ne_zero.mpr (show Q.coeff d ≠ 0 from leadingCoeff_ne_zero.mpr hQ0)
      simpa [aeval_def, eval₂_at_zero] using hc
    · rw [aeval_revPoly_ne_zero d Q le_rfl hw0]
      refine mul_ne_zero (pow_ne_zero d hw0) (hQnz w⁻¹ ?_)
      rw [norm_inv]; exact (one_le_inv₀ (norm_pos_iff.mpr hw0)).mpr hw
  have hF_diff : DifferentiableOn ℂ F (Metric.closedBall (0 : ℂ) 1) := by
    refine DifferentiableOn.div ?_ ?_ hQhat_nz
    · simp only [aeval_def, eval₂_eq_sum_range]; fun_prop
    · simp only [aeval_def, eval₂_eq_sum_range]; fun_prop
  have hF_dc : DiffContOnCl ℂ F (Metric.ball (0 : ℂ) |(1 : ℝ)|) := by
    rw [abs_one]; rw [← closure_ball (0 : ℂ) one_ne_zero] at hF_diff
    exact hF_diff.diffContOnCl
  have hF0 : (F 0).re = P.coeff Q.natDegree / Q.leadingCoeff := by
    have hP0 : aeval (0 : ℂ) Phat = (P.coeff d : ℂ) := by
      simp [Phat, aeval_def, eval₂_at_zero, coeff_revPoly_le d P (Nat.zero_le d)]
    have hQ0' : aeval (0 : ℂ) Qhat = (Q.leadingCoeff : ℂ) := by
      rw [aeval_def, eval₂_at_zero, coeff_revPoly_le d Q (Nat.zero_le d), Nat.sub_zero]; rfl
    dsimp [F]; rw [hP0, hQ0']; simp [d]
  have hF_sphere : ∀ z ∈ Metric.sphere (0 : ℂ) 1, 0 ≤ (F z).re := by
    intro z hz; rw [Metric.mem_sphere, dist_zero_right] at hz
    have hz_exp : Complex.exp (z.arg * Complex.I) = z := by
      simpa [hz] using Complex.norm_mul_exp_arg_mul_I z
    have hzne : z ≠ 0 := by rw [← hz_exp]; exact Complex.exp_ne_zero _
    have hz_star : z⁻¹ = star z := by
      rw [← hz_exp, Complex.star_def, ← Complex.exp_conj]; simp [← Complex.exp_neg]
    have hFz : F z = star (aeval z P / aeval z Q) := by
      dsimp [F, Phat, Qhat]
      rw [aeval_revPoly_ne_zero d P hdeg hzne, aeval_revPoly_ne_zero d Q le_rfl hzne,
        mul_div_mul_left _ _ (pow_ne_zero d hzne), hz_star, aeval_real_conj, aeval_real_conj,
        Complex.star_def, ← map_div₀ (starRingEnd ℂ)]
    rw [hFz, Complex.star_def, Complex.conj_re, Complex.div_re]
    have hnum_eq : (aeval z P).re * (aeval z Q).re + (aeval z P).im * (aeval z Q).im =
        (aeval z P * star (aeval z Q)).re := by simp
    rw [← add_div, hnum_eq]
    exact div_nonneg (by rw [← hz_exp]; exact hcirc z.arg) (Complex.normSq_nonneg _)
  intro ζ hζ
  let w : ℂ := ζ⁻¹
  have hw_ball : w ∈ Metric.ball (0 : ℂ) |(1 : ℝ)| := by
    rw [abs_one, Metric.mem_ball, dist_zero_right, norm_inv]; exact inv_lt_one_of_one_lt₀ hζ
  have hw0 : w ≠ 0 := inv_ne_zero (norm_pos_iff.mp (by linarith))
  have hFw : F w = aeval ζ P / aeval ζ Q := by
    dsimp [F, Phat, Qhat]
    rw [aeval_revPoly_ne_zero d P hdeg hw0, aeval_revPoly_ne_zero d Q le_rfl hw0,
      mul_div_mul_left _ _ (pow_ne_zero d hw0), inv_inv]
  rw [← hFw]
  have hcont_F_sphere : ContinuousOn F (Metric.sphere (0 : ℂ) 1) :=
    hF_diff.continuousOn.mono Metric.sphere_subset_closedBall
  have hint_F : CircleIntegrable F 0 1 := hcont_F_sphere.circleIntegrable (by norm_num)
  have hint_re : CircleIntegrable (fun z ↦ (F z).re) 0 1 :=
    (Complex.reCLM.continuous.comp_continuousOn hcont_F_sphere).circleIntegrable (by norm_num)
  have hw_nsph : w ∉ Metric.sphere (0 : ℂ) |(1 : ℝ)| := by
    intro hmem
    have hlt : ‖w‖ < 1 := by simpa [abs_one, Metric.mem_ball, dist_zero_right] using hw_ball
    have heq : ‖w‖ = 1 := by simpa [abs_one, Metric.mem_sphere, dist_zero_right] using hmem
    linarith
  have havg0 : Real.circleAverage (fun z ↦ (F z).re) 0 1 = (F 0).re := by
    change Real.circleAverage (Complex.reCLM ∘ F) 0 1 = (F 0).re
    rw [Complex.reCLM.circleAverage_comp_comm hint_F, hF_dc.circleAverage]; rfl
  have havg_w : Real.circleAverage (fun z ↦ poissonKernel 0 w z * (F z).re) 0 1 = (F w).re := by
    have h1 := hF_dc.circleAverage_poissonKernel_smul hw_ball
    have hint_pk : CircleIntegrable (poissonKernel 0 w • F) 0 1 := by
      have hcont_pk : ContinuousOn (poissonKernel 0 w) (Metric.sphere (0 : ℂ) |(1 : ℝ)|) := by
        rw [poissonKernel_eq_re_herglotzRieszKernel]
        exact Complex.reCLM.continuous.comp_continuousOn
          (continuousOn_herglotzRieszKernel_sphere hw_nsph)
      exact hint_F.continuousOn_smul hcont_pk
    have h2 : Real.circleAverage (Complex.reCLM ∘ (poissonKernel 0 w • F)) 0 1 = (F w).re := by
      rw [Complex.reCLM.circleAverage_comp_comm hint_pk]
      simpa [abs_one] using congr_arg Complex.re h1
    simpa [Function.comp_def, Complex.real_smul] using h2
  have hc_pos : 0 < (1 - ‖w‖) / (1 + ‖w‖) := by
    have hw_lt : ‖w‖ < 1 := by simpa [abs_one, Metric.mem_ball, dist_zero_right] using hw_ball
    exact div_pos (sub_pos.mpr hw_lt) (by positivity)
  have hmono : Real.circleAverage (fun z ↦ ((1 - ‖w‖) / (1 + ‖w‖)) * (F z).re) 0 1 ≤
      Real.circleAverage (fun z ↦ poissonKernel 0 w z * (F z).re) 0 1 := by
    refine Real.circleAverage_mono (hint_re.const_mul _) ?_ fun z hz ↦ ?_
    · have hcont_pk : ContinuousOn (fun z ↦ poissonKernel 0 w z * (F z).re)
          (Metric.sphere (0 : ℂ) 1) := by
        rw [poissonKernel_eq_re_herglotzRieszKernel]
        refine (Complex.reCLM.continuous.comp_continuousOn ?_).mul
          (Complex.reCLM.continuous.comp_continuousOn hcont_F_sphere)
        simpa [abs_one] using continuousOn_herglotzRieszKernel_sphere hw_nsph
      exact hcont_pk.circleIntegrable (by norm_num)
    · have hz1 : z ∈ Metric.sphere (0 : ℂ) 1 := by simpa [abs_one] using hz
      have hkern : (1 - ‖w‖) / (1 + ‖w‖) ≤ poissonKernel 0 w z := by
        rw [poissonKernel_eq_re_herglotzRieszKernel]
        simpa [herglotzRieszKernel_def] using
          le_re_herglotzRieszKernel hz1 (by simpa [abs_one] using hw_ball)
      exact mul_le_mul_of_nonneg_right hkern (hF_sphere z hz1)
  rw [havg_w] at hmono
  have hsmul : Real.circleAverage (fun z ↦ ((1 - ‖w‖) / (1 + ‖w‖)) * (F z).re) 0 1 =
      ((1 - ‖w‖) / (1 + ‖w‖)) * (F 0).re := by
    simpa [smul_eq_mul, havg0] using
      (Real.circleAverage_fun_smul (a := (1 - ‖w‖) / (1 + ‖w‖)) (f := fun z ↦ (F z).re)
        (c := (0 : ℂ)) (R := (1 : ℝ)))
  rw [hsmul, hF0] at hmono
  exact lt_of_lt_of_le (mul_pos hc_pos hlead) hmono

end FejerRiesz

end Polynomial
