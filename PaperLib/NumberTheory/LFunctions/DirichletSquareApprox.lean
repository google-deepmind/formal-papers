module

public import PaperLib.NumberTheory.LFunctions.DirichletSquareKernel

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv
import PaperLib.NumberTheory.LFunctions.DirichletBounds

/-!
# Gaussian-Kernel Fourth-Power Reflection for Dirichlet $L$-Functions

This module proves Ramachandra's pointwise Gaussian-kernel fourth-power reflection estimate for
the square $L(s, \chi)^2$ of a primitive complex Dirichlet $L$-function on the critical line
$\mathrm{Re}(s) = 1 / 2$. Using the Cauchy residue shift and functional-equation infrastructure
from `PaperLib.NumberTheory.LFunctions.DirichletSquareKernel`, we shift the Gaussian-weighted
vertical integrals to $\mathrm{Re}(z) = \pm \delta$ with $\delta = (\log(2 X))^{-1}$ and obtain
a uniform pointwise bound on $\|L(1 / 2 + i t, \chi)\|^4$ in terms of Gaussian-weighted $L^2$
averages of truncated divisor Dirichlet polynomials of length $\lfloor X^{1 + \eta} \rfloor_+$.

## Main declarations

* `DirichletCharacter.exists_norm_LFunction_fourth_le_integral_divisorDirichletPoly`: pointwise
  Gaussian-kernel fourth-power reflection bound on $\mathrm{Re}(s) = 1 / 2$ for all primitive
  characters (both $q \ge 3$ and the principal modulus $q = 1$).

## References

* Wei Zhang, *On an exponential sum related to the Möbius function*, arXiv:2204.04613 (2022)
  (source licensed under CC BY 4.0).
-/

public section

open Complex Real Filter Set Finset MeasureTheory
open scoped Topology Interval

namespace DirichletCharacter

private lemma norm_mul4_div_le {z₁ z₂ z₃ z₄ w : ℂ} {b₁ b₂ b₃ b₄ d : ℝ}
    (hd : 0 < d) (h₁ : ‖z₁‖ ≤ b₁) (h₂ : ‖z₂‖ ≤ b₂) (h₃ : ‖z₃‖ ≤ b₃) (h₄ : ‖z₄‖ ≤ b₄)
    (hw : d ≤ ‖w‖) : ‖z₁ * z₂ * z₃ * z₄ / w‖ ≤ b₁ * b₂ * b₃ * b₄ / d := by
  have hb₁ : 0 ≤ b₁ := (norm_nonneg z₁).trans h₁
  have hb₂ : 0 ≤ b₂ := (norm_nonneg z₂).trans h₂
  have hb₃ : 0 ≤ b₃ := (norm_nonneg z₃).trans h₃
  have hb₄ : 0 ≤ b₄ := (norm_nonneg z₄).trans h₄
  rw [norm_div, norm_mul, norm_mul, norm_mul]
  refine div_le_div₀ (by positivity) ?_ hd hw
  exact mul_le_mul (mul_le_mul (mul_le_mul h₁ h₂ (norm_nonneg _) hb₁) h₃ (norm_nonneg _)
    (by positivity)) h₄ (norm_nonneg _) (by positivity)

private noncomputable def killerFactor (q : ℕ) (s z : ℂ) : ℂ :=
  if q = 1 then ((s + z - 1) / (s - 1)) ^ 2 else 1

private noncomputable def entireSqL {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (s z : ℂ) : ℂ :=
  if q = 1 then (riemannZeta₁ (s + z) / (s - 1)) ^ 2 else χ.LFunction (s + z) ^ 2

private lemma differentiable_killerFactor (q : ℕ) (s : ℂ) :
    Differentiable ℂ (killerFactor q s) := by
  by_cases hq1 : q = 1
  · have heq : killerFactor q s = fun z ↦ ((s + z - 1) / (s - 1)) ^ 2 :=
      funext fun _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd hq1 h
    rw [heq]
    exact fun _ ↦ (((differentiableAt_id.const_add s).sub_const 1).div_const (s - 1)).pow 2
  · have heq : killerFactor q s = fun _ ↦ (1 : ℂ) :=
      funext fun _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hq1
    rw [heq]
    exact differentiable_const 1

private lemma differentiable_entireSqL {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (s : ℂ) : Differentiable ℂ (entireSqL χ s) := by
  by_cases hq1 : q = 1
  · have heq : entireSqL χ s = fun z ↦ (riemannZeta₁ (s + z) / (s - 1)) ^ 2 :=
      funext fun _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd hq1 h
    rw [heq]
    exact ((differentiable_riemannZeta₁.comp (differentiable_id.const_add s)).div_const
      (s - 1)).pow 2
  · have heq : entireSqL χ s = fun z ↦ χ.LFunction (s + z) ^ 2 :=
      funext fun _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hq1
    rw [heq]
    have hne : χ ≠ 1 := fun h1 ↦ hq1 <| by
      have hc : χ.conductor = q := hχ; rw [h1, conductor_one] at hc; exact hc.symm
    have hL : Differentiable ℂ χ.LFunction :=
      fun w ↦ (analyticAt_LFunction_of_ne_one hne w).differentiableAt
    exact (hL.comp (differentiable_id.const_add s)).pow 2

private lemma entireSqL_eq_killerFactor_mul {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s z : ℂ} (hs1 : s ≠ 1) (hsz : s + z ≠ 1) :
    entireSqL χ s z = killerFactor q s z * χ.LFunction (s + z) ^ 2 := by
  dsimp [entireSqL, killerFactor]
  split_ifs with hq1
  · subst hq1
    rw [Subsingleton.elim χ 1, LFunction_modOne_eq, riemannZeta_eq_inv_sub_mul hsz]
    have hs_ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    have hsz_ne : s + z - 1 ≠ 0 := sub_ne_zero.mpr hsz
    field_simp [hs_ne, hsz_ne]
  · simp

private lemma norm_killerFactor_le (q : ℕ) {t : ℝ} (hcase : q ≠ 1 ∨ 2 ≤ |t|) (u v : ℝ) :
    ‖killerFactor q ((1 / 2 : ℂ) + (t : ℂ) * I) ((u : ℂ) + (v : ℂ) * I)‖ ≤
      (1 + |u| + |v|) ^ 2 := by
  dsimp [killerFactor]
  split_ifs with hq1
  · have ht2 : 2 ≤ |t| := hcase.resolve_left (not_not.mpr hq1)
    set s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I
    set z : ℂ := (u : ℂ) + (v : ℂ) * I
    have hs_im : 2 ≤ ‖s - 1‖ := by
      have : |t| ≤ ‖s - 1‖ := by simpa [s] using Complex.abs_im_le_norm (s - 1)
      linarith
    have hs_ne : s - 1 ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hs_im; linarith
    have hrew : (s + z - 1) / (s - 1) = 1 + z / (s - 1) := by field_simp [hs_ne]; ring
    have hz_norm : ‖z‖ ≤ |u| + |v| := by simpa [z] using Complex.norm_le_abs_re_add_abs_im z
    rw [hrew, norm_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    calc ‖1 + z / (s - 1)‖ ≤ 1 + ‖z‖ / ‖s - 1‖ := by
          simpa [norm_div] using norm_add_le (1 : ℂ) (z / (s - 1))
      _ ≤ 1 + (|u| + |v|) / 2 :=
          add_le_add_right (div_le_div₀ (by positivity) hz_norm two_pos hs_im) 1
      _ ≤ 1 + |u| + |v| := by linarith [abs_nonneg u, abs_nonneg v]
  · rw [norm_one]; exact one_le_pow₀ (by linarith [abs_nonneg u, abs_nonneg v])

private lemma exists_norm_entireSqL_le_poly {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) {t A : ℝ} (hcase : q ≠ 1 ∨ 2 ≤ |t|) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ K : ℕ, ∀ u ∈ Set.Icc (-A) A, ∀ v : ℝ,
      ‖entireSqL χ ((1 / 2 : ℂ) + (t : ℂ) * I) ((u : ℂ) + (v : ℂ) * I)‖ ≤
        C * (1 + |v|) ^ K := by
  set s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I
  by_cases hq1 : q = 1
  · have ht2 : 2 ≤ |t| := hcase.resolve_left (not_not.mpr hq1)
    have hs_im : 2 ≤ ‖s - 1‖ := by
      have : |t| ≤ ‖s - 1‖ := by simpa [s] using Complex.abs_im_le_norm (s - 1)
      linarith
    obtain ⟨C₁, A₁, hC₁, _, hstrip⟩ :=
      RiemannZeta.exists_norm_riemannZeta₁_le_on_strip (1 / 2 - A) (1 / 2 + A)
    set K₁ : ℕ := ⌈A₁⌉₊
    refine ⟨(C₁ * (2 + |t|) ^ K₁) ^ 2, by positivity, K₁ * 2, fun u hu v ↦ ?_⟩
    set w : ℂ := s + ((u : ℂ) + (v : ℂ) * I)
    have hw_im : 2 + |w.im| ≤ (2 + |t|) * (1 + |v|) := by
      have : |w.im| ≤ |t| + |v| := by simpa [w, s] using abs_add_le t v
      nlinarith [abs_nonneg t, abs_nonneg v]
    have hbd1 : ‖riemannZeta₁ w / (s - 1)‖ ≤ C₁ * (2 + |t|) ^ K₁ * (1 + |v|) ^ K₁ := by
      rw [norm_div]
      calc ‖riemannZeta₁ w‖ / ‖s - 1‖ ≤ ‖riemannZeta₁ w‖ / 1 :=
            div_le_div_of_nonneg_left (norm_nonneg _) zero_lt_one (by linarith)
        _ ≤ C₁ * (2 + |w.im|) ^ A₁ := by
            rw [div_one]; exact hstrip w (by simp [w, s]; linarith [hu.1])
              (by simp [w, s]; linarith [hu.2])
        _ ≤ C₁ * (2 + |w.im|) ^ (K₁ : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg w.im]) (Nat.le_ceil A₁))
              hC₁.le
        _ ≤ C₁ * ((2 + |t|) * (1 + |v|)) ^ K₁ := by
            rw [Real.rpow_natCast]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) hw_im K₁) hC₁.le
        _ = C₁ * (2 + |t|) ^ K₁ * (1 + |v|) ^ K₁ := by rw [mul_pow]; ring
    simp only [entireSqL, hq1, ↓reduceIte, norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) hbd1 2).trans_eq (by rw [mul_pow, ← pow_mul])
  · have hne : χ ≠ 1 := fun h1 ↦ hq1 <| by
      have hc : χ.conductor = q := hχ; rw [h1, conductor_one] at hc; exact hc.symm
    obtain ⟨C₂, A₂, B₂, hC₂, _, _, hstrip⟩ :=
      exists_norm_LFunction_le_on_strip (1 / 2 - A) (1 / 2 + A)
    set K₂ : ℕ := ⌈B₂⌉₊
    refine ⟨(C₂ * (q : ℝ) ^ A₂ * (|t| + 4) ^ K₂) ^ 2, by positivity, K₂ * 2, fun u hu v ↦ ?_⟩
    set w : ℂ := s + ((u : ℂ) + (v : ℂ) * I)
    have hw_im : |w.im| + 4 ≤ (|t| + 4) * (1 + |v|) := by
      have : |w.im| ≤ |t| + |v| := by simpa [w, s] using abs_add_le t v
      nlinarith [abs_nonneg t, abs_nonneg v]
    have hbd2 : ‖χ.LFunction w‖ ≤ C₂ * (q : ℝ) ^ A₂ * (|t| + 4) ^ K₂ * (1 + |v|) ^ K₂ := by
      calc ‖χ.LFunction w‖ ≤ C₂ * (q : ℝ) ^ A₂ * (|w.im| + 4) ^ B₂ :=
            hstrip χ hχ hne w (by simp [w, s]; linarith [hu.1]) (by simp [w, s]; linarith [hu.2])
        _ ≤ C₂ * (q : ℝ) ^ A₂ * (|w.im| + 4) ^ (K₂ : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg w.im]) (Nat.le_ceil B₂))
              (by positivity)
        _ ≤ C₂ * (q : ℝ) ^ A₂ * ((|t| + 4) * (1 + |v|)) ^ K₂ := by
            rw [Real.rpow_natCast]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) hw_im K₂) (by positivity)
        _ = C₂ * (q : ℝ) ^ A₂ * (|t| + 4) ^ K₂ * (1 + |v|) ^ K₂ := by rw [mul_pow]; ring
    simp only [entireSqL, hq1, ↓reduceIte, norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) hbd2 2).trans_eq (by rw [mul_pow, ← pow_mul])

private lemma norm_right_contour_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {η t X δ : ℝ} (hη : 0 < η) (hX_ge2 : 2 ≤ X) (hδ_pos : 0 < δ) (hδ_lt : δ < 1 / 2)
    (hXδ_le : X ^ δ ≤ Real.exp 1) (hcase : q ≠ 1 ∨ 2 ≤ |t|)
    (hfull_int : Integrable (fun v : ℝ ↦
      entireSqL χ ((1 / 2 : ℂ) + (t : ℂ) * I) (((((⌈2 / η⌉₊ + 2 : ℕ) : ℝ)) : ℂ) + (v : ℂ) * I) *
        (X : ℂ) ^ (((((⌈2 / η⌉₊ + 2 : ℕ) : ℝ)) : ℂ) + (v : ℂ) * I) *
        Complex.exp ((((((⌈2 / η⌉₊ + 2 : ℕ) : ℝ)) : ℂ) + (v : ℂ) * I) ^ 2) /
        (((((⌈2 / η⌉₊ + 2 : ℕ) : ℝ)) : ℂ) + (v : ℂ) * I)) volume)
    (hδ_eq : δ = (Real.log (2 * X))⁻¹) :
    let A : ℝ := ((⌈2 / η⌉₊ + 2 : ℕ) : ℝ)
    let M : ℕ := ⌊X ^ (1 + η)⌋₊
    let C_tail : ℝ := Nat.divisorRpowBoundConst (1 / 2) * (2 : ℝ) ^ (A - 1)
    let G₂ : ℝ := (2 * ((2 : ℝ) + 1)) ^ 2 * Real.exp 1
    let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I
    ‖∫ v : ℝ, entireSqL χ s ((A : ℂ) + (v : ℂ) * I) * (X : ℂ) ^ ((A : ℂ) + (v : ℂ) * I) *
        Complex.exp (((A : ℂ) + (v : ℂ) * I) ^ 2) / ((A : ℂ) + (v : ℂ) * I)‖ ≤
      (4 * Real.exp 2 * G₂) * Real.log (2 * X) *
          (∫ v : ℝ, Real.exp (-|v|) *
            ‖divisorDirichletPoly χ M (((1 / 2 + δ : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * I)‖) +
        2 * ((1 + A) ^ 2 * C_tail * Real.exp (A ^ 2) * G₂) := by
  intro A M C_tail G₂ s
  have hA_ge2 : (2 : ℝ) ≤ A := by dsimp [A]; exact_mod_cast Nat.le_add_left 2 ⌈2 / η⌉₊
  have hA_pos : 0 < A := by linarith
  have hX_pos : 0 < X := by linarith
  have hX_ne0 : (X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hX_pos.ne'
  have hs1 : s ≠ 1 := fun h ↦ by
    have : (1 / 2 : ℝ) = 1 := by simpa [s] using congrArg Complex.re h
    norm_num at this
  have hC_tail_nn : 0 ≤ C_tail :=
    mul_nonneg (Nat.divisorRpowBoundConst_pos (by norm_num)).le (by positivity)
  set B_dp : ℝ := ∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ) * max 1 ((n : ℝ) ^ (-(1 / 2 + δ)))
  have hB_dp_nn : 0 ≤ B_dp := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hkf_A : ∀ (σ : ℝ), |σ| ≤ A → ∀ v : ℝ,
      ‖killerFactor q s ((σ : ℂ) + (v : ℂ) * I)‖ ≤ (1 + A) ^ 2 * (1 + |v|) ^ 2 :=
    fun σ hσ v ↦ (norm_killerFactor_le q hcase σ v).trans <| by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by nlinarith [abs_nonneg v]) 2
  have hkf_δ' : ∀ v : ℝ, ‖killerFactor q s ((δ : ℂ) + (v : ℂ) * I)‖ ≤ 4 * (1 + |v|) ^ 2 :=
    fun v ↦ (norm_killerFactor_le q hcase δ v).trans <| by
      rw [abs_of_pos hδ_pos, show (4 : ℝ) * (1 + |v|) ^ 2 = (2 * (1 + |v|)) ^ 2 by ring]
      exact pow_le_pow_left₀ (by positivity) (by nlinarith [abs_nonneg v]) 2
  set poly_R : ℂ → ℂ := fun w ↦ killerFactor q s w * divisorDirichletPoly χ M (s + w) *
    (X : ℂ) ^ w * Complex.exp (w ^ 2) / w
  have hpR_diff : DifferentiableOn ℂ poly_R {w : ℂ | δ ≤ w.re ∧ w.re ≤ A} := fun w hw ↦ by
    have hw0 : w ≠ 0 := by rintro rfl; simp only [Set.mem_ofPred_eq, zero_re] at hw; linarith [hw.1]
    exact (((((differentiable_killerFactor q s w).mul
      ((differentiable_divisorDirichletPoly χ M).comp (differentiable_id.const_add s) w)).mul
      (differentiableAt_id.const_cpow (Or.inl hX_ne0))).mul
      ((differentiableAt_id.pow 2).cexp)).div differentiableAt_id hw0).differentiableWithinAt
  set C_pR : ℝ := (1 + A) ^ 2 * B_dp * X ^ A * Real.exp (A ^ 2) / δ
  have hC_pR : 0 ≤ C_pR :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hB_dp_nn) (by positivity))
      (Real.exp_pos _).le) hδ_pos.le
  have hpR_bd : ∀ u ∈ Set.Icc δ A, ∀ v : ℝ,
      ‖poly_R ((u : ℂ) + (v : ℂ) * I)‖ ≤ C_pR * (1 + |v|) ^ 2 * Real.exp (-(v ^ 2)) :=
    fun u hu v ↦ by
      have hu0 : 0 < u := lt_of_lt_of_le hδ_pos hu.1
      have hre_dp : 1 / 2 + δ ≤ (s + ((u : ℂ) + (v : ℂ) * I)).re := by
        have : (s + ((u : ℂ) + (v : ℂ) * I)).re = 1 / 2 + u := by simp [s]
        linarith [hu.1]
      have hre_X : ‖(X : ℂ) ^ ((u : ℂ) + (v : ℂ) * I)‖ ≤ X ^ A := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hX_pos]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by simpa using hu.2)
      have hre_cexp : ‖Complex.exp (((u : ℂ) + (v : ℂ) * I) ^ 2)‖ ≤
          Real.exp (A ^ 2) * Real.exp (-(v ^ 2)) := by
        rw [Complex.norm_cexp_sq_add_mul_I]
        have hu2 : u ^ 2 ≤ A ^ 2 := by
          rw [sq_le_sq, abs_of_pos hu0, abs_of_pos hA_pos]; exact hu.2
        gcongr
      have hre_den : δ ≤ ‖(u : ℂ) + (v : ℂ) * I‖ := by
        have hre_u : ((u : ℂ) + (v : ℂ) * I).re = u := by simp
        have hle := Complex.abs_re_le_norm ((u : ℂ) + (v : ℂ) * I)
        rw [hre_u, abs_of_pos hu0] at hle
        exact hu.1.trans hle
      have hdp : ‖divisorDirichletPoly χ M (s + ((u : ℂ) + (v : ℂ) * I))‖ ≤ B_dp :=
        norm_divisorDirichletPoly_le_const χ M (a := 1 / 2 + δ) hre_dp
      refine (norm_mul4_div_le hδ_pos (hkf_A u (by rw [abs_of_pos hu0]; exact hu.2) v)
        hdp hre_X hre_cexp hre_den).trans_eq ?_
      dsimp [C_pR]; ring
  have hpR_shift := Complex.vertical_integral_eq_of_gaussian_strip (by linarith : δ ≤ A) hpR_diff
    hC_pR hpR_bd
  have hpR_intA := Complex.integrable_vertical_of_gaussian_strip hpR_diff.continuousOn
    hC_pR hpR_bd ⟨by linarith, le_rfl⟩
  have htri : ‖∫ v : ℝ, entireSqL χ s ((A : ℂ) + (v : ℂ) * I) * (X : ℂ) ^ ((A : ℂ) + (v : ℂ) * I) *
        Complex.exp (((A : ℂ) + (v : ℂ) * I) ^ 2) / ((A : ℂ) + (v : ℂ) * I)‖ ≤
      ‖∫ v : ℝ, poly_R ((δ : ℂ) + (v : ℂ) * I)‖ +
        ‖∫ v : ℝ, (entireSqL χ s ((A : ℂ) + (v : ℂ) * I) * (X : ℂ) ^ ((A : ℂ) + (v : ℂ) * I) *
          Complex.exp (((A : ℂ) + (v : ℂ) * I) ^ 2) / ((A : ℂ) + (v : ℂ) * I) -
          poly_R ((A : ℂ) + (v : ℂ) * I))‖ := by
    have heq : (∫ v : ℝ, entireSqL χ s ((A : ℂ) + (v : ℂ) * I) *
          (X : ℂ) ^ ((A : ℂ) + (v : ℂ) * I) * Complex.exp (((A : ℂ) + (v : ℂ) * I) ^ 2) /
          ((A : ℂ) + (v : ℂ) * I)) =
        (∫ v : ℝ, poly_R ((δ : ℂ) + (v : ℂ) * I)) +
          ∫ v : ℝ, (entireSqL χ s ((A : ℂ) + (v : ℂ) * I) * (X : ℂ) ^ ((A : ℂ) + (v : ℂ) * I) *
            Complex.exp (((A : ℂ) + (v : ℂ) * I) ^ 2) / ((A : ℂ) + (v : ℂ) * I) -
            poly_R ((A : ℂ) + (v : ℂ) * I)) := by
      rw [hpR_shift, integral_sub hfull_int hpR_intA]; ring
    rw [heq]; exact norm_add_le _ _
  have hint_g1 : Integrable (fun v : ℝ ↦ Real.exp (-|v|) *
      ‖divisorDirichletPoly χ M (((1 / 2 + δ : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * I)‖) volume :=
    (Real.integrable_exp_neg_abs.const_mul B_dp).mono'
      ((Real.continuous_exp.comp continuous_abs.neg).mul
        (((continuous_divisorDirichletPoly χ M).comp (by fun_prop)).norm)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun v ↦ by
        rw [Real.norm_of_nonneg (by positivity), mul_comm B_dp]
        exact mul_le_mul_of_nonneg_left
          (norm_divisorDirichletPoly_le_const χ M (a := 1 / 2 + δ) (by simp))
          (Real.exp_pos _).le)
  have hpR_δ : ‖∫ v : ℝ, poly_R ((δ : ℂ) + (v : ℂ) * I)‖ ≤
      (4 * Real.exp 2 * G₂) * Real.log (2 * X) * ∫ v : ℝ, Real.exp (-|v|) *
        ‖divisorDirichletPoly χ M (((1 / 2 + δ : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * I)‖ := by
    refine (norm_integral_le_of_norm_le
      (hint_g1.const_mul ((4 * Real.exp 2 * G₂) * Real.log (2 * X)))
      (Filter.Eventually.of_forall fun v ↦ ?_)).trans_eq (integral_const_mul _ _)
    have hsw : s + ((δ : ℂ) + (v : ℂ) * I) =
        ((1 / 2 + δ : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * I := by simp [s]; ring
    set D : ℝ := ‖divisorDirichletPoly χ M (((1 / 2 + δ : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * I)‖
    have hD_nn : 0 ≤ D := norm_nonneg _
    have hcexp_le : ‖Complex.exp (((δ : ℂ) + (v : ℂ) * I) ^ 2)‖ ≤
        Real.exp 1 * Real.exp (-(v ^ 2)) := by
      rw [Complex.norm_cexp_sq_add_mul_I]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)
    have hX_le : ‖(X : ℂ) ^ ((δ : ℂ) + (v : ℂ) * I)‖ ≤ Real.exp 1 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hX_pos]; simpa using hXδ_le
    have hden_le : δ ≤ ‖(δ : ℂ) + (v : ℂ) * I‖ := by
      simpa [abs_of_pos hδ_pos] using Complex.abs_re_le_norm ((δ : ℂ) + (v : ℂ) * I)
    dsimp [poly_R]; rw [hsw]
    have h1 := norm_mul4_div_le hδ_pos (hkf_δ' v) (le_rfl : D ≤ D) hX_le hcexp_le hden_le
    have hg2 : (1 + |v|) ^ 2 * Real.exp (-(v ^ 2)) ≤ G₂ * Real.exp (-|v|) := by
      simpa [G₂] using Real.pow_one_add_abs_mul_exp_neg_sq_le 2 v
    have hlog_nn : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
    have hexp2 : Real.exp 1 * Real.exp 1 = Real.exp 2 := by
      rw [← Real.exp_add, one_add_one_eq_two]
    calc ‖killerFactor q s ((δ : ℂ) + (v : ℂ) * I) *
          divisorDirichletPoly χ M (((1 / 2 + δ : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * I) *
          (X : ℂ) ^ ((δ : ℂ) + (v : ℂ) * I) * Complex.exp (((δ : ℂ) + (v : ℂ) * I) ^ 2) /
          ((δ : ℂ) + (v : ℂ) * I)‖
        ≤ 4 * (1 + |v|) ^ 2 * D * Real.exp 1 * (Real.exp 1 * Real.exp (-(v ^ 2))) / δ := h1
      _ = 4 * (Real.exp 1 * Real.exp 1) * δ⁻¹ * D * ((1 + |v|) ^ 2 * Real.exp (-(v ^ 2))) := by
          rw [div_eq_mul_inv]; ring
      _ ≤ 4 * Real.exp 2 * Real.log (2 * X) * D * (G₂ * Real.exp (-|v|)) := by
          rw [hexp2, hδ_eq, inv_inv]
          exact mul_le_mul_of_nonneg_left hg2 (by positivity)
      _ = (4 * Real.exp 2 * G₂) * Real.log (2 * X) * (Real.exp (-|v|) * D) := by ring
  have hrem_R : ‖∫ v : ℝ, (entireSqL χ s ((A : ℂ) + (v : ℂ) * I) *
        (X : ℂ) ^ ((A : ℂ) + (v : ℂ) * I) * Complex.exp (((A : ℂ) + (v : ℂ) * I) ^ 2) /
        ((A : ℂ) + (v : ℂ) * I) - poly_R ((A : ℂ) + (v : ℂ) * I))‖ ≤
      2 * ((1 + A) ^ 2 * C_tail * Real.exp (A ^ 2) * G₂) := by
    set B_rR : ℝ := (1 + A) ^ 2 * C_tail * Real.exp (A ^ 2) * G₂
    have hB_rR_nn : 0 ≤ B_rR := by dsimp [B_rR, G₂]; positivity
    refine (norm_integral_le_of_norm_le (Real.integrable_exp_neg_abs.const_mul B_rR)
      (Filter.Eventually.of_forall fun v ↦ ?_)).trans ?_
    · set z : ℂ := (A : ℂ) + (v : ℂ) * I
      have hsz_re : (s + z).re = 1 / 2 + A := by simp [s, z]
      have hsz_ne1 : s + z ≠ 1 := fun h1 ↦ by rw [h1, one_re] at hsz_re; linarith
      have hLsq := LFunction_sq_eq_divisorDirichletPoly_add_tail χ M (z := s + z) (by linarith)
      have hdiff : entireSqL χ s z * (X : ℂ) ^ z * Complex.exp (z ^ 2) / z - poly_R z =
          killerFactor q s z *
            ((χ.LFunction (s + z) ^ 2 - divisorDirichletPoly χ M (s + z)) * (X : ℂ) ^ z) *
            (1 : ℂ) * Complex.exp (z ^ 2) / z := by
        dsimp [poly_R]
        rw [entireSqL_eq_killerFactor_mul χ hs1 hsz_ne1]
        ring
      have hsub_eq : χ.LFunction (s + z) ^ 2 - divisorDirichletPoly χ M (s + z) =
          ∑' k : ℕ, (((M + 1 + k).divisors.card : ℝ) : ℂ) * χ (M + 1 + k) *
            ((M + 1 + k : ℕ) : ℂ) ^ (-(s + z)) := by
        rw [hLsq, add_sub_cancel_left]
      rw [hdiff, hsub_eq]
      have hz_re : z.re = A := by simp [z]
      have htail : ‖(∑' k : ℕ, (((M + 1 + k).divisors.card : ℝ) : ℂ) * χ (M + 1 + k) *
          ((M + 1 + k : ℕ) : ℂ) ^ (-(s + z))) * (X : ℂ) ^ z‖ ≤ C_tail := by
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hX_pos, hz_re]
        exact norm_divisor_tail_mul_rpow_le hη hX_ge2 χ hsz_re
      have hz1 : (1 : ℝ) ≤ ‖z‖ := by
        have : A ≤ ‖z‖ := by simpa [z, abs_of_pos hA_pos] using Complex.abs_re_le_norm z
        linarith
      have h1 := norm_mul4_div_le zero_lt_one (hkf_A A (by rw [abs_of_pos hA_pos]) v) htail
        (le_of_eq norm_one : ‖(1 : ℂ)‖ ≤ 1)
        (le_of_eq (Complex.norm_cexp_sq_add_mul_I A v)) hz1
      have hg2 : (1 + |v|) ^ 2 * Real.exp (-(v ^ 2)) ≤ G₂ * Real.exp (-|v|) := by
        simpa [G₂] using Real.pow_one_add_abs_mul_exp_neg_sq_le 2 v
      calc ‖killerFactor q s z *
            ((∑' k : ℕ, (((M + 1 + k).divisors.card : ℝ) : ℂ) * χ (M + 1 + k) *
              ((M + 1 + k : ℕ) : ℂ) ^ (-(s + z))) * (X : ℂ) ^ z) *
            (1 : ℂ) * Complex.exp (z ^ 2) / z‖
          ≤ (1 + A) ^ 2 * (1 + |v|) ^ 2 * C_tail * 1 *
              (Real.exp (A ^ 2) * Real.exp (-(v ^ 2))) / 1 := h1
        _ = (1 + A) ^ 2 * C_tail * Real.exp (A ^ 2) *
              ((1 + |v|) ^ 2 * Real.exp (-(v ^ 2))) := by ring
        _ ≤ (1 + A) ^ 2 * C_tail * Real.exp (A ^ 2) * (G₂ * Real.exp (-|v|)) :=
            mul_le_mul_of_nonneg_left hg2 (by positivity)
        _ = B_rR * Real.exp (-|v|) := by dsimp [B_rR]; ring
    · rw [integral_const_mul]
      exact (mul_le_mul_of_nonneg_left Real.integral_exp_neg_abs_le hB_rR_nn).trans_eq
        (mul_comm _ _)
  linarith

private lemma norm_left_contour_le {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) {η T t X δ C_archA C_arch1 : ℝ} (hη : 0 < η) (hT : 1 ≤ T)
    (ht : |t| ≤ T) (hX_ge5 : 5 ≤ X) (hX_eq : X = (q : ℝ) * (T + 4))
    (hδ_pos : 0 < δ) (hδ_lt : δ < 1 / 2) (hXδ_le : X ^ δ ≤ Real.exp 1)
    (hcase : q ≠ 1 ∨ 2 ≤ |t|) (hC_archA : 0 < C_archA) (hC_arch1 : 0 < C_arch1)
    (harchA : ∀ u : ℂ, 1 / 2 ≤ u.re → u.re ≤ 1 / 2 + ((⌈2 / η⌉₊ + 2 : ℕ) : ℝ) →
      ‖archFactorSq χ u‖ ≤ C_archA * ((q : ℝ) * (1 + |u.im|)) ^ (2 * (u.re - 1 / 2)))
    (harch1 : ∀ u : ℂ, 1 / 2 ≤ u.re → u.re ≤ 1 →
      ‖archFactorSq χ u‖ ≤ C_arch1 * ((q : ℝ) * (1 + |u.im|)) ^ (2 * (u.re - 1 / 2)))
    (hfull_int : Integrable (fun v : ℝ ↦
      entireSqL χ ((1 / 2 : ℂ) + (t : ℂ) * I)
        (((-((⌈2 / η⌉₊ + 2 : ℕ) : ℝ) : ℝ) : ℂ) + (v : ℂ) * I) *
        (X : ℂ) ^ (((-((⌈2 / η⌉₊ + 2 : ℕ) : ℝ) : ℝ) : ℂ) + (v : ℂ) * I) *
        Complex.exp ((((-((⌈2 / η⌉₊ + 2 : ℕ) : ℝ) : ℝ) : ℂ) + (v : ℂ) * I) ^ 2) /
        (((-((⌈2 / η⌉₊ + 2 : ℕ) : ℝ) : ℝ) : ℂ) + (v : ℂ) * I)) volume)
    (hδ_eq : δ = (Real.log (2 * X))⁻¹) :
    let N_A : ℕ := ⌈2 / η⌉₊ + 2
    let A : ℝ := (N_A : ℝ)
    let M : ℕ := ⌊X ^ (1 + η)⌋₊
    let C_tail : ℝ := Nat.divisorRpowBoundConst (1 / 2) * (2 : ℝ) ^ (A - 1)
    let G₃ : ℝ := (2 * ((3 : ℝ) + 1)) ^ 3 * Real.exp 1
    let K_L : ℕ := 2 * N_A + 2
    let G_L : ℝ := (2 * ((K_L : ℝ) + 1)) ^ K_L * Real.exp 1
    let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I
    ‖∫ v : ℝ, entireSqL χ s (((-A : ℝ) : ℂ) + (v : ℂ) * I) *
        (X : ℂ) ^ (((-A : ℝ) : ℂ) + (v : ℂ) * I) *
        Complex.exp ((((-A : ℝ) : ℂ) + (v : ℂ) * I) ^ 2) / (((-A : ℝ) : ℂ) + (v : ℂ) * I)‖ ≤
      (4 * C_arch1 * Real.exp 3 * G₃) * Real.log (2 * X) *
          (∫ v : ℝ, Real.exp (-|v|) *
            ‖divisorDirichletPoly χ⁻¹ M (((1 / 2 + δ : ℝ) : ℂ) + ((-(t + v) : ℝ) : ℂ) * I)‖) +
        2 * ((1 + A) ^ 2 * C_archA * C_tail * Real.exp (A ^ 2) * G_L) := by
  intro N_A A M C_tail G₃ K_L G_L s
  have hA_ge2 : (2 : ℝ) ≤ A := by dsimp [A, N_A]; exact_mod_cast Nat.le_add_left 2 ⌈2 / η⌉₊
  have hA_pos : 0 < A := by linarith
  have hX_pos : 0 < X := by linarith
  have hX_ne0 : (X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hX_pos.ne'
  have hs1 : s ≠ 1 := fun h ↦ by
    have : (1 / 2 : ℝ) = 1 := by simpa [s] using congrArg Complex.re h
    norm_num at this
  have hC_tail_nn : 0 ≤ C_tail :=
    mul_nonneg (Nat.divisorRpowBoundConst_pos (by norm_num)).le (by positivity)
  set B_dp : ℝ := ∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ) * max 1 ((n : ℝ) ^ (-(1 / 2 + δ)))
  have hB_dp_nn : 0 ≤ B_dp := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hkf_A : ∀ (σ : ℝ), |σ| ≤ A → ∀ v : ℝ,
      ‖killerFactor q s ((σ : ℂ) + (v : ℂ) * I)‖ ≤ (1 + A) ^ 2 * (1 + |v|) ^ 2 :=
    fun σ hσ v ↦ (norm_killerFactor_le q hcase σ v).trans <| by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by nlinarith [abs_nonneg v]) 2
  have hkf_δ : ∀ v : ℝ, ‖killerFactor q s (((-δ : ℝ) : ℂ) + (v : ℂ) * I)‖ ≤ 4 * (1 + |v|) ^ 2 :=
    fun v ↦ (norm_killerFactor_le q hcase (-δ) v).trans <| by
      rw [abs_neg, abs_of_pos hδ_pos, show (4 : ℝ) * (1 + |v|) ^ 2 = (2 * (1 + |v|)) ^ 2 by ring]
      exact pow_le_pow_left₀ (by positivity) (by nlinarith [abs_nonneg v]) 2
  have hqt_le_X : ∀ v : ℝ, (q : ℝ) * (1 + |-(t + v)|) ≤ X * (1 + |v|) := fun v ↦ by
    rw [abs_neg]
    have htv : 1 + |t + v| ≤ (T + 4) * (1 + |v|) := by
      have := abs_add_le t v; nlinarith [abs_nonneg v]
    exact (mul_le_mul_of_nonneg_left htv (by positivity)).trans_eq (by rw [← mul_assoc, ← hX_eq])
  set poly_L : ℂ → ℂ := fun w ↦ (killerFactor q s w * archFactorSq χ (1 - s - w)) *
    divisorDirichletPoly χ⁻¹ M (1 - s - w) * (X : ℂ) ^ w * Complex.exp (w ^ 2) / w
  have hpL_diff : DifferentiableOn ℂ poly_L {w : ℂ | -A ≤ w.re ∧ w.re ≤ -δ} := fun w hw ↦ by
    have hw0 : w ≠ 0 := by rintro rfl; simp only [Set.mem_ofPred_eq, zero_re] at hw; linarith [hw.2]
    have hu_pos : 0 < (1 - s - w).re := by simp [s]; linarith [hw.2]
    have harch_w : DifferentiableAt ℂ (fun z ↦ archFactorSq χ (1 - s - z)) w :=
      ((differentiableOn_archFactorSq χ).differentiableAt
        (IsOpen.mem_nhds (isOpen_lt continuous_const Complex.continuous_re) hu_pos)).comp w
        ((differentiableAt_const (1 - s)).sub differentiableAt_id)
    exact ((((((differentiable_killerFactor q s w).mul harch_w).mul
      ((differentiable_divisorDirichletPoly χ⁻¹ M).comp
      ((differentiable_const (1 - s)).sub differentiable_id) w)).mul
      (differentiableAt_id.const_cpow (Or.inl hX_ne0))).mul
      ((differentiableAt_id.pow 2).cexp)).div differentiableAt_id hw0).differentiableWithinAt
  have harch_u : ∀ u ∈ Set.Icc (-A) (-δ), ∀ v : ℝ,
      ‖archFactorSq χ (1 - s - ((u : ℂ) + (v : ℂ) * I))‖ ≤
        C_archA * X ^ (2 * A) * (1 + |v|) ^ (2 * N_A) := fun u hu v ↦ by
    set u_w : ℂ := 1 - s - ((u : ℂ) + (v : ℂ) * I)
    have hb := harchA u_w (by simp [u_w, s]; linarith [hu.2])
      (by simp [u_w, s]; dsimp [A, N_A] at hu; push_cast at hu; linarith [hu.1])
    have hre : 2 * (u_w.re - 1 / 2) = -2 * u := by simp [u_w, s]; ring
    have him : u_w.im = -(t + v) := by simp [u_w, s]; ring
    rw [hre, him] at hb
    refine hb.trans ?_
    have h1 : C_archA * ((q : ℝ) * (1 + |-(t + v)|)) ^ (-2 * u) ≤
        C_archA * (X * (1 + |v|)) ^ (-2 * u) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (hqt_le_X v) (by linarith [hu.2])) hC_archA.le
    have hX1 : 1 ≤ X * (1 + |v|) := by nlinarith [abs_nonneg v]
    have h2 : C_archA * (X * (1 + |v|)) ^ (-2 * u) ≤
        C_archA * (X * (1 + |v|)) ^ ((2 * N_A : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hX1 (by push_cast; dsimp [A] at hu; linarith [hu.1]))
        hC_archA.le
    refine (h1.trans h2).trans_eq ?_
    rw [Real.rpow_natCast, mul_pow, ← Real.rpow_natCast]; push_cast; dsimp [A]; ring
  set C_pL : ℝ := (1 + A) ^ 2 * (C_archA * X ^ (2 * A)) * B_dp * Real.exp (A ^ 2) / δ
  have hC_pL : 0 ≤ C_pL :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (by positivity))
      hB_dp_nn) (Real.exp_pos _).le) hδ_pos.le
  have hpL_bd : ∀ u ∈ Set.Icc (-A) (-δ), ∀ v : ℝ,
      ‖poly_L ((u : ℂ) + (v : ℂ) * I)‖ ≤ C_pL * (1 + |v|) ^ K_L * Real.exp (-(v ^ 2)) :=
    fun u hu v ↦ by
      have hu_neg : u < 0 := lt_of_le_of_lt hu.2 (by linarith)
      have hka : ‖killerFactor q s ((u : ℂ) + (v : ℂ) * I) *
          archFactorSq χ (1 - s - ((u : ℂ) + (v : ℂ) * I))‖ ≤
          ((1 + A) ^ 2 * (C_archA * X ^ (2 * A))) * (1 + |v|) ^ K_L := by
        rw [norm_mul]
        refine (mul_le_mul (hkf_A u (by rw [abs_of_neg hu_neg]; linarith [hu.1]) v)
          (harch_u u hu v) (norm_nonneg _) (by positivity)).trans_eq ?_
        dsimp [K_L]; rw [pow_add]; ring
      have hre_dp : 1 / 2 + δ ≤ (1 - s - ((u : ℂ) + (v : ℂ) * I)).re := by
        have : (1 - s - ((u : ℂ) + (v : ℂ) * I)).re = 1 / 2 - u := by simp [s]; ring
        linarith [hu.2]
      have hdp : ‖divisorDirichletPoly χ⁻¹ M (1 - s - ((u : ℂ) + (v : ℂ) * I))‖ ≤ B_dp :=
        norm_divisorDirichletPoly_le_const χ⁻¹ M (a := 1 / 2 + δ) hre_dp
      have hX_le : ‖(X : ℂ) ^ ((u : ℂ) + (v : ℂ) * I)‖ ≤ 1 := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hX_pos]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by simp; linarith)
      have hcexp_le : ‖Complex.exp (((u : ℂ) + (v : ℂ) * I) ^ 2)‖ ≤
          Real.exp (A ^ 2) * Real.exp (-(v ^ 2)) := by
        rw [Complex.norm_cexp_sq_add_mul_I]
        have : u ^ 2 ≤ A ^ 2 := by
          rw [sq_le_sq, abs_of_pos hA_pos]; exact abs_le.mpr ⟨hu.1, by linarith⟩
        gcongr
      have hden : δ ≤ ‖(u : ℂ) + (v : ℂ) * I‖ := by
        have hre_u : ((u : ℂ) + (v : ℂ) * I).re = u := by simp
        have hle := Complex.abs_re_le_norm ((u : ℂ) + (v : ℂ) * I)
        rw [hre_u, abs_of_neg hu_neg] at hle
        linarith [hu.2]
      refine (norm_mul4_div_le hδ_pos hka hdp hX_le hcexp_le hden).trans_eq ?_
      dsimp [C_pL]; ring
  have hpL_shift := Complex.vertical_integral_eq_of_gaussian_strip (by linarith : -A ≤ -δ) hpL_diff
    hC_pL hpL_bd
  have hpL_intA := Complex.integrable_vertical_of_gaussian_strip hpL_diff.continuousOn
    hC_pL hpL_bd ⟨le_rfl, by linarith⟩
  have htri : ‖∫ v : ℝ, entireSqL χ s (((-A : ℝ) : ℂ) + (v : ℂ) * I) *
        (X : ℂ) ^ (((-A : ℝ) : ℂ) + (v : ℂ) * I) *
        Complex.exp ((((-A : ℝ) : ℂ) + (v : ℂ) * I) ^ 2) / (((-A : ℝ) : ℂ) + (v : ℂ) * I)‖ ≤
      ‖∫ v : ℝ, poly_L (((-δ : ℝ) : ℂ) + (v : ℂ) * I)‖ +
        ‖∫ v : ℝ, (entireSqL χ s (((-A : ℝ) : ℂ) + (v : ℂ) * I) *
          (X : ℂ) ^ (((-A : ℝ) : ℂ) + (v : ℂ) * I) *
          Complex.exp ((((-A : ℝ) : ℂ) + (v : ℂ) * I) ^ 2) / (((-A : ℝ) : ℂ) + (v : ℂ) * I) -
          poly_L (((-A : ℝ) : ℂ) + (v : ℂ) * I))‖ := by
    have heq : (∫ v : ℝ, entireSqL χ s (((-A : ℝ) : ℂ) + (v : ℂ) * I) *
          (X : ℂ) ^ (((-A : ℝ) : ℂ) + (v : ℂ) * I) *
          Complex.exp ((((-A : ℝ) : ℂ) + (v : ℂ) * I) ^ 2) / (((-A : ℝ) : ℂ) + (v : ℂ) * I)) =
        (∫ v : ℝ, poly_L (((-δ : ℝ) : ℂ) + (v : ℂ) * I)) +
          ∫ v : ℝ, (entireSqL χ s (((-A : ℝ) : ℂ) + (v : ℂ) * I) *
            (X : ℂ) ^ (((-A : ℝ) : ℂ) + (v : ℂ) * I) *
            Complex.exp ((((-A : ℝ) : ℂ) + (v : ℂ) * I) ^ 2) / (((-A : ℝ) : ℂ) + (v : ℂ) * I) -
            poly_L (((-A : ℝ) : ℂ) + (v : ℂ) * I)) := by
      rw [← hpL_shift, integral_sub hfull_int hpL_intA]; ring
    rw [heq]; exact norm_add_le _ _
  have hint_g2 : Integrable (fun v : ℝ ↦ Real.exp (-|v|) *
      ‖divisorDirichletPoly χ⁻¹ M (((1 / 2 + δ : ℝ) : ℂ) + ((-(t + v) : ℝ) : ℂ) * I)‖) volume :=
    (Real.integrable_exp_neg_abs.const_mul B_dp).mono'
      ((Real.continuous_exp.comp continuous_abs.neg).mul
        (((continuous_divisorDirichletPoly χ⁻¹ M).comp (by fun_prop)).norm)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun v ↦ by
        rw [Real.norm_of_nonneg (by positivity), mul_comm B_dp]
        exact mul_le_mul_of_nonneg_left
          (norm_divisorDirichletPoly_le_const χ⁻¹ M (a := 1 / 2 + δ) (by simp))
          (Real.exp_pos _).le)
  have hpL_δ : ‖∫ v : ℝ, poly_L (((-δ : ℝ) : ℂ) + (v : ℂ) * I)‖ ≤
      (4 * C_arch1 * Real.exp 3 * G₃) * Real.log (2 * X) * ∫ v : ℝ, Real.exp (-|v|) *
        ‖divisorDirichletPoly χ⁻¹ M (((1 / 2 + δ : ℝ) : ℂ) + ((-(t + v) : ℝ) : ℂ) * I)‖ := by
    refine (norm_integral_le_of_norm_le
      (hint_g2.const_mul ((4 * C_arch1 * Real.exp 3 * G₃) * Real.log (2 * X)))
      (Filter.Eventually.of_forall fun v ↦ ?_)).trans_eq (integral_const_mul _ _)
    set w : ℂ := ((-δ : ℝ) : ℂ) + (v : ℂ) * I
    have h1sw : 1 - s - w = ((1 / 2 + δ : ℝ) : ℂ) + ((-(t + v) : ℝ) : ℂ) * I := by
      simp [s, w]; ring
    have harch : ‖archFactorSq χ (1 - s - w)‖ ≤ C_arch1 * Real.exp 2 * (1 + |v|) := by
      have hre_1sw : (1 - s - w).re = 1 / 2 + δ := by rw [h1sw]; simp
      have him_1sw : (1 - s - w).im = -(t + v) := by rw [h1sw]; simp
      have hb := harch1 (1 - s - w) (by linarith) (by linarith)
      rw [show 2 * ((1 - s - w).re - 1 / 2) = 2 * δ by linarith, him_1sw] at hb
      refine hb.trans ?_
      calc C_arch1 * ((q : ℝ) * (1 + |-(t + v)|)) ^ (2 * δ)
          ≤ C_arch1 * (X * (1 + |v|)) ^ (2 * δ) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by positivity) (hqt_le_X v) (by linarith)) hC_arch1.le
        _ = C_arch1 * (X ^ δ) ^ 2 * (1 + |v|) ^ (2 * δ) := by
            rw [Real.mul_rpow hX_pos.le (by positivity), ← Real.rpow_natCast (X ^ δ) 2,
              ← Real.rpow_mul hX_pos.le]
            ring_nf
        _ ≤ C_arch1 * (Real.exp 1) ^ 2 * (1 + |v|) ^ (1 : ℝ) := by
            gcongr
            · linarith [abs_nonneg v]
            · linarith
        _ = C_arch1 * Real.exp 2 * (1 + |v|) := by
            rw [sq (Real.exp 1), ← Real.exp_add, one_add_one_eq_two, Real.rpow_one]
    have hka : ‖killerFactor q s w * archFactorSq χ (1 - s - w)‖ ≤
        (4 * C_arch1 * Real.exp 2) * (1 + |v|) ^ 3 := by
      rw [norm_mul]
      exact (mul_le_mul (hkf_δ v) harch (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have hka' : ‖killerFactor q s w *
          archFactorSq χ (((1 / 2 + δ : ℝ) : ℂ) + ((-(t + v) : ℝ) : ℂ) * I)‖ ≤
        (4 * C_arch1 * Real.exp 2) * (1 + |v|) ^ 3 := by
      rwa [← h1sw]
    set D : ℝ := ‖divisorDirichletPoly χ⁻¹ M
      (((1 / 2 + δ : ℝ) : ℂ) + ((-(t + v) : ℝ) : ℂ) * I)‖
    have hD_nn : 0 ≤ D := norm_nonneg _
    have hX_le : ‖(X : ℂ) ^ w‖ ≤ 1 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hX_pos]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by simp [w]; linarith)
    have hcexp_le : ‖Complex.exp (w ^ 2)‖ ≤ Real.exp 1 * Real.exp (-(v ^ 2)) := by
      dsimp [w]; rw [Complex.norm_cexp_sq_add_mul_I, neg_sq]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)
    have hden_le : δ ≤ ‖w‖ := by
      simpa [w, abs_of_pos hδ_pos] using Complex.abs_re_le_norm w
    dsimp [poly_L]; rw [h1sw]
    have h1 := norm_mul4_div_le hδ_pos hka' (le_rfl : D ≤ D) hX_le hcexp_le hden_le
    have hg3 : (1 + |v|) ^ 3 * Real.exp (-(v ^ 2)) ≤ G₃ * Real.exp (-|v|) := by
      simpa [G₃] using Real.pow_one_add_abs_mul_exp_neg_sq_le 3 v
    have hlog_nn : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
    have hexp3 : Real.exp 2 * Real.exp 1 = Real.exp 3 := by rw [← Real.exp_add]; norm_num
    calc ‖killerFactor q s w *
          archFactorSq χ (((1 / 2 + δ : ℝ) : ℂ) + ((-(t + v) : ℝ) : ℂ) * I) *
          divisorDirichletPoly χ⁻¹ M (((1 / 2 + δ : ℝ) : ℂ) + ((-(t + v) : ℝ) : ℂ) * I) *
          (X : ℂ) ^ w * Complex.exp (w ^ 2) / w‖
        ≤ (4 * C_arch1 * Real.exp 2) * (1 + |v|) ^ 3 * D * 1 *
            (Real.exp 1 * Real.exp (-(v ^ 2))) / δ := h1
      _ = 4 * C_arch1 * (Real.exp 2 * Real.exp 1) * δ⁻¹ * D *
            ((1 + |v|) ^ 3 * Real.exp (-(v ^ 2))) := by
          rw [div_eq_mul_inv]; ring
      _ ≤ 4 * C_arch1 * Real.exp 3 * Real.log (2 * X) * D * (G₃ * Real.exp (-|v|)) := by
          rw [hexp3, hδ_eq, inv_inv]
          exact mul_le_mul_of_nonneg_left hg3 (by positivity)
      _ = (4 * C_arch1 * Real.exp 3 * G₃) * Real.log (2 * X) * (Real.exp (-|v|) * D) := by ring
  have hrem_L : ‖∫ v : ℝ, (entireSqL χ s (((-A : ℝ) : ℂ) + (v : ℂ) * I) *
        (X : ℂ) ^ (((-A : ℝ) : ℂ) + (v : ℂ) * I) *
        Complex.exp ((((-A : ℝ) : ℂ) + (v : ℂ) * I) ^ 2) / (((-A : ℝ) : ℂ) + (v : ℂ) * I) -
        poly_L (((-A : ℝ) : ℂ) + (v : ℂ) * I))‖ ≤
      2 * ((1 + A) ^ 2 * C_archA * C_tail * Real.exp (A ^ 2) * G_L) := by
    set B_rL : ℝ := (1 + A) ^ 2 * C_archA * C_tail * Real.exp (A ^ 2) * G_L
    have hB_rL_nn : 0 ≤ B_rL := by dsimp [B_rL, G_L]; positivity
    refine (norm_integral_le_of_norm_le (Real.integrable_exp_neg_abs.const_mul B_rL)
      (Filter.Eventually.of_forall fun v ↦ ?_)).trans ?_
    · set z : ℂ := ((-A : ℝ) : ℂ) + (v : ℂ) * I
      set u_z : ℂ := 1 - s - z
      have huz_re : u_z.re = 1 / 2 + A := by simp [u_z, s, z]; ring
      have huz_gt : 1 < u_z.re := by linarith
      have hsz_ne1 : s + z ≠ 1 := fun h1 ↦ by
        have : 1 / 2 + (-A) = 1 := by simpa [s, z] using congrArg Complex.re h1
        linarith
      have hLsq := LFunction_sq_eq_divisorDirichletPoly_add_tail χ⁻¹ M (z := u_z) huz_gt
      have hdiff : entireSqL χ s z * (X : ℂ) ^ z * Complex.exp (z ^ 2) / z - poly_L z =
          (killerFactor q s z * archFactorSq χ u_z) *
            (χ⁻¹.LFunction u_z ^ 2 - divisorDirichletPoly χ⁻¹ M u_z) *
            (X : ℂ) ^ z * Complex.exp (z ^ 2) / z := by
        dsimp [poly_L, u_z]
        have h1u : s + z = 1 - (1 - s - z) := by ring
        rw [entireSqL_eq_killerFactor_mul χ hs1 hsz_ne1, h1u,
          LFunction_one_sub_sq_eq_archFactorSq hχ huz_gt]
        ring
      have hsub_eq : χ⁻¹.LFunction u_z ^ 2 - divisorDirichletPoly χ⁻¹ M u_z =
          ∑' k : ℕ, (((M + 1 + k).divisors.card : ℝ) : ℂ) * χ⁻¹ (M + 1 + k) *
            ((M + 1 + k : ℕ) : ℂ) ^ (-u_z) := by
        rw [hLsq, add_sub_cancel_left]
      rw [hdiff, hsub_eq]
      have hka : ‖killerFactor q s z * archFactorSq χ u_z‖ ≤
          ((1 + A) ^ 2 * (C_archA * X ^ (2 * A))) * (1 + |v|) ^ K_L := by
        rw [norm_mul]
        refine (mul_le_mul (hkf_A (-A) (by rw [abs_neg, abs_of_pos hA_pos]) v)
          (harch_u (-A) ⟨le_rfl, by linarith⟩ v) (norm_nonneg _) (by positivity)).trans_eq ?_
        dsimp [K_L]; rw [pow_add]; ring
      set T_L : ℝ := ‖∑' k : ℕ, (((M + 1 + k).divisors.card : ℝ) : ℂ) * χ⁻¹ (M + 1 + k) *
        ((M + 1 + k : ℕ) : ℂ) ^ (-u_z)‖
      have htail : T_L * X ^ A ≤ C_tail :=
        norm_divisor_tail_mul_rpow_le hη (by linarith) χ⁻¹ huz_re
      have hXprod : X ^ (2 * A) * X ^ (-A) = X ^ A := by
        rw [← Real.rpow_add hX_pos]; congr 1; ring
      have hz1 : (1 : ℝ) ≤ ‖z‖ := by
        have : A ≤ ‖z‖ := by simpa [z, abs_of_pos hA_pos] using Complex.abs_re_le_norm z
        linarith
      have hz_re : z.re = -A := by simp [z]
      have hXz : ‖(X : ℂ) ^ z‖ ≤ X ^ (-A) :=
        le_of_eq (by rw [Complex.norm_cpow_eq_rpow_re_of_pos hX_pos, hz_re])
      have hEz : ‖Complex.exp (z ^ 2)‖ ≤ Real.exp (A ^ 2) * Real.exp (-(v ^ 2)) :=
        le_of_eq (by dsimp [z]; rw [Complex.norm_cexp_sq_add_mul_I, neg_sq])
      have h1 := norm_mul4_div_le zero_lt_one hka (le_rfl : T_L ≤ T_L) hXz hEz hz1
      have hgL : (1 + |v|) ^ K_L * Real.exp (-(v ^ 2)) ≤ G_L * Real.exp (-|v|) := by
        simpa [G_L] using Real.pow_one_add_abs_mul_exp_neg_sq_le K_L v
      calc ‖killerFactor q s z * archFactorSq χ u_z *
            (∑' k : ℕ, (((M + 1 + k).divisors.card : ℝ) : ℂ) * χ⁻¹ (M + 1 + k) *
              ((M + 1 + k : ℕ) : ℂ) ^ (-u_z)) *
            (X : ℂ) ^ z * Complex.exp (z ^ 2) / z‖
          ≤ ((1 + A) ^ 2 * (C_archA * X ^ (2 * A))) * (1 + |v|) ^ K_L * T_L * X ^ (-A) *
              (Real.exp (A ^ 2) * Real.exp (-(v ^ 2))) / 1 := h1
        _ = (1 + A) ^ 2 * C_archA * (T_L * (X ^ (2 * A) * X ^ (-A))) * Real.exp (A ^ 2) *
              ((1 + |v|) ^ K_L * Real.exp (-(v ^ 2))) := by ring
        _ ≤ (1 + A) ^ 2 * C_archA * C_tail * Real.exp (A ^ 2) *
              ((1 + |v|) ^ K_L * Real.exp (-(v ^ 2))) := by
            rw [hXprod]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left htail (by positivity)) (by positivity))
              (by positivity)
        _ ≤ (1 + A) ^ 2 * C_archA * C_tail * Real.exp (A ^ 2) * (G_L * Real.exp (-|v|)) :=
            mul_le_mul_of_nonneg_left hgL (by positivity)
        _ = B_rL * Real.exp (-|v|) := by dsimp [B_rL]; ring
    · rw [integral_const_mul]
      exact (mul_le_mul_of_nonneg_left Real.integral_exp_neg_abs_le hB_rL_nn).trans_eq
        (mul_comm _ _)
  linarith

private lemma exists_norm_LFunction_sq_le_gaussian_linear {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ {T : ℝ}, 1 ≤ T → ∀ {t : ℝ}, |t| ≤ T → (q ≠ 1 ∨ 2 ≤ |t|) →
        let X : ℝ := (q : ℝ) * (T + 4)
        let M : ℕ := ⌊X ^ (1 + η)⌋₊
        let δ : ℝ := (Real.log (2 * X))⁻¹
        ‖χ.LFunction ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
          C * Real.log (2 * X) *
            (1 +
              (∫ v : ℝ, Real.exp (-|v|) *
                ‖divisorDirichletPoly χ M
                  (((1 / 2 + δ : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * I)‖) +
              (∫ v : ℝ, Real.exp (-|v|) *
                ‖divisorDirichletPoly χ⁻¹ M
                  (((1 / 2 + δ : ℝ) : ℂ) + ((-(t + v) : ℝ) : ℂ) * I)‖)) := by
  set N_A : ℕ := ⌈2 / η⌉₊ + 2
  set A : ℝ := (N_A : ℝ)
  have hA_ge2 : (2 : ℝ) ≤ A := by dsimp [A, N_A]; exact_mod_cast Nat.le_add_left 2 ⌈2 / η⌉₊
  have hA_pos : 0 < A := by linarith
  obtain ⟨C_archA, hC_archA, harchA⟩ :=
    exists_norm_archFactorSq_le (B := 1 / 2 + A) (by linarith)
  obtain ⟨C_arch1, hC_arch1, harch1⟩ := exists_norm_archFactorSq_le (B := 1) (by norm_num)
  set C_tail : ℝ := Nat.divisorRpowBoundConst (1 / 2) * (2 : ℝ) ^ (A - 1)
  have hC_tail_nn : 0 ≤ C_tail :=
    mul_nonneg (Nat.divisorRpowBoundConst_pos (by norm_num)).le (by positivity)
  set G₂ : ℝ := (2 * ((2 : ℝ) + 1)) ^ 2 * Real.exp 1
  set G₃ : ℝ := (2 * ((3 : ℝ) + 1)) ^ 3 * Real.exp 1
  set K_L : ℕ := 2 * N_A + 2
  set G_L : ℝ := (2 * ((K_L : ℝ) + 1)) ^ K_L * Real.exp 1
  set C_rem : ℝ := 2 * ((1 + A) ^ 2 * C_tail * Real.exp (A ^ 2) * G₂ +
    (1 + A) ^ 2 * C_archA * C_tail * Real.exp (A ^ 2) * G_L)
  have hC_rem_nn : 0 ≤ C_rem := by dsimp [C_rem, G₂, G_L]; positivity
  set C_poly : ℝ := max (4 * Real.exp 2 * G₂) (4 * C_arch1 * Real.exp 3 * G₃)
  have hC_poly_nn : 0 ≤ C_poly := le_max_of_le_left (by dsimp [G₂]; positivity)
  refine ⟨(C_rem + C_poly + 1) / (2 * Real.pi), by positivity,
    fun {q} _ χ hχ {T} hT {t} ht hcase ↦ ?_⟩
  intro X M δ
  have hq_ge1 : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hX_ge5 : 5 ≤ X := by dsimp [X]; nlinarith
  have hX_pos : 0 < X := by linarith
  have hlog_gt2 : 2 < Real.log (2 * X) := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    have hexp1 := Real.exp_one_lt_d9
    have hexp0 : 0 < Real.exp 1 := Real.exp_pos 1
    have hexp2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add, one_add_one_eq_two]
    nlinarith
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hδ_lt : δ < 1 / 2 := by
    dsimp [δ]
    rw [inv_lt_comm₀ (by linarith) (by norm_num : (0 : ℝ) < 1 / 2)]
    norm_num; linarith
  have hXδ_le : X ^ δ ≤ Real.exp 1 := by
    rw [Real.rpow_def_of_pos hX_pos]
    refine Real.exp_le_exp.mpr ?_
    have hlogX : Real.log X ≤ Real.log (2 * X) := Real.log_le_log hX_pos (by linarith)
    exact (mul_le_mul_of_nonneg_right hlogX hδ_pos.le).trans_eq (mul_inv_cancel₀ (by linarith))
  set s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I
  have hs1 : s ≠ 1 := fun h ↦ by
    have : (1 / 2 : ℝ) = 1 := by simpa [s] using congrArg Complex.re h
    norm_num at this
  set H : ℂ → ℂ := fun z ↦ entireSqL χ s z * (X : ℂ) ^ z
  have hX_ne0 : (X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hX_pos.ne'
  have hH_diff : Differentiable ℂ H :=
    (differentiable_entireSqL hχ s).mul fun _ ↦ differentiableAt_id.const_cpow (Or.inl hX_ne0)
  obtain ⟨C_e, hC_e, K_e, hbd_e⟩ := exists_norm_entireSqL_le_poly hχ (A := A) hcase
  have hH_bd : ∀ u ∈ Set.Icc (-A) A, ∀ v : ℝ,
      ‖H ((u : ℂ) + (v : ℂ) * I)‖ ≤ (C_e * X ^ A) * (1 + |v|) ^ K_e := fun u hu v ↦ by
    dsimp [H]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hX_pos]
    exact (mul_le_mul (hbd_e u hu v)
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by simpa using hu.2))
      (by positivity) (by positivity)).trans_eq (by ring)
  have hcauchy := Complex.cauchy_gaussian_strip hA_pos hH_diff (by positivity) hH_bd
  have hH0 : H 0 = χ.LFunction s ^ 2 := by
    dsimp [H]
    rw [Complex.cpow_zero, mul_one, entireSqL_eq_killerFactor_mul χ hs1 (by simpa using hs1)]
    dsimp [killerFactor]
    rw [add_zero]
    split_ifs <;> simp [div_self (sub_ne_zero.mpr hs1)]
  rw [hH0] at hcauchy
  have hfull_int : ∀ (σ : ℝ), (σ = A ∨ σ = -A) →
      Integrable (fun v : ℝ ↦ H ((σ : ℂ) + (v : ℂ) * I) *
        Complex.exp (((σ : ℂ) + (v : ℂ) * I) ^ 2) / ((σ : ℂ) + (v : ℂ) * I)) volume :=
    fun σ hσ ↦ Complex.integrable_vertical_of_gaussian_strip (a := σ) (b := σ)
      (f := fun z : ℂ ↦ H z * Complex.exp (z ^ 2) / z)
      (fun z hz ↦ (((hH_diff.continuous.continuousAt.mul
        ((by fun_prop : Continuous fun w : ℂ ↦ Complex.exp (w ^ 2)).continuousAt)).div
        continuousAt_id (by
          rintro rfl; simp only [Set.mem_ofPred_eq, zero_re] at hz
          rcases hσ with rfl | rfl <;> linarith [hz.1, hz.2])).continuousWithinAt))
      (C := C_e * X ^ A * Real.exp (A ^ 2) / A) (by positivity) (K := K_e)
      (fun u hu v ↦ by
        have huσ : u = σ := le_antisymm hu.2 hu.1
        subst huσ
        have hσ_abs : |u| = A := by rcases hσ with rfl | rfl <;> simp [abs_of_pos hA_pos]
        have hσ_mem : u ∈ Set.Icc (-A) A := by
          rcases hσ with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
        have hw : A ≤ ‖(u : ℂ) + (v : ℂ) * I‖ := by
          have : |u| ≤ ‖(u : ℂ) + (v : ℂ) * I‖ := by
            simpa using Complex.abs_re_le_norm ((u : ℂ) + (v : ℂ) * I)
          rwa [hσ_abs] at this
        have hu2 : u ^ 2 = A ^ 2 := by rw [← sq_abs, hσ_abs]
        rw [norm_div, norm_mul, Complex.norm_cexp_sq_add_mul_I, hu2]
        exact (div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_right (hH_bd u hσ_mem v) (by positivity))
          hA_pos hw).trans_eq (by ring)) ⟨le_rfl, le_rfl⟩
  have hIR_le := norm_right_contour_le χ hη (by linarith) hδ_pos hδ_lt hXδ_le hcase
    (hfull_int A (Or.inl rfl)) rfl
  have hIL_le := norm_left_contour_le hχ hη hT ht hX_ge5 rfl hδ_pos hδ_lt hXδ_le hcase
    hC_archA hC_arch1 (fun u hu1 hu2 ↦ harchA χ hχ u hu1 hu2)
    (fun u hu1 hu2 ↦ harch1 χ hχ u hu1 hu2) (hfull_int (-A) (Or.inr rfl)) rfl
  have h2pi_norm : 2 * Real.pi * ‖χ.LFunction s‖ ^ 2 =
      ‖2 * (Real.pi : ℂ) * χ.LFunction s ^ 2‖ := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, norm_pow]
  have hnorm_c := (congrArg norm hcauchy).le.trans (norm_sub_le _ _)
  rw [← h2pi_norm] at hnorm_c
  set J₁ : ℝ := ∫ v : ℝ, Real.exp (-|v|) *
    ‖divisorDirichletPoly χ M (((1 / 2 + δ : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * I)‖
  set J₂ : ℝ := ∫ v : ℝ, Real.exp (-|v|) *
    ‖divisorDirichletPoly χ⁻¹ M (((1 / 2 + δ : ℝ) : ℂ) + ((-(t + v) : ℝ) : ℂ) * I)‖
  have hJ1_nn : 0 ≤ J₁ := integral_nonneg fun _ ↦ by positivity
  have hJ2_nn : 0 ≤ J₂ := integral_nonneg fun _ ↦ by positivity
  have hcomb : 2 * Real.pi * ‖χ.LFunction s‖ ^ 2 ≤
      C_rem + C_poly * Real.log (2 * X) * (J₁ + J₂) := by
    have hc1 : 4 * Real.exp 2 * G₂ ≤ C_poly := le_max_left _ _
    have hc2 : 4 * C_arch1 * Real.exp 3 * G₃ ≤ C_poly := le_max_right _ _
    have hlog_nn : 0 ≤ Real.log (2 * X) := by linarith
    dsimp only [H] at hnorm_c
    have hIR' : ‖∫ v : ℝ, entireSqL χ s ((A : ℂ) + (v : ℂ) * I) *
          (X : ℂ) ^ ((A : ℂ) + (v : ℂ) * I) *
          Complex.exp (((A : ℂ) + (v : ℂ) * I) ^ 2) / ((A : ℂ) + (v : ℂ) * I)‖ ≤
        C_poly * Real.log (2 * X) * J₁ +
          2 * ((1 + A) ^ 2 * C_tail * Real.exp (A ^ 2) * G₂) :=
      hIR_le.trans (add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc1 hlog_nn) hJ1_nn) le_rfl)
    have hIL' : ‖∫ v : ℝ, entireSqL χ s (((-A : ℝ) : ℂ) + (v : ℂ) * I) *
          (X : ℂ) ^ (((-A : ℝ) : ℂ) + (v : ℂ) * I) *
          Complex.exp ((((-A : ℝ) : ℂ) + (v : ℂ) * I) ^ 2) /
          (((-A : ℝ) : ℂ) + (v : ℂ) * I)‖ ≤
        C_poly * Real.log (2 * X) * J₂ +
          2 * ((1 + A) ^ 2 * C_archA * C_tail * Real.exp (A ^ 2) * G_L) :=
      hIL_le.trans (add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc2 hlog_nn) hJ2_nn) le_rfl)
    dsimp [C_rem]
    linarith
  rw [← le_div_iff₀' (by positivity : 0 < 2 * Real.pi)] at hcomb
  refine hcomb.trans ?_
  rw [div_eq_mul_inv (C_rem + _), div_eq_mul_inv (C_rem + C_poly + 1)]
  have hlog_ge1 : 1 ≤ Real.log (2 * X) := by linarith
  have hJ_nn : 0 ≤ J₁ + J₂ := add_nonneg hJ1_nn hJ2_nn
  have hLJ : 1 ≤ Real.log (2 * X) * (1 + (J₁ + J₂)) := by nlinarith
  have hnum : C_rem + C_poly * Real.log (2 * X) * (J₁ + J₂) ≤
      (C_rem + C_poly + 1) * Real.log (2 * X) * (1 + J₁ + J₂) := by
    have h1 : C_rem ≤ C_rem * (Real.log (2 * X) * (1 + (J₁ + J₂))) :=
      le_mul_of_one_le_right hC_rem_nn hLJ
    have h2 : C_poly * Real.log (2 * X) * (J₁ + J₂) ≤
        C_poly * (Real.log (2 * X) * (1 + (J₁ + J₂))) := by nlinarith
    have h3 : 0 ≤ Real.log (2 * X) * (1 + (J₁ + J₂)) := by linarith
    linarith
  exact (mul_le_mul_of_nonneg_right hnum (by positivity)).trans_eq (by ring)

/-- **Gaussian-kernel fourth-power reflection bound**: for every $\eta > 0$, there exists a
constant $C > 0$ depending only on $\eta$ such that for every modulus $q \ge 1$, primitive
character $\chi \bmod q$, height parameter $T \ge 1$, and $t \in [-T, T]$, setting
$X = q (T + 4)$, $M = \lfloor X^{1 + \eta} \rfloor_+$, and $\delta = (\log(2 X))^{-1}$,
$\|L(1 / 2 + i t, \chi)\|^4$ is bounded by $C (\log(2 X))^4$ times $1$ plus the Gaussian-weighted
$L^2$ averages of `divisorDirichletPoly χ M` and `divisorDirichletPoly χ⁻¹ M` along
$\mathrm{Re}(s) = 1 / 2 + \delta$. -/
theorem exists_norm_LFunction_fourth_le_integral_divisorDirichletPoly {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ {T : ℝ}, 1 ≤ T → ∀ {t : ℝ}, |t| ≤ T →
        let X : ℝ := (q : ℝ) * (T + 4)
        let M : ℕ := ⌊X ^ (1 + η)⌋₊
        let δ : ℝ := (Real.log (2 * X))⁻¹
        ‖χ.LFunction ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 4 ≤
          C * (Real.log (2 * X)) ^ 4 *
            (1 +
              (∫ v : ℝ, Real.exp (-|v|) *
                ‖divisorDirichletPoly χ M
                  (((1 / 2 + δ : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * I)‖ ^ 2) +
              (∫ v : ℝ, Real.exp (-|v|) *
                ‖divisorDirichletPoly χ⁻¹ M
                  (((1 / 2 + δ : ℝ) : ℂ) + ((-(t + v) : ℝ) : ℂ) * I)‖ ^ 2)) := by
  obtain ⟨C_lin, hC_lin, hlin⟩ := exists_norm_LFunction_sq_le_gaussian_linear hη
  have hcont_zeta : ContinuousOn
      (fun t : ℝ ↦ ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 4) (Set.Icc (-2 : ℝ) 2) :=
    ((Continuous.norm (continuous_iff_continuousAt.mpr fun t ↦
      ((differentiableAt_riemannZeta fun h ↦ by
        have : (1 / 2 : ℝ) = 1 := by simpa using congrArg Complex.re h
        norm_num at this).continuousAt).comp
        (by fun_prop : Continuous fun u : ℝ ↦ (1 / 2 : ℂ) + (u : ℂ) * I).continuousAt)).pow 4)
      |>.continuousOn
  obtain ⟨M_low, hM_low⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_zeta
  set C_final : ℝ := max (max 1 M_low) (6 * C_lin ^ 2)
  refine ⟨C_final, by positivity, fun {q} _ χ hχ {T} hT {t} ht ↦ ?_⟩
  intro X M δ
  have hq_ge1 : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hX_ge5 : 5 ≤ X := by dsimp [X]; nlinarith
  have hlog_ge1 : 1 ≤ Real.log (2 * X) :=
    (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith [Real.exp_one_lt_d9])
  set I₁ : ℝ := ∫ v : ℝ, Real.exp (-|v|) *
    ‖divisorDirichletPoly χ M (((1 / 2 + δ : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * I)‖ ^ 2
  set I₂ : ℝ := ∫ v : ℝ, Real.exp (-|v|) *
    ‖divisorDirichletPoly χ⁻¹ M (((1 / 2 + δ : ℝ) : ℂ) + ((-(t + v) : ℝ) : ℂ) * I)‖ ^ 2
  have hI1_nn : 0 ≤ I₁ := integral_nonneg fun _ ↦ by positivity
  have hI2_nn : 0 ≤ I₂ := integral_nonneg fun _ ↦ by positivity
  by_cases hcase : q ≠ 1 ∨ 2 ≤ |t|
  · have hsq := hlin χ hχ hT ht hcase
    have hcs1 : (∫ v : ℝ, Real.exp (-|v|) *
        ‖divisorDirichletPoly χ M (((1 / 2 + δ : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * I)‖) ^ 2 ≤
        2 * I₁ :=
      Real.sq_integral_exp_neg_abs_mul_le
        ((continuous_divisorDirichletPoly χ M).comp (by fun_prop)).norm
        (fun _ ↦ norm_nonneg _)
        (fun _ ↦ norm_divisorDirichletPoly_le_const χ M (a := 1 / 2 + δ) (by simp))
    have hcs2 : (∫ v : ℝ, Real.exp (-|v|) *
        ‖divisorDirichletPoly χ⁻¹ M (((1 / 2 + δ : ℝ) : ℂ) + ((-(t + v) : ℝ) : ℂ) * I)‖) ^ 2 ≤
        2 * I₂ :=
      Real.sq_integral_exp_neg_abs_mul_le
        ((continuous_divisorDirichletPoly χ⁻¹ M).comp (by fun_prop)).norm
        (fun _ ↦ norm_nonneg _)
        (fun _ ↦ norm_divisorDirichletPoly_le_const χ⁻¹ M (a := 1 / 2 + δ) (by simp))
    set J₁ : ℝ := ∫ v : ℝ, Real.exp (-|v|) *
      ‖divisorDirichletPoly χ M (((1 / 2 + δ : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * I)‖
    set J₂ : ℝ := ∫ v : ℝ, Real.exp (-|v|) *
      ‖divisorDirichletPoly χ⁻¹ M (((1 / 2 + δ : ℝ) : ℂ) + ((-(t + v) : ℝ) : ℂ) * I)‖
    have h4 : ‖χ.LFunction ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 4 ≤
        C_lin ^ 2 * (Real.log (2 * X)) ^ 2 * (1 + J₁ + J₂) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]
      exact (pow_le_pow_left₀ (by positivity) hsq 2).trans_eq (by ring)
    have hlog_pow : (Real.log (2 * X)) ^ 2 ≤ (Real.log (2 * X)) ^ 4 :=
      pow_le_pow_right₀ hlog_ge1 (by omega)
    have h3sq : (1 + J₁ + J₂) ^ 2 ≤ 3 * (1 + J₁ ^ 2 + J₂ ^ 2) := by
      nlinarith [sq_nonneg (J₁ - 1), sq_nonneg (J₂ - 1), sq_nonneg (J₁ - J₂)]
    have h36 : 3 * (1 + J₁ ^ 2 + J₂ ^ 2) ≤ 6 * (1 + I₁ + I₂) := by linarith
    calc ‖χ.LFunction ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 4
        ≤ C_lin ^ 2 * (Real.log (2 * X)) ^ 4 * (3 * (1 + J₁ ^ 2 + J₂ ^ 2)) := by
          refine h4.trans ?_
          rw [mul_assoc, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul hlog_pow h3sq (by positivity) (by positivity)) (sq_nonneg C_lin)
      _ ≤ 6 * C_lin ^ 2 * (Real.log (2 * X)) ^ 4 * (1 + I₁ + I₂) := by
          rw [show 6 * C_lin ^ 2 * (Real.log (2 * X)) ^ 4 * (1 + I₁ + I₂) =
            C_lin ^ 2 * (Real.log (2 * X)) ^ 4 * (6 * (1 + I₁ + I₂)) by ring]
          exact mul_le_mul_of_nonneg_left h36 (by positivity)
      _ ≤ C_final * (Real.log (2 * X)) ^ 4 * (1 + I₁ + I₂) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by linarith)
  · push Not at hcase
    obtain ⟨hq1, ht2⟩ := hcase
    subst hq1
    rw [Subsingleton.elim χ 1, LFunction_modOne_eq]
    have hbd : ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 4 ≤ M_low :=
      le_of_abs_le (by simpa [Real.norm_eq_abs] using hM_low t (abs_le.mp ht2.le))
    have hM_le : M_low ≤ C_final := (le_max_right 1 M_low).trans (le_max_left _ _)
    have hlog4 : 1 ≤ (Real.log (2 * X)) ^ 4 := one_le_pow₀ hlog_ge1
    calc ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 4
        ≤ C_final * 1 * 1 := by linarith
      _ ≤ C_final * (Real.log (2 * X)) ^ 4 * (1 + I₁ + I₂) := by
          have : 0 ≤ C_final := by positivity
          gcongr
          linarith

end DirichletCharacter
