module

public import PaperLib.Analysis.Fourier.ValleePoussin
public import PaperLib.Analysis.Polynomial.Norm
public import Mathlib.Analysis.Normed.Lp.lpSpace

import Mathlib.Analysis.PSeries

/-!
# The de Leeuw–Kahane–Katznelson Fourier Majorant Theorem and Analytic Dyadic Majorants

This module develops the constructive de Leeuw–Kahane–Katznelson theorem on `AddCircle T`
(`[Fact (0 < T)]`) with normalized Haar probability measure `haarAddCircle`, its Kislyakov-type
band-limited analytic polynomial majorant corollary on `Polynomial ℂ`, and concrete positive and
sharpness witnesses:

1. **Finite Rademacher $L^4$ Khintchine inequality and continuous radial truncation**:
   exact second-moment identity and $L^4$ Khintchine bound `≤ 3 (∑ |z_k|^2)^2` proved by `Finset`
   induction over `S.powerset`, extraction of a trigonometric sign configuration on `AddCircle T`,
   and the continuous radial truncation `Complex.radialTrunc M` with uniform bound `≤ M` and $L^2$
   tail bound `≤ (16 M^2)⁻¹ ∫ ‖g‖^4`.
2. **De Leeuw–Kahane–Katznelson continuous majorant theorem**:
   for every square-summable sequence `c : ℤ → ℂ`, recursive construction of `F : C(AddCircle T, ℂ)`
   satisfying `‖c k‖ ≤ ‖fourierCoeff (⇑F) k‖` for all `k : ℤ` and
   `‖F‖ ≤ 1250 * √(∑' k : ℤ, ‖c k‖ ^ 2)`.
3. **Kislyakov-type band-limited analytic polynomial majorants**:
   via modulation of `AddCircle.valleePoussinKernel` and `Polynomial.toAddCircle`, every finite
   coefficient block on `Finset.Ico (2 * N) (4 * N)` (`1 ≤ N`) and every dyadic block
   `Polynomial.dyadicBlock n` admits an analytic polynomial `g : ℂ[X]` majorizing coefficients on
   the target block with `g.circleSupNorm ≤ 3750 * √(∑ k ∈ S, ‖c k‖ ^ 2)` and band-limited
   support.
4. **Sharpness and concrete witnesses**:
   necessity of $\ell^2$ summability even for $L^2(\mathbb{T}_T)$ majorants, positive harmonic
   witness `c_k = (|k| + 1)⁻¹`, negative inverse-square-root witness `b_k = (|k| + 1)^{-1/2}`, and
   unit-weight dyadic polynomial witnesses.

## Main declarations

* `AddCircle.rademacherSumPowSq_powerset`, `AddCircle.rademacherSumPowFour_powerset`,
  `AddCircle.avg_rademacher_integral_fourier_pow_four_le`,
  `AddCircle.exists_rademacher_signs_integral_fourier_pow_four_le`: finite Rademacher $L^2$
  identity and $L^4$ Khintchine inequality.
* `Complex.radialTrunc`, `Complex.radialTrunc_def`, `Complex.continuous_radialTrunc`,
  `Complex.norm_radialTrunc`, `Complex.norm_radialTrunc_le`, `Complex.norm_sub_radialTrunc_le`,
  `AddCircle.integral_norm_sub_radialTrunc_sq_le`: continuous radial truncation and $L^2$ residual
  estimate.
* `AddCircle.exists_continuousMap_fourierCoeff_ge`,
  `AddCircle.exists_continuousMap_fourierCoeff_ge_memℓp`: de Leeuw–Kahane–Katznelson continuous
  majorant theorem on `AddCircle T`.
* `Polynomial.dyadicBlock`, `Polynomial.dyadicBlock_def`, `Polynomial.exists_analyticMajorant_Ico`,
  `Polynomial.exists_analyticMajorant_dyadic_complex`, `Polynomial.exists_analyticMajorant_dyadic`,
  `Polynomial.exists_analyticMajorant_dyadic_nonneg`: Kislyakov-type band-limited analytic
  polynomial majorants.
* `AddCircle.not_exists_lp_fourierCoeff_ge_of_not_summable_sq`,
  `AddCircle.not_exists_continuousMap_fourierCoeff_ge_of_not_summable_sq`,
  `AddCircle.summable_sq_harmonic`, `AddCircle.exists_continuousMap_fourierCoeff_ge_harmonic`,
  `AddCircle.not_summable_sq_inv_sqrt`,
  `AddCircle.not_exists_continuousMap_fourierCoeff_ge_inv_sqrt`,
  `Polynomial.exists_analyticMajorant_dyadic_unit`: sharpness and concrete witnesses.

## References

* Liviu-Gabriel Marcoci, *Structural Properties of the Köthe Dual of the Matricial Bloch Space*,
  arXiv:2607.17846 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate Polynomial Real

/-! ### 1. Finite Rademacher $L^4$ Khintchine Inequality and Continuous Radial Truncation -/

namespace AddCircle

private lemma complex_norm_add_sq_add_sub_sq (Z w : ℂ) :
    ‖Z + w‖ ^ 2 + ‖Z - w‖ ^ 2 = 2 * (‖Z‖ ^ 2 + ‖w‖ ^ 2) := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im]
  ring

private lemma complex_norm_add_pow_four_add_sub_pow_four_le (Z w : ℂ) :
    ‖Z + w‖ ^ 4 + ‖Z - w‖ ^ 4 ≤
      2 * ‖Z‖ ^ 4 + 12 * ‖Z‖ ^ 2 * ‖w‖ ^ 2 + 2 * ‖w‖ ^ 4 := by
  have h1 : ‖Z‖ ^ 4 = (Complex.normSq Z) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, ← Complex.normSq_eq_norm_sq]
  have h2 : ‖w‖ ^ 4 = (Complex.normSq w) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, ← Complex.normSq_eq_norm_sq]
  have h3 : ‖Z + w‖ ^ 4 = (Complex.normSq (Z + w)) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, ← Complex.normSq_eq_norm_sq]
  have h4 : ‖Z - w‖ ^ 4 = (Complex.normSq (Z - w)) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, ← Complex.normSq_eq_norm_sq]
  rw [h1, h2, h3, h4, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  have hcs : (Z.re * w.re + Z.im * w.im) ^ 2 ≤
      (Z.re * Z.re + Z.im * Z.im) * (w.re * w.re + w.im * w.im) := by
    nlinarith [sq_nonneg (Z.re * w.im - Z.im * w.re)]
  nlinarith

private lemma rademacher_powerset_split {ι : Type*} [DecidableEq ι] (a : ι) (S : Finset ι)
    (ha : a ∉ S) (f : Finset ι → ℝ) :
    ∑ A ∈ (insert a S).powerset, f A =
      ∑ A ∈ S.powerset, (f A + f (insert a A)) := by
  rw [Finset.powerset_insert, Finset.sum_union]
  · rw [Finset.sum_image, Finset.sum_add_distrib]
    intro A hA B hB hAB
    have haA : a ∉ A := fun h ↦ ha (Finset.mem_powerset.mp hA h)
    have haB : a ∉ B := fun h ↦ ha (Finset.mem_powerset.mp hB h)
    ext x
    by_cases hx : x = a
    · subst hx; exact iff_of_false haA haB
    · have := Finset.ext_iff.mp hAB x
      simpa [Finset.mem_insert, hx] using this
  · rw [Finset.disjoint_left]
    intro A hA hAim
    rcases Finset.mem_image.mp hAim with ⟨B, _, rfl⟩
    exact ha (Finset.mem_powerset.mp hA (Finset.mem_insert_self a B))

private lemma rademacher_sum_insert {ι : Type*} [DecidableEq ι] (a : ι) (S : Finset ι) (ha : a ∉ S)
    (z : ι → ℂ) (A : Finset ι) (hAS : A ∈ S.powerset) :
    (∑ k ∈ insert a S, (if k ∈ A then (-1 : ℂ) else 1) * z k =
        (∑ k ∈ S, (if k ∈ A then (-1 : ℂ) else 1) * z k) + z a) ∧
      (∑ k ∈ insert a S, (if k ∈ insert a A then (-1 : ℂ) else 1) * z k =
        (∑ k ∈ S, (if k ∈ A then (-1 : ℂ) else 1) * z k) - z a) := by
  have haA : a ∉ A := fun h ↦ ha (Finset.mem_powerset.mp hAS h)
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  refine ⟨by simp [haA, add_comm], ?_⟩
  have hcong : ∑ k ∈ S, (if k ∈ insert a A then (-1 : ℂ) else 1) * z k =
      ∑ k ∈ S, (if k ∈ A then (-1 : ℂ) else 1) * z k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hka : k ≠ a := fun h ↦ ha (h ▸ hk)
    simp [Finset.mem_insert, hka]
  rw [hcong]
  simp [sub_eq_add_neg, add_comm]

/-- **Pointwise Rademacher $L^2$ identity** over `S.powerset` for any complex vector `z : ι → ℂ`. -/
theorem rademacherSumPowSq_powerset {ι : Type*} [DecidableEq ι] (S : Finset ι) (z : ι → ℂ) :
    ∑ A ∈ S.powerset, ‖∑ k ∈ S, (if k ∈ A then (-1 : ℂ) else 1) * z k‖ ^ 2 =
      (2 ^ S.card : ℝ) * ∑ k ∈ S, ‖z k‖ ^ 2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [rademacher_powerset_split a S ha, Finset.card_insert_of_notMem ha,
      Finset.sum_insert ha, pow_succ]
    have hsplit : ∑ A ∈ S.powerset,
        (‖∑ k ∈ insert a S, (if k ∈ A then (-1 : ℂ) else 1) * z k‖ ^ 2 +
          ‖∑ k ∈ insert a S, (if k ∈ insert a A then (-1 : ℂ) else 1) * z k‖ ^ 2) =
        ∑ A ∈ S.powerset,
          (2 * ‖∑ k ∈ S, (if k ∈ A then (-1 : ℂ) else 1) * z k‖ ^ 2 + 2 * ‖z a‖ ^ 2) := by
      refine Finset.sum_congr rfl fun A hA ↦ ?_
      obtain ⟨h1, h2⟩ := rademacher_sum_insert a S ha z A hA
      rw [h1, h2, complex_norm_add_sq_add_sub_sq]; ring
    rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_powerset, nsmul_eq_mul, ih]
    push_cast
    ring

/-- **Pointwise Rademacher $L^4$ Khintchine inequality** over `S.powerset` for `z : ι → ℂ`. -/
theorem rademacherSumPowFour_powerset {ι : Type*} [DecidableEq ι] (S : Finset ι) (z : ι → ℂ) :
    ∑ A ∈ S.powerset, ‖∑ k ∈ S, (if k ∈ A then (-1 : ℂ) else 1) * z k‖ ^ 4 ≤
      3 * (2 ^ S.card : ℝ) * (∑ k ∈ S, ‖z k‖ ^ 2) ^ 2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [rademacher_powerset_split a S ha, Finset.card_insert_of_notMem ha,
      Finset.sum_insert ha, pow_succ]
    set A2 : ℝ := ∑ k ∈ S, ‖z k‖ ^ 2
    set B : ℝ := ‖z a‖ ^ 2
    have hsplit : ∑ A ∈ S.powerset,
        (‖∑ k ∈ insert a S, (if k ∈ A then (-1 : ℂ) else 1) * z k‖ ^ 4 +
          ‖∑ k ∈ insert a S, (if k ∈ insert a A then (-1 : ℂ) else 1) * z k‖ ^ 4) ≤
        ∑ A ∈ S.powerset,
          (2 * ‖∑ k ∈ S, (if k ∈ A then (-1 : ℂ) else 1) * z k‖ ^ 4 +
            12 * ‖∑ k ∈ S, (if k ∈ A then (-1 : ℂ) else 1) * z k‖ ^ 2 * B +
            2 * B ^ 2) := by
      refine Finset.sum_le_sum fun A hA ↦ ?_
      obtain ⟨h1, h2⟩ := rademacher_sum_insert a S ha z A hA
      rw [h1, h2]
      simpa [B, show (‖z a‖ ^ 2) ^ 2 = ‖z a‖ ^ 4 by ring] using
        complex_norm_add_pow_four_add_sub_pow_four_le
          (∑ k ∈ S, (if k ∈ A then (-1 : ℂ) else 1) * z k) (z a)
    refine hsplit.trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_powerset, nsmul_eq_mul, rademacherSumPowSq_powerset S z]
    have hA2 : ∑ k ∈ S, ‖z k‖ ^ 2 = A2 := rfl
    rw [hA2]
    push_cast
    nlinarith [show 0 ≤ (2 ^ S.card : ℝ) by positivity, ih, sq_nonneg B]

section RademacherCircle

variable {T : ℝ} [Fact (0 < T)]

/-- **Averaged Rademacher $L^4$ trigonometric inequality** on `AddCircle T` for any finite
frequency set `S : Finset ℤ` and complex coefficients `d : ℤ → ℂ`. -/
theorem avg_rademacher_integral_fourier_pow_four_le (S : Finset ℤ) (d : ℤ → ℂ) :
    (2⁻¹ : ℝ) ^ S.card * ∑ A ∈ S.powerset,
        ∫ x : AddCircle T,
          ‖∑ k ∈ S, (if k ∈ A then (-1 : ℂ) else 1) * d k * fourier k x‖ ^ 4 ∂haarAddCircle ≤
      3 * (∑ k ∈ S, ‖d k‖ ^ 2) ^ 2 := by
  have hint (A : Finset ℤ) : Integrable (fun x : AddCircle T ↦
      ‖∑ k ∈ S, (if k ∈ A then (-1 : ℂ) else 1) * d k * fourier k x‖ ^ 4) haarAddCircle := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (.of_compactSpace _)
    exact ((continuous_finsetSum S fun k _ ↦
      (continuous_const.mul (fourier k).continuous)).norm).pow 4
  have hpt (x : AddCircle T) :
      ∑ A ∈ S.powerset,
          ‖∑ k ∈ S, (if k ∈ A then (-1 : ℂ) else 1) * d k * fourier k x‖ ^ 4 ≤
        3 * (2 ^ S.card : ℝ) * (∑ k ∈ S, ‖d k‖ ^ 2) ^ 2 := by
    have hrew (A : Finset ℤ) :
        ∑ k ∈ S, (if k ∈ A then (-1 : ℂ) else 1) * d k * fourier k x =
          ∑ k ∈ S, (if k ∈ A then (-1 : ℂ) else 1) * (d k * fourier k x) :=
      Finset.sum_congr rfl fun k _ ↦ mul_assoc _ _ _
    simp_rw [hrew]
    refine (rademacherSumPowFour_powerset S fun k ↦ d k * fourier k x).trans_eq ?_
    congr 2
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one]
  have hint_mono :
      ∑ A ∈ S.powerset,
          ∫ x : AddCircle T,
            ‖∑ k ∈ S, (if k ∈ A then (-1 : ℂ) else 1) * d k * fourier k x‖ ^ 4 ∂haarAddCircle ≤
        3 * (2 ^ S.card : ℝ) * (∑ k ∈ S, ‖d k‖ ^ 2) ^ 2 := by
    rw [← integral_finsetSum S.powerset fun A _ ↦ hint A]
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦
      by positivity) (integrable_const _) (Eventually.of_forall hpt)).trans_eq ?_
    simp
  calc (2⁻¹ : ℝ) ^ S.card * ∑ A ∈ S.powerset,
          ∫ x : AddCircle T,
            ‖∑ k ∈ S, (if k ∈ A then (-1 : ℂ) else 1) * d k * fourier k x‖ ^ 4 ∂haarAddCircle
      ≤ (2⁻¹ : ℝ) ^ S.card * (3 * (2 ^ S.card : ℝ) * (∑ k ∈ S, ‖d k‖ ^ 2) ^ 2) := by gcongr
    _ = 3 * (∑ k ∈ S, ‖d k‖ ^ 2) ^ 2 := by
        rw [inv_pow]; field_simp

/-- **Sign-selection lemma** from the Rademacher $L^4$ bound on `AddCircle T`: there exists
`ε : ℤ → ℝ` with `ε k ∈ {-1, 1}` whose signed trigonometric polynomial satisfies the $L^4$
Khintchine estimate. -/
theorem exists_rademacher_signs_integral_fourier_pow_four_le (S : Finset ℤ) (d : ℤ → ℂ) :
    ∃ ε : ℤ → ℝ, (∀ k : ℤ, ε k = 1 ∨ ε k = -1) ∧
      ∫ x : AddCircle T, ‖∑ k ∈ S, (ε k : ℂ) * d k * fourier k x‖ ^ 4 ∂haarAddCircle ≤
        3 * (∑ k ∈ S, ‖d k‖ ^ 2) ^ 2 := by
  have havg := avg_rademacher_integral_fourier_pow_four_le (T := T) S d
  have hsum_le :
      ∑ A ∈ S.powerset,
          ∫ x : AddCircle T,
            ‖∑ k ∈ S, (if k ∈ A then (-1 : ℂ) else 1) * d k * fourier k x‖ ^ 4 ∂haarAddCircle ≤
        ∑ _A ∈ S.powerset, (3 * (∑ k ∈ S, ‖d k‖ ^ 2) ^ 2) := by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powerset, Nat.cast_pow, Nat.cast_ofNat]
    have hpow : (0 : ℝ) < (2 ^ S.card : ℝ) := by positivity
    rw [inv_pow] at havg
    have hmul := mul_le_mul_of_nonneg_left havg hpow.le
    rwa [← mul_assoc, mul_inv_cancel₀ hpow.ne', one_mul] at hmul
  have hne : S.powerset.Nonempty := ⟨∅, Finset.empty_mem_powerset S⟩
  obtain ⟨A, -, hA⟩ := Finset.exists_le_of_sum_le hne hsum_le
  refine ⟨fun k ↦ if k ∈ A then -1 else 1, fun k ↦ by dsimp only; split_ifs <;> simp, ?_⟩
  refine le_trans (le_of_eq ?_) hA
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs <;> simp

end RademacherCircle

end AddCircle

namespace Complex

/-- **Continuous radial truncation** $\psi_M \colon \mathbb{C} \to \mathbb{C}$ onto the closed
disk of radius `M` (`0` for `M ≤ 0`). -/
@[expose] def radialTrunc (M : ℝ) (z : ℂ) : ℂ :=
  if 0 < M then ((M / max M ‖z‖ : ℝ) : ℂ) * z else 0

/-- Definitional formula for `Complex.radialTrunc`. -/
theorem radialTrunc_def (M : ℝ) :
    radialTrunc M = fun z ↦ if 0 < M then ((M / max M ‖z‖ : ℝ) : ℂ) * z else 0 := rfl

/-- Pointwise evaluation formula for `Complex.radialTrunc`. -/
@[grind =] theorem radialTrunc_apply (M : ℝ) (z : ℂ) :
    radialTrunc M z = if 0 < M then ((M / max M ‖z‖ : ℝ) : ℂ) * z else 0 := rfl

/-- For `M ≤ 0`, `Complex.radialTrunc M` vanishes identically. -/
@[simp, grind =] theorem radialTrunc_of_nonpos {M : ℝ} (hM : M ≤ 0) (z : ℂ) :
    radialTrunc M z = 0 := by
  simp [radialTrunc, not_lt.mpr hM]

/-- For every threshold `M : ℝ`, `Complex.radialTrunc M : ℂ → ℂ` is continuous. -/
@[fun_prop] theorem continuous_radialTrunc (M : ℝ) : Continuous (radialTrunc M) := by
  by_cases hM : 0 < M
  · have heq : radialTrunc M = fun z : ℂ ↦ ((M / max M ‖z‖ : ℝ) : ℂ) * z := by
      ext z; simp [radialTrunc, hM]
    rw [heq]
    have hden : ∀ z : ℂ, max M ‖z‖ ≠ 0 := fun z ↦ (lt_of_lt_of_le hM (le_max_left M ‖z‖)).ne'
    fun_prop (disch := exact hden)
  · have heq : radialTrunc M = fun _ : ℂ ↦ 0 := by ext z; simp [radialTrunc, hM]
    rw [heq]
    exact continuous_const

/-- Exact modulus formula `‖Complex.radialTrunc M z‖ = min M ‖z‖` for `0 ≤ M`. -/
theorem norm_radialTrunc {M : ℝ} (hM : 0 ≤ M) (z : ℂ) : ‖radialTrunc M z‖ = min M ‖z‖ := by
  by_cases hMp : 0 < M
  · simp only [radialTrunc, hMp, ↓reduceIte, norm_mul, Complex.norm_real]
    have hden : 0 < max M ‖z‖ := lt_of_lt_of_le hMp (le_max_left M ‖z‖)
    rw [Real.norm_of_nonneg (div_nonneg hM hden.le)]
    rcases le_total M ‖z‖ with h | h
    · rw [max_eq_right h, min_eq_left h, div_mul_cancel₀ _ (hMp.trans_le h).ne']
    · rw [max_eq_left h, min_eq_right h, div_self hMp.ne', one_mul]
  · have hM0 : M = 0 := le_antisymm (not_lt.mp hMp) hM
    subst hM0
    rw [radialTrunc_of_nonpos le_rfl, norm_zero, min_eq_left (norm_nonneg z)]

/-- Uniform modulus bound `‖Complex.radialTrunc M z‖ ≤ M` for `0 ≤ M`. -/
theorem norm_radialTrunc_le {M : ℝ} (hM : 0 ≤ M) (z : ℂ) : ‖radialTrunc M z‖ ≤ M := by
  rw [norm_radialTrunc hM]
  exact min_le_left M ‖z‖

/-- Quadratic tail estimate `‖z - Complex.radialTrunc M z‖ ≤ ‖z‖ ^ 2 / (4 * M)` for `0 < M`. -/
theorem norm_sub_radialTrunc_le {M : ℝ} (hM : 0 < M) (z : ℂ) :
    ‖z - radialTrunc M z‖ ≤ ‖z‖ ^ 2 / (4 * M) := by
  simp only [radialTrunc, hM, ↓reduceIte]
  have hrew : z - ((M / max M ‖z‖ : ℝ) : ℂ) * z = ((1 - M / max M ‖z‖ : ℝ) : ℂ) * z := by
    push_cast; ring
  rw [hrew, norm_mul, Complex.norm_real]
  by_cases hz : ‖z‖ ≤ M
  · rw [max_eq_left hz, div_self hM.ne', sub_self, norm_zero, zero_mul]
    positivity
  · have hgt : M < ‖z‖ := lt_of_not_ge hz
    rw [max_eq_right hgt.le, Real.norm_of_nonneg (sub_nonneg.mpr ((div_le_one (hM.trans hgt)).mpr
      hgt.le)), sub_mul, one_mul, div_mul_cancel₀ _ (hM.trans hgt).ne', le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (‖z‖ - 2 * M)]

end Complex

namespace AddCircle

section RadialTruncCircle

variable {T : ℝ} [Fact (0 < T)]

/-- $L^2$ tail bound for continuous radial truncation on `AddCircle T`:
`∫ ‖g - radialTrunc M ∘ g‖^2 ≤ (16 M^2)⁻¹ ∫ ‖g‖^4` for `0 < M`. -/
theorem integral_norm_sub_radialTrunc_sq_le {M : ℝ} (hM : 0 < M) {g : AddCircle T → ℂ}
    (hg : Continuous g) :
    ∫ x : AddCircle T, ‖g x - Complex.radialTrunc M (g x)‖ ^ 2 ∂haarAddCircle ≤
      (16 * M ^ 2)⁻¹ * ∫ x : AddCircle T, ‖g x‖ ^ 4 ∂haarAddCircle := by
  have h1 : Integrable (fun x : AddCircle T ↦ ‖g x - Complex.radialTrunc M (g x)‖ ^ 2)
      haarAddCircle :=
    ((hg.sub ((Complex.continuous_radialTrunc M).comp hg)).norm.pow
      2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h2 : Integrable (fun x : AddCircle T ↦ (16 * M ^ 2)⁻¹ * ‖g x‖ ^ 4) haarAddCircle :=
    ((continuous_const.mul (hg.norm.pow 4))).integrable_of_hasCompactSupport (.of_compactSpace _)
  refine (integral_mono h1 h2 fun x ↦ ?_).trans_eq ?_
  · have hpt := pow_le_pow_left₀ (norm_nonneg _) (Complex.norm_sub_radialTrunc_le hM (g x)) 2
    refine hpt.trans_eq ?_
    ring
  · rw [integral_const_mul]

end RadialTruncCircle

/-! ### 2. The de Leeuw–Kahane–Katznelson Continuous Majorant Theorem -/

section ContinuousMajorant

variable {T : ℝ} [Fact (0 < T)]

private def dlkkBad (c : ℤ → ℂ) (S : C(AddCircle T, ℂ)) (n : ℕ) (k : ℤ) : Prop :=
  ‖fourierCoeff (⇑S) k‖ < (1 + (2 : ℝ)⁻¹ ^ n) * ‖c k‖

private def dlkkTailEnergy (c : ℤ → ℂ) (S : C(AddCircle T, ℂ)) (n : ℕ) : ℝ :=
  ∑' k : ℤ, by classical exact if dlkkBad c S n k then ‖c k‖ ^ 2 else 0

private lemma summable_dlkkTailEnergy (c : ℤ → ℂ) (hc : Summable fun k : ℤ ↦ ‖c k‖ ^ 2)
    (S : C(AddCircle T, ℂ)) (n : ℕ) :
    Summable fun k : ℤ ↦ by classical exact if dlkkBad c S n k then ‖c k‖ ^ 2 else 0 := by
  classical
  refine Summable.of_nonneg_of_le (fun k ↦ by split_ifs <;> positivity) (fun k ↦ ?_) hc
  split_ifs <;> [exact le_rfl; exact sq_nonneg _]

private lemma tsum_fourierCoeff_sq_eq_integral (δ : C(AddCircle T, ℂ)) :
    ∑' k : ℤ, ‖fourierCoeff (⇑δ) k‖ ^ 2 = ∫ x : AddCircle T, ‖δ x‖ ^ 2 ∂haarAddCircle := by
  have h := tsum_sq_fourierCoeff (T := T) (ContinuousMap.toLp 2 haarAddCircle ℂ δ)
  simp_rw [fourierCoeff_toLp, ContinuousMap.coe_toLp] at h
  refine h.trans (integral_congr_ae ?_)
  filter_upwards [ContinuousMap.coeFn_toAEEqFun haarAddCircle δ] with x hx
  rw [hx]

private lemma summable_fourierCoeff_sq (δ : C(AddCircle T, ℂ)) :
    Summable fun k : ℤ ↦ ‖fourierCoeff (⇑δ) k‖ ^ 2 := by
  have hs :=
    (hasSum_sq_fourierCoeff (T := T) (ContinuousMap.toLp 2 haarAddCircle ℂ δ)).summable
  simp_rw [fourierCoeff_toLp] at hs
  exact hs

private lemma dlkk_step (c : ℤ → ℂ) (hc : Summable fun k : ℤ ↦ ‖c k‖ ^ 2) {R : ℝ} (hR : 0 < R)
    (n : ℕ) (S : C(AddCircle T, ℂ))
    (hS : dlkkTailEnergy c S n ≤ ((3 / 10 : ℝ) ^ n * R) ^ 2) :
    ∃ F : C(AddCircle T, ℂ),
      ‖F‖ ≤ 500 * (3 / 5 : ℝ) ^ n * R ∧
        dlkkTailEnergy c (S + F) (n + 1) ≤ ((3 / 10 : ℝ) ^ (n + 1) * R) ^ 2 := by
  classical
  let f : ℤ → ℝ := fun k ↦ if dlkkBad c S n k then ‖c k‖ ^ 2 else 0
  have hf_sum : Summable f := summable_dlkkTailEnergy c hc S n
  have hε : 0 < ((1 / 10 : ℝ) * (3 / 10 : ℝ) ^ n * R) ^ 2 := by positivity
  obtain ⟨A, hA⟩ := (hf_sum.hasSum.eventually (Metric.ball_mem_nhds (∑' k : ℤ, f k) hε)).exists
  have hA_diff : (∑' k : ℤ, f k) - ∑ k ∈ A, f k <
      ((1 / 10 : ℝ) * (3 / 10 : ℝ) ^ n * R) ^ 2 := by
    rw [Real.dist_eq, abs_sub_lt_iff] at hA
    linarith [hA.2]
  let B' : Finset ℤ := A.filter (fun k ↦ dlkkBad c S n k)
  have hB'_sum : ∑ k ∈ B', ‖c k‖ ^ 2 = ∑ k ∈ A, f k := by
    rw [Finset.sum_filter]
  have hB'_le : ∑ k ∈ B', ‖c k‖ ^ 2 ≤ ((3 / 10 : ℝ) ^ n * R) ^ 2 := by
    rw [hB'_sum]
    refine (hf_sum.sum_le_tsum A (fun k _ ↦ by dsimp only [f]; split_ifs <;> positivity)).trans
      hS
  have htail_rem : (∑' k : ℤ, if dlkkBad c S n k ∧ k ∉ B' then ‖c k‖ ^ 2 else 0) <
      ((1 / 10 : ℝ) * (3 / 10 : ℝ) ^ n * R) ^ 2 := by
    have hadd : (∑' k : ℤ, if dlkkBad c S n k ∧ k ∉ B' then ‖c k‖ ^ 2 else 0) +
        ∑ k ∈ B', ‖c k‖ ^ 2 = ∑' k : ℤ, f k := by
      have hterm (k : ℤ) :
          (if dlkkBad c S n k ∧ k ∉ B' then ‖c k‖ ^ 2 else 0) +
            (if k ∈ B' then ‖c k‖ ^ 2 else 0) = f k := by
        dsimp only [f, B']
        by_cases hkA : k ∈ A <;> by_cases hkB : dlkkBad c S n k <;> simp [hkA, hkB]
      have hs1 : Summable fun k : ℤ ↦ if dlkkBad c S n k ∧ k ∉ B' then ‖c k‖ ^ 2 else 0 := by
        refine Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) (fun k ↦ ?_) hc
        split_ifs <;> [exact le_rfl; exact sq_nonneg _]
      have hs2 : Summable fun k : ℤ ↦ if k ∈ B' then ‖c k‖ ^ 2 else 0 :=
        summable_of_ne_finset_zero (s := B') fun k hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hk
      have hs2_eq : ∑' k : ℤ, (if k ∈ B' then ‖c k‖ ^ 2 else 0) = ∑ k ∈ B', ‖c k‖ ^ 2 :=
        (tsum_eq_sum (s := B') fun k hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hk).trans
          (Finset.sum_congr rfl fun k hk ↦ by simp [hk])
      rw [← hs2_eq, ← hs1.tsum_add hs2]
      exact tsum_congr hterm
    linarith
  let d : ℤ → ℂ := fun k ↦ ((5 * ‖c k‖ : ℝ) : ℂ)
  let D2 : ℝ := ∑ k ∈ B', ‖d k‖ ^ 2
  have hD2_eq : D2 = 25 * ∑ k ∈ B', ‖c k‖ ^ 2 := by
    dsimp only [D2, d]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Complex.norm_of_nonneg (by positivity)]
    ring
  have hD2_le : D2 ≤ 25 * ((3 / 10 : ℝ) ^ n * R) ^ 2 := by linarith
  by_cases hD2 : D2 = 0
  · refine ⟨0, by simp only [norm_zero]; positivity, ?_⟩
    rw [add_zero]
    have hc_zero : ∀ k ∈ B', c k = 0 := fun k hk ↦ by
      have hsq : ∑ j ∈ B', ‖c j‖ ^ 2 = 0 := by linarith
      have hle := Finset.single_le_sum (f := fun j ↦ ‖c j‖ ^ 2) (fun _ _ ↦ sq_nonneg _) hk
      rw [hsq] at hle
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
    have hpt (k : ℤ) : (if dlkkBad c S (n + 1) k then ‖c k‖ ^ 2 else 0) ≤
        (if dlkkBad c S n k ∧ k ∉ B' then ‖c k‖ ^ 2 else 0) := by
      by_cases hk : dlkkBad c S (n + 1) k
      · have hck_pos : 0 < ‖c k‖ := by
          by_contra hle
          have h0 : ‖c k‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
          have hbad := hk
          dsimp only [dlkkBad] at hbad
          rw [h0, mul_zero] at hbad
          linarith [norm_nonneg (fourierCoeff (⇑S) k)]
        have hk_notB' : k ∉ B' := fun hmem ↦ by
          rw [hc_zero k hmem, norm_zero] at hck_pos
          exact lt_irrefl 0 hck_pos
        have hk_badn : dlkkBad c S n k := by
          dsimp only [dlkkBad] at hk ⊢
          have hpow : (2 : ℝ)⁻¹ ^ (n + 1) ≤ (2 : ℝ)⁻¹ ^ n :=
            pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ n)
          nlinarith
        simp [hk, hk_badn, hk_notB']
      · simp only [hk, ↓reduceIte]
        split_ifs <;> positivity
    have hs1 := summable_dlkkTailEnergy c hc S (n + 1)
    have hs2 : Summable fun k : ℤ ↦ if dlkkBad c S n k ∧ k ∉ B' then ‖c k‖ ^ 2 else 0 := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) (fun k ↦ ?_) hc
      split_ifs <;> [exact le_rfl; exact sq_nonneg _]
    refine (hs1.tsum_le_tsum hpt hs2).trans (htail_rem.le.trans ?_)
    have hpow1 : ((3 / 10 : ℝ) ^ (n + 1) * R) ^ 2 =
        (9 / 100 : ℝ) * ((3 / 10 : ℝ) ^ n * R) ^ 2 := by
      rw [pow_succ]; ring
    have hpow2 : ((1 / 10 : ℝ) * (3 / 10 : ℝ) ^ n * R) ^ 2 =
        (1 / 100 : ℝ) * ((3 / 10 : ℝ) ^ n * R) ^ 2 := by ring
    rw [hpow1, hpow2]
    nlinarith [show 0 ≤ ((3 / 10 : ℝ) ^ n * R) ^ 2 by positivity]
  · have hD2_pos : 0 < D2 := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Ne.symm hD2)
    obtain ⟨ε, hε_sign, hε_int⟩ :=
      exists_rademacher_signs_integral_fourier_pow_four_le (T := T) B' d
    let g : C(AddCircle T, ℂ) :=
      { toFun := fun x ↦ ∑ k ∈ B', (ε k : ℂ) * d k * fourier k x
        continuous_toFun := continuous_finsetSum B' fun k _ ↦
          continuous_const.mul (fourier k).continuous }
    have hg_fc (k : ℤ) : fourierCoeff (⇑g) k = if k ∈ B' then (ε k : ℂ) * d k else 0 := by
      change fourierCoeff (fun x : AddCircle T ↦
        ∑ j ∈ B', (ε j : ℂ) * d j * fourier j x) k = _
      have hf_int : ∀ j ∈ B',
          Integrable (fun x : AddCircle T ↦ (ε j : ℂ) * d j * fourier j x) haarAddCircle :=
        fun j _ ↦ (continuous_const.mul (fourier j).continuous).integrable_of_hasCompactSupport
          (.of_compactSpace _)
      rw [show (fun x : AddCircle T ↦ ∑ j ∈ B', (ε j : ℂ) * d j * fourier j x) =
          ∑ j ∈ B', fun x : AddCircle T ↦ (ε j : ℂ) * d j * fourier j x by ext x; simp,
        congr_fun (fourierCoeff_sum B' _ hf_int) k, Finset.sum_apply]
      simp_rw [fourierCoeff_const_mul, fourierCoeff_fourier, Pi.single_apply]
      by_cases hk : k ∈ B'
      · rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk.symm]) (fun h ↦ absurd hk h)]
        simp [hk]
      · rw [Finset.sum_eq_zero fun j hj ↦ by simp [show k ≠ j from fun h ↦ hk (h ▸ hj)]]
        simp [hk]
    let M : ℝ := 100 * (2 : ℝ) ^ n * √D2
    have hM_pos : 0 < M := by positivity
    have hM_le : M ≤ 500 * (3 / 5 : ℝ) ^ n * R := by
      have hsqrtD2 : √D2 ≤ 5 * (3 / 10 : ℝ) ^ n * R := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 5 * (3 / 10 : ℝ) ^ n * R)]
        refine Real.sqrt_le_sqrt ?_
        linarith [hD2_le]
      calc M = 100 * (2 : ℝ) ^ n * √D2 := rfl
        _ ≤ 100 * (2 : ℝ) ^ n * (5 * (3 / 10 : ℝ) ^ n * R) := by gcongr
        _ = 500 * ((2 : ℝ) * (3 / 10 : ℝ)) ^ n * R := by rw [mul_pow]; ring
        _ = 500 * (3 / 5 : ℝ) ^ n * R := by norm_num
    let F : C(AddCircle T, ℂ) :=
      { toFun := fun x ↦ Complex.radialTrunc M (g x)
        continuous_toFun := (Complex.continuous_radialTrunc M).comp g.continuous }
    have hF_norm : ‖F‖ ≤ 500 * (3 / 5 : ℝ) ^ n * R := by
      refine (ContinuousMap.norm_le _ hM_pos.le).mpr (fun x ↦ ?_) |>.trans hM_le
      exact Complex.norm_radialTrunc_le hM_pos.le (g x)
    let δ : C(AddCircle T, ℂ) := F - g
    have hδ_l2 : ∑' k : ℤ, ‖fourierCoeff (⇑δ) k‖ ^ 2 ≤
        3 / (160000 * (4 : ℝ) ^ n) * D2 := by
      rw [tsum_fourierCoeff_sq_eq_integral]
      have hsymm : ∀ x : AddCircle T, ‖δ x‖ ^ 2 = ‖g x - Complex.radialTrunc M (g x)‖ ^ 2 :=
        fun x ↦ by
          change ‖Complex.radialTrunc M (g x) - g x‖ ^ 2 = _
          rw [norm_sub_rev]
      simp_rw [hsymm]
      refine (integral_norm_sub_radialTrunc_sq_le hM_pos g.continuous).trans ?_
      refine (mul_le_mul_of_nonneg_left hε_int (by positivity)).trans_eq ?_
      have hM_sq : M ^ 2 = 10000 * (4 : ℝ) ^ n * D2 := by
        dsimp only [M]
        rw [mul_pow, mul_pow, Real.sq_sqrt hD2_pos.le, ← pow_mul, mul_comm n 2, pow_mul]
        norm_num
      rw [hM_sq]
      field_simp [hD2_pos.ne']
      ring
    have h4δ : (4 : ℝ) ^ (n + 1) * ∑' k : ℤ, ‖fourierCoeff (⇑δ) k‖ ^ 2 ≤
        (3 / 1600 : ℝ) * ((3 / 10 : ℝ) ^ n * R) ^ 2 := by
      calc (4 : ℝ) ^ (n + 1) * ∑' k : ℤ, ‖fourierCoeff (⇑δ) k‖ ^ 2
          ≤ (4 : ℝ) ^ (n + 1) * (3 / (160000 * (4 : ℝ) ^ n) * D2) := by gcongr
        _ ≤ (4 : ℝ) ^ (n + 1) * (3 / (160000 * (4 : ℝ) ^ n) * (25 * ((3 / 10 : ℝ) ^ n * R) ^ 2)) :=
            by gcongr
        _ = (3 / 1600 : ℝ) * ((3 / 10 : ℝ) ^ n * R) ^ 2 := by
            rw [pow_succ]; field_simp; ring
    have hSF_fc (k : ℤ) : fourierCoeff (⇑(S + F)) k =
        fourierCoeff (⇑S) k + fourierCoeff (⇑g) k + fourierCoeff (⇑δ) k := by
      have hadd1 : Integrable (⇑S) haarAddCircle :=
        S.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
      have hadd2 : Integrable (⇑F) haarAddCircle :=
        F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
      have hadd3 : Integrable (⇑g) haarAddCircle :=
        g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
      have hadd4 : Integrable (⇑δ) haarAddCircle :=
        δ.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
      have hF_eq : (⇑F : AddCircle T → ℂ) = ⇑g + ⇑δ := by ext x; simp [δ]
      rw [show (⇑(S + F) : AddCircle T → ℂ) = ⇑S + ⇑F from rfl,
        congr_fun (fourierCoeff_add hadd1 hadd2) k, hF_eq,
        Pi.add_apply, congr_fun (fourierCoeff_add hadd3 hadd4) k, Pi.add_apply, add_assoc]
    have hpt (k : ℤ) : (if dlkkBad c (S + F) (n + 1) k then ‖c k‖ ^ 2 else 0) ≤
        (if dlkkBad c S n k ∧ k ∉ B' then ‖c k‖ ^ 2 else 0) +
          (4 : ℝ) ^ (n + 1) * ‖fourierCoeff (⇑δ) k‖ ^ 2 := by
      by_cases hbad : dlkkBad c (S + F) (n + 1) k
      · simp only [hbad, ↓reduceIte]
        have hSF_lt : ‖fourierCoeff (⇑S) k + fourierCoeff (⇑g) k + fourierCoeff (⇑δ) k‖ <
            (1 + (2 : ℝ)⁻¹ ^ (n + 1)) * ‖c k‖ := by
          have hbad' : ‖fourierCoeff (⇑(S + F)) k‖ < (1 + (2 : ℝ)⁻¹ ^ (n + 1)) * ‖c k‖ := hbad
          rwa [hSF_fc k] at hbad'
        have hpow_le : (2 : ℝ)⁻¹ ^ (n + 1) ≤ 1 := by
          have : (2 : ℝ)⁻¹ ^ (n + 1) ≤ (1 : ℝ) ^ (n + 1) :=
            pow_le_pow_left₀ (by positivity) (by norm_num) _
          simpa using this
        by_cases hkB' : k ∈ B'
        · have hkS : dlkkBad c S n k := (Finset.mem_filter.mp hkB').2
          have hkS_lt : ‖fourierCoeff (⇑S) k‖ < (1 + (2 : ℝ)⁻¹ ^ n) * ‖c k‖ := hkS
          have hk_pown : (2 : ℝ)⁻¹ ^ n ≤ 1 := by
            simpa using pow_le_pow_left₀ (by positivity) (by norm_num : (2 : ℝ)⁻¹ ≤ 1) n
          have hS_lt2 : ‖fourierCoeff (⇑S) k‖ < 2 * ‖c k‖ := by
            nlinarith [norm_nonneg (c k)]
          have hg_norm : ‖fourierCoeff (⇑g) k‖ = 5 * ‖c k‖ := by
            rw [hg_fc k, ite_eq_left_iff.mpr (fun h ↦ absurd hkB' h)]
            dsimp only [d]
            rcases hε_sign k with h1 | h1 <;> simp [h1]
          have hSg_gt : 3 * ‖c k‖ < ‖fourierCoeff (⇑S) k + fourierCoeff (⇑g) k‖ := by
            have := norm_sub_norm_le (fourierCoeff (⇑g) k) (-fourierCoeff (⇑S) k)
            rw [norm_neg, sub_neg_eq_add, add_comm] at this
            linarith
          have hδ_gt : ‖c k‖ < ‖fourierCoeff (⇑δ) k‖ := by
            have htri := norm_add_le (fourierCoeff (⇑S) k + fourierCoeff (⇑g) k +
              fourierCoeff (⇑δ) k) (-fourierCoeff (⇑δ) k)
            rw [add_neg_cancel_right, norm_neg] at htri
            nlinarith [norm_nonneg (c k)]
          have hck_le : ‖c k‖ ≤ (2 : ℝ) ^ (n + 1) * ‖fourierCoeff (⇑δ) k‖ := by
            have h2pow : (1 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
              simpa using pow_le_pow_left₀ zero_le_one (by norm_num : (1 : ℝ) ≤ 2) (n + 1)
            nlinarith [norm_nonneg (fourierCoeff (⇑δ) k)]
          have hsq : ‖c k‖ ^ 2 ≤ (4 : ℝ) ^ (n + 1) * ‖fourierCoeff (⇑δ) k‖ ^ 2 := by
            calc ‖c k‖ ^ 2 ≤ ((2 : ℝ) ^ (n + 1) * ‖fourierCoeff (⇑δ) k‖) ^ 2 :=
                  pow_le_pow_left₀ (norm_nonneg _) hck_le 2
              _ = (4 : ℝ) ^ (n + 1) * ‖fourierCoeff (⇑δ) k‖ ^ 2 := by
                  rw [mul_pow, ← pow_mul, mul_comm (n + 1) 2, pow_mul]; norm_num
          linarith [show (0 : ℝ) ≤ if dlkkBad c S n k ∧ k ∉ B' then ‖c k‖ ^ 2 else 0 by
            split_ifs <;> positivity]
        · by_cases hkS : dlkkBad c S n k
          · simp only [hkS, hkB', not_false_eq_true, and_self, ↓reduceIte]
            linarith [show (0 : ℝ) ≤ (4 : ℝ) ^ (n + 1) * ‖fourierCoeff (⇑δ) k‖ ^ 2 by positivity]
          · have hkS_ge : (1 + (2 : ℝ)⁻¹ ^ n) * ‖c k‖ ≤ ‖fourierCoeff (⇑S) k‖ :=
              not_lt.mp hkS
            have hg0 : fourierCoeff (⇑g) k = 0 := by
              rw [hg_fc k, ite_eq_right_iff.mpr (fun h ↦ absurd h hkB')]
            rw [hg0, add_zero] at hSF_lt
            have hδ_gt : (2 : ℝ)⁻¹ ^ (n + 1) * ‖c k‖ < ‖fourierCoeff (⇑δ) k‖ := by
              have htri := norm_add_le (fourierCoeff (⇑S) k + fourierCoeff (⇑δ) k)
                (-fourierCoeff (⇑δ) k)
              rw [add_neg_cancel_right, norm_neg] at htri
              have hpow : (2 : ℝ)⁻¹ ^ n = 2 * (2 : ℝ)⁻¹ ^ (n + 1) := by
                rw [pow_succ]; ring
              have hsub : (2 : ℝ)⁻¹ ^ (n + 1) * ‖c k‖ =
                  (1 + (2 : ℝ)⁻¹ ^ n) * ‖c k‖ - (1 + (2 : ℝ)⁻¹ ^ (n + 1)) * ‖c k‖ := by
                rw [hpow]; ring
              linarith
            have hck_le : ‖c k‖ ≤ (2 : ℝ) ^ (n + 1) * ‖fourierCoeff (⇑δ) k‖ := by
              have hle := mul_le_mul_of_nonneg_left hδ_gt.le
                (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (n + 1))
              rwa [← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow, one_mul] at hle
            have hsq : ‖c k‖ ^ 2 ≤ (4 : ℝ) ^ (n + 1) * ‖fourierCoeff (⇑δ) k‖ ^ 2 := by
              calc ‖c k‖ ^ 2 ≤ ((2 : ℝ) ^ (n + 1) * ‖fourierCoeff (⇑δ) k‖) ^ 2 :=
                    pow_le_pow_left₀ (norm_nonneg _) hck_le 2
                _ = (4 : ℝ) ^ (n + 1) * ‖fourierCoeff (⇑δ) k‖ ^ 2 := by
                    rw [mul_pow, ← pow_mul, mul_comm (n + 1) 2, pow_mul]; norm_num
            linarith [show (0 : ℝ) ≤ if dlkkBad c S n k ∧ k ∉ B' then ‖c k‖ ^ 2 else 0 by
              split_ifs <;> positivity]
      · simp only [hbad, ↓reduceIte]
        have h1 : (0 : ℝ) ≤ if dlkkBad c S n k ∧ k ∉ B' then ‖c k‖ ^ 2 else 0 := by
          split_ifs <;> positivity
        have h2 : (0 : ℝ) ≤ (4 : ℝ) ^ (n + 1) * ‖fourierCoeff (⇑δ) k‖ ^ 2 := by positivity
        linarith
    have hs1 := summable_dlkkTailEnergy c hc (S + F) (n + 1)
    have hs_rem : Summable fun k : ℤ ↦ if dlkkBad c S n k ∧ k ∉ B' then ‖c k‖ ^ 2 else 0 := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) (fun k ↦ ?_) hc
      split_ifs <;> [exact le_rfl; exact sq_nonneg _]
    have hs_err : Summable fun k : ℤ ↦ (4 : ℝ) ^ (n + 1) * ‖fourierCoeff (⇑δ) k‖ ^ 2 :=
      (summable_fourierCoeff_sq δ).mul_left _
    refine ⟨F, hF_norm, ?_⟩
    calc dlkkTailEnergy c (S + F) (n + 1)
        ≤ ∑' k : ℤ, ((if dlkkBad c S n k ∧ k ∉ B' then ‖c k‖ ^ 2 else 0) +
            (4 : ℝ) ^ (n + 1) * ‖fourierCoeff (⇑δ) k‖ ^ 2) :=
          hs1.tsum_le_tsum hpt (hs_rem.add hs_err)
      _ = (∑' k : ℤ, if dlkkBad c S n k ∧ k ∉ B' then ‖c k‖ ^ 2 else 0) +
            (4 : ℝ) ^ (n + 1) * ∑' k : ℤ, ‖fourierCoeff (⇑δ) k‖ ^ 2 := by
          rw [hs_rem.tsum_add hs_err, tsum_mul_left]
      _ ≤ ((1 / 10 : ℝ) * (3 / 10 : ℝ) ^ n * R) ^ 2 +
            (3 / 1600 : ℝ) * ((3 / 10 : ℝ) ^ n * R) ^ 2 := add_le_add htail_rem.le h4δ
      _ ≤ ((3 / 10 : ℝ) ^ (n + 1) * R) ^ 2 := by
          have hpow1 : ((3 / 10 : ℝ) ^ (n + 1) * R) ^ 2 =
              (9 / 100 : ℝ) * ((3 / 10 : ℝ) ^ n * R) ^ 2 := by
            rw [pow_succ]; ring
          have hpow2 : ((1 / 10 : ℝ) * (3 / 10 : ℝ) ^ n * R) ^ 2 =
              (1 / 100 : ℝ) * ((3 / 10 : ℝ) ^ n * R) ^ 2 := by ring
          rw [hpow1, hpow2]
          nlinarith [show 0 ≤ ((3 / 10 : ℝ) ^ n * R) ^ 2 by positivity]

/-- **De Leeuw–Kahane–Katznelson Continuous Fourier Majorant Theorem**: for every $T > 0$ and
square-summable sequence $c \in \ell^2(\mathbb{Z}, \mathbb{C})$, there exists a continuous function
$F \in C(\mathrm{AddCircle}\,T, \mathbb{C})$ satisfying $|\widehat{F}(k)| \ge |c_k|$ for all
$k \in \mathbb{Z}$ and $\|F\|_{C(\mathrm{AddCircle}\,T)} \le 1250\,\|c\|_{\ell^2(\mathbb{Z})}$. -/
theorem exists_continuousMap_fourierCoeff_ge (c : ℤ → ℂ)
    (hc : Summable fun k : ℤ ↦ ‖c k‖ ^ 2) :
    ∃ F : C(AddCircle T, ℂ),
      (∀ k : ℤ, ‖c k‖ ≤ ‖fourierCoeff (⇑F) k‖) ∧
        ‖F‖ ≤ 1250 * √(∑' k : ℤ, ‖c k‖ ^ 2) := by
  let R : ℝ := √(∑' k : ℤ, ‖c k‖ ^ 2)
  have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
  rcases eq_or_lt_of_le hR_nonneg with hR0 | hR_pos
  · have hsum0 : ∑' k : ℤ, ‖c k‖ ^ 2 = 0 := by
      rw [← Real.sqrt_eq_zero (tsum_nonneg fun _ ↦ sq_nonneg _)]; exact hR0.symm
    have hck0 (k : ℤ) : ‖c k‖ = 0 := by
      have hle := hc.le_tsum k fun _ _ ↦ sq_nonneg _
      rw [hsum0] at hle
      exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
    refine ⟨0, fun k ↦ by rw [hck0 k]; exact norm_nonneg _, by simp⟩
  · have h0_le : dlkkTailEnergy c (0 : C(AddCircle T, ℂ)) 0 ≤ ((3 / 10 : ℝ) ^ 0 * R) ^ 2 := by
      have hs0 := summable_dlkkTailEnergy c hc (0 : C(AddCircle T, ℂ)) 0
      refine (hs0.tsum_le_tsum (fun k ↦ by
        classical split_ifs <;> [exact le_rfl; exact sq_nonneg _]) hc).trans_eq ?_
      rw [pow_zero, one_mul, Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _)]
    let state : (n : ℕ) →
        { S : C(AddCircle T, ℂ) // dlkkTailEnergy c S n ≤ ((3 / 10 : ℝ) ^ n * R) ^ 2 } :=
      Nat.rec ⟨0, h0_le⟩ fun n prev ↦
        ⟨prev.val + Classical.choose (dlkk_step c hc hR_pos n prev.val prev.property),
          (Classical.choose_spec (dlkk_step c hc hR_pos n prev.val prev.property)).2⟩
    let S : ℕ → C(AddCircle T, ℂ) := fun n ↦ (state n).val
    let F_n : ℕ → C(AddCircle T, ℂ) := fun n ↦ S (n + 1) - S n
    have hF_norm (n : ℕ) : ‖F_n n‖ ≤ 500 * (3 / 5 : ℝ) ^ n * R := by
      dsimp only [F_n, S, state]
      rw [add_sub_cancel_left]
      exact (Classical.choose_spec (dlkk_step c hc hR_pos n (state n).val (state n).property)).1
    have hS_sum (n : ℕ) : S n = ∑ j ∈ Finset.range n, F_n j := by
      induction n with
      | zero => rfl
      | succ m ih => rw [Finset.sum_range_succ, ← ih]; simp [F_n]
    have hgeom : Summable fun n : ℕ ↦ 500 * (3 / 5 : ℝ) ^ n * R :=
      ((summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left 500).mul_right R
    have hsum_norm : Summable fun n : ℕ ↦ ‖F_n n‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hF_norm hgeom
    have hsum_F : Summable F_n := hsum_norm.of_norm
    let F : C(AddCircle T, ℂ) := ∑' n : ℕ, F_n n
    have hF_lim : Tendsto S atTop (𝓝 F) := by
      rw [show S = fun n ↦ ∑ j ∈ Finset.range n, F_n j from funext hS_sum]
      exact hsum_F.hasSum.tendsto_sum_nat
    have hF_bd : ‖F‖ ≤ 1250 * R := by
      have htsum_geom : ∑' n : ℕ, 500 * (3 / 5 : ℝ) ^ n * R = 1250 * R := by
        rw [tsum_mul_right, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
        norm_num
      refine (norm_tsum_le_tsum_norm hsum_norm).trans ?_
      exact (hsum_norm.tsum_le_tsum hF_norm hgeom).trans_eq htsum_geom
    refine ⟨F, fun k ↦ ?_, hF_bd⟩
    by_cases hck : c k = 0
    · simp [hck]
    · have hck_pos : 0 < ‖c k‖ := norm_pos_iff.mpr hck
      have htend : Tendsto (fun n : ℕ ↦ (3 / 10 : ℝ) ^ n * R) atTop (𝓝 0) := by
        simpa using
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).mul_const R
      obtain ⟨N, hN⟩ := (htend.eventually (eventually_lt_nhds hck_pos)).exists_forall_of_atTop
      have hge_N : ∀ n ≥ N, ‖c k‖ ≤ ‖fourierCoeff (⇑(S n)) k‖ := fun n hn ↦ by
        have hnotbad : ¬ dlkkBad c (S n) n k := by
          intro hbad
          have hle1 : ‖c k‖ ^ 2 ≤ dlkkTailEnergy c (S n) n := by
            have hs := summable_dlkkTailEnergy c hc (S n) n
            have hsingle := hs.le_tsum k (fun _ _ ↦ by classical split_ifs <;> positivity)
            simpa [dlkkTailEnergy, hbad] using hsingle
          have hlt2 : ((3 / 10 : ℝ) ^ n * R) ^ 2 < ‖c k‖ ^ 2 := by
            exact sq_lt_sq' (by linarith [hN n hn, show 0 ≤ (3 / 10 : ℝ) ^ n * R by positivity])
              (hN n hn)
          linarith [(state n).property]
        have hge := not_lt.mp hnotbad
        refine le_trans ?_ hge
        exact le_mul_of_one_le_left (norm_nonneg _)
          (by linarith [show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ n by positivity])
      have hfc_cont : Continuous (fun G : C(AddCircle T, ℂ) ↦ ‖fourierCoeff (⇑G) k‖) := by
        refine Metric.continuous_iff.mpr fun G ε hε ↦ ⟨ε, hε, fun H hHG ↦ ?_⟩
        rw [Real.dist_eq]
        have hdiff : |‖fourierCoeff (⇑H) k‖ - ‖fourierCoeff (⇑G) k‖| ≤
            ‖fourierCoeff (⇑H) k - fourierCoeff (⇑G) k‖ := abs_norm_sub_norm_le _ _
        refine hdiff.trans_lt (lt_of_le_of_lt ?_ hHG)
        have hlin : fourierCoeff (⇑H) k - fourierCoeff (⇑G) k =
            ∫ x : AddCircle T, fourier (-k) x • (H x - G x) ∂haarAddCircle := by
          have h1 : Integrable (fun x : AddCircle T ↦ fourier (-k) x • H x) haarAddCircle :=
            ((fourier (-k)).continuous.smul H.continuous).integrable_of_hasCompactSupport
              (.of_compactSpace _)
          have h2 : Integrable (fun x : AddCircle T ↦ fourier (-k) x • G x) haarAddCircle :=
            ((fourier (-k)).continuous.smul G.continuous).integrable_of_hasCompactSupport
              (.of_compactSpace _)
          simp only [fourierCoeff, ← integral_sub h1 h2, smul_sub]
        rw [hlin, dist_eq_norm]
        refine (norm_integral_le_of_norm_le (integrable_const ‖H - G‖)
          (Eventually.of_forall fun x ↦ ?_)).trans_eq (by simp)
        rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul]
        exact ContinuousMap.norm_coe_le_norm (H - G) x
      exact le_of_tendsto_of_tendsto tendsto_const_nhds (hfc_cont.continuousAt.tendsto.comp hF_lim)
        (eventually_atTop.mpr ⟨N, hge_N⟩)

/-- `Memℓp` wrapper for `AddCircle.exists_continuousMap_fourierCoeff_ge`. -/
theorem exists_continuousMap_fourierCoeff_ge_memℓp {c : ℤ → ℂ} (hc : Memℓp c 2) :
    ∃ F : C(AddCircle T, ℂ),
      (∀ k : ℤ, ‖c k‖ ≤ ‖fourierCoeff (⇑F) k‖) ∧
        ‖F‖ ≤ 1250 * √(∑' k : ℤ, ‖c k‖ ^ 2) :=
  exists_continuousMap_fourierCoeff_ge c (by simpa [Memℓp] using hc)

end ContinuousMajorant

end AddCircle

/-! ### 3. Kislyakov-Type Band-Limited Analytic Polynomial Majorants -/

namespace Polynomial

/-- The $n$-th dyadic frequency block on $\mathbb{N}$: $I_0 = \{0, 1\}$ and $I_n = [2^n, 2^{n+1})$
for $n \ge 1$. -/
@[expose] def dyadicBlock (n : ℕ) : Finset ℕ :=
  if n = 0 then {0, 1} else Finset.Ico (2 ^ n) (2 ^ (n + 1))

/-- Definitional formula for `Polynomial.dyadicBlock`. -/
theorem dyadicBlock_def (n : ℕ) :
    dyadicBlock n = if n = 0 then {0, 1} else Finset.Ico (2 ^ n) (2 ^ (n + 1)) := rfl

/-- The `0`-th dyadic frequency block is `{0, 1}`. -/
@[simp, grind =] theorem dyadicBlock_zero : dyadicBlock 0 = ({0, 1} : Finset ℕ) := rfl

/-- For `n ≠ 0`, `dyadicBlock n = Finset.Ico (2 ^ n) (2 ^ (n + 1))`. -/
@[simp, grind =] theorem dyadicBlock_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    dyadicBlock n = Finset.Ico (2 ^ n) (2 ^ (n + 1)) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hn

/-- For `n ≤ 1`, `(dyadicBlock n).card = 2` and every `k ∈ dyadicBlock n` satisfies `k < 4`. -/
theorem card_dyadicBlock_le_one {n : ℕ} (hn : n ≤ 1) :
    (dyadicBlock n).card = 2 ∧ ∀ k ∈ dyadicBlock n, k < 4 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
  · refine ⟨by decide, fun k hk ↦ ?_⟩
    simp only [dyadicBlock_zero, Finset.mem_insert, Finset.mem_singleton] at hk
    omega
  · refine ⟨by decide, fun k hk ↦ ?_⟩
    simp only [dyadicBlock_of_ne_zero one_ne_zero, Finset.mem_Ico] at hk
    omega

private lemma support_sum_monomial_subset (s : Finset ℕ) (a : ℕ → ℂ) :
    (∑ k ∈ s, Polynomial.monomial k (a k)).support ⊆ s := by
  intro m hm
  by_contra hm_not
  apply Polynomial.mem_support_iff.mp hm
  rw [← Polynomial.lcoeff_apply, map_sum]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply, ite_eq_right_iff]
  exact fun hkm ↦ absurd (hkm ▸ hk) hm_not

private lemma coeff_sum_monomial_of_mem {s : Finset ℕ} (a : ℕ → ℂ) {m : ℕ} (hm : m ∈ s) :
    (∑ k ∈ s, Polynomial.monomial k (a k)).coeff m = a m := by
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply]
  rw [Finset.sum_ite_eq, ite_eq_left hm]

private lemma valleePoussinKernel_eq_sum {T : ℝ} (N : ℕ) (x : AddCircle T) :
    AddCircle.valleePoussinKernel N x =
      ∑ j ∈ Finset.Ioo (-(2 * (N : ℤ))) (2 * (N : ℤ)),
        (AddCircle.valleePoussinWeight N j : ℂ) * AddCircle.fourier j x := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [AddCircle.valleePoussinKernel_apply, AddCircle.circleFejerKernel_def,
    AddCircle.circleFejerKernel_def, Finset.mul_sum]
  dsimp only
  have hsub : Finset.Ioo (-(N : ℤ)) N ⊆ Finset.Ioo (-(2 * (N : ℤ))) (2 * (N : ℤ)) := fun j hj ↦ by
    rw [Finset.mem_Ioo] at hj ⊢; omega
  have hfejerN :
      ∑ j ∈ Finset.Ioo (-(N : ℤ)) N,
          ((1 - |(j : ℝ)| / N : ℝ) : ℂ) * AddCircle.fourier j x =
        ∑ j ∈ Finset.Ioo (-(2 * (N : ℤ))) (2 * (N : ℤ)),
          ((max 0 (1 - |(j : ℝ)| / N) : ℝ) : ℂ) * AddCircle.fourier j x := by
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Ioo] at hj
      have hle : |(j : ℝ)| / N ≤ 1 := (div_le_one hNp).mpr
        (abs_le.mpr ⟨by exact_mod_cast hj.1.le, by exact_mod_cast hj.2.le⟩)
      rw [max_eq_right (sub_nonneg.mpr hle)]
    · intro j hj1 hj2
      rw [Finset.mem_Ioo] at hj2
      have hge : 1 ≤ |(j : ℝ)| / N := (one_le_div hNp).mpr (by
        rw [← Int.cast_abs, ← Nat.cast_natAbs]
        exact Nat.cast_le.mpr (by omega))
      rw [max_eq_left (sub_nonpos.mpr hge), Complex.ofReal_zero, zero_mul]
  rw [show ((2 * N : ℕ) : ℤ) = 2 * (N : ℤ) by push_cast; ring, hfejerN, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_Ioo] at hj
  have hle2 : |(j : ℝ)| / (2 * (N : ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr
    (abs_le.mpr ⟨by exact_mod_cast hj.1.le, by exact_mod_cast hj.2.le⟩)
  rw [AddCircle.valleePoussinWeight_def, ite_eq_right_iff.mpr fun h ↦ absurd h hN.ne',
    max_eq_right (sub_nonneg.mpr hle2)]
  push_cast
  ring

private lemma modulated_valleePoussin_eq_sum {T : ℝ} (N : ℕ) (x : AddCircle T) :
    AddCircle.fourier (3 * (N : ℤ)) x * AddCircle.valleePoussinKernel N x =
      ∑ k ∈ Finset.Ioo N (5 * N),
        (AddCircle.valleePoussinWeight N ((k : ℤ) - 3 * N) : ℂ) * AddCircle.fourier (k : ℤ) x := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  rw [valleePoussinKernel_eq_sum, Finset.mul_sum]
  refine Finset.sum_nbij (fun j : ℤ ↦ (j + 3 * (N : ℤ)).toNat) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_Ioo] at hj ⊢
    omega
  · intro j₁ hj₁ j₂ hj₂ h
    rw [Finset.mem_coe, Finset.mem_Ioo] at hj₁ hj₂
    dsimp only at h
    omega
  · intro k hk
    rw [Finset.mem_coe, Finset.mem_Ioo] at hk
    refine ⟨(k : ℤ) - 3 * (N : ℤ), Finset.mem_coe.mpr (Finset.mem_Ioo.mpr (by omega)), by
      dsimp only; omega⟩
  · intro j hj
    rw [Finset.mem_Ioo] at hj
    have hnat : (((j + 3 * (N : ℤ)).toNat : ℕ) : ℤ) = j + 3 * (N : ℤ) := by omega
    rw [hnat, show j + 3 * (N : ℤ) - 3 * (N : ℤ) = j by ring, AddCircle.fourier_add]
    ring

/-- **Modulated de la Vallée Poussin analytic polynomial majorant**: for every $N \ge 1$ and
complex weights $(c_k)_{k \in \mathbb{N}}$, there exists $g \in \mathbb{C}[X]$ supported in
$(N, 5N)$ such that $|g_k| \ge |c_k|$ for all $k \in [2N, 4N)$ and
$\|g\|_{\mathbb{T}} \le 3750\,(\sum_{k=2N}^{4N-1} |c_k|^2)^{1/2}$. -/
theorem exists_analyticMajorant_Ico {N : ℕ} (hN : 1 ≤ N) (c : ℕ → ℂ) :
    ∃ g : ℂ[X],
      (∀ k ∈ Finset.Ico (2 * N) (4 * N), ‖c k‖ ≤ ‖g.coeff k‖) ∧
      g.circleSupNorm ≤ 3750 * √(∑ k ∈ Finset.Ico (2 * N) (4 * N), ‖c k‖ ^ 2) ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 →
        ‖g.eval z‖ ≤ 3750 * √(∑ k ∈ Finset.Ico (2 * N) (4 * N), ‖c k‖ ^ 2)) ∧
      g.support ⊆ Finset.Ioo N (5 * N) := by
  let : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let cInt : ℤ → ℂ := fun k ↦ if 2 * (N : ℤ) ≤ k ∧ k < 4 * (N : ℤ) then c k.toNat else 0
  have hc_sum : Summable fun k : ℤ ↦ ‖cInt k‖ ^ 2 := by
    refine summable_of_ne_finset_zero (s := Finset.Ico (2 * (N : ℤ)) (4 * (N : ℤ))) fun k hk ↦ ?_
    rw [Finset.mem_Ico] at hk
    simp [cInt, hk]
  have htsum_eq : ∑' k : ℤ, ‖cInt k‖ ^ 2 = ∑ k ∈ Finset.Ico (2 * N) (4 * N), ‖c k‖ ^ 2 := by
    rw [tsum_eq_sum (s := Finset.Ico (2 * (N : ℤ)) (4 * (N : ℤ))) (fun k hk ↦ by
      rw [Finset.mem_Ico] at hk; simp [cInt, hk])]
    refine Finset.sum_nbij (fun k : ℤ ↦ k.toNat) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Ico] at hk ⊢; omega
    · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_coe, Finset.mem_Ico] at hk₁ hk₂; dsimp at h; omega
    · intro k hk; rw [Finset.mem_coe, Finset.mem_Ico] at hk
      exact ⟨(k : ℤ), Finset.mem_coe.mpr (Finset.mem_Ico.mpr (by omega)), by simp⟩
    · intro k hk; rw [Finset.mem_Ico] at hk; simp [cInt, hk]
  obtain ⟨F, hF_fc, hF_norm⟩ := AddCircle.exists_continuousMap_fourierCoeff_ge
    (T := 2 * Real.pi) cInt hc_sum
  rw [htsum_eq] at hF_norm
  let a : ℕ → ℂ := fun k ↦
    (AddCircle.valleePoussinWeight N ((k : ℤ) - 3 * N) : ℂ) * AddCircle.fourierCoeff (⇑F) (k : ℤ)
  let g : ℂ[X] := ∑ k ∈ Finset.Ioo N (5 * N), Polynomial.monomial k (a k)
  have hg_supp : g.support ⊆ Finset.Ioo N (5 * N) :=
    support_sum_monomial_subset (Finset.Ioo N (5 * N)) a
  have hg_coeff (k : ℕ) (hk : k ∈ Finset.Ioo N (5 * N)) : g.coeff k = a k :=
    coeff_sum_monomial_of_mem a hk
  have hg_maj : ∀ k ∈ Finset.Ico (2 * N) (4 * N), ‖c k‖ ≤ ‖g.coeff k‖ := fun k hk ↦ by
    have hk_ioo : k ∈ Finset.Ioo N (5 * N) := by
      rw [Finset.mem_Ico] at hk; rw [Finset.mem_Ioo]; omega
    rw [hg_coeff k hk_ioo]
    dsimp only [a]
    have hw : AddCircle.valleePoussinWeight N ((k : ℤ) - 3 * N) = 1 := by
      refine AddCircle.valleePoussinWeight_of_abs_le hN ?_
      rw [Finset.mem_Ico] at hk
      have h1 : (2 * N : ℝ) ≤ k := by exact_mod_cast hk.1
      have h2 : (k : ℝ) ≤ 4 * N := by exact_mod_cast hk.2.le
      push_cast; rw [abs_le]; constructor <;> linarith
    rw [hw, Complex.ofReal_one, one_mul]
    have hfk := hF_fc (k : ℤ)
    rw [Finset.mem_Ico] at hk
    have hk1 : 2 * (N : ℤ) ≤ (k : ℤ) := by omega
    have hk2 : (k : ℤ) < 4 * (N : ℤ) := by omega
    simpa [cInt, hk1, hk2] using hfk
  let W : AddCircle (2 * Real.pi) → ℂ := fun x ↦
    AddCircle.fourier (3 * (N : ℤ)) x * AddCircle.valleePoussinKernel N x
  have hW_int : Integrable W AddCircle.haarAddCircle :=
    ((AddCircle.fourier (3 * (N : ℤ))).continuous.mul
      (AddCircle.continuous_valleePoussinKernel N)).integrable_of_hasCompactSupport
        (.of_compactSpace _)
  have hW_l1 : ∫ y : AddCircle (2 * Real.pi), ‖W y‖ ∂AddCircle.haarAddCircle ≤ 3 := by
    have hnorm : ∀ y : AddCircle (2 * Real.pi), ‖W y‖ = ‖AddCircle.valleePoussinKernel N y‖ :=
      fun y ↦ by dsimp only [W]; rw [norm_mul, AddCircle.fourier_apply, Circle.norm_coe, one_mul]
    simp_rw [hnorm]
    exact AddCircle.integral_norm_valleePoussinKernel_le N
  have hg_toAddCircle (x : AddCircle (2 * Real.pi)) :
      g.toAddCircle x = AddCircle.circleConv W (⇑F) x := by
    have hto : g.toAddCircle = ∑ k ∈ Finset.Ioo N (5 * N), a k • AddCircle.fourier (k : ℤ) := by
      dsimp only [g]
      rw [map_sum]
      exact Finset.sum_congr rfl fun k _ ↦ Polynomial.toAddCircle_monomial_eq_smul_fourier
    rw [hto, FunLike.coe_sum, Finset.sum_apply, AddCircle.circleConv_apply]
    dsimp only [W]
    simp_rw [modulated_valleePoussin_eq_sum N, Finset.sum_smul]
    have hint_k (k : ℕ) : Integrable (fun y : AddCircle (2 * Real.pi) ↦
        ((AddCircle.valleePoussinWeight N ((k : ℤ) - 3 * N) : ℂ) *
          AddCircle.fourier (k : ℤ) y) • F (x - y)) AddCircle.haarAddCircle :=
      AddCircle.integrable_circleConv_slice_of_continuous_left
        (continuous_const.mul (AddCircle.fourier (k : ℤ)).continuous)
        (F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)) x
    rw [integral_finsetSum (Finset.Ioo N (5 * N)) fun k _ ↦ hint_k k]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, a, mul_assoc,
      integral_const_mul]
    have hconv :
        ∫ y : AddCircle (2 * Real.pi), AddCircle.fourier (k : ℤ) y * F (x -
            y) ∂AddCircle.haarAddCircle =
          AddCircle.fourier (k : ℤ) x * AddCircle.fourierCoeff (⇑F) (k : ℤ) := by
      simpa [AddCircle.circleConv_apply, smul_eq_mul] using
        AddCircle.circleConv_fourier_left (n := (k : ℤ)) (⇑F) x
    rw [hconv]
    ring
  have hg_circle : g.circleSupNorm ≤ 3750 * √(∑ k ∈ Finset.Ico (2 * N) (4 * N), ‖c k‖ ^ 2) := by
    rw [Polynomial.circleSupNorm_eq_norm_toAddCircle]
    have hbd : ∀ x : AddCircle (2 * Real.pi), ‖g.toAddCircle x‖ ≤ 3 * ‖F‖ := fun x ↦ by
      rw [hg_toAddCircle x]
      refine (AddCircle.norm_circleConv_le_of_norm_le hW_int
        (fun z ↦ ContinuousMap.norm_coe_le_norm F z) x).trans ?_
      exact mul_le_mul_of_nonneg_right hW_l1 (norm_nonneg F)
    have hg_norm : ‖g.toAddCircle‖ ≤ 3 * ‖F‖ :=
      (ContinuousMap.norm_le _ (by positivity)).mpr hbd
    calc ‖g.toAddCircle‖ ≤ 3 * ‖F‖ := hg_norm
      _ ≤ 3 * (1250 * √(∑ k ∈ Finset.Ico (2 * N) (4 * N), ‖c k‖ ^ 2)) := by gcongr
      _ = 3750 * √(∑ k ∈ Finset.Ico (2 * N) (4 * N), ‖c k‖ ^ 2) := by ring
  exact ⟨g, hg_maj, hg_circle, fun z hz ↦
    (g.norm_eval_le_circleSupNorm_of_norm_le_one hz).trans hg_circle, hg_supp⟩

/-- **Kislyakov-type dyadic band-limited analytic polynomial majorant** (complex weights): for every
dyadic index $n \in \mathbb{N}$ and complex sequence $c : \mathbb{N} \to \mathbb{C}$, there exists
$g \in \mathbb{C}[X]$ majorizing `‖c k‖` on `dyadicBlock n`, bounded in disk/circle sup-norm by
$3750\,\|c\|_{\ell^2(\mathrm{dyadicBlock}\,n)}$, and band-limited to `[0, 4)` (`n ≤ 1`) or
`[2^{n-2}, 2^{n+2})` (`2 ≤ n`). -/
theorem exists_analyticMajorant_dyadic_complex (n : ℕ) (c : ℕ → ℂ) :
    ∃ g : ℂ[X],
      (∀ k ∈ dyadicBlock n, ‖c k‖ ≤ ‖g.coeff k‖) ∧
      g.circleSupNorm ≤ 3750 * √(∑ k ∈ dyadicBlock n, ‖c k‖ ^ 2) ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 →
        ‖g.eval z‖ ≤ 3750 * √(∑ k ∈ dyadicBlock n, ‖c k‖ ^ 2)) ∧
      (n ≤ 1 → g.support ⊆ dyadicBlock n ∧ ∀ k ∈ g.support, k < 4) ∧
      (2 ≤ n → ∀ k ∈ g.support, 2 ^ (n - 2) ≤ k ∧ k < 2 ^ (n + 2)) := by
  by_cases hn : n ≤ 1
  · let g : ℂ[X] := ∑ k ∈ dyadicBlock n, Polynomial.monomial k (c k)
    have hg_supp : g.support ⊆ dyadicBlock n :=
      support_sum_monomial_subset (dyadicBlock n) c
    have hg_coeff (k : ℕ) (hk : k ∈ dyadicBlock n) : g.coeff k = c k :=
      coeff_sum_monomial_of_mem c hk
    obtain ⟨hcard, hlt4⟩ := card_dyadicBlock_le_one hn
    have hg_l1 : g.l1Norm ≤ √2 * √(∑ k ∈ dyadicBlock n, ‖c k‖ ^ 2) := by
      rw [g.l1Norm_eq_sum_of_support_subset hg_supp]
      have hsq : (∑ k ∈ dyadicBlock n, ‖g.coeff k‖) ^ 2 ≤
          2 * ∑ k ∈ dyadicBlock n, ‖c k‖ ^ 2 := by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (dyadicBlock n) (fun _ ↦ (1 : ℝ))
          (fun k ↦ ‖c k‖)
        have heq : ∑ k ∈ dyadicBlock n, ‖g.coeff k‖ = ∑ k ∈ dyadicBlock n, ‖c k‖ :=
          Finset.sum_congr rfl fun k hk ↦ by rw [hg_coeff k hk]
        rw [heq]
        simpa [hcard] using hcs
      rw [← Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _), ← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt hsq
    have hg_circle : g.circleSupNorm ≤ 3750 * √(∑ k ∈ dyadicBlock n, ‖c k‖ ^ 2) := by
      have hsqrt2 : √2 ≤ 3750 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3750)]
        exact Real.sqrt_le_sqrt (by norm_num)
      refine g.circleSupNorm_le_l1Norm.trans (hg_l1.trans ?_)
      exact mul_le_mul_of_nonneg_right hsqrt2 (Real.sqrt_nonneg _)
    refine ⟨g, fun k hk ↦ by rw [hg_coeff k hk], hg_circle, fun z hz ↦
      (g.norm_eval_le_circleSupNorm_of_norm_le_one hz).trans hg_circle,
      fun _ ↦ ⟨hg_supp, fun k hk ↦ hlt4 k (hg_supp hk)⟩, fun hn2 ↦ absurd hn2 (by omega)⟩
  · have hn2 : 2 ≤ n := by omega
    have hn0 : n ≠ 0 := by omega
    let N : ℕ := 2 ^ (n - 1)
    have hN1 : 1 ≤ N := Nat.one_le_two_pow
    have h2N : 2 * N = 2 ^ n := by
      dsimp only [N]
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have h4N : 4 * N = 2 ^ (n + 1) := by
      dsimp only [N]
      calc 4 * 2 ^ (n - 1) = 2 ^ 2 * 2 ^ (n - 1) := by norm_num
        _ = 2 ^ (2 + (n - 1)) := (pow_add 2 2 (n - 1)).symm
        _ = 2 ^ (n + 1) := by congr 1; omega
    obtain ⟨g, hg_maj, hg_circle, hg_eval, hg_supp⟩ := exists_analyticMajorant_Ico hN1 c
    rw [h2N, h4N, ← dyadicBlock_of_ne_zero hn0] at hg_maj hg_circle hg_eval
    refine ⟨g, hg_maj, hg_circle, hg_eval, fun hn1 ↦ absurd hn1 (by omega), fun _ k hk ↦ ?_⟩
    have hkoo := Finset.mem_Ioo.mp (hg_supp hk)
    refine ⟨?_, ?_⟩
    · have hpow : 2 ^ (n - 2) ≤ N := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · have hpow : 5 * N ≤ 2 ^ (n + 2) := by
        calc 5 * N ≤ 8 * N := by omega
          _ = 2 ^ 3 * 2 ^ (n - 1) := by norm_num [N]
          _ = 2 ^ (3 + (n - 1)) := (pow_add 2 3 (n - 1)).symm
          _ = 2 ^ (n + 2) := by congr 1; omega
      omega

/-- **Kislyakov-type dyadic band-limited analytic polynomial majorant** (real weights):
produces `g : ℂ[X]` with `|t k| ≤ ‖g.coeff k‖` on `dyadicBlock n`, uniform disk/circle norm
`≤ 3750 * √(∑ k ∈ dyadicBlock n, (t k) ^ 2)`, and dyadic frequency support. -/
theorem exists_analyticMajorant_dyadic (n : ℕ) (t : ℕ → ℝ) :
    ∃ g : ℂ[X],
      (∀ k ∈ dyadicBlock n, |t k| ≤ ‖g.coeff k‖) ∧
      g.circleSupNorm ≤ 3750 * √(∑ k ∈ dyadicBlock n, (t k) ^ 2) ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 →
        ‖g.eval z‖ ≤ 3750 * √(∑ k ∈ dyadicBlock n, (t k) ^ 2)) ∧
      (n ≤ 1 → g.support ⊆ dyadicBlock n ∧ ∀ k ∈ g.support, k < 4) ∧
      (2 ≤ n → ∀ k ∈ g.support, 2 ^ (n - 2) ≤ k ∧ k < 2 ^ (n + 2)) := by
  simpa [Complex.norm_real] using exists_analyticMajorant_dyadic_complex n (fun k ↦ (t k : ℂ))

/-- Nonnegative-weight convenience wrapper for `Polynomial.exists_analyticMajorant_dyadic`. -/
theorem exists_analyticMajorant_dyadic_nonneg (n : ℕ) {t : ℕ → ℝ}
    (ht : ∀ k ∈ dyadicBlock n, 0 ≤ t k) :
    ∃ g : ℂ[X],
      (∀ k ∈ dyadicBlock n, t k ≤ ‖g.coeff k‖) ∧
      g.circleSupNorm ≤ 3750 * √(∑ k ∈ dyadicBlock n, (t k) ^ 2) ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 →
        ‖g.eval z‖ ≤ 3750 * √(∑ k ∈ dyadicBlock n, (t k) ^ 2)) ∧
      (n ≤ 1 → g.support ⊆ dyadicBlock n ∧ ∀ k ∈ g.support, k < 4) ∧
      (2 ≤ n → ∀ k ∈ g.support, 2 ^ (n - 2) ≤ k ∧ k < 2 ^ (n + 2)) := by
  obtain ⟨g, h1, h2, h3, h4, h5⟩ := exists_analyticMajorant_dyadic n t
  exact ⟨g, fun k hk ↦ (abs_of_nonneg (ht k hk)) ▸ h1 k hk, h2, h3, h4, h5⟩

end Polynomial

/-! ### 4. Sharpness of $\ell^2$ Summability and Concrete Sequence Witnesses -/

namespace AddCircle

section SharpnessWitnesses

variable {T : ℝ} [Fact (0 < T)]

/-- **$L^2$ necessity of square-summability**: if `c : ℤ → ℂ` fails to be square-summable, no
$f \in L^2(\mathrm{AddCircle}\,T, \mathbb{C})$ can satisfy `‖c k‖ ≤ ‖fourierCoeff f k‖` for all
`k : ℤ`. -/
theorem not_exists_lp_fourierCoeff_ge_of_not_summable_sq {c : ℤ → ℂ}
    (hc : ¬ Summable fun k : ℤ ↦ ‖c k‖ ^ 2) :
    ¬ ∃ f : Lp ℂ 2 (haarAddCircle (T := T)), ∀ k : ℤ, ‖c k‖ ≤ ‖fourierCoeff f k‖ := by
  rintro ⟨f, hf⟩
  apply hc
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
    (fun k ↦ pow_le_pow_left₀ (norm_nonneg _) (hf k) 2) ?_
  exact (hasSum_sq_fourierCoeff (T := T) f).summable

/-- **Sharpness of $\ell^2$ for continuous majorants**: if `c : ℤ → ℂ` is not square-summable,
no `F : C(AddCircle T, ℂ)` satisfies `‖c k‖ ≤ ‖fourierCoeff (⇑F) k‖` for all `k : ℤ`. -/
theorem not_exists_continuousMap_fourierCoeff_ge_of_not_summable_sq {c : ℤ → ℂ}
    (hc : ¬ Summable fun k : ℤ ↦ ‖c k‖ ^ 2) :
    ¬ ∃ F : C(AddCircle T, ℂ), ∀ k : ℤ, ‖c k‖ ≤ ‖fourierCoeff (⇑F) k‖ := by
  rintro ⟨F, hF⟩
  refine not_exists_lp_fourierCoeff_ge_of_not_summable_sq (T := T) hc
    ⟨ContinuousMap.toLp 2 haarAddCircle ℂ F, fun k ↦ ?_⟩
  rw [fourierCoeff_toLp]
  exact hF k

/-- Square-summability of the harmonic witness `k ↦ ((|(k : ℝ)| + 1)⁻¹ : ℂ)` on `ℤ`. -/
theorem summable_sq_harmonic :
    Summable fun k : ℤ ↦ ‖((1 / (|(k : ℝ)| + 1) : ℝ) : ℂ)‖ ^ 2 := by
  have hnat : Summable fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 2 := by
    have h2 : Summable fun n : ℕ ↦ 1 / (n : ℝ) ^ 2 :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    exact_mod_cast (summable_nat_add_iff 1).mpr h2
  refine Summable.of_nat_of_neg ?_ ?_
  · refine hnat.congr fun n ↦ ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), Int.cast_natCast,
      abs_of_nonneg (Nat.cast_nonneg n)]
    field_simp
  · refine hnat.congr fun n ↦ ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), Int.cast_neg, abs_neg,
      Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n)]
    field_simp

/-- **Positive explicit witness**: the harmonic sequence `(|k| + 1)⁻¹` admits a continuous Fourier
majorant `F : C(AddCircle T, ℂ)` with `‖F‖ ≤ 1250 * √(∑' k : ℤ, ‖((1 / (|k| + 1) : ℝ) : ℂ)‖^2)`. -/
theorem exists_continuousMap_fourierCoeff_ge_harmonic :
    ∃ F : C(AddCircle T, ℂ),
      (∀ k : ℤ, 1 / (|(k : ℝ)| + 1) ≤ ‖fourierCoeff (⇑F) k‖) ∧
        ‖F‖ ≤ 1250 * √(∑' k : ℤ, ‖((1 / (|(k : ℝ)| + 1) : ℝ) : ℂ)‖ ^ 2) := by
  obtain ⟨F, h1, h2⟩ := exists_continuousMap_fourierCoeff_ge (T := T)
    (fun k : ℤ ↦ ((1 / (|(k : ℝ)| + 1) : ℝ) : ℂ)) summable_sq_harmonic
  refine ⟨F, fun k ↦ ?_, h2⟩
  have hk := h1 k
  rwa [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hk

/-- Failure of square-summability for `k ↦ ((1 / √(|(k : ℝ)| + 1) : ℝ) : ℂ)` on `ℤ`. -/
theorem not_summable_sq_inv_sqrt :
    ¬ Summable fun k : ℤ ↦ ‖((1 / √(|(k : ℝ)| + 1) : ℝ) : ℂ)‖ ^ 2 := by
  intro hsum
  have hnat : Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ := by
    refine (hsum.comp_injective Nat.cast_injective).congr fun n ↦ ?_
    dsimp only [Function.comp_apply]
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), Int.cast_natCast,
      abs_of_nonneg (Nat.cast_nonneg n), one_div, inv_pow, Real.sq_sqrt (by positivity),
      Nat.cast_add, Nat.cast_one]
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp hnat)

/-- **Negative explicit witness**: the non-`ℓ²` sequence `(|k| + 1)^{-1/2}` admits no continuous
Fourier majorant on `AddCircle T`. -/
theorem not_exists_continuousMap_fourierCoeff_ge_inv_sqrt :
    ¬ ∃ F : C(AddCircle T, ℂ), ∀ k : ℤ, 1 / √(|(k : ℝ)| + 1) ≤ ‖fourierCoeff (⇑F) k‖ := by
  have heq : ¬ ∃ F : C(AddCircle T, ℂ),
      ∀ k : ℤ, ‖((1 / √(|(k : ℝ)| + 1) : ℝ) : ℂ)‖ ≤ ‖fourierCoeff (⇑F) k‖ :=
    not_exists_continuousMap_fourierCoeff_ge_of_not_summable_sq (T := T) not_summable_sq_inv_sqrt
  rintro ⟨F, hF⟩
  refine heq ⟨F, fun k ↦ ?_⟩
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact hF k

end SharpnessWitnesses

end AddCircle

namespace Polynomial

/-- **Concrete dyadic unit-weight witness**: for every `n : ℕ`, there exists a band-limited
analytic polynomial `g : ℂ[X]` with `1 ≤ ‖g.coeff k‖` for all `k ∈ dyadicBlock n` and
`g.circleSupNorm ≤ 3750 * √((dyadicBlock n).card : ℝ)`. -/
theorem exists_analyticMajorant_dyadic_unit (n : ℕ) :
    ∃ g : ℂ[X],
      (∀ k ∈ dyadicBlock n, 1 ≤ ‖g.coeff k‖) ∧
      g.circleSupNorm ≤ 3750 * √((dyadicBlock n).card : ℝ) ∧
      (n ≤ 1 → g.support ⊆ dyadicBlock n ∧ ∀ k ∈ g.support, k < 4) ∧
      (2 ≤ n → ∀ k ∈ g.support, 2 ^ (n - 2) ≤ k ∧ k < 2 ^ (n + 2)) := by
  obtain ⟨g, h1, h2, _, h4, h5⟩ := exists_analyticMajorant_dyadic n (fun _ ↦ 1)
  refine ⟨g, fun k hk ↦ ?_, ?_, h4, h5⟩
  · simpa using h1 k hk
  · simpa using h2

end Polynomial
