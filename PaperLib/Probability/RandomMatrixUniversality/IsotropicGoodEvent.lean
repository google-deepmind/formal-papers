module

public import PaperLib.Probability.RandomMatrixUniversality.IsotropicPartialExp

/-!
# Isotropic Control Scale, Linear LDIs, and Deterministic Good-Event Transfer

Defines the isotropic bootstrap control scale `isoControl N z B`, establishes linear large-deviation
inequalities for `isoLin` and `isoRowLin`, proves the deterministic good-event transfer into
`isoGoodSet` together with all entry/perturbation bounds needed for the isotropic moment recursion,
and gives the polynomial row-sum bound on `isoMainTerm` on `isoGoodSet`.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal InnerProductSpace Matrix NNReal Topology

namespace ProbabilityTheory

/-! ### Section 1: Isotropic control scale and domain estimates -/

section ControlScale

/-- Isotropic bootstrap control parameter
`Ψ_B(z) = √((Im m_sc(z) + B) / (N Im z)) + (N Im z)⁻¹`. -/
@[expose] def isoControl (N : ℕ) (z : ℂ) (B : ℝ) : ℝ :=
  Real.sqrt (((resolventTransform (semicircleReal 0 1) z).im + B) / ((N : ℝ) * z.im)) +
    ((N : ℝ) * z.im)⁻¹

theorem isoControl_zero_eq (N : ℕ) (z : ℂ) : isoControl N z 0 = localLawControl N z := by
  simp [isoControl, localLawControl_def]

theorem isoControl_nonneg {N : ℕ} {z : ℂ} (hz : 0 < z.im) (B : ℝ) : 0 ≤ isoControl N z B := by
  unfold isoControl
  positivity

theorem inv_mul_im_le_isoControl {N : ℕ} {z : ℂ} (B : ℝ) :
    ((N : ℝ) * z.im)⁻¹ ≤ isoControl N z B := by
  unfold isoControl
  exact le_add_of_nonneg_left (Real.sqrt_nonneg _)

theorem localLawControl_le_isoControl {N : ℕ} {z : ℂ} (hz : 0 < z.im) {B : ℝ} (hB : 0 ≤ B) :
    localLawControl N z ≤ isoControl N z B := by
  rw [← isoControl_zero_eq]
  unfold isoControl
  refine add_le_add (Real.sqrt_le_sqrt ?_) le_rfl
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem im_add_div_im_le_isoControl_sq {N : ℕ} (hN : 1 ≤ N) {z : ℂ} (hz : 0 < z.im)
    {B : ℝ} (hB : 0 ≤ B) :
    ((resolventTransform (semicircleReal 0 1) z).im + B) / z.im ≤
      (N : ℝ) * isoControl N z B ^ 2 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have him_nn : 0 ≤ (resolventTransform (semicircleReal 0 1) z).im :=
    (im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz).le
  set a : ℝ := Real.sqrt (((resolventTransform (semicircleReal 0 1) z).im + B) / ((N : ℝ) * z.im))
  have ha_sq : a ^ 2 = ((resolventTransform (semicircleReal 0 1) z).im + B) / ((N : ℝ) * z.im) :=
    Real.sq_sqrt (by positivity)
  have ha_le : a ≤ isoControl N z B := le_add_of_nonneg_right (by positivity)
  calc ((resolventTransform (semicircleReal 0 1) z).im + B) / z.im
      = (N : ℝ) * (((resolventTransform (semicircleReal 0 1) z).im + B) / ((N : ℝ) * z.im)) := by
          field_simp [hN_pos.ne', hz.ne']
    _ = (N : ℝ) * a ^ 2 := by rw [ha_sq]
    _ ≤ (N : ℝ) * isoControl N z B ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) ha_le 2) hN_pos.le

theorem inv_mul_im_div_im_le_isoControl_sq {N : ℕ} (hN : 1 ≤ N) {z : ℂ} (hz : 0 < z.im) (B : ℝ) :
    ((N : ℝ) * z.im)⁻¹ / z.im ≤ (N : ℝ) * isoControl N z B ^ 2 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  calc ((N : ℝ) * z.im)⁻¹ / z.im
      = (N : ℝ) * (((N : ℝ) * z.im)⁻¹) ^ 2 := by field_simp [hN_pos.ne', hz.ne']
    _ ≤ (N : ℝ) * isoControl N z B ^ 2 :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (inv_mul_im_le_isoControl B) 2) hN_pos.le

theorem isoControl_div_im_le {N : ℕ} (hN : 1 ≤ N) {z : ℂ} (hz : 0 < z.im) (B : ℝ) :
    isoControl N z B / z.im ≤ (N : ℝ) * isoControl N z B ^ 2 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set a : ℝ := Real.sqrt (((resolventTransform (semicircleReal 0 1) z).im + B) / ((N : ℝ) * z.im))
  set b : ℝ := ((N : ℝ) * z.im)⁻¹
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 ≤ b := by positivity
  have hinv : z.im⁻¹ = (N : ℝ) * b := by dsimp only [b]; field_simp [hN_pos.ne', hz.ne']
  have hle : a * b + b ^ 2 ≤ (a + b) ^ 2 := by nlinarith
  calc isoControl N z B / z.im
      = (a + b) * z.im⁻¹ := by rw [div_eq_mul_inv]; rfl
    _ = (N : ℝ) * (a * b + b ^ 2) := by rw [hinv]; ring
    _ ≤ (N : ℝ) * (a + b) ^ 2 := mul_le_mul_of_nonneg_left hle hN_pos.le
    _ = (N : ℝ) * isoControl N z B ^ 2 := rfl

theorem isoControl_le_add_sqrt {N : ℕ} {z : ℂ} (hz : 0 < z.im) {B : ℝ} (hB : 0 ≤ B) :
    isoControl N z B ≤ localLawControl N z + Real.sqrt (B / ((N : ℝ) * z.im)) := by
  have him_nn : 0 ≤ (resolventTransform (semicircleReal 0 1) z).im :=
    (im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz).le
  have h1 : Real.sqrt (((resolventTransform (semicircleReal 0 1) z).im + B) / ((N : ℝ) * z.im)) ≤
      Real.sqrt ((resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * z.im)) +
        Real.sqrt (B / ((N : ℝ) * z.im)) := by
    rw [add_div, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤
      Real.sqrt ((resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * z.im)) +
        Real.sqrt (B / ((N : ℝ) * z.im)))]
    refine Real.sqrt_le_sqrt ?_
    rw [add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    nlinarith [Real.sqrt_nonneg ((resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * z.im)),
      Real.sqrt_nonneg (B / ((N : ℝ) * z.im))]
  rw [isoControl, localLawControl_def]
  linarith

theorem norm_le_two_mul_inv_of_mem_localLawDomain {N : ℕ} {τ : ℝ} {z : ℂ}
    (hz : z ∈ localLawDomain N τ τ⁻¹ τ⁻¹) : ‖z‖ ≤ 2 * τ⁻¹ := by
  rw [mem_localLawDomain_iff] at hz
  have hre : |z.re| ≤ τ⁻¹ := hz.1
  have him_nn : 0 ≤ z.im := by
    by_cases hN : N = 0
    · subst hN
      have h0 := hz.2.1; rw [Nat.cast_zero] at h0
      exact (Real.rpow_nonneg le_rfl _).trans h0
    · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
      exact (Real.rpow_pos_of_pos hNpos _).le.trans hz.2.1
  calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
    _ ≤ τ⁻¹ + τ⁻¹ := add_le_add hre (by rw [abs_of_nonneg him_nn]; exact hz.2.2)
    _ = 2 * τ⁻¹ := by ring

theorem mul_im_ge_rpow_of_mem_localLawDomain {N : ℕ} (hN : 1 ≤ N) {τ : ℝ} {z : ℂ}
    (hz : z ∈ localLawDomain N τ τ⁻¹ τ⁻¹) : (N : ℝ) ^ τ ≤ (N : ℝ) * z.im := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [mem_localLawDomain_iff] at hz
  calc (N : ℝ) ^ τ = (N : ℝ) ^ ((1 : ℝ) + (-(1 : ℝ) + τ)) := by congr 1; ring
    _ = (N : ℝ) * (N : ℝ) ^ (-(1 : ℝ) + τ) := by rw [Real.rpow_add hN_pos, Real.rpow_one]
    _ ≤ (N : ℝ) * z.im := mul_le_mul_of_nonneg_left hz.2.1 hN_pos.le

theorem im_pos_of_mem_localLawDomain_one {N : ℕ} (hN : 1 ≤ N) {τ : ℝ} {z : ℂ}
    (hz : z ∈ localLawDomain N τ τ⁻¹ τ⁻¹) : 0 < z.im := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  exact lt_of_lt_of_le (Real.rpow_pos_of_pos hN_pos _) ((mem_localLawDomain_iff.mp hz).2.1)

theorem localLawControl_le_two_rpow {N : ℕ} (hN : 1 ≤ N) {τ : ℝ} (hτ : 0 < τ) {z : ℂ}
    (hz : z ∈ localLawDomain N τ τ⁻¹ τ⁻¹) :
    localLawControl N z ≤ 2 * (N : ℝ) ^ (-(τ / 2)) := by
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hzim : 0 < z.im := im_pos_of_mem_localLawDomain_one hN hz
  have hNη : (N : ℝ) ^ τ ≤ (N : ℝ) * z.im := mul_im_ge_rpow_of_mem_localLawDomain hN hz
  have him_le : (resolventTransform (semicircleReal 0 1) z).im ≤ 1 :=
    im_resolventTransform_semicircleReal_zero_one_le_one hzim
  have hinv_le : ((N : ℝ) * z.im)⁻¹ ≤ (N : ℝ) ^ (-τ) := by
    rw [Real.rpow_neg hN_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hN_pos _) hNη
  have hsqrt_le : Real.sqrt ((resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * z.im)) ≤
      (N : ℝ) ^ (-(τ / 2)) := by
    have h1 : (resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * z.im) ≤
        (N : ℝ) ^ (-τ) := by
      rw [div_eq_mul_inv]
      exact (mul_le_mul_of_nonneg_right him_le (by positivity)).trans (by simpa using hinv_le)
    calc Real.sqrt ((resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * z.im))
        ≤ Real.sqrt ((N : ℝ) ^ (-τ)) := Real.sqrt_le_sqrt h1
      _ = (N : ℝ) ^ (-(τ / 2)) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN_pos.le]; congr 1; ring
  have hinv_le2 : (N : ℝ) ^ (-τ) ≤ (N : ℝ) ^ (-(τ / 2)) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  rw [localLawControl_def]
  linarith

theorem isoControl_le_three_rpow {N : ℕ} (hN : 1 ≤ N) {τ : ℝ} (hτ : 0 < τ) {z : ℂ}
    (hz : z ∈ localLawDomain N τ τ⁻¹ τ⁻¹) {B : ℝ}
    (hB : B ≤ 2 * (N : ℝ) ^ (τ / 8)) :
    isoControl N z B ≤ 3 * (N : ℝ) ^ (-(7 * τ / 16)) := by
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hzim : 0 < z.im := im_pos_of_mem_localLawDomain_one hN hz
  have hNη : (N : ℝ) ^ τ ≤ (N : ℝ) * z.im := mul_im_ge_rpow_of_mem_localLawDomain hN hz
  have him_le : (resolventTransform (semicircleReal 0 1) z).im ≤ 1 :=
    im_resolventTransform_semicircleReal_zero_one_le_one hzim
  have h1_le : (1 : ℝ) ≤ (N : ℝ) ^ (τ / 8) := Real.one_le_rpow hN1 (by positivity)
  have hnum : (resolventTransform (semicircleReal 0 1) z).im + B ≤ 3 * (N : ℝ) ^ (τ / 8) := by
    linarith
  have hfrac : ((resolventTransform (semicircleReal 0 1) z).im + B) / ((N : ℝ) * z.im) ≤
      3 * (N : ℝ) ^ (-(7 * τ / 8)) := by
    calc ((resolventTransform (semicircleReal 0 1) z).im + B) / ((N : ℝ) * z.im)
        ≤ (3 * (N : ℝ) ^ (τ / 8)) / (N : ℝ) ^ τ :=
          div_le_div₀ (by positivity) hnum (Real.rpow_pos_of_pos hN_pos _) hNη
      _ = 3 * (N : ℝ) ^ (-(7 * τ / 8)) := by
          rw [mul_div_assoc, ← Real.rpow_sub hN_pos]; congr 2; ring
  have hsqrt : Real.sqrt (((resolventTransform (semicircleReal 0 1) z).im + B) / ((N : ℝ) * z.im)) ≤
      2 * (N : ℝ) ^ (-(7 * τ / 16)) := by
    calc Real.sqrt (((resolventTransform (semicircleReal 0 1) z).im + B) / ((N : ℝ) * z.im))
        ≤ Real.sqrt (4 * (N : ℝ) ^ (-(7 * τ / 8))) :=
          Real.sqrt_le_sqrt (hfrac.trans (by
            nlinarith [Real.rpow_pos_of_pos hN_pos (-(7 * τ / 8))]))
      _ = Real.sqrt 4 * Real.sqrt ((N : ℝ) ^ (-(7 * τ / 8))) := Real.sqrt_mul (by norm_num) _
      _ = 2 * (N : ℝ) ^ (-(7 * τ / 16)) := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
            Real.sqrt_eq_rpow, ← Real.rpow_mul hN_pos.le]
          congr 2; ring
  have hinv : ((N : ℝ) * z.im)⁻¹ ≤ (N : ℝ) ^ (-(7 * τ / 16)) := by
    calc ((N : ℝ) * z.im)⁻¹ ≤ ((N : ℝ) ^ τ)⁻¹ := inv_anti₀ (Real.rpow_pos_of_pos hN_pos _) hNη
      _ = (N : ℝ) ^ (-τ) := (Real.rpow_neg hN_pos.le τ).symm
      _ ≤ (N : ℝ) ^ (-(7 * τ / 16)) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  rw [isoControl]
  linarith

theorem localLawControl_ge_inv_sqrt {N : ℕ} (hN : 1 ≤ N) {τ : ℝ} (hτ : 0 < τ) {z : ℂ}
    (hz : z ∈ localLawDomain N τ τ⁻¹ τ⁻¹) :
    (1 + 2 * τ⁻¹)⁻¹ * (Real.sqrt N)⁻¹ ≤ localLawControl N z := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hzim : 0 < z.im := im_pos_of_mem_localLawDomain_one hN hz
  have hz_le : ‖z‖ ≤ 2 * τ⁻¹ := norm_le_two_mul_inv_of_mem_localLawDomain hz
  have him_ge : z.im / (1 + 2 * τ⁻¹) ^ 2 ≤ (resolventTransform (semicircleReal 0 1) z).im := by
    calc z.im / (1 + 2 * τ⁻¹) ^ 2
        ≤ z.im / (1 + ‖z‖) ^ 2 :=
          div_le_div_of_nonneg_left hzim.le (by positivity)
            (pow_le_pow_left₀ (by positivity) (by linarith) 2)
      _ ≤ (resolventTransform (semicircleReal 0 1) z).im :=
          im_resolventTransform_semicircleReal_ge hzim
  have hfrac : ((1 + 2 * τ⁻¹)⁻¹ * (Real.sqrt N)⁻¹) ^ 2 ≤
      (resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * z.im) := by
    have hsq : ((1 + 2 * τ⁻¹)⁻¹ * (Real.sqrt N)⁻¹) ^ 2 =
        (z.im / (1 + 2 * τ⁻¹) ^ 2) / ((N : ℝ) * z.im) := by
      rw [mul_pow, inv_pow, inv_pow, Real.sq_sqrt hN_pos.le]
      have hpos : (0 : ℝ) < 1 + 2 * τ⁻¹ := by positivity
      field_simp [hN_pos.ne', hzim.ne', hpos.ne']
    rw [hsq]
    exact div_le_div_of_nonneg_right him_ge (by positivity)
  have hsqrt : (1 + 2 * τ⁻¹)⁻¹ * (Real.sqrt N)⁻¹ ≤
      Real.sqrt ((resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * z.im)) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (1 + 2 * τ⁻¹)⁻¹ * (Real.sqrt N)⁻¹)]
    exact Real.sqrt_le_sqrt hfrac
  rw [localLawControl_def]
  exact hsqrt.trans (le_add_of_nonneg_right (by positivity))

end ControlScale

/-! ### Section 2: Linear LDIs for `isoLin` and `isoRowLin` -/

section LinearLDI

theorem measureReal_norm_isoRowLin_gt_le {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    {c₁ c₂ c₃ : ℝ} (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (hN : 1 ≤ N)
    {z : ℂ} (v : Fin N → ℂ) (i : Fin N) (q : ℕ) (hq : 1 ≤ q) {K t : ℝ} (hK : 0 ≤ K) (ht : 0 < t)
    (hLp : ∀ a : Fin N,
      MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω a i) ((2 * q : ℕ) : ℝ≥0∞) P)
    (hmom : ∀ a : Fin N, ∀ m : ℕ, 2 ≤ m → m ≤ 2 * q →
      ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω a i‖ ^ m ∂P ≤ K ^ m) :
    P.real {ω | t / Real.sqrt N * Real.sqrt (∑ k : Fin N, ‖isoRowVec (H ω) z v i k‖ ^ 2) <
        ‖isoRowLin (H ω) z v i‖} ≤ ((2 * q : ℝ) * K / t) ^ (2 * q) := by
  have hWd := (isAsymptoticWignerMatrix_def _ _ _ _ _).mp hW
  have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  let ι := {x : Fin N // x ∉ insert i (∅ : Finset (Fin N))}
  let X : ι → Ω → ℂ := fun a ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω a.val i
  let coeff : Ω → ι → ℂ := fun ω a ↦ isoRowVec (H ω) z v i a.val
  have hindX : iIndepFun X P :=
    (iIndepFun_col_of_wigner hW ∅ i).comp (fun _ x ↦ ((Real.sqrt N : ℝ) : ℂ) * x)
      (fun _ ↦ measurable_const.mul measurable_id)
  have hmeasX : ∀ a : ι, Measurable (X a) := fun a ↦
    measurable_const.mul (hWd.2.2.2.2.1 a.val i)
  have hmeanX : ∀ a : ι, ∫ ω, X a ω ∂P = 0 := fun a ↦ by
    dsimp only [X]
    rw [integral_const_mul, hWd.2.2.2.2.2.2.2.1 a.val i, mul_zero]
  have hmeasC : Measurable coeff := by
    refine Measurable.of_eval fun a ↦ ?_
    have heq : (fun ω ↦ isoRowVec (H ω) z v i a.val) =
        fun ω ↦ isoRowVec (upperMatrix (wignerUpper H ω)) z v i a.val :=
      funext fun ω ↦ by rw [upperMatrix_wignerUpper (hW.isHermitian ω)]
    rw [heq]
    have hwu : Measurable (wignerUpper H) := (measurePreserving_wignerUpper hW).measurable
    exact (measurable_isoRowVec_upperMatrix z v i a.val).comp hwu
  have hXa : IndepFun (fun ω (a : ι) ↦ X a ω) coeff P := by
    have hind := indepFun_col_minorResolvent_of_wigner hW ∅ i z
    let φ₁ : (ι → ℂ) → (ι → ℂ) := fun u a ↦ ((Real.sqrt N : ℝ) : ℂ) * u a
    let φ₂ : (Fin N → Fin N → ℂ) → (ι → ℂ) := fun G a ↦ ∑ j : Fin N, star (v j) * G j a.val
    have hφ₁ : Measurable φ₁ :=
      Measurable.of_eval fun a ↦ measurable_const.mul (measurable_pi_apply a)
    have hφ₂ : Measurable φ₂ :=
      Measurable.of_eval fun a ↦ Finset.measurable_sum _ fun j _ ↦
        measurable_const.mul ((measurable_pi_apply a.val).comp (measurable_pi_apply j))
    exact hind.comp hφ₁ hφ₂
  have hsum_eq (ω : Ω) :
      ∑ a : ι, coeff ω a * X a ω = ((Real.sqrt N : ℝ) : ℂ) * isoRowLin (H ω) z v i := by
    have hsub : ∑ a : ι, isoRowVec (H ω) z v i a.val * H ω a.val i = isoRowLin (H ω) z v i := by
      rw [isoRowLin_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        isoRowVec_self, zero_mul, zero_add]
      refine Finset.sum_bij (fun (a : ι) _ ↦ a.val)
        (fun a _ ↦ Finset.mem_erase.mpr ⟨fun h ↦ a.property (Finset.mem_insert.mpr (Or.inl h)),
          Finset.mem_univ _⟩)
        (fun a _ b _ h ↦ Subtype.ext h)
        (fun k hk ↦ ⟨⟨k, by simpa using (Finset.mem_erase.mp hk).1⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [← hsub, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by dsimp only [coeff, X]; ring
  have hsq_eq (ω : Ω) :
      ∑ a : ι, ‖coeff ω a‖ ^ 2 = ∑ k : Fin N, ‖isoRowVec (H ω) z v i k‖ ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      isoRowVec_self, norm_zero, zero_pow two_ne_zero, zero_add]
    refine Finset.sum_bij (fun (a : ι) _ ↦ a.val)
      (fun a _ ↦ Finset.mem_erase.mpr ⟨fun h ↦ a.property (Finset.mem_insert.mpr (Or.inl h)),
        Finset.mem_univ _⟩)
      (fun a _ b _ h ↦ Subtype.ext h)
      (fun k hk ↦ ⟨⟨k, by simpa using (Finset.mem_erase.mp hk).1⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  have hset : {ω | t / Real.sqrt N * Real.sqrt (∑ k : Fin N, ‖isoRowVec (H ω) z v i k‖ ^ 2) <
        ‖isoRowLin (H ω) z v i‖} =
      {ω | t * Real.sqrt (∑ a : ι, ‖coeff ω a‖ ^ 2) < ‖∑ a : ι, coeff ω a * X a ω‖} := by
    ext ω
    simp only [mem_ofPred_eq, hsum_eq ω, hsq_eq ω, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hsqrt_pos.le]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hsqrt_pos, mul_comm (Real.sqrt N)]
  rw [hset]
  exact measureReal_norm_sum_mul_gt_le_of_indepFun hindX hmeasX hmeanX hmeasC hXa q hq
    (fun a ↦ hLp a.val) hK ht (fun a m hm1 hm2 ↦ hmom a.val m hm1 hm2)

theorem measureReal_norm_isoLin_gt_le {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    {c₁ c₂ c₃ : ℝ} (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (hN : 1 ≤ N)
    {z : ℂ} (v : Fin N → ℂ) (i : Fin N) (q : ℕ) (hq : 1 ≤ q) {K t : ℝ} (hK : 0 ≤ K) (ht : 0 < t)
    (hLp : ∀ a : Fin N,
      MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω a i) ((2 * q : ℕ) : ℝ≥0∞) P)
    (hmom : ∀ a : Fin N, ∀ m : ℕ, 2 ≤ m → m ≤ 2 * q →
      ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω a i‖ ^ m ∂P ≤ K ^ m) :
    P.real {ω | t / Real.sqrt N * Real.sqrt (∑ k : Fin N, ‖isoVec (H ω) z v i k‖ ^ 2) <
        ‖isoLin (H ω) z v i‖} ≤ ((2 * q : ℝ) * K / t) ^ (2 * q) := by
  have hWd := (isAsymptoticWignerMatrix_def _ _ _ _ _).mp hW
  have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  let ι := {x : Fin N // x ∉ insert i (∅ : Finset (Fin N))}
  let X : ι → Ω → ℂ := fun a ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω a.val i
  let coeff : Ω → ι → ℂ := fun ω a ↦ star (isoVec (H ω) z v i a.val)
  have hindX : iIndepFun X P :=
    (iIndepFun_col_of_wigner hW ∅ i).comp (fun _ x ↦ ((Real.sqrt N : ℝ) : ℂ) * x)
      (fun _ ↦ measurable_const.mul measurable_id)
  have hmeasX : ∀ a : ι, Measurable (X a) := fun a ↦
    measurable_const.mul (hWd.2.2.2.2.1 a.val i)
  have hmeanX : ∀ a : ι, ∫ ω, X a ω ∂P = 0 := fun a ↦ by
    dsimp only [X]
    rw [integral_const_mul, hWd.2.2.2.2.2.2.2.1 a.val i, mul_zero]
  have hmeasC : Measurable coeff := by
    refine Measurable.of_eval fun a ↦ ?_
    have heq : (fun ω ↦ star (isoVec (H ω) z v i a.val)) =
        fun ω ↦ star (isoVec (upperMatrix (wignerUpper H ω)) z v i a.val) :=
      funext fun ω ↦ by rw [upperMatrix_wignerUpper (hW.isHermitian ω)]
    rw [heq]
    have hwu : Measurable (wignerUpper H) := (measurePreserving_wignerUpper hW).measurable
    exact Complex.continuous_conj.measurable.comp
      ((measurable_isoVec_upperMatrix z v i a.val).comp hwu)
  have hXa : IndepFun (fun ω (a : ι) ↦ X a ω) coeff P := by
    have hind := indepFun_col_minorResolvent_of_wigner hW ∅ i z
    let φ₁ : (ι → ℂ) → (ι → ℂ) := fun u a ↦ ((Real.sqrt N : ℝ) : ℂ) * u a
    let φ₂ : (Fin N → Fin N → ℂ) → (ι → ℂ) :=
      fun G a ↦ star (∑ j : Fin N, G a.val j * v j)
    have hφ₁ : Measurable φ₁ :=
      Measurable.of_eval fun a ↦ measurable_const.mul (measurable_pi_apply a)
    have hφ₂ : Measurable φ₂ := by
      refine Measurable.of_eval fun a ↦ Complex.continuous_conj.measurable.comp
        (Finset.measurable_sum _ fun j _ ↦ ?_)
      have hterm : Measurable fun G : Fin N → Fin N → ℂ ↦ G a.val j :=
        (measurable_pi_apply j).comp (measurable_pi_apply a.val)
      exact hterm.mul_const (v j)
    exact hind.comp hφ₁ hφ₂
  have hsum_eq (ω : Ω) :
      ∑ a : ι, coeff ω a * X a ω = ((Real.sqrt N : ℝ) : ℂ) * star (isoLin (H ω) z v i) := by
    have hstar_lin : star (isoLin (H ω) z v i) =
        ∑ k : Fin N, star (isoVec (H ω) z v i k) * H ω k i := by
      rw [isoLin_def, star_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [star_mul]
      have hH : star (H ω i k) = H ω k i := by
        have h := congr_fun (congr_fun (hW.isHermitian ω).eq k) i
        simpa [Matrix.conjTranspose_apply] using h
      rw [hH]
    have hsub : ∑ a : ι, star (isoVec (H ω) z v i a.val) * H ω a.val i =
        star (isoLin (H ω) z v i) := by
      rw [hstar_lin, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        isoVec_self, star_zero, zero_mul, zero_add]
      refine Finset.sum_bij (fun (a : ι) _ ↦ a.val)
        (fun a _ ↦ Finset.mem_erase.mpr ⟨fun h ↦ a.property (Finset.mem_insert.mpr (Or.inl h)),
          Finset.mem_univ _⟩)
        (fun a _ b _ h ↦ Subtype.ext h)
        (fun k hk ↦ ⟨⟨k, by simpa using (Finset.mem_erase.mp hk).1⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [← hsub, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by dsimp only [coeff, X]; ring
  have hsq_eq (ω : Ω) :
      ∑ a : ι, ‖coeff ω a‖ ^ 2 = ∑ k : Fin N, ‖isoVec (H ω) z v i k‖ ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      isoVec_self, norm_zero, zero_pow two_ne_zero, zero_add]
    refine Finset.sum_bij (fun (a : ι) _ ↦ a.val)
      (fun a _ ↦ Finset.mem_erase.mpr ⟨fun h ↦ a.property (Finset.mem_insert.mpr (Or.inl h)),
        Finset.mem_univ _⟩)
      (fun a _ b _ h ↦ Subtype.ext h)
      (fun k hk ↦ ⟨⟨k, by simpa using (Finset.mem_erase.mp hk).1⟩, Finset.mem_univ _, rfl⟩)
      (fun a _ ↦ by simp [coeff])
  have hset : {ω | t / Real.sqrt N * Real.sqrt (∑ k : Fin N, ‖isoVec (H ω) z v i k‖ ^ 2) <
        ‖isoLin (H ω) z v i‖} =
      {ω | t * Real.sqrt (∑ a : ι, ‖coeff ω a‖ ^ 2) < ‖∑ a : ι, coeff ω a * X a ω‖} := by
    ext ω
    simp only [mem_ofPred_eq, hsum_eq ω, hsq_eq ω, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hsqrt_pos.le, norm_star]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hsqrt_pos, mul_comm (Real.sqrt N)]
  rw [hset]
  exact measureReal_norm_sum_mul_gt_le_of_indepFun hindX hmeasX hmeanX hmeasC hXa q hq
    (fun a ↦ hLp a.val) hK ht (fun a m hm1 hm2 ↦ hmom a.val m hm1 hm2)

end LinearLDI

/-! ### Section 3: Deterministic good-event transfer into `isoGoodSet` -/

section DeterministicTransfer

private theorem isoQuadMinor_im_div_im_le {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (hN : 1 ≤ N) {δ B : ℝ} (hδ0 : 0 < δ) (hB0 : 0 ≤ B)
    {z : ℂ} (hzim : 0 < z.im) {v : Fin N → ℂ} (hv_le1 : ∀ c, ‖v c‖ ≤ 1)
    (hquad_small : 2 * (N : ℝ) ^ (2 * δ) * ((N : ℝ) * z.im)⁻¹ ≤ 1 / 4)
    (hprior : (isoQuadMinor A ∅ z v).im ≤
      (resolventTransform (semicircleReal 0 1) z).im + B)
    (i : Fin N) (hGii_le2 : ‖minorResolvent A ∅ z i i‖ ≤ 2)
    (hlin_i : ‖isoLin A z v i‖ ≤
        (N : ℝ) ^ δ / Real.sqrt N * Real.sqrt (∑ k : Fin N, ‖isoVec A z v i k‖ ^ 2) ∧
      ‖isoRowLin A z v i‖ ≤
        (N : ℝ) ^ δ / Real.sqrt N * Real.sqrt (∑ k : Fin N, ‖isoRowVec A z v i k‖ ^ 2)) :
    (isoQuadMinor A (insert i ∅) z v).im / z.im ≤
      36 * (N : ℝ) ^ (2 * δ) * (N : ℝ) * isoControl N z B ^ 2 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hzim_ne : z.im ≠ 0 := hzim.ne'
  have hN2δ_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ (2 * δ) := Real.one_le_rpow hN1 (by positivity)
  set m := resolventTransform (semicircleReal 0 1) z
  have hXi_nn : 0 ≤ (isoQuadMinor A (insert i ∅) z v).im :=
    im_isoQuadMinor_nonneg hA (insert i ∅) hzim v
  set X := Real.sqrt (isoQuadMinor A (insert i ∅) z v).im
  have hX_nn : 0 ≤ X := Real.sqrt_nonneg _
  have hX_sq : X ^ 2 = (isoQuadMinor A (insert i ∅) z v).im := Real.sq_sqrt hXi_nn
  have hvec_sq : ∑ k : Fin N, ‖isoVec A z v i k‖ ^ 2 = X ^ 2 / z.im := by
    rw [sum_norm_sq_isoVec_eq hA hzim_ne v i, hX_sq]
  have hrow_sq : ∑ k : Fin N, ‖isoRowVec A z v i k‖ ^ 2 = X ^ 2 / z.im := by
    rw [sum_norm_sq_isoRowVec_eq hA hzim_ne v i, hX_sq]
  set a := (N : ℝ) ^ δ / Real.sqrt ((N : ℝ) * z.im)
  have ha_nn : 0 ≤ a := by positivity
  have hsqrt_div : (N : ℝ) ^ δ / Real.sqrt N * Real.sqrt (X ^ 2 / z.im) = a * X := by
    dsimp only [a]
    rw [Real.sqrt_div (sq_nonneg X), Real.sqrt_sq hX_nn, Real.sqrt_mul hN_pos.le]; ring
  have hW_bd : ‖isoLin A z v i‖ ≤ a * X := by
    have h := hlin_i.1; rwa [hvec_sq, hsqrt_div] at h
  have hWt_bd : ‖isoRowLin A z v i‖ ≤ a * X := by
    have h := hlin_i.2; rwa [hrow_sq, hsqrt_div] at h
  have hGii_ne : minorResolvent A ∅ z i i ≠ 0 :=
    minorResolvent_self_ne_zero hA ∅ hzim_ne (Finset.notMem_empty i)
  have hGii_im_nn : 0 ≤ (minorResolvent A ∅ z i i).im := by
    have h0 : 0 ≤ (minorResolvent A ∅ z i i).im / z.im := by
      rw [← sum_norm_minorResolvent_apply_sq hA ∅ hzim_ne (Finset.notMem_empty i)]
      exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h1 := mul_nonneg h0 hzim.le
    rwa [div_mul_cancel₀ _ hzim_ne] at h1
  have hsub := isoQuadMinor_sub_insert_eq hA hzim_ne v i
  have hY_eq := isoY_eq_neg_mul_isoLin hA hzim_ne v i
  have hRY_eq := isoRowY_eq_neg_mul_isoRowLin hA hzim_ne v i
  have hprod_div : isoRowY A z v i * isoY A z v i / minorResolvent A ∅ z i i =
      minorResolvent A ∅ z i i * isoRowLin A z v i * isoLin A z v i := by
    rw [hY_eq, hRY_eq]; field_simp [hGii_ne]
  have hQins : isoQuadMinor A (insert i ∅) z v =
      isoQuadMinor A ∅ z v - ((‖v i‖ ^ 2 : ℝ) : ℂ) * minorResolvent A ∅ z i i -
        isoDeltaV A z v i - minorResolvent A ∅ z i i * isoRowLin A z v i * isoLin A z v i := by
    linear_combination -hsub - hprod_div
  have him_eq : (isoQuadMinor A (insert i ∅) z v).im =
      (isoQuadMinor A ∅ z v).im - ‖v i‖ ^ 2 * (minorResolvent A ∅ z i i).im -
        (isoDeltaV A z v i).im -
        (minorResolvent A ∅ z i i * isoRowLin A z v i * isoLin A z v i).im := by
    rw [hQins]
    simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]
  have hDV_bd : ‖isoDeltaV A z v i‖ ≤ 4 * a * X := by
    rw [isoDeltaV_def, hY_eq, hRY_eq]
    calc ‖star (v i) * (-minorResolvent A ∅ z i i * isoLin A z v i) +
            -minorResolvent A ∅ z i i * isoRowLin A z v i * v i‖
        ≤ ‖star (v i)‖ * (‖minorResolvent A ∅ z i i‖ * ‖isoLin A z v i‖) +
          ‖minorResolvent A ∅ z i i‖ * ‖isoRowLin A z v i‖ * ‖v i‖ := by
            refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [norm_mul, norm_mul, norm_neg]
            · rw [norm_mul, norm_mul, norm_neg]
      _ ≤ 1 * (2 * (a * X)) + 2 * (a * X) * 1 := by
            refine add_le_add ?_ ?_
            · rw [norm_star]
              exact mul_le_mul (hv_le1 i) (mul_le_mul hGii_le2 hW_bd (norm_nonneg _)
                (by norm_num)) (by positivity) zero_le_one
            · exact mul_le_mul (mul_le_mul hGii_le2 hWt_bd (norm_nonneg _) (by norm_num))
                (hv_le1 i) (norm_nonneg _) (by positivity)
      _ = 4 * a * X := by ring
  have hprod_bd : ‖minorResolvent A ∅ z i i * isoRowLin A z v i * isoLin A z v i‖ ≤
      2 * a ^ 2 * X ^ 2 := by
    rw [norm_mul, norm_mul]
    calc ‖minorResolvent A ∅ z i i‖ * ‖isoRowLin A z v i‖ * ‖isoLin A z v i‖
        ≤ 2 * (a * X) * (a * X) :=
          mul_le_mul (mul_le_mul hGii_le2 hWt_bd (norm_nonneg _) (by norm_num))
            hW_bd (norm_nonneg _) (by positivity)
      _ = 2 * a ^ 2 * X ^ 2 := by ring
  have ha_sq : a ^ 2 = (N : ℝ) ^ (2 * δ) * ((N : ℝ) * z.im)⁻¹ := by
    dsimp only [a]
    rw [div_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast ((N : ℝ) ^ δ),
      ← Real.rpow_mul hN_pos.le, div_eq_mul_inv]
    congr 2; ring
  have h2a2 : 2 * a ^ 2 ≤ 1 / 4 := by rw [ha_sq]; linarith only [hquad_small]
  have hX_ineq : X ^ 2 ≤ (m.im + B) + 4 * a * X + (1 / 4) * X ^ 2 := by
    have h1 : -(isoDeltaV A z v i).im ≤ ‖isoDeltaV A z v i‖ := by
      have h := (abs_le.mp (Complex.abs_im_le_norm (isoDeltaV A z v i))).1
      linarith only [h]
    have h2 : -(minorResolvent A ∅ z i i * isoRowLin A z v i * isoLin A z v i).im ≤
        ‖minorResolvent A ∅ z i i * isoRowLin A z v i * isoLin A z v i‖ := by
      have h := (abs_le.mp (Complex.abs_im_le_norm
        (minorResolvent A ∅ z i i * isoRowLin A z v i * isoLin A z v i))).1
      linarith only [h]
    have h3 : 2 * a ^ 2 * X ^ 2 ≤ (1 / 4) * X ^ 2 :=
      mul_le_mul_of_nonneg_right h2a2 (sq_nonneg X)
    have h4 : 0 ≤ ‖v i‖ ^ 2 * (minorResolvent A ∅ z i i).im := by positivity
    linarith only [hX_sq, him_eq, hprior, hDV_bd, hprod_bd, h1, h2, h3, h4]
  have hamgm : 4 * a * X ≤ (1 / 4) * X ^ 2 + 16 * a ^ 2 := by
    nlinarith only [sq_nonneg (X / 2 - 4 * a)]
  have hX_fin : X ^ 2 ≤ 2 * (m.im + B) + 32 * a ^ 2 := by linarith only [hX_ineq, hamgm]
  have h2le : 2 + 32 * (N : ℝ) ^ (2 * δ) ≤ 36 * (N : ℝ) ^ (2 * δ) := by linarith only [hN2δ_ge1]
  have hterm_nn : 0 ≤ (N : ℝ) * isoControl N z B ^ 2 :=
    mul_nonneg hN_pos.le (sq_nonneg _)
  calc (isoQuadMinor A (insert i ∅) z v).im / z.im
      = X ^ 2 / z.im := by rw [hX_sq]
    _ ≤ (2 * (m.im + B) + 32 * a ^ 2) / z.im := div_le_div_of_nonneg_right hX_fin hzim.le
    _ = 2 * ((m.im + B) / z.im) + 32 * (N : ℝ) ^ (2 * δ) * (((N : ℝ) * z.im)⁻¹ / z.im) := by
        rw [ha_sq]; ring
    _ ≤ 2 * ((N : ℝ) * isoControl N z B ^ 2) +
          32 * (N : ℝ) ^ (2 * δ) * ((N : ℝ) * isoControl N z B ^ 2) :=
        add_le_add
          (mul_le_mul_of_nonneg_left (im_add_div_im_le_isoControl_sq hN hzim hB0) zero_le_two)
          (mul_le_mul_of_nonneg_left
            (inv_mul_im_div_im_le_isoControl_sq hN hzim B) (by positivity))
    _ = (2 + 32 * (N : ℝ) ^ (2 * δ)) * ((N : ℝ) * isoControl N z B ^ 2) := by ring
    _ ≤ (36 * (N : ℝ) ^ (2 * δ)) * ((N : ℝ) * isoControl N z B ^ 2) :=
        mul_le_mul_of_nonneg_right h2le hterm_nn
    _ = 36 * (N : ℝ) ^ (2 * δ) * (N : ℝ) * isoControl N z B ^ 2 := by ring

private theorem isoDiagApprox_bounds {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω}
    {c₁ c₂ c₃ : ℝ} (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (hN : 1 ≤ N)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    {τ δ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) {z : ℂ} (hzim : 0 < z.im)
    (M : ℕ) (hM1 : 1 ≤ M) (hMτ : (1 / 2 : ℝ) ≤ (M : ℝ) * (τ / 4))
    (hm_ge : (1 + 2 * τ⁻¹)⁻¹ ≤ ‖resolventTransform (semicircleReal 0 1) z‖)
    (hD_err : (c₃ + c₂) / (N : ℝ) + (1 + c₃ / (N : ℝ)) * (2 * (N : ℝ) ^ δ * localLawControl N z) ≤
      (1 / 8) * (N : ℝ) ^ (-(τ / 4)))
    (hR_err : 2 * (1 + 2 * τ⁻¹) ^ 2 * ((N : ℝ) ^ δ * localLawControl N z) ≤
      (1 / 8) * (N : ℝ) ^ (-(τ / 4)))
    (hdiag : ∀ k : Fin N, ‖minorResolvent A ∅ z k k -
      resolventTransform (semicircleReal 0 1) z‖ ≤ (N : ℝ) ^ δ * localLawControl N z)
    (i : Fin N) (hGii_le2 : ‖minorResolvent A ∅ z i i‖ ≤ 2)
    (hGii_ge : (2 * (1 + 2 * τ⁻¹))⁻¹ ≤ ‖minorResolvent A ∅ z i i‖)
    (hGi_sub : ∀ a b : Fin N, a ≠ i → b ≠ i →
      ‖minorResolvent A (insert i ∅) z a b - minorResolvent A ∅ z a b‖ ≤
        (N : ℝ) ^ δ * localLawControl N z) :
    (1 / 2 : ℝ) ≤ ‖isoDiagDenom H P A z i‖ ∧
    isoDiagDenom H P A z i ≠ 0 ∧
    ‖isoDiagApprox H P A z M i‖ ≤ 4 ∧
    ‖isoDiagRem H P A z M i‖ ≤ (Real.sqrt N)⁻¹ := by
  have hWd := (isAsymptoticWignerMatrix_def _ _ _ _ _).mp hW
  have hτ0 : 0 < τ := hτ.1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hzim_ne : z.im ≠ 0 := hzim.ne'
  set m := resolventTransform (semicircleReal 0 1) z
  have hm_le1 : ‖m‖ ≤ 1 := norm_resolventTransform_semicircleReal_zero_one_le_one hzim
  have hm_ne : m ≠ 0 := resolventTransform_semicircleReal_ne_zero hzim
  have hGii_ne : minorResolvent A ∅ z i i ≠ 0 :=
    minorResolvent_self_ne_zero hA ∅ hzim_ne (Finset.notMem_empty i)
  have hΨ_nn : 0 ≤ localLawControl N z := localLawControl_nonneg hzim.le
  have hm_inv_eq : m⁻¹ = -z - m := by
    have hres := semicircleResidual_at_resolventTransform (a := 0) (v := 1) hzim
    rw [semicircleResidual_def] at hres
    simp only [NNReal.coe_one, ofReal_one, one_mul, ofReal_zero, sub_zero] at hres
    refine mul_left_cancel₀ hm_ne ?_
    rw [mul_inv_cancel₀ hm_ne]
    linear_combination hres
  have hD_sub : ‖isoDiagDenom H P A z i - m⁻¹‖ ≤ (1 / 8) * (N : ℝ) ^ (-(τ / 4)) := by
    have hvar_sum_le : ∑ k : Fin N, wignerEntryVar H P i k ≤ 1 + c₃ / (N : ℝ) := by
      have h1 := (abs_le.mp (hWd.2.2.2.2.2.2.2.2.1 i)).2
      have h2 : ∑ k : Fin N, wignerEntryVar H P i k = ∑ k : Fin N, ∫ ω, ‖H ω i k‖ ^ 2 ∂P :=
        Finset.sum_congr rfl fun k _ ↦ wignerEntryVar_def H P i k
      rw [h2]; linarith only [h1]
    have hvar_abs : |1 - ∑ k : Fin N, wignerEntryVar H P i k| ≤ c₃ / (N : ℝ) := by
      have h1 := hWd.2.2.2.2.2.2.2.2.1 i
      have h2 : ∑ k : Fin N, wignerEntryVar H P i k = ∑ k : Fin N, ∫ ω, ‖H ω i k‖ ^ 2 ∂P :=
        Finset.sum_congr rfl fun k _ ↦ wignerEntryVar_def H P i k
      rw [h2, abs_sub_comm]; exact h1
    have hvar_ii : wignerEntryVar H P i i ≤ c₂ / (N : ℝ) := by
      rw [wignerEntryVar_def]; exact hWd.2.2.2.2.2.2.2.2.2.2 i i
    have hD_eq : isoDiagDenom H P A z i - m⁻¹ =
        (((1 - ∑ k : Fin N, wignerEntryVar H P i k : ℝ) : ℂ) * m) +
          ∑ k : Fin N,
            (wignerEntryVar H P i k : ℂ) * (m - minorResolvent A (insert i ∅) z k k) := by
      rw [isoDiagDenom_def, hm_inv_eq]
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      push_cast; ring
    rw [hD_eq]
    have hterm1 : ‖(((1 - ∑ k : Fin N, wignerEntryVar H P i k : ℝ) : ℂ) * m)‖ ≤ c₃ / (N : ℝ) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hc3 : 0 ≤ c₃ := hWd.2.2.1
      have hmul := mul_le_mul hvar_abs hm_le1 (norm_nonneg _) (by positivity)
      linarith only [hmul]
    have hterm2 : ‖∑ k : Fin N,
        (wignerEntryVar H P i k : ℂ) * (m - minorResolvent A (insert i ∅) z k k)‖ ≤
        c₂ / (N : ℝ) + (1 + c₃ / (N : ℝ)) * (2 * (N : ℝ) ^ δ * localLawControl N z) := by
      calc _ ≤ ∑ k : Fin N,
            ‖(wignerEntryVar H P i k : ℂ) * (m - minorResolvent A (insert i ∅) z k k)‖ :=
            norm_sum_le _ _
        _ = wignerEntryVar H P i i * ‖m - minorResolvent A (insert i ∅) z i i‖ +
            ∑ k ∈ Finset.univ.erase i,
              wignerEntryVar H P i k * ‖m - minorResolvent A (insert i ∅) z k k‖ := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
            congr 1
            · rw [norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (wignerEntryVar_nonneg H P i i)]
            · exact Finset.sum_congr rfl fun k _ ↦ by
                rw [norm_mul, Complex.norm_real,
                  Real.norm_of_nonneg (wignerEntryVar_nonneg H P i k)]
        _ ≤ c₂ / (N : ℝ) + (∑ k ∈ Finset.univ.erase i, wignerEntryVar H P i k) *
              (2 * (N : ℝ) ^ δ * localLawControl N z) := by
            refine add_le_add ?_ ?_
            · rw [minorResolvent_apply_of_mem_left A (insert i ∅) z (Finset.mem_insert_self i ∅) i,
                sub_zero]
              have hmul := mul_le_mul hvar_ii hm_le1 (norm_nonneg _)
                ((wignerEntryVar_nonneg H P i i).trans hvar_ii)
              linarith only [hmul]
            · rw [Finset.sum_mul]
              refine Finset.sum_le_sum fun k hk ↦ ?_
              have hki : k ≠ i := (Finset.mem_erase.mp hk).1
              have herr : ‖m - minorResolvent A (insert i ∅) z k k‖ ≤
                  2 * (N : ℝ) ^ δ * localLawControl N z := by
                rw [norm_sub_rev]
                have hsp : minorResolvent A (insert i ∅) z k k - m =
                    (minorResolvent A (insert i ∅) z k k - minorResolvent A ∅ z k k) +
                      (minorResolvent A ∅ z k k - m) := by ring
                rw [hsp]
                have htri := norm_add_le
                  (minorResolvent A (insert i ∅) z k k - minorResolvent A ∅ z k k)
                  (minorResolvent A ∅ z k k - m)
                linarith only [htri, hGi_sub k k hki hki, hdiag k]
              exact mul_le_mul_of_nonneg_left herr (wignerEntryVar_nonneg H P i k)
        _ ≤ c₂ / (N : ℝ) + (1 + c₃ / (N : ℝ)) * (2 * (N : ℝ) ^ δ * localLawControl N z) := by
            refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (by positivity))
            exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i Finset.univ)
              (fun k _ _ ↦ wignerEntryVar_nonneg H P i k)).trans hvar_sum_le
    calc ‖(((1 - ∑ k : Fin N, wignerEntryVar H P i k : ℝ) : ℂ) * m) +
          ∑ k : Fin N,
            (wignerEntryVar H P i k : ℂ) * (m - minorResolvent A (insert i ∅) z k k)‖
        ≤ ‖(((1 - ∑ k : Fin N, wignerEntryVar H P i k : ℝ) : ℂ) * m)‖ +
          ‖∑ k : Fin N,
            (wignerEntryVar H P i k : ℂ) * (m - minorResolvent A (insert i ∅) z k k)‖ :=
          norm_add_le _ _
      _ ≤ (c₃ + c₂) / (N : ℝ) +
          (1 + c₃ / (N : ℝ)) * (2 * (N : ℝ) ^ δ * localLawControl N z) := by
          rw [add_div]; linarith only [hterm1, hterm2]
      _ ≤ (1 / 8) * (N : ℝ) ^ (-(τ / 4)) := hD_err
  have hNτ_le1 : (N : ℝ) ^ (-(τ / 4)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith only [hτ0])
  have hD_ge : (1 / 2 : ℝ) ≤ ‖isoDiagDenom H P A z i‖ := by
    have hminv_ge1 : (1 : ℝ) ≤ ‖m⁻¹‖ := by
      rw [norm_inv]; exact (one_le_inv₀ (norm_pos_iff.mpr hm_ne)).mpr hm_le1
    have htri := norm_sub_norm_le m⁻¹ (isoDiagDenom H P A z i)
    rw [norm_sub_rev] at htri
    linarith only [hminv_ge1, htri, hD_sub, hNτ_le1]
  have hD_ne : isoDiagDenom H P A z i ≠ 0 := norm_pos_iff.mp (by linarith only [hD_ge])
  have hDinv_le2 : ‖(isoDiagDenom H P A z i)⁻¹‖ ≤ 2 := by
    rw [norm_inv]
    exact (inv_anti₀ (by norm_num) hD_ge).trans (by norm_num)
  have hR_le : ‖isoSchurRem H P A z i‖ ≤ (1 / 4) * (N : ℝ) ^ (-(τ / 4)) := by
    have hinv_eq := inv_minorResolvent_self_eq_denom_add_rem H P hA hzim_ne i
    have hR_split : isoSchurRem H P A z i =
        ((minorResolvent A ∅ z i i)⁻¹ - m⁻¹) - (isoDiagDenom H P A z i - m⁻¹) := by
      linear_combination -hinv_eq
    have hinv_diff : ‖(minorResolvent A ∅ z i i)⁻¹ - m⁻¹‖ ≤ (1 / 8) * (N : ℝ) ^ (-(τ / 4)) := by
      have hid : (minorResolvent A ∅ z i i)⁻¹ - m⁻¹ =
          -(minorResolvent A ∅ z i i - m) / (minorResolvent A ∅ z i i * m) := by
        field_simp [hGii_ne, hm_ne]; ring
      rw [hid, norm_div, norm_neg, norm_mul]
      calc ‖minorResolvent A ∅ z i i - m‖ / (‖minorResolvent A ∅ z i i‖ * ‖m‖)
          ≤ ((N : ℝ) ^ δ * localLawControl N z) / ((2 * (1 + 2 * τ⁻¹))⁻¹ * (1 + 2 * τ⁻¹)⁻¹) :=
            div_le_div₀ (by positivity) (hdiag i) (by positivity)
              (mul_le_mul hGii_ge hm_ge (by positivity) (norm_nonneg _))
        _ = 2 * (1 + 2 * τ⁻¹) ^ 2 * ((N : ℝ) ^ δ * localLawControl N z) := by
            have hp : (0 : ℝ) < 1 + 2 * τ⁻¹ := by positivity
            field_simp [hp.ne']
        _ ≤ (1 / 8) * (N : ℝ) ^ (-(τ / 4)) := hR_err
    rw [hR_split]
    have htri := norm_sub_le ((minorResolvent A ∅ z i i)⁻¹ - m⁻¹) (isoDiagDenom H P A z i - m⁻¹)
    linarith only [htri, hinv_diff, hD_sub]
  have hq_le : ‖-(isoDiagDenom H P A z i)⁻¹ * isoSchurRem H P A z i‖ ≤
      (1 / 2) * (N : ℝ) ^ (-(τ / 4)) := by
    rw [norm_mul, norm_neg]
    have hmul := mul_le_mul hDinv_le2 hR_le (norm_nonneg _) zero_le_two
    linarith only [hmul]
  have hApprox_le4 : ‖isoDiagApprox H P A z M i‖ ≤ 4 := by
    rw [isoDiagApprox_def]
    have hq_half : ‖-(isoDiagDenom H P A z i)⁻¹ * isoSchurRem H P A z i‖ ≤ 1 / 2 := by
      linarith only [hq_le, hNτ_le1]
    calc ‖∑ m ∈ Finset.range M, (isoDiagDenom H P A z i)⁻¹ *
            (-(isoDiagDenom H P A z i)⁻¹ * isoSchurRem H P A z i) ^ m‖
        ≤ ∑ m ∈ Finset.range M, 2 * ((1 / 2 : ℝ) ^ m) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
          rw [norm_mul, norm_pow]
          exact mul_le_mul hDinv_le2 (pow_le_pow_left₀ (norm_nonneg _) hq_half m)
            (by positivity) zero_le_two
      _ = 2 * ∑ m ∈ Finset.range M, (1 / 2 : ℝ) ^ m := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * 2 := by
          refine mul_le_mul_of_nonneg_left ?_ zero_le_two
          rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
          have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ M := by positivity
          have heq : ((1 / 2 : ℝ) ^ M - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ M := by ring
          linarith only [heq, hnn]
      _ = 4 := by norm_num
  have hRem_le : ‖isoDiagRem H P A z M i‖ ≤ (Real.sqrt N)⁻¹ := by
    rw [isoDiagRem_def, norm_mul, norm_pow]
    have hhalf_pow : ((1 / 2 : ℝ) ^ M) * 2 ≤ 1 := by
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0) with ⟨M', rfl⟩
      rw [pow_succ']
      have h1 : (1 / 2 : ℝ) ^ M' ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith only [h1]
    have hrpow : ((N : ℝ) ^ (-(τ / 4))) ^ M ≤ (Real.sqrt N)⁻¹ := by
      rw [← Real.rpow_natCast ((N : ℝ) ^ (-(τ / 4))), ← Real.rpow_mul hN_pos.le,
        Real.sqrt_eq_rpow, ← Real.rpow_neg hN_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith only [hMτ])
    calc ‖-(isoDiagDenom H P A z i)⁻¹ * isoSchurRem H P A z i‖ ^ M * ‖minorResolvent A ∅ z i i‖
        ≤ ((1 / 2) * (N : ℝ) ^ (-(τ / 4))) ^ M * 2 :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hq_le M) hGii_le2 (norm_nonneg _)
            (by positivity)
      _ = ((1 / 2 : ℝ) ^ M * 2) * ((N : ℝ) ^ (-(τ / 4))) ^ M := by rw [mul_pow]; ring
      _ ≤ 1 * (Real.sqrt N)⁻¹ := mul_le_mul hhalf_pow hrpow (by positivity) zero_le_one
      _ = (Real.sqrt N)⁻¹ := one_mul _
  exact ⟨hD_ge, hD_ne, hApprox_le4, hRem_le⟩

/-- Deterministic transfer: on the intersection of the prior bound, the strong local law, and the
linear LDIs for `isoLin`/`isoRowLin`, every `i : Fin N` satisfies `wignerUpper H ω ∈ isoGoodSet`
together with sharp bounds on `W_i`, `W̃_i`, `Y_i`, `Ỹ_i`, `Δ_{i,v}`, `T_i`, `Δ_{i,0}`, `S_{i,M}`,
`E_{i,M}`, and `Z^{(i)}`. -/
theorem isoGoodEvent_deterministic_transfer {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω}
    {c₁ c₂ c₃ : ℝ} (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (hN : 1 ≤ N)
    {τ δ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (hδ0 : 0 < δ)
    {z : ℂ} (hz : z ∈ localLawDomain N τ τ⁻¹ τ⁻¹)
    {v : Fin N → ℂ} (hv : ∑ c : Fin N, ‖v c‖ ^ 2 = 1)
    {B : ℝ} (hB0 : 0 ≤ B)
    (M : ℕ) (hM1 : 1 ≤ M) (hMτ : (1 / 2 : ℝ) ≤ (M : ℝ) * (τ / 4))
    -- Smallness assumptions on `N` (uniform in `z, v, B`)
    (hΦ_hi : 6 * (N : ℝ) ^ (2 * δ) * isoControl N z B ≤ 1 / 4)
    (hΨ_small : (N : ℝ) ^ δ * localLawControl N z ≤ (1 / 2) * (1 + 2 * τ⁻¹)⁻¹)
    (hτ_small : 2 * (1 + 2 * τ⁻¹) ≤ 6 * (N : ℝ) ^ δ)
    (hquad_small : 2 * (N : ℝ) ^ (2 * δ) * ((N : ℝ) * z.im)⁻¹ ≤ 1 / 4)
    (hD_err : (c₃ + c₂) / (N : ℝ) + (1 + c₃ / (N : ℝ)) * (2 * (N : ℝ) ^ δ * localLawControl N z) ≤
      (1 / 8) * (N : ℝ) ^ (-(τ / 4)))
    (hR_err : 2 * (1 + 2 * τ⁻¹) ^ 2 * ((N : ℝ) ^ δ * localLawControl N z) ≤
      (1 / 8) * (N : ℝ) ^ (-(τ / 4)))
    (ω : Ω)
    (hprior : (isoQuadMinor (H ω) ∅ z v).im ≤
      (resolventTransform (semicircleReal 0 1) z).im + B)
    (hdiag : ∀ i : Fin N, ‖minorResolvent (H ω) ∅ z i i -
      resolventTransform (semicircleReal 0 1) z‖ ≤ (N : ℝ) ^ δ * localLawControl N z)
    (hoff : ∀ i j : Fin N, i ≠ j →
      ‖minorResolvent (H ω) ∅ z i j‖ ≤ (N : ℝ) ^ δ * localLawControl N z)
    (hlin : ∀ i : Fin N,
      ‖isoLin (H ω) z v i‖ ≤
        (N : ℝ) ^ δ / Real.sqrt N * Real.sqrt (∑ k : Fin N, ‖isoVec (H ω) z v i k‖ ^ 2) ∧
      ‖isoRowLin (H ω) z v i‖ ≤
        (N : ℝ) ^ δ / Real.sqrt N * Real.sqrt (∑ k : Fin N, ‖isoRowVec (H ω) z v i k‖ ^ 2)) :
    let Φ : ℝ := 6 * (N : ℝ) ^ (2 * δ) * isoControl N z B
    ∀ i : Fin N,
      wignerUpper H ω ∈ isoGoodSet H P z v Φ i ∧
      ‖minorResolvent (H ω) ∅ z i i‖ ≤ 2 ∧
      ‖isoLin (H ω) z v i‖ ≤ Φ ∧
      ‖isoRowLin (H ω) z v i‖ ≤ Φ ∧
      ‖isoY (H ω) z v i‖ ≤ 2 * Φ ∧
      ‖isoRowY (H ω) z v i‖ ≤ 2 * Φ ∧
      ‖isoDeltaV (H ω) z v i‖ ≤ 4 * ‖v i‖ * Φ ∧
      ‖isoT (H ω) z v i‖ ≤ 2 * Φ ^ 2 ∧
      ‖isoDeltaZero (H ω) z v i‖ ≤ 4 * Φ ^ 2 ∧
      ‖isoDiagApprox H P (H ω) z M i‖ ≤ 4 ∧
      ‖isoDiagRem H P (H ω) z M i‖ ≤ (Real.sqrt N)⁻¹ ∧
      isoDiagDenom H P (H ω) z i ≠ 0 ∧
      ‖isoOffDiag (H ω) (insert i ∅) z v‖ ≤ ‖isoOffDiag (H ω) ∅ z v‖ + 8 * Φ := by
  intro Φ
  set A := H ω
  have hA : A.IsHermitian := hW.isHermitian ω
  have hτ0 : 0 < τ := hτ.1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  have hzim : 0 < z.im := im_pos_of_mem_localLawDomain_one hN hz
  have hzim_ne : z.im ≠ 0 := hzim.ne'
  set m := resolventTransform (semicircleReal 0 1) z
  have hΨ_nn : 0 ≤ localLawControl N z := localLawControl_nonneg hzim.le
  have hΨB_nn : 0 ≤ isoControl N z B := isoControl_nonneg hzim B
  have hΨ_le_ΨB : localLawControl N z ≤ isoControl N z B :=
    localLawControl_le_isoControl hzim hB0
  have hΦ_nn : 0 ≤ Φ := by dsimp only [Φ]; positivity
  have hNδ_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ δ := Real.one_le_rpow hN1 hδ0.le
  have hN2δ_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ (2 * δ) := Real.one_le_rpow hN1 (by positivity)
  have hv_le1 (c : Fin N) : ‖v c‖ ≤ 1 := by
    have hsq : ‖v c‖ ^ 2 ≤ 1 := by
      rw [← hv]
      exact Finset.single_le_sum (f := fun k ↦ ‖v k‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ c)
    nlinarith only [hsq, norm_nonneg (v c)]
  have hm_le1 : ‖m‖ ≤ 1 := norm_resolventTransform_semicircleReal_zero_one_le_one hzim
  have hm_ge : (1 + 2 * τ⁻¹)⁻¹ ≤ ‖m‖ := by
    have hz_le := norm_le_two_mul_inv_of_mem_localLawDomain hz
    exact (inv_anti₀ (by positivity) (by linarith only [hz_le])).trans
      (norm_resolventTransform_semicircleReal_ge hzim)
  have hinv_tau_le1 : (1 + 2 * τ⁻¹)⁻¹ ≤ 1 := by
    rw [inv_le_one₀ (by positivity)]; linarith only [inv_pos.mpr hτ0]
  have hNδΨ_le_half : (N : ℝ) ^ δ * localLawControl N z ≤ 1 / 2 := by
    linarith only [hΨ_small, hinv_tau_le1]
  have hGii_le2 (i : Fin N) : ‖minorResolvent A ∅ z i i‖ ≤ 2 := by
    have h1 := norm_sub_norm_le (minorResolvent A ∅ z i i) m
    linarith only [h1, hdiag i, hm_le1, hNδΨ_le_half]
  have hGii_ge (i : Fin N) : (2 * (1 + 2 * τ⁻¹))⁻¹ ≤ ‖minorResolvent A ∅ z i i‖ := by
    have h1 := norm_sub_norm_le m (minorResolvent A ∅ z i i)
    rw [norm_sub_rev] at h1
    have h2 : (2 * (1 + 2 * τ⁻¹))⁻¹ = (1 + 2 * τ⁻¹)⁻¹ - (1 / 2) * (1 + 2 * τ⁻¹)⁻¹ := by
      have hp : (0 : ℝ) < 1 + 2 * τ⁻¹ := by positivity
      field_simp [hp.ne']; ring
    linarith only [h1, h2, hdiag i, hm_ge, hΨ_small]
  have hinv_ratio : (N : ℝ) ^ δ * localLawControl N z / (2 * (1 + 2 * τ⁻¹))⁻¹ ≤ Φ := by
    rw [div_inv_eq_mul]
    calc (N : ℝ) ^ δ * localLawControl N z * (2 * (1 + 2 * τ⁻¹))
        ≤ (N : ℝ) ^ δ * isoControl N z B * (6 * (N : ℝ) ^ δ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hΨ_le_ΨB (by positivity)) hτ_small
            (by positivity) (by positivity)
      _ = 6 * ((N : ℝ) ^ δ * (N : ℝ) ^ δ) * isoControl N z B := by ring
      _ = Φ := by rw [← Real.rpow_add hN_pos]; dsimp only [Φ]; congr 3; ring
  have hX_sq_div (i : Fin N) :
      (isoQuadMinor A (insert i ∅) z v).im / z.im ≤
        36 * (N : ℝ) ^ (2 * δ) * (N : ℝ) * isoControl N z B ^ 2 :=
    isoQuadMinor_im_div_im_le hA hN hδ0 hB0 hzim hv_le1 hquad_small hprior i (hGii_le2 i) (hlin i)
  have hsqrt_X (i : Fin N) :
      Real.sqrt ((isoQuadMinor A (insert i ∅) z v).im / z.im) ≤
        6 * (N : ℝ) ^ δ * Real.sqrt N * isoControl N z B := by
    have hsq : (6 * (N : ℝ) ^ δ * Real.sqrt N * isoControl N z B) ^ 2 =
        36 * (N : ℝ) ^ (2 * δ) * (N : ℝ) * isoControl N z B ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hN_pos.le,
        ← Real.rpow_natCast ((N : ℝ) ^ δ), ← Real.rpow_mul hN_pos.le]
      ring_nf
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 6 * (N : ℝ) ^ δ * Real.sqrt N *
      isoControl N z B), hsq]
    exact Real.sqrt_le_sqrt (hX_sq_div i)
  have hW_le (i : Fin N) : ‖isoLin A z v i‖ ≤ Φ := by
    have h1 := (hlin i).1
    rw [sum_norm_sq_isoVec_eq hA hzim_ne v i] at h1
    calc ‖isoLin A z v i‖
        ≤ (N : ℝ) ^ δ / Real.sqrt N * (6 * (N : ℝ) ^ δ * Real.sqrt N * isoControl N z B) :=
          h1.trans (mul_le_mul_of_nonneg_left (hsqrt_X i) (by positivity))
      _ = 6 * ((N : ℝ) ^ δ * (N : ℝ) ^ δ) * isoControl N z B := by field_simp [hsqrt_pos.ne']
      _ = Φ := by rw [← Real.rpow_add hN_pos]; dsimp only [Φ]; congr 3; ring
  have hWt_le (i : Fin N) : ‖isoRowLin A z v i‖ ≤ Φ := by
    have h1 := (hlin i).2
    rw [sum_norm_sq_isoRowVec_eq hA hzim_ne v i] at h1
    calc ‖isoRowLin A z v i‖
        ≤ (N : ℝ) ^ δ / Real.sqrt N * (6 * (N : ℝ) ^ δ * Real.sqrt N * isoControl N z B) :=
          h1.trans (mul_le_mul_of_nonneg_left (hsqrt_X i) (by positivity))
      _ = 6 * ((N : ℝ) ^ δ * (N : ℝ) ^ δ) * isoControl N z B := by field_simp [hsqrt_pos.ne']
      _ = Φ := by rw [← Real.rpow_add hN_pos]; dsimp only [Φ]; congr 3; ring
  have hY_le (i : Fin N) : ‖isoY A z v i‖ ≤ 2 * Φ := by
    rw [isoY_eq_neg_mul_isoLin hA hzim_ne v i, norm_mul, norm_neg]
    exact mul_le_mul (hGii_le2 i) (hW_le i) (norm_nonneg _) zero_le_two
  have hRY_le (i : Fin N) : ‖isoRowY A z v i‖ ≤ 2 * Φ := by
    rw [isoRowY_eq_neg_mul_isoRowLin hA hzim_ne v i, norm_mul, norm_neg]
    exact mul_le_mul (hGii_le2 i) (hWt_le i) (norm_nonneg _) zero_le_two
  -- Now prove all 13 properties for arbitrary `i : Fin N`
  intro i
  have hGii_ne : minorResolvent A ∅ z i i ≠ 0 :=
    minorResolvent_self_ne_zero hA ∅ hzim_ne (Finset.notMem_empty i)
  have hvec_l2 : ∑ k : Fin N, ‖isoVec A z v i k‖ ^ 2 ≤ (N : ℝ) * Φ ^ 2 := by
    rw [sum_norm_sq_isoVec_eq hA hzim_ne v i]
    have h36 : 36 * (N : ℝ) ^ (2 * δ) * (N : ℝ) * isoControl N z B ^ 2 ≤ (N : ℝ) * Φ ^ 2 := by
      have hΦsq : Φ ^ 2 = 36 * (N : ℝ) ^ (2 * δ) * (N : ℝ) ^ (2 * δ) * isoControl N z B ^ 2 := by
        dsimp only [Φ]; ring
      rw [hΦsq]
      have hmul : 36 * (N : ℝ) ^ (2 * δ) ≤ 36 * (N : ℝ) ^ (2 * δ) * (N : ℝ) ^ (2 * δ) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hN2δ_ge1)
          (by norm_num)
      calc 36 * (N : ℝ) ^ (2 * δ) * (N : ℝ) * isoControl N z B ^ 2
          = (36 * (N : ℝ) ^ (2 * δ)) * ((N : ℝ) * isoControl N z B ^ 2) := by ring
        _ ≤ (36 * (N : ℝ) ^ (2 * δ) * (N : ℝ) ^ (2 * δ)) * ((N : ℝ) * isoControl N z B ^ 2) :=
            mul_le_mul_of_nonneg_right hmul (mul_nonneg hN_pos.le (sq_nonneg _))
        _ = (N : ℝ) * (36 * (N : ℝ) ^ (2 * δ) * (N : ℝ) ^ (2 * δ) * isoControl N z B ^ 2) := by
            ring
    exact (hX_sq_div i).trans h36
  have hrow_l2 : ∑ k : Fin N, ‖isoRowVec A z v i k‖ ^ 2 ≤ (N : ℝ) * Φ ^ 2 := by
    rw [sum_norm_sq_isoRowVec_eq hA hzim_ne v i, ← sum_norm_sq_isoVec_eq hA hzim_ne v i]
    exact hvec_l2
  have hvec_inf (k : Fin N) : ‖isoVec A z v i k‖ ≤ 5 ∧ ‖isoRowVec A z v i k‖ ≤ 5 := by
    by_cases hki : k = i
    · subst hki; rw [isoVec_self, isoRowVec_self, norm_zero]; norm_num
    · constructor
      · rw [isoVec_eq_expansion hA hzim_ne v hki, isoY_eq_neg_mul_isoLin hA hzim_ne v i]
        have hcancel : minorResolvent A ∅ z k i / minorResolvent A ∅ z i i *
            (-minorResolvent A ∅ z i i * isoLin A z v i) =
            -(minorResolvent A ∅ z k i * isoLin A z v i) := by field_simp [hGii_ne]
        rw [hcancel, sub_neg_eq_add]
        have h1 : ‖minorResolvent A ∅ z k k * v k‖ ≤ 2 := by
          rw [norm_mul]
          exact (mul_le_mul (hGii_le2 k) (hv_le1 k) (norm_nonneg _) zero_le_two).trans
            (by norm_num)
        have h2 : ‖isoY A z v k‖ ≤ 1 := (hY_le k).trans (by linarith only [hΦ_hi])
        have h3 : ‖minorResolvent A ∅ z k i * v i‖ ≤ 1 := by
          rw [norm_mul]
          exact (mul_le_mul ((hoff k i hki).trans hNδΨ_le_half) (hv_le1 i) (norm_nonneg _)
            (by norm_num)).trans (by norm_num)
        have h4 : ‖minorResolvent A ∅ z k i * isoLin A z v i‖ ≤ 1 := by
          rw [norm_mul]
          have hW1 : ‖isoLin A z v i‖ ≤ 1 := (hW_le i).trans (by linarith only [hΦ_hi])
          exact (mul_le_mul ((hoff k i hki).trans hNδΨ_le_half) hW1
            (norm_nonneg _) (by norm_num)).trans (by norm_num)
        calc ‖minorResolvent A ∅ z k k * v k + isoY A z v k - minorResolvent A ∅ z k i * v i +
                minorResolvent A ∅ z k i * isoLin A z v i‖
            ≤ ‖minorResolvent A ∅ z k k * v k + isoY A z v k - minorResolvent A ∅ z k i * v i‖ +
              ‖minorResolvent A ∅ z k i * isoLin A z v i‖ := norm_add_le _ _
          _ ≤ ‖minorResolvent A ∅ z k k * v k + isoY A z v k‖ +
              ‖minorResolvent A ∅ z k i * v i‖ +
              ‖minorResolvent A ∅ z k i * isoLin A z v i‖ :=
              add_le_add (norm_sub_le _ _) le_rfl
          _ ≤ ‖minorResolvent A ∅ z k k * v k‖ + ‖isoY A z v k‖ +
              ‖minorResolvent A ∅ z k i * v i‖ +
              ‖minorResolvent A ∅ z k i * isoLin A z v i‖ :=
              add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
          _ ≤ 5 := by linarith only [h1, h2, h3, h4]
      · rw [isoRowVec_eq_expansion hA hzim_ne v hki, isoRowY_eq_neg_mul_isoRowLin hA hzim_ne v i]
        have hcancel : -minorResolvent A ∅ z i i * isoRowLin A z v i *
            (minorResolvent A ∅ z i k / minorResolvent A ∅ z i i) =
            -(isoRowLin A z v i * minorResolvent A ∅ z i k) := by field_simp [hGii_ne]
        rw [hcancel, sub_neg_eq_add]
        have h1 : ‖star (v k) * minorResolvent A ∅ z k k‖ ≤ 2 := by
          rw [norm_mul, norm_star]
          exact (mul_le_mul (hv_le1 k) (hGii_le2 k) (norm_nonneg _) zero_le_one).trans (by norm_num)
        have h2 : ‖isoRowY A z v k‖ ≤ 1 := (hRY_le k).trans (by linarith only [hΦ_hi])
        have h3 : ‖star (v i) * minorResolvent A ∅ z i k‖ ≤ 1 := by
          rw [norm_mul, norm_star]
          exact (mul_le_mul (hv_le1 i) ((hoff i k (Ne.symm hki)).trans hNδΨ_le_half)
            (norm_nonneg _) zero_le_one).trans (by norm_num)
        have h4 : ‖isoRowLin A z v i * minorResolvent A ∅ z i k‖ ≤ 1 := by
          rw [norm_mul]
          have hWt1 : ‖isoRowLin A z v i‖ ≤ 1 := (hWt_le i).trans (by linarith only [hΦ_hi])
          exact (mul_le_mul hWt1 ((hoff i k (Ne.symm hki)).trans hNδΨ_le_half)
            (norm_nonneg _) (by norm_num)).trans (by norm_num)
        calc ‖star (v k) * minorResolvent A ∅ z k k + isoRowY A z v k -
                star (v i) * minorResolvent A ∅ z i k +
                isoRowLin A z v i * minorResolvent A ∅ z i k‖
            ≤ ‖star (v k) * minorResolvent A ∅ z k k + isoRowY A z v k -
                star (v i) * minorResolvent A ∅ z i k‖ +
              ‖isoRowLin A z v i * minorResolvent A ∅ z i k‖ := norm_add_le _ _
          _ ≤ ‖star (v k) * minorResolvent A ∅ z k k + isoRowY A z v k‖ +
              ‖star (v i) * minorResolvent A ∅ z i k‖ +
              ‖isoRowLin A z v i * minorResolvent A ∅ z i k‖ :=
              add_le_add (norm_sub_le _ _) le_rfl
          _ ≤ ‖star (v k) * minorResolvent A ∅ z k k‖ + ‖isoRowY A z v k‖ +
              ‖star (v i) * minorResolvent A ∅ z i k‖ +
              ‖isoRowLin A z v i * minorResolvent A ∅ z i k‖ :=
              add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
          _ ≤ 5 := by linarith only [h1, h2, h3, h4]
  -- Minor resolvent `G^{(i)}` entrywise and `ℓ²` bounds
  have hGi_sub (a b : Fin N) (ha : a ≠ i) (hb : b ≠ i) :
      ‖minorResolvent A (insert i ∅) z a b - minorResolvent A ∅ z a b‖ ≤
        (N : ℝ) ^ δ * localLawControl N z := by
    have hr := minorResolvent_rank_one_update hA ∅ hzim_ne (Finset.notMem_empty a)
      (Finset.notMem_empty b) (Finset.notMem_empty i) ha hb
    have hdiff : minorResolvent A (insert i ∅) z a b - minorResolvent A ∅ z a b =
        -(minorResolvent A ∅ z a i * minorResolvent A ∅ z i b / minorResolvent A ∅ z i i) := by
      linear_combination -hr
    rw [hdiff, norm_neg, norm_div, norm_mul]
    calc ‖minorResolvent A ∅ z a i‖ * ‖minorResolvent A ∅ z i b‖ / ‖minorResolvent A ∅ z i i‖
        ≤ ((N : ℝ) ^ δ * localLawControl N z) * ((N : ℝ) ^ δ * localLawControl N z) /
            (2 * (1 + 2 * τ⁻¹))⁻¹ :=
          div_le_div₀ (by positivity)
            (mul_le_mul (hoff a i ha) (hoff i b (Ne.symm hb)) (norm_nonneg _) (by positivity))
            (by positivity) (hGii_ge i)
      _ = ((N : ℝ) ^ δ * localLawControl N z) *
            (2 * (1 + 2 * τ⁻¹) * ((N : ℝ) ^ δ * localLawControl N z)) := by
          rw [div_inv_eq_mul]; ring
      _ ≤ ((N : ℝ) ^ δ * localLawControl N z) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h1 : 2 * (1 + 2 * τ⁻¹) * ((N : ℝ) ^ δ * localLawControl N z) ≤
              2 * (1 + 2 * τ⁻¹) * ((1 / 2) * (1 + 2 * τ⁻¹)⁻¹) :=
            mul_le_mul_of_nonneg_left hΨ_small (by positivity)
          have hp : (0 : ℝ) < 1 + 2 * τ⁻¹ := by positivity
          have h2 : 2 * (1 + 2 * τ⁻¹) * ((1 / 2) * (1 + 2 * τ⁻¹)⁻¹) = 1 := by
            field_simp [hp.ne']
          linarith only [h1, h2]
      _ = (N : ℝ) ^ δ * localLawControl N z := mul_one _
  have hGi_le3 (a b : Fin N) : ‖minorResolvent A (insert i ∅) z a b‖ ≤ 3 := by
    by_cases ha : a = i
    · subst ha
      rw [minorResolvent_apply_of_mem_left A (insert a ∅) z (Finset.mem_insert_self a ∅) b,
        norm_zero]; norm_num
    · by_cases hb : b = i
      · subst hb
        rw [minorResolvent_apply_of_mem_right A (insert b ∅) z a (Finset.mem_insert_self b ∅),
          norm_zero]; norm_num
      · have hGab : ‖minorResolvent A ∅ z a b‖ ≤ 2 := by
          by_cases hab : a = b
          · subst hab; exact hGii_le2 a
          · exact (hoff a b hab).trans (hNδΨ_le_half.trans (by norm_num))
        have htri := norm_sub_norm_le
          (minorResolvent A (insert i ∅) z a b) (minorResolvent A ∅ z a b)
        linarith only [htri, hGab, hGi_sub a b ha hb, hNδΨ_le_half]
  have hGi_l2 (c : Fin N) :
      ∑ b : Fin N, ‖minorResolvent A (insert i ∅) z c b‖ ^ 2 ≤ (N : ℝ) * Φ ^ 2 ∧
      ∑ a : Fin N, ‖minorResolvent A (insert i ∅) z a c‖ ^ 2 ≤ (N : ℝ) * Φ ^ 2 := by
    by_cases hci : c = i
    · subst hci
      constructor
      · rw [Finset.sum_eq_zero fun b _ ↦ by
          rw [minorResolvent_apply_of_mem_left A (insert c ∅) z (Finset.mem_insert_self c ∅) b,
            norm_zero, zero_pow two_ne_zero]]
        positivity
      · rw [Finset.sum_eq_zero fun a _ ↦ by
          rw [minorResolvent_apply_of_mem_right A (insert c ∅) z a (Finset.mem_insert_self c ∅),
            norm_zero, zero_pow two_ne_zero]]
        positivity
    · have hc_notMem : c ∉ insert i (∅ : Finset (Fin N)) := by simpa using hci
      have hGcc_err : ‖minorResolvent A (insert i ∅) z c c - m‖ ≤
          2 * (N : ℝ) ^ δ * localLawControl N z := by
        have hsplit : minorResolvent A (insert i ∅) z c c - m =
            (minorResolvent A (insert i ∅) z c c - minorResolvent A ∅ z c c) +
              (minorResolvent A ∅ z c c - m) := by ring
        rw [hsplit]
        have htri := norm_add_le
          (minorResolvent A (insert i ∅) z c c - minorResolvent A ∅ z c c)
          (minorResolvent A ∅ z c c - m)
        linarith only [htri, hGi_sub c c hci hci, hdiag c]
      have hGcc_im : (minorResolvent A (insert i ∅) z c c).im ≤
          m.im + 2 * (N : ℝ) ^ δ * localLawControl N z := by
        have h1 : (minorResolvent A (insert i ∅) z c c - m).im ≤
            ‖minorResolvent A (insert i ∅) z c c - m‖ :=
          (le_abs_self _).trans (Complex.abs_im_le_norm _)
        simp only [sub_im] at h1
        linarith only [h1, hGcc_err]
      have hward : (minorResolvent A (insert i ∅) z c c).im / z.im ≤ (N : ℝ) * Φ ^ 2 := by
        have hm_div : m.im / z.im ≤ (N : ℝ) * localLawControl N z ^ 2 := by
          simpa [isoControl_zero_eq] using im_add_div_im_le_isoControl_sq hN hzim (B := 0) le_rfl
        have hΨ_div : localLawControl N z / z.im ≤ (N : ℝ) * localLawControl N z ^ 2 := by
          simpa [isoControl_zero_eq] using isoControl_div_im_le hN hzim 0
        have hΨsq : localLawControl N z ^ 2 ≤ isoControl N z B ^ 2 :=
          pow_le_pow_left₀ hΨ_nn hΨ_le_ΨB 2
        have hΦsq : Φ ^ 2 = 36 * ((N : ℝ) ^ (2 * δ)) ^ 2 * isoControl N z B ^ 2 := by
          dsimp only [Φ]; ring
        have hNδ_le : (N : ℝ) ^ δ ≤ ((N : ℝ) ^ (2 * δ)) ^ 2 := by
          calc (N : ℝ) ^ δ ≤ (N : ℝ) ^ (2 * δ) :=
                Real.rpow_le_rpow_of_exponent_le hN1 (by linarith only [hδ0])
            _ ≤ ((N : ℝ) ^ (2 * δ)) ^ 2 := by nlinarith only [hN2δ_ge1]
        have hcoef : 1 + 2 * (N : ℝ) ^ δ ≤ 36 * ((N : ℝ) ^ (2 * δ)) ^ 2 := by
          have hsq_ge1 : (1 : ℝ) ≤ ((N : ℝ) ^ (2 * δ)) ^ 2 := by nlinarith only [hN2δ_ge1]
          linarith only [hNδ_le, hsq_ge1]
        calc (minorResolvent A (insert i ∅) z c c).im / z.im
            ≤ (m.im + 2 * (N : ℝ) ^ δ * localLawControl N z) / z.im :=
              div_le_div_of_nonneg_right hGcc_im hzim.le
          _ = m.im / z.im + 2 * (N : ℝ) ^ δ * (localLawControl N z / z.im) := by ring
          _ ≤ (N : ℝ) * localLawControl N z ^ 2 +
                2 * (N : ℝ) ^ δ * ((N : ℝ) * localLawControl N z ^ 2) :=
              add_le_add hm_div (mul_le_mul_of_nonneg_left hΨ_div (by positivity))
          _ = (1 + 2 * (N : ℝ) ^ δ) * ((N : ℝ) * localLawControl N z ^ 2) := by ring
          _ ≤ (36 * ((N : ℝ) ^ (2 * δ)) ^ 2) * ((N : ℝ) * isoControl N z B ^ 2) :=
              mul_le_mul hcoef (mul_le_mul_of_nonneg_left hΨsq hN_pos.le)
                (mul_nonneg hN_pos.le (sq_nonneg _)) (by positivity)
          _ = (N : ℝ) * Φ ^ 2 := by rw [hΦsq]; ring
      rw [sum_norm_minorResolvent_apply_sq hA (insert i ∅) hzim_ne hc_notMem,
        sum_norm_minorResolvent_col_sq hA (insert i ∅) hzim_ne hc_notMem]
      exact ⟨hward, hward⟩
  -- Denominator `isoDiagDenom`, `isoDiagApprox`, `isoDiagRem`
  obtain ⟨hD_ge, hD_ne, hApprox_le4, hRem_le⟩ :=
    isoDiagApprox_bounds hW hN hA hτ hzim M hM1 hMτ hm_ge hD_err hR_err
      hdiag i (hGii_le2 i) (hGii_ge i) hGi_sub
  -- Perturbation bounds: `Δ_{i,v}`, `T_i`, `Δ_{i,0}`, `Z^{(i)}`
  have hDV_le : ‖isoDeltaV A z v i‖ ≤ 4 * ‖v i‖ * Φ := by
    rw [isoDeltaV_def]
    calc ‖star (v i) * isoY A z v i + isoRowY A z v i * v i‖
        ≤ ‖star (v i)‖ * ‖isoY A z v i‖ + ‖isoRowY A z v i‖ * ‖v i‖ := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_mul]
      _ ≤ ‖v i‖ * (2 * Φ) + (2 * Φ) * ‖v i‖ := by
          rw [norm_star]
          exact add_le_add (mul_le_mul_of_nonneg_left (hY_le i) (norm_nonneg _))
            (mul_le_mul_of_nonneg_right (hRY_le i) (norm_nonneg _))
      _ = 4 * ‖v i‖ * Φ := by ring
  have hT_le : ‖isoT A z v i‖ ≤ 2 * Φ ^ 2 := by
    rw [isoT_def]
    have h1 : ‖isoRowLin A z v i * isoLin A z v i‖ ≤ Φ ^ 2 := by
      rw [norm_mul, sq]
      exact mul_le_mul (hWt_le i) (hW_le i) (norm_nonneg _) hΦ_nn
    have h2 : ‖∑ c : Fin N, ((‖v c‖ ^ 2 : ℝ) : ℂ) *
        (∑ b : Fin N, minorResolvent A (insert i ∅) z c b * A b i) *
        (∑ a : Fin N, A i a * minorResolvent A (insert i ∅) z a c)‖ ≤ Φ ^ 2 := by
      calc _ ≤ ∑ c : Fin N, ‖v c‖ ^ 2 *
              ‖∑ b : Fin N, minorResolvent A (insert i ∅) z c b * A b i‖ *
              ‖∑ a : Fin N, A i a * minorResolvent A (insert i ∅) z a c‖ := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
        _ ≤ ∑ c : Fin N, ‖v c‖ ^ 2 * Φ ^ 2 := by
            refine Finset.sum_le_sum fun c _ ↦ ?_
            by_cases hci : c = i
            · subst hci
              have hz1 : ∑ b : Fin N, minorResolvent A (insert c ∅) z c b * A b c = 0 :=
                Finset.sum_eq_zero fun b _ ↦ by
                  rw [minorResolvent_apply_of_mem_left A (insert c ∅) z
                    (Finset.mem_insert_self c ∅) b, zero_mul]
              rw [hz1, norm_zero, mul_zero, zero_mul]; positivity
            · have hR := minorResolvent_offDiag_eq_right hA ∅ hzim_ne
                (Finset.notMem_empty c) (Finset.notMem_empty i) hci
              have hL := minorResolvent_offDiag_eq_left hA ∅ hzim_ne
                (Finset.notMem_empty i) (Finset.notMem_empty c) (Ne.symm hci)
              have hb1 : ‖∑ b : Fin N, minorResolvent A (insert i ∅) z c b * A b i‖ ≤ Φ := by
                have heq : (∑ b : Fin N, minorResolvent A (insert i ∅) z c b * A b i) =
                    -(minorResolvent A ∅ z c i / minorResolvent A ∅ z i i) := by
                  refine mul_right_cancel₀ hGii_ne ?_
                  rw [neg_mul, div_mul_cancel₀ _ hGii_ne]; linear_combination hR
                rw [heq, norm_neg, norm_div]
                exact (div_le_div₀ (by positivity) (hoff c i hci) (by positivity)
                  (hGii_ge i)).trans hinv_ratio
              have hb2 : ‖∑ a : Fin N, A i a * minorResolvent A (insert i ∅) z a c‖ ≤ Φ := by
                have heq : (∑ a : Fin N, A i a * minorResolvent A (insert i ∅) z a c) =
                    -(minorResolvent A ∅ z i c / minorResolvent A ∅ z i i) := by
                  refine mul_left_cancel₀ hGii_ne ?_
                  rw [mul_neg, mul_div_cancel₀ _ hGii_ne]; linear_combination hL
                rw [heq, norm_neg, norm_div]
                exact (div_le_div₀ (by positivity) (hoff i c (Ne.symm hci)) (by positivity)
                  (hGii_ge i)).trans hinv_ratio
              rw [mul_assoc, sq Φ]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul hb1 hb2 (norm_nonneg _) hΦ_nn) (sq_nonneg _)
        _ = (∑ c : Fin N, ‖v c‖ ^ 2) * Φ ^ 2 := (Finset.sum_mul _ _ _).symm
        _ = Φ ^ 2 := by rw [hv, one_mul]
    have htri := norm_sub_le (isoRowLin A z v i * isoLin A z v i)
      (∑ c : Fin N, ((‖v c‖ ^ 2 : ℝ) : ℂ) *
        (∑ b : Fin N, minorResolvent A (insert i ∅) z c b * A b i) *
        (∑ a : Fin N, A i a * minorResolvent A (insert i ∅) z a c))
    linarith only [htri, h1, h2]
  have hD0_le : ‖isoDeltaZero A z v i‖ ≤ 4 * Φ ^ 2 := by
    rw [isoDeltaZero_def, norm_mul]
    exact (mul_le_mul (hGii_le2 i) hT_le (norm_nonneg _) zero_le_two).trans (by ring_nf; rfl)
  have hZi_le : ‖isoOffDiag A (insert i ∅) z v‖ ≤ ‖isoOffDiag A ∅ z v‖ + 8 * Φ := by
    have hsplit := isoOffDiag_eq_add_deltas hA hzim_ne v i
    have hZeq : isoOffDiag A (insert i ∅) z v =
        isoOffDiag A ∅ z v - isoDeltaV A z v i - isoDeltaZero A z v i := by
      linear_combination -hsplit
    have hDV4 : ‖isoDeltaV A z v i‖ ≤ 4 * Φ := by
      calc ‖isoDeltaV A z v i‖ ≤ 4 * ‖v i‖ * Φ := hDV_le
        _ ≤ 4 * 1 * Φ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hv_le1 i) (by norm_num)) hΦ_nn
        _ = 4 * Φ := by ring
    have hD04 : ‖isoDeltaZero A z v i‖ ≤ 4 * Φ := by
      have hΦsq_le : Φ ^ 2 ≤ Φ := by
        have hΦ_le1 : Φ ≤ 1 := by linarith only [hΦ_hi]
        rw [sq]
        exact (mul_le_mul_of_nonneg_left hΦ_le1 hΦ_nn).trans (by rw [mul_one])
      linarith only [hD0_le, hΦsq_le]
    rw [hZeq]
    calc ‖isoOffDiag A ∅ z v - isoDeltaV A z v i - isoDeltaZero A z v i‖
        ≤ ‖isoOffDiag A ∅ z v - isoDeltaV A z v i‖ + ‖isoDeltaZero A z v i‖ := norm_sub_le _ _
      _ ≤ ‖isoOffDiag A ∅ z v‖ + ‖isoDeltaV A z v i‖ + ‖isoDeltaZero A z v i‖ :=
          add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ ‖isoOffDiag A ∅ z v‖ + 8 * Φ := by linarith only [hDV4, hD04]
  have hgood : wignerUpper H ω ∈ isoGoodSet H P z v Φ i := by
    rw [isoGoodSet_def]
    simp only [Set.mem_ofPred_eq, upperMatrix_wignerUpper hA]
    exact ⟨hvec_inf, ⟨hvec_l2, hrow_l2⟩, hGi_le3, hGi_l2, hD_ge⟩
  exact ⟨hgood, hGii_le2 i, hW_le i, hWt_le i, hY_le i, hRY_le i, hDV_le, hT_le, hD0_le,
    hApprox_le4, hRem_le, hD_ne, hZi_le⟩

end DeterministicTransfer

/-! ### Section 4: Polynomial row-sum bound on `isoMainTerm` on `isoGoodSet` -/

section RowPolyBound

/-- Deterministic row-sum bound constant for `isoMainTerm` on `isoGoodSet`. -/
@[expose] def isoRowPolyConst (M k : ℕ) (c₂ : ℝ) : ℝ :=
  (2 * (M : ℝ) * (8 * (1 + c₂)) ^ M) ^ (k + 1) * 5 * (34 : ℝ) ^ k

theorem isoRowPolyConst_nonneg (M k : ℕ) {c₂ : ℝ} (hc2 : 0 ≤ c₂) :
    0 ≤ isoRowPolyConst M k c₂ := by
  unfold isoRowPolyConst; positivity

/-- On `isoGoodSet`, `‖isoMainTerm‖` is controlled by a pure polynomial in the `i`-th row sum
`1 + ∑_x ‖A_{ix}‖`. -/
theorem norm_isoMainTerm_le_rowPoly {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω}
    {c₁ c₂ c₃ : ℝ} (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (hN : 1 ≤ N)
    {z : ℂ} {v : Fin N → ℂ} (hv : ∑ c : Fin N, ‖v c‖ ^ 2 = 1)
    {Φ : ℝ} {M a b : ℕ} (i : Fin N)
    {u : IsoUIdx N → ℂ} (hu : u ∈ isoGoodSet H P z v Φ i) :
    ‖isoMainTerm H P (upperMatrix u) z v M a b i‖ ≤
      isoRowPolyConst M (a + b) c₂ *
        (1 + ∑ x : Fin N, ‖upperMatrix u i x‖) ^ ((2 * M + 2) * (a + b + 1)) := by
  set A := upperMatrix u
  have hA : A.IsHermitian := isHermitian_upperMatrix u
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hWd := (isAsymptoticWignerMatrix_def _ _ _ _ _).mp hW
  have hc2_nn : 0 ≤ c₂ := hWd.1.le.trans hWd.2.1
  have hcol_eq (x : Fin N) : ‖A x i‖ = ‖A i x‖ := by
    have h := congr_fun (congr_fun hA.eq x) i
    simp only [Matrix.conjTranspose_apply] at h
    rw [← h, norm_star]
  set R : ℝ := 1 + ∑ x : Fin N, ‖A i x‖
  have hR_ge1 : 1 ≤ R := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hR_nn : 0 ≤ R := zero_le_one.trans hR_ge1
  have hsum_le_R : ∑ x : Fin N, ‖A i x‖ ≤ R := by dsimp only [R]; linarith
  have hAii_le_R : ‖A i i‖ ≤ R :=
    (Finset.single_le_sum (f := fun x ↦ ‖A i x‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)).trans
      hsum_le_R
  rcases hu with ⟨hV_inf, _, hG_inf, _, hD_ge⟩
  have hW_bd : ‖isoLin A z v i‖ ≤ 5 * R := by
    rw [isoLin_def]
    calc ‖∑ k : Fin N, A i k * isoVec A z v i k‖
        ≤ ∑ k : Fin N, ‖A i k‖ * 5 := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hV_inf k).1 (norm_nonneg _)
      _ = 5 * ∑ k : Fin N, ‖A i k‖ := by rw [← Finset.sum_mul, mul_comm]
      _ ≤ 5 * R := mul_le_mul_of_nonneg_left hsum_le_R (by norm_num)
  have hWt_bd : ‖isoRowLin A z v i‖ ≤ 5 * R := by
    rw [isoRowLin_def]
    calc ‖∑ k : Fin N, isoRowVec A z v i k * A k i‖
        ≤ ∑ k : Fin N, 5 * ‖A i k‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
          rw [norm_mul, hcol_eq k]
          exact mul_le_mul_of_nonneg_right (hV_inf k).2 (norm_nonneg _)
      _ = 5 * ∑ k : Fin N, ‖A i k‖ := (Finset.mul_sum _ _ _).symm
      _ ≤ 5 * R := mul_le_mul_of_nonneg_left hsum_le_R (by norm_num)
  have hT_bd : ‖isoT A z v i‖ ≤ 34 * R ^ 2 := by
    rw [isoT_def]
    have h1 : ‖isoRowLin A z v i * isoLin A z v i‖ ≤ 25 * R ^ 2 := by
      rw [norm_mul]
      calc ‖isoRowLin A z v i‖ * ‖isoLin A z v i‖
          ≤ (5 * R) * (5 * R) := mul_le_mul hWt_bd hW_bd (norm_nonneg _) (by positivity)
        _ = 25 * R ^ 2 := by ring
    have h2 : ‖∑ c : Fin N, ((‖v c‖ ^ 2 : ℝ) : ℂ) *
        (∑ b : Fin N, minorResolvent A (insert i ∅) z c b * A b i) *
        (∑ x : Fin N, A i x * minorResolvent A (insert i ∅) z x c)‖ ≤ 9 * R ^ 2 := by
      have hcb (c : Fin N) :
          ‖∑ b : Fin N, minorResolvent A (insert i ∅) z c b * A b i‖ ≤ 3 * R := by
        calc _ ≤ ∑ b : Fin N, 3 * ‖A i b‖ := by
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)
              rw [norm_mul, hcol_eq b]
              exact mul_le_mul_of_nonneg_right (hG_inf c b) (norm_nonneg _)
          _ = 3 * ∑ b : Fin N, ‖A i b‖ := (Finset.mul_sum _ _ _).symm
          _ ≤ 3 * R := mul_le_mul_of_nonneg_left hsum_le_R (by norm_num)
      have hca (c : Fin N) :
          ‖∑ x : Fin N, A i x * minorResolvent A (insert i ∅) z x c‖ ≤ 3 * R := by
        calc _ ≤ ∑ x : Fin N, ‖A i x‖ * 3 := by
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_left (hG_inf x c) (norm_nonneg _)
          _ = 3 * ∑ x : Fin N, ‖A i x‖ := by rw [← Finset.sum_mul, mul_comm]
          _ ≤ 3 * R := mul_le_mul_of_nonneg_left hsum_le_R (by norm_num)
      calc _ ≤ ∑ c : Fin N, ‖v c‖ ^ 2 * (9 * R ^ 2) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            exact (mul_le_mul (hcb c) (hca c) (norm_nonneg _) (by positivity)).trans
              (by ring_nf; rfl)
        _ = (∑ c : Fin N, ‖v c‖ ^ 2) * (9 * R ^ 2) := (Finset.sum_mul _ _ _).symm
        _ = 9 * R ^ 2 := by rw [hv, one_mul]
    exact (norm_sub_le _ _).trans (by linarith)
  have hQ_bd : ‖isoQuadRow H P A z i‖ ≤ 3 * (1 + c₂) * R ^ 2 := by
    rw [isoQuadRow_def, norm_neg]
    have hvar_sum : ∑ x : Fin N, wignerEntryVar H P i x ≤ c₂ := by
      calc ∑ x : Fin N, wignerEntryVar H P i x
          ≤ ∑ _x : Fin N, c₂ / (N : ℝ) := Finset.sum_le_sum fun x _ ↦ by
            rw [wignerEntryVar_def]; exact hWd.2.2.2.2.2.2.2.2.2.2 i x
        _ = c₂ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              mul_div_cancel₀ _ hN_pos.ne']
    have h1 : ‖∑ x : Fin N, ∑ y : Fin N, minorResolvent A (insert i ∅) z x y *
        (A i x * A y i - if x = y then (wignerEntryVar H P i x : ℂ) else 0)‖ ≤
        3 * R ^ 2 + 3 * c₂ := by
      calc _ ≤ ∑ x : Fin N, ∑ y : Fin N,
              (3 * (‖A i x‖ * ‖A i y‖) + if x = y then 3 * wignerEntryVar H P i x else 0) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ ↦ ?_)
            rw [norm_mul]
            have hsub : ‖A i x * A y i - if x = y then (wignerEntryVar H P i x : ℂ) else 0‖ ≤
                ‖A i x‖ * ‖A i y‖ + if x = y then wignerEntryVar H P i x else 0 := by
              refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
              · rw [norm_mul, hcol_eq y]
              · split_ifs
                · rw [Complex.norm_real, Real.norm_of_nonneg (wignerEntryVar_nonneg H P i x)]
                · simp
            calc ‖minorResolvent A (insert i ∅) z x y‖ *
                  ‖A i x * A y i - if x = y then (wignerEntryVar H P i x : ℂ) else 0‖
                ≤ 3 * (‖A i x‖ * ‖A i y‖ + if x = y then wignerEntryVar H P i x else 0) :=
                  mul_le_mul (hG_inf x y) hsub (norm_nonneg _) (by norm_num)
              _ = 3 * (‖A i x‖ * ‖A i y‖) + if x = y then 3 * wignerEntryVar H P i x else 0 := by
                  split_ifs <;> ring
        _ = 3 * (∑ x : Fin N, ‖A i x‖) * (∑ y : Fin N, ‖A i y‖) +
            3 * ∑ x : Fin N, wignerEntryVar H P i x := by
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
              Finset.mem_univ, ite_true]
            rw [← Finset.mul_sum]
            congr 1
            rw [mul_assoc, Finset.sum_mul]
        _ ≤ 3 * R ^ 2 + 3 * c₂ := by
            refine add_le_add ?_ (mul_le_mul_of_nonneg_left hvar_sum (by norm_num))
            rw [sq]
            have hprod := mul_le_mul hsum_le_R hsum_le_R
              (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hR_nn
            linarith
    have hR2_ge1 : 1 ≤ R ^ 2 := by nlinarith
    nlinarith
  have hRrem_bd : ‖isoSchurRem H P A z i‖ ≤ 4 * (1 + c₂) * R ^ 2 := by
    rw [isoSchurRem_def]
    have hR_le_R2 : R ≤ R ^ 2 := by nlinarith
    have h1 := norm_add_le (A i i) (isoQuadRow H P A z i)
    nlinarith
  have hDinv_le2 : ‖(isoDiagDenom H P A z i)⁻¹‖ ≤ 2 := by
    rw [norm_inv]; exact (inv_anti₀ (by norm_num) hD_ge).trans (by norm_num)
  have hS_bd : ‖isoDiagApprox H P A z M i‖ ≤ 2 * (M : ℝ) * (8 * (1 + c₂)) ^ M * R ^ (2 * M) := by
    rw [isoDiagApprox_def]
    set q := 8 * (1 + c₂) * R ^ 2
    have hq_ge1 : 1 ≤ q := by
      have hR2_ge1 : 1 ≤ R ^ 2 := by nlinarith
      dsimp only [q]; nlinarith
    have hq_bd : ‖-(isoDiagDenom H P A z i)⁻¹ * isoSchurRem H P A z i‖ ≤ q := by
      rw [norm_mul, norm_neg]
      exact (mul_le_mul hDinv_le2 hRrem_bd (norm_nonneg _) zero_le_two).trans (by
        dsimp only [q]; ring_nf; rfl)
    calc ‖∑ m ∈ Finset.range M, (isoDiagDenom H P A z i)⁻¹ *
            (-(isoDiagDenom H P A z i)⁻¹ * isoSchurRem H P A z i) ^ m‖
        ≤ ∑ m ∈ Finset.range M, 2 * q ^ M := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
          rw [norm_mul, norm_pow]
          have hm_le : m ≤ M := (Finset.mem_range.mp hm).le
          exact mul_le_mul hDinv_le2
            ((pow_le_pow_left₀ (norm_nonneg _) hq_bd m).trans (pow_le_pow_right₀ hq_ge1 hm_le))
            (by positivity) zero_le_two
      _ = 2 * (M : ℝ) * q ^ M := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ = 2 * (M : ℝ) * (8 * (1 + c₂)) ^ M * R ^ (2 * M) := by
          dsimp only [q]; rw [mul_pow, ← pow_mul]; ring
  -- Combine all factors of `isoMainTerm`
  rw [isoMainTerm_def, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_star,
    norm_pow, norm_pow, norm_star]
  set CS := 2 * (M : ℝ) * (8 * (1 + c₂)) ^ M
  have hCS_nn : 0 ≤ CS := by dsimp only [CS]; positivity
  have hexp_le : (2 * M) * (a + b + 1) + 1 + 2 * (a + b) ≤ (2 * M + 2) * (a + b + 1) := by
    have : 2 * (a + b) + 1 ≤ 2 * (a + b + 1) := by omega
    nlinarith
  calc ‖isoDiagApprox H P A z M i‖ ^ (a + 1) * ‖isoDiagApprox H P A z M i‖ ^ b *
        ‖isoLin A z v i‖ * ‖isoT A z v i‖ ^ a * ‖isoT A z v i‖ ^ b
      ≤ (CS * R ^ (2 * M)) ^ (a + 1) * (CS * R ^ (2 * M)) ^ b *
          (5 * R) * (34 * R ^ 2) ^ a * (34 * R ^ 2) ^ b := by
        refine mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul
          (pow_le_pow_left₀ (norm_nonneg _) hS_bd _)
          (pow_le_pow_left₀ (norm_nonneg _) hS_bd _) (by positivity) (by positivity))
          hW_bd (norm_nonneg _) (by positivity))
          (pow_le_pow_left₀ (norm_nonneg _) hT_bd _) (by positivity) (by positivity))
          (pow_le_pow_left₀ (norm_nonneg _) hT_bd _) (by positivity) (by positivity)
    _ = CS ^ (a + b + 1) * 5 * 34 ^ (a + b) * R ^ ((2 * M) * (a + b + 1) + 1 + 2 * (a + b)) := by
        simp_rw [mul_pow, ← pow_mul]
        have h1 : CS ^ (a + 1) * CS ^ b = CS ^ (a + b + 1) := by
          rw [← pow_add]; congr 1; omega
        have h2 : (34 : ℝ) ^ a * (34 : ℝ) ^ b = (34 : ℝ) ^ (a + b) := (pow_add _ _ _).symm
        have h3 : R ^ (2 * M * (a + 1)) * R ^ (2 * M * b) * R * R ^ (2 * a) * R ^ (2 * b) =
            R ^ ((2 * M) * (a + b + 1) + 1 + 2 * (a + b)) := by
          rw [← pow_add, ← pow_succ, ← pow_add, ← pow_add]; congr 1; ring
        calc CS ^ (a + 1) * R ^ (2 * M * (a + 1)) * (CS ^ b * R ^ (2 * M * b)) * (5 * R) *
              (34 ^ a * R ^ (2 * a)) * (34 ^ b * R ^ (2 * b))
            = (CS ^ (a + 1) * CS ^ b) * 5 * ((34 : ℝ) ^ a * (34 : ℝ) ^ b) *
                (R ^ (2 * M * (a + 1)) * R ^ (2 * M * b) * R * R ^ (2 * a) * R ^ (2 * b)) := by ring
          _ = CS ^ (a + b + 1) * 5 * 34 ^ (a + b) *
                R ^ ((2 * M) * (a + b + 1) + 1 + 2 * (a + b)) := by rw [h1, h2, h3]
    _ ≤ isoRowPolyConst M (a + b) c₂ * R ^ ((2 * M + 2) * (a + b + 1)) := by
        rw [isoRowPolyConst]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR_ge1 hexp_le) (by positivity)

end RowPolyBound

end ProbabilityTheory
