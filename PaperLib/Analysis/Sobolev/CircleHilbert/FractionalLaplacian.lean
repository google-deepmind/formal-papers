module

public import PaperLib.Analysis.Sobolev.CircleHilbert.HilbertTransform

/-!
# Periodic Fractional Laplacian on Circle Sobolev Spaces

For real regularity orders on a circle `AddCircle T` of period `T > 0`, this module defines the
bounded periodic fractional Laplacian `fracLaplacian T hα h : CircleSobolev t E →L[ℂ]
CircleSobolev s E` (`0 < α`, `s + α ≤ t`) multiplying Fourier mode `n` by `(2π |n| / T)^α`, proves
the semigroup composition law, the Calderón--Zygmund bridge `∂_x (𝓗 u) = Λ_T^1 u`, the classical
second-derivative identity `Λ_T^2 u = -∂_x^2 u`, and square-root positivity in the `H^s` inner
product.

## Main declarations

* `TauCeti.CircleSobolev.fracLaplacian`: bounded linear operator `H^t → H^s` for `0 < α` and
  `s + α ≤ t` multiplying mode `n` by `(2π |n| / T) ^ α`.
* `TauCeti.CircleSobolev.coeff_fracLaplacian`,
  `TauCeti.CircleSobolev.coeff_fracLaplacian_two_pi`,
  `TauCeti.CircleSobolev.norm_fracLaplacian_le`,
  `TauCeti.CircleSobolev.opNorm_fracLaplacian_le`: Fourier multiplier and norm bounds.
* `TauCeti.CircleSobolev.fracLaplacian_fracLaplacian`,
  `TauCeti.CircleSobolev.derivative_hilbertTransform_eq_fracLaplacian_one`,
  `TauCeti.CircleSobolev.hilbertTransform_derivative_eq_fracLaplacian_one`,
  `TauCeti.CircleSobolev.fracLaplacian_two_eq_neg_derivative_derivative`: semigroup law,
  Calderón--Zygmund derivative bridge, and classical Laplacian bridge.
* `TauCeti.CircleSobolev.inner_fracLaplacian_eq_inner_half`,
  `TauCeti.CircleSobolev.inner_fracLaplacian_symm`,
  `TauCeti.CircleSobolev.inner_fracLaplacian_self_eq_norm_sq`,
  `TauCeti.CircleSobolev.re_inner_fracLaplacian_self`: `H^s` self-adjointness and square-root
  positivity.

## References

* Yong Zhang, Fei Xu, Fengquan Li, *The singularities for a periodic transport equation*,
  arXiv:2108.11741 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter Topology Real

namespace TauCeti.CircleSobolev

section FracLaplacian

variable {r s t u : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable (T : ℝ) [hT : Fact (0 < T)]

private lemma weight_mul_norm_fracLaplacianFactor_le {α : ℝ} (hα : 0 < α) (h : s + α ≤ t)
    (n : ℤ) (x : E) :
    weight s n * ‖(((2 * Real.pi * |(n : ℝ)| / T) ^ α : ℝ) : ℂ) • x‖ ≤
      (2 * Real.pi / T) ^ α * (weight t n * ‖x‖) := by
  have hT0 : 0 ≤ 2 * Real.pi / T := div_nonneg Real.two_pi_pos.le hT.out.le
  have hbase : 0 ≤ 2 * Real.pi * |(n : ℝ)| / T :=
    div_nonneg (mul_nonneg Real.two_pi_pos.le (abs_nonneg _)) hT.out.le
  have hfac : (2 * Real.pi * |(n : ℝ)| / T) ^ α = (2 * Real.pi / T) ^ α * |(n : ℝ)| ^ α := by
    rw [show 2 * Real.pi * |(n : ℝ)| / T = 2 * Real.pi / T * |(n : ℝ)| by ring]
    exact Real.mul_rpow hT0 (abs_nonneg _)
  have hw : weight s n * |(n : ℝ)| ^ α ≤ weight t n := by
    calc weight s n * |(n : ℝ)| ^ α
        ≤ weight s n * weight α n := by
          rw [weight_def α]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (abs_nonneg _) (le_add_of_nonneg_left zero_le_one) hα.le)
            (weight_nonneg s n)
      _ = weight (s + α) n := (weight_add s α n).symm
      _ ≤ weight t n := weight_le_weight h n
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hbase α), hfac]
  calc weight s n * ((2 * Real.pi / T) ^ α * |(n : ℝ)| ^ α * ‖x‖)
      = (2 * Real.pi / T) ^ α * (weight s n * |(n : ℝ)| ^ α * ‖x‖) := by ring
    _ ≤ (2 * Real.pi / T) ^ α * (weight t n * ‖x‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw (norm_nonneg x))
          (Real.rpow_nonneg hT0 α)

/-- For `0 < α` and `s + α ≤ t`, the periodic fractional Laplacian `Λ_T^α : H^t → H^s` on
`AddCircle T`, multiplying the `n`-th Fourier coefficient by `(2π |n| / T) ^ α`. -/
def fracLaplacian {α : ℝ} (hα : 0 < α) (h : s + α ≤ t) :
    CircleSobolev t E →L[ℂ] CircleSobolev s E :=
  LinearMap.mkContinuous
    { toFun a := ⟨fun n ↦ (((2 * Real.pi * |(n : ℝ)| / T) ^ α : ℝ) : ℂ) • a.coeff n,
        memℓp_of_forall_le fun n ↦
          weight_mul_norm_fracLaplacianFactor_le T hα h n (a.coeff n)⟩
      map_add' a b := CircleSobolev.ext (funext fun n ↦ smul_add _ (a.coeff n) (b.coeff n))
      map_smul' c a := CircleSobolev.ext (funext fun n ↦ smul_comm _ c (a.coeff n)) }
    ((2 * Real.pi / T) ^ α) fun a ↦ norm_le_of_forall_le (C := (2 * Real.pi / T) ^ α)
      fun n ↦ weight_mul_norm_fracLaplacianFactor_le T hα h n (a.coeff n)

/-- Fourier coefficient formula for `fracLaplacian T hα h`: mode `n` is multiplied by
`(2π |n| / T) ^ α`. -/
@[simp, grind =]
theorem coeff_fracLaplacian {α : ℝ} (hα : 0 < α) (h : s + α ≤ t) (a : CircleSobolev t E)
    (n : ℤ) :
    (fracLaplacian T hα h a).coeff n =
      (((2 * Real.pi * |(n : ℝ)| / T) ^ α : ℝ) : ℂ) • a.coeff n :=
  (rfl)

/-- Pointwise evaluation identity characterizing `fracLaplacian T hα h a` by its Fourier
coefficients. -/
theorem fracLaplacian_apply {α : ℝ} (hα : 0 < α) (h : s + α ≤ t) (a : CircleSobolev t E) :
    (fracLaplacian T hα h a).coeff = fun n : ℤ ↦
      (((2 * Real.pi * |(n : ℝ)| / T) ^ α : ℝ) : ℂ) • a.coeff n :=
  (rfl)

/-- At frequency `0`, `fracLaplacian T hα h a` vanishes because `0 ^ α = 0` for `0 < α`. -/
theorem coeff_fracLaplacian_zero {α : ℝ} (hα : 0 < α) (h : s + α ≤ t) (a : CircleSobolev t E) :
    (fracLaplacian T hα h a).coeff 0 = 0 := by
  simp [Real.zero_rpow hα.ne']

/-- Norm bound for the periodic fractional Laplacian:
`‖Λ_T^α a‖_{H^s} ≤ (2π / T) ^ α ‖a‖_{H^t}`. -/
theorem norm_fracLaplacian_le {α : ℝ} (hα : 0 < α) (h : s + α ≤ t) (a : CircleSobolev t E) :
    ‖fracLaplacian T hα h a‖ ≤ (2 * Real.pi / T) ^ α * ‖a‖ :=
  norm_le_of_forall_le fun n ↦ weight_mul_norm_fracLaplacianFactor_le T hα h n (a.coeff n)

/-- Operator-norm bound `‖Λ_T^α‖ ≤ (2π / T) ^ α` from `H^t` to `H^s`. -/
theorem opNorm_fracLaplacian_le {α : ℝ} (hα : 0 < α) (h : s + α ≤ t) :
    ‖(fracLaplacian T hα h : CircleSobolev t E →L[ℂ] CircleSobolev s E)‖ ≤
      (2 * Real.pi / T) ^ α :=
  ContinuousLinearMap.opNorm_le_bound _
    (Real.rpow_nonneg (div_nonneg Real.two_pi_pos.le hT.out.le) α)
    (norm_fracLaplacian_le T hα h)

/-- Action of `fracLaplacian` on a single Fourier monomial `single n x`. -/
@[simp]
theorem fracLaplacian_single {α : ℝ} (hα : 0 < α) (h : s + α ≤ t) (n : ℤ) (x : E) :
    fracLaplacian T hα h (single n x) =
      single n ((((2 * Real.pi * |(n : ℝ)| / T) ^ α : ℝ) : ℂ) • x) :=
  CircleSobolev.ext <| funext fun m ↦ by
    rcases eq_or_ne m n with rfl | hm
    · simp
    · simp [hm]

/-- Post-composing `fracLaplacian` with a Sobolev inclusion lowers the target index. -/
@[simp]
theorem inclusion_fracLaplacian {α : ℝ} (hrs : r ≤ s) (hα : 0 < α) (h : s + α ≤ t)
    (a : CircleSobolev t E) :
    inclusion hrs (fracLaplacian T hα h a) = fracLaplacian T hα (by linarith) a :=
  CircleSobolev.ext <| funext fun n ↦ by simp

/-- Pre-composing `fracLaplacian` with a Sobolev inclusion raises the source index. -/
@[simp]
theorem fracLaplacian_inclusion {α : ℝ} (hα : 0 < α) (h : s + α ≤ t) (htu : t ≤ u)
    (a : CircleSobolev u E) :
    fracLaplacian T hα h (inclusion htu a) = fracLaplacian T hα (h.trans htu) a :=
  CircleSobolev.ext <| funext fun n ↦ by simp

/-- The periodic fractional Laplacian commutes with the periodic Hilbert transform. -/
@[simp]
theorem fracLaplacian_hilbertTransform {α : ℝ} (hα : 0 < α) (h : s + α ≤ t)
    (a : CircleSobolev t E) :
    fracLaplacian T hα h (hilbertTransform a) = hilbertTransform (fracLaplacian T hα h a) :=
  CircleSobolev.ext <| funext fun n ↦ by
    rw [coeff_fracLaplacian, coeff_hilbertTransform, coeff_hilbertTransform, coeff_fracLaplacian,
      smul_comm]

/-- `fracLaplacian` commutes with frequency indicator projections `indicator S`. -/
@[simp]
theorem fracLaplacian_indicator {α : ℝ} (hα : 0 < α) (h : s + α ≤ t) (S : Set ℤ)
    (a : CircleSobolev t E) :
    fracLaplacian T hα h (indicator S a) = indicator S (fracLaplacian T hα h a) :=
  CircleSobolev.ext <| funext fun n ↦ by
    by_cases hn : n ∈ S <;> simp [hn]

/-- Frequency reflection commutes with the periodic fractional Laplacian. -/
@[simp]
theorem reflect_fracLaplacian {α : ℝ} (hα : 0 < α) (h : s + α ≤ t) (a : CircleSobolev t E) :
    reflect (fracLaplacian T hα h a) = fracLaplacian T hα h (reflect a) :=
  CircleSobolev.ext <| funext fun n ↦ by simp

/-- Semigroup composition law for the periodic fractional Laplacian:
`Λ_T^α (Λ_T^β a) = Λ_T^(α + β) a`. -/
theorem fracLaplacian_fracLaplacian {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (h₁ : r + α ≤ s) (h₂ : s + β ≤ t) (a : CircleSobolev t E) :
    fracLaplacian T hα h₁ (fracLaplacian T hβ h₂ a) =
      fracLaplacian T (add_pos hα hβ) (by linarith) a :=
  CircleSobolev.ext <| funext fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [Real.zero_rpow hα.ne', Real.zero_rpow (add_pos hα hβ).ne']
    · have hpos : 0 < 2 * Real.pi * |(n : ℝ)| / T := by
        have hn' : (0 : ℝ) < |(n : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 hn)
        positivity [Real.two_pi_pos, hT.out]
      rw [coeff_fracLaplacian, coeff_fracLaplacian, coeff_fracLaplacian, smul_smul,
        ← Complex.ofReal_mul, ← Real.rpow_add hpos]

/-- Calderón--Zygmund derivative bridge: `∂_x (𝓗 a) = Λ_T^1 a`. -/
theorem derivative_hilbertTransform_eq_fracLaplacian_one (h : s + 1 ≤ t)
    (a : CircleSobolev t E) :
    derivative T h (hilbertTransform a) = fracLaplacian T zero_lt_one h a :=
  CircleSobolev.ext <| funext fun n ↦ by
    simp only [coeff_derivative, coeff_hilbertTransform, coeff_fracLaplacian, Real.rpow_one,
      smul_smul]
    congr 1
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · have habs : |(n : ℝ)| = -(n : ℝ) := abs_of_neg (Int.cast_lt_zero.2 hn)
      rw [Int.sign_eq_neg_one_of_neg hn, habs]
      push_cast
      ring_nf
      simp [I_sq]
    · simp
    · have habs : |(n : ℝ)| = (n : ℝ) := abs_of_pos (Int.cast_pos.2 hn)
      rw [Int.sign_eq_one_of_pos hn, habs]
      push_cast
      ring_nf
      simp [I_sq]

/-- Commuted Calderón--Zygmund derivative bridge: `𝓗 (∂_x a) = Λ_T^1 a`. -/
theorem hilbertTransform_derivative_eq_fracLaplacian_one (h : s + 1 ≤ t)
    (a : CircleSobolev t E) :
    hilbertTransform (derivative T h a) = fracLaplacian T zero_lt_one h a := by
  rw [← derivative_hilbertTransform, derivative_hilbertTransform_eq_fracLaplacian_one]

/-- Second-order fractional Laplacian equals minus the second derivative:
`Λ_T^2 a = -∂_x (∂_x a)`. -/
theorem fracLaplacian_two_eq_neg_derivative_derivative (h₁ : r + 1 ≤ s) (h₂ : s + 1 ≤ t)
    (a : CircleSobolev t E) :
    fracLaplacian T two_pos (by linarith : r + 2 ≤ t) a =
      -derivative T h₁ (derivative T h₂ a) :=
  CircleSobolev.ext <| funext fun n ↦ by
    simp only [coeff_fracLaplacian, Real.rpow_two, coeff_neg, Pi.neg_apply, coeff_derivative,
      smul_smul, ← neg_smul]
    congr 1
    have hsq : |(n : ℝ)| ^ 2 = (n : ℝ) ^ 2 := sq_abs (n : ℝ)
    rw [div_pow, mul_pow, hsq]
    push_cast
    ring_nf
    simp [I_sq]

end FracLaplacian

section FracLaplacianTwoPi

variable {s t : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

local instance instFactTwoPiPosFracLaplacian : Fact (0 < 2 * Real.pi) :=
  ⟨Real.two_pi_pos⟩

/-- On the circle of period `2π`, `fracLaplacian (2 * π) hα h` multiplies mode `n` by `|n| ^ α`. -/
theorem coeff_fracLaplacian_two_pi {α : ℝ} (hα : 0 < α) (h : s + α ≤ t)
    (a : CircleSobolev t E) (n : ℤ) :
    (fracLaplacian (2 * Real.pi) hα h a).coeff n = ((|(n : ℝ)| ^ α : ℝ) : ℂ) • a.coeff n := by
  rw [coeff_fracLaplacian]
  have hcancel : 2 * Real.pi * |(n : ℝ)| / (2 * Real.pi) = |(n : ℝ)| :=
    mul_div_cancel_left₀ |(n : ℝ)| Real.two_pi_pos.ne'
  rw [hcancel]

end FracLaplacianTwoPi

section FracLaplacianInner

variable {s : ℝ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable (T : ℝ) [hT : Fact (0 < T)]

/-- Square-root factorization of the `H^s` inner product for `fracLaplacian`:
`⟪Λ_T^α a, b⟫_{H^s} = ⟪Λ_T^(α/2) a, Λ_T^(α/2) b⟫_{H^s}`. -/
theorem inner_fracLaplacian_eq_inner_half {α : ℝ} (hα : 0 < α)
    (a b : CircleSobolev (s + α) F) :
    inner ℂ (fracLaplacian T hα le_rfl a) (inclusion (by linarith) b) =
      inner ℂ (fracLaplacian T (half_pos hα) (by linarith : s + α / 2 ≤ s + α) a)
        (fracLaplacian T (half_pos hα) (by linarith : s + α / 2 ≤ s + α) b) := by
  refine (hasSum_inner (fracLaplacian T hα le_rfl a) (inclusion (by linarith) b)).unique ?_
  convert hasSum_inner (fracLaplacian T (half_pos hα) (by linarith : s + α / 2 ≤ s + α) a)
    (fracLaplacian T (half_pos hα) (by linarith : s + α / 2 ≤ s + α) b) using 1
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Real.zero_rpow hα.ne', Real.zero_rpow (half_pos hα).ne']
  · have hpos : 0 < 2 * Real.pi * |(n : ℝ)| / T := by
      have hn' : (0 : ℝ) < |(n : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 hn)
      positivity [Real.two_pi_pos, hT.out]
    have hsplit : (2 * Real.pi * |(n : ℝ)| / T) ^ α =
        (2 * Real.pi * |(n : ℝ)| / T) ^ (α / 2) * (2 * Real.pi * |(n : ℝ)| / T) ^ (α / 2) := by
      rw [← Real.rpow_add hpos, add_halves]
    rw [coeff_fracLaplacian, coeff_inclusion, coeff_fracLaplacian, coeff_fracLaplacian,
      inner_smul_left, inner_smul_left, inner_smul_right, conj_ofReal, conj_ofReal, hsplit,
      Complex.ofReal_mul]
    ring

/-- Symmetry of `fracLaplacian` with respect to the `H^s` inner product. -/
theorem inner_fracLaplacian_symm {α : ℝ} (hα : 0 < α) (a b : CircleSobolev (s + α) F) :
    inner ℂ (fracLaplacian T hα le_rfl a) (inclusion (by linarith) b) =
      inner ℂ (inclusion (by linarith) a) (fracLaplacian T hα le_rfl b) := by
  refine (hasSum_inner (fracLaplacian T hα le_rfl a) (inclusion (by linarith) b)).unique ?_
  convert hasSum_inner (inclusion (by linarith) a) (fracLaplacian T hα le_rfl b) using 1
  ext n
  rw [coeff_fracLaplacian, coeff_inclusion, coeff_inclusion, coeff_fracLaplacian,
    inner_smul_left, inner_smul_right, conj_ofReal]

/-- Positivity identity `⟪Λ_T^α a, a⟫_{H^s} = ‖Λ_T^(α/2) a‖_{H^s}^2` in `ℂ`. -/
theorem inner_fracLaplacian_self_eq_norm_sq {α : ℝ} (hα : 0 < α)
    (a : CircleSobolev (s + α) F) :
    inner ℂ (fracLaplacian T hα le_rfl a) (inclusion (by linarith) a) =
      ((‖fracLaplacian T (half_pos hα) (by linarith : s + α / 2 ≤ s + α) a‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_fracLaplacian_eq_inner_half T hα a a, inner_self_eq_norm_sq_to_K]
  norm_cast

/-- Real-part positivity identity `Re ⟪Λ_T^α a, a⟫_{H^s} = ‖Λ_T^(α/2) a‖_{H^s}^2`. -/
theorem re_inner_fracLaplacian_self {α : ℝ} (hα : 0 < α) (a : CircleSobolev (s + α) F) :
    (inner ℂ (fracLaplacian T hα le_rfl a) (inclusion (by linarith) a)).re =
      ‖fracLaplacian T (half_pos hα) (by linarith : s + α / 2 ≤ s + α) a‖ ^ 2 := by
  rw [inner_fracLaplacian_self_eq_norm_sq T hα a, Complex.ofReal_re]

end FracLaplacianInner

end TauCeti.CircleSobolev
