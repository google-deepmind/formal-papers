module

public import PaperLib.Analysis.Sobolev.CircleHilbert.FractionalLaplacian

/-!
# Real, Odd, and Even Profiles, Sine-Series Representations, and Trigonometric Modes

This module defines conjugate-symmetric (real), odd, and even profiles on the scalar circle
Sobolev spaces `TauCeti.CircleSobolev s ℂ`, characterizes them on continuous representatives for
`s > 1 / 2`, proves operator preservation and parity-swap laws under differentiation,
multiplication, the periodic Hilbert transform, and the fractional Laplacian, establishes the
`2π`-periodic sine-series representation for odd profiles, and evaluates `hilbertTransform` and
`fracLaplacian (2 * π)` on the trigonometric mode elements `sinMode n` and `cosMode n`.

## Main declarations

* `TauCeti.CircleSobolev.IsRealProfile`, `TauCeti.CircleSobolev.IsOddProfile`,
  `TauCeti.CircleSobolev.IsEvenProfile`: Fourier-coefficient reality and parity predicates on
  `CircleSobolev s ℂ`.
* `TauCeti.CircleSobolev.toContinuousMap_reflect`,
  `TauCeti.CircleSobolev.isRealProfile_iff_im_toContinuousMap_eq_zero`,
  `TauCeti.CircleSobolev.isOddProfile_iff_toContinuousMap_neg`,
  `TauCeti.CircleSobolev.isEvenProfile_iff_toContinuousMap_neg`: continuous-representative
  equivalences (`1 / 2 < s`).
* `TauCeti.CircleSobolev.hasSum_sin_of_isOddProfile`,
  `TauCeti.CircleSobolev.toContinuousMap_two_pi_eq_tsum_sin_of_isOddProfile`,
  `TauCeti.CircleSobolev.I_mul_coeff_eq_re_of_isRealProfile_of_isOddProfile`: pure-imaginary mode
  structure for real odd profiles and `2π`-periodic sine-series expansions.
* `TauCeti.CircleSobolev.sinMode`, `TauCeti.CircleSobolev.cosMode`,
  `TauCeti.CircleSobolev.hilbertTransform_sinMode`,
  `TauCeti.CircleSobolev.hilbertTransform_cosMode`,
  `TauCeti.CircleSobolev.fracLaplacian_two_pi_sinMode`,
  `TauCeti.CircleSobolev.fracLaplacian_two_pi_cosMode`: concrete trigonometric mode witnesses.

## References

* Yong Zhang, Fei Xu, Fengquan Li, *The singularities for a periodic transport equation*,
  arXiv:2108.11741 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter Topology Real

namespace TauCeti.CircleSobolev

/-! ### Part 1: Real, Odd, and Even Profiles -/

section Profiles

variable {s t : ℝ}

/-- A scalar Sobolev element `a : CircleSobolev s ℂ` is a *real* (conjugate-symmetric) profile if
`a.coeff (-n) = conj (a.coeff n)` for every `n : ℤ`. -/
def IsRealProfile (a : CircleSobolev s ℂ) : Prop :=
  ∀ n : ℤ, a.coeff (-n) = starRingEnd ℂ (a.coeff n)

/-- An element `a : CircleSobolev s ℂ` is an *odd* profile if `a.coeff (-n) = -a.coeff n` for
every `n : ℤ`. -/
def IsOddProfile (a : CircleSobolev s ℂ) : Prop :=
  ∀ n : ℤ, a.coeff (-n) = -a.coeff n

/-- An element `a : CircleSobolev s ℂ` is an *even* profile if `a.coeff (-n) = a.coeff n` for
every `n : ℤ`. -/
def IsEvenProfile (a : CircleSobolev s ℂ) : Prop :=
  ∀ n : ℤ, a.coeff (-n) = a.coeff n

/-- Unfolding identity for `IsRealProfile`. -/
theorem isRealProfile_def (a : CircleSobolev s ℂ) :
    IsRealProfile a = ∀ n : ℤ, a.coeff (-n) = starRingEnd ℂ (a.coeff n) :=
  (rfl)

/-- Unfolding identity for `IsOddProfile`. -/
theorem isOddProfile_def (a : CircleSobolev s ℂ) :
    IsOddProfile a = ∀ n : ℤ, a.coeff (-n) = -a.coeff n :=
  (rfl)

/-- Unfolding identity for `IsEvenProfile`. -/
theorem isEvenProfile_def (a : CircleSobolev s ℂ) :
    IsEvenProfile a = ∀ n : ℤ, a.coeff (-n) = a.coeff n :=
  (rfl)

@[simp, grind =]
theorem isRealProfile_iff (a : CircleSobolev s ℂ) :
    IsRealProfile a ↔ ∀ n : ℤ, a.coeff (-n) = starRingEnd ℂ (a.coeff n) :=
  (Iff.rfl)

@[simp, grind =]
theorem isOddProfile_iff (a : CircleSobolev s ℂ) :
    IsOddProfile a ↔ ∀ n : ℤ, a.coeff (-n) = -a.coeff n :=
  (Iff.rfl)

@[simp, grind =]
theorem isEvenProfile_iff (a : CircleSobolev s ℂ) :
    IsEvenProfile a ↔ ∀ n : ℤ, a.coeff (-n) = a.coeff n :=
  (Iff.rfl)

/-- `IsOddProfile a` is equivalent to `reflect a = -a`. -/
theorem isOddProfile_iff_reflect (a : CircleSobolev s ℂ) :
    IsOddProfile a ↔ reflect a = -a := by
  simp [CircleSobolev.ext_iff, funext_iff]

/-- `IsEvenProfile a` is equivalent to `reflect a = a`. -/
theorem isEvenProfile_iff_reflect (a : CircleSobolev s ℂ) :
    IsEvenProfile a ↔ reflect a = a := by
  simp [CircleSobolev.ext_iff, funext_iff]

/-- Every odd profile has vanishing zero Fourier coefficient. -/
theorem IsOddProfile.coeff_zero {a : CircleSobolev s ℂ} (ha : IsOddProfile a) :
    a.coeff 0 = 0 := by
  have h0 := ha 0
  rw [neg_zero] at h0
  exact CharZero.eq_neg_self_iff.1 h0

/-- The zero element is a real, odd, and even profile. -/
theorem IsRealProfile.zero : IsRealProfile (0 : CircleSobolev s ℂ) := by simp

/-- The zero element is an odd profile. -/
theorem IsOddProfile.zero : IsOddProfile (0 : CircleSobolev s ℂ) := by simp

/-- The zero element is an even profile. -/
theorem IsEvenProfile.zero : IsEvenProfile (0 : CircleSobolev s ℂ) := by simp

/-- Sums of real profiles are real profiles. -/
theorem IsRealProfile.add {a b : CircleSobolev s ℂ} (ha : IsRealProfile a)
    (hb : IsRealProfile b) : IsRealProfile (a + b) := fun n ↦ by
  simp [ha n, hb n]

/-- Negatives of real profiles are real profiles. -/
theorem IsRealProfile.neg {a : CircleSobolev s ℂ} (ha : IsRealProfile a) :
    IsRealProfile (-a) := fun n ↦ by
  simp [ha n]

/-- Differences of real profiles are real profiles. -/
theorem IsRealProfile.sub {a b : CircleSobolev s ℂ} (ha : IsRealProfile a)
    (hb : IsRealProfile b) : IsRealProfile (a - b) := fun n ↦ by
  simp [ha n, hb n]

/-- Real scalar multiples of real profiles are real profiles. -/
theorem IsRealProfile.real_smul (r : ℝ) {a : CircleSobolev s ℂ} (ha : IsRealProfile a) :
    IsRealProfile (r • a) := fun n ↦ by
  rw [← Complex.coe_smul]
  simp [ha n]

/-- Sobolev inclusions preserve real profiles. -/
theorem IsRealProfile.inclusion (h : t ≤ s) {a : CircleSobolev s ℂ} (ha : IsRealProfile a) :
    IsRealProfile (inclusion h a) := fun n ↦ by
  simpa using ha n

/-- Sums of odd profiles are odd profiles. -/
theorem IsOddProfile.add {a b : CircleSobolev s ℂ} (ha : IsOddProfile a)
    (hb : IsOddProfile b) : IsOddProfile (a + b) := by
  rw [isOddProfile_iff_reflect] at ha hb ⊢
  rw [map_add, ha, hb, neg_add]

/-- Negatives of odd profiles are odd profiles. -/
theorem IsOddProfile.neg {a : CircleSobolev s ℂ} (ha : IsOddProfile a) :
    IsOddProfile (-a) := by
  rw [isOddProfile_iff_reflect] at ha ⊢
  rw [map_neg, ha]

/-- Differences of odd profiles are odd profiles. -/
theorem IsOddProfile.sub {a b : CircleSobolev s ℂ} (ha : IsOddProfile a)
    (hb : IsOddProfile b) : IsOddProfile (a - b) := by
  rw [sub_eq_add_neg]
  exact ha.add hb.neg

/-- Complex scalar multiples of odd profiles are odd profiles. -/
theorem IsOddProfile.smul (c : ℂ) {a : CircleSobolev s ℂ} (ha : IsOddProfile a) :
    IsOddProfile (c • a) := by
  rw [isOddProfile_iff_reflect] at ha ⊢
  rw [map_smul, ha, smul_neg]

/-- Sobolev inclusions preserve odd profiles. -/
theorem IsOddProfile.inclusion (h : t ≤ s) {a : CircleSobolev s ℂ} (ha : IsOddProfile a) :
    IsOddProfile (inclusion h a) := fun n ↦ by
  simpa using ha n

/-- Sums of even profiles are even profiles. -/
theorem IsEvenProfile.add {a b : CircleSobolev s ℂ} (ha : IsEvenProfile a)
    (hb : IsEvenProfile b) : IsEvenProfile (a + b) := by
  rw [isEvenProfile_iff_reflect] at ha hb ⊢
  rw [map_add, ha, hb]

/-- Negatives of even profiles are even profiles. -/
theorem IsEvenProfile.neg {a : CircleSobolev s ℂ} (ha : IsEvenProfile a) :
    IsEvenProfile (-a) := by
  rw [isEvenProfile_iff_reflect] at ha ⊢
  rw [map_neg, ha]

/-- Differences of even profiles are even profiles. -/
theorem IsEvenProfile.sub {a b : CircleSobolev s ℂ} (ha : IsEvenProfile a)
    (hb : IsEvenProfile b) : IsEvenProfile (a - b) := by
  rw [sub_eq_add_neg]
  exact ha.add hb.neg

/-- Complex scalar multiples of even profiles are even profiles. -/
theorem IsEvenProfile.smul (c : ℂ) {a : CircleSobolev s ℂ} (ha : IsEvenProfile a) :
    IsEvenProfile (c • a) := by
  rw [isEvenProfile_iff_reflect] at ha ⊢
  rw [map_smul, ha]

/-- Sobolev inclusions preserve even profiles. -/
theorem IsEvenProfile.inclusion (h : t ≤ s) {a : CircleSobolev s ℂ} (ha : IsEvenProfile a) :
    IsEvenProfile (inclusion h a) := fun n ↦ by
  simpa using ha n

/-- On continuous representatives (`s > 1 / 2`), frequency reflection corresponds to `x ↦ -x` on
`AddCircle T`. -/
theorem toContinuousMap_reflect {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (T : ℝ) [Fact (0 < T)] (hs : 1 / 2 < s) (a : CircleSobolev s E)
    (x : AddCircle T) :
    toContinuousMap T hs (reflect a) x = toContinuousMap T hs a (-x) := by
  rw [toContinuousMap_apply, toContinuousMap_apply, ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  simp only [Equiv.neg_apply, coeff_reflect, neg_neg, AddCircle.fourier_apply, neg_zsmul, zsmul_neg]

private lemma hasSum_toContinuousMap_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (T : ℝ) [Fact (0 < T)] (hs : 1 / 2 < s) (a : CircleSobolev s E)
    (x : AddCircle T) :
    HasSum (fun n : ℤ ↦ AddCircle.fourier n x • a.coeff n) (toContinuousMap T hs a x) := by
  simpa only [Function.comp_def, ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply',
    ContinuousMap.const_apply] using
    (hasSum_toContinuousMap T hs a).mapL (ContinuousMap.evalCLM ℂ x)

private def conjReflect (a : CircleSobolev s ℂ) : CircleSobolev s ℂ where
  coeff n := starRingEnd ℂ (a.coeff (-n))
  memℓp_weight_smul_coeff :=
    memℓp_of_forall_le (a := reflect a) (C := 1) fun n ↦ by simp

private lemma toContinuousMap_conjReflect (T : ℝ) [Fact (0 < T)] (hs : 1 / 2 < s)
    (a : CircleSobolev s ℂ) (x : AddCircle T) :
    toContinuousMap T hs (conjReflect a) x = starRingEnd ℂ (toContinuousMap T hs a x) := by
  have h1 := (hasSum_toContinuousMap_apply T hs a x).mapL Complex.conjCLE.toContinuousLinearMap
  have h2 := (Equiv.neg ℤ).hasSum_iff.2 h1
  rw [toContinuousMap_apply]
  refine (tsum_congr fun n ↦ ?_).trans h2.tsum_eq
  simp only [Function.comp_def, Equiv.neg_apply, ContinuousLinearEquiv.coe_coe,
    Complex.conjCLE_apply, smul_eq_mul, map_mul, conjReflect, AddCircle.fourier_neg,
    starRingEnd_self_apply]

/-- A real profile has real-valued continuous representative (`im = 0` everywhere on
`AddCircle T`). -/
theorem IsRealProfile.im_toContinuousMap_eq_zero (T : ℝ) [Fact (0 < T)] (hs : 1 / 2 < s)
    {a : CircleSobolev s ℂ} (ha : IsRealProfile a) (x : AddCircle T) :
    (toContinuousMap T hs a x).im = 0 := by
  have hca : conjReflect a = a := CircleSobolev.ext <| funext fun n ↦ by
    simp [conjReflect, ha n]
  have hx := toContinuousMap_conjReflect T hs a x
  rw [hca] at hx
  exact Complex.conj_eq_iff_im.1 hx.symm

/-- For `s > 1 / 2`, `IsRealProfile a` holds if and only if the continuous representative of `a`
has zero imaginary part everywhere on `AddCircle T`. -/
theorem isRealProfile_iff_im_toContinuousMap_eq_zero (T : ℝ) [Fact (0 < T)] (hs : 1 / 2 < s)
    (a : CircleSobolev s ℂ) :
    IsRealProfile a ↔ ∀ x : AddCircle T, (toContinuousMap T hs a x).im = 0 := by
  refine ⟨fun ha x ↦ ha.im_toContinuousMap_eq_zero T hs x, fun him ↦ ?_⟩
  have hmap : toContinuousMap T hs (conjReflect a) = toContinuousMap T hs a :=
    ContinuousMap.ext fun x ↦ by
      rw [toContinuousMap_conjReflect, Complex.conj_eq_iff_im.2 (him x)]
  have heq : conjReflect a = a := toContinuousMap_injective T hs hmap
  intro n
  have hn := congrArg (fun b : CircleSobolev s ℂ ↦ b.coeff (-n)) heq
  simpa only [conjReflect, neg_neg] using hn.symm

/-- An odd profile has odd continuous representative on `AddCircle T`. -/
theorem IsOddProfile.toContinuousMap_neg (T : ℝ) [Fact (0 < T)] (hs : 1 / 2 < s)
    {a : CircleSobolev s ℂ} (ha : IsOddProfile a) (x : AddCircle T) :
    toContinuousMap T hs a (-x) = -toContinuousMap T hs a x := by
  rw [← toContinuousMap_reflect, (isOddProfile_iff_reflect a).1 ha, map_neg,
    neg_apply]

/-- For `s > 1 / 2`, `IsOddProfile a` holds if and only if the continuous representative of `a`
is odd on `AddCircle T`. -/
theorem isOddProfile_iff_toContinuousMap_neg (T : ℝ) [Fact (0 < T)] (hs : 1 / 2 < s)
    (a : CircleSobolev s ℂ) :
    IsOddProfile a ↔
      ∀ x : AddCircle T, toContinuousMap T hs a (-x) = -toContinuousMap T hs a x := by
  refine ⟨fun ha x ↦ ha.toContinuousMap_neg T hs x, fun hodd ↦ ?_⟩
  rw [isOddProfile_iff_reflect]
  refine toContinuousMap_injective T hs (ContinuousMap.ext fun x ↦ ?_)
  rw [toContinuousMap_reflect, hodd x, map_neg, neg_apply]

/-- An even profile has even continuous representative on `AddCircle T`. -/
theorem IsEvenProfile.toContinuousMap_neg (T : ℝ) [Fact (0 < T)] (hs : 1 / 2 < s)
    {a : CircleSobolev s ℂ} (ha : IsEvenProfile a) (x : AddCircle T) :
    toContinuousMap T hs a (-x) = toContinuousMap T hs a x := by
  rw [← toContinuousMap_reflect, (isEvenProfile_iff_reflect a).1 ha]

/-- For `s > 1 / 2`, `IsEvenProfile a` holds if and only if the continuous representative of `a`
is even on `AddCircle T`. -/
theorem isEvenProfile_iff_toContinuousMap_neg (T : ℝ) [Fact (0 < T)] (hs : 1 / 2 < s)
    (a : CircleSobolev s ℂ) :
    IsEvenProfile a ↔
      ∀ x : AddCircle T, toContinuousMap T hs a (-x) = toContinuousMap T hs a x := by
  refine ⟨fun ha x ↦ ha.toContinuousMap_neg T hs x, fun heven ↦ ?_⟩
  rw [isEvenProfile_iff_reflect]
  refine toContinuousMap_injective T hs (ContinuousMap.ext fun x ↦ ?_)
  rw [toContinuousMap_reflect, heven x]

/-- The periodic Hilbert transform preserves real (conjugate-symmetric) profiles. -/
theorem IsRealProfile.hilbertTransform {a : CircleSobolev s ℂ} (ha : IsRealProfile a) :
    IsRealProfile (CircleSobolev.hilbertTransform a) := fun n ↦ by
  simp only [coeff_hilbertTransform, smul_eq_mul, Int.sign_neg, Int.cast_neg, ha n, map_mul,
    map_neg, conj_I, map_intCast]
  ring

/-- Differentiation preserves real (conjugate-symmetric) profiles. -/
theorem IsRealProfile.derivative (T : ℝ) [Fact (0 < T)] (h : s + 1 ≤ t)
    {a : CircleSobolev t ℂ} (ha : IsRealProfile a) :
    IsRealProfile (CircleSobolev.derivative T h a) := fun n ↦ by
  simp only [coeff_derivative, smul_eq_mul, Int.cast_neg, ha n, map_mul, map_div₀, map_ofNat,
    conj_ofReal, conj_I, map_intCast]
  ring

/-- The periodic fractional Laplacian preserves real (conjugate-symmetric) profiles. -/
theorem IsRealProfile.fracLaplacian (T : ℝ) [Fact (0 < T)] {α : ℝ} (hα : 0 < α)
    (h : s + α ≤ t) {a : CircleSobolev t ℂ} (ha : IsRealProfile a) :
    IsRealProfile (CircleSobolev.fracLaplacian T hα h a) := fun n ↦ by
  simp [ha n]

/-- Multiplication in `CircleSobolev s ℂ` (`s > 1 / 2`) preserves real profiles. -/
theorem IsRealProfile.mul (s : ℝ) [hs : Fact (1 / 2 < s)] {a b : CircleSobolev s ℂ}
    (ha : IsRealProfile a) (hb : IsRealProfile b) :
    IsRealProfile (a * b) := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  rw [isRealProfile_iff_im_toContinuousMap_eq_zero 1 hs.out]
  intro x
  rw [toContinuousMap_mul, mul_apply, Complex.mul_im,
    ha.im_toContinuousMap_eq_zero 1 hs.out x, hb.im_toContinuousMap_eq_zero 1 hs.out x]
  ring

/-- The periodic Hilbert transform maps odd profiles to even profiles. -/
theorem IsOddProfile.isEvenProfile_hilbertTransform {a : CircleSobolev s ℂ}
    (ha : IsOddProfile a) :
    IsEvenProfile (CircleSobolev.hilbertTransform a) := by
  rw [isOddProfile_iff_reflect] at ha
  rw [isEvenProfile_iff_reflect, reflect_hilbertTransform, ha, map_neg, neg_neg]

/-- Differentiation maps odd profiles to even profiles. -/
theorem IsOddProfile.isEvenProfile_derivative (T : ℝ) [Fact (0 < T)] (h : s + 1 ≤ t)
    {a : CircleSobolev t ℂ} (ha : IsOddProfile a) :
    IsEvenProfile (CircleSobolev.derivative T h a) := by
  rw [isOddProfile_iff_reflect] at ha
  rw [isEvenProfile_iff_reflect, reflect_derivative, ha, map_neg, neg_neg]

/-- The periodic Hilbert transform maps even profiles to odd profiles. -/
theorem IsEvenProfile.isOddProfile_hilbertTransform {a : CircleSobolev s ℂ}
    (ha : IsEvenProfile a) :
    IsOddProfile (CircleSobolev.hilbertTransform a) := by
  rw [isEvenProfile_iff_reflect] at ha
  rw [isOddProfile_iff_reflect, reflect_hilbertTransform, ha]

/-- Differentiation maps even profiles to odd profiles. -/
theorem IsEvenProfile.isOddProfile_derivative (T : ℝ) [Fact (0 < T)] (h : s + 1 ≤ t)
    {a : CircleSobolev t ℂ} (ha : IsEvenProfile a) :
    IsOddProfile (CircleSobolev.derivative T h a) := by
  rw [isEvenProfile_iff_reflect] at ha
  rw [isOddProfile_iff_reflect, reflect_derivative, ha]

/-- The periodic fractional Laplacian preserves odd profiles. -/
theorem IsOddProfile.fracLaplacian (T : ℝ) [Fact (0 < T)] {α : ℝ} (hα : 0 < α)
    (h : s + α ≤ t) {a : CircleSobolev t ℂ} (ha : IsOddProfile a) :
    IsOddProfile (CircleSobolev.fracLaplacian T hα h a) := by
  rw [isOddProfile_iff_reflect] at ha ⊢
  rw [reflect_fracLaplacian, ha, map_neg]

/-- The periodic fractional Laplacian preserves even profiles. -/
theorem IsEvenProfile.fracLaplacian (T : ℝ) [Fact (0 < T)] {α : ℝ} (hα : 0 < α)
    (h : s + α ≤ t) {a : CircleSobolev t ℂ} (ha : IsEvenProfile a) :
    IsEvenProfile (CircleSobolev.fracLaplacian T hα h a) := by
  rw [isEvenProfile_iff_reflect] at ha ⊢
  rw [reflect_fracLaplacian, ha]

/-- The product of two even profiles in `CircleSobolev s ℂ` (`s > 1 / 2`) is even. -/
theorem IsEvenProfile.mul_isEvenProfile (s : ℝ) [Fact (1 / 2 < s)] {a b : CircleSobolev s ℂ}
    (ha : IsEvenProfile a) (hb : IsEvenProfile b) :
    IsEvenProfile (a * b) := by
  rw [isEvenProfile_iff_reflect] at ha hb ⊢
  rw [reflect_mul, ha, hb]

/-- The product of two odd profiles in `CircleSobolev s ℂ` (`s > 1 / 2`) is even. -/
theorem IsOddProfile.mul_isOddProfile (s : ℝ) [Fact (1 / 2 < s)] {a b : CircleSobolev s ℂ}
    (ha : IsOddProfile a) (hb : IsOddProfile b) :
    IsEvenProfile (a * b) := by
  rw [isOddProfile_iff_reflect] at ha hb
  rw [isEvenProfile_iff_reflect, reflect_mul, ha, hb, neg_mul_neg]

/-- The product of an even profile and an odd profile in `CircleSobolev s ℂ` (`s > 1 / 2`) is
odd. -/
theorem IsEvenProfile.mul_isOddProfile (s : ℝ) [Fact (1 / 2 < s)] {a b : CircleSobolev s ℂ}
    (ha : IsEvenProfile a) (hb : IsOddProfile b) :
    IsOddProfile (a * b) := by
  rw [isEvenProfile_iff_reflect] at ha
  rw [isOddProfile_iff_reflect] at hb ⊢
  rw [reflect_mul, ha, hb, mul_neg]

/-- The product of an odd profile and an even profile in `CircleSobolev s ℂ` (`s > 1 / 2`) is
odd. -/
theorem IsOddProfile.mul_isEvenProfile (s : ℝ) [Fact (1 / 2 < s)] {a b : CircleSobolev s ℂ}
    (ha : IsOddProfile a) (hb : IsEvenProfile b) :
    IsOddProfile (a * b) := by
  rw [mul_comm]
  exact hb.mul_isOddProfile s ha

/-- Every Fourier coefficient of a profile that is both real and odd has zero real part. -/
theorem re_coeff_eq_zero_of_isRealProfile_of_isOddProfile {a : CircleSobolev s ℂ}
    (hr : IsRealProfile a) (ho : IsOddProfile a) (n : ℤ) :
    (a.coeff n).re = 0 := by
  have h : starRingEnd ℂ (a.coeff n) = -a.coeff n := by
    rw [← hr n, ho n]
  have hre := congrArg Complex.re h
  simp only [conj_re, neg_re] at hre
  linarith

/-- For a real odd profile, `i * a.coeff n` has zero imaginary part for every `n : ℤ`. -/
theorem im_I_mul_coeff_eq_zero_of_isRealProfile_of_isOddProfile {a : CircleSobolev s ℂ}
    (hr : IsRealProfile a) (ho : IsOddProfile a) (n : ℤ) :
    (Complex.I * a.coeff n).im = 0 := by
  simp [re_coeff_eq_zero_of_isRealProfile_of_isOddProfile hr ho n]

/-- Pure-imaginary mode characterization for a real odd profile:
`i * a.coeff n` is real, equal to `((i * a.coeff n).re : ℂ)` for every `n : ℤ`. -/
theorem I_mul_coeff_eq_re_of_isRealProfile_of_isOddProfile {a : CircleSobolev s ℂ}
    (hr : IsRealProfile a) (ho : IsOddProfile a) (n : ℤ) :
    Complex.I * a.coeff n = ((Complex.I * a.coeff n).re : ℂ) :=
  Complex.ext rfl (by simp [im_I_mul_coeff_eq_zero_of_isRealProfile_of_isOddProfile hr ho n])

/-- Equivalence characterizing profiles that are simultaneously real and odd by oddness plus
purely imaginary Fourier modes. -/
theorem isRealProfile_and_isOddProfile_iff (a : CircleSobolev s ℂ) :
    IsRealProfile a ∧ IsOddProfile a ↔
      IsOddProfile a ∧ ∀ n : ℤ, (Complex.I * a.coeff n).im = 0 := by
  refine ⟨fun ⟨hr, ho⟩ ↦ ⟨ho, im_I_mul_coeff_eq_zero_of_isRealProfile_of_isOddProfile hr ho⟩,
    fun ⟨ho, him⟩ ↦ ⟨fun n ↦ ?_, ho⟩⟩
  rw [ho n]
  have hre : (a.coeff n).re = 0 := by simpa using him n
  exact Complex.ext (by simp [hre]) (by simp)

end Profiles

/-! ### Part 2: `2π`-Periodic Sine-Series Expansions and Trigonometric Modes -/

section TwoPiModes

variable {s t : ℝ}

local instance instFactTwoPiPosProfiles : Fact (0 < 2 * Real.pi) :=
  ⟨Real.two_pi_pos⟩

/-- For `s > 1 / 2` and an odd profile `a : CircleSobolev s ℂ`, the `2π`-periodic Fourier series
at `x : ℝ` pairs positive and negative modes into the convergent sine series
`∑_{n ≥ 0} 2 i a_n sin(n x)`. -/
theorem hasSum_sin_of_isOddProfile (hs : 1 / 2 < s) {a : CircleSobolev s ℂ}
    (ha : IsOddProfile a) (x : ℝ) :
    HasSum (fun n : ℕ ↦ 2 * Complex.I * a.coeff n * Complex.sin ((n : ℂ) * x))
      (toContinuousMap (2 * Real.pi) hs a (x : AddCircle (2 * Real.pi))) := by
  have hZ := hasSum_toContinuousMap_apply (2 * Real.pi) hs a (x : AddCircle (2 * Real.pi))
  have hpair := hZ.nat_add_neg
  rw [ha.coeff_zero, smul_zero, add_zero] at hpair
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  refine hpair.congr_fun fun n ↦ ?_
  simp only [smul_eq_mul, ha n, AddCircle.fourier_coe_apply]
  have hexp₁ : 2 * ↑Real.pi * Complex.I * ↑(n : ℤ) * ↑x / ↑(2 * Real.pi) =
      ((n : ℂ) * x) * Complex.I := by
    push_cast
    field_simp [h2pi]
  have hexp₂ : 2 * ↑Real.pi * Complex.I * ↑(-(n : ℤ)) * ↑x / ↑(2 * Real.pi) =
      -((n : ℂ) * x) * Complex.I := by
    push_cast
    field_simp [h2pi]
  rw [hexp₁, hexp₂, Complex.sin]
  ring_nf
  simp only [I_sq]
  ring

/-- Real-sine form of `hasSum_sin_of_isOddProfile` on `AddCircle (2 * π)`. -/
theorem hasSum_real_sin_of_isOddProfile (hs : 1 / 2 < s) {a : CircleSobolev s ℂ}
    (ha : IsOddProfile a) (x : ℝ) :
    HasSum (fun n : ℕ ↦ 2 * Complex.I * a.coeff n * (Real.sin (n * x) : ℂ))
      (toContinuousMap (2 * Real.pi) hs a (x : AddCircle (2 * Real.pi))) := by
  refine (hasSum_sin_of_isOddProfile hs ha x).congr_fun fun n ↦ ?_
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_sin]

/-- For `s > 1 / 2` and an odd profile `a : CircleSobolev s ℂ`, the continuous representative on
`AddCircle (2 * π)` at `x : ℝ` equals `∑' n : ℕ, 2 * i * a.coeff n * Complex.sin (n x)`. -/
theorem toContinuousMap_two_pi_eq_tsum_sin_of_isOddProfile (hs : 1 / 2 < s)
    {a : CircleSobolev s ℂ} (ha : IsOddProfile a) (x : ℝ) :
    toContinuousMap (2 * Real.pi) hs a (x : AddCircle (2 * Real.pi)) =
      ∑' n : ℕ, 2 * Complex.I * a.coeff n * Complex.sin ((n : ℂ) * x) :=
  (hasSum_sin_of_isOddProfile hs ha x).tsum_eq.symm

/-- Real-sine `tsum` formula for the continuous representative of an odd profile on
`AddCircle (2 * π)`. -/
theorem toContinuousMap_two_pi_eq_tsum_real_sin_of_isOddProfile (hs : 1 / 2 < s)
    {a : CircleSobolev s ℂ} (ha : IsOddProfile a) (x : ℝ) :
    toContinuousMap (2 * Real.pi) hs a (x : AddCircle (2 * Real.pi)) =
      ∑' n : ℕ, 2 * Complex.I * a.coeff n * (Real.sin (n * x) : ℂ) :=
  (hasSum_real_sin_of_isOddProfile hs ha x).tsum_eq.symm

/-- The `n`-th sine mode `(e^{inx} - e^{-inx}) / (2i)` in `CircleSobolev s ℂ`. -/
def sinMode (n : ℕ) : CircleSobolev s ℂ :=
  single (n : ℤ) (1 / (2 * Complex.I)) - single (-(n : ℤ)) (1 / (2 * Complex.I))

/-- The `n`-th cosine mode `(e^{inx} + e^{-inx}) / 2` in `CircleSobolev s ℂ`. -/
def cosMode (n : ℕ) : CircleSobolev s ℂ :=
  single (n : ℤ) (1 / 2) + single (-(n : ℤ)) (1 / 2)

/-- Unfolding identity for `sinMode`. -/
theorem sinMode_def (n : ℕ) :
    sinMode (s := s) n =
      single (n : ℤ) (1 / (2 * Complex.I)) - single (-(n : ℤ)) (1 / (2 * Complex.I)) :=
  (rfl)

/-- Unfolding identity for `cosMode`. -/
theorem cosMode_def (n : ℕ) :
    cosMode (s := s) n = single (n : ℤ) (1 / 2) + single (-(n : ℤ)) (1 / 2) :=
  (rfl)

@[simp]
theorem sinMode_zero : sinMode (s := s) 0 = 0 := by
  simp [sinMode_def]

@[simp]
theorem cosMode_zero : cosMode (s := s) 0 = 1 := by
  rw [cosMode_def, one_def]
  simp only [Nat.cast_zero, neg_zero, ← map_add]
  norm_num

private lemma isRealProfile_single_add_single_neg (k : ℤ) (c : ℂ) :
    IsRealProfile (single (s := s) k c + single (-k) (starRingEnd ℂ c)) := by
  intro m
  simp only [coeff_add, coeff_single, Pi.add_apply, Pi.single_apply, map_add]
  have h1 : (if -m = k then c else 0) = starRingEnd ℂ (if m = -k then starRingEnd ℂ c else 0) := by
    by_cases hm : m = -k
    · subst hm; simp
    · have hm' : -m ≠ k := fun h ↦ hm (by omega)
      simp [hm, hm']
  have h2 : (if -m = -k then starRingEnd ℂ c else 0) =
      starRingEnd ℂ (if m = k then c else 0) := by
    by_cases hm : m = k
    · subst hm; simp
    · have hm' : -m ≠ -k := fun h ↦ hm (by omega)
      simp [hm, hm']
  rw [h1, h2, add_comm]

/-- Every `sinMode n` is a real profile in `CircleSobolev s ℂ`. -/
theorem isRealProfile_sinMode (n : ℕ) : IsRealProfile (sinMode (s := s) n) := by
  have hconj : starRingEnd ℂ (1 / (2 * Complex.I)) = -(1 / (2 * Complex.I)) := by
    simp [Complex.ext_iff]
  rw [sinMode_def, sub_eq_add_neg, ← map_neg, ← hconj]
  exact isRealProfile_single_add_single_neg (n : ℤ) (1 / (2 * Complex.I))

/-- Every `sinMode n` is an odd profile in `CircleSobolev s ℂ`. -/
theorem isOddProfile_sinMode (n : ℕ) : IsOddProfile (sinMode (s := s) n) := by
  rw [isOddProfile_iff_reflect, sinMode_def, map_sub, reflect_single, reflect_single, neg_neg,
    neg_sub]

/-- Every `cosMode n` is a real profile in `CircleSobolev s ℂ`. -/
theorem isRealProfile_cosMode (n : ℕ) : IsRealProfile (cosMode (s := s) n) := by
  have hconj : starRingEnd ℂ ((1 : ℂ) / 2) = 1 / 2 := by simp [Complex.ext_iff]
  rw [cosMode_def]
  nth_rw 2 [← hconj]
  exact isRealProfile_single_add_single_neg (n : ℤ) (1 / 2)

/-- Every `cosMode n` is an even profile in `CircleSobolev s ℂ`. -/
theorem isEvenProfile_cosMode (n : ℕ) : IsEvenProfile (cosMode (s := s) n) := by
  rw [isEvenProfile_iff_reflect, cosMode_def, map_add, reflect_single, reflect_single, neg_neg,
    add_comm]

/-- For `s > 1 / 2`, the continuous representative of `sinMode n` on `AddCircle (2 * π)` is
`x ↦ sin(n x)`. -/
@[simp]
theorem toContinuousMap_two_pi_sinMode (hs : 1 / 2 < s) (n : ℕ) (x : ℝ) :
    toContinuousMap (2 * Real.pi) hs (sinMode n) (x : AddCircle (2 * Real.pi)) =
      (Real.sin (n * x) : ℂ) := by
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  rw [sinMode_def, map_sub, toContinuousMap_single, toContinuousMap_single,
    sub_apply]
  simp only [smul_eq_mul, mul_apply, ContinuousMap.const_apply, AddCircle.fourier_coe_apply]
  have hexp₁ : 2 * ↑Real.pi * Complex.I * ↑(n : ℤ) * ↑x / ↑(2 * Real.pi) =
      ((n * x : ℝ) : ℂ) * Complex.I := by
    push_cast
    field_simp [h2pi]
  have hexp₂ : 2 * ↑Real.pi * Complex.I * ↑(-(n : ℤ)) * ↑x / ↑(2 * Real.pi) =
      -(((n * x : ℝ) : ℂ) * Complex.I) := by
    push_cast
    field_simp [h2pi]
  rw [hexp₁, hexp₂, Complex.ofReal_sin, Complex.sin, neg_mul]
  field_simp [I_ne_zero]
  linear_combination -(cexp (-(((n * x : ℝ) : ℂ) * Complex.I)) -
    cexp (((n * x : ℝ) : ℂ) * Complex.I)) * Complex.I_sq

/-- For `s > 1 / 2`, the continuous representative of `cosMode n` on `AddCircle (2 * π)` is
`x ↦ cos(n x)`. -/
@[simp]
theorem toContinuousMap_two_pi_cosMode (hs : 1 / 2 < s) (n : ℕ) (x : ℝ) :
    toContinuousMap (2 * Real.pi) hs (cosMode n) (x : AddCircle (2 * Real.pi)) =
      (Real.cos (n * x) : ℂ) := by
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  rw [cosMode_def, map_add, toContinuousMap_single, toContinuousMap_single,
    add_apply]
  simp only [smul_eq_mul, mul_apply, ContinuousMap.const_apply, AddCircle.fourier_coe_apply]
  have hexp₁ : 2 * ↑Real.pi * Complex.I * ↑(n : ℤ) * ↑x / ↑(2 * Real.pi) =
      ((n * x : ℝ) : ℂ) * Complex.I := by
    push_cast
    field_simp [h2pi]
  have hexp₂ : 2 * ↑Real.pi * Complex.I * ↑(-(n : ℤ)) * ↑x / ↑(2 * Real.pi) =
      (-((n * x : ℝ) : ℂ)) * Complex.I := by
    push_cast
    field_simp [h2pi]
  rw [hexp₁, hexp₂, Complex.ofReal_cos, Complex.cos]
  ring

/-- The periodic Hilbert transform annihilates the constant unit `1` in `CircleSobolev s ℂ`. -/
@[simp]
theorem hilbertTransform_one : hilbertTransform (1 : CircleSobolev s ℂ) = 0 := by
  rw [one_def, hilbertTransform_single]
  simp

/-- Action of `hilbertTransform` on cosine modes: `𝓗 (cos(n x)) = sin(n x)` for all `n : ℕ`
(including `n = 0`, where `𝓗 1 = 0`). -/
@[simp]
theorem hilbertTransform_cosMode (n : ℕ) :
    hilbertTransform (cosMode (s := s) n) = sinMode n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hpos : (0 : ℤ) < n := by omega
    have hneg : -(n : ℤ) < 0 := by omega
    rw [cosMode_def, sinMode_def, map_add, hilbertTransform_single, hilbertTransform_single,
      Int.sign_eq_one_of_pos hpos, Int.sign_eq_neg_one_of_neg hneg]
    have hc1 : (-Complex.I * ((1 : ℤ) : ℂ)) • ((1 : ℂ) / 2) = 1 / (2 * Complex.I) := by
      simp only [Int.cast_one, mul_one, smul_eq_mul]
      field_simp [I_ne_zero]
      simp [I_sq]
    have hc2 : (-Complex.I * ((-1 : ℤ) : ℂ)) • ((1 : ℂ) / 2) = -(1 / (2 * Complex.I)) := by
      simp only [Int.cast_neg, Int.cast_one, mul_neg, mul_one, neg_neg, smul_eq_mul]
      field_simp [I_ne_zero]
      simp [I_sq]
    rw [hc1, hc2, map_neg, sub_eq_add_neg]

/-- Action of `hilbertTransform` on positive sine modes (`n > 0`):
`𝓗 (sin(n x)) = -cos(n x)`. -/
theorem hilbertTransform_sinMode {n : ℕ} (hn : 0 < n) :
    hilbertTransform (sinMode (s := s) n) = -cosMode n := by
  have hpos : (0 : ℤ) < n := Int.natCast_pos.2 hn
  have hneg : -(n : ℤ) < 0 := neg_lt_zero.2 hpos
  rw [sinMode_def, cosMode_def, map_sub, hilbertTransform_single, hilbertTransform_single,
    Int.sign_eq_one_of_pos hpos, Int.sign_eq_neg_one_of_neg hneg]
  have hs1 : (-Complex.I * ((1 : ℤ) : ℂ)) • (1 / (2 * Complex.I)) = -((1 : ℂ) / 2) := by
    simp only [Int.cast_one, mul_one, smul_eq_mul]
    field_simp [I_ne_zero]
  have hs2 : (-Complex.I * ((-1 : ℤ) : ℂ)) • (1 / (2 * Complex.I)) = (1 : ℂ) / 2 := by
    simp only [Int.cast_neg, Int.cast_one, mul_neg, mul_one, neg_neg, smul_eq_mul]
    field_simp [I_ne_zero]
  rw [hs1, hs2, map_neg, neg_add, sub_eq_add_neg]

/-- Action of `fracLaplacian (2 * π)` on sine modes: `Λ_{2π}^α (sin(n x)) = n^α sin(n x)` for all
`n : ℕ`. -/
@[simp]
theorem fracLaplacian_two_pi_sinMode {α : ℝ} (hα : 0 < α) (h : s + α ≤ t) (n : ℕ) :
    fracLaplacian (2 * Real.pi) hα h (sinMode n) = (((n : ℝ) ^ α : ℝ) : ℂ) • sinMode n := by
  rw [sinMode_def, sinMode_def, map_sub, fracLaplacian_single, fracLaplacian_single,
    smul_sub, ← map_smul, ← map_smul]
  simp only [Int.cast_neg, Int.cast_natCast, abs_neg,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), mul_div_cancel_left₀ _ Real.two_pi_pos.ne']

/-- Action of `fracLaplacian (2 * π)` on cosine modes: `Λ_{2π}^α (cos(n x)) = n^α cos(n x)` for
all `n : ℕ` (at `n = 0`, both sides vanish since `0 ^ α = 0` for `0 < α`). -/
@[simp]
theorem fracLaplacian_two_pi_cosMode {α : ℝ} (hα : 0 < α) (h : s + α ≤ t) (n : ℕ) :
    fracLaplacian (2 * Real.pi) hα h (cosMode n) = (((n : ℝ) ^ α : ℝ) : ℂ) • cosMode n := by
  rw [cosMode_def, cosMode_def, map_add, fracLaplacian_single, fracLaplacian_single,
    smul_add, ← map_smul, ← map_smul]
  simp only [Int.cast_neg, Int.cast_natCast, abs_neg,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), mul_div_cancel_left₀ _ Real.two_pi_pos.ne']

end TwoPiModes

end TauCeti.CircleSobolev
