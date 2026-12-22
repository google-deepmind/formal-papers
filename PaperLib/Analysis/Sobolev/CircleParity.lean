module

public import TauCeti.Analysis.Sobolev.Circle.Nemytskii
public import TauCeti.Analysis.Sobolev.Circle.OfContinuousMap

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Fourier.AddCircle

/-!
# Real, Even, and Odd Periodic Sobolev Spaces on the Circle

Fourier-coefficient reality (`IsReal`), evenness (`IsEven`), and oddness (`IsOdd`) on periodic
Sobolev spaces `TauCeti.CircleSobolev s E`, their continuous-representative characterizations on
`AddCircle T` for `s > 1 / 2`, preservation under differentiation, convolution, Banach-algebra
multiplication, and holomorphic cosine/sine Nemytskii composition, together with the closed real
Hilbert/Banach subspaces `AddCircle.realOddSobolev s` and `AddCircle.realEvenSobolev s` and their
continuous `ℝ`-linear projections.

## Main declarations

* `TauCeti.CircleSobolev.IsReal`, `TauCeti.CircleSobolev.IsEven`, `TauCeti.CircleSobolev.IsOdd`:
  reality predicate on `TauCeti.CircleSobolev s ℂ` and universe-polymorphic parity predicates on
  `TauCeti.CircleSobolev s E`, with `_def`, `@[simp, grind =] *_iff`, algebraic and inclusion
  closure, and coefficient real/imaginary vanishing properties.
* `TauCeti.CircleSobolev.isReal_iff_forall_toContinuousMap_im_eq_zero`,
  `TauCeti.CircleSobolev.isEven_iff_forall_toContinuousMap_neg`,
  `TauCeti.CircleSobolev.isOdd_iff_forall_toContinuousMap_neg`: characterizations via continuous
  representatives on `AddCircle T` for `s > 1 / 2`.
* `TauCeti.CircleSobolev.IsReal.derivative`, `TauCeti.CircleSobolev.IsOdd.derivative`,
  `TauCeti.CircleSobolev.IsEven.derivative`, `TauCeti.CircleSobolev.IsReal.convolution`,
  `TauCeti.CircleSobolev.IsEven.convolution`, `TauCeti.CircleSobolev.IsOdd.convolution_isOdd`,
  `TauCeti.CircleSobolev.IsReal.mul`, `TauCeti.CircleSobolev.IsEven.mul`,
  `TauCeti.CircleSobolev.IsOdd.mul_isOdd`, `TauCeti.CircleSobolev.IsReal.nemytskii_cos`,
  `TauCeti.CircleSobolev.IsOdd.nemytskii_cos`, `TauCeti.CircleSobolev.IsEven.nemytskii_cos`:
  preservation under differentiation on `AddCircle T`, discrete convolution, algebra
  multiplication, and cosine/sine Nemytskii maps for `s > 1 / 2`.
* `AddCircle.realOddSobolev`, `AddCircle.realEvenSobolev`,
  `AddCircle.isClosed_realOddSobolev`, `AddCircle.isClosed_realEvenSobolev`,
  `AddCircle.projRealEvenSobolev`, `AddCircle.projRealOddSobolev`,
  `AddCircle.realOddSobolev_inf_realEvenSobolev_eq_bot`,
  `AddCircle.coe_projRealEvenSobolev_add_projRealOddSobolev`: closed real odd and even Sobolev
  subspaces of `TauCeti.CircleSobolev s ℂ`, completeness instances, continuous `ℝ`-linear
  projections, and direct-sum parity decomposition of real-valued Sobolev loops.

## References

* Sultan Aitzhan, Benjamin F. Akers, David M. Ambrose, *Coherent Structures in Flame Fronts*,
  arXiv:2507.20918 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Topology
open scoped Real

namespace TauCeti.CircleSobolev

local instance instFactTwoPiPosCircleParity : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### 1. Reality and Parity Predicates on Periodic Sobolev Spaces -/

section Predicates

variable {s t : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A periodic Sobolev loop `a : CircleSobolev s ℂ` is real-valued if its Fourier coefficients
satisfy `a.coeff (-n) = star (a.coeff n)` for every `n : ℤ`. -/
@[expose] def IsReal (a : CircleSobolev s ℂ) : Prop :=
  ∀ n : ℤ, a.coeff (-n) = star (a.coeff n)

/-- Definitional equality for `TauCeti.CircleSobolev.IsReal`. -/
theorem isReal_def (a : CircleSobolev s ℂ) :
    a.IsReal = ∀ n : ℤ, a.coeff (-n) = star (a.coeff n) := rfl

/-- Fourier-coefficient characterization of `TauCeti.CircleSobolev.IsReal`. -/
@[simp, grind =]
theorem isReal_iff (a : CircleSobolev s ℂ) :
    a.IsReal ↔ ∀ n : ℤ, a.coeff (-n) = star (a.coeff n) := Iff.rfl

/-- A vector-valued periodic Sobolev loop `a : CircleSobolev s E` is even if its Fourier
coefficients satisfy `a.coeff (-n) = a.coeff n` for every `n : ℤ`. -/
@[expose] def IsEven (a : CircleSobolev s E) : Prop :=
  ∀ n : ℤ, a.coeff (-n) = a.coeff n

/-- Definitional equality for `TauCeti.CircleSobolev.IsEven`. -/
theorem isEven_def (a : CircleSobolev s E) :
    a.IsEven = ∀ n : ℤ, a.coeff (-n) = a.coeff n := rfl

/-- Fourier-coefficient characterization of `TauCeti.CircleSobolev.IsEven`. -/
@[simp, grind =]
theorem isEven_iff (a : CircleSobolev s E) :
    a.IsEven ↔ ∀ n : ℤ, a.coeff (-n) = a.coeff n := Iff.rfl

/-- A periodic Sobolev loop is even if and only if it is fixed by `CircleSobolev.reflect`. -/
theorem isEven_iff_reflect_eq (a : CircleSobolev s E) :
    a.IsEven ↔ reflect a = a := by
  simp [CircleSobolev.ext_iff, funext_iff]

/-- A vector-valued periodic Sobolev loop `a : CircleSobolev s E` is odd if its Fourier
coefficients satisfy `a.coeff (-n) = -a.coeff n` for every `n : ℤ`. -/
@[expose] def IsOdd (a : CircleSobolev s E) : Prop :=
  ∀ n : ℤ, a.coeff (-n) = -a.coeff n

/-- Definitional equality for `TauCeti.CircleSobolev.IsOdd`. -/
theorem isOdd_def (a : CircleSobolev s E) :
    a.IsOdd = ∀ n : ℤ, a.coeff (-n) = -a.coeff n := rfl

/-- Fourier-coefficient characterization of `TauCeti.CircleSobolev.IsOdd`. -/
@[simp, grind =]
theorem isOdd_iff (a : CircleSobolev s E) :
    a.IsOdd ↔ ∀ n : ℤ, a.coeff (-n) = -a.coeff n := Iff.rfl

/-- A periodic Sobolev loop is odd if and only if `CircleSobolev.reflect` negates it. -/
theorem isOdd_iff_reflect_eq_neg (a : CircleSobolev s E) :
    a.IsOdd ↔ reflect a = -a := by
  simp [CircleSobolev.ext_iff, funext_iff]

/-- The zero periodic Sobolev loop is real-valued. -/
theorem isReal_zero : (0 : CircleSobolev s ℂ).IsReal := by simp

/-- The sum of two real-valued periodic Sobolev loops is real-valued. -/
theorem IsReal.add {a b : CircleSobolev s ℂ} (ha : a.IsReal) (hb : b.IsReal) :
    (a + b).IsReal := fun n ↦ by simp [ha n, hb n]

/-- The negation of a real-valued periodic Sobolev loop is real-valued. -/
theorem IsReal.neg {a : CircleSobolev s ℂ} (ha : a.IsReal) : (-a).IsReal :=
  fun n ↦ by simp [ha n]

/-- The difference of two real-valued periodic Sobolev loops is real-valued. -/
theorem IsReal.sub {a b : CircleSobolev s ℂ} (ha : a.IsReal) (hb : b.IsReal) :
    (a - b).IsReal := fun n ↦ by simp [ha n, hb n]

/-- Real scalar multiplication preserves real-valued periodic Sobolev loops. -/
theorem IsReal.real_smul {a : CircleSobolev s ℂ} (r : ℝ) (ha : a.IsReal) :
    (r • a).IsReal := fun n ↦ by simp [ha n, Complex.real_smul]

/-- Circle reflection preserves real-valued periodic Sobolev loops. -/
theorem IsReal.reflect {a : CircleSobolev s ℂ} (ha : a.IsReal) :
    (CircleSobolev.reflect a).IsReal := fun n ↦ by
  simpa [coeff_reflect] using ha (-n)

/-- Sobolev inclusion `H^s ↪ H^t` (`t ≤ s`) preserves real-valuedness. -/
theorem IsReal.inclusion (h : t ≤ s) {a : CircleSobolev s ℂ} (ha : a.IsReal) :
    (CircleSobolev.inclusion h a).IsReal := fun n ↦ by simp [ha n]

/-- The zeroth Fourier coefficient of a real-valued periodic Sobolev loop has zero imaginary
part. -/
theorem coeff_zero_im_eq_zero_of_isReal {a : CircleSobolev s ℂ} (ha : a.IsReal) :
    (a.coeff 0).im = 0 := by
  have h0 := ha 0
  rw [neg_zero, Complex.star_def, eq_comm] at h0
  exact Complex.conj_eq_iff_im.mp h0

/-- The zero periodic Sobolev loop is even. -/
theorem isEven_zero : (0 : CircleSobolev s E).IsEven := by simp

/-- The sum of two even periodic Sobolev loops is even. -/
theorem IsEven.add {a b : CircleSobolev s E} (ha : a.IsEven) (hb : b.IsEven) :
    (a + b).IsEven := fun n ↦ by simp [ha n, hb n]

/-- The negation of an even periodic Sobolev loop is even. -/
theorem IsEven.neg {a : CircleSobolev s E} (ha : a.IsEven) : (-a).IsEven :=
  fun n ↦ by simp [ha n]

/-- The difference of two even periodic Sobolev loops is even. -/
theorem IsEven.sub {a b : CircleSobolev s E} (ha : a.IsEven) (hb : b.IsEven) :
    (a - b).IsEven := fun n ↦ by simp [ha n, hb n]

/-- Complex scalar multiplication preserves even periodic Sobolev loops. -/
theorem IsEven.smul {a : CircleSobolev s E} (c : ℂ) (ha : a.IsEven) : (c • a).IsEven :=
  fun n ↦ by simp [ha n]

/-- Real scalar multiplication preserves even periodic Sobolev loops. -/
theorem IsEven.real_smul {a : CircleSobolev s E} (r : ℝ) (ha : a.IsEven) :
    (r • a).IsEven := fun n ↦ by simp [ha n]

/-- Circle reflection preserves even periodic Sobolev loops. -/
theorem IsEven.reflect {a : CircleSobolev s E} (ha : a.IsEven) :
    (CircleSobolev.reflect a).IsEven := fun n ↦ by
  simpa [coeff_reflect] using ha (-n)

/-- Sobolev inclusion `H^s ↪ H^t` (`t ≤ s`) preserves evenness. -/
theorem IsEven.inclusion (h : t ≤ s) {a : CircleSobolev s E} (ha : a.IsEven) :
    (CircleSobolev.inclusion h a).IsEven := fun n ↦ by simp [ha n]

/-- The zero periodic Sobolev loop is odd. -/
theorem isOdd_zero : (0 : CircleSobolev s E).IsOdd := by simp

/-- The sum of two odd periodic Sobolev loops is odd. -/
theorem IsOdd.add {a b : CircleSobolev s E} (ha : a.IsOdd) (hb : b.IsOdd) :
    (a + b).IsOdd := fun n ↦ by
  simp only [coeff_add, Pi.add_apply, ha n, hb n, neg_add_rev, add_comm]

/-- The negation of an odd periodic Sobolev loop is odd. -/
theorem IsOdd.neg {a : CircleSobolev s E} (ha : a.IsOdd) : (-a).IsOdd :=
  fun n ↦ by simp [ha n]

/-- The difference of two odd periodic Sobolev loops is odd. -/
theorem IsOdd.sub {a b : CircleSobolev s E} (ha : a.IsOdd) (hb : b.IsOdd) :
    (a - b).IsOdd := fun n ↦ by
  simp only [coeff_sub, Pi.sub_apply, ha n, hb n, neg_sub]
  abel

/-- Complex scalar multiplication preserves odd periodic Sobolev loops. -/
theorem IsOdd.smul {a : CircleSobolev s E} (c : ℂ) (ha : a.IsOdd) : (c • a).IsOdd :=
  fun n ↦ by simp [ha n]

/-- Real scalar multiplication preserves odd periodic Sobolev loops. -/
theorem IsOdd.real_smul {a : CircleSobolev s E} (r : ℝ) (ha : a.IsOdd) :
    (r • a).IsOdd := fun n ↦ by simp [ha n]

/-- Circle reflection preserves odd periodic Sobolev loops. -/
theorem IsOdd.reflect {a : CircleSobolev s E} (ha : a.IsOdd) :
    (CircleSobolev.reflect a).IsOdd := fun n ↦ by
  simpa [coeff_reflect] using ha (-n)

/-- Sobolev inclusion `H^s ↪ H^t` (`t ≤ s`) preserves oddness. -/
theorem IsOdd.inclusion (h : t ≤ s) {a : CircleSobolev s E} (ha : a.IsOdd) :
    (CircleSobolev.inclusion h a).IsOdd := fun n ↦ by simp [ha n]

/-- The zeroth Fourier coefficient of an odd periodic Sobolev loop vanishes. -/
theorem coeff_zero_eq_zero_of_isOdd {a : CircleSobolev s E} (ha : a.IsOdd) :
    a.coeff 0 = 0 := by
  have h0 := ha 0
  rw [neg_zero] at h0
  have htwo : (2 : ℂ) • a.coeff 0 = 0 := by
    rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]
    nth_rw 1 [h0]
    exact neg_add_cancel (a.coeff 0)
  exact (smul_eq_zero.mp htwo).resolve_left two_ne_zero

/-- Any periodic Sobolev loop that is simultaneously even and odd vanishes identically. -/
theorem eq_zero_of_isEven_of_isOdd {a : CircleSobolev s E} (he : a.IsEven) (ho : a.IsOdd) :
    a = 0 := by
  ext n
  have htwo : (2 : ℂ) • a.coeff n = 0 := by
    rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]
    calc a.coeff n + a.coeff n
      _ = a.coeff (-n) + a.coeff n := by rw [he n]
      _ = -a.coeff n + a.coeff n := by rw [ho n]
      _ = 0 := neg_add_cancel (a.coeff n)
  simpa using (smul_eq_zero.mp htwo).resolve_left two_ne_zero

/-- Every Fourier coefficient of a real-valued even periodic Sobolev loop has zero imaginary
part. -/
theorem IsReal.coeff_im_eq_zero_of_isEven {a : CircleSobolev s ℂ} (hr : a.IsReal) (he : a.IsEven)
    (n : ℤ) : (a.coeff n).im = 0 := by
  have him := congrArg Complex.im ((hr n).symm.trans (he n))
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

/-- Every Fourier coefficient of a real-valued odd periodic Sobolev loop has zero real part. -/
theorem IsReal.coeff_re_eq_zero_of_isOdd {a : CircleSobolev s ℂ} (hr : a.IsReal) (ho : a.IsOdd)
    (n : ℤ) : (a.coeff n).re = 0 := by
  have hre := congrArg Complex.re ((hr n).symm.trans (ho n))
  simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at hre
  linarith

end Predicates

/-! ### 2. Characterizations via Continuous Representatives on `AddCircle T` -/

section ContinuousRepresentatives

variable {s : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- On `AddCircle T` (`0 < T`), a periodic Sobolev loop of order `s > 1 / 2` is real-valued if and
only if its continuous representative takes real values everywhere on `AddCircle T`. -/
theorem isReal_iff_forall_toContinuousMap_im_eq_zero (T : ℝ) [Fact (0 < T)] (hs : 1 / 2 < s)
    (a : CircleSobolev s ℂ) :
    a.IsReal ↔ ∀ x : AddCircle T, (toContinuousMap T hs a x).im = 0 := by
  constructor
  · intro ha x
    have hconj : starRingEnd ℂ (toContinuousMap T hs a x) = toContinuousMap T hs a x := by
      rw [toContinuousMap_apply]
      simp only [smul_eq_mul]
      rw [Complex.conj_tsum]
      conv_rhs => rw [← (Equiv.neg ℤ).tsum_eq]
      exact tsum_congr fun n ↦ by simp [ha n]
    exact Complex.conj_eq_iff_im.mp hconj
  · intro h n
    have hconj : ∀ x : AddCircle T,
        starRingEnd ℂ (toContinuousMap T hs a x) = toContinuousMap T hs a x :=
      fun x ↦ Complex.conj_eq_iff_im.mpr (h x)
    rw [← fourierCoeff_toContinuousMap T hs a (-n),
      ← fourierCoeff_toContinuousMap T hs a n,
      AddCircle.fourierCoeff, AddCircle.fourierCoeff]
    simp only [Complex.star_def, smul_eq_mul]
    rw [← integral_conj]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [map_mul, ← AddCircle.fourier_neg, neg_neg, hconj x]

/-- On `AddCircle T` (`0 < T`), a vector-valued periodic Sobolev loop of order `s > 1 / 2` is even
if and only if its continuous representative is an even function on `AddCircle T`. -/
theorem isEven_iff_forall_toContinuousMap_neg (T : ℝ) [Fact (0 < T)] (hs : 1 / 2 < s)
    (a : CircleSobolev s E) :
    a.IsEven ↔ ∀ x : AddCircle T, toContinuousMap T hs a (-x) = toContinuousMap T hs a x := by
  constructor
  · intro ha x
    rw [toContinuousMap_apply, toContinuousMap_apply]
    conv_rhs => rw [← (Equiv.neg ℤ).tsum_eq]
    exact tsum_congr fun n ↦ by simp [ha n]
  · intro h n
    rw [← fourierCoeff_toContinuousMap T hs a (-n),
      ← fourierCoeff_toContinuousMap T hs a n,
      ← TauCeti.fourierCoeff_comp_neg (toContinuousMap T hs a) n]
    simp only [h]

/-- On `AddCircle T` (`0 < T`), a vector-valued periodic Sobolev loop of order `s > 1 / 2` is odd
if and only if its continuous representative is an odd function on `AddCircle T`. -/
theorem isOdd_iff_forall_toContinuousMap_neg (T : ℝ) [Fact (0 < T)] (hs : 1 / 2 < s)
    (a : CircleSobolev s E) :
    a.IsOdd ↔ ∀ x : AddCircle T, toContinuousMap T hs a (-x) = -toContinuousMap T hs a x := by
  constructor
  · intro ha x
    rw [toContinuousMap_apply, toContinuousMap_apply, ← tsum_neg]
    conv_rhs => rw [← (Equiv.neg ℤ).tsum_eq]
    exact tsum_congr fun n ↦ by simp [ha n]
  · intro h n
    rw [← fourierCoeff_toContinuousMap T hs a (-n),
      ← fourierCoeff_toContinuousMap T hs a n,
      ← TauCeti.fourierCoeff_comp_neg (toContinuousMap T hs a) n,
      AddCircle.fourierCoeff, AddCircle.fourierCoeff]
    simp only [h, smul_neg, integral_neg]

end ContinuousRepresentatives

/-! ### 3. Preservation under Differentiation, Convolution, Multiplication, and Nemytskii Maps -/

section Preservation

variable {s t : ℝ} {E E' F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Differentiation on `AddCircle T` (`0 < T`) preserves real-valued periodic Sobolev loops. -/
theorem IsReal.derivative (T : ℝ) [Fact (0 < T)] (h : s + 1 ≤ t) {a : CircleSobolev t ℂ}
    (ha : a.IsReal) : (CircleSobolev.derivative T h a).IsReal := by
  intro n
  simp only [coeff_derivative, smul_eq_mul, ha n, map_mul, map_div₀, Complex.star_def,
    Complex.conj_I, Complex.conj_ofNat, Complex.conj_ofReal, map_intCast, Int.cast_neg]
  ring

/-- Differentiation on `AddCircle T` (`0 < T`) maps odd periodic Sobolev loops to even periodic
Sobolev loops. -/
theorem IsOdd.derivative (T : ℝ) [Fact (0 < T)] (h : s + 1 ≤ t) {a : CircleSobolev t E}
    (ha : a.IsOdd) : (CircleSobolev.derivative T h a).IsEven := fun n ↦ by
  have hc : (2 * (Real.pi : ℂ) * I * (-n : ℤ) / T : ℂ) =
      -(2 * (Real.pi : ℂ) * I * n / T : ℂ) := by push_cast; ring
  rw [coeff_derivative, coeff_derivative, ha n, hc, neg_smul_neg]

/-- Differentiation on `AddCircle T` (`0 < T`) maps even periodic Sobolev loops to odd periodic
Sobolev loops. -/
theorem IsEven.derivative (T : ℝ) [Fact (0 < T)] (h : s + 1 ≤ t) {a : CircleSobolev t E}
    (ha : a.IsEven) : (CircleSobolev.derivative T h a).IsOdd := fun n ↦ by
  have hc : (2 * (Real.pi : ℂ) * I * (-n : ℤ) / T : ℂ) =
      -(2 * (Real.pi : ℂ) * I * n / T : ℂ) := by push_cast; ring
  rw [coeff_derivative, coeff_derivative, ha n, hc, neg_smul]

/-- Convolution product on `CircleSobolev s ℂ` (`s > 1 / 2`) preserves real-valuedness. -/
theorem IsReal.convolution (hs : 1 / 2 < s) {a b : CircleSobolev s ℂ}
    (ha : a.IsReal) (hb : b.IsReal) :
    (CircleSobolev.convolution hs (.mul ℂ ℂ) a b).IsReal := by
  rw [isReal_iff_forall_toContinuousMap_im_eq_zero (2 * Real.pi) hs] at ha hb ⊢
  intro x
  rw [toContinuousMap_convolution_apply]
  simp only [ContinuousLinearMap.mul_apply', Complex.mul_im, ha x, hb x, mul_zero, zero_mul,
    add_zero]

section BilinearConvolution

variable [CompleteSpace F]

private lemma coeff_convolution_neg (hs : 1 / 2 < s) (L : E →L[ℂ] E' →L[ℂ] F)
    (a : CircleSobolev s E) (b : CircleSobolev s E') (n : ℤ) :
    (CircleSobolev.convolution hs L a b).coeff (-n) =
      ∑' m, L (a.coeff (-(n - m))) (b.coeff (-m)) := by
  rw [coeff_convolution_apply, ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun m ↦ ?_
  rw [Equiv.neg_apply]
  have h1 : -n - -m = -(n - m) := by ring
  rw [h1]

/-- Bilinear convolution on `H^s` (`s > 1 / 2`) maps pairs of even loops to an even loop. -/
theorem IsEven.convolution (hs : 1 / 2 < s) {L : E →L[ℂ] E' →L[ℂ] F}
    {a : CircleSobolev s E} {b : CircleSobolev s E'} (ha : a.IsEven) (hb : b.IsEven) :
    (CircleSobolev.convolution hs L a b).IsEven := fun n ↦ by
  rw [coeff_convolution_neg, coeff_convolution_apply]
  exact tsum_congr fun m ↦ by rw [ha (n - m), hb m]

/-- Bilinear convolution on `H^s` (`s > 1 / 2`) maps pairs of odd loops to an even loop. -/
theorem IsOdd.convolution_isOdd (hs : 1 / 2 < s) {L : E →L[ℂ] E' →L[ℂ] F}
    {a : CircleSobolev s E} {b : CircleSobolev s E'} (ha : a.IsOdd) (hb : b.IsOdd) :
    (CircleSobolev.convolution hs L a b).IsEven := fun n ↦ by
  rw [coeff_convolution_neg, coeff_convolution_apply]
  exact tsum_congr fun m ↦ by simp only [ha (n - m), hb m, map_neg, neg_apply, neg_neg]

/-- Bilinear convolution on `H^s` (`s > 1 / 2`) of an even loop and an odd loop is odd. -/
theorem IsEven.convolution_isOdd (hs : 1 / 2 < s) {L : E →L[ℂ] E' →L[ℂ] F}
    {a : CircleSobolev s E} {b : CircleSobolev s E'} (ha : a.IsEven) (hb : b.IsOdd) :
    (CircleSobolev.convolution hs L a b).IsOdd := fun n ↦ by
  rw [coeff_convolution_neg, coeff_convolution_apply, ← tsum_neg]
  exact tsum_congr fun m ↦ by simp only [ha (n - m), hb m, map_neg]

/-- Bilinear convolution on `H^s` (`s > 1 / 2`) of an odd loop and an even loop is odd. -/
theorem IsOdd.convolution_isEven (hs : 1 / 2 < s) {L : E →L[ℂ] E' →L[ℂ] F}
    {a : CircleSobolev s E} {b : CircleSobolev s E'} (ha : a.IsOdd) (hb : b.IsEven) :
    (CircleSobolev.convolution hs L a b).IsOdd := fun n ↦ by
  rw [coeff_convolution_neg, coeff_convolution_apply, ← tsum_neg]
  exact tsum_congr fun m ↦ by simp only [ha (n - m), hb m, map_neg, neg_apply]

end BilinearConvolution

section AlgebraMul

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- The product of two real-valued periodic Sobolev loops (`s > 1 / 2`) is real-valued. -/
theorem IsReal.mul {a b : CircleSobolev s ℂ} (ha : a.IsReal) (hb : b.IsReal)
    [hs : Fact (1 / 2 < s)] : (a * b).IsReal := by
  rw [mul_def]
  exact ha.convolution hs.out hb

/-- The product of two even periodic Sobolev loops (`s > 1 / 2`) in a Banach algebra is even. -/
theorem IsEven.mul {a b : CircleSobolev s A} (ha : a.IsEven) (hb : b.IsEven)
    [hs : Fact (1 / 2 < s)] : (a * b).IsEven := by
  rw [mul_def]
  exact ha.convolution hs.out hb

/-- The product of two odd periodic Sobolev loops (`s > 1 / 2`) in a Banach algebra is even. -/
theorem IsOdd.mul_isOdd {a b : CircleSobolev s A} (ha : a.IsOdd) (hb : b.IsOdd)
    [hs : Fact (1 / 2 < s)] : (a * b).IsEven := by
  rw [mul_def]
  exact ha.convolution_isOdd hs.out hb

/-- The product of an even loop and an odd loop (`s > 1 / 2`) in a Banach algebra is odd. -/
theorem IsEven.mul_isOdd {a b : CircleSobolev s A} (ha : a.IsEven) (hb : b.IsOdd)
    [hs : Fact (1 / 2 < s)] : (a * b).IsOdd := by
  rw [mul_def]
  exact ha.convolution_isOdd hs.out hb

/-- The product of an odd loop and an even loop (`s > 1 / 2`) in a Banach algebra is odd. -/
theorem IsOdd.mul_isEven {a b : CircleSobolev s A} (ha : a.IsOdd) (hb : b.IsEven)
    [hs : Fact (1 / 2 < s)] : (a * b).IsOdd := by
  rw [mul_def]
  exact ha.convolution_isEven hs.out hb

end AlgebraMul

section Nemytskii

/-- Composition with `Complex.cos` preserves real-valuedness on `H^s` (`s > 1 / 2`). -/
theorem IsReal.nemytskii_cos {a : CircleSobolev s ℂ} (ha : a.IsReal)
    [hs : Fact (1 / 2 < s)] : (CircleSobolev.nemytskii Complex.cos a).IsReal := by
  rw [isReal_iff_forall_toContinuousMap_im_eq_zero (2 * Real.pi) hs.out] at ha ⊢
  intro x
  rw [toContinuousMap_nemytskii (2 * Real.pi) isOpen_univ
    Complex.differentiable_cos.differentiableOn (fun _ ↦ Set.mem_univ _)]
  have hreal : toContinuousMap (2 * Real.pi) hs.out a x =
      ((toContinuousMap (2 * Real.pi) hs.out a x).re : ℂ) := Complex.ext rfl (ha x)
  rw [hreal, ← Complex.ofReal_cos, Complex.ofReal_im]

/-- Composition with `Complex.cos` maps odd periodic Sobolev loops to even loops (`s > 1 / 2`). -/
theorem IsOdd.nemytskii_cos {a : CircleSobolev s ℂ} (ha : a.IsOdd)
    [hs : Fact (1 / 2 < s)] : (CircleSobolev.nemytskii Complex.cos a).IsEven := by
  rw [isOdd_iff_forall_toContinuousMap_neg (2 * Real.pi) hs.out] at ha
  rw [isEven_iff_forall_toContinuousMap_neg (2 * Real.pi) hs.out]
  intro x
  rw [toContinuousMap_nemytskii (2 * Real.pi) isOpen_univ
    Complex.differentiable_cos.differentiableOn (fun _ ↦ Set.mem_univ _),
    toContinuousMap_nemytskii (2 * Real.pi) isOpen_univ
    Complex.differentiable_cos.differentiableOn (fun _ ↦ Set.mem_univ _),
    ha x, Complex.cos_neg]

/-- Composition with `Complex.cos` preserves even periodic Sobolev loops (`s > 1 / 2`). -/
theorem IsEven.nemytskii_cos {a : CircleSobolev s ℂ} (ha : a.IsEven)
    [hs : Fact (1 / 2 < s)] : (CircleSobolev.nemytskii Complex.cos a).IsEven := by
  rw [isEven_iff_forall_toContinuousMap_neg (2 * Real.pi) hs.out] at ha ⊢
  intro x
  rw [toContinuousMap_nemytskii (2 * Real.pi) isOpen_univ
    Complex.differentiable_cos.differentiableOn (fun _ ↦ Set.mem_univ _),
    toContinuousMap_nemytskii (2 * Real.pi) isOpen_univ
    Complex.differentiable_cos.differentiableOn (fun _ ↦ Set.mem_univ _),
    ha x]

/-- Composition with `Complex.sin` preserves real-valuedness on `H^s` (`s > 1 / 2`). -/
theorem IsReal.nemytskii_sin {a : CircleSobolev s ℂ} (ha : a.IsReal)
    [hs : Fact (1 / 2 < s)] : (CircleSobolev.nemytskii Complex.sin a).IsReal := by
  rw [isReal_iff_forall_toContinuousMap_im_eq_zero (2 * Real.pi) hs.out] at ha ⊢
  intro x
  rw [toContinuousMap_nemytskii (2 * Real.pi) isOpen_univ
    Complex.differentiable_sin.differentiableOn (fun _ ↦ Set.mem_univ _)]
  have hreal : toContinuousMap (2 * Real.pi) hs.out a x =
      ((toContinuousMap (2 * Real.pi) hs.out a x).re : ℂ) := Complex.ext rfl (ha x)
  rw [hreal, ← Complex.ofReal_sin, Complex.ofReal_im]

/-- Composition with `Complex.sin` preserves odd periodic Sobolev loops (`s > 1 / 2`). -/
theorem IsOdd.nemytskii_sin {a : CircleSobolev s ℂ} (ha : a.IsOdd)
    [hs : Fact (1 / 2 < s)] : (CircleSobolev.nemytskii Complex.sin a).IsOdd := by
  rw [isOdd_iff_forall_toContinuousMap_neg (2 * Real.pi) hs.out] at ha ⊢
  intro x
  rw [toContinuousMap_nemytskii (2 * Real.pi) isOpen_univ
    Complex.differentiable_sin.differentiableOn (fun _ ↦ Set.mem_univ _),
    toContinuousMap_nemytskii (2 * Real.pi) isOpen_univ
    Complex.differentiable_sin.differentiableOn (fun _ ↦ Set.mem_univ _),
    ha x, Complex.sin_neg]

end Nemytskii

end Preservation

end TauCeti.CircleSobolev

namespace AddCircle

open TauCeti

/-! ### 4. Closed Real Odd and Even Sobolev Subspaces and Projections -/

section SubspacesAndProjections

/-- The `ℝ`-submodule of real-valued odd periodic Sobolev loops of order `s`. -/
@[expose] def realOddSobolev (s : ℝ) : Submodule ℝ (CircleSobolev s ℂ) where
  carrier := {a | a.IsReal ∧ a.IsOdd}
  zero_mem' := ⟨CircleSobolev.isReal_zero, CircleSobolev.isOdd_zero⟩
  add_mem' ha hb := ⟨ha.1.add hb.1, ha.2.add hb.2⟩
  smul_mem' r _ ha := ⟨ha.1.real_smul r, ha.2.real_smul r⟩

/-- Carrier-set equality for `AddCircle.realOddSobolev`. -/
theorem realOddSobolev_def (s : ℝ) :
    (realOddSobolev s : Set (CircleSobolev s ℂ)) = {a | a.IsReal ∧ a.IsOdd} := rfl

/-- Membership characterization for `AddCircle.realOddSobolev`. -/
@[simp, grind =]
theorem mem_realOddSobolev_iff {s : ℝ} {a : CircleSobolev s ℂ} :
    a ∈ realOddSobolev s ↔ a.IsReal ∧ a.IsOdd := Iff.rfl

private lemma continuous_coeff (s : ℝ) (k : ℤ) :
    Continuous fun a : CircleSobolev s ℂ ↦ a.coeff k :=
  (CircleSobolev.coeffCLM (s := s) (E := ℂ) k).continuous.congr fun a ↦
    CircleSobolev.coeffCLM_apply k a

private lemma isClosed_isReal (s : ℝ) : IsClosed {a : CircleSobolev s ℂ | a.IsReal} := by
  have heq : {a : CircleSobolev s ℂ | a.IsReal} =
      ⋂ n : ℤ, {a : CircleSobolev s ℂ | a.coeff (-n) = star (a.coeff n)} := by
    ext a; simp
  rw [heq]
  exact isClosed_iInter fun n ↦
    isClosed_eq (continuous_coeff s (-n)) (continuous_star.comp (continuous_coeff s n))

/-- `AddCircle.realOddSobolev s` is a closed subspace of `TauCeti.CircleSobolev s ℂ`. -/
theorem isClosed_realOddSobolev (s : ℝ) :
    IsClosed (realOddSobolev s : Set (CircleSobolev s ℂ)) := by
  have hodd : IsClosed {a : CircleSobolev s ℂ | a.IsOdd} := by
    have heq : {a : CircleSobolev s ℂ | a.IsOdd} =
        ⋂ n : ℤ, {a : CircleSobolev s ℂ | a.coeff (-n) = -a.coeff n} := by
      ext a; simp
    rw [heq]
    exact isClosed_iInter fun n ↦
      isClosed_eq (continuous_coeff s (-n)) (continuous_coeff s n).neg
  rw [realOddSobolev_def]
  exact (isClosed_isReal s).inter hodd

/-- Completeness of `AddCircle.realOddSobolev s` as a closed subspace of `CircleSobolev s ℂ`. -/
instance instCompleteSpaceRealOddSobolev (s : ℝ) :
    CompleteSpace (realOddSobolev s) :=
  (isClosed_realOddSobolev s).completeSpace_coe

/-- The `ℝ`-submodule of real-valued even periodic Sobolev loops of order `s`. -/
@[expose] def realEvenSobolev (s : ℝ) : Submodule ℝ (CircleSobolev s ℂ) where
  carrier := {a | a.IsReal ∧ a.IsEven}
  zero_mem' := ⟨CircleSobolev.isReal_zero, CircleSobolev.isEven_zero⟩
  add_mem' ha hb := ⟨ha.1.add hb.1, ha.2.add hb.2⟩
  smul_mem' r _ ha := ⟨ha.1.real_smul r, ha.2.real_smul r⟩

/-- Carrier-set equality for `AddCircle.realEvenSobolev`. -/
theorem realEvenSobolev_def (s : ℝ) :
    (realEvenSobolev s : Set (CircleSobolev s ℂ)) = {a | a.IsReal ∧ a.IsEven} := rfl

/-- Membership characterization for `AddCircle.realEvenSobolev`. -/
@[simp, grind =]
theorem mem_realEvenSobolev_iff {s : ℝ} {a : CircleSobolev s ℂ} :
    a ∈ realEvenSobolev s ↔ a.IsReal ∧ a.IsEven := Iff.rfl

/-- `AddCircle.realEvenSobolev s` is a closed subspace of `TauCeti.CircleSobolev s ℂ`. -/
theorem isClosed_realEvenSobolev (s : ℝ) :
    IsClosed (realEvenSobolev s : Set (CircleSobolev s ℂ)) := by
  have heven : IsClosed {a : CircleSobolev s ℂ | a.IsEven} := by
    have heq : {a : CircleSobolev s ℂ | a.IsEven} =
        ⋂ n : ℤ, {a : CircleSobolev s ℂ | a.coeff (-n) = a.coeff n} := by
      ext a; simp
    rw [heq]
    exact isClosed_iInter fun n ↦ isClosed_eq (continuous_coeff s (-n)) (continuous_coeff s n)
  rw [realEvenSobolev_def]
  exact (isClosed_isReal s).inter heven

/-- Completeness of `AddCircle.realEvenSobolev s` as a closed subspace of `CircleSobolev s ℂ`. -/
instance instCompleteSpaceRealEvenSobolev (s : ℝ) :
    CompleteSpace (realEvenSobolev s) :=
  (isClosed_realEvenSobolev s).completeSpace_coe

/-- The real odd and real even Sobolev subspaces intersect trivially. -/
theorem realOddSobolev_inf_realEvenSobolev_eq_bot (s : ℝ) :
    realOddSobolev s ⊓ realEvenSobolev s = ⊥ := by
  rw [eq_bot_iff]
  intro a ha
  exact (Submodule.mem_bot ℝ).mpr (CircleSobolev.eq_zero_of_isEven_of_isOdd ha.2.2 ha.1.2)

private def conjFlip {s : ℝ} (a : CircleSobolev s ℂ) : CircleSobolev s ℂ where
  coeff n := star (a.coeff (-n))
  memℓp_weight_smul_coeff := by
    rw [CircleSobolev.memℓp_weight_smul_iff]
    have hneg : Summable fun n : ℤ ↦ (CircleSobolev.weight s (-n) * ‖a.coeff (-n)‖) ^ 2 :=
      (Equiv.neg ℤ).summable_iff.2 (CircleSobolev.hasSum_sq_weight_mul_norm_coeff a).summable
    simpa only [CircleSobolev.weight_neg_right, norm_star] using hneg

private lemma norm_conjFlip {s : ℝ} (a : CircleSobolev s ℂ) : ‖conjFlip a‖ = ‖a‖ := by
  have h1 := CircleSobolev.hasSum_sq_weight_mul_norm_coeff (conjFlip a)
  have hneg := (Equiv.neg ℤ).hasSum_iff.2 (CircleSobolev.hasSum_sq_weight_mul_norm_coeff a)
  have h2 : HasSum (fun n : ℤ ↦ (CircleSobolev.weight s n * ‖(conjFlip a).coeff n‖) ^ 2)
      (‖a‖ ^ 2) := by
    simpa only [Function.comp_def, Equiv.neg_apply, CircleSobolev.weight_neg_right,
      conjFlip, norm_star] using hneg
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (h1.unique h2)

private def conjFlipCLM (s : ℝ) : CircleSobolev s ℂ →L[ℝ] CircleSobolev s ℂ :=
  LinearMap.mkContinuous
    { toFun := conjFlip
      map_add' _ _ := CircleSobolev.ext (funext fun _ ↦ by simp [conjFlip])
      map_smul' r a := CircleSobolev.ext (funext fun n ↦ by
        simp [conjFlip, Complex.real_smul]) }
    1 fun a ↦ by rw [one_mul]; exact (norm_conjFlip a).le

private lemma isReal_half_add_conjFlipCLM (s : ℝ) (a : CircleSobolev s ℂ) :
    ((1 / 2 : ℝ) • (a + conjFlipCLM s a)).IsReal := fun n ↦ by
  have hcf (m : ℤ) : (conjFlipCLM s a).coeff m = star (a.coeff (-m)) := rfl
  simp only [CircleSobolev.coeff_real_smul, Pi.smul_apply, CircleSobolev.coeff_add,
    Pi.add_apply, hcf, neg_neg, Complex.real_smul, map_mul, map_add, Complex.star_def]
  rw [Complex.conj_ofReal, Complex.conj_conj, add_comm]

private lemma projRealEvenSobolev_mem (s : ℝ) (a : CircleSobolev s ℂ) :
    (1 / 2 : ℝ) • (((1 / 2 : ℝ) • (a + conjFlipCLM s a)) +
      CircleSobolev.reflect ((1 / 2 : ℝ) • (a + conjFlipCLM s a))) ∈
      realEvenSobolev s := by
  have hb_real := isReal_half_add_conjFlipCLM s a
  set b := (1 / 2 : ℝ) • (a + conjFlipCLM s a)
  have heven : ((1 / 2 : ℝ) • (b + CircleSobolev.reflect b)).IsEven := fun n ↦ by
    simp only [CircleSobolev.coeff_real_smul, Pi.smul_apply, CircleSobolev.coeff_add,
      Pi.add_apply, CircleSobolev.coeff_reflect, neg_neg]
    rw [add_comm]
  exact ⟨(hb_real.add hb_real.reflect).real_smul (1 / 2), heven⟩

/-- Continuous `ℝ`-linear projection from `TauCeti.CircleSobolev s ℂ` onto
`AddCircle.realEvenSobolev s`. -/
def projRealEvenSobolev (s : ℝ) : CircleSobolev s ℂ →L[ℝ] realEvenSobolev s :=
  ((1 / 2 : ℝ) • ((ContinuousLinearMap.id ℝ (CircleSobolev s ℂ) +
      (CircleSobolev.reflect :
        CircleSobolev s ℂ ≃ₗᵢ[ℂ] _).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars
        ℝ).comp
    ((1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ (CircleSobolev s ℂ) + conjFlipCLM s)))).codRestrict
    (realEvenSobolev s) (projRealEvenSobolev_mem s)

/-- Fourier coefficients of `AddCircle.projRealEvenSobolev s a`. -/
theorem coeff_coe_projRealEvenSobolev (s : ℝ) (a : CircleSobolev s ℂ) (n : ℤ) :
    (projRealEvenSobolev s a : CircleSobolev s ℂ).coeff n =
      (((a.coeff n).re + (a.coeff (-n)).re) / 2 : ℝ) := by
  have hcf (m : ℤ) : (conjFlipCLM s a).coeff m = star (a.coeff (-m)) := rfl
  change ((1 / 2 : ℝ) • (((1 / 2 : ℝ) • (a + conjFlipCLM s a)) +
    CircleSobolev.reflect ((1 / 2 : ℝ) • (a + conjFlipCLM s a)))).coeff n =
      (((a.coeff n).re + (a.coeff (-n)).re) / 2 : ℝ)
  simp only [CircleSobolev.coeff_real_smul, Pi.smul_apply, CircleSobolev.coeff_add, Pi.add_apply,
    CircleSobolev.coeff_reflect, hcf, neg_neg, Complex.real_smul]
  apply Complex.ext <;> simp <;> ring

/-- `AddCircle.projRealEvenSobolev s` acts as the identity on `AddCircle.realEvenSobolev s`. -/
@[simp]
theorem projRealEvenSobolev_coe_self {s : ℝ} (w : realEvenSobolev s) :
    projRealEvenSobolev s w.val = w := by
  apply Subtype.ext
  ext n
  rw [coeff_coe_projRealEvenSobolev, w.property.2 n, add_self_div_two]
  apply Complex.ext
  · simp
  · simp [w.property.1.coeff_im_eq_zero_of_isEven w.property.2 n]

private lemma projRealOddSobolev_mem (s : ℝ) (a : CircleSobolev s ℂ) :
    (1 / 2 : ℝ) • (((1 / 2 : ℝ) • (a + conjFlipCLM s a)) -
      CircleSobolev.reflect ((1 / 2 : ℝ) • (a + conjFlipCLM s a))) ∈
      realOddSobolev s := by
  have hb_real := isReal_half_add_conjFlipCLM s a
  set b := (1 / 2 : ℝ) • (a + conjFlipCLM s a)
  have hodd : ((1 / 2 : ℝ) • (b - CircleSobolev.reflect b)).IsOdd := fun n ↦ by
    simp only [CircleSobolev.coeff_real_smul, Pi.smul_apply, CircleSobolev.coeff_sub,
      Pi.sub_apply, CircleSobolev.coeff_reflect, neg_neg, Complex.real_smul]
    ring
  exact ⟨(hb_real.sub hb_real.reflect).real_smul (1 / 2), hodd⟩

/-- Continuous `ℝ`-linear projection from `TauCeti.CircleSobolev s ℂ` onto
`AddCircle.realOddSobolev s`. -/
def projRealOddSobolev (s : ℝ) : CircleSobolev s ℂ →L[ℝ] realOddSobolev s :=
  ((1 / 2 : ℝ) • ((ContinuousLinearMap.id ℝ (CircleSobolev s ℂ) -
      (CircleSobolev.reflect :
        CircleSobolev s ℂ ≃ₗᵢ[ℂ] _).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars
        ℝ).comp
    ((1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ (CircleSobolev s ℂ) + conjFlipCLM s)))).codRestrict
    (realOddSobolev s) (projRealOddSobolev_mem s)

/-- Fourier coefficients of `AddCircle.projRealOddSobolev s a`. -/
theorem coeff_coe_projRealOddSobolev (s : ℝ) (a : CircleSobolev s ℂ) (n : ℤ) :
    (projRealOddSobolev s a : CircleSobolev s ℂ).coeff n =
      (((a.coeff n).im - (a.coeff (-n)).im) / 2 : ℝ) * Complex.I := by
  have hcf (m : ℤ) : (conjFlipCLM s a).coeff m = star (a.coeff (-m)) := rfl
  change ((1 / 2 : ℝ) • (((1 / 2 : ℝ) • (a + conjFlipCLM s a)) -
    CircleSobolev.reflect ((1 / 2 : ℝ) • (a + conjFlipCLM s a)))).coeff n =
      (((a.coeff n).im - (a.coeff (-n)).im) / 2 : ℝ) * Complex.I
  simp only [CircleSobolev.coeff_real_smul, Pi.smul_apply, CircleSobolev.coeff_add,
    CircleSobolev.coeff_sub, Pi.add_apply, Pi.sub_apply, CircleSobolev.coeff_reflect, hcf, neg_neg,
    Complex.real_smul]
  apply Complex.ext <;> simp <;> ring

/-- `AddCircle.projRealOddSobolev s` acts as the identity on `AddCircle.realOddSobolev s`. -/
@[simp]
theorem projRealOddSobolev_coe_self {s : ℝ} (v : realOddSobolev s) :
    projRealOddSobolev s v.val = v := by
  apply Subtype.ext
  ext n
  rw [coeff_coe_projRealOddSobolev, v.property.2 n, Complex.neg_im, sub_neg_eq_add,
    add_self_div_two]
  apply Complex.ext
  · simp [v.property.1.coeff_re_eq_zero_of_isOdd v.property.2 n]
  · simp

/-- `AddCircle.projRealEvenSobolev s` annihilates `AddCircle.realOddSobolev s`. -/
@[simp]
theorem projRealEvenSobolev_coe_realOddSobolev {s : ℝ} (v : realOddSobolev s) :
    projRealEvenSobolev s v.val = 0 := by
  apply Subtype.ext
  ext n
  simp [coeff_coe_projRealEvenSobolev, v.property.2 n]

/-- `AddCircle.projRealOddSobolev s` annihilates `AddCircle.realEvenSobolev s`. -/
@[simp]
theorem projRealOddSobolev_coe_realEvenSobolev {s : ℝ} (w : realEvenSobolev s) :
    projRealOddSobolev s w.val = 0 := by
  apply Subtype.ext
  ext n
  simp [coeff_coe_projRealOddSobolev, w.property.2 n]

/-- Every real-valued periodic Sobolev loop decomposes as the sum of its real-even and real-odd
projections. -/
theorem coe_projRealEvenSobolev_add_projRealOddSobolev {s : ℝ} {a : CircleSobolev s ℂ}
    (ha : a.IsReal) :
    (projRealEvenSobolev s a : CircleSobolev s ℂ) +
      (projRealOddSobolev s a : CircleSobolev s ℂ) = a := by
  ext n
  have hre : (a.coeff (-n)).re = (a.coeff n).re := by
    simpa [Complex.star_def] using congrArg Complex.re (ha n)
  have him : (a.coeff (-n)).im = -(a.coeff n).im := by
    simpa [Complex.star_def] using congrArg Complex.im (ha n)
  rw [CircleSobolev.coeff_add, Pi.add_apply, coeff_coe_projRealEvenSobolev,
    coeff_coe_projRealOddSobolev, hre, him, add_self_div_two, sub_neg_eq_add, add_self_div_two]
  exact Complex.re_add_im (a.coeff n)

end SubspacesAndProjections

end AddCircle
