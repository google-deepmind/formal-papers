module

public import TauCeti.Analysis.Sobolev.Circle.Algebra
public import TauCeti.Analysis.Sobolev.Circle.Derivative
public import TauCeti.Analysis.Sobolev.Circle.Lp

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Fourier.AddCircle

/-!
# Real Even Circle Sobolev Spaces and Cosine Basis

Real-valued even subspace `AddCircle.EvenCircleSobolev s` of `TauCeti.CircleSobolev s ℂ`
(`s : ℝ`), corresponding to cosine Fourier series `∑ k ≥ 0, c_k cos (2π k x / T)` of period
`T > 0` (specializing to `T = 2π` on `[-π, π]` for continuous representatives):

* `AddCircle.IsEvenReal`, `AddCircle.evenRealSubmodule`,
  `AddCircle.isClosed_evenRealSubmodule`, `AddCircle.EvenCircleSobolev`
* Real Hilbert space instances (`realCoeff`, `hasSum_norm_sq`, `hasSum_inner`, `CompleteSpace`)
* Commutative Banach `ℝ`-algebra for `s > 1 / 2` (`norm_mul_le`, `mulCLM`, `analyticAt_mul`)
* Cosine modes `cosMode`, functionals `cosCoeffCLM`, `cosCoeffCLM_cosMode`, norm equivalence
  with `(1 + k^2)^m`, and cosine synthesis `ofCosCoeffs`
* `inclusion`, `multiplierCLM`, `secondDeriv`, `fourthDeriv`, `shiftBiharmonicEquiv`
* Continuous representatives `toRealContinuousMap`, `toRealContinuousMapAlgHom`, integral
  formulas on `[-π, π]`, `ContDiff` / `iteratedDeriv` bridges, and concrete witnesses.

## References

* Ryan P. Creedon, *Existence of All Wilton Ripples of the Kawahara Equation*, arXiv:2411.13508
  (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ComplexConjugate ContDiff InnerProductSpace Real

namespace AddCircle

open TauCeti TauCeti.CircleSobolev

/-! ### Part 1: The real even predicate, closed submodule, and bundled space -/

section Subspace

variable {s t : ℝ}

/-- Predicate characterizing Fourier-coefficient sequences in `CircleSobolev s ℂ` representing
real-valued even functions: every Fourier coefficient is real and invariant under `n ↦ -n`. -/
def IsEvenReal (a : CircleSobolev s ℂ) : Prop :=
  (∀ n : ℤ, (a.coeff n).im = 0) ∧ (∀ n : ℤ, a.coeff (-n) = a.coeff n)

theorem isEvenReal_def (a : CircleSobolev s ℂ) :
    IsEvenReal a = ((∀ n : ℤ, (a.coeff n).im = 0) ∧ (∀ n : ℤ, a.coeff (-n) = a.coeff n)) :=
  (rfl)

theorem isEvenReal_iff (a : CircleSobolev s ℂ) :
    IsEvenReal a ↔ (∀ n : ℤ, (a.coeff n).im = 0) ∧ (∀ n : ℤ, a.coeff (-n) = a.coeff n) :=
  Iff.rfl

/-- Every Fourier coefficient of a real even element has zero imaginary part. -/
theorem IsEvenReal.im_coeff_eq_zero {a : CircleSobolev s ℂ} (ha : IsEvenReal a) (n : ℤ) :
    (a.coeff n).im = 0 :=
  ha.1 n

/-- The Fourier coefficients of a real even element are invariant under `n ↦ -n`. -/
theorem IsEvenReal.coeff_neg {a : CircleSobolev s ℂ} (ha : IsEvenReal a) (n : ℤ) :
    a.coeff (-n) = a.coeff n :=
  ha.2 n

/-- Zero satisfies `IsEvenReal`. -/
theorem isEvenReal_zero : IsEvenReal (0 : CircleSobolev s ℂ) := ⟨fun _ ↦ by simp, fun _ ↦ by simp⟩

/-- Sums preserve `IsEvenReal`. -/
theorem isEvenReal_add {a b : CircleSobolev s ℂ} (ha : IsEvenReal a) (hb : IsEvenReal b) :
    IsEvenReal (a + b) := ⟨fun n ↦ by simp [ha.1 n, hb.1 n], fun n ↦ by simp [ha.2 n, hb.2 n]⟩

/-- Negation preserves `IsEvenReal`. -/
theorem isEvenReal_neg {a : CircleSobolev s ℂ} (ha : IsEvenReal a) : IsEvenReal (-a) :=
  ⟨fun n ↦ by simp [ha.1 n], fun n ↦ by simp [ha.2 n]⟩

/-- Differences preserve `IsEvenReal`. -/
theorem isEvenReal_sub {a b : CircleSobolev s ℂ} (ha : IsEvenReal a) (hb : IsEvenReal b) :
    IsEvenReal (a - b) := ⟨fun n ↦ by simp [ha.1 n, hb.1 n], fun n ↦ by simp [ha.2 n, hb.2 n]⟩

/-- Real scalar multiplication preserves `IsEvenReal`. -/
theorem isEvenReal_smul_real (r : ℝ) {a : CircleSobolev s ℂ} (ha : IsEvenReal a) :
    IsEvenReal (r • a) :=
  ⟨fun n ↦ by simp [Complex.real_smul, ha.1 n], fun n ↦ by simp [Complex.real_smul, ha.2 n]⟩

/-- Sobolev inclusions preserve `IsEvenReal`. -/
theorem isEvenReal_inclusion (h : t ≤ s) {a : CircleSobolev s ℂ} (ha : IsEvenReal a) :
    IsEvenReal (inclusion h a) :=
  ⟨fun n ↦ by simpa using ha.1 n, fun n ↦ by simpa using ha.2 n⟩

/-- The unit `1` satisfies `IsEvenReal`. -/
theorem isEvenReal_one : IsEvenReal (1 : CircleSobolev s ℂ) := by
  refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩
  · rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [coeff_one, hn]
  · simp [coeff_one, Pi.single_apply]

/-- For `s > 1 / 2`, convolution products preserve `IsEvenReal`. -/
theorem isEvenReal_mul [Fact (1 / 2 < s)] {a b : CircleSobolev s ℂ}
    (ha : IsEvenReal a) (hb : IsEvenReal b) : IsEvenReal (a * b) := by
  refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩
  · have him := (hasSum_coeff_mul a b n).mapL (Complex.imCLM : ℂ →L[ℝ] ℝ)
    have h0 : (fun m : ℤ ↦ Complex.imCLM (a.coeff (n - m) * b.coeff m)) = 0 := by
      ext m; simp [ha.1 (n - m), hb.1 m]
    rw [h0] at him; exact (hasSum_zero.unique him).symm
  · have hsum1 := hasSum_coeff_mul a b (-n)
    have hsum2 := (Equiv.neg ℤ).hasSum_iff.2 (hasSum_coeff_mul a b n)
    simp only [Function.comp_def, Equiv.neg_apply] at hsum2
    have heq : (fun m : ℤ ↦ a.coeff (n - -m) * b.coeff (-m)) =
        fun m : ℤ ↦ a.coeff (-n - m) * b.coeff m := by
      ext m; rw [show n - -m = -(-n - m) by ring, ha.2 (-n - m), hb.2 m]
    rw [heq] at hsum2; exact hsum1.unique hsum2

/-- The `ℝ`-submodule of `CircleSobolev s ℂ` consisting of elements with real even Fourier
coefficients. -/
def evenRealSubmodule (s : ℝ) : Submodule ℝ (CircleSobolev s ℂ) where
  carrier := {a | IsEvenReal a}
  zero_mem' := isEvenReal_zero
  add_mem' ha hb := isEvenReal_add ha hb
  smul_mem' r _ ha := isEvenReal_smul_real r ha

@[simp] theorem mem_evenRealSubmodule_iff (a : CircleSobolev s ℂ) :
    a ∈ evenRealSubmodule s ↔ IsEvenReal a := Iff.rfl

/-- The real even submodule `evenRealSubmodule s` is closed in `CircleSobolev s ℂ`. -/
theorem isClosed_evenRealSubmodule (s : ℝ) :
    IsClosed (evenRealSubmodule s : Set (CircleSobolev s ℂ)) := by
  have heq : (evenRealSubmodule s : Set (CircleSobolev s ℂ)) =
      (⋂ n : ℤ, {a : CircleSobolev s ℂ | (coeffCLM n a).im = 0}) ∩
        (⋂ n : ℤ, {a : CircleSobolev s ℂ | coeffCLM (-n) a = coeffCLM n a}) := by
    ext a; simp [isEvenReal_iff]
  rw [heq]
  exact IsClosed.inter
    (isClosed_iInter fun n ↦
      isClosed_eq (Complex.continuous_im.comp (coeffCLM n).continuous) continuous_const)
    (isClosed_iInter fun n ↦ isClosed_eq (coeffCLM (-n)).continuous (coeffCLM n).continuous)

end Subspace

local instance instFactTwoPiPosCircleReal : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

local instance instFactHalfLtOneCircleReal : Fact ((1 / 2 : ℝ) < 1) := ⟨by norm_num⟩

private lemma weight_zero_right (r : ℝ) : weight r 0 = 1 := by simp [weight_def]

/-- The Sobolev space `H^s_{\mathrm{even}}(\mathbb{S}^1; \mathbb{R})` of real-valued even
functions (cosine series) of order `s` on the circle, wrapping `TauCeti.CircleSobolev s ℂ`. -/
@[ext]
structure EvenCircleSobolev (s : ℝ) where
  /-- The underlying element of the complex circle Sobolev space. -/
  toCircleSobolev : CircleSobolev s ℂ
  /-- Every Fourier coefficient has zero imaginary part. -/
  im_coeff_eq_zero : ∀ n : ℤ, (toCircleSobolev.coeff n).im = 0
  /-- The Fourier coefficients are invariant under `n ↦ -n`. -/
  coeff_neg : ∀ n : ℤ, toCircleSobolev.coeff (-n) = toCircleSobolev.coeff n

namespace EvenCircleSobolev

variable {s t : ℝ}

/-- `toCircleSobolev` is injective. -/
theorem toCircleSobolev_injective :
    Function.Injective (toCircleSobolev : EvenCircleSobolev s → CircleSobolev s ℂ) :=
  fun _ _ h ↦ EvenCircleSobolev.ext h

/-- The underlying `CircleSobolev s ℂ` element satisfies `IsEvenReal`. -/
theorem isEvenReal_toCircleSobolev (a : EvenCircleSobolev s) : IsEvenReal a.toCircleSobolev :=
  (isEvenReal_iff _).2 ⟨a.im_coeff_eq_zero, a.coeff_neg⟩

/-- The `n`-th real Fourier coefficient of an element of `EvenCircleSobolev s`. -/
def realCoeff (a : EvenCircleSobolev s) (n : ℤ) : ℝ := (a.toCircleSobolev.coeff n).re

theorem realCoeff_def (a : EvenCircleSobolev s) (n : ℤ) :
    a.realCoeff n = (a.toCircleSobolev.coeff n).re := (rfl)

@[simp] theorem ofReal_realCoeff (a : EvenCircleSobolev s) (n : ℤ) :
    (a.realCoeff n : ℂ) = a.toCircleSobolev.coeff n :=
  Complex.ext rfl (a.im_coeff_eq_zero n).symm

@[simp] theorem realCoeff_neg_arg (a : EvenCircleSobolev s) (n : ℤ) :
    a.realCoeff (-n) = a.realCoeff n := by simp only [realCoeff_def, a.coeff_neg]

/-- Extensionality in terms of `realCoeff`. -/
theorem ext_realCoeff {a b : EvenCircleSobolev s}
    (h : ∀ n : ℤ, a.realCoeff n = b.realCoeff n) : a = b := by
  refine EvenCircleSobolev.ext (CircleSobolev.ext (funext fun n ↦ ?_))
  rw [← a.ofReal_realCoeff, ← b.ofReal_realCoeff, h n]

/-! ### Part 2: Real vector space and Hilbert space structure -/

instance : Zero (EvenCircleSobolev s) :=
  ⟨⟨0, isEvenReal_zero.im_coeff_eq_zero, isEvenReal_zero.coeff_neg⟩⟩

instance : Add (EvenCircleSobolev s) :=
  ⟨fun a b ↦
    let h := isEvenReal_add a.isEvenReal_toCircleSobolev b.isEvenReal_toCircleSobolev
    ⟨a.toCircleSobolev + b.toCircleSobolev, h.im_coeff_eq_zero, h.coeff_neg⟩⟩

instance : Neg (EvenCircleSobolev s) :=
  ⟨fun a ↦
    let h := isEvenReal_neg a.isEvenReal_toCircleSobolev
    ⟨-a.toCircleSobolev, h.im_coeff_eq_zero, h.coeff_neg⟩⟩

instance : Sub (EvenCircleSobolev s) :=
  ⟨fun a b ↦
    let h := isEvenReal_sub a.isEvenReal_toCircleSobolev b.isEvenReal_toCircleSobolev
    ⟨a.toCircleSobolev - b.toCircleSobolev, h.im_coeff_eq_zero, h.coeff_neg⟩⟩

instance : SMul ℝ (EvenCircleSobolev s) :=
  ⟨fun r a ↦
    let h := isEvenReal_smul_real r a.isEvenReal_toCircleSobolev
    ⟨r • a.toCircleSobolev, h.im_coeff_eq_zero, h.coeff_neg⟩⟩

instance : SMul ℕ (EvenCircleSobolev s) := ⟨fun k a ↦ (k : ℝ) • a⟩

instance : SMul ℤ (EvenCircleSobolev s) := ⟨fun k a ↦ (k : ℝ) • a⟩

@[simp] theorem toCircleSobolev_zero : (0 : EvenCircleSobolev s).toCircleSobolev = 0 := (rfl)

@[simp] theorem toCircleSobolev_add (a b : EvenCircleSobolev s) :
    (a + b).toCircleSobolev = a.toCircleSobolev + b.toCircleSobolev := (rfl)

@[simp] theorem toCircleSobolev_neg (a : EvenCircleSobolev s) :
    (-a).toCircleSobolev = -a.toCircleSobolev := (rfl)

@[simp] theorem toCircleSobolev_sub (a b : EvenCircleSobolev s) :
    (a - b).toCircleSobolev = a.toCircleSobolev - b.toCircleSobolev := (rfl)

@[simp] theorem toCircleSobolev_smul (r : ℝ) (a : EvenCircleSobolev s) :
    (r • a).toCircleSobolev = r • a.toCircleSobolev := (rfl)

instance : AddCommGroup (EvenCircleSobolev s) :=
  toCircleSobolev_injective.addCommGroup _ toCircleSobolev_zero toCircleSobolev_add
    toCircleSobolev_neg toCircleSobolev_sub
    (fun a k ↦ by
      change ((k : ℝ) • a.toCircleSobolev) = k • a.toCircleSobolev
      rw [← Complex.coe_smul, Complex.ofReal_natCast, Nat.cast_smul_eq_nsmul])
    (fun a k ↦ by
      change ((k : ℝ) • a.toCircleSobolev) = k • a.toCircleSobolev
      rw [← Complex.coe_smul, Complex.ofReal_intCast, Int.cast_smul_eq_zsmul])

instance : Module ℝ (EvenCircleSobolev s) :=
  toCircleSobolev_injective.module ℝ
    ⟨⟨toCircleSobolev, toCircleSobolev_zero⟩, toCircleSobolev_add⟩ toCircleSobolev_smul

@[simp] theorem realCoeff_zero (n : ℤ) : (0 : EvenCircleSobolev s).realCoeff n = 0 := by
  simp [realCoeff_def]

@[simp] theorem realCoeff_add (a b : EvenCircleSobolev s) (n : ℤ) :
    (a + b).realCoeff n = a.realCoeff n + b.realCoeff n := by simp [realCoeff_def]

@[simp] theorem realCoeff_neg (a : EvenCircleSobolev s) (n : ℤ) :
    (-a).realCoeff n = -a.realCoeff n := by simp [realCoeff_def]

@[simp] theorem realCoeff_sub (a b : EvenCircleSobolev s) (n : ℤ) :
    (a - b).realCoeff n = a.realCoeff n - b.realCoeff n := by simp [realCoeff_def]

@[simp] theorem realCoeff_smul (r : ℝ) (a : EvenCircleSobolev s) (n : ℤ) :
    (r • a).realCoeff n = r * a.realCoeff n := by simp [realCoeff_def]

/-- The real Fourier coefficient sequence as an `ℝ`-linear map. -/
def realCoeffₗ : EvenCircleSobolev s →ₗ[ℝ] ℤ → ℝ where
  toFun := realCoeff
  map_add' a b := funext (realCoeff_add a b)
  map_smul' r a := funext (realCoeff_smul r a)

@[simp] theorem realCoeff_sum {ι : Type*} (S : Finset ι) (a : ι → EvenCircleSobolev s) (n : ℤ) :
    (∑ i ∈ S, a i).realCoeff n = ∑ i ∈ S, (a i).realCoeff n := by
  change (realCoeffₗ (∑ i ∈ S, a i)) n = ∑ i ∈ S, (realCoeffₗ (a i)) n
  rw [map_sum, Finset.sum_apply]

private theorem memℓp_weight_mul_realCoeff (a : EvenCircleSobolev s) :
    Memℓp (fun n : ℤ ↦ weight s n * a.realCoeff n) 2 := by
  have ha := a.toCircleSobolev.memℓp_weight_smul_coeff
  rw [memℓp_gen_iff (by norm_num)] at ha ⊢
  refine ha.congr fun n ↦ ?_
  rw [norm_smul, ← a.ofReal_realCoeff, Complex.norm_real, ← norm_smul]; simp [smul_eq_mul]

/-- The weighted `ℓ²(ℤ, ℝ)` embedding `n ↦ (1 + |n|) ^ s * a.realCoeff n`. -/
def toℓ2ₗ : EvenCircleSobolev s →ₗ[ℝ] lp (fun _ : ℤ ↦ ℝ) 2 where
  toFun a := ⟨fun n ↦ weight s n * a.realCoeff n, memℓp_weight_mul_realCoeff a⟩
  map_add' a b := lp.ext <| funext fun n ↦ by
    simp only [FunLike.coe_add, Pi.add_apply, lp.coe_mk, realCoeff_add]; ring
  map_smul' r a := lp.ext <| funext fun n ↦ by
    simp only [FunLike.coe_smul, Pi.smul_apply, lp.coe_mk, RingHom.id_apply, smul_eq_mul,
      realCoeff_smul]; ring

@[simp] theorem toℓ2ₗ_apply (a : EvenCircleSobolev s) (n : ℤ) :
    toℓ2ₗ a n = weight s n * a.realCoeff n := (rfl)

/-- `toℓ2ₗ` is injective. -/
theorem toℓ2ₗ_injective : Function.Injective (toℓ2ₗ : EvenCircleSobolev s →ₗ[ℝ] _) := by
  intro a b h; refine ext_realCoeff fun n ↦ ?_
  have hn := congrArg (fun f : lp (fun _ : ℤ ↦ ℝ) 2 ↦ f n) h
  simp only [toℓ2ₗ_apply] at hn; exact mul_left_cancel₀ (weight_pos s n).ne' hn

instance : NormedAddCommGroup (EvenCircleSobolev s) :=
  NormedAddCommGroup.induced _ _ (toℓ2ₗ : EvenCircleSobolev s →ₗ[ℝ] _) toℓ2ₗ_injective

instance : NormedSpace ℝ (EvenCircleSobolev s) :=
  NormedSpace.induced ℝ _ _ (toℓ2ₗ : EvenCircleSobolev s →ₗ[ℝ] _)

instance : InnerProductSpace ℝ (EvenCircleSobolev s) where
  inner a b := ⟪toℓ2ₗ a, toℓ2ₗ b⟫_ℝ
  norm_sq_eq_re_inner a := norm_sq_eq_re_inner (toℓ2ₗ a)
  conj_inner_symm a b := inner_conj_symm (toℓ2ₗ a) (toℓ2ₗ b)
  add_left a b c := by change ⟪toℓ2ₗ (a + b), toℓ2ₗ c⟫_ℝ = _; rw [map_add, inner_add_left]
  smul_left a b r := by
    change ⟪toℓ2ₗ (r • a), toℓ2ₗ b⟫_ℝ = _
    rw [map_smul, inner_smul_left, conj_trivial]

/-- The squared norm of `EvenCircleSobolev s` is `∑ₙ (1 + |n|) ^ (2 s) * (a.realCoeff n) ^ 2`. -/
theorem hasSum_norm_sq (a : EvenCircleSobolev s) :
    HasSum (fun n : ℤ ↦ weight (2 * s) n * a.realCoeff n ^ 2) (‖a‖ ^ 2) := by
  have h := lp.hasSum_norm (p := 2) (by norm_num) (toℓ2ₗ a)
  change HasSum (fun n : ℤ ↦ ‖toℓ2ₗ a n‖ ^ (2 : ℝ)) (‖toℓ2ₗ a‖ ^ (2 : ℝ)) at h
  simp only [Real.rpow_two, toℓ2ₗ_apply, Real.norm_eq_abs, sq_abs] at h
  refine h.congr_fun fun n ↦ ?_; rw [mul_pow, two_mul, weight_add]; ring

/-- Squared norm formula as a `tsum`. -/
theorem norm_sq_eq_tsum (a : EvenCircleSobolev s) :
    ‖a‖ ^ 2 = ∑' n : ℤ, weight (2 * s) n * a.realCoeff n ^ 2 := (hasSum_norm_sq a).tsum_eq.symm

/-- The real inner product on `EvenCircleSobolev s` is
`∑ₙ (1 + |n|) ^ (2 s) * (a.realCoeff n * b.realCoeff n)`. -/
theorem hasSum_inner (a b : EvenCircleSobolev s) :
    HasSum (fun n : ℤ ↦ weight (2 * s) n * (a.realCoeff n * b.realCoeff n)) ⟪a, b⟫_ℝ := by
  have h := lp.hasSum_inner (𝕜 := ℝ) (toℓ2ₗ a) (toℓ2ₗ b)
  refine h.congr_fun fun n ↦ ?_
  change weight (2 * s) n * (a.realCoeff n * b.realCoeff n) = inner ℝ (toℓ2ₗ a n) (toℓ2ₗ b n)
  simp only [toℓ2ₗ_apply, Real.inner_apply, two_mul, weight_add]; ring

/-- Real inner product as a `tsum`. -/
theorem inner_eq_tsum (a b : EvenCircleSobolev s) :
    ⟪a, b⟫_ℝ = ∑' n : ℤ, weight (2 * s) n * (a.realCoeff n * b.realCoeff n) :=
  (hasSum_inner a b).tsum_eq.symm

@[simp]
theorem norm_toCircleSobolev (a : EvenCircleSobolev s) : ‖a.toCircleSobolev‖ = ‖a‖ := by
  have h1 := CircleSobolev.hasSum_norm_sq a.toCircleSobolev
  have heq : (fun n : ℤ ↦ weight (2 * s) n * ‖a.toCircleSobolev.coeff n‖ ^ 2) =
      fun n : ℤ ↦ weight (2 * s) n * a.realCoeff n ^ 2 := by
    ext n; rw [← a.ofReal_realCoeff, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [heq] at h1
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (h1.unique (hasSum_norm_sq a))

/-- The complex inner product of underlying `CircleSobolev s ℂ` elements is the real inner
product coerced to `ℂ`. -/
theorem inner_toCircleSobolev (a b : EvenCircleSobolev s) :
    inner ℂ a.toCircleSobolev b.toCircleSobolev = (⟪a, b⟫_ℝ : ℂ) := by
  have h1 := CircleSobolev.hasSum_inner a.toCircleSobolev b.toCircleSobolev
  have h2 := (hasSum_inner a b).mapL (Complex.ofRealCLM : ℝ →L[ℝ] ℂ)
  have heq : (fun n : ℤ ↦ (weight (2 * s) n : ℂ) *
        inner ℂ (a.toCircleSobolev.coeff n) (b.toCircleSobolev.coeff n)) =
      fun n : ℤ ↦ Complex.ofRealCLM (weight (2 * s) n * (a.realCoeff n * b.realCoeff n)) := by
    ext n
    rw [← a.ofReal_realCoeff, ← b.ofReal_realCoeff, RCLike.inner_apply, Complex.conj_ofReal]
    simp only [Complex.ofRealCLM_apply]; push_cast; ring
  rw [heq] at h1; exact h1.unique h2

/-- Isometric `ℝ`-linear embedding of `EvenCircleSobolev s` into `CircleSobolev s ℂ`. -/
def toCircleSobolevₗᵢ : EvenCircleSobolev s →ₗᵢ[ℝ] CircleSobolev s ℂ where
  toFun := toCircleSobolev
  map_add' := toCircleSobolev_add
  map_smul' := toCircleSobolev_smul
  norm_map' := norm_toCircleSobolev

@[simp] theorem toCircleSobolevₗᵢ_apply (a : EvenCircleSobolev s) :
    toCircleSobolevₗᵢ a = a.toCircleSobolev := (rfl)

/-- Continuous `ℝ`-linear embedding of `EvenCircleSobolev s` into `CircleSobolev s ℂ`. -/
def toCircleSobolevCLM : EvenCircleSobolev s →L[ℝ] CircleSobolev s ℂ :=
  toCircleSobolevₗᵢ.toContinuousLinearMap

/-- Isometric identification of `EvenCircleSobolev s` with the closed submodule
`evenRealSubmodule s`. -/
def toEvenRealSubmodule : EvenCircleSobolev s ≃ₗᵢ[ℝ] evenRealSubmodule s where
  toFun a := ⟨a.toCircleSobolev, a.isEvenReal_toCircleSobolev⟩
  invFun a :=
    let h := (mem_evenRealSubmodule_iff _).1 a.property
    ⟨a.val, h.im_coeff_eq_zero, h.coeff_neg⟩
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl
  norm_map' a := norm_toCircleSobolev a

instance : CompleteSpace (EvenCircleSobolev s) :=
  (toEvenRealSubmodule (s := s)).toIsometryEquiv.completeSpace_iff.2
    (isClosed_evenRealSubmodule s).completeSpace_coe

/-- Pointwise coefficient bound `|a.realCoeff n| ≤ (1 + |n|) ^ (-s) * ‖a‖`. -/
theorem abs_realCoeff_le (a : EvenCircleSobolev s) (n : ℤ) :
    |a.realCoeff n| ≤ weight (-s) n * ‖a‖ := by
  have h := norm_coeff_le a.toCircleSobolev n
  rwa [← a.ofReal_realCoeff, Complex.norm_real, Real.norm_eq_abs, norm_toCircleSobolev] at h

/-- The `n`-th real Fourier coefficient as a continuous `ℝ`-linear functional. -/
def realCoeffCLM (n : ℤ) : EvenCircleSobolev s →L[ℝ] ℝ :=
  (LinearMap.proj n ∘ₗ realCoeffₗ).mkContinuous (weight (-s) n) fun a ↦ abs_realCoeff_le a n

@[simp] theorem realCoeffCLM_apply (n : ℤ) (a : EvenCircleSobolev s) :
    realCoeffCLM n a = a.realCoeff n := (rfl)

/-- Weighted coefficientwise domination implies the corresponding norm bound. -/
theorem norm_le_of_forall_le {a : EvenCircleSobolev s} {b : EvenCircleSobolev t} {C : ℝ}
    (h : ∀ n : ℤ, weight t n * |b.realCoeff n| ≤ C * (weight s n * |a.realCoeff n|)) :
    ‖b‖ ≤ C * ‖a‖ := by
  rw [← norm_toCircleSobolev b, ← norm_toCircleSobolev a]
  refine CircleSobolev.norm_le_of_forall_le fun n ↦ ?_
  simpa only [← a.ofReal_realCoeff, ← b.ofReal_realCoeff, Complex.norm_real, Real.norm_eq_abs]
    using h n

/-! ### Part 3: Commutative Banach `ℝ`-algebra structure for `s > 1 / 2` -/

section Algebra

instance : One (EvenCircleSobolev s) :=
  ⟨⟨1, isEvenReal_one.im_coeff_eq_zero, isEvenReal_one.coeff_neg⟩⟩

@[simp] theorem toCircleSobolev_one : (1 : EvenCircleSobolev s).toCircleSobolev = 1 := (rfl)

@[simp] theorem realCoeff_one (n : ℤ) :
    (1 : EvenCircleSobolev s).realCoeff n = if n = 0 then 1 else 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [realCoeff_def]
  · simp [realCoeff_def, hn]

variable [hs : Fact (1 / 2 < s)]

instance : Mul (EvenCircleSobolev s) :=
  ⟨fun a b ↦
    let h := isEvenReal_mul a.isEvenReal_toCircleSobolev b.isEvenReal_toCircleSobolev
    ⟨a.toCircleSobolev * b.toCircleSobolev, h.im_coeff_eq_zero, h.coeff_neg⟩⟩

@[simp] theorem toCircleSobolev_mul (a b : EvenCircleSobolev s) :
    (a * b).toCircleSobolev = a.toCircleSobolev * b.toCircleSobolev := (rfl)

/-- The convolution series defining `(a * b).realCoeff n` converges. -/
theorem hasSum_realCoeff_mul (a b : EvenCircleSobolev s) (n : ℤ) :
    HasSum (fun m : ℤ ↦ a.realCoeff (n - m) * b.realCoeff m) ((a * b).realCoeff n) := by
  have h := (hasSum_coeff_mul a.toCircleSobolev b.toCircleSobolev n).mapL
    (Complex.reCLM : ℂ →L[ℝ] ℝ)
  refine h.congr_fun fun m ↦ ?_
  rw [← a.ofReal_realCoeff, ← b.ofReal_realCoeff, ← Complex.ofReal_mul]; rfl

theorem realCoeff_mul (a b : EvenCircleSobolev s) (n : ℤ) :
    (a * b).realCoeff n = ∑' m : ℤ, a.realCoeff (n - m) * b.realCoeff m :=
  (hasSum_realCoeff_mul a b n).tsum_eq.symm

instance : CommRing (EvenCircleSobolev s) where
  mul_assoc a b c := toCircleSobolev_injective (by simp only [toCircleSobolev_mul, mul_assoc])
  one_mul a := toCircleSobolev_injective (by
    simp only [toCircleSobolev_mul, toCircleSobolev_one, one_mul])
  mul_one a := toCircleSobolev_injective (by
    simp only [toCircleSobolev_mul, toCircleSobolev_one, mul_one])
  left_distrib a b c := toCircleSobolev_injective (by
    simp only [toCircleSobolev_mul, toCircleSobolev_add, mul_add])
  right_distrib a b c := toCircleSobolev_injective (by
    simp only [toCircleSobolev_mul, toCircleSobolev_add, add_mul])
  zero_mul a := toCircleSobolev_injective (by
    simp only [toCircleSobolev_mul, toCircleSobolev_zero, zero_mul])
  mul_zero a := toCircleSobolev_injective (by
    simp only [toCircleSobolev_mul, toCircleSobolev_zero, mul_zero])
  mul_comm a b := toCircleSobolev_injective (by simp only [toCircleSobolev_mul, mul_comm])
  __ := (inferInstance : AddCommGroup (EvenCircleSobolev s))

instance : Algebra ℝ (EvenCircleSobolev s) :=
  Algebra.ofModule
    (fun r a b ↦ toCircleSobolev_injective (by
      simp only [toCircleSobolev_mul, toCircleSobolev_smul, ← algebraMap_smul ℂ r, mul_def,
        map_smul, smul_apply]))
    (fun r a b ↦ toCircleSobolev_injective (by
      simp only [toCircleSobolev_mul, toCircleSobolev_smul, ← algebraMap_smul ℂ r, mul_def]
      exact (convolution hs.out (.mul ℂ ℂ) a.toCircleSobolev).map_smul _ _))

@[simp] theorem toCircleSobolev_pow (a : EvenCircleSobolev s) (k : ℕ) :
    (a ^ k).toCircleSobolev = a.toCircleSobolev ^ k := by
  induction k with
  | zero => simp
  | succ k ih => simp [pow_succ, ih]

/-- Product norm estimate in `EvenCircleSobolev s` (`s > 1 / 2`). -/
theorem norm_mul_le (a b : EvenCircleSobolev s) :
    ‖a * b‖ ≤ 2 ^ (s + 1) * √(∑' n, weight (-(2 * s)) n) * ‖a‖ * ‖b‖ := by
  rw [← norm_toCircleSobolev (a * b), ← norm_toCircleSobolev a, ← norm_toCircleSobolev b,
    toCircleSobolev_mul]
  exact CircleSobolev.norm_mul_le a.toCircleSobolev b.toCircleSobolev

/-- Multiplication in `EvenCircleSobolev s` (`s > 1 / 2`) as a continuous `ℝ`-bilinear map. -/
def mulCLM : EvenCircleSobolev s →L[ℝ] EvenCircleSobolev s →L[ℝ] EvenCircleSobolev s :=
  (LinearMap.mul ℝ (EvenCircleSobolev s)).mkContinuous₂
    (2 ^ (s + 1) * √(∑' n, weight (-(2 * s)) n)) norm_mul_le

@[simp] theorem mulCLM_apply (a b : EvenCircleSobolev s) : mulCLM a b = a * b := (rfl)

instance : IsTopologicalRing (EvenCircleSobolev s) where
  continuous_mul := (mulCLM (s := s)).continuous₂

/-- Multiplication in `EvenCircleSobolev s` (`s > 1 / 2`) is real-analytic. -/
@[fun_prop] theorem analyticAt_mul (z : EvenCircleSobolev s × EvenCircleSobolev s) :
    AnalyticAt ℝ (fun p : EvenCircleSobolev s × EvenCircleSobolev s ↦ p.1 * p.2) z :=
  (mulCLM (s := s)).analyticAt_bilinear z

end Algebra

/-! ### Part 4: Cosine basis, norm equivalence, and Fourier cosine synthesis -/

section CosineBasis

private theorem isEvenReal_cosMode_aux (s : ℝ) (k : ℕ) :
    IsEvenReal ((1 / 2 : ℂ) • single (s := s) (k : ℤ) (1 : ℂ) +
      (1 / 2 : ℂ) • single (s := s) (-(k : ℤ)) (1 : ℂ)) := by
  refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩
  · simp only [coeff_add, Pi.add_apply, coeff_smul, Pi.smul_apply, coeff_single,
      Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Complex.add_im]
    split_ifs <;> simp
  · simp only [coeff_add, Pi.add_apply, coeff_smul, Pi.smul_apply, coeff_single,
      Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    have h1 (m : ℤ) : (-m = (k : ℤ) ↔ m = -(k : ℤ)) := by omega
    have h2 (m : ℤ) : (-m = -(k : ℤ) ↔ m = (k : ℤ)) := by omega
    simp only [h1, h2, add_comm]

/-- The `k`-th cosine basis mode in `EvenCircleSobolev s`: `single 0 1` for `k = 0`, and
`(1 / 2) • single k 1 + (1 / 2) • single (-k) 1` for `k > 0`. -/
def cosMode (s : ℝ) (k : ℕ) : EvenCircleSobolev s where
  toCircleSobolev := (1 / 2 : ℂ) • single (k : ℤ) 1 + (1 / 2 : ℂ) • single (-(k : ℤ)) 1
  im_coeff_eq_zero := (isEvenReal_cosMode_aux s k).im_coeff_eq_zero
  coeff_neg := (isEvenReal_cosMode_aux s k).coeff_neg

@[simp] theorem toCircleSobolev_cosMode_zero (s : ℝ) :
    (cosMode s 0).toCircleSobolev = single 0 1 := by
  change (1 / 2 : ℂ) • single (0 : ℤ) (1 : ℂ) + (1 / 2 : ℂ) • single (-(0 : ℤ)) (1 : ℂ) =
    single 0 1
  rw [neg_zero, ← add_smul]; norm_num

theorem toCircleSobolev_cosMode (s : ℝ) (k : ℕ) :
    (cosMode s k).toCircleSobolev =
      (1 / 2 : ℂ) • single (k : ℤ) 1 + (1 / 2 : ℂ) • single (-(k : ℤ)) 1 :=
  (rfl)

@[simp] theorem realCoeff_cosMode (s : ℝ) (k : ℕ) (n : ℤ) :
    (cosMode s k).realCoeff n =
      (if n = (k : ℤ) then (1 / 2 : ℝ) else 0) + (if n = -(k : ℤ) then (1 / 2 : ℝ) else 0) := by
  change (((1 / 2 : ℂ) • single (s := s) (k : ℤ) (1 : ℂ) +
    (1 / 2 : ℂ) • single (s := s) (-(k : ℤ)) (1 : ℂ)).coeff n).re = _
  simp only [coeff_add, Pi.add_apply, coeff_smul, Pi.smul_apply, coeff_single,
    Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Complex.add_re]
  split_ifs <;> norm_num

theorem realCoeff_cosMode_zero (s : ℝ) (n : ℤ) :
    (cosMode s 0).realCoeff n = if n = 0 then 1 else 0 := by
  simp only [realCoeff_cosMode, Nat.cast_zero, neg_zero]; split_ifs <;> norm_num

/-- Squared `EvenCircleSobolev s` norm of the `k`-th cosine mode. -/
theorem norm_sq_cosMode (s : ℝ) (k : ℕ) :
    ‖cosMode s k‖ ^ 2 = if k = 0 then 1 else (1 / 2 : ℝ) * weight (2 * s) (k : ℤ) := by
  rw [← (hasSum_norm_sq (cosMode s k)).tsum_eq]
  rcases eq_or_ne k 0 with rfl | hk
  · simp only [↓reduceIte, realCoeff_cosMode_zero]
    rw [tsum_eq_single (0 : ℤ) fun n hn ↦ by simp [hn]]; simp
  · simp only [hk, ↓reduceIte]
    have hkne : (k : ℤ) ≠ -(k : ℤ) := by omega
    rw [tsum_eq_sum (s := {(k : ℤ), -(k : ℤ)}) fun n hn ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      simp [realCoeff_cosMode, hn.1, hn.2], Finset.sum_pair hkne]
    simp only [realCoeff_cosMode, ↓reduceIte, hkne, hkne.symm, weight_neg_right]; ring

@[simp] theorem norm_cosMode_zero (s : ℝ) : ‖cosMode s 0‖ = 1 := by
  have h := norm_sq_cosMode s 0; simp only [↓reduceIte] at h; nlinarith [norm_nonneg (cosMode s 0)]

/-- Distinct cosine basis modes are orthogonal in `EvenCircleSobolev s`. -/
theorem inner_cosMode_eq_zero (s : ℝ) {j k : ℕ} (hjk : j ≠ k) :
    ⟪cosMode s j, cosMode s k⟫_ℝ = 0 := by
  rw [inner_eq_tsum, ← tsum_zero (α := ℝ) (β := ℤ)]; congr 1 with n
  by_cases hj : n = (j : ℤ) ∨ n = -(j : ℤ)
  · have hk : n ≠ (k : ℤ) ∧ n ≠ -(k : ℤ) := by omega
    simp [realCoeff_cosMode, hk.1, hk.2]
  · push Not at hj; simp [realCoeff_cosMode, hj.1, hj.2]

/-- The `k`-th cosine Fourier coefficient functional on `EvenCircleSobolev s`:
`a.realCoeff 0` for `k = 0`, and `2 * a.realCoeff k` for `k > 0`. -/
def cosCoeffCLM (s : ℝ) (k : ℕ) : EvenCircleSobolev s →L[ℝ] ℝ :=
  if k = 0 then realCoeffCLM 0 else (2 : ℝ) • realCoeffCLM (k : ℤ)

@[simp] theorem cosCoeffCLM_zero (s : ℝ) (a : EvenCircleSobolev s) :
    cosCoeffCLM s 0 a = a.realCoeff 0 := by simp [cosCoeffCLM]

theorem cosCoeffCLM_of_pos (s : ℝ) {k : ℕ} (hk : 0 < k) (a : EvenCircleSobolev s) :
    cosCoeffCLM s k a = 2 * a.realCoeff (k : ℤ) := by simp [cosCoeffCLM, hk.ne']

/-- Biorthogonality of `cosCoeffCLM` and `cosMode`. -/
@[simp] theorem cosCoeffCLM_cosMode (s : ℝ) (j k : ℕ) :
    cosCoeffCLM s j (cosMode s k) = if j = k then 1 else 0 := by
  rcases eq_or_ne j 0 with rfl | hj
  · rcases eq_or_ne k 0 with rfl | hk
    · simp [realCoeff_cosMode]; norm_num
    · have hk' : (0 : ℤ) ≠ k := by omega
      simp [realCoeff_cosMode, hk, hk', hk.symm]
  · rw [cosCoeffCLM_of_pos s (Nat.pos_of_ne_zero hj), realCoeff_cosMode]
    by_cases hjk : j = k
    · subst hjk; have hne : (j : ℤ) ≠ -(j : ℤ) := by omega
      simp only [↓reduceIte, hne]; norm_num
    · have h1 : (j : ℤ) ≠ (k : ℤ) := by omega
      have h2 : (j : ℤ) ≠ -(k : ℤ) := by omega
      simp [hjk, h1, h2]

theorem realCoeff_eq_cosCoeffCLM (a : EvenCircleSobolev s) (n : ℤ) :
    a.realCoeff n = if n = 0 then cosCoeffCLM s 0 a else cosCoeffCLM s n.natAbs a / 2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [ite_eq_right_iff.2 (fun h ↦ absurd h hn), cosCoeffCLM_of_pos s (Int.natAbs_pos.2 hn)]
    rcases Int.natAbs_eq n with h | h
    · rw [← h]; ring
    · have h1 : (n.natAbs : ℤ) = -n := by omega
      rw [h1, realCoeff_neg_arg]; ring

private lemma one_add_sq_pow_le_weight (m k : ℕ) :
    (1 + (k : ℝ) ^ 2) ^ m ≤ weight (2 * (m : ℝ)) (k : ℤ) := by
  rw [weight_def, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg k),
    show (2 : ℝ) * (m : ℝ) = ((2 * m : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith [Nat.cast_nonneg (α := ℝ) k]) m

private lemma weight_le_two_pow_mul_one_add_sq (m k : ℕ) :
    weight (2 * (m : ℝ)) (k : ℤ) ≤ 2 ^ m * (1 + (k : ℝ) ^ 2) ^ m := by
  rw [weight_def, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg k),
    show (2 : ℝ) * (m : ℝ) = ((2 * m : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast, pow_mul, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith [sq_nonneg ((k : ℝ) - 1)]) m

/-- For `m : ℕ`, the `(1 + k^2)^m`-weighted cosine coefficients of `a : EvenCircleSobolev m`
are square-summable. -/
theorem summable_cosCoeff_sq (m : ℕ) (a : EvenCircleSobolev m) :
    Summable fun k : ℕ ↦ (1 + (k : ℝ) ^ 2) ^ m * cosCoeffCLM m k a ^ 2 := by
  have hnat : Summable fun k : ℕ ↦ weight (2 * (m : ℝ)) (k : ℤ) * a.realCoeff (k : ℤ) ^ 2 :=
    (hasSum_norm_sq a).summable.comp_injective Nat.cast_injective
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) (hnat.mul_left 4)
  rcases eq_or_ne k 0 with rfl | hk
  · simp only [CharP.cast_eq_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero, one_pow, one_mul, cosCoeffCLM_zero, weight_zero_right]
    linarith [sq_nonneg (a.realCoeff 0)]
  · rw [cosCoeffCLM_of_pos _ (Nat.pos_of_ne_zero hk)]
    have hpow := one_add_sq_pow_le_weight m k
    calc (1 + (k : ℝ) ^ 2) ^ m * (2 * a.realCoeff k) ^ 2
        = 4 * ((1 + (k : ℝ) ^ 2) ^ m * a.realCoeff k ^ 2) := by ring
      _ ≤ 4 * (weight (2 * (m : ℝ)) k * a.realCoeff k ^ 2) := by gcongr

private lemma hasSum_split_int_nat (f : ℤ → ℝ) (hf : Summable f)
    (heven : ∀ n : ℤ, f (-n) = f n) :
    HasSum (fun k : ℕ ↦ if k = 0 then f 0 else 2 * f k) (∑' n : ℤ, f n) := by
  have hpos : Summable fun k : ℕ ↦ f ((k : ℤ) + 1) := hf.comp_injective fun i j h ↦ by omega
  have hneg : Summable fun k : ℕ ↦ f (-((k : ℤ) + 1)) := hf.comp_injective fun i j h ↦ by omega
  have hsplit := tsum_of_add_one_of_neg_add_one hpos hneg
  have hneg_eq : (∑' k : ℕ, f (-((k : ℤ) + 1))) = ∑' k : ℕ, f ((k : ℤ) + 1) :=
    tsum_congr fun k ↦ heven ((k : ℤ) + 1)
  rw [hneg_eq, add_assoc, add_comm (f 0), ← add_assoc, ← two_mul] at hsplit
  have hval : 2 * ∑' n : ℕ, f ((n : ℤ) + 1) = ∑' n : ℤ, f n - f 0 := by linarith
  have hsum_pos : HasSum (fun k : ℕ ↦ 2 * f ((k : ℤ) + 1)) (∑' n : ℤ, f n - f 0) := by
    rw [← hval, ← tsum_mul_left]; exact (hpos.mul_left 2).hasSum
  have h0 : HasSum (fun k : ℕ ↦ if k = 0 then f 0 else 2 * f (k : ℤ))
      (f 0 + (∑' n : ℤ, f n - f 0)) := by
    rw [← hasSum_nat_add_iff' 1]; simpa [Finset.sum_range_one] using hsum_pos
  simpa using h0

/-- Upper bound of the `(1 + k^2)^m` cosine Hilbert norm by `2 * ‖a‖^2`. -/
theorem tsum_cosCoeff_sq_le (m : ℕ) (a : EvenCircleSobolev m) :
    ∑' k : ℕ, (1 + (k : ℝ) ^ 2) ^ m * cosCoeffCLM m k a ^ 2 ≤ 2 * ‖a‖ ^ 2 := by
  have hsplit := hasSum_split_int_nat _ (hasSum_norm_sq a).summable fun n ↦ by
    rw [weight_neg_right, realCoeff_neg_arg]
  rw [norm_sq_eq_tsum, ← hsplit.tsum_eq, ← tsum_mul_left]
  refine (summable_cosCoeff_sq m a).tsum_le_tsum (fun k ↦ ?_) (hsplit.summable.mul_left 2)
  rcases eq_or_ne k 0 with rfl | hk
  · simp only [CharP.cast_eq_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero, one_pow, one_mul, cosCoeffCLM_zero, ↓reduceIte, weight_zero_right]
    linarith [sq_nonneg (a.realCoeff 0)]
  · simp only [hk, ↓reduceIte, cosCoeffCLM_of_pos _ (Nat.pos_of_ne_zero hk)]
    have hpow := one_add_sq_pow_le_weight m k
    calc (1 + (k : ℝ) ^ 2) ^ m * (2 * a.realCoeff k) ^ 2
        = 4 * ((1 + (k : ℝ) ^ 2) ^ m * a.realCoeff k ^ 2) := by ring
      _ ≤ 4 * (weight (2 * (m : ℝ)) k * a.realCoeff k ^ 2) := by gcongr
      _ = 2 * (2 * (weight (2 * (m : ℝ)) k * a.realCoeff k ^ 2)) := by ring

/-- Lower bound of the `(1 + k^2)^m` cosine Hilbert norm:
`‖a‖^2 ≤ 2^m * ∑ (1 + k^2)^m c_k^2`. -/
theorem norm_sq_le_tsum_cosCoeff_sq (m : ℕ) (a : EvenCircleSobolev m) :
    ‖a‖ ^ 2 ≤ 2 ^ m * ∑' k : ℕ, (1 + (k : ℝ) ^ 2) ^ m * cosCoeffCLM m k a ^ 2 := by
  have hsplit := hasSum_split_int_nat _ (hasSum_norm_sq a).summable fun n ↦ by
    rw [weight_neg_right, realCoeff_neg_arg]
  rw [norm_sq_eq_tsum, ← hsplit.tsum_eq, ← tsum_mul_left]
  refine hsplit.summable.tsum_le_tsum (fun k ↦ ?_) ((summable_cosCoeff_sq m a).mul_left (2 ^ m))
  rcases eq_or_ne k 0 with rfl | hk
  · simp only [↓reduceIte, weight_zero_right, one_mul, CharP.cast_eq_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, one_pow, cosCoeffCLM_zero]
    exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  · simp only [hk, ↓reduceIte, cosCoeffCLM_of_pos _ (Nat.pos_of_ne_zero hk)]
    have hpow := weight_le_two_pow_mul_one_add_sq m k
    have hnn : 0 ≤ 2 ^ m * ((1 + (k : ℝ) ^ 2) ^ m * (2 * a.realCoeff k) ^ 2) := by positivity
    calc 2 * (weight (2 * (m : ℝ)) k * a.realCoeff k ^ 2)
        ≤ 2 * ((2 ^ m * (1 + (k : ℝ) ^ 2) ^ m) * a.realCoeff k ^ 2) := by gcongr
      _ = 2 ^ m * ((1 + (k : ℝ) ^ 2) ^ m * (2 * a.realCoeff k) ^ 2) / 2 := by ring
      _ ≤ 2 ^ m * ((1 + (k : ℝ) ^ 2) ^ m * (2 * a.realCoeff k) ^ 2) := by linarith

private def cosSeqToComplex (fhat : ℕ → ℝ) (n : ℤ) : ℂ :=
  if n = 0 then (fhat 0 : ℂ) else ((fhat n.natAbs / 2 : ℝ) : ℂ)

private lemma memℓp_ofCosCoeffs (m : ℕ) (fhat : ℕ → ℝ)
    (hsum : Summable fun k : ℕ ↦ (1 + (k : ℝ) ^ 2) ^ m * fhat k ^ 2) :
    Memℓp (fun n : ℤ ↦ weight m n • cosSeqToComplex fhat n) 2 := by
  rw [memℓp_weight_smul_iff]
  have hbound : ∀ n : ℤ, (weight (m : ℝ) n * ‖cosSeqToComplex fhat n‖) ^ 2 ≤
      2 ^ m * ((1 + (n.natAbs : ℝ) ^ 2) ^ m * fhat n.natAbs ^ 2) := by
    intro n; rcases eq_or_ne n 0 with rfl | hn
    · simp only [cosSeqToComplex, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs,
        weight_zero_right, one_mul, sq_abs, Int.natAbs_zero, CharP.cast_eq_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, one_pow]
      exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
    · have hw : weight (2 * (m : ℝ)) n = weight (m : ℝ) n ^ 2 := by rw [sq, ← weight_add, two_mul]
      have hpow := weight_le_two_pow_mul_one_add_sq m n.natAbs
      have hw_eq : weight (2 * (m : ℝ)) n = weight (2 * (m : ℝ)) (n.natAbs : ℤ) := by
        simp [weight_def]
      rw [mul_pow, ← hw, hw_eq]
      simp only [cosSeqToComplex, hn, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hnn : 0 ≤ 2 ^ m * ((1 + (n.natAbs : ℝ) ^ 2) ^ m * fhat n.natAbs ^ 2) := by positivity
      calc weight (2 * (m : ℝ)) (n.natAbs : ℤ) * (fhat n.natAbs / 2) ^ 2
          ≤ (2 ^ m * (1 + (n.natAbs : ℝ) ^ 2) ^ m) * (fhat n.natAbs / 2) ^ 2 := by gcongr
        _ = (2 ^ m * ((1 + (n.natAbs : ℝ) ^ 2) ^ m * fhat n.natAbs ^ 2)) / 4 := by ring
        _ ≤ 2 ^ m * ((1 + (n.natAbs : ℝ) ^ 2) ^ m * fhat n.natAbs ^ 2) := by linarith
  exact Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hbound <| Summable.of_nat_of_neg
    (by simpa [Int.natAbs_natCast] using hsum.mul_left (2 ^ m))
    (by simpa [Int.natAbs_neg, Int.natAbs_natCast] using hsum.mul_left (2 ^ m))

/-- Fourier cosine synthesis: builds an element of `EvenCircleSobolev m` from square-summable
cosine coefficients `(1 + k^2)^m fhat(k)^2`. -/
def ofCosCoeffs (m : ℕ) (fhat : ℕ → ℝ)
    (hsum : Summable fun k : ℕ ↦ (1 + (k : ℝ) ^ 2) ^ m * fhat k ^ 2) :
    EvenCircleSobolev m where
  toCircleSobolev := ⟨cosSeqToComplex fhat, memℓp_ofCosCoeffs m fhat hsum⟩
  im_coeff_eq_zero n := by
    change (cosSeqToComplex fhat n).im = 0; simp only [cosSeqToComplex]; split_ifs <;> simp
  coeff_neg n := by
    change cosSeqToComplex fhat (-n) = cosSeqToComplex fhat n; simp [cosSeqToComplex]

@[simp] theorem cosCoeffCLM_ofCosCoeffs (m : ℕ) (fhat : ℕ → ℝ)
    (hsum : Summable fun k : ℕ ↦ (1 + (k : ℝ) ^ 2) ^ m * fhat k ^ 2) (k : ℕ) :
    cosCoeffCLM m k (ofCosCoeffs m fhat hsum) = fhat k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [ofCosCoeffs, realCoeff_def, cosSeqToComplex]
  · rw [cosCoeffCLM_of_pos _ (Nat.pos_of_ne_zero hk)]
    simp only [ofCosCoeffs, realCoeff_def, cosSeqToComplex, Int.natCast_eq_zero, hk, ↓reduceIte,
      Complex.ofReal_re, Int.natAbs_natCast]; ring

@[simp] theorem ofCosCoeffs_cosCoeff (m : ℕ) (a : EvenCircleSobolev m) :
    ofCosCoeffs m (fun k ↦ cosCoeffCLM m k a) (summable_cosCoeff_sq m a) = a := by
  refine ext_realCoeff fun n ↦ ?_; rw [realCoeff_eq_cosCoeffCLM a n]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [ofCosCoeffs, realCoeff_def, cosSeqToComplex]
  · simp [ofCosCoeffs, realCoeff_def, cosSeqToComplex, hn,
      cosCoeffCLM_of_pos _ (Int.natAbs_pos.2 hn)]

private lemma toℓ2ₗ_cosCoeff_smul_cosMode (s : ℝ) (a : EvenCircleSobolev s) (k : ℕ) :
    toℓ2ₗ (cosCoeffCLM s k a • cosMode s k) =
      (lp.single 2 (k : ℤ) (toℓ2ₗ a (k : ℤ)) +
        lp.single 2 (-(k : ℤ)) (toℓ2ₗ a (-(k : ℤ)))) +
        (if k = 0 then -lp.single 2 0 (toℓ2ₗ a 0) else 0) := by
  refine lp.ext <| funext fun n ↦ ?_
  simp only [FunLike.coe_add, Pi.add_apply, toℓ2ₗ_apply, realCoeff_smul,
    realCoeff_cosMode, lp.coeFn_single, Pi.single_apply]
  rcases eq_or_ne k 0 with rfl | hk
  · rcases eq_or_ne n 0 with rfl | hn
    · simp only [↓reduceIte, cosCoeffCLM_zero, Nat.cast_zero, neg_zero, FunLike.coe_neg,
        Pi.neg_apply, lp.coeFn_single, Pi.single_apply]; ring
    · simp [hn]
  · simp only [hk, ↓reduceIte, cosCoeffCLM_of_pos s (Nat.pos_of_ne_zero hk)]
    rcases eq_or_ne n (k : ℤ) with rfl | h1
    · have hne : (k : ℤ) ≠ -(k : ℤ) := by omega
      simp only [↓reduceIte, hne, FunLike.coe_zero, Pi.zero_apply, add_zero]; ring
    · rcases eq_or_ne n (-(k : ℤ)) with rfl | h2
      · simp only [↓reduceIte, h1, FunLike.coe_zero, Pi.zero_apply, add_zero, realCoeff_neg_arg,
          weight_neg_right]; ring
      · simp [h1, h2]

/-- Every `a : EvenCircleSobolev s` is the unconditional sum of its cosine Fourier series. -/
theorem hasSum_cosMode (a : EvenCircleSobolev s) :
    HasSum (fun k : ℕ ↦ cosCoeffCLM s k a • cosMode s k) a := by
  have hlp := (lp.hasSum_single (E := fun _ : ℤ ↦ ℝ) (p := 2) (by norm_num) (toℓ2ₗ a)).nat_add_neg
  have hsum_lp : HasSum (fun k : ℕ ↦ toℓ2ₗ (cosCoeffCLM s k a • cosMode s k)) (toℓ2ₗ a) := by
    have hadd := hlp.add (hasSum_ite_eq (0 : ℕ) (-lp.single (E := fun _ : ℤ ↦ ℝ) 2 0 (toℓ2ₗ a 0)))
    rw [add_assoc, add_neg_cancel, add_zero] at hadd
    exact hadd.congr_fun fun k ↦ toℓ2ₗ_cosCoeff_smul_cosMode s a k
  rw [HasSum]
  refine tendsto_iff_norm_sub_tendsto_zero.2
    ((tendsto_iff_norm_sub_tendsto_zero.1 hsum_lp).congr fun S ↦ ?_)
  rw [← map_sum, ← map_sub]
  rfl

end CosineBasis

/-! ### Part 5: Inclusions, spectral multipliers, derivatives, and biharmonic equivalence -/

section Operators

/-- Continuous inclusion `EvenCircleSobolev s →L[ℝ] EvenCircleSobolev t` for `t ≤ s`. -/
def inclusion (h : t ≤ s) : EvenCircleSobolev s →L[ℝ] EvenCircleSobolev t :=
  LinearMap.mkContinuous
    { toFun a :=
        let ha := isEvenReal_inclusion h a.isEvenReal_toCircleSobolev
        ⟨CircleSobolev.inclusion h a.toCircleSobolev, ha.im_coeff_eq_zero, ha.coeff_neg⟩
      map_add' _ _ := toCircleSobolev_injective (by simp)
      map_smul' r a := toCircleSobolev_injective (by
        simp only [toCircleSobolev_smul, ← algebraMap_smul ℂ r, RingHom.id_apply]
        exact map_smul (CircleSobolev.inclusion h) _ a.toCircleSobolev) }
    1 fun a ↦ by
      rw [one_mul, ← norm_toCircleSobolev, ← norm_toCircleSobolev a]
      exact CircleSobolev.norm_inclusion_le h a.toCircleSobolev

@[simp] theorem toCircleSobolev_inclusion (h : t ≤ s) (a : EvenCircleSobolev s) :
    (inclusion h a).toCircleSobolev = CircleSobolev.inclusion h a.toCircleSobolev := (rfl)

@[simp] theorem realCoeff_inclusion (h : t ≤ s) (a : EvenCircleSobolev s) (n : ℤ) :
    (inclusion h a).realCoeff n = a.realCoeff n := by simp [realCoeff_def]

@[simp] theorem inclusion_refl (a : EvenCircleSobolev s) : inclusion le_rfl a = a :=
  ext_realCoeff fun _ ↦ by simp

@[simp] theorem inclusion_inclusion {u : ℝ} (h₁ : u ≤ t) (h₂ : t ≤ s) (a : EvenCircleSobolev s) :
    inclusion h₁ (inclusion h₂ a) = inclusion (h₁.trans h₂) a := ext_realCoeff fun _ ↦ by simp

@[simp] theorem inclusion_cosMode (h : t ≤ s) (k : ℕ) : inclusion h (cosMode s k) = cosMode t k :=
  ext_realCoeff fun _ ↦ by simp

@[simp] theorem cosCoeffCLM_inclusion (h : t ≤ s) (k : ℕ) (a : EvenCircleSobolev s) :
    cosCoeffCLM t k (inclusion h a) = cosCoeffCLM s k a := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · simp [cosCoeffCLM_of_pos, Nat.pos_of_ne_zero hk]

/-- `inclusion h` is injective. -/
theorem inclusion_injective (h : t ≤ s) :
    Function.Injective (inclusion h : EvenCircleSobolev s → EvenCircleSobolev t) :=
  fun _ _ hab ↦ ext_realCoeff fun n ↦ by simpa using congrArg (fun x ↦ x.realCoeff n) hab

/-- `inclusion h` is contractive. -/
theorem norm_inclusion_le (h : t ≤ s) (a : EvenCircleSobolev s) : ‖inclusion h a‖ ≤ ‖a‖ := by
  rw [← norm_toCircleSobolev, ← norm_toCircleSobolev a, toCircleSobolev_inclusion]
  exact CircleSobolev.norm_inclusion_le h a.toCircleSobolev

private lemma memℓp_multiplier {s₁ s₂ : ℝ} (σ : ℤ → ℝ) {C : ℝ}
    (hBound : ∀ n : ℤ, weight s₂ n * |σ n| ≤ C * weight s₁ n) (a : EvenCircleSobolev s₁) :
    Memℓp (fun n : ℤ ↦ weight s₂ n • ((σ n : ℂ) * a.toCircleSobolev.coeff n)) 2 := by
  refine memℓp_of_forall_le (C := C) (a := a.toCircleSobolev) fun n ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc]
  calc weight s₂ n * |σ n| * ‖a.toCircleSobolev.coeff n‖
      ≤ (C * weight s₁ n) * ‖a.toCircleSobolev.coeff n‖ :=
        mul_le_mul_of_nonneg_right (hBound n) (norm_nonneg _)
    _ = C * (weight s₁ n * ‖a.toCircleSobolev.coeff n‖) := by ring

/-- General real-even spectral multiplier `EvenCircleSobolev s₁ →L[ℝ] EvenCircleSobolev s₂`
multiplying the `n`-th Fourier coefficient by `σ n`. -/
def multiplierCLM {s₁ s₂ : ℝ} (σ : ℤ → ℝ) (hEven : ∀ n, σ (-n) = σ n)
    {C : ℝ} (hBound : ∀ n, weight s₂ n * |σ n| ≤ C * weight s₁ n) :
    EvenCircleSobolev s₁ →L[ℝ] EvenCircleSobolev s₂ :=
  LinearMap.mkContinuous
    { toFun a :=
        { toCircleSobolev := ⟨fun n ↦ (σ n : ℂ) * a.toCircleSobolev.coeff n,
            memℓp_multiplier σ hBound a⟩
          im_coeff_eq_zero n := by
            dsimp only; rw [← a.ofReal_realCoeff, ← Complex.ofReal_mul, Complex.ofReal_im]
          coeff_neg n := by dsimp only; simp only [hEven n, a.coeff_neg] }
      map_add' a b := ext_realCoeff fun n ↦ by
        simp only [realCoeff_def, toCircleSobolev_add, coeff_add, Pi.add_apply]
        rw [← a.ofReal_realCoeff, ← b.ofReal_realCoeff, mul_add, ← Complex.ofReal_mul,
          ← Complex.ofReal_mul, Complex.add_re, Complex.ofReal_re, Complex.ofReal_re]
      map_smul' r a := ext_realCoeff fun n ↦ by
        simp only [realCoeff_def, toCircleSobolev_smul, coeff_real_smul, Pi.smul_apply,
          Complex.real_smul, RingHom.id_apply]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring }
    C fun a ↦ by
      refine norm_le_of_forall_le fun n ↦ ?_
      change weight s₂ n * |((σ n : ℂ) * a.toCircleSobolev.coeff n).re| ≤
        C * (weight s₁ n * |a.realCoeff n|)
      rw [← a.ofReal_realCoeff, ← Complex.ofReal_mul, Complex.ofReal_re, abs_mul, ← mul_assoc]
      calc weight s₂ n * |σ n| * |a.realCoeff n|
          ≤ (C * weight s₁ n) * |a.realCoeff n| :=
            mul_le_mul_of_nonneg_right (hBound n) (abs_nonneg _)
        _ = C * (weight s₁ n * |a.realCoeff n|) := by ring

@[simp] theorem realCoeff_multiplierCLM {s₁ s₂ : ℝ} (σ : ℤ → ℝ) (hEven : ∀ n, σ (-n) = σ n)
    {C : ℝ} (hBound : ∀ n, weight s₂ n * |σ n| ≤ C * weight s₁ n)
    (a : EvenCircleSobolev s₁) (n : ℤ) :
    (multiplierCLM σ hEven hBound a).realCoeff n = σ n * a.realCoeff n := by
  change ((σ n : ℂ) * a.toCircleSobolev.coeff n).re = σ n * a.realCoeff n
  rw [← a.ofReal_realCoeff, ← Complex.ofReal_mul, Complex.ofReal_re]

@[simp] theorem cosCoeffCLM_multiplierCLM {s₁ s₂ : ℝ} (σ : ℤ → ℝ) (hEven : ∀ n, σ (-n) = σ n)
    {C : ℝ} (hBound : ∀ n, weight s₂ n * |σ n| ≤ C * weight s₁ n)
    (a : EvenCircleSobolev s₁) (k : ℕ) :
    cosCoeffCLM s₂ k (multiplierCLM σ hEven hBound a) = σ (k : ℤ) * cosCoeffCLM s₁ k a := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · simp [cosCoeffCLM_of_pos, Nat.pos_of_ne_zero hk, mul_left_comm]

private lemma coeff_derivative_twice (T : ℝ) [Fact (0 < T)] (h : s + 2 ≤ t)
    (a : EvenCircleSobolev t) (n : ℤ) :
    (derivative T (le_refl (s + 1))
      (derivative T (by linarith : (s + 1) + 1 ≤ t) a.toCircleSobolev)).coeff n =
      ((-(2 * π * (n : ℝ) / T) ^ 2 * a.realCoeff n : ℝ) : ℂ) := by
  simp only [coeff_derivative, smul_eq_mul, ← a.ofReal_realCoeff]
  have hsq : Complex.I ^ 2 = -1 := Complex.I_sq
  push_cast
  ring_nf
  rw [hsq]
  ring

/-- Second derivative operator `EvenCircleSobolev t →L[ℝ] EvenCircleSobolev s` (`s + 2 ≤ t`) on
the circle of circumference `T`, restricting `CircleSobolev.derivative` applied twice and
multiplying the `n`-th coefficient by `-(2πn/T)^2`. -/
def secondDeriv (T : ℝ) [hT : Fact (0 < T)] (h : s + 2 ≤ t) :
    EvenCircleSobolev t →L[ℝ] EvenCircleSobolev s :=
  LinearMap.mkContinuous
    { toFun a :=
        ⟨derivative T (le_refl (s + 1))
          (derivative T (by linarith : (s + 1) + 1 ≤ t) a.toCircleSobolev),
         fun n ↦ by rw [coeff_derivative_twice T h, Complex.ofReal_im],
         fun n ↦ by
           rw [coeff_derivative_twice T h, coeff_derivative_twice T h, a.realCoeff_neg_arg]
           push_cast; ring⟩
      map_add' a b := EvenCircleSobolev.ext <| by simp
      map_smul' r a := EvenCircleSobolev.ext <| by
        simp only [RingHom.id_apply, toCircleSobolev_smul,
          ContinuousLinearMap.map_smul_of_tower] }
    ((2 * π / T) ^ 2) fun a ↦ by
      have hc : 0 ≤ 2 * π / T := div_nonneg Real.two_pi_pos.le hT.out.le
      rw [← norm_toCircleSobolev]
      change ‖derivative T (le_refl (s + 1))
          (derivative T (by linarith : (s + 1) + 1 ≤ t) a.toCircleSobolev)‖ ≤
        (2 * π / T) ^ 2 * ‖a‖
      calc ‖derivative T (le_refl (s + 1))
              (derivative T (by linarith : (s + 1) + 1 ≤ t) a.toCircleSobolev)‖
          ≤ 2 * π / T * ‖derivative T (by linarith : (s + 1) + 1 ≤ t) a.toCircleSobolev‖ :=
            norm_derivative_le T _ _
        _ ≤ 2 * π / T * (2 * π / T * ‖a.toCircleSobolev‖) :=
            mul_le_mul_of_nonneg_left (norm_derivative_le T _ _) hc
        _ = (2 * π / T) ^ 2 * ‖a‖ := by rw [norm_toCircleSobolev]; ring

/-- On the ambient space `CircleSobolev`, `secondDeriv` is `derivative` applied twice. -/
theorem toCircleSobolev_secondDeriv (T : ℝ) [Fact (0 < T)] (h : s + 2 ≤ t)
    (a : EvenCircleSobolev t) :
    (secondDeriv T h a).toCircleSobolev =
      derivative T (le_refl (s + 1))
        (derivative T (by linarith : (s + 1) + 1 ≤ t) a.toCircleSobolev) :=
  (rfl)

@[simp] theorem realCoeff_secondDeriv (T : ℝ) [Fact (0 < T)] (h : s + 2 ≤ t)
    (a : EvenCircleSobolev t) (n : ℤ) :
    (secondDeriv T h a).realCoeff n = -(2 * π * (n : ℝ) / T) ^ 2 * a.realCoeff n := by
  rw [realCoeff_def, toCircleSobolev_secondDeriv, coeff_derivative_twice T h, Complex.ofReal_re]

/-- Fourth derivative operator `EvenCircleSobolev t →L[ℝ] EvenCircleSobolev s` (`s + 4 ≤ t`) on
the circle of circumference `T`, composing `secondDeriv` with itself and multiplying the `n`-th
coefficient by `(2πn/T)^4`. -/
def fourthDeriv (T : ℝ) [Fact (0 < T)] (h : s + 4 ≤ t) :
    EvenCircleSobolev t →L[ℝ] EvenCircleSobolev s :=
  (secondDeriv T (le_refl (s + 2))).comp (secondDeriv T (by linarith : (s + 2) + 2 ≤ t))

/-- `fourthDeriv` is the composition of `secondDeriv` with itself. -/
theorem fourthDeriv_eq_secondDeriv_comp (T : ℝ) [Fact (0 < T)] (h : s + 4 ≤ t)
    (a : EvenCircleSobolev t) :
    fourthDeriv T h a =
      secondDeriv T (le_refl (s + 2)) (secondDeriv T (by linarith : (s + 2) + 2 ≤ t) a) :=
  (rfl)

@[simp] theorem realCoeff_fourthDeriv (T : ℝ) [Fact (0 < T)] (h : s + 4 ≤ t)
    (a : EvenCircleSobolev t) (n : ℤ) :
    (fourthDeriv T h a).realCoeff n = (2 * π * (n : ℝ) / T) ^ 4 * a.realCoeff n := by
  rw [fourthDeriv_eq_secondDeriv_comp, realCoeff_secondDeriv, realCoeff_secondDeriv]; ring

@[simp] theorem secondDeriv_cosMode_two_pi (h : s + 2 ≤ t) (k : ℕ) :
    secondDeriv (2 * π) h (cosMode t k) = -((k : ℝ) ^ 2 • cosMode s k) := by
  refine ext_realCoeff fun n ↦ ?_
  simp only [realCoeff_secondDeriv, realCoeff_neg, realCoeff_smul, realCoeff_cosMode]
  have hpi : 2 * π ≠ 0 := Real.two_pi_pos.ne'
  rw [show 2 * π * (n : ℝ) / (2 * π) = (n : ℝ) by field_simp]
  rcases eq_or_ne n (k : ℤ) with rfl | h1
  · simp
  · rcases eq_or_ne n (-(k : ℤ)) with rfl | h2
    · simp [h1]
    · simp [h1, h2]

@[simp] theorem fourthDeriv_cosMode_two_pi (h : s + 4 ≤ t) (k : ℕ) :
    fourthDeriv (2 * π) h (cosMode t k) = (k : ℝ) ^ 4 • cosMode s k := by
  refine ext_realCoeff fun n ↦ ?_
  simp only [realCoeff_fourthDeriv, realCoeff_smul, realCoeff_cosMode]
  have hpi : 2 * π ≠ 0 := Real.two_pi_pos.ne'
  rw [show 2 * π * (n : ℝ) / (2 * π) = (n : ℝ) by field_simp]
  rcases eq_or_ne n (k : ℤ) with rfl | h1
  · simp
  · rcases eq_or_ne n (-(k : ℤ)) with rfl | h2
    · simp [h1]; ring
    · simp [h1, h2]

private lemma one_add_abs_pow_four_le (n : ℤ) :
    (1 + |(n : ℝ)|) ^ 4 ≤ 8 * (1 + (n : ℝ) ^ 4) := by
  have hx : 0 ≤ |(n : ℝ)| := abs_nonneg _
  have h1 : (1 + |(n : ℝ)|) ^ 2 ≤ 2 * (1 + |(n : ℝ)| ^ 2) := by
    nlinarith [sq_nonneg (1 - |(n : ℝ)|)]
  have h2 : (1 + |(n : ℝ)| ^ 2) ^ 2 ≤ 2 * (1 + |(n : ℝ)| ^ 4) := by
    nlinarith [sq_nonneg (1 - |(n : ℝ)| ^ 2)]
  have h4 : |(n : ℝ)| ^ 4 = (n : ℝ) ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
  rw [← h4, show (1 + |(n : ℝ)|) ^ 4 = ((1 + |(n : ℝ)|) ^ 2) ^ 2 by ring]
  calc ((1 + |(n : ℝ)|) ^ 2) ^ 2 ≤ (2 * (1 + |(n : ℝ)| ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1 2
    _ = 4 * (1 + |(n : ℝ)| ^ 2) ^ 2 := by ring
    _ ≤ 4 * (2 * (1 + |(n : ℝ)| ^ 4)) := by gcongr
    _ = 8 * (1 + |(n : ℝ)| ^ 4) := by ring

/-- Shifted biharmonic isomorphism `1 + β ∂⁴`, `EvenCircleSobolev (s + 4) ≃L[ℝ] EvenCircleSobolev s`
for `β > 0` on the `2π`-circle, multiplying the `n`-th coefficient by `1 + β n^4`. -/
def shiftBiharmonicEquiv (β : ℝ) (hβ : 0 < β) (s : ℝ) :
    EvenCircleSobolev (s + 4) ≃L[ℝ] EvenCircleSobolev s :=
  let fwd : EvenCircleSobolev (s + 4) →L[ℝ] EvenCircleSobolev s :=
    inclusion (by linarith) + β • fourthDeriv (2 * π) le_rfl
  let inv : EvenCircleSobolev s →L[ℝ] EvenCircleSobolev (s + 4) :=
    multiplierCLM (fun n : ℤ ↦ (1 + β * (n : ℝ) ^ 4)⁻¹)
      (fun n ↦ by push_cast; ring) (C := (8 : ℝ) / min 1 β) fun n ↦ by
        have hpos : 0 < 1 + β * (n : ℝ) ^ 4 := by positivity
        have hm : 0 < min 1 β := lt_min one_pos hβ
        have hlow : min 1 β * (1 + (n : ℝ) ^ 4) ≤ 1 + β * (n : ℝ) ^ 4 := by
          have h1 : min 1 β * 1 ≤ 1 := by linarith [min_le_left (1 : ℝ) β]
          have h2 : min 1 β * (n : ℝ) ^ 4 ≤ β * (n : ℝ) ^ 4 :=
            mul_le_mul_of_nonneg_right (min_le_right 1 β) (by positivity)
          linarith
        rw [abs_of_pos (inv_pos.2 hpos), weight_add, weight_def (4 : ℝ),
          show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_assoc,
          mul_comm (8 / min 1 β)]
        refine mul_le_mul_of_nonneg_left ?_ (weight_nonneg s n)
        rw [mul_inv_le_iff₀ hpos]
        calc (1 + |(n : ℝ)|) ^ 4 ≤ 8 * (1 + (n : ℝ) ^ 4) := one_add_abs_pow_four_le n
          _ = (8 / min 1 β) * (min 1 β * (1 + (n : ℝ) ^ 4)) := by field_simp [hm.ne']
          _ ≤ (8 / min 1 β) * (1 + β * (n : ℝ) ^ 4) := by gcongr
  ContinuousLinearEquiv.ofContinuousLinearMap fwd inv
    (ContinuousLinearMap.ext fun b ↦ ext_realCoeff fun n ↦ by
      have hpi : 2 * π ≠ 0 := Real.two_pi_pos.ne'
      have hpos : 1 + β * (n : ℝ) ^ 4 ≠ 0 := by positivity
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, fwd, inv, add_apply,
        smul_apply, realCoeff_add, realCoeff_inclusion, realCoeff_smul, realCoeff_fourthDeriv,
        realCoeff_multiplierCLM]
      rw [show 2 * π * (n : ℝ) / (2 * π) = (n : ℝ) by field_simp]; field_simp [hpos])
    (ContinuousLinearMap.ext fun a ↦ ext_realCoeff fun n ↦ by
      have hpi : 2 * π ≠ 0 := Real.two_pi_pos.ne'
      have hpos : 1 + β * (n : ℝ) ^ 4 ≠ 0 := by positivity
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, fwd, inv, add_apply,
        smul_apply, realCoeff_add, realCoeff_inclusion, realCoeff_smul, realCoeff_fourthDeriv,
        realCoeff_multiplierCLM]
      rw [show 2 * π * (n : ℝ) / (2 * π) = (n : ℝ) by field_simp]; field_simp [hpos])

theorem shiftBiharmonicEquiv_apply (β : ℝ) (hβ : 0 < β) (s : ℝ)
    (a : EvenCircleSobolev (s + 4)) :
    shiftBiharmonicEquiv β hβ s a =
      inclusion (by linarith) a + β • fourthDeriv (2 * π) le_rfl a := (rfl)

@[simp] theorem realCoeff_shiftBiharmonicEquiv (β : ℝ) (hβ : 0 < β) (s : ℝ)
    (a : EvenCircleSobolev (s + 4)) (n : ℤ) :
    (shiftBiharmonicEquiv β hβ s a).realCoeff n = (1 + β * (n : ℝ) ^ 4) * a.realCoeff n := by
  have hpi : 2 * π ≠ 0 := Real.two_pi_pos.ne'
  rw [shiftBiharmonicEquiv_apply]
  simp only [realCoeff_add, realCoeff_inclusion, realCoeff_smul, realCoeff_fourthDeriv]
  rw [show 2 * π * (n : ℝ) / (2 * π) = (n : ℝ) by field_simp]; ring

@[simp] theorem realCoeff_shiftBiharmonicEquiv_symm (β : ℝ) (hβ : 0 < β) (s : ℝ)
    (b : EvenCircleSobolev s) (n : ℤ) :
    ((shiftBiharmonicEquiv β hβ s).symm b).realCoeff n =
      (1 + β * (n : ℝ) ^ 4)⁻¹ * b.realCoeff n := by
  have hpos : 1 + β * (n : ℝ) ^ 4 ≠ 0 := by positivity
  have hb := congrArg (fun x : EvenCircleSobolev s ↦ x.realCoeff n)
    ((shiftBiharmonicEquiv β hβ s).apply_symm_apply b)
  rw [realCoeff_shiftBiharmonicEquiv] at hb; rw [← hb]; field_simp [hpos]

@[simp] theorem cosCoeffCLM_shiftBiharmonicEquiv (β : ℝ) (hβ : 0 < β) (s : ℝ) (k : ℕ)
    (a : EvenCircleSobolev (s + 4)) :
    cosCoeffCLM s k (shiftBiharmonicEquiv β hβ s a) =
      (1 + β * (k : ℝ) ^ 4) * cosCoeffCLM (s + 4) k a := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · simp [cosCoeffCLM_of_pos, Nat.pos_of_ne_zero hk, mul_left_comm]

@[simp] theorem cosCoeffCLM_shiftBiharmonicEquiv_symm (β : ℝ) (hβ : 0 < β) (s : ℝ) (k : ℕ)
    (b : EvenCircleSobolev s) :
    cosCoeffCLM (s + 4) k ((shiftBiharmonicEquiv β hβ s).symm b) =
      (1 + β * (k : ℝ) ^ 4)⁻¹ * cosCoeffCLM s k b := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · simp [cosCoeffCLM_of_pos, Nat.pos_of_ne_zero hk, mul_left_comm]

end Operators

/-! ### Part 6: Continuous representatives, integral identities, and smoothness bridges -/

section ContinuousRepresentative

variable (T : ℝ) [hT : Fact (0 < T)]

/-- For `s > 1 / 2`, the continuous real-valued representative on `AddCircle T` of an element
of `EvenCircleSobolev s`. -/
def toRealContinuousMap (hs : 1 / 2 < s) : EvenCircleSobolev s →L[ℝ] C(AddCircle T, ℝ) :=
  (Complex.reCLM.compLeftContinuous ℝ (AddCircle T)).comp
    (((CircleSobolev.toContinuousMap T hs).restrictScalars ℝ).comp toCircleSobolevCLM)

theorem toRealContinuousMap_apply (hs : 1 / 2 < s) (a : EvenCircleSobolev s) (x : AddCircle T) :
    toRealContinuousMap T hs a x = (CircleSobolev.toContinuousMap T hs a.toCircleSobolev x).re :=
  (rfl)

private theorem star_toContinuousMap_eq (hs : 1 / 2 < s) (a : EvenCircleSobolev s)
    (x : AddCircle T) :
    star (CircleSobolev.toContinuousMap T hs a.toCircleSobolev x) =
      CircleSobolev.toContinuousMap T hs a.toCircleSobolev x := by
  rw [toContinuousMap_apply]
  have hsum : HasSum (fun k : ℤ ↦ fourier k x • a.toCircleSobolev.coeff k)
      (∑' k : ℤ, fourier k x • a.toCircleSobolev.coeff k) :=
    ((summable_norm_coeff hs a.toCircleSobolev).of_norm_bounded fun k ↦ by
      rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul]).hasSum
  have hneg := (Equiv.neg ℤ).hasSum_iff.2 (hsum.mapL (Complex.conjCLE : ℂ →L[ℝ] ℂ))
  refine (hneg.congr_fun fun k ↦ ?_).tsum_eq.symm
  simp only [Equiv.neg_apply, Function.comp_apply, smul_eq_mul, ContinuousLinearEquiv.coe_coe,
    Complex.conjCLE_apply, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, fourier_neg]
  rw [← a.ofReal_realCoeff k, ← a.ofReal_realCoeff (-k), a.realCoeff_neg_arg, Complex.conj_ofReal]

@[simp] theorem ofReal_toRealContinuousMap (hs : 1 / 2 < s) (a : EvenCircleSobolev s)
    (x : AddCircle T) :
    (toRealContinuousMap T hs a x : ℂ) =
      CircleSobolev.toContinuousMap T hs a.toCircleSobolev x := by
  rw [toRealContinuousMap_apply]
  exact Complex.ext rfl (Complex.conj_eq_iff_im.1 (star_toContinuousMap_eq T hs a x)).symm

/-- `toRealContinuousMap T hs` is injective. -/
theorem toRealContinuousMap_injective (hs : 1 / 2 < s) :
    Function.Injective (toRealContinuousMap T hs : EvenCircleSobolev s → C(AddCircle T, ℝ)) := by
  intro a b hab
  refine toCircleSobolev_injective (CircleSobolev.toContinuousMap_injective T hs
    (ContinuousMap.ext fun x ↦ ?_))
  rw [← a.ofReal_toRealContinuousMap T hs, hab, b.ofReal_toRealContinuousMap T hs]

/-- Uniform bound on `toRealContinuousMap T hs a`. -/
theorem norm_toRealContinuousMap_le (hs : 1 / 2 < s) (a : EvenCircleSobolev s) :
    ‖toRealContinuousMap T hs a‖ ≤ √(∑' n, weight (-(2 * s)) n) * ‖a‖ := by
  rw [ContinuousMap.norm_le _ (by positivity)]; intro x
  rw [← Complex.norm_real, ofReal_toRealContinuousMap]
  calc ‖CircleSobolev.toContinuousMap T hs a.toCircleSobolev x‖
      ≤ ‖CircleSobolev.toContinuousMap T hs a.toCircleSobolev‖ := ContinuousMap.norm_coe_le_norm _ x
    _ ≤ √(∑' n, weight (-(2 * s)) n) * ‖a.toCircleSobolev‖ :=
        CircleSobolev.norm_toContinuousMap_le T hs a.toCircleSobolev
    _ = √(∑' n, weight (-(2 * s)) n) * ‖a‖ := by rw [norm_toCircleSobolev]

@[simp] theorem toRealContinuousMap_inclusion (ht : 1 / 2 < t) (h : t ≤ s)
    (a : EvenCircleSobolev s) :
    toRealContinuousMap T ht (inclusion h a) = toRealContinuousMap T (ht.trans_le h) a := by
  ext x; simp [toRealContinuousMap_apply]

@[simp] theorem toRealContinuousMap_one [hs : Fact (1 / 2 < s)] :
    toRealContinuousMap T hs.out (1 : EvenCircleSobolev s) = 1 := by
  ext x; simp [toRealContinuousMap_apply]

@[simp] theorem toRealContinuousMap_mul [hs : Fact (1 / 2 < s)] (a b : EvenCircleSobolev s) :
    toRealContinuousMap T hs.out (a * b) =
      toRealContinuousMap T hs.out a * toRealContinuousMap T hs.out b := by
  ext x
  rw [toRealContinuousMap_apply, toCircleSobolev_mul, CircleSobolev.toContinuousMap_mul,
    mul_apply, mul_apply,
    ← a.ofReal_toRealContinuousMap T hs.out x, ← b.ofReal_toRealContinuousMap T hs.out x,
    ← Complex.ofReal_mul, Complex.ofReal_re]

/-- For `s > 1 / 2`, `toRealContinuousMap` as an `ℝ`-algebra homomorphism
`EvenCircleSobolev s →ₐ[ℝ] C(AddCircle T, ℝ)`. -/
def toRealContinuousMapAlgHom [hs : Fact (1 / 2 < s)] :
    EvenCircleSobolev s →ₐ[ℝ] C(AddCircle T, ℝ) :=
  AlgHom.ofLinearMap (toRealContinuousMap T hs.out).toLinearMap (toRealContinuousMap_one T)
    (toRealContinuousMap_mul T)

@[simp] theorem coe_toRealContinuousMapAlgHom [hs : Fact (1 / 2 < s)] :
    ⇑(toRealContinuousMapAlgHom (s := s) T) = toRealContinuousMap T hs.out := (rfl)

/-- On the `2π`-circle, `cosMode s k` represents `x ↦ Real.cos (k * x)`. -/
theorem toRealContinuousMap_cosMode (hs : 1 / 2 < s) (k : ℕ) (x : ℝ) :
    toRealContinuousMap (2 * π) hs (cosMode s k) (x : AddCircle (2 * π)) =
      Real.cos ((k : ℝ) * x) := by
  rw [toRealContinuousMap_apply,
    show (cosMode s k).toCircleSobolev =
      (1 / 2 : ℂ) • single (k : ℤ) 1 + (1 / 2 : ℂ) • single (-(k : ℤ)) 1 from rfl]
  simp only [map_add, map_smul, CircleSobolev.toContinuousMap_single, add_apply,
    smul_apply, smul_eq_mul]
  have hre : (fourier (T := 2 * π) (k : ℤ) (x : AddCircle (2 * π))).re =
      Real.cos ((k : ℝ) * x) := by
    have hpi : (2 * (π : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
    rw [fourier_coe_apply, Complex.ofReal_mul, Complex.ofReal_ofNat,
      show (2 * (π : ℂ) * Complex.I * ((k : ℤ) : ℂ) * x / (2 * π)) =
        (((k : ℝ) * x : ℝ) : ℂ) * Complex.I by push_cast; field_simp]
    exact Complex.exp_ofReal_mul_I_re _
  have hre_neg : (fourier (T := 2 * π) (-(k : ℤ)) (x : AddCircle (2 * π))).re =
      Real.cos ((k : ℝ) * x) := by rw [fourier_neg, Complex.conj_re, hre]
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  simp only [mul_apply, ContinuousMap.const_apply, mul_one, hhalf,
    ← Complex.real_smul, Complex.add_re, Complex.smul_re, hre, hre_neg]
  ring

/-- The continuous lift to `ℝ` of `toRealContinuousMap T hs a` is `T`-periodic. -/
theorem periodic_toRealContinuousMap (hs : 1 / 2 < s) (a : EvenCircleSobolev s) :
    Function.Periodic (fun x : ℝ ↦ toRealContinuousMap T hs a x) T := fun x ↦ by simp

/-- Elements of `EvenCircleSobolev s` have even continuous representatives on `AddCircle T`. -/
@[simp] theorem toRealContinuousMap_neg (hs : 1 / 2 < s) (a : EvenCircleSobolev s)
    (x : AddCircle T) : toRealContinuousMap T hs a (-x) = toRealContinuousMap T hs a x := by
  rw [toRealContinuousMap_apply, toRealContinuousMap_apply]; congr 1
  rw [toContinuousMap_apply, toContinuousMap_apply]
  have hsum : HasSum (fun n : ℤ ↦ fourier n (-x) • a.toCircleSobolev.coeff n)
      (∑' n : ℤ, fourier n (-x) • a.toCircleSobolev.coeff n) :=
    ((summable_norm_coeff hs a.toCircleSobolev).of_norm_bounded fun n ↦ by
      rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul]).hasSum
  have hneg := (Equiv.neg ℤ).hasSum_iff.2 hsum
  refine (hneg.congr_fun fun n ↦ ?_).tsum_eq.symm
  simp only [Equiv.neg_apply, Function.comp_apply, smul_eq_mul]
  rw [show fourier (T := T) (-n) (-x) = fourier n x by
    simp [fourier_apply, smul_neg, neg_smul, neg_neg], a.coeff_neg]

/-- Evenness on `ℝ` for the lift of `toRealContinuousMap T hs a`. -/
theorem toRealContinuousMap_neg_coe (hs : 1 / 2 < s) (a : EvenCircleSobolev s) (x : ℝ) :
    toRealContinuousMap T hs a ((-x : ℝ) : AddCircle T) = toRealContinuousMap T hs a x := by simp

variable {T}

private lemma realCoeff_eq_integral_cos (hs : 1 / 2 < s) (k : ℕ) (a : EvenCircleSobolev s) :
    a.realCoeff (k : ℤ) = (2 * π)⁻¹ *
      ∫ x in (-π)..π, toRealContinuousMap (2 * π) hs a x * Real.cos ((k : ℝ) * x) := by
  have hfc := CircleSobolev.fourierCoeff_toContinuousMap (2 * π) hs a.toCircleSobolev (k : ℤ)
  rw [← a.ofReal_realCoeff, fourierCoeff_eq_intervalIntegral _ (k : ℤ) (-π),
    show -π + 2 * π = π by ring] at hfc
  have him := congrArg Complex.reCLM hfc.symm
  simp only [Complex.reCLM_apply, Complex.ofReal_re, one_div, Complex.smul_re] at him
  have hint : IntervalIntegrable
      (fun x : ℝ ↦ fourier (T := 2 * π) (-(k : ℤ)) (x : AddCircle (2 * π)) •
        CircleSobolev.toContinuousMap (2 * π) hs a.toCircleSobolev x) volume (-π) π :=
    (Continuous.smul ((fourier _).continuous.comp (AddCircle.continuous_mk' _))
      ((CircleSobolev.toContinuousMap (2 * π) hs a.toCircleSobolev).continuous.comp
        (AddCircle.continuous_mk' _))).intervalIntegrable (-π) π
  rw [him, ← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hint]
  congr 1
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [← a.ofReal_toRealContinuousMap (2 * π) hs, Complex.reCLM_apply, smul_eq_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hcos : (fourier (T := 2 * π) (-(k : ℤ)) (x : AddCircle (2 * π))).re =
      Real.cos ((k : ℝ) * x) := by
    have hpi : (2 * (π : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
    rw [fourier_coe_apply, Complex.ofReal_mul, Complex.ofReal_ofNat,
      show 2 * (π : ℂ) * Complex.I * (-(k : ℤ) : ℤ) * x / (2 * π) =
        ((-(k : ℝ) * x : ℝ) : ℂ) * Complex.I by push_cast; field_simp]
    simpa [Real.cos_neg] using Complex.exp_ofReal_mul_I_re (-(k : ℝ) * x)
  rw [hcos, mul_comm]

/-- Integral formula for the zero-th cosine coefficient on `[-π, π]`. -/
theorem cosCoeffCLM_zero_eq_integral (hs : 1 / 2 < s) (a : EvenCircleSobolev s) :
    cosCoeffCLM s 0 a = (2 * π)⁻¹ * ∫ x in (-π)..π, toRealContinuousMap (2 * π) hs a x := by
  simpa using realCoeff_eq_integral_cos hs 0 a

/-- Integral formula for the `k`-th cosine coefficient (`k > 0`) on `[-π, π]`. -/
theorem cosCoeffCLM_eq_integral_of_pos (hs : 1 / 2 < s) {k : ℕ} (hk : 0 < k)
    (a : EvenCircleSobolev s) :
    cosCoeffCLM s k a =
      π⁻¹ * ∫ x in (-π)..π, toRealContinuousMap (2 * π) hs a x * Real.cos ((k : ℝ) * x) := by
  rw [cosCoeffCLM_of_pos s hk, realCoeff_eq_integral_cos hs k a]; ring

/-- `L²` inner product integral identity on `[-π, π]` for `EvenCircleSobolev s` (`s > 1 / 2`). -/
theorem inner_inclusion_eq_integral (hs : 1 / 2 < s) (a b : EvenCircleSobolev s) :
    2 * π * ⟪inclusion (show (0 : ℝ) ≤ s by linarith) a,
        inclusion (show (0 : ℝ) ≤ s by linarith) b⟫_ℝ =
      ∫ x in (-π)..π,
        toRealContinuousMap (2 * π) hs a x * toRealContinuousMap (2 * π) hs b x := by
  have h0 := congrArg Complex.reCLM
    (inner_toCircleSobolev (inclusion (show (0 : ℝ) ≤ s by linarith) a)
      (inclusion (show (0 : ℝ) ≤ s by linarith) b))
  simp only [Complex.reCLM_apply, Complex.ofReal_re, toCircleSobolev_inclusion] at h0
  have hL2 : inner ℂ (CircleSobolev.inclusion (show (0 : ℝ) ≤ s by linarith) a.toCircleSobolev)
      (CircleSobolev.inclusion (show (0 : ℝ) ≤ s by linarith) b.toCircleSobolev) =
      ∫ t : AddCircle (2 * π),
        ((toRealContinuousMap (2 * π) hs a t * toRealContinuousMap (2 * π) hs b t : ℝ) : ℂ)
          ∂AddCircle.haarAddCircle := by
    rw [← (CircleSobolev.toLpₗᵢ (2 * π)).inner_map_map,
      toLpₗᵢ_inclusion_eq_toLp_toContinuousMap (2 * π) hs a.toCircleSobolev,
      toLpₗᵢ_inclusion_eq_toLp_toContinuousMap (2 * π) hs b.toCircleSobolev,
      ContinuousMap.inner_toLp]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    change CircleSobolev.toContinuousMap (2 * π) hs b.toCircleSobolev t *
        star (CircleSobolev.toContinuousMap (2 * π) hs a.toCircleSobolev t) = _
    rw [← a.ofReal_toRealContinuousMap (2 * π) hs t, ← b.ofReal_toRealContinuousMap (2 * π) hs t,
      Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, mul_comm]
  rw [hL2] at h0
  have hint : Integrable (fun t : AddCircle (2 * π) ↦
      ((toRealContinuousMap (2 * π) hs a t * toRealContinuousMap (2 * π) hs b t : ℝ) : ℂ))
      AddCircle.haarAddCircle :=
    (Continuous.comp Complex.continuous_ofReal
      ((toRealContinuousMap (2 * π) hs a).continuous.mul
        (toRealContinuousMap (2 * π) hs b).continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hre : (∫ t : AddCircle (2 * π),
      ((toRealContinuousMap (2 * π) hs a t * toRealContinuousMap (2 * π) hs b t : ℝ) : ℂ)
        ∂AddCircle.haarAddCircle).re =
      ∫ t : AddCircle (2 * π),
        toRealContinuousMap (2 * π) hs a t * toRealContinuousMap (2 * π) hs b t
        ∂AddCircle.haarAddCircle := by
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint]; rfl
  rw [hre, AddCircle.integral_haarAddCircle,
    ← AddCircle.intervalIntegral_preimage (2 * π) (-π),
    show -π + 2 * π = π by ring, smul_eq_mul] at h0
  rw [← h0]; field_simp [Real.two_pi_pos.ne']

variable (T)

private lemma contDiff_toContinuousMap {t : ℝ} (k : ℕ) (ht : (k : ℝ) + 1 / 2 < t)
    (b : CircleSobolev t ℂ) :
    ContDiff ℝ k fun x : ℝ ↦ CircleSobolev.toContinuousMap T (by linarith) b x := by
  induction k generalizing t with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact (CircleSobolev.toContinuousMap T (by linarith) b).continuous.comp
      (AddCircle.continuous_mk' T)
  | succ m ih =>
    let b' : CircleSobolev (t - 1) ℂ := derivative T (by linarith : (t - 1) + 1 ≤ t) b
    have hm : (m : ℝ) + 1 / 2 < t - 1 := by push_cast at ht; linarith
    have hder : ∀ x : ℝ, HasDerivAt
        (fun y : ℝ ↦ CircleSobolev.toContinuousMap T (by linarith) b y)
        (CircleSobolev.toContinuousMap T (by linarith) b' x) x :=
      fun x ↦ hasDerivAt_toContinuousMap T (by linarith) (by linarith : (t - 1) + 1 ≤ t) b x
    rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 by simp, contDiff_succ_iff_deriv]
    exact ⟨fun x ↦ (hder x).differentiableAt, fun hω ↦ by simp at hω,
      (funext fun x ↦ (hder x).deriv) ▸ ih hm b'⟩

/-- Classical `C^k` regularity of `toRealContinuousMap T hs a` whenever `k + 1 / 2 < s`. -/
theorem contDiff_toRealContinuousMap {k : ℕ} (hk : (k : ℝ) + 1 / 2 < s)
    (a : EvenCircleSobolev s) :
    ContDiff ℝ k fun x : ℝ ↦ toRealContinuousMap T (by linarith) a x := by
  change ContDiff ℝ k (Complex.reCLM ∘ fun x : ℝ ↦
    CircleSobolev.toContinuousMap T (by linarith) a.toCircleSobolev x)
  exact Complex.reCLM.contDiff.comp (contDiff_toContinuousMap T k hk a.toCircleSobolev)

private lemma hasDerivAt_re_toContinuousMap {u v : ℝ} (hu : 1 / 2 < u) (h : u + 1 ≤ v)
    (b : CircleSobolev v ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (CircleSobolev.toContinuousMap T (by linarith) b y).re)
      ((CircleSobolev.toContinuousMap T hu (derivative T h b) x).re) x :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_toContinuousMap T hu h b x)

/-- Classical second-derivative bridge: `iteratedDeriv 2` of the representative of
`a ∈ EvenCircleSobolev t` equals the representative of `secondDeriv T h a` (`s + 2 ≤ t`). -/
theorem iteratedDeriv_two_toRealContinuousMap (hs : 1 / 2 < s) (h : s + 2 ≤ t)
    (a : EvenCircleSobolev t) (x : ℝ) :
    iteratedDeriv 2 (fun y : ℝ ↦ toRealContinuousMap T (by linarith) a y) x =
      toRealContinuousMap T hs (secondDeriv T h a) x := by
  let f₀ : ℝ → ℝ := fun y ↦ toRealContinuousMap T (by linarith) a y
  let f₁ : ℝ → ℝ := fun y ↦
    (CircleSobolev.toContinuousMap T (by linarith : 1 / 2 < s + 1)
      (derivative T (by linarith : (s + 1) + 1 ≤ t) a.toCircleSobolev) y).re
  have hd1 : deriv f₀ = f₁ := funext fun y ↦
    (hasDerivAt_re_toContinuousMap T (by linarith) (by linarith : (s + 1) + 1 ≤ t)
      a.toCircleSobolev y).deriv
  have hd2 : deriv f₁ = fun y : ℝ ↦ toRealContinuousMap T hs (secondDeriv T h a) y :=
    funext fun y ↦ by
      have h2 := (hasDerivAt_re_toContinuousMap T hs (le_refl (s + 1))
        (derivative T (by linarith : (s + 1) + 1 ≤ t) a.toCircleSobolev) y).deriv
      rw [← toCircleSobolev_secondDeriv T h a] at h2; exact h2
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero, hd1, hd2]

/-- Classical fourth-derivative bridge: `iteratedDeriv 4` of the representative of
`a ∈ EvenCircleSobolev t` equals the representative of `fourthDeriv T h a` (`s + 4 ≤ t`). -/
theorem iteratedDeriv_four_toRealContinuousMap (hs : 1 / 2 < s) (h : s + 4 ≤ t)
    (a : EvenCircleSobolev t) (x : ℝ) :
    iteratedDeriv 4 (fun y : ℝ ↦ toRealContinuousMap T (by linarith) a y) x =
      toRealContinuousMap T hs (fourthDeriv T h a) x := by
  have h2a : iteratedDeriv 2 (fun y : ℝ ↦ toRealContinuousMap T (by linarith) a y) =
      fun y : ℝ ↦ toRealContinuousMap T (by linarith : 1 / 2 < s + 2)
        (secondDeriv T (by linarith : (s + 2) + 2 ≤ t) a) y :=
    funext fun y ↦ iteratedDeriv_two_toRealContinuousMap T (by linarith) (by linarith) a y
  have h4 : iteratedDeriv 4 (fun y : ℝ ↦ toRealContinuousMap T (by linarith) a y) =
      iteratedDeriv 2 (iteratedDeriv 2 (fun y : ℝ ↦ toRealContinuousMap T (by linarith) a y)) := by
    rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
      ← Function.iterate_add_apply]
  rw [h4, h2a, iteratedDeriv_two_toRealContinuousMap T hs (le_refl (s + 2)),
    ← fourthDeriv_eq_secondDeriv_comp T h a]

end ContinuousRepresentative

end EvenCircleSobolev

/-! ### Part 7: Concrete positive and negative witnesses -/

/-- Positive witness: `cosMode s 1` is nonzero for every Sobolev order `s`. -/
theorem EvenCircleSobolev.cosMode_one_ne_zero (s : ℝ) :
    EvenCircleSobolev.cosMode s 1 ≠ 0 := by
  intro h
  have hc := congrArg (fun a : EvenCircleSobolev s ↦ EvenCircleSobolev.cosCoeffCLM s 1 a) h
  simp only [EvenCircleSobolev.cosCoeffCLM_cosMode, ↓reduceIte, map_zero] at hc
  norm_num at hc

/-- Positive differential witness: `fourthDeriv (2 * π)` maps `cosMode 5 1` to `cosMode 1 1`. -/
theorem EvenCircleSobolev.fourthDeriv_two_pi_cosMode_one :
    EvenCircleSobolev.fourthDeriv (2 * π) (by norm_num) (EvenCircleSobolev.cosMode 5 1) =
      EvenCircleSobolev.cosMode 1 1 := by
  rw [EvenCircleSobolev.fourthDeriv_cosMode_two_pi]; norm_num

/-- Positive algebra witness in `EvenCircleSobolev 1`: `(cosMode 1 1) ^ 2` equals
`(1 / 2) • cosMode 1 0 + (1 / 2) • cosMode 1 2`. -/
theorem EvenCircleSobolev.cosMode_one_sq :
    (EvenCircleSobolev.cosMode (1 : ℝ) 1) ^ 2 =
      (1 / 2 : ℝ) • EvenCircleSobolev.cosMode 1 0 +
        (1 / 2 : ℝ) • EvenCircleSobolev.cosMode 1 2 := by
  refine EvenCircleSobolev.toRealContinuousMap_injective (2 * π) (by norm_num) ?_
  ext x; obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
  simp only [EvenCircleSobolev.toRealContinuousMap_mul, map_add, map_smul,
    mul_apply, add_apply, smul_apply, smul_eq_mul,
    EvenCircleSobolev.toRealContinuousMap_cosMode, sq, Nat.cast_one, Nat.cast_zero,
    Nat.cast_ofNat, zero_mul, Real.cos_zero, mul_one, one_mul, Real.cos_two_mul]
  ring

/-- The first sine mode `(1 / (2 * I)) • (single 1 1 - single (-1) 1)` in `CircleSobolev s ℂ`. -/
def sinMode (s : ℝ) : CircleSobolev s ℂ :=
  (1 / (2 * Complex.I)) • (single 1 1 - single (-1) 1)

/-- `sinMode s` is nonzero for every Sobolev order `s`. -/
theorem sinMode_ne_zero (s : ℝ) : sinMode s ≠ 0 := by
  intro h; have hc := congrArg (fun a : CircleSobolev s ℂ ↦ a.coeff 1) h; simp [sinMode] at hc

/-- Negative witness: `sinMode s` lies in `CircleSobolev s ℂ` yet fails `IsEvenReal`. -/
theorem not_isEvenReal_sinMode (s : ℝ) : ¬ IsEvenReal (sinMode s) := by
  intro h; have h1 := ((isEvenReal_iff _).1 h).1 1; simp [sinMode] at h1

/-- Constant imaginary mode `I • single 0 1` in `CircleSobolev s ℂ`. -/
def imagConstMode (s : ℝ) : CircleSobolev s ℂ := Complex.I • single 0 1

/-- Negative witness: `imagConstMode s` is even in frequency yet fails `IsEvenReal` because its
zero-th coefficient has imaginary part `1 ≠ 0`. -/
theorem not_isEvenReal_imagConstMode (s : ℝ) : ¬ IsEvenReal (imagConstMode s) := by
  intro h; have h0 := ((isEvenReal_iff _).1 h).1 0; simp [imagConstMode] at h0

end AddCircle
