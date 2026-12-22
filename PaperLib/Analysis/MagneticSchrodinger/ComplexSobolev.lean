module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Tactic.Module
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Complex Sobolev Spaces and Magnetic Quadratic Forms

Constructs the complex Hilbert Sobolev space `ComplexW12 μ Ω` on `WithLp 2 (W1p μ Ω 2 × W1p μ Ω 2)`,
its real/imaginary projections, weak gradients, injective contractive `L²` embedding, test-function
density on `Ω = ⊤`, and the magnetic gradient and quadratic form `(∇ - i A) u` for a real vector
potential `A : E → E` with boundedness and Gårding coercivity estimates.

## Main declarations

- `MagneticSchrodinger.ComplexW12`: complex Sobolev space on `WithLp 2 (W1p μ Ω 2 × W1p μ Ω 2)`,
  with `NormedAddCommGroup`, `InnerProductSpace ℂ`, `CompleteSpace`, `SeparableSpace`,
  projections `re`, `im`, `rePart`, `imPart`, `reGrad`, `imGrad`, real embedding `ofRealW1p`,
  injective contractive `toLp`, test-function embeddings `ofTestFunction`, `ofComplexTestFunction`,
  `ofContDiffCompactSupport`, and density on `Ω = ⊤`.
- `MagneticSchrodinger.magGradRe`, `MagneticSchrodinger.magGradIm`,
  `MagneticSchrodinger.magneticGradNormSq`, `MagneticSchrodinger.magneticGradInner`,
  `MagneticSchrodinger.magneticEnergy`, `MagneticSchrodinger.magneticForm`: magnetic gradient
  forms, boundedness (`magneticEnergy_le_of_bounded`, `norm_magneticForm_le_of_bounded`), and
  Gårding coercivity (`garding_magneticEnergy_of_bounded`) for bounded measurable potentials.
- `MagneticSchrodinger.exists_nonzero_complexW12_plane`: non-vacuity witness and `Nontrivial`
  instance on `ℝ²`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace Topology

namespace MagneticSchrodinger

private theorem ae_of_ae_restrict_top {E : Type*} [MeasurableSpace E] [TopologicalSpace E]
    {μ : Measure E} {p : E → Prop} (h : ∀ᵐ x ∂μ.restrict (⊤ : Opens E), p x) :
    ∀ᵐ x ∂μ, p x := by rwa [Opens.coe_top, Measure.restrict_univ] at h

private theorem aeEq_of_aeEq_restrict_top {E F : Type*} [MeasurableSpace E] [TopologicalSpace E]
    {μ : Measure E} {f g : E → F} (h : f =ᵐ[μ.restrict (⊤ : Opens E)] g) : f =ᵐ[μ] g := by
  rwa [Opens.coe_top, Measure.restrict_univ] at h

private theorem setIntegral_top_eq {E F : Type*} [MeasurableSpace E] [TopologicalSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure E} {f : E → F} :
    ∫ x in ((⊤ : Opens E) : Set E), f x ∂μ = ∫ x, f x ∂μ := by
  rw [Opens.coe_top, setIntegral_univ]

section ComplexW12Basic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}

/-- The complex first-order Sobolev space `W^{1,2}(Ω; ℂ)` modeled as the `L²` pair of its real and
imaginary parts in `TauCeti.W1p μ Ω 2`. -/
@[ext]
structure ComplexW12 (μ : Measure E) [μ.IsAddHaarMeasure] (Ω : Opens E) where
  /-- The underlying `L²` pair `(Re u, Im u)` in `TauCeti.W1p μ Ω 2 × TauCeti.W1p μ Ω 2`. -/
  toPair : WithLp 2 (TauCeti.W1p μ Ω 2 × TauCeti.W1p μ Ω 2)

namespace ComplexW12

/-- Assemble an element of `ComplexW12 μ Ω` from its real and imaginary parts. -/
def ofPair (u v : TauCeti.W1p μ Ω 2) : ComplexW12 μ Ω := ⟨WithLp.toLp 2 (u, v)⟩

/-- The real part of an element of `ComplexW12 μ Ω`. -/
def re (u : ComplexW12 μ Ω) : TauCeti.W1p μ Ω 2 := WithLp.fst u.toPair

/-- The imaginary part of an element of `ComplexW12 μ Ω`. -/
def im (u : ComplexW12 μ Ω) : TauCeti.W1p μ Ω 2 := WithLp.snd u.toPair

theorem ofPair_def (u v : TauCeti.W1p μ Ω 2) : ofPair u v = ⟨WithLp.toLp 2 (u, v)⟩ := (rfl)

theorem re_def (u : ComplexW12 μ Ω) : u.re = WithLp.fst u.toPair := (rfl)

theorem im_def (u : ComplexW12 μ Ω) : u.im = WithLp.snd u.toPair := (rfl)

@[simp] theorem re_ofPair (u v : TauCeti.W1p μ Ω 2) : (ofPair u v).re = u := (rfl)

@[simp] theorem im_ofPair (u v : TauCeti.W1p μ Ω 2) : (ofPair u v).im = v := (rfl)

@[simp] theorem ofPair_re_im (u : ComplexW12 μ Ω) : ofPair u.re u.im = u := by
  ext; exact (WithLp.ext_iff _).2 (Prod.ext rfl rfl)

@[ext] theorem ext_re_im {u v : ComplexW12 μ Ω}
    (hre : u.re = v.re) (him : u.im = v.im) : u = v := by
  ext; exact (WithLp.ext_iff _).2 (Prod.ext hre him)

instance : Zero (ComplexW12 μ Ω) := ⟨⟨0⟩⟩

instance : Add (ComplexW12 μ Ω) := ⟨fun u v ↦ ⟨u.toPair + v.toPair⟩⟩

instance : Neg (ComplexW12 μ Ω) := ⟨fun u ↦ ⟨-u.toPair⟩⟩

instance : Sub (ComplexW12 μ Ω) := ⟨fun u v ↦ ⟨u.toPair - v.toPair⟩⟩

instance : SMul ℕ (ComplexW12 μ Ω) := ⟨fun n u ↦ ⟨n • u.toPair⟩⟩

instance : SMul ℤ (ComplexW12 μ Ω) := ⟨fun n u ↦ ⟨n • u.toPair⟩⟩

@[simp] theorem toPair_zero : (0 : ComplexW12 μ Ω).toPair = 0 := (rfl)

@[simp] theorem toPair_add (u v : ComplexW12 μ Ω) : (u + v).toPair = u.toPair + v.toPair := (rfl)

@[simp] theorem toPair_neg (u : ComplexW12 μ Ω) : (-u).toPair = -u.toPair := (rfl)

@[simp] theorem toPair_sub (u v : ComplexW12 μ Ω) : (u - v).toPair = u.toPair - v.toPair := (rfl)

@[simp] theorem re_zero : (0 : ComplexW12 μ Ω).re = 0 := (rfl)

@[simp] theorem im_zero : (0 : ComplexW12 μ Ω).im = 0 := (rfl)

@[simp] theorem re_add (u v : ComplexW12 μ Ω) : (u + v).re = u.re + v.re := (rfl)

@[simp] theorem im_add (u v : ComplexW12 μ Ω) : (u + v).im = u.im + v.im := (rfl)

@[simp] theorem re_neg (u : ComplexW12 μ Ω) : (-u).re = -u.re := (rfl)

@[simp] theorem im_neg (u : ComplexW12 μ Ω) : (-u).im = -u.im := (rfl)

@[simp] theorem re_sub (u v : ComplexW12 μ Ω) : (u - v).re = u.re - v.re := (rfl)

@[simp] theorem im_sub (u v : ComplexW12 μ Ω) : (u - v).im = u.im - v.im := (rfl)

instance : AddCommGroup (ComplexW12 μ Ω) :=
  Function.Injective.addCommGroup ComplexW12.toPair (fun _ _ h ↦ ComplexW12.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : NormedAddCommGroup (ComplexW12 μ Ω) :=
  NormedAddCommGroup.induced (ComplexW12 μ Ω)
    (WithLp 2 (TauCeti.W1p μ Ω 2 × TauCeti.W1p μ Ω 2))
    ({ toFun := ComplexW12.toPair, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
      ComplexW12 μ Ω →+ WithLp 2 (TauCeti.W1p μ Ω 2 × TauCeti.W1p μ Ω 2))
    (fun _ _ h ↦ ComplexW12.ext h)

theorem norm_eq_toPair (u : ComplexW12 μ Ω) : ‖u‖ = ‖u.toPair‖ := (rfl)

/-- The squared norm of `u : ComplexW12 μ Ω` is `‖u.re‖² + ‖u.im‖²`. -/
theorem norm_sq_eq (u : ComplexW12 μ Ω) : ‖u‖ ^ 2 = ‖u.re‖ ^ 2 + ‖u.im‖ ^ 2 := by
  simpa [norm_eq_toPair, re_def, im_def] using WithLp.prod_norm_sq_eq_of_L2 u.toPair

/-- Complex scalar multiplication `(a + b i) • (u, v) = (a u - b v, b u + a v)`. -/
instance : SMul ℂ (ComplexW12 μ Ω) :=
  ⟨fun c u ↦ ofPair (c.re • u.re - c.im • u.im) (c.im • u.re + c.re • u.im)⟩

@[simp] theorem re_smul (c : ℂ) (u : ComplexW12 μ Ω) :
    (c • u).re = c.re • u.re - c.im • u.im := (rfl)

@[simp] theorem im_smul (c : ℂ) (u : ComplexW12 μ Ω) :
    (c • u).im = c.im • u.re + c.re • u.im := (rfl)

instance : Module ℂ (ComplexW12 μ Ω) where
  one_smul u := by apply ext_re_im <;> simp
  mul_smul c d u := by
    apply ext_re_im <;> simp only [re_smul, im_smul, Complex.mul_re, Complex.mul_im] <;> module
  smul_zero c := by apply ext_re_im <;> simp
  smul_add c u v := by apply ext_re_im <;> simp only [re_smul, im_smul, re_add, im_add] <;> module
  add_smul c d u := by
    apply ext_re_im <;>
      simp only [re_smul, im_smul, re_add, im_add, Complex.add_re, Complex.add_im] <;> module
  zero_smul u := by apply ext_re_im <;> simp

@[simp] theorem re_real_smul (r : ℝ) (u : ComplexW12 μ Ω) : (r • u).re = r • u.re := by
  simp [← Complex.coe_smul]

@[simp] theorem im_real_smul (r : ℝ) (u : ComplexW12 μ Ω) : (r • u).im = r • u.im := by
  simp [← Complex.coe_smul]

/-- Complex scalar multiplication acts multiplicatively on the `ComplexW12` norm. -/
theorem norm_smul_eq (c : ℂ) (u : ComplexW12 μ Ω) : ‖c • u‖ = ‖c‖ * ‖u‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), mul_pow, norm_sq_eq, norm_sq_eq,
    Complex.sq_norm, Complex.normSq_apply]
  simp only [re_smul, im_smul]
  rw [norm_sub_sq_real, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right]
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring

/-- Complex Hilbert space structure on `ComplexW12 μ Ω`, conjugate-linear in the first argument
and linear in the second. -/
instance : InnerProductSpace ℂ (ComplexW12 μ Ω) where
  norm_smul_le c u := (norm_smul_eq c u).le
  inner u v := ⟨⟪u.re, v.re⟫_ℝ + ⟪u.im, v.im⟫_ℝ, ⟪u.re, v.im⟫_ℝ - ⟪u.im, v.re⟫_ℝ⟩
  norm_sq_eq_re_inner u := by rw [norm_sq_eq]; simp
  conj_inner_symm u v := by apply Complex.ext <;> simp [real_inner_comm]
  add_left u v w := by apply Complex.ext <;> simp [inner_add_left] <;> ring
  smul_left u v c := by
    apply Complex.ext <;>
      simp [inner_add_left, inner_sub_left, real_inner_smul_left, Complex.mul_re,
        Complex.mul_im] <;> ring

@[simp] theorem re_inner (u v : ComplexW12 μ Ω) :
    (⟪u, v⟫_ℂ).re = ⟪u.re, v.re⟫_ℝ + ⟪u.im, v.im⟫_ℝ := (rfl)

@[simp] theorem im_inner (u v : ComplexW12 μ Ω) :
    (⟪u, v⟫_ℂ).im = ⟪u.re, v.im⟫_ℝ - ⟪u.im, v.re⟫_ℝ := (rfl)

/-- Real-linear isometric equivalence between `ComplexW12 μ Ω` and `WithLp 2 (W1p × W1p)`. -/
def toPairₗᵢ : ComplexW12 μ Ω ≃ₗᵢ[ℝ] WithLp 2 (TauCeti.W1p μ Ω 2 × TauCeti.W1p μ Ω 2) where
  toFun := ComplexW12.toPair; invFun p := ⟨p⟩; map_add' _ _ := rfl
  map_smul' r u := (WithLp.ext_iff _).2 (Prod.ext (re_real_smul r u) (im_real_smul r u))
  left_inv _ := rfl; right_inv _ := rfl; norm_map' _ := rfl

@[simp] theorem toPairₗᵢ_apply (u : ComplexW12 μ Ω) : toPairₗᵢ u = u.toPair := (rfl)

@[simp] theorem toPairₗᵢ_symm_apply (p : WithLp 2 (TauCeti.W1p μ Ω 2 × TauCeti.W1p μ Ω 2)) :
    toPairₗᵢ.symm p = ⟨p⟩ := (rfl)

instance [CompleteSpace E] : CompleteSpace (ComplexW12 μ Ω) :=
  (toPairₗᵢ (μ := μ) (Ω := Ω)).toIsometryEquiv.completeSpace

theorem norm_re_le (u : ComplexW12 μ Ω) : ‖u.re‖ ≤ ‖u‖ := WithLp.norm_fst_le (x := u.toPair)

theorem norm_im_le (u : ComplexW12 μ Ω) : ‖u.im‖ ≤ ‖u‖ := WithLp.norm_snd_le (x := u.toPair)

/-- The real-part projection `ComplexW12 μ Ω →L[ℝ] TauCeti.W1p μ Ω 2`. -/
def rePart : ComplexW12 μ Ω →L[ℝ] TauCeti.W1p μ Ω 2 :=
  LinearMap.mkContinuous ⟨⟨ComplexW12.re, re_add⟩, re_real_smul⟩ 1
    (fun u ↦ by simpa only [LinearMap.coe_mk, AddHom.coe_mk, one_mul] using norm_re_le u)

/-- The imaginary-part projection `ComplexW12 μ Ω →L[ℝ] TauCeti.W1p μ Ω 2`. -/
def imPart : ComplexW12 μ Ω →L[ℝ] TauCeti.W1p μ Ω 2 :=
  LinearMap.mkContinuous ⟨⟨ComplexW12.im, im_add⟩, im_real_smul⟩ 1
    (fun u ↦ by simpa only [LinearMap.coe_mk, AddHom.coe_mk, one_mul] using norm_im_le u)

@[simp] theorem rePart_apply (u : ComplexW12 μ Ω) : rePart u = u.re := (rfl)

@[simp] theorem imPart_apply (u : ComplexW12 μ Ω) : imPart u = u.im := (rfl)

/-- The weak gradient of the real part as a continuous real-linear map into `L²(Ω; E)`. -/
def reGrad : ComplexW12 μ Ω →L[ℝ] Lp E 2 (μ.restrict Ω) := TauCeti.W1p.gradient.comp rePart

/-- The weak gradient of the imaginary part as a continuous real-linear map into `L²(Ω; E)`. -/
def imGrad : ComplexW12 μ Ω →L[ℝ] Lp E 2 (μ.restrict Ω) := TauCeti.W1p.gradient.comp imPart

@[simp] theorem reGrad_apply (u : ComplexW12 μ Ω) : reGrad u = TauCeti.W1p.gradient u.re := by
  simp [reGrad]

@[simp] theorem imGrad_apply (u : ComplexW12 μ Ω) : imGrad u = TauCeti.W1p.gradient u.im := by
  simp [imGrad]

/-- The real-linear embedding `TauCeti.W1p μ Ω 2 →L[ℝ] ComplexW12 μ Ω` sending `u` to `(u, 0)`. -/
def ofRealW1p : TauCeti.W1p μ Ω 2 →L[ℝ] ComplexW12 μ Ω :=
  LinearMap.mkContinuous
    ⟨⟨fun u ↦ ofPair u 0, fun _ _ ↦ by ext <;> simp⟩, fun _ _ ↦ by ext <;> simp⟩ 1
    (fun u ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq]; simp)

@[simp] theorem re_ofRealW1p (u : TauCeti.W1p μ Ω 2) : (ofRealW1p u).re = u := (rfl)

@[simp] theorem im_ofRealW1p (u : TauCeti.W1p μ Ω 2) : (ofRealW1p u).im = 0 := (rfl)

@[simp] theorem norm_ofRealW1p (u : TauCeti.W1p μ Ω 2) : ‖ofRealW1p u‖ = ‖u‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq]; simp

theorem ofRealW1p_re_add_I_smul_im (u : ComplexW12 μ Ω) :
    ofRealW1p u.re + Complex.I • ofRealW1p u.im = u := by ext <;> simp

private def ofRealLpL (μ : Measure E) (Ω : Opens E) :
    Lp ℝ 2 (μ.restrict Ω) →L[ℝ] Lp ℂ 2 (μ.restrict Ω) :=
  Complex.ofRealCLM.compLpL 2 (μ.restrict Ω)

omit [InnerProductSpace ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
private theorem ofRealLpL_apply_ae (f : Lp ℝ 2 (μ.restrict Ω)) :
    ∀ᵐ x ∂μ.restrict Ω, ofRealLpL μ Ω f x = (f x : ℂ) := Complex.ofRealCLM.coeFn_compLpL f

omit [InnerProductSpace ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
private theorem norm_ofRealLpL_add_I_sq (f g : Lp ℝ 2 (μ.restrict Ω)) :
    ‖ofRealLpL μ Ω f + Complex.I • ofRealLpL μ Ω g‖ ^ 2 = ‖f‖ ^ 2 + ‖g‖ ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq,
    ← Lp.integral_norm_sq_eq_norm_sq,
    ← integral_add (Lp.memLp f).norm.integrable_sq (Lp.memLp g).norm.integrable_sq]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add (ofRealLpL μ Ω f) (Complex.I • ofRealLpL μ Ω g),
    Lp.coeFn_smul Complex.I (ofRealLpL μ Ω g), ofRealLpL_apply_ae (μ := μ) (Ω := Ω) f,
    ofRealLpL_apply_ae (μ := μ) (Ω := Ω) g] with x ha hs hr hi
  rw [ha, Pi.add_apply, hs, Pi.smul_apply, smul_eq_mul, hr, hi, Complex.sq_norm,
    Complex.normSq_apply]; simp [Real.norm_eq_abs, pow_two]

/-- The complex-linear `L²` value map `ComplexW12 μ Ω →L[ℂ] Lp ℂ 2 (μ.restrict Ω)` sending `u` to
`u.re + i u.im`. -/
def toLp : ComplexW12 μ Ω →L[ℂ] Lp ℂ 2 (μ.restrict Ω) :=
  LinearMap.mkContinuous
    { toFun u := ofRealLpL μ Ω (TauCeti.W1p.value u.re) +
        Complex.I • ofRealLpL μ Ω (TauCeti.W1p.value u.im)
      map_add' u v := by
        simp only [re_add, im_add, map_add, smul_add]; abel
      map_smul' c u := by
        simp only [re_smul, im_smul, map_sub, map_add, map_smul, RingHom.id_apply]
        have hR (r : ℝ) (x : Lp ℂ 2 (μ.restrict Ω)) : (r : ℂ) • x = r • x := Lp.ext <| by
          filter_upwards [Lp.coeFn_smul (r : ℂ) x, Lp.coeFn_smul r x] with y h1 h2
          rw [h1, h2, Pi.smul_apply, Pi.smul_apply, Complex.coe_smul]
        have hI (r : ℝ) (x : Lp ℂ 2 (μ.restrict Ω)) :
            Complex.I • (r • x) = ((r : ℂ) * Complex.I) • x := by rw [mul_comm, mul_smul, hR]
        conv_rhs => rw [← Complex.re_add_im c]
        rw [add_smul, smul_add, smul_add, smul_add, smul_smul, smul_smul, mul_assoc,
          Complex.I_mul_I, mul_neg_one, neg_smul, hR, hR, hI, hI]; abel }
    1 (fun u ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_ofRealLpL_add_I_sq, norm_sq_eq,
        TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u.re,
        TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u.im]
      linarith [sq_nonneg ‖TauCeti.W1p.gradient u.re‖, sq_nonneg ‖TauCeti.W1p.gradient u.im‖])

/-- Pointwise almost-everywhere characterization of `ComplexW12.toLp`. -/
theorem toLp_apply_ae (u : ComplexW12 μ Ω) :
    ∀ᵐ x ∂μ.restrict Ω, toLp u x = (TauCeti.W1p.value (rePart u) x : ℂ) +
      Complex.I * (TauCeti.W1p.value (imPart u) x : ℂ) := by
  change ∀ᵐ x ∂μ.restrict Ω, (ofRealLpL μ Ω (TauCeti.W1p.value u.re) +
      Complex.I • ofRealLpL μ Ω (TauCeti.W1p.value u.im)) x = _
  filter_upwards [Lp.coeFn_add (ofRealLpL μ Ω (TauCeti.W1p.value u.re))
      (Complex.I • ofRealLpL μ Ω (TauCeti.W1p.value u.im)),
    Lp.coeFn_smul Complex.I (ofRealLpL μ Ω (TauCeti.W1p.value u.im)),
    ofRealLpL_apply_ae (μ := μ) (Ω := Ω) (TauCeti.W1p.value u.re),
    ofRealLpL_apply_ae (μ := μ) (Ω := Ω) (TauCeti.W1p.value u.im)] with x ha hs hr hi
  rw [ha, Pi.add_apply, hs, Pi.smul_apply, smul_eq_mul, hr, hi, rePart_apply, imPart_apply]

/-- The squared `L²` norm of `toLp u` is the sum of the squared `L²` norms of `u.re` and `u.im`. -/
theorem norm_toLp_sq (u : ComplexW12 μ Ω) :
    ‖toLp u‖ ^ 2 = ‖TauCeti.W1p.value u.re‖ ^ 2 + ‖TauCeti.W1p.value u.im‖ ^ 2 :=
  norm_ofRealLpL_add_I_sq (TauCeti.W1p.value u.re) (TauCeti.W1p.value u.im)

/-- The `L²` value map `ComplexW12.toLp` is contractive. -/
theorem norm_toLp_le (u : ComplexW12 μ Ω) : ‖toLp u‖ ≤ ‖u‖ := by
  simpa using toLp.le_opNorm_of_le (le_refl ‖u‖) |>.trans
    (mul_le_of_le_one_left (norm_nonneg _) (LinearMap.mkContinuous_norm_le _ zero_le_one _))

end ComplexW12
end ComplexW12Basic

section ComplexW12FiniteDim

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}

namespace ComplexW12

instance : SecondCountableTopology (ComplexW12 μ Ω) := by
  have _ : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  have _ : SecondCountableTopology (TauCeti.W1p μ Ω 2) :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  have _ : SecondCountableTopology (WithLp 2 (TauCeti.W1p μ Ω 2 × TauCeti.W1p μ Ω 2)) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (TauCeti.W1p μ Ω 2)
      (TauCeti.W1p μ Ω 2)).toHomeomorph.isInducing.secondCountableTopology
  exact (toPairₗᵢ (μ := μ) (Ω := Ω)).toHomeomorph.isInducing.secondCountableTopology

instance : SeparableSpace (ComplexW12 μ Ω) := inferInstance

/-- The `L²` value embedding `ComplexW12.toLp` is injective. -/
theorem toLp_injective : Function.Injective (toLp (μ := μ) (Ω := Ω)) := by
  intro u v h
  have hae : toLp u =ᵐ[μ.restrict Ω] toLp v := by rw [h]
  refine ext_re_im (TauCeti.W1p.ext_value (Lp.ext ?_)) (TauCeti.W1p.ext_value (Lp.ext ?_))
  · filter_upwards [toLp_apply_ae u, toLp_apply_ae v, hae] with x hu hv huv
    simpa using congrArg Complex.re (hu.symm.trans (huv.trans hv))
  · filter_upwards [toLp_apply_ae u, toLp_apply_ae v, hae] with x hu hv huv
    simpa using congrArg Complex.im (hu.symm.trans (huv.trans hv))

/-- Real-linear embedding of real test functions `𝓓(Ω, ℝ)` into `ComplexW12 μ Ω`. -/
def ofTestFunction (μ : Measure E) [μ.IsAddHaarMeasure] (Ω : Opens E) :
    𝓓(Ω, ℝ) →ₗ[ℝ] ComplexW12 μ Ω :=
  ofRealW1p.toLinearMap.comp (TauCeti.W1p.ofTestFunctionₗ μ Ω 2)

@[simp] theorem re_ofTestFunction (φ : 𝓓(Ω, ℝ)) :
    (ofTestFunction μ Ω φ).re = TauCeti.W1p.ofTestFunctionₗ μ Ω 2 φ := (rfl)

@[simp] theorem im_ofTestFunction (φ : 𝓓(Ω, ℝ)) : (ofTestFunction μ Ω φ).im = 0 := (rfl)

/-- Embedding of pairs of real test functions `(φ, ψ)` into `ComplexW12 μ Ω` as `φ + i ψ`. -/
def ofComplexTestFunction (μ : Measure E) [μ.IsAddHaarMeasure] (Ω : Opens E)
    (p : 𝓓(Ω, ℝ) × 𝓓(Ω, ℝ)) : ComplexW12 μ Ω :=
  ofPair (TauCeti.W1p.ofTestFunctionₗ μ Ω 2 p.1) (TauCeti.W1p.ofTestFunctionₗ μ Ω 2 p.2)

theorem ofComplexTestFunction_def (p : 𝓓(Ω, ℝ) × 𝓓(Ω, ℝ)) :
    ofComplexTestFunction μ Ω p =
      ofPair (TauCeti.W1p.ofTestFunctionₗ μ Ω 2 p.1) (TauCeti.W1p.ofTestFunctionₗ μ Ω 2 p.2) :=
  (rfl)

@[simp] theorem re_ofComplexTestFunction (p : 𝓓(Ω, ℝ) × 𝓓(Ω, ℝ)) :
    (ofComplexTestFunction μ Ω p).re = TauCeti.W1p.ofTestFunctionₗ μ Ω 2 p.1 := (rfl)

@[simp] theorem im_ofComplexTestFunction (p : 𝓓(Ω, ℝ) × 𝓓(Ω, ℝ)) :
    (ofComplexTestFunction μ Ω p).im = TauCeti.W1p.ofTestFunctionₗ μ Ω 2 p.2 := (rfl)

/-- Complex test functions are dense in `ComplexW12 μ ⊤`. -/
theorem denseRange_ofComplexTestFunction_top :
    DenseRange (ofComplexTestFunction (μ := μ) (Ω := ⊤)) := by
  have hd := TauCeti.W1p.denseRange_ofTestFunctionₗ_top (mu := μ) (p := 2) ENNReal.ofNat_ne_top
  let e : (TauCeti.W1p μ ⊤ 2 × TauCeti.W1p μ ⊤ 2) ≃ₜ ComplexW12 μ ⊤ :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (TauCeti.W1p μ ⊤ 2)
      (TauCeti.W1p μ ⊤ 2)).symm.toHomeomorph.trans toPairₗᵢ.symm.toHomeomorph
  rw [show ofComplexTestFunction μ ⊤ =
      e ∘ Prod.map (TauCeti.W1p.ofTestFunctionₗ μ ⊤ 2) (TauCeti.W1p.ofTestFunctionₗ μ ⊤ 2) from
    funext fun p ↦ by ext <;> rfl]
  exact e.surjective.denseRange.comp (hd.prodMap hd) e.continuous

/-- Pointwise almost-everywhere evaluation of `ComplexW12.toLp` on real test functions on `⊤`. -/
theorem toLp_ofTestFunction_top_ae (φ : 𝓓((⊤ : Opens E), ℝ)) :
    ∀ᵐ x ∂μ, toLp (ofTestFunction μ ⊤ φ) x = (φ x : ℂ) := by
  have h0 : TauCeti.W1p.value (0 : TauCeti.W1p μ ⊤ 2) = 0 := map_zero _
  filter_upwards [ae_of_ae_restrict_top (toLp_apply_ae (ofTestFunction μ ⊤ φ)),
    TauCeti.W1p.value_ofTestFunctionₗ_top_ae (mu := μ) (p := 2) φ,
    aeEq_of_aeEq_restrict_top (Lp.coeFn_zero ℝ 2 (μ.restrict (⊤ : Opens E)))] with x hx hφ hz
  rw [hx, rePart_apply, imPart_apply, re_ofTestFunction, im_ofTestFunction, hφ, h0, hz]; simp

/-- An `L²` function orthogonal to all embedded real test functions on `⊤` vanishes almost
everywhere. -/
theorem ae_eq_zero_of_forall_testFunction_inner_eq_zero
    {f : Lp ℂ 2 (μ.restrict (⊤ : Opens E))}
    (hf : ∀ φ : 𝓓((⊤ : Opens E), ℝ), ⟪toLp (ofTestFunction μ ⊤ φ), f⟫_ℂ = 0) :
    ∀ᵐ x ∂μ.restrict (⊤ : Opens E), f x = 0 := by
  have hcomp (L : ℂ →L[ℝ] ℝ) : ∀ᵐ x ∂μ, L (f x) = 0 :=
    (isOpen_univ.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (L.locallyIntegrableOn_comp (Lp.locallyIntegrableOn f (by simp))) (fun g hg hgc _ ↦ by
        let φ : 𝓓((⊤ : Opens E), ℝ) := ⟨g, hg, hgc, subset_univ _⟩
        have hcongr : ∫ x, g x • (L ∘ f) x ∂μ =
            L (∫ x in ((⊤ : Opens E) : Set E), ⟪toLp (ofTestFunction μ ⊤ φ) x, f x⟫_ℂ ∂μ) := by
          rw [← L.integral_comp_comm (L2.integrable_inner (toLp (ofTestFunction μ ⊤ φ)) f),
            setIntegral_top_eq]
          refine integral_congr_ae ((toLp_ofTestFunction_top_ae (μ := μ) φ).mono fun x hx ↦ ?_)
          dsimp only; rw [hx, RCLike.inner_apply, Complex.conj_ofReal]
          change g x * L (f x) = L (f x * (g x : ℂ))
          rw [mul_comm (f x) (g x : ℂ), ← Complex.real_smul, map_smul, smul_eq_mul]
        rw [hcongr, ← L2.inner_def, hf φ, map_zero])).mono fun x hx ↦ hx (mem_univ x)
  filter_upwards [ae_restrict_of_ae (hcomp Complex.reCLM),
    ae_restrict_of_ae (hcomp Complex.imCLM)] with x hrx hix; exact Complex.ext hrx hix

/-- On the whole space, `ComplexW12.toLp` has dense range in `Lp ℂ 2 (μ.restrict ⊤)`. -/
theorem denseRange_toLp_top : DenseRange (toLp (μ := μ) (Ω := ⊤)) := by
  change Dense (Set.range (toLp (μ := μ) (Ω := ⊤)))
  rw [← ContinuousLinearMap.coe_coe, ← LinearMap.coe_range,
    Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro f hf; apply Lp.ext
  filter_upwards [ae_eq_zero_of_forall_testFunction_inner_eq_zero
      (fun φ ↦ hf _ ⟨ofTestFunction μ ⊤ φ, rfl⟩),
    Lp.coeFn_zero ℂ 2 (μ.restrict (⊤ : Opens E))] with x hx hz
  rw [hx, hz]; rfl

/-- Embed a compactly supported `C¹` function `f : E → ℂ` into `ComplexW12 μ ⊤`. -/
def ofContDiffCompactSupport {f : E → ℂ} (hf : ContDiff ℝ 1 f) (hfs : HasCompactSupport f) :
    ComplexW12 μ ⊤ :=
  ofPair
    (TauCeti.W1p.exists_value_gradient_ae_eq_of_hasCompactSupport (mu := μ) (p := 2)
      (Complex.reCLM.contDiff.comp hf) (hfs.comp_left Complex.zero_re)).choose
    (TauCeti.W1p.exists_value_gradient_ae_eq_of_hasCompactSupport (mu := μ) (p := 2)
      (Complex.imCLM.contDiff.comp hf) (hfs.comp_left Complex.zero_im)).choose

/-- Pointwise almost-everywhere `L²` value of `ofContDiffCompactSupport`. -/
theorem toLp_ofContDiffCompactSupport_ae {f : E → ℂ} (hf : ContDiff ℝ 1 f)
    (hfs : HasCompactSupport f) :
    (toLp (ofContDiffCompactSupport (μ := μ) hf hfs) : E → ℂ) =ᵐ[μ] f := by
  have hre := (TauCeti.W1p.exists_value_gradient_ae_eq_of_hasCompactSupport (mu := μ) (p := 2)
    (Complex.reCLM.contDiff.comp hf) (hfs.comp_left Complex.zero_re)).choose_spec.1
  have him := (TauCeti.W1p.exists_value_gradient_ae_eq_of_hasCompactSupport (mu := μ) (p := 2)
    (Complex.imCLM.contDiff.comp hf) (hfs.comp_left Complex.zero_im)).choose_spec.1
  filter_upwards [ae_of_ae_restrict_top (toLp_apply_ae (ofContDiffCompactSupport (μ := μ) hf hfs)),
    hre, him] with x hx hr hi
  rw [hx, rePart_apply, imPart_apply, ofContDiffCompactSupport, re_ofPair, im_ofPair, hr, hi]
  simp only [Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply]
  rw [mul_comm Complex.I]; exact Complex.re_add_im (f x)

/-- Pointwise almost-everywhere real-part gradient of `ofContDiffCompactSupport`. -/
theorem reGrad_ofContDiffCompactSupport_ae {f : E → ℂ} (hf : ContDiff ℝ 1 f)
    (hfs : HasCompactSupport f) :
    (reGrad (ofContDiffCompactSupport (μ := μ) hf hfs) : E → E) =ᵐ[μ] ∇ (fun x ↦ (f x).re) := by
  rw [reGrad_apply, ofContDiffCompactSupport, re_ofPair]
  exact (TauCeti.W1p.exists_value_gradient_ae_eq_of_hasCompactSupport (mu := μ) (p := 2)
    (Complex.reCLM.contDiff.comp hf) (hfs.comp_left Complex.zero_re)).choose_spec.2.1

/-- Pointwise almost-everywhere imaginary-part gradient of `ofContDiffCompactSupport`. -/
theorem imGrad_ofContDiffCompactSupport_ae {f : E → ℂ} (hf : ContDiff ℝ 1 f)
    (hfs : HasCompactSupport f) :
    (imGrad (ofContDiffCompactSupport (μ := μ) hf hfs) : E → E) =ᵐ[μ] ∇ (fun x ↦ (f x).im) := by
  rw [imGrad_apply, ofContDiffCompactSupport, im_ofPair]
  exact (TauCeti.W1p.exists_value_gradient_ae_eq_of_hasCompactSupport (mu := μ) (p := 2)
    (Complex.imCLM.contDiff.comp hf) (hfs.comp_left Complex.zero_im)).choose_spec.2.1

end ComplexW12
end ComplexW12FiniteDim

/-! ### Magnetic gradient, magnetic quadratic form, and coercivity -/

section MagneticForm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}

omit [MeasurableSpace E] [BorelSpace E] in
private theorem rotation_norm_sq {α β : ℝ} (h : α ^ 2 + β ^ 2 = 1) (P Q : E) :
    ‖α • P + β • Q‖ ^ 2 + ‖(-β) • P + α • Q‖ ^ 2 = ‖P‖ ^ 2 + ‖Q‖ ^ 2 := by
  rw [norm_add_sq_real, norm_add_sq_real]
  simp only [norm_smul, Real.norm_eq_abs, real_inner_smul_left, real_inner_smul_right,
    mul_pow, sq_abs]
  linear_combination (‖P‖ ^ 2 + ‖Q‖ ^ 2) * h

omit [BorelSpace E] in
private theorem integrable_inner_of_memLp {ν : Measure E} {f g : E → E}
    (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) : Integrable (fun x ↦ ⟪f x, g x⟫_ℝ) ν :=
  (hf.norm.integrable_mul hg.norm).mono'
    ((continuous_inner (𝕜 := ℝ)).comp_aestronglyMeasurable
      (hf.aestronglyMeasurable.prodMk hg.aestronglyMeasurable))
    (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using abs_real_inner_le_norm (f x) (g x))

omit [BorelSpace E] in
private theorem memLp_smul_of_norm_le {ν : Measure E} {f : E → ℝ} {A : E → E} {M : ℝ}
    (hf : MemLp f 2 ν) (hAm : AEStronglyMeasurable A ν) (hAb : ∀ x, ‖A x‖ ≤ M) :
    MemLp (fun x ↦ f x • A x) 2 ν :=
  MemLp.of_le (hf.const_mul M) (hf.aestronglyMeasurable.smul hAm) (ae_of_all _ fun x ↦ by
    have hM : 0 ≤ M := (norm_nonneg (A x)).trans (hAb x)
    simp only [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hM]
    rw [mul_comm M]; exact mul_le_mul_of_nonneg_left (hAb x) (abs_nonneg _))

/-- Real part of the magnetic gradient `(∇ - i A) u` at `x`: `∇(Re u)(x) + (Im u)(x) • A(x)`. -/
def magGradRe (A : E → E) (u : ComplexW12 μ Ω) (x : E) : E :=
  ComplexW12.reGrad u x + TauCeti.W1p.value (ComplexW12.imPart u) x • A x

/-- Imaginary part of `(∇ - i A) u` at `x`: `∇(Im u)(x) - (Re u)(x) • A(x)`. -/
def magGradIm (A : E → E) (u : ComplexW12 μ Ω) (x : E) : E :=
  ComplexW12.imGrad u x - TauCeti.W1p.value (ComplexW12.rePart u) x • A x

/-- Pointwise squared norm `‖(∇ - i A) u(x)‖²` of the magnetic gradient. -/
def magneticGradNormSq (A : E → E) (u : ComplexW12 μ Ω) (x : E) : ℝ :=
  ‖magGradRe A u x‖ ^ 2 + ‖magGradIm A u x‖ ^ 2

/-- Pointwise Hermitian inner product `⟪(∇ - i A) u(x), (∇ - i A) v(x)⟫_ℂ`, conjugate-linear
in `u` and linear in `v`. -/
def magneticGradInner (A : E → E) (u v : ComplexW12 μ Ω) (x : E) : ℂ :=
  ⟨⟪magGradRe A u x, magGradRe A v x⟫_ℝ + ⟪magGradIm A u x, magGradIm A v x⟫_ℝ,
    ⟪magGradRe A u x, magGradIm A v x⟫_ℝ - ⟪magGradIm A u x, magGradRe A v x⟫_ℝ⟩

/-- The magnetic kinetic energy `∫_Ω ‖(∇ - i A) u‖² dμ`. -/
def magneticEnergy (A : E → E) (u : ComplexW12 μ Ω) : ℝ :=
  ∫ x, magneticGradNormSq A u x ∂(μ.restrict Ω)

/-- The magnetic sesquilinear form `∫_Ω ⟪(∇ - i A) u, (∇ - i A) v⟫_ℂ dμ`. -/
def magneticForm (A : E → E) (u v : ComplexW12 μ Ω) : ℂ :=
  ∫ x, magneticGradInner A u v x ∂(μ.restrict Ω)

theorem magGradRe_def (A : E → E) (u : ComplexW12 μ Ω) (x : E) :
    magGradRe A u x = ComplexW12.reGrad u x + TauCeti.W1p.value (ComplexW12.imPart u) x • A x :=
  (rfl)

theorem magGradIm_def (A : E → E) (u : ComplexW12 μ Ω) (x : E) :
    magGradIm A u x = ComplexW12.imGrad u x - TauCeti.W1p.value (ComplexW12.rePart u) x • A x :=
  (rfl)

theorem magneticGradNormSq_def (A : E → E) (u : ComplexW12 μ Ω) (x : E) :
    magneticGradNormSq A u x = ‖magGradRe A u x‖ ^ 2 + ‖magGradIm A u x‖ ^ 2 := (rfl)

theorem magneticGradInner_def (A : E → E) (u v : ComplexW12 μ Ω) (x : E) :
    magneticGradInner A u v x =
      ⟨⟪magGradRe A u x, magGradRe A v x⟫_ℝ + ⟪magGradIm A u x, magGradIm A v x⟫_ℝ,
        ⟪magGradRe A u x, magGradIm A v x⟫_ℝ - ⟪magGradIm A u x, magGradRe A v x⟫_ℝ⟩ := (rfl)

theorem magneticEnergy_def (A : E → E) (u : ComplexW12 μ Ω) :
    magneticEnergy A u = ∫ x, magneticGradNormSq A u x ∂(μ.restrict Ω) := (rfl)

theorem magneticForm_def (A : E → E) (u v : ComplexW12 μ Ω) :
    magneticForm A u v = ∫ x, magneticGradInner A u v x ∂(μ.restrict Ω) := (rfl)

@[simp] theorem magneticGradNormSq_nonneg (A : E → E) (u : ComplexW12 μ Ω) (x : E) :
    0 ≤ magneticGradNormSq A u x := by rw [magneticGradNormSq_def]; positivity

@[simp] theorem magneticGradInner_self (A : E → E) (u : ComplexW12 μ Ω) (x : E) :
    magneticGradInner A u u x = (magneticGradNormSq A u x : ℂ) := by
  apply Complex.ext
  · simp [magneticGradInner_def, magneticGradNormSq_def, pow_two]
  · simp [magneticGradInner_def, real_inner_comm]

/-- Conjugate symmetry of the pointwise magnetic gradient inner product. -/
theorem magneticGradInner_conj_symm (A : E → E) (u v : ComplexW12 μ Ω) (x : E) :
    star (magneticGradInner A u v x) = magneticGradInner A v u x := by
  apply Complex.ext <;> simp [magneticGradInner_def, real_inner_comm]

@[simp] theorem magneticForm_self (A : E → E) (u : ComplexW12 μ Ω) :
    magneticForm A u u = (magneticEnergy A u : ℂ) := by
  rw [magneticForm_def, magneticEnergy_def]
  simp only [magneticGradInner_self]; exact integral_ofReal

/-- Pointwise Cauchy–Schwarz inequality for `magneticGradInner`. -/
theorem norm_magneticGradInner_le (A : E → E) (u v : ComplexW12 μ Ω) (x : E) :
    ‖magneticGradInner A u v x‖ ≤ √(magneticGradNormSq A u x) * √(magneticGradNormSq A v x) := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow,
    Real.sq_sqrt (magneticGradNormSq_nonneg A u x),
    Real.sq_sqrt (magneticGradNormSq_nonneg A v x), Complex.sq_norm, Complex.normSq_apply,
    magneticGradInner_def, magneticGradNormSq_def, magneticGradNormSq_def]
  set p₁ := magGradRe A u x; set p₂ := magGradIm A u x
  set q₁ := magGradRe A v x; set q₂ := magGradIm A v x
  set a := ⟪p₁, q₁⟫_ℝ + ⟪p₂, q₂⟫_ℝ; set b := ⟪p₁, q₂⟫_ℝ - ⟪p₂, q₁⟫_ℝ; set r := √(a ^ 2 + b ^ 2)
  have hcs : a ^ 2 + b ^ 2 ≤ (‖p₁‖ ^ 2 + ‖p₂‖ ^ 2) * (‖q₁‖ ^ 2 + ‖q₂‖ ^ 2) := by
    by_cases hr : r = 0
    · rw [(Real.sqrt_eq_zero (by positivity)).1 hr]; positivity
    · have hrp : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr)
      have hr2 : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
      have hunit : (a / r) ^ 2 + (-(b / r)) ^ 2 = 1 := by
        rw [neg_sq, div_pow, div_pow, ← add_div, ← hr2, div_self (pow_ne_zero 2 hr)]
      set r₁ : E := (a / r) • p₁ + (-(b / r)) • p₂
      set r₂ : E := (-(-(b / r))) • p₁ + (a / r) • p₂
      have hval : r = ⟪r₁, q₁⟫_ℝ + ⟪r₂, q₂⟫_ℝ := by
        have hlin : ⟪r₁, q₁⟫_ℝ + ⟪r₂, q₂⟫_ℝ = (a ^ 2 + b ^ 2) / r := by
          simp only [r₁, r₂, neg_neg, inner_add_left, real_inner_smul_left]; field_simp [hr]; ring
        rw [hlin, ← hr2, pow_two, mul_div_cancel_right₀ _ hr]
      have hsq := pow_le_pow_left₀ hrp.le (hval ▸ add_le_add
        ((le_abs_self _).trans (abs_real_inner_le_norm _ _))
        ((le_abs_self _).trans (abs_real_inner_le_norm _ _))) 2
      rw [hr2] at hsq
      nlinarith [rotation_norm_sq hunit p₁ p₂, sq_nonneg (‖r₁‖ * ‖q₂‖ - ‖r₂‖ * ‖q₁‖)]
  simpa [pow_two] using hcs

/-- Pointwise upper bound on `magneticGradNormSq` when `‖A x‖ ≤ M`. -/
theorem magneticGradNormSq_le_of_norm_le {A : E → E} {M : ℝ} (u : ComplexW12 μ Ω) {x : E}
    (hAx : ‖A x‖ ≤ M) :
    magneticGradNormSq A u x ≤ (1 + M ^ 2) *
      (‖ComplexW12.reGrad u x‖ ^ 2 + ‖ComplexW12.imGrad u x‖ ^ 2 +
        ‖TauCeti.W1p.value u.re x‖ ^ 2 + ‖TauCeti.W1p.value u.im x‖ ^ 2) := by
  rw [magneticGradNormSq_def, magGradRe_def, magGradIm_def,
    ComplexW12.rePart_apply, ComplexW12.imPart_apply]
  have h1 := pow_le_pow_left₀ (norm_nonneg _)
    (show ‖ComplexW12.reGrad u x + TauCeti.W1p.value u.im x • A x‖ ≤
        ‖ComplexW12.reGrad u x‖ + M * ‖TauCeti.W1p.value u.im x‖ from
      (norm_add_le _ _).trans (by
        rw [norm_smul]; nlinarith [norm_nonneg (TauCeti.W1p.value u.im x)])) 2
  have h2 := pow_le_pow_left₀ (norm_nonneg _)
    (show ‖ComplexW12.imGrad u x - TauCeti.W1p.value u.re x • A x‖ ≤
        ‖ComplexW12.imGrad u x‖ + M * ‖TauCeti.W1p.value u.re x‖ from
      (norm_sub_le _ _).trans (by
        rw [norm_smul]; nlinarith [norm_nonneg (TauCeti.W1p.value u.re x)])) 2
  nlinarith [sq_nonneg (M * ‖ComplexW12.reGrad u x‖ - ‖TauCeti.W1p.value u.im x‖),
    sq_nonneg (M * ‖ComplexW12.imGrad u x‖ - ‖TauCeti.W1p.value u.re x‖)]

/-- Square-integrability of `magGradRe A u` for a bounded measurable vector potential `A`. -/
theorem memLp_magGradRe {A : E → E} {M : ℝ} (hAm : AEStronglyMeasurable A (μ.restrict Ω))
    (hAb : ∀ x, ‖A x‖ ≤ M) (u : ComplexW12 μ Ω) : MemLp (magGradRe A u) 2 (μ.restrict Ω) :=
  (Lp.memLp (ComplexW12.reGrad u)).add (memLp_smul_of_norm_le (Lp.memLp _) hAm hAb)

/-- Square-integrability of `magGradIm A u` for a bounded measurable vector potential `A`. -/
theorem memLp_magGradIm {A : E → E} {M : ℝ} (hAm : AEStronglyMeasurable A (μ.restrict Ω))
    (hAb : ∀ x, ‖A x‖ ≤ M) (u : ComplexW12 μ Ω) : MemLp (magGradIm A u) 2 (μ.restrict Ω) :=
  (Lp.memLp (ComplexW12.imGrad u)).sub (memLp_smul_of_norm_le (Lp.memLp _) hAm hAb)

/-- Integrability of `magneticGradNormSq A u` for a bounded measurable vector potential `A`. -/
theorem integrable_magneticGradNormSq {A : E → E} {M : ℝ}
    (hAm : AEStronglyMeasurable A (μ.restrict Ω)) (hAb : ∀ x, ‖A x‖ ≤ M) (u : ComplexW12 μ Ω) :
    Integrable (magneticGradNormSq A u) (μ.restrict Ω) :=
  (memLp_magGradRe hAm hAb u).norm.integrable_sq.add
    (memLp_magGradIm hAm hAb u).norm.integrable_sq

/-- Integrability of `magneticGradInner A u v` for a bounded measurable vector potential `A`. -/
theorem integrable_magneticGradInner {A : E → E} {M : ℝ}
    (hAm : AEStronglyMeasurable A (μ.restrict Ω)) (hAb : ∀ x, ‖A x‖ ≤ M)
    (u v : ComplexW12 μ Ω) : Integrable (magneticGradInner A u v) (μ.restrict Ω) := by
  have hu1 := memLp_magGradRe hAm hAb u; have hu2 := memLp_magGradIm hAm hAb u
  have hv1 := memLp_magGradRe hAm hAb v; have hv2 := memLp_magGradIm hAm hAb v
  have hre := (integrable_inner_of_memLp hu1 hv1).add (integrable_inner_of_memLp hu2 hv2)
  have him := (integrable_inner_of_memLp hu1 hv2).sub (integrable_inner_of_memLp hu2 hv1)
  rw [show magneticGradInner A u v = fun x ↦ ((magneticGradInner A u v x).re : ℂ) +
      Complex.I * ((magneticGradInner A u v x).im : ℂ) from
    funext fun x ↦ by rw [mul_comm Complex.I]; exact (Complex.re_add_im _).symm]
  exact hre.ofReal.add (him.ofReal.const_mul Complex.I)

private theorem integrable_reGrad_add_imGrad_sq (u : ComplexW12 μ Ω) :
    Integrable (fun x ↦ ‖ComplexW12.reGrad u x‖ ^ 2 + ‖ComplexW12.imGrad u x‖ ^ 2)
      (μ.restrict Ω) :=
  (Lp.memLp (ComplexW12.reGrad u)).norm.integrable_sq.add
    (Lp.memLp (ComplexW12.imGrad u)).norm.integrable_sq

private theorem integrable_val_re_add_im_sq (u : ComplexW12 μ Ω) :
    Integrable (fun x ↦ ‖TauCeti.W1p.value u.re x‖ ^ 2 + ‖TauCeti.W1p.value u.im x‖ ^ 2)
      (μ.restrict Ω) :=
  (Lp.memLp (TauCeti.W1p.value u.re)).norm.integrable_sq.add
    (Lp.memLp (TauCeti.W1p.value u.im)).norm.integrable_sq

private theorem integral_reGrad_add_imGrad_sq (u : ComplexW12 μ Ω) :
    ∫ x, (‖ComplexW12.reGrad u x‖ ^ 2 + ‖ComplexW12.imGrad u x‖ ^ 2) ∂(μ.restrict Ω) =
      ‖TauCeti.W1p.gradient u.re‖ ^ 2 + ‖TauCeti.W1p.gradient u.im‖ ^ 2 := by
  rw [integral_add (Lp.memLp (ComplexW12.reGrad u)).norm.integrable_sq
    (Lp.memLp (ComplexW12.imGrad u)).norm.integrable_sq, Lp.integral_norm_sq_eq_norm_sq,
    Lp.integral_norm_sq_eq_norm_sq, ComplexW12.reGrad_apply, ComplexW12.imGrad_apply]

private theorem integral_val_re_add_im_sq (u : ComplexW12 μ Ω) :
    ∫ x, (‖TauCeti.W1p.value u.re x‖ ^ 2 + ‖TauCeti.W1p.value u.im x‖ ^ 2) ∂(μ.restrict Ω) =
      ‖ComplexW12.toLp u‖ ^ 2 := by
  rw [integral_add (Lp.memLp (TauCeti.W1p.value u.re)).norm.integrable_sq
    (Lp.memLp (TauCeti.W1p.value u.im)).norm.integrable_sq,
    Lp.integral_norm_sq_eq_norm_sq, Lp.integral_norm_sq_eq_norm_sq, ComplexW12.norm_toLp_sq]

/-- Boundedness of `magneticEnergy A`: `magneticEnergy A u ≤ (1 + M²) ‖u‖²`. -/
theorem magneticEnergy_le_of_bounded {A : E → E} {M : ℝ}
    (hAm : AEStronglyMeasurable A (μ.restrict Ω)) (hAb : ∀ x, ‖A x‖ ≤ M) (u : ComplexW12 μ Ω) :
    magneticEnergy A u ≤ (1 + M ^ 2) * ‖u‖ ^ 2 := by
  have hg := integrable_reGrad_add_imGrad_sq u; have hv := integrable_val_re_add_im_sq u
  have hle : magneticEnergy A u ≤ ∫ x, (1 + M ^ 2) *
      ((‖ComplexW12.reGrad u x‖ ^ 2 + ‖ComplexW12.imGrad u x‖ ^ 2) +
        (‖TauCeti.W1p.value u.re x‖ ^ 2 + ‖TauCeti.W1p.value u.im x‖ ^ 2)) ∂(μ.restrict Ω) :=
    integral_mono (integrable_magneticGradNormSq hAm hAb u) ((hg.add hv).const_mul _)
      (fun x ↦ by linarith [magneticGradNormSq_le_of_norm_le u (hAb x)])
  rw [integral_const_mul, integral_add hg hv, integral_reGrad_add_imGrad_sq,
    integral_val_re_add_im_sq, ComplexW12.norm_toLp_sq] at hle
  rw [ComplexW12.norm_sq_eq, TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u.re,
    TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u.im]; linarith

/-- Boundedness of `magneticForm A`: `‖magneticForm A u v‖ ≤ (1 + M²) ‖u‖ ‖v‖`. -/
theorem norm_magneticForm_le_of_bounded {A : E → E} {M : ℝ}
    (hAm : AEStronglyMeasurable A (μ.restrict Ω)) (hAb : ∀ x, ‖A x‖ ≤ M)
    (u v : ComplexW12 μ Ω) : ‖magneticForm A u v‖ ≤ (1 + M ^ 2) * ‖u‖ * ‖v‖ := by
  have hsq (w : ComplexW12 μ Ω) : MemLp (fun x ↦ √(magneticGradNormSq A w x)) 2 (μ.restrict Ω) :=
    (memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable
      (integrable_magneticGradNormSq hAm hAb w).aestronglyMeasurable)).2
      ((integrable_magneticGradNormSq hAm hAb w).congr (ae_of_all _ fun x ↦
        (Real.sq_sqrt (magneticGradNormSq_nonneg A w x)).symm))
  have hnorm (w : ComplexW12 μ Ω) : ‖(hsq w).toLp _‖ = √(magneticEnergy A w) := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), magneticEnergy_def,
      Real.sq_sqrt (integral_nonneg (magneticGradNormSq_nonneg A w)),
      ← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ((hsq w).coeFn_toLp.mono fun x hx ↦ ?_)
    dsimp only; rw [hx, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (magneticGradNormSq_nonneg A w x)]
  have h1 := (norm_integral_le_integral_norm _).trans (integral_mono
    (integrable_magneticGradInner hAm hAb u v).norm ((hsq u).integrable_mul (hsq v))
    (fun x ↦ norm_magneticGradInner_le A u v x))
  have h2 : ∫ x, √(magneticGradNormSq A u x) * √(magneticGradNormSq A v x) ∂(μ.restrict Ω) ≤
      √(magneticEnergy A u) * √(magneticEnergy A v) := by
    have hcs := (le_abs_self _).trans (abs_real_inner_le_norm ((hsq u).toLp _) ((hsq v).toLp _))
    rw [hnorm u, hnorm v, L2.inner_def] at hcs
    refine (integral_congr_ae ?_).symm.le.trans hcs
    filter_upwards [(hsq u).coeFn_toLp, (hsq v).coeFn_toLp] with x hx hy
    rw [hx, hy, RCLike.inner_apply, conj_trivial, mul_comm]
  have h3 (w : ComplexW12 μ Ω) : √(magneticEnergy A w) ≤ √(1 + M ^ 2) * ‖w‖ := by
    simpa [Real.sqrt_mul (by positivity : 0 ≤ 1 + M ^ 2), Real.sqrt_sq (norm_nonneg w)] using
      Real.sqrt_le_sqrt (magneticEnergy_le_of_bounded hAm hAb w)
  calc ‖magneticForm A u v‖ ≤ √(magneticEnergy A u) * √(magneticEnergy A v) := h1.trans h2
    _ ≤ (√(1 + M ^ 2) * ‖u‖) * (√(1 + M ^ 2) * ‖v‖) :=
        mul_le_mul (h3 u) (h3 v) (Real.sqrt_nonneg _) (by positivity)
    _ = (1 + M ^ 2) * ‖u‖ * ‖v‖ := by
        rw [show (√(1 + M ^ 2) * ‖u‖) * (√(1 + M ^ 2) * ‖v‖) =
          (√(1 + M ^ 2) * √(1 + M ^ 2)) * ‖u‖ * ‖v‖ by ring, Real.mul_self_sqrt (by positivity)]

/-- Gårding coercivity: `(1 / 2) ‖u‖² ≤ magneticEnergy A u + (1 / 2 + M²) ‖toLp u‖²`. -/
theorem garding_magneticEnergy_of_bounded {A : E → E} {M : ℝ}
    (hAm : AEStronglyMeasurable A (μ.restrict Ω)) (hAb : ∀ x, ‖A x‖ ≤ M) (u : ComplexW12 μ Ω) :
    (1 / 2 : ℝ) * ‖u‖ ^ 2 ≤ magneticEnergy A u + (1 / 2 + M ^ 2) * ‖ComplexW12.toLp u‖ ^ 2 := by
  have hg := integrable_reGrad_add_imGrad_sq u; have hv := integrable_val_re_add_im_sq u
  have hle : ∫ x, (‖ComplexW12.reGrad u x‖ ^ 2 + ‖ComplexW12.imGrad u x‖ ^ 2) ∂(μ.restrict Ω) ≤
      ∫ x, (2 * magneticGradNormSq A u x +
        2 * M ^ 2 * (‖TauCeti.W1p.value u.re x‖ ^ 2 + ‖TauCeti.W1p.value u.im x‖ ^ 2))
        ∂(μ.restrict Ω) := by
    refine integral_mono hg
      (((integrable_magneticGradNormSq hAm hAb u).const_mul 2).add (hv.const_mul (2 * M ^ 2)))
      fun x ↦ ?_
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (show ‖ComplexW12.reGrad u x‖ ≤
        ‖magGradRe A u x‖ + M * ‖TauCeti.W1p.value u.im x‖ by
      rw [show ComplexW12.reGrad u x = magGradRe A u x - TauCeti.W1p.value u.im x • A x by
        simp [magGradRe_def]]
      exact (norm_sub_le _ _).trans (by
        rw [norm_smul]; nlinarith [norm_nonneg (TauCeti.W1p.value u.im x), hAb x])) 2
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (show ‖ComplexW12.imGrad u x‖ ≤
        ‖magGradIm A u x‖ + M * ‖TauCeti.W1p.value u.re x‖ by
      rw [show ComplexW12.imGrad u x = magGradIm A u x + TauCeti.W1p.value u.re x • A x by
        simp [magGradIm_def]]
      exact (norm_add_le _ _).trans (by
        rw [norm_smul]; nlinarith [norm_nonneg (TauCeti.W1p.value u.re x), hAb x])) 2
    rw [magneticGradNormSq_def]
    nlinarith [sq_nonneg (‖magGradRe A u x‖ - M * ‖TauCeti.W1p.value u.im x‖),
      sq_nonneg (‖magGradIm A u x‖ - M * ‖TauCeti.W1p.value u.re x‖)]
  rw [integral_reGrad_add_imGrad_sq, integral_add
    ((integrable_magneticGradNormSq hAm hAb u).const_mul 2) (hv.const_mul (2 * M ^ 2)),
    integral_const_mul, integral_const_mul, integral_val_re_add_im_sq,
    ComplexW12.norm_toLp_sq, ← magneticEnergy_def] at hle
  rw [ComplexW12.norm_sq_eq, TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u.re,
    TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u.im, ComplexW12.norm_toLp_sq]
  linarith

end MagneticForm

/-! ### Non-vacuity witnesses on `ℝ²` -/

section ComplexW12Witnesses

/-- Positive witness: there exists a nonzero element `u : ComplexW12 volume ⊤` on `ℝ²` with nonzero
`L²` image, constructed from a smooth compactly supported bump function. -/
theorem exists_nonzero_complexW12_plane :
    ∃ u : ComplexW12 (volume : Measure (EuclideanSpace ℝ (Fin 2))) ⊤,
      u ≠ 0 ∧ ComplexW12.toLp u ≠ 0 := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ) :=
    ⟨b, b.contDiff, b.hasCompactSupport, subset_univ _⟩
  let u := ComplexW12.ofTestFunction (volume : Measure (EuclideanSpace ℝ (Fin 2))) ⊤ φ
  have hlp : ComplexW12.toLp u ≠ 0 := by
    intro h0
    have hzero : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))), φ x = 0 := by
      filter_upwards [aeEq_of_aeEq_restrict_top (Lp.coeFn_zero ℂ 2
          ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict
            (⊤ : Opens (EuclideanSpace ℝ (Fin 2))))),
        ComplexW12.toLp_ofTestFunction_top_ae (μ := (volume : Measure _)) φ] with x h2 h3
      have hcx : (φ x : ℂ) = 0 := by
        have h3' : ComplexW12.toLp u x = (φ x : ℂ) := h3
        rw [h0] at h3'
        simpa [Pi.zero_apply] using h3'.symm.trans h2
      exact Complex.ofReal_eq_zero.1 hcx
    have hall := (φ.continuous.ae_eq_iff_eq volume continuous_const).1 hzero
    have h1 : φ 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
    linarith [congrFun hall 0]
  exact ⟨u, fun h ↦ hlp (by rw [h, map_zero]), hlp⟩

instance : Nontrivial (ComplexW12 (volume : Measure (EuclideanSpace ℝ (Fin 2))) ⊤) :=
  let ⟨u, hu, _⟩ := exists_nonzero_complexW12_plane; ⟨⟨u, 0, hu⟩⟩

end ComplexW12Witnesses

end MagneticSchrodinger

end

end
