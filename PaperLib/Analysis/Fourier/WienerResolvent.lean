module

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Fourier.FourierTransform
public import TauCeti.Analysis.Normed.Algebra.Unitization.Basic

import PaperLib.Analysis.Fourier.PaleyWienerConvex
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Fourier.ExpNegAbs
import TauCeti.Analysis.Normed.Algebra.Character.Basic

/-!
# Continuous $L^1(E)$ Convolution Algebra, Gelfand Characters, and Wiener's Resolvent Theorem

On a finite-dimensional real inner product space $E$ with Lebesgue measure, integrable complex
functions modulo a.e. equality form a commutative nonunital Banach algebra
`MeasureTheory.AddL1ConvAlgebra E` under convolution. Every nonzero complex algebra character on
`AddL1ConvAlgebra E` equals `fourierEvalHom ξ` for a unique `ξ : E`, and passing to the $\ell^1$
unitization `WithLp 1 (Unitization ℂ (AddL1ConvAlgebra E))` yields Wiener's $L^1(E)$ resolvent
theorem.

## Main declarations

* `MeasureTheory.AddL1ConvAlgebra`, `MeasureTheory.AddL1ConvAlgebra.linearIsometryEquiv`,
  `MeasureTheory.AddL1ConvAlgebra.norm_mul_le`,
  `MeasureTheory.AddL1ConvAlgebra.instNonUnitalNormedCommRing`: the $L^1(E, \mathbb{C})$ convolution
  Banach algebra.
* `MeasureTheory.AddL1ConvAlgebra.fourierEvalHom`, `MeasureTheory.AddL1ConvAlgebra.translate`,
  `MeasureTheory.AddL1ConvAlgebra.continuous_translate_left`: Fourier characters and spatial
  translation.
* `MeasureTheory.AddL1ConvAlgebra.integral_smul_translate_eq_mul`,
  `MeasureTheory.AddL1ConvAlgebra.existsUnique_fourierEvalHom_eq`,
  `MeasureTheory.AddL1ConvAlgebra.unitization_algHom_eq_aug_or_existsUnique_fourier`: Bochner
  convolution representation and Gelfand character classification.
* `MeasureTheory.AddL1ConvAlgebra.isUnit_one_add_unitizationInrL_iff`,
  `MeasureTheory.AddL1ConvAlgebra.exists_add_mul_eq_iff`,
  `MeasureTheory.Integrable.exists_fourier_one_add_mul_eq_iff`,
  `MeasureTheory.Integrable.exists_fourier_eq_div_one_add_iff`: Wiener's $L^1(E)$ resolvent
  theorems.
* `MeasureTheory.exists_integrable_fourier_resolvent_exp_neg_abs`,
  `MeasureTheory.not_exists_integrable_fourier_resolvent_neg_half_exp_neg_abs`: positive and
  sharpness examples on $\mathbb{R}$.

## References

* Trinh Tuan, *Boundedness in $L_p$ spaces for the Hartley-Fourier convolutions operator and
  their applications*, arXiv:2306.12378 (2023) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter Set Topology
open scoped Convolution ENNReal FourierTransform InnerProductSpace Real RealInnerProductSpace

namespace MeasureTheory

/-- The continuous $L^1(E, \mathbb{C})$ convolution algebra wrapping `Lp ℂ 1 (volume : Measure E)`
via `toConv` and `ofConv`. -/
@[ext]
structure AddL1ConvAlgebra (E : Type*) [MeasureSpace E] where
  /-- Regard an $L^1(E, \mathbb{C})$ class as an element of the convolution algebra. -/
  toConv ::
  /-- The underlying $L^1(E, \mathbb{C})$ equivalence class. -/
  ofConv : Lp ℂ 1 (volume : Measure E)

namespace AddL1ConvAlgebra

section MeasureSpace
variable {E : Type*} [MeasureSpace E]

@[simp] theorem ofConv_toConv (f : Lp ℂ 1 (volume : Measure E)) :
    (toConv f : AddL1ConvAlgebra E).ofConv = f := (rfl)

@[simp] theorem toConv_ofConv (a : AddL1ConvAlgebra E) : toConv a.ofConv = a := (rfl)

/-- `ofConv` is injective on `AddL1ConvAlgebra E`. -/
theorem ofConv_injective :
    Function.Injective (ofConv : AddL1ConvAlgebra E → Lp ℂ 1 (volume : Measure E)) :=
  fun _ _ ↦ AddL1ConvAlgebra.ext

variable (E) in
/-- Equivalence between `AddL1ConvAlgebra E` and `Lp ℂ 1 (volume : Measure E)`. -/
def equiv : AddL1ConvAlgebra E ≃ Lp ℂ 1 (volume : Measure E) :=
  ⟨ofConv, toConv, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =] theorem equiv_apply (a : AddL1ConvAlgebra E) : equiv E a = a.ofConv := (rfl)

@[simp, grind =] theorem equiv_symm_apply (f : Lp ℂ 1 (volume : Measure E)) :
    (equiv E).symm f = toConv f := (rfl)

/-- Additive commutative group structure on `AddL1ConvAlgebra E`. -/
instance instAddCommGroup : AddCommGroup (AddL1ConvAlgebra E) := (equiv E).addCommGroup

variable (E) in
/-- Additive equivalence between `AddL1ConvAlgebra E` and `Lp ℂ 1 (volume : Measure E)`. -/
def addEquiv : AddL1ConvAlgebra E ≃+ Lp ℂ 1 (volume : Measure E) :=
  { equiv E with map_add' _ _ := rfl }

@[simp, grind =] theorem addEquiv_apply (a : AddL1ConvAlgebra E) : addEquiv E a = a.ofConv := (rfl)

@[simp, grind =] theorem addEquiv_symm_apply (f : Lp ℂ 1 (volume : Measure E)) :
    (addEquiv E).symm f = toConv f := (rfl)

/-- Complex module structure on `AddL1ConvAlgebra E`. -/
instance instModule : Module ℂ (AddL1ConvAlgebra E) := (addEquiv E).module ℂ

@[simp, grind =] theorem ofConv_zero : (0 : AddL1ConvAlgebra E).ofConv = 0 := (rfl)

@[simp, grind =] theorem ofConv_add (a b : AddL1ConvAlgebra E) :
    (a + b).ofConv = a.ofConv + b.ofConv := (rfl)

@[simp, grind =] theorem ofConv_neg (a : AddL1ConvAlgebra E) : (-a).ofConv = -a.ofConv := (rfl)

@[simp, grind =] theorem ofConv_sub (a b : AddL1ConvAlgebra E) :
    (a - b).ofConv = a.ofConv - b.ofConv := (rfl)

@[simp, grind =] theorem ofConv_smul (c : ℂ) (a : AddL1ConvAlgebra E) :
    (c • a).ofConv = c • a.ofConv := (rfl)

variable (E) in
/-- Complex linear equivalence between `AddL1ConvAlgebra E` and `Lp ℂ 1 (volume : Measure E)`. -/
def linearEquiv : AddL1ConvAlgebra E ≃ₗ[ℂ] Lp ℂ 1 (volume : Measure E) :=
  { addEquiv E with map_smul' _ _ := rfl }

@[simp, grind =] theorem linearEquiv_apply (a : AddL1ConvAlgebra E) :
    linearEquiv E a = a.ofConv := (rfl)

@[simp, grind =] theorem linearEquiv_symm_apply (f : Lp ℂ 1 (volume : Measure E)) :
    (linearEquiv E).symm f = toConv f := (rfl)

/-- Normed additive commutative group structure on `AddL1ConvAlgebra E` induced by `ofConv`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (AddL1ConvAlgebra E) :=
  NormedAddCommGroup.induced _ _ (linearEquiv E : AddL1ConvAlgebra E ≃ₗ[ℂ] _)
    (linearEquiv E).injective

/-- Normed complex vector space structure on `AddL1ConvAlgebra E` induced by `ofConv`. -/
instance instNormedSpace : NormedSpace ℂ (AddL1ConvAlgebra E) :=
  NormedSpace.induced ℂ _ _ (linearEquiv E : AddL1ConvAlgebra E ≃ₗ[ℂ] _)

/-- Definitional formula `‖a‖ = ‖a.ofConv‖` for the $L^1$ norm on `AddL1ConvAlgebra E`. -/
theorem norm_def (a : AddL1ConvAlgebra E) : ‖a‖ = ‖a.ofConv‖ := (rfl)

@[simp, grind =] theorem norm_ofConv (a : AddL1ConvAlgebra E) : ‖a.ofConv‖ = ‖a‖ := (rfl)

@[simp, grind =] theorem norm_toConv (f : Lp ℂ 1 (volume : Measure E)) :
    ‖(toConv f : AddL1ConvAlgebra E)‖ = ‖f‖ := (rfl)

variable (E) in
/-- Linear isometric equivalence between `AddL1ConvAlgebra E` and `Lp ℂ 1 (volume : Measure E)`. -/
def linearIsometryEquiv : AddL1ConvAlgebra E ≃ₗᵢ[ℂ] Lp ℂ 1 (volume : Measure E) :=
  { linearEquiv E with norm_map' := norm_ofConv }

@[simp, grind =] theorem linearIsometryEquiv_apply (a : AddL1ConvAlgebra E) :
    linearIsometryEquiv E a = a.ofConv := (rfl)

@[simp, grind =] theorem linearIsometryEquiv_symm_apply (f : Lp ℂ 1 (volume : Measure E)) :
    (linearIsometryEquiv E).symm f = toConv f := (rfl)

/-- Completeness of `AddL1ConvAlgebra E` inherited from `Lp ℂ 1 (volume : Measure E)`. -/
instance instCompleteSpace : CompleteSpace (AddL1ConvAlgebra E) :=
  (linearIsometryEquiv E).toIsometryEquiv.completeSpace_iff.2 inferInstance

/-- Every representative of `a.ofConv` is Bochner integrable with respect to `volume`. -/
theorem integrable_ofConv (a : AddL1ConvAlgebra E) : Integrable (⇑a.ofConv) volume :=
  L1.integrable_coeFn a.ofConv
end MeasureSpace

section Convolution
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Convolution multiplication on `AddL1ConvAlgebra E` induced by bilinear complex
multiplication. -/
instance instMul : Mul (AddL1ConvAlgebra E) where
  mul f g := toConv <| ((L1.integrable_coeFn f.ofConv).integrable_convolution
    (ContinuousLinearMap.mul ℂ ℂ) (L1.integrable_coeFn g.ofConv)).toL1 _

/-- Definitional formula for convolution multiplication on `AddL1ConvAlgebra E`. -/
theorem mul_def (f g : AddL1ConvAlgebra E) :
    f * g = toConv (((L1.integrable_coeFn f.ofConv).integrable_convolution
      (ContinuousLinearMap.mul ℂ ℂ) (L1.integrable_coeFn g.ofConv)).toL1 _) := (rfl)

/-- Any representative of `(f * g).ofConv` agrees a.e. with the convolution of `f` and `g`. -/
theorem coeFn_ofConv_mul (f g : AddL1ConvAlgebra E) :
    ⇑(f * g).ofConv =ᵐ[volume] (⇑f.ofConv) ⋆[ContinuousLinearMap.mul ℂ ℂ] (⇑g.ofConv) :=
  ((L1.integrable_coeFn f.ofConv).integrable_convolution
    (ContinuousLinearMap.mul ℂ ℂ) (L1.integrable_coeFn g.ofConv)).coeFn_toL1

/-- Convolution in `AddL1ConvAlgebra E` is carried to pointwise multiplication by `𝓕`. -/
@[simp, grind =]
theorem fourier_ofConv_mul (f g : AddL1ConvAlgebra E) (ξ : E) :
    𝓕 (⇑(f * g).ofConv) ξ = 𝓕 (⇑f.ofConv) ξ * 𝓕 (⇑g.ofConv) ξ := by
  rw [Real.fourier_congr_ae (coeFn_ofConv_mul f g),
    Real.fourier_mul_convolution_eq (L1.integrable_coeFn f.ofConv)
      (L1.integrable_coeFn g.ofConv) ξ]

private lemma fourier_ofConv_zero (ξ : E) : 𝓕 (⇑(0 : AddL1ConvAlgebra E).ofConv) ξ = 0 := by
  change Real.Lp.fourierTransformCLM E ℂ 0 ξ = 0; rw [map_zero]; rfl

private lemma fourier_ofConv_add (a b : AddL1ConvAlgebra E) (ξ : E) :
    𝓕 (⇑(a + b).ofConv) ξ = 𝓕 (⇑a.ofConv) ξ + 𝓕 (⇑b.ofConv) ξ := by
  change Real.Lp.fourierTransformCLM E ℂ (a.ofConv + b.ofConv) ξ = _; rw [map_add]; rfl

private lemma fourier_ofConv_smul (c : ℂ) (a : AddL1ConvAlgebra E) (ξ : E) :
    𝓕 (⇑(c • a).ofConv) ξ = c * 𝓕 (⇑a.ofConv) ξ := by
  change Real.Lp.fourierTransformCLM E ℂ (c • a.ofConv) ξ = _; rw [map_smul]; rfl

/-- Elements of `AddL1ConvAlgebra E` with identical Fourier transforms are equal. -/
theorem ext_of_fourier_eq {f g : AddL1ConvAlgebra E}
    (h : ∀ ξ : E, 𝓕 (⇑f.ofConv) ξ = 𝓕 (⇑g.ofConv) ξ) : f = g := by
  rw [← sub_eq_zero]; apply AddL1ConvAlgebra.ext; rw [ofConv_zero]
  have hzero : 𝓕 (⇑(f - g).ofConv) =ᵐ[volume] 0 := Filter.Eventually.of_forall fun ξ ↦ by
    change Real.Lp.fourierTransformCLM E ℂ (f.ofConv - g.ofConv) ξ = 0
    rw [map_sub]; exact sub_eq_zero.mpr (h ξ)
  exact Lp.ext_iff.mpr <| ((L1.integrable_coeFn (f - g).ofConv).ae_eq_zero_of_fourier_ae_eq_zero
    hzero).trans (Lp.coeFn_zero ℂ 1 volume).symm

/-- Young's $L^1$ submultiplicativity inequality `‖f * g‖ ≤ ‖f‖ * ‖g‖` on `AddL1ConvAlgebra E`. -/
theorem norm_mul_le (f g : AddL1ConvAlgebra E) : ‖f * g‖ ≤ ‖f‖ * ‖g‖ := by
  rw [← norm_ofConv, ← norm_ofConv f, ← norm_ofConv g, Lp.norm_def, Lp.norm_def, Lp.norm_def,
    eLpNorm_congr_ae (coeFn_ofConv_mul f g), ← ENNReal.toReal_mul]
  have hL : ‖ContinuousLinearMap.mul ℂ ℂ‖ₑ ≤ 1 := by
    rw [← ENNReal.ofReal_one, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (ContinuousLinearMap.opNorm_mul_le ℂ ℂ)
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_lt_top f.ofConv).ne
    (Lp.eLpNorm_lt_top g.ofConv).ne) ((eLpNorm_convolution_le (ContinuousLinearMap.mul ℂ ℂ)
      (Lp.aestronglyMeasurable f.ofConv) (Lp.aestronglyMeasurable g.ofConv) le_rfl).trans ?_)
  calc ‖ContinuousLinearMap.mul ℂ ℂ‖ₑ * eLpNorm (⇑f.ofConv) 1 volume *
        eLpNorm (⇑g.ofConv) 1 volume
      ≤ 1 * eLpNorm (⇑f.ofConv) 1 volume * eLpNorm (⇑g.ofConv) 1 volume := by gcongr
    _ = eLpNorm (⇑f.ofConv) 1 volume * eLpNorm (⇑g.ofConv) 1 volume := by rw [one_mul]

/-- Commutative nonunital normed ring structure on `AddL1ConvAlgebra E` under convolution. -/
instance instNonUnitalNormedCommRing : NonUnitalNormedCommRing (AddL1ConvAlgebra E) where
  __ := instNormedAddCommGroup
  mul := (· * ·)
  left_distrib a b c := ext_of_fourier_eq fun ξ ↦ by
    simp only [fourier_ofConv_mul, fourier_ofConv_add, mul_add]
  right_distrib a b c := ext_of_fourier_eq fun ξ ↦ by
    simp only [fourier_ofConv_mul, fourier_ofConv_add, add_mul]
  zero_mul a := ext_of_fourier_eq fun ξ ↦ by
    simp only [fourier_ofConv_mul, fourier_ofConv_zero, zero_mul]
  mul_zero a := ext_of_fourier_eq fun ξ ↦ by
    simp only [fourier_ofConv_mul, fourier_ofConv_zero, mul_zero]
  mul_assoc a b c := ext_of_fourier_eq fun ξ ↦ by simp only [fourier_ofConv_mul, mul_assoc]
  mul_comm a b := ext_of_fourier_eq fun ξ ↦ by simp only [fourier_ofConv_mul, mul_comm]
  norm_mul_le := norm_mul_le

/-- Scalar tower compatibility `c • (f * g) = (c • f) * g` on `AddL1ConvAlgebra E`. -/
instance instIsScalarTower : IsScalarTower ℂ (AddL1ConvAlgebra E) (AddL1ConvAlgebra E) where
  smul_assoc c f g := ext_of_fourier_eq fun ξ ↦ by
    simp only [smul_eq_mul, fourier_ofConv_mul, fourier_ofConv_smul, mul_assoc]

/-- Scalar commutativity `c • (f * g) = f * (c • g)` on `AddL1ConvAlgebra E`. -/
instance instSMulCommClass : SMulCommClass ℂ (AddL1ConvAlgebra E) (AddL1ConvAlgebra E) where
  smul_comm c f g := ext_of_fourier_eq fun ξ ↦ by
    simp only [smul_eq_mul, fourier_ofConv_mul, fourier_ofConv_smul, mul_left_comm]

/-- Pointwise evaluation of the Fourier transform at frequency `ξ : E` as a nonunital complex
algebra homomorphism `AddL1ConvAlgebra E →ₙₐ[ℂ] ℂ`. -/
def fourierEvalHom (ξ : E) : AddL1ConvAlgebra E →ₙₐ[ℂ] ℂ where
  toFun f := 𝓕 (⇑f.ofConv) ξ
  map_smul' c f := fourier_ofConv_smul c f ξ
  map_zero' := fourier_ofConv_zero ξ
  map_add' f g := fourier_ofConv_add f g ξ
  map_mul' f g := fourier_ofConv_mul f g ξ

/-- Definitional formula for `fourierEvalHom ξ`. -/
theorem fourierEvalHom_def (ξ : E) :
    ⇑(fourierEvalHom (E := E) ξ) = fun f : AddL1ConvAlgebra E ↦ 𝓕 (⇑f.ofConv) ξ := (rfl)

@[simp, grind =] theorem fourierEvalHom_apply (ξ : E) (f : AddL1ConvAlgebra E) :
    fourierEvalHom ξ f = 𝓕 (⇑f.ofConv) ξ := (rfl)

/-- Every Fourier evaluation character `fourierEvalHom ξ` is contractive. -/
theorem norm_fourierEvalHom_le (ξ : E) (f : AddL1ConvAlgebra E) : ‖fourierEvalHom ξ f‖ ≤ ‖f‖ :=
  NonUnitalAlgHom.norm_apply_le_self (fourierEvalHom ξ) f

/-- Evaluation characters `fourierEvalHom ξ` separate points of `AddL1ConvAlgebra E`. -/
theorem ext_of_fourierEvalHom_eq {f g : AddL1ConvAlgebra E}
    (h : ∀ ξ : E, fourierEvalHom ξ f = fourierEvalHom ξ g) : f = g := ext_of_fourier_eq h

/-- Every Fourier evaluation character `fourierEvalHom ξ` is nonzero, witnessed by the Gaussian
`x ↦ Complex.exp (-π * ‖x‖ ^ 2)`. -/
theorem fourierEvalHom_ne_zero (ξ : E) : fourierEvalHom (E := E) ξ ≠ 0 := by
  let g : E → ℂ := fun x ↦ Complex.exp (-(Real.pi : ℂ) * ‖x‖ ^ 2)
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hfg (w : E) : 𝓕 g w = Complex.exp (-(Real.pi : ℂ) * ‖w‖ ^ 2) := by
    have h := fourier_gaussian_innerProductSpace (V := E) (b := (Real.pi : ℂ))
      (by simpa using Real.pi_pos) w
    rw [div_self hpi, Complex.one_cpow, one_mul] at h
    exact h.trans (by congr 1; field_simp [hpi])
  have hg : Integrable g volume := by
    by_contra hnot
    have h0 : 𝓕 g 0 = 0 := by rw [Real.fourier_eq]; simp [integral_undef hnot]
    exact Complex.exp_ne_zero _ (hfg 0 ▸ h0)
  intro hz; have he := DFunLike.congr_fun hz (toConv (hg.toL1 g))
  rw [fourierEvalHom_apply, ofConv_toConv, Real.fourier_congr_ae hg.coeFn_toL1, hfg ξ] at he
  exact Complex.exp_ne_zero _ he

/-- Spatial translation `(translate v f)(x) = f(x - v)` on `AddL1ConvAlgebra E`. -/
def translate (v : E) (f : AddL1ConvAlgebra E) : AddL1ConvAlgebra E :=
  toConv (Lp.compMeasurePreserving (fun x : E ↦ x - v)
    (measurePreserving_sub_right volume v) f.ofConv)

/-- Definitional formula for `translate v f`. -/
theorem translate_def (v : E) (f : AddL1ConvAlgebra E) :
    translate v f = toConv (Lp.compMeasurePreserving (fun x : E ↦ x - v)
      (measurePreserving_sub_right volume v) f.ofConv) := (rfl)

/-- Underlying $L^1$ formula for `translate v f`. -/
theorem ofConv_translate (v : E) (f : AddL1ConvAlgebra E) :
    (translate v f).ofConv = Lp.compMeasurePreserving (fun x : E ↦ x - v)
      (measurePreserving_sub_right volume v) f.ofConv := (rfl)

/-- Almost-everywhere evaluation formula `(translate v f).ofConv x = f.ofConv (x - v)`. -/
theorem coeFn_ofConv_translate (v : E) (f : AddL1ConvAlgebra E) :
    ⇑(translate v f).ofConv =ᵐ[volume] fun x ↦ f.ofConv (x - v) :=
  Lp.coeFn_compMeasurePreserving f.ofConv (measurePreserving_sub_right volume v)

/-- Spatial translation on `AddL1ConvAlgebra E` is isometric. -/
@[simp, grind =]
theorem norm_translate (v : E) (f : AddL1ConvAlgebra E) : ‖translate v f‖ = ‖f‖ := by
  rw [← norm_ofConv, ← norm_ofConv f, ofConv_translate,
    Lp.norm_compMeasurePreserving f.ofConv (measurePreserving_sub_right volume v)]

/-- For fixed `f : AddL1ConvAlgebra E`, the orbit map `v ↦ translate v f` is continuous on `E`. -/
theorem continuous_translate_left (f : AddL1ConvAlgebra E) :
    Continuous fun v : E ↦ translate v f := by
  let T : E → C(E, E) := fun v ↦ ⟨fun x ↦ x - v, by fun_prop⟩
  have hT : Continuous T := ContinuousMap.continuous_of_continuous_uncurry T <| by
    dsimp only [T, Function.uncurry_apply_pair, ContinuousMap.coe_mk]; fun_prop
  exact (linearIsometryEquiv E).symm.continuous.comp <|
    continuous_const.compMeasurePreservingLp hT (fun v ↦ measurePreserving_sub_right volume v)
      ENNReal.one_ne_top

/-- Fourier evaluation carries spatial translation by `v` to multiplication by `𝐞 (-⟪v, ξ⟫_ℝ)`. -/
theorem fourierEvalHom_translate (ξ v : E) (f : AddL1ConvAlgebra E) :
    fourierEvalHom ξ (translate v f) = (𝐞 (-⟪v, ξ⟫_ℝ) : ℂ) * fourierEvalHom ξ f := by
  rw [fourierEvalHom_apply, fourierEvalHom_apply, Real.fourier_eq, Real.fourier_eq]
  have hcongr : (∫ x : E, 𝐞 (-⟪x, ξ⟫_ℝ) • (translate v f).ofConv x) =
      ∫ x : E, 𝐞 (-⟪x, ξ⟫_ℝ) • f.ofConv (x - v) :=
    integral_congr_ae <| (coeFn_ofConv_translate v f).mono fun x hx ↦ by dsimp only; rw [hx]
  have hsub := integral_sub_right_eq_self (μ := (volume : Measure E))
    (fun y : E ↦ 𝐞 (-⟪y + v, ξ⟫_ℝ) • f.ofConv y) v
  simp only [sub_add_cancel] at hsub; rw [hcongr, hsub, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only [Circle.smul_def, smul_eq_mul]
  rw [inner_add_left, neg_add_rev, AddChar.map_add_eq_mul, Circle.coe_mul, mul_assoc]

@[simp, grind =] theorem translate_zero (f : AddL1ConvAlgebra E) : translate 0 f = f :=
  ext_of_fourierEvalHom_eq fun ξ ↦ by rw [fourierEvalHom_translate]; simp

/-- Spatial translation satisfies `translate (u + v) f = translate u (translate v f)`. -/
theorem translate_add (u v : E) (f : AddL1ConvAlgebra E) :
    translate (u + v) f = translate u (translate v f) :=
  ext_of_fourierEvalHom_eq fun ξ ↦ by
    simp only [fourierEvalHom_translate, inner_add_left, neg_add, AddChar.map_add_eq_mul,
      Circle.coe_mul, mul_assoc]

/-- Spatial translation commutes with convolution on the left. -/
theorem translate_mul_left (v : E) (f g : AddL1ConvAlgebra E) :
    translate v f * g = translate v (f * g) :=
  ext_of_fourierEvalHom_eq fun ξ ↦ by
    rw [map_mul, fourierEvalHom_translate, fourierEvalHom_translate, map_mul, mul_assoc]

/-- Spatial translation commutes with convolution on the right. -/
theorem mul_translate_right (v : E) (f g : AddL1ConvAlgebra E) :
    f * translate v g = translate v (f * g) := by rw [mul_comm, translate_mul_left, mul_comm]

private lemma eq_of_fourierChar_neg_mul_eq {a b : ℝ}
    (h : ∀ t : ℝ, (𝐞 (-(a * t)) : ℂ) = (𝐞 (-(b * t)) : ℂ)) : a = b := by
  by_contra hne; let t : ℝ := (2 * (b - a))⁻¹
  have hmul : (𝐞 (-(a * t)) : ℂ) * (𝐞 (b * t) : ℂ) =
      (𝐞 (-(b * t)) : ℂ) * (𝐞 (b * t) : ℂ) := by rw [h t]
  rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul, ← Circle.coe_mul, ← AddChar.map_add_eq_mul,
    neg_add_cancel, AddChar.map_zero_eq_one, Circle.coe_one] at hmul
  have hdiff : -(a * t) + b * t = 1 / 2 := by
    have hsub : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    dsimp only [t]; field_simp [hsub]; ring
  rw [hdiff, Real.fourierChar_apply, show (↑(2 * Real.pi * (1 / 2 : ℝ)) : ℂ) * Complex.I =
    Real.pi * Complex.I by push_cast; ring, Complex.exp_pi_mul_I] at hmul
  norm_num at hmul

/-- Distinct frequencies induce distinct Fourier evaluation characters on `AddL1ConvAlgebra E`. -/
theorem fourierEvalHom_injective : Function.Injective (fourierEvalHom (E := E)) := by
  intro ξ₁ ξ₂ h
  obtain ⟨f₀, hf₀⟩ : ∃ f₀ : AddL1ConvAlgebra E, fourierEvalHom ξ₁ f₀ ≠ 0 := by
    have h0 := fourierEvalHom_ne_zero (E := E) ξ₁; contrapose! h0; ext f; exact h0 f
  refine ext_inner_left ℝ fun w ↦ eq_of_fourierChar_neg_mul_eq fun t ↦ ?_
  have hv := DFunLike.congr_fun h (translate (t • w) f₀)
  rw [fourierEvalHom_translate, fourierEvalHom_translate, (DFunLike.congr_fun h f₀).symm] at hv
  simpa [inner_smul_left, RCLike.conj_to_real, mul_comm t] using mul_right_cancel₀ hf₀ hv

private lemma existsUnique_freq_of_continuous_add_char {φ : ℝ → ℂ} (hcont : Continuous φ)
    (h0 : φ 0 = 1) (hadd : ∀ s t : ℝ, φ (s + t) = φ s * φ t) (hnorm : ∀ t : ℝ, ‖φ t‖ = 1) :
    ∃! ω : ℝ, ∀ t : ℝ, φ t = (𝐞 (-(ω * t)) : ℂ) := by
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp <|
    ((Complex.continuous_re.comp hcont).tendsto 0).eventually
      (Ici_mem_nhds (by rw [h0]; norm_num : (1 / 2 : ℝ) < (φ 0).re))
  let δ : ℝ := r / 2
  have hδ_pos : 0 < δ := half_pos hr_pos
  have hre_ge : ∀ t ∈ Icc 0 δ, (1 / 2 : ℝ) ≤ (φ t).re := fun t ht ↦ hr (y := t) <| by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; exact ht.2.trans_lt (half_lt_self hr_pos)
  let c : ℂ := ∫ t in (0 : ℝ)..δ, φ t
  have hc_ne : c ≠ 0 := fun hc0 ↦ by
    have hcre : c.re = ∫ t in (0 : ℝ)..δ, (φ t).re := by
      simpa [c] using
        (Complex.reCLM.intervalIntegral_comp_comm (hcont.intervalIntegrable 0 δ)).symm
    have hle : ∫ _ in (0 : ℝ)..δ, (1 / 2 : ℝ) ≤ ∫ t in (0 : ℝ)..δ, (φ t).re :=
      intervalIntegral.integral_mono_on hδ_pos.le intervalIntegrable_const
        ((Complex.continuous_re.comp hcont).intervalIntegrable 0 δ) hre_ge
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, ← hcre, hc0,
      Complex.zero_re] at hle
    linarith
  have hshift (x : ℝ) : c * φ x = (∫ u in (0 : ℝ)..(x + δ), φ u) - ∫ u in (0 : ℝ)..x, φ u := by
    have h1 : φ x * c = ∫ t in (0 : ℝ)..δ, φ (x + t) := by
      dsimp only [c]; rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t _ ↦ (hadd x t).symm
    rw [mul_comm, h1, intervalIntegral.integral_comp_add_left, add_zero]
    exact eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) 0 x)
      (hcont.intervalIntegrable (μ := volume) x (x + δ)))
  let α : ℂ := c⁻¹ * (φ δ - 1)
  have hderiv (x : ℝ) : HasDerivAt φ (α * φ x) x := by
    have hd1 := intervalIntegral.integral_hasDerivAt_right
      (hcont.intervalIntegrable (μ := volume) 0 x)
      (hcont.stronglyMeasurableAtFilter (volume : Measure ℝ) (𝓝 x)) hcont.continuousAt
    have hd2 : HasDerivAt (fun y : ℝ ↦ ∫ u in (0 : ℝ)..(y + δ), φ u) (φ (x + δ)) x := by
      simpa [Function.comp_def] using HasDerivAt.scomp (h := fun y : ℝ ↦ y + δ) x
        (intervalIntegral.integral_hasDerivAt_right
          (hcont.intervalIntegrable (μ := volume) 0 (x + δ))
          (hcont.stronglyMeasurableAtFilter (volume : Measure ℝ) (𝓝 (x + δ))) hcont.continuousAt)
        ((hasDerivAt_id' x).add_const δ)
    have hd_rhs : HasDerivAt (fun y : ℝ ↦ c⁻¹ *
        ((∫ u in (0 : ℝ)..(y + δ), φ u) - ∫ u in (0 : ℝ)..y, φ u)) (α * φ x) x := by
      convert (hd2.sub hd1).const_mul c⁻¹ using 1; dsimp only [α]; rw [hadd x δ]; ring
    exact hd_rhs.congr_of_eventuallyEq <| Filter.Eventually.of_forall fun y ↦ by
      dsimp only; rw [← hshift y, inv_mul_cancel_left₀ hc_ne]
  have hexp (x : ℝ) : φ x = Complex.exp (α * x) := by
    let G : ℝ → ℂ := fun y ↦ φ y * Complex.exp (-α * y)
    have hG (y : ℝ) : HasDerivAt G 0 y := by
      have hlin : HasDerivAt (fun z : ℝ ↦ -α * (z : ℂ)) (-α * 1) y :=
        (Complex.ofRealCLM.hasDerivAt (x := y)).const_mul (-α)
      convert (hderiv y).mul hlin.cexp using 1; ring
    have hc0 : G x = G 0 := is_const_of_deriv_eq_zero (fun y ↦ (hG y).differentiableAt)
      (fun y ↦ (hG y).deriv) x 0
    rw [show G 0 = 1 by simp [G, h0]] at hc0
    simpa [G, mul_assoc, ← Complex.exp_add] using
      congrArg (fun z : ℂ ↦ z * Complex.exp (α * x)) hc0
  have hα_re : α.re = 0 := by
    have hn1 : ‖Complex.exp α‖ = 1 := by simpa [hexp 1] using hnorm 1
    rw [Complex.norm_exp] at hn1; exact (Real.exp_eq_one_iff α.re).mp hn1
  let ω : ℝ := -α.im / (2 * Real.pi)
  have hω_eq (t : ℝ) : φ t = (𝐞 (-(ω * t)) : ℂ) := by
    rw [hexp t, Real.fourierChar_apply]; congr 1
    have hα_eq : α = (α.im : ℂ) * Complex.I := by
      conv_lhs => rw [← Complex.re_add_im α, hα_re]
      simp
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast mul_ne_zero two_ne_zero Real.pi_ne_zero
    rw [hα_eq]; dsimp only [ω]; push_cast; field_simp [hpi]
  exact ⟨ω, hω_eq, fun ω' hω' ↦
    (eq_of_fourierChar_neg_mul_eq fun t ↦ (hω_eq t).symm.trans (hω' t)).symm⟩

private def nonUnitalAlgHomCLM (ψ : AddL1ConvAlgebra E →ₙₐ[ℂ] ℂ) : AddL1ConvAlgebra E →L[ℂ] ℂ where
  toFun := ψ; map_add' := map_add ψ; map_smul' := map_smul ψ; cont := map_continuous ψ

/-- For `g, f : AddL1ConvAlgebra E`, the vector-valued map `v ↦ (g.ofConv v) • translate v f` is
Bochner integrable in `AddL1ConvAlgebra E` and integrates to `g * f`. -/
theorem integral_smul_translate_eq_mul (g f : AddL1ConvAlgebra E) :
    Integrable (fun v : E ↦ (g.ofConv v) • translate v f) volume ∧
      (∫ v : E, (g.ofConv v) • translate v f) = g * f := by
  have hint : Integrable (fun v : E ↦ (g.ofConv v) • translate v f) volume :=
    ((L1.integrable_coeFn g.ofConv).norm.mul_const ‖f‖).mono'
      ((Lp.aestronglyMeasurable g.ofConv).smul (continuous_translate_left f).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun v ↦ by rw [norm_smul, norm_translate])
  refine ⟨hint, ext_of_fourierEvalHom_eq fun η ↦ ?_⟩
  have hcomm := (nonUnitalAlgHomCLM (fourierEvalHom η)).integral_comp_comm hint
  change nonUnitalAlgHomCLM (fourierEvalHom η) (∫ v : E, (g.ofConv v) • translate v f) =
    fourierEvalHom η (g * f)
  rw [← hcomm, map_mul]
  calc (∫ v : E, nonUnitalAlgHomCLM (fourierEvalHom η) ((g.ofConv v) • translate v f))
      = ∫ v : E, ((𝐞 (-⟪v, η⟫_ℝ) : ℂ) * g.ofConv v) * fourierEvalHom η f :=
        integral_congr_ae <| Filter.Eventually.of_forall fun v ↦ by
          change fourierEvalHom η ((g.ofConv v) • translate v f) = _
          rw [map_smul, fourierEvalHom_translate, smul_eq_mul]; ring
    _ = (∫ v : E, (𝐞 (-⟪v, η⟫_ℝ) : ℂ) * g.ofConv v) * fourierEvalHom η f := integral_mul_const _ _
    _ = fourierEvalHom η g * fourierEvalHom η f := by
      rw [fourierEvalHom_apply, Real.fourier_eq]; rfl

/-- **Gelfand character classification for $L^1(E, \mathbb{C})$.** Every nonzero complex algebra
homomorphism `ψ : AddL1ConvAlgebra E →ₙₐ[ℂ] ℂ` equals `fourierEvalHom ξ` for a unique `ξ : E`. -/
theorem existsUnique_fourierEvalHom_eq {ψ : AddL1ConvAlgebra E →ₙₐ[ℂ] ℂ} (hψ : ψ ≠ 0) :
    ∃! ξ : E, ψ = fourierEvalHom ξ := by
  obtain ⟨f₀, hf₀⟩ : ∃ f₀ : AddL1ConvAlgebra E, ψ f₀ ≠ 0 := by contrapose! hψ; ext f; exact hψ f
  let γ : E → ℂ := fun v ↦ ψ (translate v f₀) / ψ f₀
  have hγ0 : γ 0 = 1 := by simp [γ, hf₀]
  have hγ_cont : Continuous γ :=
    ((map_continuous ψ).comp (continuous_translate_left f₀)).div_const (ψ f₀)
  have hψ_trans (v : E) (g : AddL1ConvAlgebra E) : ψ (translate v g) = γ v * ψ g := by
    have hmul : ψ (translate v g) * ψ f₀ = ψ g * ψ (translate v f₀) := by
      rw [← map_mul, translate_mul_left, ← mul_translate_right, map_mul]
    dsimp only [γ]; rw [div_mul_eq_mul_div, eq_div_iff hf₀]; linear_combination hmul
  have hγ_add (u v : E) : γ (u + v) = γ u * γ v := by
    dsimp only [γ]; rw [translate_add, hψ_trans u (translate v f₀), mul_div_assoc]
  have hγ_le (v : E) : ‖γ v‖ ≤ 1 := by
    by_contra! hgt
    have hpow (n : ℕ) : γ (n • v) = (γ v) ^ n := by
      induction n with
      | zero => simp [hγ0]
      | succ n ih => rw [succ_nsmul, hγ_add, ih, pow_succ]
    have hbd (n : ℕ) : ‖γ v‖ ^ n ≤ ‖f₀‖ / ‖ψ f₀‖ := by
      rw [← norm_pow, ← hpow n]; dsimp only [γ]; rw [norm_div]; gcongr
      exact (NonUnitalAlgHom.norm_apply_le_self ψ (translate (n • v) f₀)).trans_eq
        (norm_translate (n • v) f₀)
    obtain ⟨N, hN⟩ :=
      ((tendsto_pow_atTop_atTop_of_one_lt hgt).eventually_gt_atTop (‖f₀‖ / ‖ψ f₀‖)).exists
    exact (hbd N).not_gt hN
  have hγ_norm (v : E) : ‖γ v‖ = 1 := by
    refine le_antisymm (hγ_le v) ?_
    have hprod : ‖γ v‖ * ‖γ (-v)‖ = 1 := by
      rw [← norm_mul, ← hγ_add, add_neg_cancel, hγ0, norm_one]
    nlinarith [hγ_le (-v), norm_nonneg (γ v)]
  have hray (w : E) : ∃! ω : ℝ, ∀ t : ℝ, γ (t • w) = (𝐞 (-(ω * t)) : ℂ) :=
    existsUnique_freq_of_continuous_add_char
      (hγ_cont.comp (continuous_id.smul continuous_const)) (by simp [hγ0])
      (fun s t ↦ by rw [add_smul, hγ_add]) (fun t ↦ hγ_norm (t • w))
  let ℓfun : E → ℝ := fun w ↦ (hray w).choose
  have hℓ_spec (w : E) (t : ℝ) : γ (t • w) = (𝐞 (-(ℓfun w * t)) : ℂ) := (hray w).choose_spec.1 t
  have hℓ_uniq (w : E) (ω : ℝ) (hω : ∀ t : ℝ, γ (t • w) = (𝐞 (-(ω * t)) : ℂ)) : ω = ℓfun w :=
    (hray w).choose_spec.2 ω hω
  let ℓ : E →ₗ[ℝ] ℝ :=
    { toFun := ℓfun
      map_add' w₁ w₂ := (hℓ_uniq (w₁ + w₂) (ℓfun w₁ + ℓfun w₂) fun t ↦ by
        rw [smul_add, hγ_add, hℓ_spec, hℓ_spec, ← Circle.coe_mul, ← AddChar.map_add_eq_mul]
        congr 2; ring).symm
      map_smul' r w := (hℓ_uniq (r • w) (r * ℓfun w) fun t ↦ by
        rw [← mul_smul, hℓ_spec]; congr 2; ring).symm }
  let ξ : E := (InnerProductSpace.toDual ℝ E).symm ℓ.toContinuousLinearMap
  have hγ_eq (v : E) : γ v = (𝐞 (-⟪v, ξ⟫_ℝ) : ℂ) := by
    have hξ_inner : ⟪v, ξ⟫_ℝ = ℓfun v := by
      rw [real_inner_comm]; change InnerProductSpace.toDual ℝ E ξ v = ℓ v
      rw [LinearIsometryEquiv.apply_symm_apply]; rfl
    simpa [hξ_inner] using hℓ_spec v 1
  have hψ_eq : ψ = fourierEvalHom ξ := by
    ext g; obtain ⟨hint, hconv⟩ := integral_smul_translate_eq_mul g f₀
    have hcomm := (nonUnitalAlgHomCLM ψ).integral_comp_comm hint
    refine mul_right_cancel₀ hf₀ ?_
    calc ψ g * ψ f₀ = nonUnitalAlgHomCLM ψ (∫ v : E, (g.ofConv v) • translate v f₀) := by
          rw [hconv]; exact (map_mul ψ g f₀).symm
      _ = ∫ v : E, ((𝐞 (-⟪v, ξ⟫_ℝ) : ℂ) * g.ofConv v) * ψ f₀ := by
          rw [← hcomm]; refine integral_congr_ae <| Filter.Eventually.of_forall fun v ↦ ?_
          change ψ ((g.ofConv v) • translate v f₀) = _
          rw [map_smul, smul_eq_mul, hψ_trans v f₀, hγ_eq v]; ring
      _ = fourierEvalHom ξ g * ψ f₀ := by
          rw [integral_mul_const, fourierEvalHom_apply, Real.fourier_eq]; rfl
  exact ⟨ξ, hψ_eq, fun ξ' hξ' ↦ fourierEvalHom_injective (hξ'.symm.trans hψ_eq)⟩

/-- Augmentation character `u ↦ (WithLp.ofLp u).fst` on
`WithLp 1 (Unitization ℂ (AddL1ConvAlgebra E))`. -/
def unitizationAugHom : WithLp 1 (Unitization ℂ (AddL1ConvAlgebra E)) →ₐ[ℂ] ℂ :=
  (Unitization.lift (0 : AddL1ConvAlgebra E →ₙₐ[ℂ] ℂ)).comp (WithLp.unitizationAlgEquiv ℂ).toAlgHom

/-- Definitional formula for `unitizationAugHom`. -/
theorem unitizationAugHom_def :
    unitizationAugHom (E := E) = (Unitization.lift (0 : AddL1ConvAlgebra E →ₙₐ[ℂ] ℂ)).comp
      (WithLp.unitizationAlgEquiv ℂ).toAlgHom := (rfl)

@[simp, grind =] theorem unitizationAugHom_apply
    (u : WithLp 1 (Unitization ℂ (AddL1ConvAlgebra E))) :
    unitizationAugHom u = (WithLp.ofLp u).fst := by simp [unitizationAugHom_def]

/-- Unital character on `WithLp 1 (Unitization ℂ (AddL1ConvAlgebra E))` extending
`fourierEvalHom ξ`. -/
def unitizationFourierHom (ξ : E) : WithLp 1 (Unitization ℂ (AddL1ConvAlgebra E)) →ₐ[ℂ] ℂ :=
  (Unitization.lift (fourierEvalHom ξ)).comp (WithLp.unitizationAlgEquiv ℂ).toAlgHom

/-- Definitional formula for `unitizationFourierHom ξ`. -/
theorem unitizationFourierHom_def (ξ : E) :
    unitizationFourierHom ξ = (Unitization.lift (fourierEvalHom ξ)).comp
      (WithLp.unitizationAlgEquiv ℂ).toAlgHom := (rfl)

@[simp, grind =] theorem unitizationFourierHom_apply (ξ : E)
    (u : WithLp 1 (Unitization ℂ (AddL1ConvAlgebra E))) :
    unitizationFourierHom ξ u = (WithLp.ofLp u).fst + fourierEvalHom ξ (WithLp.ofLp u).snd := by
  simp [unitizationFourierHom_def]

/-- Every unital complex character of `WithLp 1 (Unitization ℂ (AddL1ConvAlgebra E))` is either
`unitizationAugHom` or `unitizationFourierHom ξ` for a unique `ξ : E`. -/
theorem unitization_algHom_eq_aug_or_existsUnique_fourier
    (χ : WithLp 1 (Unitization ℂ (AddL1ConvAlgebra E)) →ₐ[ℂ] ℂ) :
    χ = unitizationAugHom ∨ ∃! ξ : E, χ = unitizationFourierHom ξ := by
  let e := WithLp.unitizationAlgEquiv (𝕜 := ℂ) (A := AddL1ConvAlgebra E) ℂ
  let eqv :
      (AddL1ConvAlgebra E →ₙₐ[ℂ] ℂ) ≃ (WithLp 1 (Unitization ℂ (AddL1ConvAlgebra E)) →ₐ[ℂ] ℂ) :=
    Unitization.lift.trans ⟨fun φ ↦ φ.comp e.toAlgHom, fun ψ ↦ ψ.comp e.symm.toAlgHom,
      fun φ ↦ DFunLike.ext _ _ fun x ↦ by simp [e], fun ψ ↦ DFunLike.ext _ _ fun u ↦ by simp [e]⟩
  let ψ : AddL1ConvAlgebra E →ₙₐ[ℂ] ℂ := eqv.symm χ
  have hχ_eq (φ : AddL1ConvAlgebra E →ₙₐ[ℂ] ℂ) : χ = eqv φ ↔ ψ = φ :=
    ⟨fun h ↦ by dsimp only [ψ]; rw [h, eqv.symm_apply_apply],
      fun h ↦ by rw [← h, eqv.apply_symm_apply]⟩
  by_cases hψ : ψ = 0
  · exact Or.inl ((hχ_eq 0).mpr hψ)
  · obtain ⟨ξ, hξ, huniq⟩ := existsUnique_fourierEvalHom_eq hψ
    exact Or.inr ⟨ξ, (hχ_eq (fourierEvalHom ξ)).mpr hξ,
      fun ξ' hξ' ↦ huniq ξ' ((hχ_eq (fourierEvalHom ξ')).mp hξ')⟩

/-- An element `u` of `WithLp 1 (Unitization ℂ (AddL1ConvAlgebra E))` is invertible iff
`(WithLp.ofLp u).fst ≠ 0` and `(WithLp.ofLp u).fst + fourierEvalHom ξ (WithLp.ofLp u).snd ≠ 0` for
every `ξ : E`. -/
theorem isUnit_unitization_iff (u : WithLp 1 (Unitization ℂ (AddL1ConvAlgebra E))) :
    IsUnit u ↔ (WithLp.ofLp u).fst ≠ 0 ∧
      ∀ ξ : E, (WithLp.ofLp u).fst + fourierEvalHom ξ (WithLp.ofLp u).snd ≠ 0 := by
  refine ⟨fun hu ↦ ⟨?_, fun ξ ↦ ?_⟩, fun ⟨hfst, hξ⟩ ↦ ?_⟩
  · simpa using (hu.map (unitizationAugHom (E := E)).toRingHom.toMonoidHom).ne_zero
  · simpa using (hu.map (unitizationFourierHom ξ).toRingHom.toMonoidHom).ne_zero
  · by_contra hnot
    obtain ⟨χ, hχ⟩ := WeakDual.CharacterSpace.exists_apply_eq_zero hnot
    let φ := WeakDual.CharacterSpace.equivAlgHom χ
    have hφ : φ u = 0 := by simpa [φ] using hχ
    rcases unitization_algHom_eq_aug_or_existsUnique_fourier φ with haug | ⟨ξ, hfour, -⟩
    · rw [haug] at hφ; exact hfst (by simpa using hφ)
    · rw [hfour] at hφ; exact hξ ξ (by simpa using hφ)

/-- **Wiener's invertibility criterion in the $\ell^1$ unitization.** For `f : AddL1ConvAlgebra E`,
`1 + WithLp.unitizationInrL ℂ (AddL1ConvAlgebra E) f` is invertible iff `1 + fourierEvalHom ξ f ≠ 0`
for all `ξ : E`. -/
theorem isUnit_one_add_unitizationInrL_iff (f : AddL1ConvAlgebra E) :
    IsUnit (1 + WithLp.unitizationInrL ℂ (AddL1ConvAlgebra E) f) ↔
      ∀ ξ : E, 1 + fourierEvalHom ξ f ≠ 0 := by rw [isUnit_unitization_iff]; simp

/-- **Spatial Wiener resolvent theorem in `AddL1ConvAlgebra E`.** An element
`f : AddL1ConvAlgebra E` admits `g : AddL1ConvAlgebra E` satisfying `g + f * g = f` iff
`1 + fourierEvalHom ξ f ≠ 0` for every `ξ : E`. -/
theorem exists_add_mul_eq_iff (f : AddL1ConvAlgebra E) :
    (∀ ξ : E, 1 + fourierEvalHom ξ f ≠ 0) ↔ ∃ g : AddL1ConvAlgebra E, g + f * g = f := by
  let ι := WithLp.unitizationInrL ℂ (AddL1ConvAlgebra E)
  rw [← isUnit_one_add_unitizationInrL_iff]; constructor
  · rintro ⟨u, hu⟩
    let v : WithLp 1 (Unitization ℂ (AddL1ConvAlgebra E)) := ↑u⁻¹
    have hmul : (1 + ι f) * v = 1 := by rw [← hu]; exact Units.mul_inv u
    have hv_fst : (WithLp.ofLp v).fst = 1 := by
      simpa [ι] using congrArg (unitizationAugHom (E := E)) hmul
    have hv_eq : v = 1 + ι (WithLp.ofLp v).snd := by
      simpa [hv_fst, ι] using WithLp.unitization_eq_fst_smul_one_add_inr v
    have hinj : Function.Injective ι := fun a b hab ↦ by
      simpa [ι] using congrArg (WithLp.unitizationSndL ℂ (AddL1ConvAlgebra E)) hab
    have hcalc : 1 + ι ((WithLp.ofLp v).snd + f + f * (WithLp.ofLp v).snd) = 1 + ι 0 := by
      calc 1 + ι ((WithLp.ofLp v).snd + f + f * (WithLp.ofLp v).snd)
          = (1 + ι f) * (1 + ι (WithLp.ofLp v).snd) := by
            rw [map_add, map_add, WithLp.unitizationInrL_mul]; ring
        _ = 1 + ι 0 := by rw [← hv_eq, hmul, map_zero, add_zero]
    have hsnd := hinj (add_left_cancel hcalc)
    refine ⟨-(WithLp.ofLp v).snd, ?_⟩
    rw [mul_neg]; exact eq_of_sub_eq_zero (by rw [← neg_eq_zero, ← hsnd]; abel)
  · rintro ⟨g, hg⟩; refine IsUnit.of_mul_eq_one (1 - ι g) ?_
    calc (1 + ι f) * (1 - ι g) = 1 + (ι f - ι g - ι f * ι g) := by ring
      _ = 1 + ι (f - (g + f * g)) := by
          dsimp only [ι]; rw [← WithLp.unitizationInrL_mul, sub_sub, ← map_add, ← map_sub]
      _ = 1 := by rw [hg, sub_self, map_zero, add_zero]

end Convolution
end AddL1ConvAlgebra

section FunctionResolvent
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Wiener's $L^1(E)$ resolvent theorem (multiplicative form).** For any integrable function
`f : E → ℂ`, `1 + 𝓕 f ξ ≠ 0` holds for every `ξ : E` iff there exists an integrable function
`k : E → ℂ` such that `(1 + 𝓕 f ξ) * 𝓕 k ξ = 𝓕 f ξ` for every `ξ : E`. -/
theorem Integrable.exists_fourier_one_add_mul_eq_iff {f : E → ℂ} (hf : Integrable f volume) :
    (∀ ξ : E, 1 + 𝓕 f ξ ≠ 0) ↔
      ∃ k : E → ℂ, Integrable k volume ∧ ∀ ξ : E, (1 + 𝓕 f ξ) * 𝓕 k ξ = 𝓕 f ξ := by
  have hF (ξ : E) :
      AddL1ConvAlgebra.fourierEvalHom ξ (AddL1ConvAlgebra.toConv (hf.toL1 f)) = 𝓕 f ξ := by
    rw [AddL1ConvAlgebra.fourierEvalHom_apply, AddL1ConvAlgebra.ofConv_toConv,
      Real.fourier_congr_ae hf.coeFn_toL1]
  refine ⟨fun hne ↦ ?_, fun ⟨k, _, hk⟩ ξ h0 ↦ ?_⟩
  · obtain ⟨g, hg⟩ :=
      (AddL1ConvAlgebra.exists_add_mul_eq_iff (AddL1ConvAlgebra.toConv (hf.toL1 f))).mp
        fun ξ ↦ by rw [hF ξ]; exact hne ξ
    refine ⟨⇑g.ofConv, g.integrable_ofConv, fun ξ ↦ ?_⟩
    have hξ := congrArg (AddL1ConvAlgebra.fourierEvalHom ξ) hg
    rw [map_add, map_mul, hF ξ, AddL1ConvAlgebra.fourierEvalHom_apply] at hξ; linear_combination hξ
  · have hξ := hk ξ; rw [h0, zero_mul] at hξ; rw [← hξ, add_zero] at h0; exact one_ne_zero h0

/-- **Wiener's $L^1(E)$ resolvent theorem (quotient form).** On a nontrivial finite-dimensional
real inner product space `E`, an integrable function `f : E → ℂ` satisfies `1 + 𝓕 f ξ ≠ 0` for
every `ξ : E` iff there exists an integrable function `k : E → ℂ` such that
`𝓕 k ξ = 𝓕 f ξ / (1 + 𝓕 f ξ)` for every `ξ : E`. -/
theorem Integrable.exists_fourier_eq_div_one_add_iff [Nontrivial E] {f : E → ℂ}
    (hf : Integrable f volume) :
    (∀ ξ : E, 1 + 𝓕 f ξ ≠ 0) ↔
      ∃ k : E → ℂ, Integrable k volume ∧ ∀ ξ : E, 𝓕 k ξ = 𝓕 f ξ / (1 + 𝓕 f ξ) := by
  refine ⟨fun hne ↦ ?_, ?_⟩
  · obtain ⟨k, hk, hmul⟩ := hf.exists_fourier_one_add_mul_eq_iff.mp hne
    exact ⟨k, hk, fun ξ ↦ (eq_div_iff (hne ξ)).mpr (by rw [mul_comm]; exact hmul ξ)⟩
  · rintro ⟨k, hk, hdiv⟩ ξ₀; by_contra h0; obtain ⟨e, he⟩ := exists_ne (0 : E)
    have hray : Tendsto (fun r : ℝ ↦ ξ₀ + r • e) atTop (cocompact E) := by
      rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
      refine tendsto_atTop_mono' atTop (f₁ := fun r : ℝ ↦ r * ‖e‖ - ‖ξ₀‖) ?_
        ((tendsto_id.atTop_mul_const (norm_pos_iff.mpr he)).atTop_add tendsto_const_nhds)
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
      simpa [add_comm, norm_smul, Real.norm_of_nonneg hr] using norm_sub_norm_le (r • e) (-ξ₀)
    have hrl : Tendsto (fun r : ℝ ↦ 𝓕 f (ξ₀ + r • e)) atTop (𝓝 0) :=
      ((tendsto_integral_exp_inner_smul_cocompact f).congr fun w ↦
        (Real.fourier_eq f w).symm).comp hray
    obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp <|
      hrl.norm.eventually (Iio_mem_nhds (by norm_num : ‖(0 : ℂ)‖ < 1 / 2))
    let R : ℝ := max R₀ 1
    have hR_ne : 1 + 𝓕 f (ξ₀ + R • e) ≠ 0 := fun hR0 ↦ by
      have h1 : ‖𝓕 f (ξ₀ + R • e)‖ = 1 := by
        rw [eq_neg_of_add_eq_zero_right hR0, norm_neg, norm_one]
      linarith [hR₀ R (le_max_left _ _)]
    have hf_cont : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
      Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf
    have hk_cont : Continuous (𝓕 k) := VectorFourier.fourierIntegral_continuous
      Real.continuous_fourierChar (innerSL ℝ).continuous₂ hk
    let ray : ℝ → E := fun t ↦ ξ₀ + t • e
    have hray_cont : Continuous ray := continuous_const.add (continuous_id.smul continuous_const)
    let φ : ℝ → ℂ := fun t ↦ 1 + 𝓕 f (ray t)
    have hφ_cont : Continuous φ := continuous_const.add (hf_cont.comp hray_cont)
    let S : Set ℝ := Icc 0 R ∩ {t : ℝ | φ t = 0}
    have hS_compact : IsCompact S :=
      isCompact_Icc.inter_right (isClosed_singleton.preimage hφ_cont)
    let t₀ : ℝ := sSup S
    have ht₀_mem : t₀ ∈ S :=
      hS_compact.sSup_mem ⟨0, ⟨le_rfl, by positivity⟩, by simpa [φ, ray] using h0⟩
    have ht₀_lt : t₀ < R := lt_of_le_of_ne ht₀_mem.1.2 fun hEq ↦ hR_ne (hEq ▸ ht₀_mem.2)
    have hIoc_ne : ∀ t ∈ Ioc t₀ R, φ t ≠ 0 := fun t ht ht0 ↦
      ht.1.not_ge (le_csSup hS_compact.bddAbove ⟨⟨ht₀_mem.1.1.trans ht.1.le, ht.2⟩, ht0⟩)
    have hlim_zero : Tendsto (fun t : ℝ ↦ φ t * 𝓕 k (ray t)) (𝓝[>] t₀) (𝓝 0) := by
      have hcont_prod : Continuous fun t : ℝ ↦ φ t * 𝓕 k (ray t) :=
        hφ_cont.mul (hk_cont.comp hray_cont)
      have htend := (hcont_prod.continuousWithinAt (x := t₀) (s := Ioi t₀)).tendsto
      rwa [ht₀_mem.2, zero_mul] at htend
    have hlim_neg_one : Tendsto (fun t : ℝ ↦ 𝓕 f (ray t)) (𝓝[>] t₀) (𝓝 (-1)) := by
      have hcont_f : Continuous fun t : ℝ ↦ 𝓕 f (ray t) := hf_cont.comp hray_cont
      have htend := (hcont_f.continuousWithinAt (x := t₀) (s := Ioi t₀)).tendsto
      rwa [eq_neg_of_add_eq_zero_right ht₀_mem.2] at htend
    have heq_nhds : (fun t : ℝ ↦ φ t * 𝓕 k (ray t)) =ᶠ[𝓝[>] t₀] fun t : ℝ ↦ 𝓕 f (ray t) := by
      filter_upwards [Ioo_mem_nhdsGT ht₀_lt] with t ht
      have hne_t : φ t ≠ 0 := hIoc_ne t ⟨ht.1, ht.2.le⟩
      dsimp only [φ] at hne_t ⊢; rw [hdiv (ray t), mul_div_cancel₀ _ hne_t]
    have h0_eq : (0 : ℂ) = -1 := tendsto_nhds_unique hlim_zero (hlim_neg_one.congr' heq_nhds.symm)
    norm_num at h0_eq

end FunctionResolvent

section RealWitnesses

/-- The two-sided exponential `x ↦ (Real.exp (-|x|) : ℂ)` is integrable on `ℝ`. -/
theorem integrable_cexp_neg_abs : Integrable (fun x : ℝ ↦ (Real.exp (-|x|) : ℂ)) volume := by
  have hfourier0 : 𝓕 (fun x : ℝ ↦ (Real.exp (-|x|) : ℂ)) 0 = 2 := by
    simpa using TauCeti.fourier_exp_neg_mul_abs (a := 1) one_pos 0
  have hint0 : ∫ x : ℝ, (Real.exp (-|x|) : ℂ) ≠ 0 := by
    have h0 : 𝓕 (fun x : ℝ ↦ (Real.exp (-|x|) : ℂ)) 0 = ∫ x : ℝ, (Real.exp (-|x|) : ℂ) := by
      rw [Real.fourier_eq]; simp
    rw [← h0, hfourier0]; norm_num
  by_contra hnot; exact hint0 (integral_undef hnot)

/-- Positive example on `ℝ`: `f(x) = Real.exp (-|x|)` satisfies
`1 + 𝓕 f ξ = 1 + 2 / (1 + (2 * π * ξ) ^ 2) ≠ 0` everywhere and admits an integrable resolvent. -/
theorem exists_integrable_fourier_resolvent_exp_neg_abs :
    (∀ ξ : ℝ, 1 + 𝓕 (fun x : ℝ ↦ (Real.exp (-|x|) : ℂ)) ξ ≠ 0) ∧
      ∃ k : ℝ → ℂ, Integrable k volume ∧
        ∀ ξ : ℝ, 𝓕 k ξ = ((2 / (1 + (2 * Real.pi * ξ) ^ 2) : ℝ) : ℂ) /
          (1 + ((2 / (1 + (2 * Real.pi * ξ) ^ 2) : ℝ) : ℂ)) := by
  have hF (ξ : ℝ) : 𝓕 (fun x : ℝ ↦ (Real.exp (-|x|) : ℂ)) ξ =
      ((2 / (1 + (2 * Real.pi * ξ) ^ 2) : ℝ) : ℂ) := by
    simpa using TauCeti.fourier_exp_neg_mul_abs (a := 1) one_pos ξ
  have hne (ξ : ℝ) : 1 + 𝓕 (fun x : ℝ ↦ (Real.exp (-|x|) : ℂ)) ξ ≠ 0 := by
    rw [hF ξ]; exact_mod_cast (by positivity : (0 : ℝ) < 1 + 2 / (1 + (2 * Real.pi * ξ) ^ 2)).ne'
  obtain ⟨k, hk, hdiv⟩ := integrable_cexp_neg_abs.exists_fourier_eq_div_one_add_iff.mp hne
  exact ⟨hne, k, hk, fun ξ ↦ by rw [hdiv ξ, hF ξ]⟩

/-- Sharpness example on `ℝ`: `f(x) = -(1 / 2) * Real.exp (-|x|)` satisfies `1 + 𝓕 f 0 = 0`, and
hence admits no integrable resolvent `k : ℝ → ℂ` with `𝓕 k ξ = 𝓕 f ξ / (1 + 𝓕 f ξ)` everywhere. -/
theorem not_exists_integrable_fourier_resolvent_neg_half_exp_neg_abs :
    1 + 𝓕 (fun x : ℝ ↦ -(1 / 2 : ℂ) * (Real.exp (-|x|) : ℂ)) 0 = 0 ∧
      ¬∃ k : ℝ → ℂ, Integrable k volume ∧
        ∀ ξ : ℝ, 𝓕 k ξ = 𝓕 (fun x : ℝ ↦ -(1 / 2 : ℂ) * (Real.exp (-|x|) : ℂ)) ξ /
          (1 + 𝓕 (fun x : ℝ ↦ -(1 / 2 : ℂ) * (Real.exp (-|x|) : ℂ)) ξ) := by
  let f : ℝ → ℂ := fun x ↦ -(1 / 2 : ℂ) * (Real.exp (-|x|) : ℂ)
  have hf_int : Integrable f volume := integrable_cexp_neg_abs.const_mul (-(1 / 2 : ℂ))
  have hf0 : 1 + 𝓕 f 0 = 0 := by
    have hsmul : 𝓕 f 0 = -(1 / 2 : ℂ) * 𝓕 (fun x : ℝ ↦ (Real.exp (-|x|) : ℂ)) 0 := by
      simp only [f, Real.fourier_eq, Circle.smul_def, smul_eq_mul, ← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
    have hexp0 : 𝓕 (fun x : ℝ ↦ (Real.exp (-|x|) : ℂ)) 0 = 2 := by
      simpa using TauCeti.fourier_exp_neg_mul_abs (a := 1) one_pos 0
    rw [hsmul, hexp0]; norm_num
  exact ⟨hf0, fun hex ↦ (hf_int.exists_fourier_eq_div_one_add_iff.mpr hex) 0 hf0⟩

end RealWitnesses

end MeasureTheory
end
