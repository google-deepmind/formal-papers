module

public import Mathlib.Analysis.Complex.Basic
public import PaperLib.Geometry.Complex.CRManifold.Subspace
public import TauCeti.Geometry.Manifold.Distribution
public import TauCeti.Geometry.Manifold.Distribution.Complex

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Tactic.Module
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Complex Directional Derivatives, Lie Bracket Leibniz Rules, and CR Structures

Manifold-level foundations for Cauchy–Riemann (CR) structures on real manifolds: complex directional
derivatives `complexDirDeriv`, left and right Leibniz rules for `TauCeti.complexMlieBracket`,
automatic involutivity of locally singly-generated complex distributions on `C^2` real manifolds,
bundled `C^k` CR structures `CRStructure` of CR dimension `n`, regularity of the underlying rank
`2n` real distribution `CRStructure.realDistribution`, the rank-one constructor
`CRStructure.mkOfRankOne`, and the smooth model structure `standardCRModelStructure` on
`ℝ × ℝ × ℝ`.

## Main declarations

- `CRManifold.complexDirDeriv`, `CRManifold.complexDirDeriv_def`,
  `CRManifold.complexDirDeriv_tmul`, `CRManifold.complexDirDeriv_zero_left`,
  `CRManifold.complexDirDeriv_add_left`, `CRManifold.complexDirDeriv_smul_left`,
  `CRManifold.complexDirDeriv_one_tmul_add_I_tmul`.
- `CRManifold.complexMlieBracket_self`, `CRManifold.complexMlieBracket_eq_zero_of_eq_zero`,
  `CRManifold.complexMlieBracket_smul_right`, `CRManifold.complexMlieBracket_smul_left`,
  `CRManifold.isInvolutiveComplexDistribution_of_locally_spanned_single`.
- `CRManifold.CRStructure`, `CRManifold.CRStructure.realDistribution`,
  `CRManifold.CRStructure.realDistribution_def`, `CRManifold.CRStructure.finrank_realDistribution`,
  `CRManifold.CRStructure.ofLe`, `CRManifold.CRStructure.mkOfRankOne`,
  `CRManifold.CRStructure.isContMDiffDistribution_realDistribution`,
  `CRManifold.standardCRModelStructure`.

## References

* Robin Timsit, *Moduli of Legendrian foliations and quadratic differentials in the Heisenberg
  group*, arXiv:2012.02694 (2020) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle Filter Function Module Set TauCeti VectorField
open scoped ContDiff Manifold TensorProduct Topology

namespace CRManifold

/-! ### 1. Complex directional derivative -/

section ComplexDirDeriv

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]

/-- The **complex directional derivative** `(w · f)(x) = c · df_x(v) ∈ ℂ` of `f : M → ℂ` along
`w : ℂ ⊗[ℝ] TangentSpace I x`. -/
def complexDirDeriv {x : M} (w : ℂ ⊗[ℝ] TangentSpace I x) (f : M → ℂ) : ℂ :=
  LinearMap.liftBaseChange ℂ (mvfderiv I f x).toLinearMap w

/-- Definitional formula for `CRManifold.complexDirDeriv`. -/
theorem complexDirDeriv_def {x : M} (w : ℂ ⊗[ℝ] TangentSpace I x) (f : M → ℂ) :
    complexDirDeriv I w f = LinearMap.liftBaseChange ℂ (mvfderiv I f x).toLinearMap w := (rfl)

@[simp, grind =]
theorem complexDirDeriv_tmul {x : M} (c : ℂ) (v : TangentSpace I x) (f : M → ℂ) :
    complexDirDeriv I (c ⊗ₜ[ℝ] v) f = c * mvfderiv I f x v := by
  rw [complexDirDeriv_def, LinearMap.liftBaseChange_tmul, ContinuousLinearMap.coe_coe, smul_eq_mul]

@[simp]
theorem complexDirDeriv_zero_left {x : M} (f : M → ℂ) :
    complexDirDeriv I (0 : ℂ ⊗[ℝ] TangentSpace I x) f = 0 := by rw [complexDirDeriv_def, map_zero]

/-- Additivity of `complexDirDeriv` in the complexified tangent vector. -/
@[simp]
theorem complexDirDeriv_add_left {x : M} (w₁ w₂ : ℂ ⊗[ℝ] TangentSpace I x) (f : M → ℂ) :
    complexDirDeriv I (w₁ + w₂) f = complexDirDeriv I w₁ f + complexDirDeriv I w₂ f := by
  rw [complexDirDeriv_def, map_add, ← complexDirDeriv_def, ← complexDirDeriv_def]

/-- Complex-linearity of `complexDirDeriv` in the complexified tangent vector. -/
@[simp]
theorem complexDirDeriv_smul_left {x : M} (c : ℂ) (w : ℂ ⊗[ℝ] TangentSpace I x) (f : M → ℂ) :
    complexDirDeriv I (c • w) f = c * complexDirDeriv I w f := by
  rw [complexDirDeriv_def, map_smul, smul_eq_mul, ← complexDirDeriv_def]

/-- Evaluation of `complexDirDeriv` on `1 ⊗ₜ u + I ⊗ₜ v`. -/
theorem complexDirDeriv_one_tmul_add_I_tmul {x : M} (u v : TangentSpace I x) (f : M → ℂ) :
    complexDirDeriv I ((1 : ℂ) ⊗ₜ[ℝ] u + Complex.I ⊗ₜ[ℝ] v) f =
      mvfderiv I f x u + Complex.I * mvfderiv I f x v := by
  rw [complexDirDeriv_add_left, complexDirDeriv_tmul, complexDirDeriv_tmul, one_mul]

end ComplexDirDeriv

/-! ### 2. Complex Lie bracket Leibniz rules and rank-one involutivity -/

section ComplexLieBracketZero

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- Antisymmetry consequence `[Z, Z] = 0` for `TauCeti.complexMlieBracket`. -/
theorem complexMlieBracket_self (Z : Π x : M, ℂ ⊗[ℝ] TangentSpace I x) (x : M) :
    complexMlieBracket I Z Z x = 0 := by
  apply complexification_ext
  · simp [mlieBracket_self]
  · rw [imaginaryPart_complexMlieBracket, map_zero,
      mlieBracket_swap_apply (V := fun y ↦ imaginaryPart (TangentSpace I y) (Z y)), add_neg_cancel]

/-- If two complex vector fields both vanish at `x`, then their complex Lie bracket vanishes at
`x`. -/
theorem complexMlieBracket_eq_zero_of_eq_zero {Z W : Π x : M, ℂ ⊗[ℝ] TangentSpace I x} {x : M}
    (hZ : Z x = 0) (hW : W x = 0) : complexMlieBracket I Z W x = 0 := by
  let XZ : Π y : M, TangentSpace I y := fun y ↦ realPart (TangentSpace I y) (Z y)
  let YZ : Π y : M, TangentSpace I y := fun y ↦ imaginaryPart (TangentSpace I y) (Z y)
  let XW : Π y : M, TangentSpace I y := fun y ↦ realPart (TangentSpace I y) (W y)
  let YW : Π y : M, TangentSpace I y := fun y ↦ imaginaryPart (TangentSpace I y) (W y)
  have hZre : XZ x = 0 := by simp [XZ, hZ]
  have hZim : YZ x = 0 := by simp [YZ, hZ]
  have hWre : XW x = 0 := by simp [XW, hW]
  have hWim : YW x = 0 := by simp [YW, hW]
  apply complexification_ext
  · rw [realPart_complexMlieBracket,
      mlieBracket_eq_zero_of_eq_zero (I := I) (V := XZ) (W := XW) hZre hWre,
      mlieBracket_eq_zero_of_eq_zero (I := I) (V := YZ) (W := YW) hZim hWim, sub_self, map_zero]
  · rw [imaginaryPart_complexMlieBracket,
      mlieBracket_eq_zero_of_eq_zero (I := I) (V := XZ) (W := YW) hZre hWim,
      mlieBracket_eq_zero_of_eq_zero (I := I) (V := YZ) (W := XW) hZim hWre, add_zero, map_zero]

end ComplexLieBracketZero

section TrivComplexCoord

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

private def trivComplexCoordAt (x : M) (ℓ : E →L[ℝ] ℝ) (y : M) (w : ℂ ⊗[ℝ] TangentSpace I y) : ℂ :=
  (ℓ (trivializationAt E (TangentSpace I) x (realPart (TangentSpace I y) w)).2 : ℂ) +
    Complex.I *
      (ℓ (trivializationAt E (TangentSpace I) x (imaginaryPart (TangentSpace I y) w)).2 : ℂ)

private theorem mdifferentiableAt_trivComplexCoordAt {x : M} (ℓ : E →L[ℝ] ℝ)
    {V : Π y : M, ℂ ⊗[ℝ] TangentSpace I y}
    (hVre : MDiffAt (T% fun y ↦ realPart (TangentSpace I y) (V y)) x)
    (hVim : MDiffAt (T% fun y ↦ imaginaryPart (TangentSpace I y) (V y)) x) :
    MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y ↦ trivComplexCoordAt (I := I) x ℓ y (V y)) x := by
  have hreE := (mdifferentiableAt_section_iff I (fun y ↦ realPart (TangentSpace I y) (V y))).mp hVre
  have himE :=
    (mdifferentiableAt_section_iff I (fun y ↦ imaginaryPart (TangentSpace I y) (V y))).mp hVim
  exact ((Complex.ofRealCLM.comp ℓ).mdifferentiableAt.comp x hreE).add
    (mdifferentiableAt_const.mul ((Complex.ofRealCLM.comp ℓ).mdifferentiableAt.comp x himE))

private theorem trivComplexCoordAt_smul {x y : M}
    (hy : y ∈ (trivializationAt E (TangentSpace I) x).baseSet) (ℓ : E →L[ℝ] ℝ)
    (z : ℂ ⊗[ℝ] TangentSpace I y) (c : ℂ) :
    trivComplexCoordAt (I := I) x ℓ y (c • z) = c * trivComplexCoordAt (I := I) x ℓ y z := by
  let e := trivializationAt E (TangentSpace I) x
  have hlin := e.linear ℝ hy
  have hre : (e (realPart (TangentSpace I y) (c • z))).2 =
      c.re • (e (realPart (TangentSpace I y) z)).2 -
        c.im • (e (imaginaryPart (TangentSpace I y) z)).2 := by
    rw [realPart_smul, sub_eq_add_neg, hlin.map_add, hlin.map_smul, ← neg_smul, hlin.map_smul,
        neg_smul,
      ← sub_eq_add_neg]
  have him : (e (imaginaryPart (TangentSpace I y) (c • z))).2 =
      c.re • (e (imaginaryPart (TangentSpace I y) z)).2 +
        c.im • (e (realPart (TangentSpace I y) z)).2 := by
    rw [imaginaryPart_smul, hlin.map_add, hlin.map_smul, hlin.map_smul]
  simp only [trivComplexCoordAt]
  change (ℓ (e (realPart (TangentSpace I y) (c • z))).2 : ℂ) +
      Complex.I * (ℓ (e (imaginaryPart (TangentSpace I y) (c • z))).2 : ℂ) =
    c * ((ℓ (e (realPart (TangentSpace I y) z)).2 : ℂ) +
      Complex.I * (ℓ (e (imaginaryPart (TangentSpace I y) z)).2 : ℂ))
  rw [hre, him, map_sub, map_add, map_smul, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, smul_eq_mul]
  apply Complex.ext <;> simp

private theorem exists_trivComplexCoordAt_ne_zero {x : M} {z : ℂ ⊗[ℝ] TangentSpace I x}
    (hz : z ≠ 0) : ∃ ℓ : E →L[ℝ] ℝ, trivComplexCoordAt (I := I) x ℓ x z ≠ 0 := by
  let e := trivializationAt E (TangentSpace I) x
  have hxe : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have hinj : ∀ v : TangentSpace I x, v ≠ 0 → (e ⟨x, v⟩).2 ≠ 0 := fun v hv h0 ↦
    hv <| by rw [← e.symm_apply_apply_mk hxe v, h0, ← e.symmₗ_apply (R := ℝ) hxe, map_zero]
  by_cases hre : realPart (TangentSpace I x) z ≠ 0
  · obtain ⟨ℓ, -, hℓ⟩ := exists_dual_vector (𝕜 := ℝ)
      (e ⟨x, realPart (TangentSpace I x) z⟩).2 (norm_ne_zero_iff.mpr (hinj _ hre))
    refine ⟨ℓ, fun h0 ↦ norm_ne_zero_iff.mpr (hinj _ hre) (hℓ.symm.trans ?_)⟩
    have hre0 : (trivComplexCoordAt (I := I) x ℓ x z).re = 0 := by simp [h0]
    simpa [trivComplexCoordAt] using hre0
  · push Not at hre
    have him : imaginaryPart (TangentSpace I x) z ≠ 0 := fun him0 ↦
      hz (complexification_ext (by simp [hre]) (by simp [him0]))
    obtain ⟨ℓ, -, hℓ⟩ := exists_dual_vector (𝕜 := ℝ)
      (e ⟨x, imaginaryPart (TangentSpace I x) z⟩).2 (norm_ne_zero_iff.mpr (hinj _ him))
    refine ⟨ℓ, fun h0 ↦ norm_ne_zero_iff.mpr (hinj _ him) (hℓ.symm.trans ?_)⟩
    have him0 : (trivComplexCoordAt (I := I) x ℓ x z).im = 0 := by simp [h0]
    simpa [trivComplexCoordAt] using him0

end TrivComplexCoord

section LeibnizAndInvolutivity

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M]

/-- **Right Leibniz rule for `TauCeti.complexMlieBracket`**:
`[Z, f • W](x) = (Z(x) · f) • W(x) + f(x) • [Z, W](x)` for `f : M → ℂ` differentiable at `x` and
`W` having differentiable real and imaginary parts at `x`. -/
theorem complexMlieBracket_smul_right (Z W : Π y : M, ℂ ⊗[ℝ] TangentSpace I y)
    {f : M → ℂ} {x : M} (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f x)
    (hWre : MDiffAt (T% fun y ↦ realPart (TangentSpace I y) (W y)) x)
    (hWim : MDiffAt (T% fun y ↦ imaginaryPart (TangentSpace I y) (W y)) x) :
    complexMlieBracket I Z (fun y ↦ f y • W y) x =
      complexDirDeriv I (Z x) f • W x + f x • complexMlieBracket I Z W x := by
  let a : M → ℝ := fun y ↦ (f y).re
  let b : M → ℝ := fun y ↦ (f y).im
  have ha : MDiffAt a x := Complex.reCLM.mdifferentiableAt.comp x hf
  have hb : MDiffAt b x := Complex.imCLM.mdifferentiableAt.comp x hf
  have hda (v : TangentSpace I x) : mvfderiv I a x v = (mvfderiv I f x v).re :=
    Complex.reCLM.mvfderiv_comp_apply hf v
  have hdb (v : TangentSpace I x) : mvfderiv I b x v = (mvfderiv I f x v).im :=
    Complex.imCLM.mvfderiv_comp_apply hf v
  have hZx := (one_tmul_realPart_add_I_tmul_imaginaryPart (TangentSpace I x) (Z x)).symm
  have hdir_re : (complexDirDeriv I (Z x) f).re =
      mvfderiv I a x (realPart (TangentSpace I x) (Z x)) -
        mvfderiv I b x (imaginaryPart (TangentSpace I x) (Z x)) := by
    conv_lhs => rw [hZx, complexDirDeriv_one_tmul_add_I_tmul]
    rw [hda, hdb]
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul,
      zero_add, sub_eq_add_neg]
  have hdir_im : (complexDirDeriv I (Z x) f).im =
      mvfderiv I b x (realPart (TangentSpace I x) (Z x)) +
        mvfderiv I a x (imaginaryPart (TangentSpace I x) (Z x)) := by
    conv_lhs => rw [hZx, complexDirDeriv_one_tmul_add_I_tmul]
    rw [hda, hdb]
    simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
      zero_add, add_comm]
  have hre_fW : (fun y ↦ realPart (TangentSpace I y) (f y • W y)) =
      a • (fun y ↦ realPart (TangentSpace I y) (W y)) +
        (-b) • (fun y ↦ imaginaryPart (TangentSpace I y) (W y)) :=
    funext fun y ↦ by simp [a, b, sub_eq_add_neg]
  have him_fW : (fun y ↦ imaginaryPart (TangentSpace I y) (f y • W y)) =
      a • (fun y ↦ imaginaryPart (TangentSpace I y) (W y)) +
        b • (fun y ↦ realPart (TangentSpace I y) (W y)) := funext fun y ↦ by simp [a, b]
  apply complexification_ext
  · rw [realPart_complexMlieBracket, map_add, realPart_smul, realPart_smul,
      realPart_complexMlieBracket, imaginaryPart_complexMlieBracket, hdir_re, hdir_im, hre_fW,
      him_fW, mlieBracket_add_right (ha.smul_section hWre) (hb.neg.smul_section hWim),
      mlieBracket_add_right (ha.smul_section hWim) (hb.smul_section hWre),
      mlieBracket_smul_right ha hWre, mlieBracket_smul_right hb.neg hWim,
      mlieBracket_smul_right ha hWim, mlieBracket_smul_right hb hWre, mvfderiv_neg]
    simp only [neg_apply, Pi.neg_apply, a, b]; module
  · rw [imaginaryPart_complexMlieBracket, map_add, imaginaryPart_smul, imaginaryPart_smul,
      realPart_complexMlieBracket, imaginaryPart_complexMlieBracket, hdir_re, hdir_im, hre_fW,
      him_fW, mlieBracket_add_right (ha.smul_section hWim) (hb.smul_section hWre),
      mlieBracket_add_right (ha.smul_section hWre) (hb.neg.smul_section hWim),
      mlieBracket_smul_right ha hWim, mlieBracket_smul_right hb hWre,
      mlieBracket_smul_right ha hWre, mlieBracket_smul_right hb.neg hWim, mvfderiv_neg]
    simp only [neg_apply, Pi.neg_apply, a, b]; module

/-- **Left Leibniz rule for `TauCeti.complexMlieBracket`**:
`[f • Z, W](x) = f(x) • [Z, W](x) - (W(x) · f) • Z(x)` for `f : M → ℂ` differentiable at `x` and
`Z` having differentiable real and imaginary parts at `x`. -/
theorem complexMlieBracket_smul_left (Z W : Π y : M, ℂ ⊗[ℝ] TangentSpace I y)
    {f : M → ℂ} {x : M} (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f x)
    (hZre : MDiffAt (T% fun y ↦ realPart (TangentSpace I y) (Z y)) x)
    (hZim : MDiffAt (T% fun y ↦ imaginaryPart (TangentSpace I y) (Z y)) x) :
    complexMlieBracket I (fun y ↦ f y • Z y) W x =
      f x • complexMlieBracket I Z W x - complexDirDeriv I (W x) f • Z x := by
  rw [complexMlieBracket_swap_apply, complexMlieBracket_smul_right W Z hf hZre hZim,
    complexMlieBracket_swap_apply W Z x, smul_neg, neg_add, neg_neg, sub_eq_add_neg, add_comm]

/-- **Automatic involutivity in complex rank one**: any complex distribution `D` on a `C^2` real
manifold locally spanned around each point by a single complex vector field with differentiable
real and imaginary parts is automatically involutive. -/
theorem isInvolutiveComplexDistribution_of_locally_spanned_single
    {D : Π x : M, Submodule ℂ (ℂ ⊗[ℝ] TangentSpace I x)}
    (hD : ∀ x : M, ∃ U₀ : Set M, IsOpen U₀ ∧ x ∈ U₀ ∧
      ∃ Z : Π y : M, ℂ ⊗[ℝ] TangentSpace I y,
        MDiff[U₀] (T% fun y ↦ realPart (TangentSpace I y) (Z y)) ∧
        MDiff[U₀] (T% fun y ↦ imaginaryPart (TangentSpace I y) (Z y)) ∧
        ∀ y ∈ U₀, Submodule.span ℂ {Z y} = D y) :
    IsInvolutiveComplexDistribution I D := by
  rw [isInvolutiveComplexDistribution_iff]
  intro U hU W₁ W₂ hW₁re hW₁im hW₂re hW₂im hW₁D hW₂D x hx
  obtain ⟨U₀, hU₀, hx₀, Z, hZre, hZim, hZspan⟩ := hD x
  by_cases hZx : Z x = 0
  · have hDx : D x = ⊥ := by rw [← hZspan x hx₀, hZx, Submodule.span_zero_singleton]
    rw [complexMlieBracket_eq_zero_of_eq_zero (by simpa [hDx] using hW₁D x hx)
      (by simpa [hDx] using hW₂D x hx)]
    exact (D x).zero_mem
  · obtain ⟨ℓ, hℓx⟩ := exists_trivComplexCoordAt_ne_zero hZx
    set ψ : M → ℂ := fun y ↦ trivComplexCoordAt (I := I) x ℓ y (Z y)
    set f₁ : M → ℂ := fun y ↦ trivComplexCoordAt (I := I) x ℓ y (W₁ y) / ψ y
    set f₂ : M → ℂ := fun y ↦ trivComplexCoordAt (I := I) x ℓ y (W₂ y) / ψ y
    have hUx : U ∈ 𝓝 x := hU.mem_nhds hx
    have hU₀x : U₀ ∈ 𝓝 x := hU₀.mem_nhds hx₀
    have hZre_at := hZre.mdifferentiableAt hU₀x
    have hZim_at := hZim.mdifferentiableAt hU₀x
    have hψ := mdifferentiableAt_trivComplexCoordAt ℓ hZre_at hZim_at
    have hf₁ : MDifferentiableAt I 𝓘(ℝ, ℂ) f₁ x :=
      (mdifferentiableAt_trivComplexCoordAt ℓ (hW₁re.mdifferentiableAt hUx)
        (hW₁im.mdifferentiableAt hUx)).div hψ hℓx
    have hf₂ : MDifferentiableAt I 𝓘(ℝ, ℂ) f₂ x :=
      (mdifferentiableAt_trivComplexCoordAt ℓ (hW₂re.mdifferentiableAt hUx)
        (hW₂im.mdifferentiableAt hUx)).div hψ hℓx
    have hbase := (trivializationAt E (TangentSpace I) x).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt' x)
    have hW_eq {W : Π y : M, ℂ ⊗[ℝ] TangentSpace I y} (hWD : ∀ y ∈ U, W y ∈ D y) :
        ∀ᶠ y in 𝓝 x, W y = (trivComplexCoordAt (I := I) x ℓ y (W y) / ψ y) • Z y := by
      filter_upwards [hUx, hU₀x, hbase, hψ.continuousAt.eventually_ne hℓx] with y hyU hyU₀ hyB hyψ
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp ((hZspan y hyU₀).symm ▸ hWD y hyU)
      rw [← hc, trivComplexCoordAt_smul hyB ℓ (Z y) c, mul_div_cancel_right₀ c hyψ]
    rw [complexMlieBracket_congr (I := I) (hW_eq hW₁D) (hW_eq hW₂D),
      complexMlieBracket_smul_left Z (fun y ↦ f₂ y • Z y) hf₁ hZre_at hZim_at,
      complexMlieBracket_smul_right Z Z hf₂ hZre_at hZim_at, complexMlieBracket_self, smul_zero,
      add_zero]
    have hZxD : Z x ∈ D x := hZspan x hx₀ ▸ Submodule.mem_span_singleton_self (Z x)
    exact (D x).sub_mem ((D x).smul_mem _ ((D x).smul_mem _ hZxD)) ((D x).smul_mem _ hZxD)

end LeibnizAndInvolutivity

/-! ### 3. Bundled $C^k$ CR structures -/

section CRStructure

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]

/-- A **$C^k$ Cauchy–Riemann (CR) structure of CR dimension `n`** on a real manifold `M`. -/
@[ext]
structure CRStructure (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] (k : ℕ∞ω) (n : ℕ) where
  /-- Pointwise `(1, 0)`-subspace `V_x ⊆ ℂ ⊗[ℝ] TangentSpace I x`. -/
  dist : Π x : M, Submodule ℂ (ℂ ⊗[ℝ] TangentSpace I x)
  /-- Complex rank `dim_ℂ V_x = n` at every `x : M`. -/
  finrank_eq (x : M) : Module.finrank ℂ (dist x) = n
  /-- Pointwise CR transversality `V_x ∩ V̄_x = {0}` at every `x : M`. -/
  disjoint_conj (x : M) : Disjoint (dist x) (conjSubmodule (dist x))
  /-- Existence around every `x : M` of an open neighborhood `U ∋ x` and `n` complex vector fields
  with `C^k` real and imaginary parts on `U` forming a `ℂ`-basis of `dist y` at every `y ∈ U`. -/
  exists_local_frame (x : M) : ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
    ∃ Z : Fin n → Π y : M, ℂ ⊗[ℝ] TangentSpace I y,
      (∀ i, CMDiff[U] k (T% fun y ↦ realPart (TangentSpace I y) (Z i y))) ∧
      (∀ i, CMDiff[U] k (T% fun y ↦ imaginaryPart (TangentSpace I y) (Z i y))) ∧
      (∀ y ∈ U, LinearIndependent ℂ (fun i ↦ Z i y)) ∧
      (∀ y ∈ U, Submodule.span ℂ (Set.range (fun i ↦ Z i y)) = dist y)
  /-- Involutivity `[V, V] ⊆ V` under `TauCeti.complexMlieBracket`. -/
  involutive : IsInvolutiveComplexDistribution I dist

namespace CRStructure

variable {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The **underlying real distribution** `P_x = realDistributionSubmodule (V.dist x)` of `V`. -/
def realDistribution [IsManifold I 1 M] {k : ℕ∞ω} {n : ℕ} (V : CRStructure I M k n) (x : M) :
    Submodule ℝ (TangentSpace I x) := realDistributionSubmodule (V.dist x)

/-- Definitional formula for `CRManifold.CRStructure.realDistribution`. -/
theorem realDistribution_def [IsManifold I 1 M] {k : ℕ∞ω} {n : ℕ} (V : CRStructure I M k n)
    (x : M) : V.realDistribution x = realDistributionSubmodule (V.dist x) := (rfl)

@[simp]
theorem finrank_realDistribution [IsManifold I 1 M] {k : ℕ∞ω} {n : ℕ} (V : CRStructure I M k n)
    (x : M) : Module.finrank ℝ (V.realDistribution x) = 2 * n := by
  rw [realDistribution_def, finrank_realDistributionSubmodule (V.disjoint_conj x), V.finrank_eq x]

/-- Weakening regularity of a CR structure from `C^k` to `C^k'` when `k' ≤ k`. -/
def ofLe [IsManifold I 1 M] {k k' : ℕ∞ω} {n : ℕ} (hk : k' ≤ k) (V : CRStructure I M k n) :
    CRStructure I M k' n where
  dist := V.dist
  finrank_eq := V.finrank_eq
  disjoint_conj := V.disjoint_conj
  exists_local_frame x := by
    obtain ⟨U, hU, hx, Z, hZre, hZim, hZli, hZspan⟩ := V.exists_local_frame x
    exact ⟨U, hU, hx, Z, fun i ↦ (hZre i).of_le hk, fun i ↦ (hZim i).of_le hk, hZli, hZspan⟩
  involutive := V.involutive

@[simp]
theorem ofLe_dist [IsManifold I 1 M] {k k' : ℕ∞ω} {n : ℕ} (hk : k' ≤ k)
    (V : CRStructure I M k n) : (V.ofLe hk).dist = V.dist := (rfl)

/-- **Constructor for rank-one CR structures**: when `n = 1` and `1 ≤ k` on a `C^2` real manifold
modeled on a complete space, involutivity holds automatically. -/
def mkOfRankOne [IsManifold I 2 M] [CompleteSpace E] {k : ℕ∞ω} (hk : 1 ≤ k)
    (dist : Π x : M, Submodule ℂ (ℂ ⊗[ℝ] TangentSpace I x))
    (finrank_eq : ∀ x : M, Module.finrank ℂ (dist x) = 1)
    (disjoint_conj : ∀ x : M, Disjoint (dist x) (conjSubmodule (dist x)))
    (exists_local_frame : ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      ∃ Z : Fin 1 → Π y : M, ℂ ⊗[ℝ] TangentSpace I y,
        (∀ i, CMDiff[U] k (T% fun y ↦ realPart (TangentSpace I y) (Z i y))) ∧
        (∀ i, CMDiff[U] k (T% fun y ↦ imaginaryPart (TangentSpace I y) (Z i y))) ∧
        (∀ y ∈ U, LinearIndependent ℂ (fun i ↦ Z i y)) ∧
        (∀ y ∈ U, Submodule.span ℂ (Set.range (fun i ↦ Z i y)) = dist y)) :
    CRStructure I M k 1 where
  dist := dist
  finrank_eq := finrank_eq
  disjoint_conj := disjoint_conj
  exists_local_frame := exists_local_frame
  involutive := by
    have hk0 : k ≠ 0 := (zero_lt_one.trans_le hk).ne'
    refine isInvolutiveComplexDistribution_of_locally_spanned_single (I := I) fun x ↦ ?_
    obtain ⟨U, hU, hx, Z, hZre, hZim, -, hZspan⟩ := exists_local_frame x
    refine ⟨U, hU, hx, Z 0, (hZre 0).mdifferentiableOn hk0, (hZim 0).mdifferentiableOn hk0,
      fun y hy ↦ ?_⟩
    rw [← hZspan y hy]
    exact congrArg (Submodule.span ℂ) (Set.range_unique (f := fun i : Fin 1 ↦ Z i y)).symm

@[simp]
theorem mkOfRankOne_dist [IsManifold I 2 M] [CompleteSpace E] {k : ℕ∞ω} (hk : 1 ≤ k)
    (dist : Π x : M, Submodule ℂ (ℂ ⊗[ℝ] TangentSpace I x))
    (finrank_eq : ∀ x : M, Module.finrank ℂ (dist x) = 1)
    (disjoint_conj : ∀ x : M, Disjoint (dist x) (conjSubmodule (dist x)))
    (exists_local_frame : ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      ∃ Z : Fin 1 → Π y : M, ℂ ⊗[ℝ] TangentSpace I y,
        (∀ i, CMDiff[U] k (T% fun y ↦ realPart (TangentSpace I y) (Z i y))) ∧
        (∀ i, CMDiff[U] k (T% fun y ↦ imaginaryPart (TangentSpace I y) (Z i y))) ∧
        (∀ y ∈ U, LinearIndependent ℂ (fun i ↦ Z i y)) ∧
        (∀ y ∈ U, Submodule.span ℂ (Set.range (fun i ↦ Z i y)) = dist y)) :
    (mkOfRankOne hk dist finrank_eq disjoint_conj exists_local_frame).dist = dist := (rfl)

/-- The underlying real distribution `V.realDistribution` of a `C^k` CR structure of CR dimension
`n` is a `C^k` real tangent distribution of rank `2 * n`. -/
theorem isContMDiffDistribution_realDistribution [IsManifold I 1 M] {k : ℕ∞ω} {n : ℕ}
    (V : CRStructure I M k n) : IsContMDiffDistribution I k (2 * n) V.realDistribution := by
  rw [isContMDiffDistribution_iff]; intro x
  obtain ⟨U, hU, hx, Z, hZre, hZim, hZli, hZspan⟩ := V.exists_local_frame x
  let eIdx : Fin (2 * n) ≃ Fin n ⊕ Fin n := (finCongr (two_mul n)).trans finSumFinEquiv.symm
  let X : Fin (2 * n) → Π y : M, TangentSpace I y := fun m y ↦
    match eIdx m with
    | Sum.inl i => realPart (TangentSpace I y) (Z i y)
    | Sum.inr i => imaginaryPart (TangentSpace I y) (Z i y)
  have hX_basis {y : M} (hy : y ∈ U) :
      ∃ bF : Module.Basis (Fin (2 * n)) ℝ (realDistributionSubmodule (V.dist y)),
        (fun m ↦ X m y) = (realDistributionSubmodule (V.dist y)).subtype ∘ bF := by
    let b := (Module.Basis.span (hZli y hy)).map (LinearEquiv.ofEq _ _ (hZspan y hy))
    have hb_coe (i : Fin n) : (b i : ℂ ⊗[ℝ] TangentSpace I y) = Z i y := by
      simp [b, Module.Basis.span_apply]
    let bF := (realDistributionBasis (V.disjoint_conj y) b).reindex eIdx.symm
    refine ⟨bF, funext fun m ↦ ?_⟩
    dsimp only [X, Function.comp_apply, bF]; rw [Module.Basis.reindex_apply, Equiv.symm_symm]
    cases eIdx m <;> simp [hb_coe]
  refine ⟨U, hU, hx, X, ⟨fun m ↦ ?_, fun {y} hy ↦ ?_, fun {y} hy ↦ ?_⟩⟩
  · dsimp only [X]
    cases hm : eIdx m with
    | inl i => simpa only [hm] using hZre i
    | inr i => simpa only [hm] using hZim i
  · obtain ⟨bF, hX_eq⟩ := hX_basis hy
    rw [hX_eq]; exact bF.linearIndependent.map' _ (realDistributionSubmodule (V.dist y)).ker_subtype
  · obtain ⟨bF, hX_eq⟩ := hX_basis hy
    rw [realDistribution_def, hX_eq, Set.range_comp, Submodule.span_image, bF.span_eq,
      Submodule.map_subtype_top]

end CRStructure

end CRStructure

/-- Smooth model CR structure of CR dimension `1` on `ℝ × ℝ × ℝ` spanned globally by
`standardCRModelGenerator`, constructed via `CRStructure.mkOfRankOne`. -/
def standardCRModelStructure : CRStructure 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) ∞ 1 :=
  let dist : Π p : ℝ × ℝ × ℝ, Submodule ℂ (ℂ ⊗[ℝ] TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :=
    fun _ ↦ standardCRModelSubmodule
  let frame : Fin 1 → Π p : ℝ × ℝ × ℝ, ℂ ⊗[ℝ] TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p :=
    fun _ _ ↦ standardCRModelGenerator
  CRStructure.mkOfRankOne (by simp) dist
    (fun _ ↦ finrank_standardCRModelSubmodule) (fun _ ↦ disjoint_standardCRModelSubmodule)
    (fun p ↦ ⟨Set.univ, isOpen_univ, Set.mem_univ p, frame,
      fun _ ↦ contMDiffOn_vectorSpace_iff_contDiffOn
        (V := fun _ : ℝ × ℝ × ℝ ↦ realPart (ℝ × ℝ × ℝ) standardCRModelGenerator).mpr
        contDiffOn_const,
      fun _ ↦ contMDiffOn_vectorSpace_iff_contDiffOn
        (V := fun _ : ℝ × ℝ × ℝ ↦ imaginaryPart (ℝ × ℝ × ℝ) standardCRModelGenerator).mpr
        contDiffOn_const,
      fun _ _ ↦ linearIndependent_unique_iff.mpr standardCRModelGenerator_ne_zero,
      fun _ _ ↦ by
        change Submodule.span ℂ (Set.range fun _ : Fin 1 ↦ standardCRModelGenerator) =
          standardCRModelSubmodule
        rw [Set.range_const, standardCRModelSubmodule_def]⟩)

@[simp]
theorem standardCRModelStructure_dist (p : ℝ × ℝ × ℝ) :
    standardCRModelStructure.dist p = standardCRModelSubmodule := (rfl)

end CRManifold
