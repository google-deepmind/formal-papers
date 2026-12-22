module

public import PaperLib.AlgebraicGeometry.Stability.AbelianSlope

import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The Universal Cover of `GL⁺(2, ℝ)` and Symmetry Action on Bridgeland Stability Conditions

Because central charges take values in `ℂ ≅ ℝ²` while semistable phases are lifted from `S¹` to `ℝ`,
orientation-preserving `ℝ`-linear automorphisms of `ℂ` act on Bridgeland slicings and pre-stability
conditions through the universal covering group `Complex.UniversalCoverGL2Pos`.

## Main declarations

- `Complex.realDet`, `Complex.UniversalCoverGL2Pos`: real orientation determinant of an `ℝ`-linear
  endomorphism of `ℂ` (`LinearMap.det T = realDet T`), universal cover pairs `(linEquiv, phaseMap)`
  with unit shift periodicity and positive ray compatibility, automatic orientation positivity,
  continuity, order-isomorphism (`phaseOrderIso`), homeomorphism (`phaseHomeomorph`), and `Group`
  structure.
- `Complex.UniversalCoverGL2Pos.scaledRotate`, `Complex.UniversalCoverGL2Pos.rotate`,
  `Complex.UniversalCoverGL2Pos.deck`, `Complex.UniversalCoverGL2Pos.ofUpperHalfPlanePreserving`,
  `Complex.UniversalCoverGL2Pos.shear`: scaled rotations, pure rotations, central deck
  transformations, upper-half-plane lifts, B-field upper-triangular shears, and the central short
  exact sequence `0 → ℤ → UniversalCoverGL2Pos → GL⁺(2, ℝ) → 1`.
- `CategoryTheory.Triangulated.Slicing.instMulActionUniversalCoverGL2Pos`,
  `CategoryTheory.Triangulated.BridgelandPreStability.instMulActionUniversalCoverGL2Pos`,
  `CategoryTheory.Triangulated.BridgelandPreStability.actRight`: group actions on slicings and
  pre-stability conditions, phase equivariance, metric displacement and rotation isometry bounds,
  compatibility with `Slicing.translate` and `BridgelandPreStability.shiftScale`, invariance of
  `BridgelandPreStability.HasSupportProperty`, and concrete non-commutativity, B-field shear, and
  deck separation witnesses on `DerivedCategory.Bounded (FGModuleCat.{0} ℚ)`.
-/

@[expose] public section

open scoped ENNReal Topology

namespace Complex
/-! ### Real orientation determinant on `ℂ` -/

/-- Real determinant `(T 1).re * (T I).im - (T 1).im * (T I).re` of `T : ℂ →ₗ[ℝ] ℂ` in `{1, I}`. -/
def realDet (T : ℂ →ₗ[ℝ] ℂ) : ℝ := (T 1).re * (T Complex.I).im - (T 1).im * (T Complex.I).re

/-- Definitional expansion of `Complex.realDet`. -/
theorem realDet_def (T : ℂ →ₗ[ℝ] ℂ) :
    realDet T = (T 1).re * (T Complex.I).im - (T 1).im * (T Complex.I).re := rfl

/-- The identity `ℝ`-linear map on `ℂ` has real determinant `1`. -/
@[simp, grind =] theorem realDet_id : realDet LinearMap.id = 1 := by simp [realDet]

private lemma linearMap_apply_eq_re_smul_add_im_smul {F : Type*} [FunLike F ℂ ℂ]
    [LinearMapClass F ℝ ℂ ℂ] (T : F) (z : ℂ) :
    T z = z.re • T 1 + z.im • T Complex.I := by
  conv_lhs => rw [← Complex.re_add_im z]
  have h1 : (z.re : ℂ) = z.re • (1 : ℂ) := by simp
  have h2 : (z.im : ℂ) * Complex.I = z.im • Complex.I := by simp
  rw [h1, h2, map_add, map_smul, map_smul]

/-- Multiplicativity of `Complex.realDet` under composition of `ℝ`-linear endomorphisms of `ℂ`. -/
@[simp, grind =] theorem realDet_comp (T₁ T₂ : ℂ →ₗ[ℝ] ℂ) :
    realDet (T₁.comp T₂) = realDet T₁ * realDet T₂ := by
  simp only [realDet, LinearMap.comp_apply, linearMap_apply_eq_re_smul_add_im_smul T₁ (T₂ 1),
    linearMap_apply_eq_re_smul_add_im_smul T₁ (T₂ Complex.I), add_re, add_im, smul_re, smul_im,
    smul_eq_mul]; ring

/-- `LinearMap.det T` agrees with `Complex.realDet T` for every `ℝ`-linear map `T : ℂ →ₗ[ℝ] ℂ`. -/
theorem linearMap_det_eq_realDet (T : ℂ →ₗ[ℝ] ℂ) : LinearMap.det T = realDet T := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr, realDet]; ring

/-- Every `ℝ`-linear endomorphism `T` of `ℂ` scales planar cross products by `realDet T`. -/
theorem cross_im_re_apply_eq_realDet_mul (T : ℂ →ₗ[ℝ] ℂ) (z w : ℂ) :
    (T z).re * (T w).im - (T z).im * (T w).re = realDet T * (z.re * w.im - z.im * w.re) := by
  rw [linearMap_apply_eq_re_smul_add_im_smul T z, linearMap_apply_eq_re_smul_add_im_smul T w]
  simp only [realDet, add_re, add_im, smul_re, smul_im, smul_eq_mul]; ring

/-! ### The universal covering group `UniversalCoverGL2Pos` -/
private lemma exp_pi_mul_half_mul_I :
    Complex.exp (Real.pi * ((1 / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
  have hhalf : Real.pi * ((1 / 2 : ℝ) : ℂ) * Complex.I = (Real.pi / 2 : ℝ) * Complex.I := by
    push_cast; ring
  rw [hhalf, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
    Real.sin_pi_div_two]; simp

/-- An element `g = (linEquiv, phaseMap)` of the universal covering group `GL̃⁺(2, ℝ)` consists of
an `ℝ`-linear equivalence `linEquiv : ℂ ≃ₗ[ℝ] ℂ` and a strictly increasing phase map
`phaseMap : ℝ → ℝ` satisfying unit shift periodicity `phaseMap (φ + 1) = phaseMap φ + 1` and
positive ray compatibility `linEquiv (exp (π φ I)) = r * exp (π (phaseMap φ) I)` with `r > 0`. -/
@[ext]
structure UniversalCoverGL2Pos where
  /-- Underlying `ℝ`-linear automorphism of `ℂ`. -/
  linEquiv : ℂ ≃ₗ[ℝ] ℂ
  /-- Lifted strictly increasing phase function `ℝ → ℝ`. -/
  phaseMap : ℝ → ℝ
  /-- Strict monotonicity of `phaseMap`. -/
  strictMono_phaseMap : StrictMono phaseMap
  /-- Unit shift periodicity `phaseMap (φ + 1) = phaseMap φ + 1`. -/
  phaseMap_add_one (φ : ℝ) : phaseMap (φ + 1) = phaseMap φ + 1
  /-- Positive ray compatibility between `linEquiv` and `phaseMap` on unit-circle rays. -/
  exists_pos_linEquiv_exp (φ : ℝ) : ∃ r : ℝ, 0 < r ∧
    linEquiv (Complex.exp (Real.pi * φ * Complex.I)) =
      (r : ℂ) * Complex.exp (Real.pi * phaseMap φ * Complex.I)

namespace UniversalCoverGL2Pos
/-- Every `g : UniversalCoverGL2Pos` automatically has strictly positive real determinant. -/
theorem realDet_pos (g : UniversalCoverGL2Pos) : 0 < realDet g.linEquiv.toLinearMap := by
  obtain ⟨r₀, hr₀, h₀⟩ := g.exists_pos_linEquiv_exp 0
  obtain ⟨r₁, hr₁, h₁⟩ := g.exists_pos_linEquiv_exp (1 / 2 : ℝ)
  have hexp0 : Complex.exp (Real.pi * ((0 : ℝ) : ℂ) * Complex.I) = 1 := by simp
  rw [hexp0] at h₀; rw [exp_pi_mul_half_mul_I] at h₁
  have hlt1 : g.phaseMap 0 < g.phaseMap (1 / 2) := g.strictMono_phaseMap (by norm_num)
  have hlt2 : g.phaseMap (1 / 2) < g.phaseMap 0 + 1 := by
    rw [← g.phaseMap_add_one 0]; exact g.strictMono_phaseMap (by norm_num)
  have hsin : 0 < Real.sin (Real.pi * (g.phaseMap (1 / 2) - g.phaseMap 0)) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (by linarith)) (by nlinarith [Real.pi_pos])
  have hdet : realDet g.linEquiv.toLinearMap =
      r₀ * r₁ * Real.sin (Real.pi * (g.phaseMap (1 / 2) - g.phaseMap 0)) := by
    have h0' : g.linEquiv.toLinearMap 1 = (r₀ : ℂ) *
        (Real.cos (Real.pi * g.phaseMap 0) + Real.sin (Real.pi * g.phaseMap 0) * Complex.I) := by
      simpa [← Complex.ofReal_mul, Complex.exp_mul_I] using h₀
    have h1' : g.linEquiv.toLinearMap Complex.I = (r₁ : ℂ) *
        (Real.cos (Real.pi * g.phaseMap (1 / 2)) +
          Real.sin (Real.pi * g.phaseMap (1 / 2)) * Complex.I) := by
      simpa [← Complex.ofReal_mul, Complex.exp_mul_I] using h₁
    rw [realDet, h0', h1']
    simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero,
      mul_one, sub_zero, add_zero]
    rw [mul_sub Real.pi, Real.sin_sub]; ring
  rw [hdet]; exact mul_pos (mul_pos hr₀ hr₁) hsin

/-- Every `g : UniversalCoverGL2Pos` has `0 < LinearMap.det g.linEquiv.toLinearMap`. -/
theorem det_pos (g : UniversalCoverGL2Pos) : 0 < LinearMap.det g.linEquiv.toLinearMap := by
  rw [linearMap_det_eq_realDet]; exact g.realDet_pos

private lemma phaseMap_add_nat (g : UniversalCoverGL2Pos) (φ : ℝ) :
    ∀ n : ℕ, g.phaseMap (φ + n) = g.phaseMap φ + n
  | 0 => by simp
  | n + 1 => by
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, g.phaseMap_add_one, g.phaseMap_add_nat φ n,
      add_assoc]

/-- Unit subtraction periodicity `g.phaseMap (φ - 1) = g.phaseMap φ - 1`. -/
theorem phaseMap_sub_one (g : UniversalCoverGL2Pos) (φ : ℝ) :
    g.phaseMap (φ - 1) = g.phaseMap φ - 1 := by
  have h := g.phaseMap_add_one (φ - 1); rw [sub_add_cancel] at h; linarith

/-- Integer shift equivariance `g.phaseMap (φ + n) = g.phaseMap φ + n` for all `n : ℤ`. -/
theorem phaseMap_add_int (g : UniversalCoverGL2Pos) (φ : ℝ) (n : ℤ) :
    g.phaseMap (φ + n) = g.phaseMap φ + n := by
  cases n with
  | ofNat m => simpa using g.phaseMap_add_nat φ m
  | negSucc m =>
    have h := g.phaseMap_add_nat (φ + Int.negSucc m) (m + 1)
    have h1 : φ + (Int.negSucc m : ℝ) + ((m + 1 : ℕ) : ℝ) = φ := by push_cast; ring
    rw [h1] at h; push_cast at h ⊢; linarith

/-- Integer subtraction equivariance `g.phaseMap (φ - n) = g.phaseMap φ - n` for all `n : ℤ`. -/
theorem phaseMap_sub_int (g : UniversalCoverGL2Pos) (φ : ℝ) (n : ℤ) :
    g.phaseMap (φ - n) = g.phaseMap φ - n := by
  simpa [sub_eq_add_neg] using g.phaseMap_add_int φ (-n)

/-- The phase map `g.phaseMap : ℝ → ℝ` of any `g : UniversalCoverGL2Pos` is continuous. -/
theorem continuous_phaseMap (g : UniversalCoverGL2Pos) : Continuous g.phaseMap := by
  rw [continuous_iff_continuousAt]; intro φ₀
  let L : ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap g.linEquiv.toLinearMap
  let u : ℝ → ℂ := fun φ ↦ L (Complex.exp (Real.pi * φ * Complex.I)) *
    Complex.exp (-(Real.pi * g.phaseMap φ₀ * Complex.I))
  have hu_cont : Continuous u := (L.continuous.comp (Complex.continuous_exp.comp
    ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))).mul continuous_const
  have hu_eq : ∀ φ : ℝ, ∃ r : ℝ, 0 < r ∧
      u φ = (r : ℂ) * Complex.exp (((g.phaseMap φ - g.phaseMap φ₀) * Real.pi : ℝ) * Complex.I) := by
    intro φ; obtain ⟨r, hr, hφ⟩ := g.exists_pos_linEquiv_exp φ
    refine ⟨r, hr, ?_⟩; dsimp [u, L]
    rw [hφ, mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  have hu0_slit : u φ₀ ∈ Complex.slitPlane := by
    obtain ⟨r, hr, h0⟩ := hu_eq φ₀
    rw [sub_self, zero_mul, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at h0
    rw [h0, Complex.mem_slitPlane_iff]; exact Or.inl (by simpa using hr)
  have harg_cont : ContinuousAt (fun φ ↦ (u φ).arg / Real.pi + g.phaseMap φ₀) φ₀ :=
    ((Complex.continuousAt_arg hu0_slit).comp hu_cont.continuousAt).div_const _ |>.add
      continuousAt_const
  refine harg_cont.congr ?_
  filter_upwards [Ioo_mem_nhds (by linarith : φ₀ - 1 < φ₀) (by linarith : φ₀ < φ₀ + 1)] with φ hφ
  obtain ⟨r, hr, hφ_eq⟩ := hu_eq φ
  have hlt_low : -1 < g.phaseMap φ - g.phaseMap φ₀ := by
    have h1 := g.strictMono_phaseMap hφ.1; rw [g.phaseMap_sub_one] at h1; linarith
  have hlt_high : g.phaseMap φ - g.phaseMap φ₀ < 1 := by
    have h2 := g.strictMono_phaseMap hφ.2; rw [g.phaseMap_add_one] at h2; linarith
  have hθ : (g.phaseMap φ - g.phaseMap φ₀) * Real.pi ∈ Set.Ioc (-Real.pi) Real.pi :=
    ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  rw [hφ_eq, Complex.exp_mul_I, Complex.arg_mul_cos_add_sin_mul_I hr hθ,
    mul_div_cancel_right₀ _ Real.pi_ne_zero, sub_add_cancel]

/-- Surjectivity of `g.phaseMap : ℝ → ℝ` via integer coercivity and intermediate values. -/
theorem surjective_phaseMap (g : UniversalCoverGL2Pos) : Function.Surjective g.phaseMap := by
  intro y
  let n : ℤ := max ⌈|y - g.phaseMap 0|⌉ 1
  have hn_ge : |y - g.phaseMap 0| ≤ (n : ℝ) :=
    (Int.le_ceil _).trans (by exact_mod_cast le_max_left _ _)
  have hn_pos : (0 : ℝ) ≤ n := by
    have h1 : (1 : ℤ) ≤ n := le_max_right _ _
    exact_mod_cast zero_le_one.trans h1
  have h_low : g.phaseMap (0 - n) ≤ y := by rw [g.phaseMap_sub_int]; linarith [(abs_le.mp hn_ge).1]
  have h_high : y ≤ g.phaseMap (0 + n) := by rw [g.phaseMap_add_int]; linarith [(abs_le.mp hn_ge).2]
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc (by linarith : (0 : ℝ) - n ≤ 0 + n)
    g.continuous_phaseMap.continuousOn ⟨h_low, h_high⟩
  exact ⟨x, hx⟩

/-- Bijectivity of `g.phaseMap : ℝ → ℝ`. -/
theorem bijective_phaseMap (g : UniversalCoverGL2Pos) : Function.Bijective g.phaseMap :=
  ⟨g.strictMono_phaseMap.injective, g.surjective_phaseMap⟩

/-- Order-isomorphism `ℝ ≃o ℝ` induced by `g.phaseMap`. -/
noncomputable def phaseOrderIso (g : UniversalCoverGL2Pos) : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective g.phaseMap g.strictMono_phaseMap g.surjective_phaseMap

/-- Evaluation of `g.phaseOrderIso` agrees with `g.phaseMap`. -/
@[simp, grind =] theorem phaseOrderIso_apply (g : UniversalCoverGL2Pos) (φ : ℝ) :
    g.phaseOrderIso φ = g.phaseMap φ := rfl

/-- Homeomorphism `ℝ ≃ₜ ℝ` induced by `g.phaseMap`. -/
noncomputable def phaseHomeomorph (g : UniversalCoverGL2Pos) : ℝ ≃ₜ ℝ :=
  g.phaseOrderIso.toHomeomorph

/-- Evaluation of `g.phaseHomeomorph` agrees with `g.phaseMap`. -/
@[simp, grind =] theorem phaseHomeomorph_apply (g : UniversalCoverGL2Pos) (φ : ℝ) :
    g.phaseHomeomorph φ = g.phaseMap φ := rfl

/-- Evaluation of `g.phaseHomeomorph.symm` agrees with `g.phaseOrderIso.symm`. -/
@[simp, grind =] theorem phaseHomeomorph_symm_apply (g : UniversalCoverGL2Pos) (φ : ℝ) :
    g.phaseHomeomorph.symm φ = g.phaseOrderIso.symm φ := rfl

/-- Group structure on `UniversalCoverGL2Pos` acting on the left of `ℂ` and `ℝ` by composition. -/
noncomputable instance instGroup : Group UniversalCoverGL2Pos where
  mul g₁ g₂ :=
    { linEquiv := g₂.linEquiv.trans g₁.linEquiv
      phaseMap := g₁.phaseMap ∘ g₂.phaseMap
      strictMono_phaseMap := g₁.strictMono_phaseMap.comp g₂.strictMono_phaseMap
      phaseMap_add_one := fun φ ↦ by dsimp; rw [g₂.phaseMap_add_one, g₁.phaseMap_add_one]
      exists_pos_linEquiv_exp := fun φ ↦ by
        obtain ⟨r₂, hr₂, h₂⟩ := g₂.exists_pos_linEquiv_exp φ
        obtain ⟨r₁, hr₁, h₁⟩ := g₁.exists_pos_linEquiv_exp (g₂.phaseMap φ)
        refine ⟨r₂ * r₁, mul_pos hr₂ hr₁, ?_⟩
        dsimp; rw [h₂, ← Complex.real_smul, map_smul, Complex.real_smul, h₁, Complex.ofReal_mul]
        ring }
  one :=
    { linEquiv := LinearEquiv.refl ℝ ℂ, phaseMap := id, strictMono_phaseMap := strictMono_id,
      phaseMap_add_one := fun _ ↦ rfl
      exists_pos_linEquiv_exp := fun _ ↦ ⟨1, zero_lt_one, by simp⟩ }
  inv g :=
    { linEquiv := g.linEquiv.symm
      phaseMap := g.phaseOrderIso.symm
      strictMono_phaseMap := g.phaseOrderIso.symm.strictMono
      phaseMap_add_one := fun ψ ↦ g.phaseOrderIso.injective <| by
        rw [g.phaseOrderIso.apply_symm_apply, phaseOrderIso_apply, g.phaseMap_add_one,
          ← phaseOrderIso_apply, g.phaseOrderIso.apply_symm_apply]
      exists_pos_linEquiv_exp := fun ψ ↦ by
        obtain ⟨r, hr, h⟩ := g.exists_pos_linEquiv_exp (g.phaseOrderIso.symm ψ)
        have hψ : g.phaseMap (g.phaseOrderIso.symm ψ) = ψ := g.phaseOrderIso.apply_symm_apply ψ
        rw [hψ] at h
        refine ⟨r⁻¹, inv_pos.mpr hr, g.linEquiv.injective ?_⟩
        have hsmul : ((r⁻¹ : ℝ) : ℂ) *
            Complex.exp (Real.pi * (g.phaseOrderIso.symm ψ : ℂ) * Complex.I) =
            (r⁻¹ : ℝ) • Complex.exp (Real.pi * (g.phaseOrderIso.symm ψ : ℂ) * Complex.I) := by
          rw [Complex.real_smul]
        have hrc : ((r⁻¹ : ℝ) : ℂ) * (r : ℂ) = 1 := by
          rw [← Complex.ofReal_mul, inv_mul_cancel₀ hr.ne', Complex.ofReal_one]
        rw [g.linEquiv.apply_symm_apply, hsmul, map_smul, Complex.real_smul, h, ← mul_assoc, hrc,
          one_mul] }
  mul_assoc _ _ _ := by ext <;> rfl
  one_mul _ := by ext <;> rfl
  mul_one _ := by ext <;> rfl
  inv_mul_cancel g := by
    ext z; exacts [g.linEquiv.symm_apply_apply z, g.phaseOrderIso.symm_apply_apply z]

/-- The identity element of `UniversalCoverGL2Pos` acts on `ℂ` as `LinearEquiv.refl ℝ ℂ`. -/
@[simp, grind =] theorem one_linEquiv :
    (1 : UniversalCoverGL2Pos).linEquiv = LinearEquiv.refl ℝ ℂ := rfl

/-- The identity element of `UniversalCoverGL2Pos` has identity phase map `id`. -/
@[simp, grind =] theorem one_phaseMap : (1 : UniversalCoverGL2Pos).phaseMap = id := rfl

/-- The linear equivalence of `g₁ * g₂` is the composition `g₂.linEquiv.trans g₁.linEquiv`. -/
@[simp, grind =] theorem mul_linEquiv (g₁ g₂ : UniversalCoverGL2Pos) :
    (g₁ * g₂).linEquiv = g₂.linEquiv.trans g₁.linEquiv := rfl

/-- Pointwise action of `(g₁ * g₂).linEquiv` by left composition on `ℂ`. -/
@[grind =] theorem mul_linEquiv_apply (g₁ g₂ : UniversalCoverGL2Pos) (z : ℂ) :
    (g₁ * g₂).linEquiv z = g₁.linEquiv (g₂.linEquiv z) := rfl

/-- Pointwise action of `(g₁ * g₂).phaseMap` by left composition on `ℝ`. -/
@[simp, grind =] theorem mul_phaseMap_apply (g₁ g₂ : UniversalCoverGL2Pos) (φ : ℝ) :
    (g₁ * g₂).phaseMap φ = g₁.phaseMap (g₂.phaseMap φ) := rfl

/-- The linear equivalence of `g⁻¹` is `g.linEquiv.symm`. -/
@[simp, grind =] theorem inv_linEquiv (g : UniversalCoverGL2Pos) :
    g⁻¹.linEquiv = g.linEquiv.symm := rfl

/-- The phase map of `g⁻¹` is the order-isomorphism inverse `g.phaseOrderIso.symm`. -/
@[simp, grind =] theorem inv_phaseMap (g : UniversalCoverGL2Pos) :
    g⁻¹.phaseMap = g.phaseOrderIso.symm := rfl

/-- Left cancellation of `g.phaseOrderIso.symm` with `g.phaseMap`. -/
@[simp, grind =] theorem phaseOrderIso_symm_phaseMap (g : UniversalCoverGL2Pos) (φ : ℝ) :
    g.phaseOrderIso.symm (g.phaseMap φ) = φ := g.phaseOrderIso.symm_apply_apply φ

/-- Right cancellation of `g.phaseMap` with `g.phaseOrderIso.symm`. -/
@[simp, grind =] theorem phaseMap_phaseOrderIso_symm (g : UniversalCoverGL2Pos) (φ : ℝ) :
    g.phaseMap (g.phaseOrderIso.symm φ) = φ := g.phaseOrderIso.apply_symm_apply φ

/-- Left cancellation `g⁻¹.phaseMap (g.phaseMap φ) = φ`. -/
theorem inv_phaseMap_phaseMap (g : UniversalCoverGL2Pos) (φ : ℝ) :
    g⁻¹.phaseMap (g.phaseMap φ) = φ := g.phaseOrderIso.symm_apply_apply φ

/-- Right cancellation `g.phaseMap (g⁻¹.phaseMap φ) = φ`. -/
theorem phaseMap_inv_phaseMap (g : UniversalCoverGL2Pos) (φ : ℝ) :
    g.phaseMap (g⁻¹.phaseMap φ) = φ := g.phaseOrderIso.apply_symm_apply φ

/-! ### Canonical lifts: scaled rotations, deck transformations, half-plane lifts, and shears -/
private lemma mul_exp_neg_mul_cancel {c : ℝ} (hc : 0 < c) (θ : ℝ) :
    ((c : ℂ) * Complex.exp (Real.pi * θ * Complex.I)) *
      ((c⁻¹ : ℂ) * Complex.exp (-(Real.pi * θ * Complex.I))) = 1 := by
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  calc ((c : ℂ) * Complex.exp (Real.pi * θ * Complex.I)) *
      ((c⁻¹ : ℂ) * Complex.exp (-(Real.pi * θ * Complex.I)))
    _ = ((c : ℂ) * (c : ℂ)⁻¹) *
        (Complex.exp (Real.pi * θ * Complex.I) * Complex.exp (-(Real.pi * θ * Complex.I))) := by
        ring
    _ = 1 := by rw [mul_inv_cancel₀ hc0, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero,
        mul_one]

/-- Scaled rotation lift `R_{θ, c}` (`0 < c`) sending `z ↦ c * exp(π θ I) * z` and `φ ↦ φ + θ`. -/
noncomputable def scaledRotate (θ : ℝ) (c : ℝ) (hc : 0 < c) : UniversalCoverGL2Pos where
  linEquiv := LinearEquiv.ofLinearMap
    (((c : ℂ) * Complex.exp (Real.pi * θ * Complex.I)) • LinearMap.id)
    (((c⁻¹ : ℂ) * Complex.exp (-(Real.pi * θ * Complex.I))) • LinearMap.id)
    (by
      ext z; simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
      rw [← mul_assoc, mul_exp_neg_mul_cancel hc θ, one_mul])
    (by
      ext z; simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
      rw [← mul_assoc, mul_comm ((c⁻¹ : ℂ) * _), mul_exp_neg_mul_cancel hc θ, one_mul])
  phaseMap φ := φ + θ
  strictMono_phaseMap _ _ h := by dsimp; linarith
  phaseMap_add_one φ := by ring
  exists_pos_linEquiv_exp φ := ⟨c, hc, by
    change (c : ℂ) * Complex.exp (Real.pi * θ * Complex.I) *
        Complex.exp (Real.pi * φ * Complex.I) =
      (c : ℂ) * Complex.exp (Real.pi * ((φ + θ : ℝ) : ℂ) * Complex.I)
    rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring⟩

/-- Pointwise `ℂ`-action of the scaled rotation lift `scaledRotate θ c hc`. -/
@[simp, grind =] theorem scaledRotate_linEquiv_apply (θ : ℝ) {c : ℝ} (hc : 0 < c) (z : ℂ) :
    (scaledRotate θ c hc).linEquiv z = (c : ℂ) * Complex.exp (Real.pi * θ * Complex.I) * z := rfl

/-- Pointwise phase translation of `scaledRotate θ c hc` on `ℝ`. -/
@[simp, grind =] theorem scaledRotate_phaseMap_apply (θ : ℝ) {c : ℝ} (hc : 0 < c) (φ : ℝ) :
    (scaledRotate θ c hc).phaseMap φ = φ + θ := rfl

/-- The zero-angle, unit-scale rotation `scaledRotate 0 1 zero_lt_one` is the identity. -/
@[simp, grind =] theorem scaledRotate_zero_one : scaledRotate 0 1 zero_lt_one = 1 := by
  ext z <;> simp

/-- Composition law for scaled rotation lifts. -/
theorem scaledRotate_mul_scaledRotate (θ₁ θ₂ : ℝ) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    scaledRotate θ₁ c₁ hc₁ * scaledRotate θ₂ c₂ hc₂ =
      scaledRotate (θ₁ + θ₂) (c₁ * c₂) (mul_pos hc₁ hc₂) := by
  ext z
  · simp only [mul_linEquiv_apply, scaledRotate_linEquiv_apply, Complex.ofReal_mul]
    calc (c₁ : ℂ) * Complex.exp (Real.pi * θ₁ * Complex.I) *
        ((c₂ : ℂ) * Complex.exp (Real.pi * θ₂ * Complex.I) * z)
      _ = (c₁ : ℂ) * (c₂ : ℂ) *
          (Complex.exp (Real.pi * θ₁ * Complex.I) * Complex.exp (Real.pi * θ₂ * Complex.I)) *
          z := by ring
      _ = (c₁ : ℂ) * (c₂ : ℂ) *
          Complex.exp (Real.pi * ((θ₁ + θ₂ : ℝ) : ℂ) * Complex.I) * z := by
        rw [← Complex.exp_add]; congr 3; push_cast; ring
  · simp [add_assoc, add_comm θ₁ θ₂]

/-- Inverse of a scaled rotation lift. -/
@[simp, grind =] theorem scaledRotate_inv (θ : ℝ) {c : ℝ} (hc : 0 < c) :
    (scaledRotate θ c hc)⁻¹ = scaledRotate (-θ) c⁻¹ (inv_pos.mpr hc) := by
  apply mul_left_cancel (a := scaledRotate θ c hc)
  rw [mul_inv_cancel, scaledRotate_mul_scaledRotate]; ext z <;> simp [hc.ne']

/-- Pure rotation lift `R_θ = scaledRotate θ 1` sending `z ↦ exp(π θ I) * z` and `φ ↦ φ + θ`. -/
noncomputable def rotate (θ : ℝ) : UniversalCoverGL2Pos := scaledRotate θ 1 zero_lt_one

/-- Definitional expansion of `rotate θ` as `scaledRotate θ 1 zero_lt_one`. -/
theorem rotate_def (θ : ℝ) : rotate θ = scaledRotate θ 1 zero_lt_one := rfl

/-- Pointwise `ℂ`-action of the pure rotation lift `rotate θ`. -/
@[simp, grind =] theorem rotate_linEquiv_apply (θ : ℝ) (z : ℂ) :
    (rotate θ).linEquiv z = Complex.exp (Real.pi * θ * Complex.I) * z := by simp [rotate]

/-- Pointwise phase translation of the pure rotation lift `rotate θ`. -/
@[simp, grind =] theorem rotate_phaseMap_apply (θ φ : ℝ) :
    (rotate θ).phaseMap φ = φ + θ := rfl

/-- Zero-angle pure rotation `rotate 0` is the identity element. -/
@[simp, grind =] theorem rotate_zero : rotate 0 = 1 := scaledRotate_zero_one

/-- One-parameter subgroup law `rotate (θ₁ + θ₂) = rotate θ₁ * rotate θ₂`. -/
theorem rotate_add (θ₁ θ₂ : ℝ) : rotate (θ₁ + θ₂) = rotate θ₁ * rotate θ₂ := by
  rw [rotate_def θ₁, rotate_def θ₂, scaledRotate_mul_scaledRotate]; simp [rotate]

/-- Inverse of a pure rotation lift: `(rotate θ)⁻¹ = rotate (-θ)`. -/
@[simp, grind =] theorem rotate_inv (θ : ℝ) : (rotate θ)⁻¹ = rotate (-θ) := by
  rw [rotate_def, scaledRotate_inv]; simp [rotate]

/-- Central deck transformation `deck k = rotate (2 * k)` (`k : ℤ`) acting as `(id_ℂ, · + 2k)`. -/
noncomputable def deck (k : ℤ) : UniversalCoverGL2Pos := rotate (2 * k)

/-- Definitional expansion of the central deck lift `deck k` as `rotate (2 * k)`. -/
theorem deck_def (k : ℤ) : deck k = rotate (2 * k) := rfl

/-- Every deck transformation `deck k` projects to `LinearEquiv.refl ℝ ℂ`. -/
@[simp, grind =] theorem deck_linEquiv (k : ℤ) :
    (deck k).linEquiv = LinearEquiv.refl ℝ ℂ := by
  ext z; rw [deck, rotate_linEquiv_apply]
  have hexp : Complex.exp (Real.pi * ((2 * (k : ℝ) : ℝ) : ℂ) * Complex.I) = 1 := by
    have heq : (Real.pi * ((2 * (k : ℝ) : ℝ) : ℂ) * Complex.I : ℂ) =
        (k : ℤ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [heq, Complex.exp_int_mul_two_pi_mul_I]
  rw [hexp, one_mul, LinearEquiv.refl_apply]

/-- Pointwise phase shift of `deck k` by `2 * k`. -/
@[simp, grind =] theorem deck_phaseMap_apply (k : ℤ) (φ : ℝ) :
    (deck k).phaseMap φ = φ + 2 * k := rfl

/-- The trivial deck transformation `deck 0` is the identity element. -/
@[simp, grind =] theorem deck_zero : deck 0 = 1 := by simp [deck]

/-- Group homomorphism law `deck (k₁ + k₂) = deck k₁ * deck k₂` on `ℤ`. -/
theorem deck_add (k₁ k₂ : ℤ) : deck (k₁ + k₂) = deck k₁ * deck k₂ := by
  rw [deck, deck, deck, ← rotate_add]; congr 1; push_cast; ring

private lemma memUpperHalfPlane_apply_exp_of_preserving {F : Type*} [FunLike F ℂ ℂ]
    [LinearMapClass F ℝ ℂ ℂ] (T : F)
    (hre1 : 0 < (T 1).re) (him1 : (T 1).im = 0) (himI : 0 < (T Complex.I).im)
    {ψ : ℝ} (hψ : ψ ∈ Set.Ioc 0 1) :
    (T (Complex.exp (Real.pi * ψ * Complex.I))).MemSemiClosedUpperHalfPlane := by
  have him : (T (Complex.exp (Real.pi * ψ * Complex.I))).im =
      Real.sin (Real.pi * ψ) * (T Complex.I).im := by
    have hT := linearMap_apply_eq_re_smul_add_im_smul T (Complex.exp (Real.pi * ψ * Complex.I))
    have hexp_im : (Complex.exp (Real.pi * ψ * Complex.I)).im = Real.sin (Real.pi * ψ) := by
      rw [show (Real.pi * ψ : ℂ) * Complex.I = ((Real.pi * ψ : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_ofReal_mul_I_im]
    rw [hT, add_im, smul_im, smul_im, him1, smul_zero, zero_add, hexp_im, smul_eq_mul]
  rcases lt_or_eq_of_le hψ.2 with hlt1 | rfl
  · exact Or.inl (him ▸ mul_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hψ.1)
      (by nlinarith [Real.pi_pos])) himI)
  · refine Or.inr ⟨by rw [him, mul_one, Real.sin_pi, zero_mul], ?_⟩
    have hexp1 : Complex.exp (Real.pi * ((1 : ℝ) : ℂ) * Complex.I) = -1 := by simp
    rw [hexp1, map_neg, neg_re]; linarith

/-- Canonical lift of `T : ℂ ≃ₗ[ℝ] ℂ` with `0 < (T 1).re`, `(T 1).im = 0`, `0 < (T I).im`,
fixing every integer phase `n : ℤ`. -/
noncomputable def ofUpperHalfPlanePreserving (T : ℂ ≃ₗ[ℝ] ℂ)
    (hre1 : 0 < (T 1).re) (him1 : (T 1).im = 0) (himI : 0 < (T Complex.I).im) :
    UniversalCoverGL2Pos where
  linEquiv := T
  phaseMap φ := -(⌊1 - φ⌋ : ℝ) +
    (T (Complex.exp (Real.pi * ((φ + ⌊1 - φ⌋ : ℝ) : ℂ) * Complex.I))).bridgelandPhase
  strictMono_phaseMap := by
    have hdet : 0 < realDet T.toLinearMap := by
      change 0 < (T 1).re * (T Complex.I).im - (T 1).im * (T Complex.I).re
      rw [him1, zero_mul, sub_zero]; exact mul_pos hre1 himI
    have hIoc_mono : ∀ {ψ₁ ψ₂ : ℝ}, ψ₁ ∈ Set.Ioc 0 1 → ψ₂ ∈ Set.Ioc 0 1 → ψ₁ < ψ₂ →
        (T (Complex.exp (Real.pi * ψ₁ * Complex.I))).bridgelandPhase <
          (T (Complex.exp (Real.pi * ψ₂ * Complex.I))).bridgelandPhase := by
      intro ψ₁ ψ₂ h₁ h₂ hlt
      have heq1 : Complex.exp (Real.pi * ψ₁ * Complex.I) =
          (1 : ℝ) * Complex.exp ((ψ₁ * Real.pi : ℝ) * Complex.I) := by
        push_cast; rw [one_mul, mul_comm (ψ₁ : ℂ)]
      have heq2 : Complex.exp (Real.pi * ψ₂ * Complex.I) =
          (1 : ℝ) * Complex.exp ((ψ₂ * Real.pi : ℝ) * Complex.I) := by
        push_cast; rw [one_mul, mul_comm (ψ₂ : ℂ)]
      have hz₁ : (Complex.exp (Real.pi * ψ₁ * Complex.I)).MemSemiClosedUpperHalfPlane :=
        heq1 ▸ Complex.memSemiClosedUpperHalfPlane_mul_exp_pi_mul_I zero_lt_one h₁
      have hz₂ : (Complex.exp (Real.pi * ψ₂ * Complex.I)).MemSemiClosedUpperHalfPlane :=
        heq2 ▸ Complex.memSemiClosedUpperHalfPlane_mul_exp_pi_mul_I zero_lt_one h₂
      have hTz₁ := memUpperHalfPlane_apply_exp_of_preserving T hre1 him1 himI h₁
      have hTz₂ := memUpperHalfPlane_apply_exp_of_preserving T hre1 him1 himI h₂
      rw [Complex.bridgelandPhase_lt_iff hTz₁ hTz₂]
      have hphase_lt : (Complex.exp (Real.pi * ψ₁ * Complex.I)).bridgelandPhase <
          (Complex.exp (Real.pi * ψ₂ * Complex.I)).bridgelandPhase := by
        rw [heq1, Complex.bridgelandPhase_mul_exp_pi_mul_I zero_lt_one h₁,
          heq2, Complex.bridgelandPhase_mul_exp_pi_mul_I zero_lt_one h₂]; exact hlt
      rw [Complex.bridgelandPhase_lt_iff hz₁ hz₂] at hphase_lt
      have hcross := cross_im_re_apply_eq_realDet_mul T.toLinearMap
        (Complex.exp (Real.pi * ψ₁ * Complex.I)) (Complex.exp (Real.pi * ψ₂ * Complex.I))
      change (T _).re * (T _).im - (T _).im * (T _).re = _ at hcross; nlinarith
    intro φ₁ φ₂ hlt; dsimp only
    have hψ₁ : φ₁ + (⌊1 - φ₁⌋ : ℝ) ∈ Set.Ioc 0 1 :=
      ⟨by linarith [Int.lt_floor_add_one (1 - φ₁)], by linarith [Int.floor_le (1 - φ₁)]⟩
    have hψ₂ : φ₂ + (⌊1 - φ₂⌋ : ℝ) ∈ Set.Ioc 0 1 :=
      ⟨by linarith [Int.lt_floor_add_one (1 - φ₂)], by linarith [Int.floor_le (1 - φ₂)]⟩
    rcases eq_or_lt_of_le (Int.floor_mono (by linarith : 1 - φ₂ ≤ 1 - φ₁)) with hm_eq | hm_lt
    · rw [hm_eq]; linarith [hIoc_mono hψ₁ (hm_eq ▸ hψ₂) (by linarith)]
    · have hb₁ := (Complex.memSemiClosedUpperHalfPlane_iff_bridgelandPhase_mem_Ioc.mp
        (memUpperHalfPlane_apply_exp_of_preserving T hre1 him1 himI hψ₁)).2
      have hb₂ := (Complex.memSemiClosedUpperHalfPlane_iff_bridgelandPhase_mem_Ioc.mp
        (memUpperHalfPlane_apply_exp_of_preserving T hre1 him1 himI hψ₂)).1
      have hm_cast : (⌊1 - φ₂⌋ : ℝ) + 1 ≤ (⌊1 - φ₁⌋ : ℝ) := by
        exact_mod_cast Int.add_one_le_iff.mpr hm_lt
      linarith
  phaseMap_add_one φ := by
    rw [show 1 - (φ + 1) = (1 - φ) - 1 by ring, Int.floor_sub_one,
      show (φ + 1 + ((⌊1 - φ⌋ - 1 : ℤ) : ℝ)) = φ + (⌊1 - φ⌋ : ℝ) by push_cast; ring]
    push_cast; ring
  exists_pos_linEquiv_exp φ := by
    have hψ : φ + (⌊1 - φ⌋ : ℝ) ∈ Set.Ioc 0 1 :=
      ⟨by linarith [Int.lt_floor_add_one (1 - φ)], by linarith [Int.floor_le (1 - φ)]⟩
    let w := T (Complex.exp (Real.pi * ((φ + ⌊1 - φ⌋ : ℝ) : ℂ) * Complex.I))
    have hw := memUpperHalfPlane_apply_exp_of_preserving T hre1 him1 himI hψ
    refine ⟨‖w‖, hw.norm_pos, ?_⟩
    have hexp_shift : Complex.exp (Real.pi * φ * Complex.I) =
        (-1 : ℂ) ^ (-⌊1 - φ⌋) * Complex.exp (Real.pi * ((φ + ⌊1 - φ⌋ : ℝ) : ℂ) * Complex.I) := by
      rw [show (Real.pi * φ * Complex.I : ℂ) = Real.pi * ((φ + ⌊1 - φ⌋ : ℝ) : ℂ) * Complex.I +
          (-⌊1 - φ⌋ : ℤ) * (Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_add, exp_intCast_mul, Complex.exp_pi_mul_I, mul_comm]
    have hTw : T (Complex.exp (Real.pi * φ * Complex.I)) = ((-1 : ℂ) ^ (-⌊1 - φ⌋)) * w := by
      have hreal_pow : ((-1 : ℂ) ^ (-⌊1 - φ⌋)) = (((-1 : ℝ) ^ (-⌊1 - φ⌋) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hexp_shift, hreal_pow, ← Complex.real_smul, map_smul, Complex.real_smul]
    have hw_polar : (‖w‖ : ℂ) * Complex.exp (Real.pi * w.bridgelandPhase * Complex.I) = w := by
      have hp := Complex.norm_mul_exp_bridgelandPhase_mul_pi_mul_I w
      rwa [show ((w.bridgelandPhase * Real.pi : ℝ) : ℂ) = Real.pi * w.bridgelandPhase by
        push_cast; ring] at hp
    have hexp_rhs :
        Complex.exp (Real.pi * ((-(⌊1 - φ⌋ : ℝ) + w.bridgelandPhase : ℝ) : ℂ) * Complex.I) =
        (-1 : ℂ) ^ (-⌊1 - φ⌋) * Complex.exp (Real.pi * w.bridgelandPhase * Complex.I) := by
      rw [show (Real.pi * ((-(⌊1 - φ⌋ : ℝ) + w.bridgelandPhase : ℝ) : ℂ) * Complex.I : ℂ) =
          (-⌊1 - φ⌋ : ℤ) * (Real.pi * Complex.I) + Real.pi * w.bridgelandPhase * Complex.I by
        push_cast; ring, Complex.exp_add, exp_intCast_mul, Complex.exp_pi_mul_I]
    change T (Complex.exp (Real.pi * φ * Complex.I)) =
      (‖w‖ : ℂ) *
        Complex.exp (Real.pi * ((-(⌊1 - φ⌋ : ℝ) + w.bridgelandPhase : ℝ) : ℂ) * Complex.I)
    rw [hTw, hexp_rhs]
    calc (-1 : ℂ) ^ (-⌊1 - φ⌋) * w
      _ = (-1 : ℂ) ^ (-⌊1 - φ⌋) *
          ((‖w‖ : ℂ) * Complex.exp (Real.pi * w.bridgelandPhase * Complex.I)) := by rw [hw_polar]
      _ = (‖w‖ : ℂ) *
          ((-1 : ℂ) ^ (-⌊1 - φ⌋) * Complex.exp (Real.pi * w.bridgelandPhase * Complex.I)) := by ring

/-- The underlying linear equivalence of `ofUpperHalfPlanePreserving T` is `T`. -/
@[simp, grind =] theorem ofUpperHalfPlanePreserving_linEquiv (T : ℂ ≃ₗ[ℝ] ℂ)
    (hre1 : 0 < (T 1).re) (him1 : (T 1).im = 0) (himI : 0 < (T Complex.I).im) :
    (ofUpperHalfPlanePreserving T hre1 him1 himI).linEquiv = T := rfl

/-- On `φ ∈ Set.Ioc 0 1`, `ofUpperHalfPlanePreserving T` evaluates to the Bridgeland phase of
`T (exp (π φ I))`. -/
theorem ofUpperHalfPlanePreserving_phaseMap_of_mem_Ioc (T : ℂ ≃ₗ[ℝ] ℂ)
    (hre1 : 0 < (T 1).re) (him1 : (T 1).im = 0) (himI : 0 < (T Complex.I).im)
    {φ : ℝ} (hφ : φ ∈ Set.Ioc 0 1) :
    (ofUpperHalfPlanePreserving T hre1 him1 himI).phaseMap φ =
      (T (Complex.exp (Real.pi * φ * Complex.I))).bridgelandPhase := by
  have hfl : ⌊1 - φ⌋ = 0 := Int.floor_eq_iff.mpr ⟨by simp [hφ.2], by norm_num; linarith [hφ.1]⟩
  change -(⌊1 - φ⌋ : ℝ) + _ = _; rw [hfl]; simp

/-- Every integer phase `n : ℤ` is fixed by `ofUpperHalfPlanePreserving T`. -/
@[simp, grind =] theorem ofUpperHalfPlanePreserving_phaseMap_int (T : ℂ ≃ₗ[ℝ] ℂ)
    (hre1 : 0 < (T 1).re) (him1 : (T 1).im = 0) (himI : 0 < (T Complex.I).im) (n : ℤ) :
    (ofUpperHalfPlanePreserving T hre1 him1 himI).phaseMap n = n := by
  have h1 : (ofUpperHalfPlanePreserving T hre1 him1 himI).phaseMap 1 = 1 := by
    rw [ofUpperHalfPlanePreserving_phaseMap_of_mem_Ioc T hre1 him1 himI ⟨zero_lt_one, le_rfl⟩]
    have hexp1 : Complex.exp (Real.pi * ((1 : ℝ) : ℂ) * Complex.I) = -1 := by simp
    rw [hexp1, map_neg, Complex.bridgelandPhase_def,
      Complex.arg_eq_pi_iff.mpr ⟨by simp [hre1], by simp [him1]⟩, div_self Real.pi_ne_zero]
  have hshift := (ofUpperHalfPlanePreserving T hre1 him1 himI).phaseMap_add_int 1 (n - 1)
  rw [show (1 : ℝ) + ((n - 1 : ℤ) : ℝ) = (n : ℝ) by push_cast; ring, h1] at hshift
  rw [hshift]; push_cast; ring

/-- Underlying `ℝ`-linear equivalence `x + i y ↦ (x + s y) + i y` of a B-field shear. -/
noncomputable def shearLinEquiv (s : ℝ) : ℂ ≃ₗ[ℝ] ℂ :=
  LinearEquiv.ofLinearMap
    { toFun := fun z ↦ ((z.re + s * z.im : ℝ) : ℂ) + (z.im : ℂ) * Complex.I
      map_add' := fun z w ↦ by simp only [add_re, add_im]; push_cast; ring
      map_smul' := fun r z ↦ by
        simp only [RingHom.id_apply, Complex.real_smul, re_ofReal_mul, im_ofReal_mul]
        push_cast; ring }
    { toFun := fun z ↦ ((z.re - s * z.im : ℝ) : ℂ) + (z.im : ℂ) * Complex.I
      map_add' := fun z w ↦ by simp only [add_re, add_im]; push_cast; ring
      map_smul' := fun r z ↦ by
        simp only [RingHom.id_apply, Complex.real_smul, re_ofReal_mul, im_ofReal_mul]
        push_cast; ring }
    (by ext z; simp) (by ext z; simp)

/-- Pointwise formula `x + i y ↦ (x + s y) + i y` for `shearLinEquiv s`. -/
@[simp, grind =] theorem shearLinEquiv_apply (s : ℝ) (z : ℂ) :
    shearLinEquiv s z = ((z.re + s * z.im : ℝ) : ℂ) + (z.im : ℂ) * Complex.I := rfl

/-- B-field upper-triangular shear lift `S_s` sending `x + i y ↦ (x + s y) + i y` and fixing all
integer phases `n : ℤ`. -/
noncomputable def shear (s : ℝ) : UniversalCoverGL2Pos :=
  ofUpperHalfPlanePreserving (shearLinEquiv s) (by simp) (by simp) (by simp)

/-- The underlying linear equivalence of `shear s` is `shearLinEquiv s`. -/
@[simp, grind =] theorem shear_linEquiv (s : ℝ) : (shear s).linEquiv = shearLinEquiv s := rfl

/-- Pointwise formula `x + i y ↦ (x + s y) + i y` for `(shear s).linEquiv`. -/
@[grind =] theorem shear_linEquiv_apply (s : ℝ) (z : ℂ) :
    (shear s).linEquiv z = ((z.re + s * z.im : ℝ) : ℂ) + (z.im : ℂ) * Complex.I := rfl

/-- Every B-field shear `shear s` fixes all integer phases `n : ℤ`. -/
@[simp, grind =] theorem shear_phaseMap_int (s : ℝ) (n : ℤ) : (shear s).phaseMap n = n :=
  ofUpperHalfPlanePreserving_phaseMap_int _ _ _ _ n

/-! ### Central short exact sequence `0 → ℤ → UniversalCoverGL2Pos → GL⁺(2, ℝ) → 1` -/
private lemma eq_of_continuous_forall_exists_int {q : ℝ → ℝ} (hq : Continuous q)
    (hint : ∀ t : ℝ, ∃ m : ℤ, q t = m) (x y : ℝ) : q x = q y := by
  have hstep : ∀ {a b : ℝ} {ma mb : ℤ}, q a = ma → q b = mb → ma < mb → False := by
    intro a b ma mb ha hb hlt
    have hmb : (ma : ℝ) + 1 ≤ (mb : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
    obtain ⟨t, ht⟩ := intermediate_value_univ a b hq
      (show (ma : ℝ) + 1 / 2 ∈ Set.Icc (q a) (q b) by rw [ha, hb]; exact ⟨by linarith, by linarith⟩)
    obtain ⟨mt, hmt⟩ := hint t
    have h2 : (2 * ma + 1 : ℤ) = 2 * mt := by
      exact_mod_cast (by linarith [ht, hmt] : (2 : ℝ) * ma + 1 = 2 * mt)
    omega
  obtain ⟨mx, hmx⟩ := hint x; obtain ⟨my, hmy⟩ := hint y
  rcases lt_trichotomy mx my with hlt | rfl | hgt
  · exact (hstep hmx hmy hlt).elim
  · rw [hmx, hmy]
  · exact (hstep hmy hmx hgt).elim

/-- Surjectivity of `UniversalCoverGL2Pos → GL⁺(2, ℝ)`: every `ℝ`-linear automorphism `T` of `ℂ`
with `0 < realDet T` lifts to `UniversalCoverGL2Pos`. -/
theorem exists_lift_of_realDet_pos (T : ℂ ≃ₗ[ℝ] ℂ) (hdet : 0 < realDet T.toLinearMap) :
    ∃ g : UniversalCoverGL2Pos, g.linEquiv = T := by
  have hT1_ne : T 1 ≠ 0 := fun h0 ↦ one_ne_zero (T.injective (h0.trans (map_zero T).symm))
  let θ : ℝ := (T 1).bridgelandPhase
  let Rneg := rotate (-θ)
  let T₀ : ℂ ≃ₗ[ℝ] ℂ := T.trans Rneg.linEquiv
  have hT0_one : T₀ 1 = (‖T 1‖ : ℂ) := by
    change (rotate (-θ)).linEquiv (T 1) = (‖T 1‖ : ℂ); rw [rotate_linEquiv_apply]
    have hp := Complex.norm_mul_exp_bridgelandPhase_mul_pi_mul_I (T 1)
    have hθ : ((θ * Real.pi : ℝ) : ℂ) * Complex.I = Real.pi * θ * Complex.I := by push_cast; ring
    have hexp_inv : Complex.exp (Real.pi * ((-θ : ℝ) : ℂ) * Complex.I) *
        Complex.exp (Real.pi * θ * Complex.I) = 1 := by
      rw [← Complex.exp_add, show Real.pi * ((-θ : ℝ) : ℂ) * Complex.I +
        Real.pi * θ * Complex.I = 0 by push_cast; ring, Complex.exp_zero]
    calc Complex.exp (Real.pi * ((-θ : ℝ) : ℂ) * Complex.I) * T 1
      _ = Complex.exp (Real.pi * ((-θ : ℝ) : ℂ) * Complex.I) *
          ((‖T 1‖ : ℂ) * Complex.exp (Real.pi * θ * Complex.I)) := by conv_lhs => rw [← hp, hθ]
      _ = (‖T 1‖ : ℂ) * (Complex.exp (Real.pi * ((-θ : ℝ) : ℂ) * Complex.I) *
          Complex.exp (Real.pi * θ * Complex.I)) := by ring
      _ = (‖T 1‖ : ℂ) := by rw [hexp_inv, mul_one]
  have hre1 : 0 < (T₀ 1).re := by rw [hT0_one, ofReal_re]; exact norm_pos_iff.mpr hT1_ne
  have him1 : (T₀ 1).im = 0 := by rw [hT0_one, ofReal_im]
  have hdet0 : 0 < realDet T₀.toLinearMap := by
    have hcomp : T₀.toLinearMap = Rneg.linEquiv.toLinearMap.comp T.toLinearMap := rfl
    rw [hcomp, realDet_comp]; exact mul_pos Rneg.realDet_pos hdet
  have himI : 0 < (T₀ Complex.I).im := by
    change 0 < (T₀ 1).re * (T₀ Complex.I).im - (T₀ 1).im * (T₀ Complex.I).re at hdet0
    rw [him1, zero_mul, sub_zero] at hdet0; exact pos_of_mul_pos_right hdet0 hre1.le
  refine ⟨rotate θ * ofUpperHalfPlanePreserving T₀ hre1 him1 himI, ?_⟩
  ext z; rw [mul_linEquiv_apply, ofUpperHalfPlanePreserving_linEquiv]
  change (rotate θ).linEquiv ((rotate (-θ)).linEquiv (T z)) = T z
  rw [rotate_linEquiv_apply, rotate_linEquiv_apply, ← mul_assoc, ← Complex.exp_add,
    show Real.pi * (θ : ℂ) * Complex.I + Real.pi * ((-θ : ℝ) : ℂ) * Complex.I = 0 by
      push_cast; ring, Complex.exp_zero, one_mul]

/-- Exactness at `UniversalCoverGL2Pos`: an element projects to `LinearEquiv.refl ℝ ℂ` if and only
if it is a central deck transformation `deck k` (`k : ℤ`). -/
theorem linEquiv_eq_refl_iff_exists_deck (g : UniversalCoverGL2Pos) :
    g.linEquiv = LinearEquiv.refl ℝ ℂ ↔ ∃ k : ℤ, g = deck k := by
  refine ⟨fun hlin ↦ ?_, ?_⟩
  · have hdiff : ∀ φ : ℝ, ∃ k : ℤ, (g.phaseMap φ - φ) / 2 = k := by
      intro φ
      obtain ⟨r, hr, hexp⟩ := g.exists_pos_linEquiv_exp φ
      rw [hlin, LinearEquiv.refl_apply] at hexp
      have hnorm : r = 1 := by
        have hn := congr_arg Norm.norm hexp
        have h1 : ‖Complex.exp (Real.pi * φ * Complex.I)‖ = 1 := by
          rw [show Real.pi * (φ : ℂ) * Complex.I = ((Real.pi * φ : ℝ) : ℂ) * Complex.I by
            push_cast; ring]; exact Complex.norm_exp_ofReal_mul_I (Real.pi * φ)
        have h2 : ‖(r : ℂ) * Complex.exp (Real.pi * g.phaseMap φ * Complex.I)‖ = r := by
          rw [norm_mul, Complex.norm_of_nonneg hr.le,
            show Real.pi * (g.phaseMap φ : ℂ) * Complex.I =
              ((Real.pi * g.phaseMap φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, mul_one]
        linarith
      rw [hnorm, Complex.ofReal_one, one_mul] at hexp
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp.symm
      refine ⟨n, ?_⟩
      have hsub : ((Real.pi * (g.phaseMap φ - φ - 2 * (n : ℝ)) : ℝ) : ℂ) * Complex.I = 0 := by
        calc ((Real.pi * (g.phaseMap φ - φ - 2 * (n : ℝ)) : ℝ) : ℂ) * Complex.I
          _ = Real.pi * g.phaseMap φ * Complex.I -
              (Real.pi * φ * Complex.I + n * (2 * Real.pi * Complex.I)) := by push_cast; ring
          _ = 0 := sub_eq_zero.mpr hn
      rcases mul_eq_zero.mp hsub with h0 | hI
      · rcases mul_eq_zero.mp (Complex.ofReal_eq_zero.mp h0) with hpi | hd
        · exact (Real.pi_ne_zero hpi).elim
        · linarith
      · exact (Complex.I_ne_zero hI).elim
    obtain ⟨k₀, hk₀⟩ := hdiff 0
    refine ⟨k₀, UniversalCoverGL2Pos.ext (by rw [hlin, deck_linEquiv]) (funext fun φ ↦ ?_)⟩
    have hconst : (g.phaseMap φ - φ) / 2 = (g.phaseMap 0 - 0) / 2 :=
      eq_of_continuous_forall_exists_int
        ((g.continuous_phaseMap.sub continuous_id).div_const 2) hdiff φ 0
    rw [deck_phaseMap_apply]; linarith [hk₀, hconst]
  · rintro ⟨k, rfl⟩; exact deck_linEquiv k

/-- Two lifts in `UniversalCoverGL2Pos` share the same `linEquiv` iff they differ by `deck k`. -/
theorem linEquiv_eq_iff_exists_deck (g₁ g₂ : UniversalCoverGL2Pos) :
    g₁.linEquiv = g₂.linEquiv ↔ ∃ k : ℤ, g₁ = g₂ * deck k := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨k, hk⟩ := (linEquiv_eq_refl_iff_exists_deck (g₂⁻¹ * g₁)).mp (by ext z; simp [h])
    exact ⟨k, eq_mul_of_inv_mul_eq hk⟩
  · rintro ⟨k, rfl⟩; ext z; simp

/-- Injectivity of `deck : ℤ → UniversalCoverGL2Pos`. -/
theorem injective_deck : Function.Injective deck := fun k₁ k₂ h ↦ by
  have h0 := congr_fun (congr_arg UniversalCoverGL2Pos.phaseMap h) 0
  simp only [deck_phaseMap_apply, zero_add] at h0
  exact_mod_cast (by linarith : (k₁ : ℝ) = k₂)

/-- Every deck transformation `deck k` commutes with every `g : UniversalCoverGL2Pos`. -/
theorem deck_mul_comm (k : ℤ) (g : UniversalCoverGL2Pos) : deck k * g = g * deck k := by
  ext x; · simp
  · simp only [mul_phaseMap_apply, deck_phaseMap_apply]
    have h := g.phaseMap_add_int x (2 * k); push_cast at h; exact h.symm

/-- Every deck transformation `deck k` belongs to `Subgroup.center UniversalCoverGL2Pos`. -/
theorem deck_mem_center (k : ℤ) : deck k ∈ Subgroup.center UniversalCoverGL2Pos :=
  Subgroup.mem_center_iff.mpr fun g ↦ (deck_mul_comm k g).symm

/-- `shear 0` is the identity element of `UniversalCoverGL2Pos`. -/
@[simp, grind =] theorem shear_zero : shear 0 = 1 := by
  obtain ⟨k, hk⟩ := (linEquiv_eq_iff_exists_deck (shear 0) 1).mp (by ext z; simp)
  rw [one_mul] at hk
  have h0 : (shear 0).phaseMap ((0 : ℤ) : ℝ) = (deck k).phaseMap ((0 : ℤ) : ℝ) := by rw [hk]
  rw [shear_phaseMap_int, deck_phaseMap_apply, Int.cast_zero, zero_add] at h0
  have hk0 : k = 0 := by exact_mod_cast (by linarith : (k : ℝ) = 0)
  rw [hk, hk0, deck_zero]

/-- One-parameter subgroup law `shear (s₁ + s₂) = shear s₁ * shear s₂` for B-field shears. -/
theorem shear_add (s₁ s₂ : ℝ) : shear (s₁ + s₂) = shear s₁ * shear s₂ := by
  obtain ⟨k, hk⟩ := (linEquiv_eq_iff_exists_deck (shear (s₁ + s₂)) (shear s₁ * shear s₂)).mp
    (by ext z; simp; ring)
  have h0 : (shear (s₁ + s₂)).phaseMap 0 = (shear s₁ * shear s₂ * deck k).phaseMap 0 := by rw [hk]
  have hlhs : (shear (s₁ + s₂)).phaseMap 0 = 0 := by simpa using shear_phaseMap_int (s₁ + s₂) 0
  have hrhs : (shear s₁ * shear s₂ * deck k).phaseMap 0 = 2 * (k : ℝ) := by
    rw [mul_assoc, mul_phaseMap_apply, mul_phaseMap_apply, deck_phaseMap_apply, zero_add,
      show 2 * (k : ℝ) = ((2 * k : ℤ) : ℝ) by push_cast; ring, shear_phaseMap_int,
      shear_phaseMap_int]
  have hk0 : k = 0 := by exact_mod_cast (by linarith [h0, hlhs, hrhs] : (k : ℝ) = 0)
  rw [hk, hk0, deck_zero, mul_one]

/-- Inverse law `(shear s)⁻¹ = shear (-s)` for B-field shears. -/
@[simp, grind =] theorem shear_inv (s : ℝ) : (shear s)⁻¹ = shear (-s) := by
  apply mul_left_cancel (a := shear s)
  rw [mul_inv_cancel, ← shear_add, add_neg_cancel, shear_zero]

/-- Non-commutativity witness in `UniversalCoverGL2Pos`: `shear 1` and `rotate (1 / 2)` do not
commute. -/
theorem shear_one_mul_rotate_half_ne :
    shear 1 * rotate (1 / 2) ≠ rotate (1 / 2) * shear 1 := fun h ↦ by
  have h1 := congr_arg (fun g ↦ (g.linEquiv 1).re) h
  simp only [mul_linEquiv_apply, rotate_linEquiv_apply, shear_linEquiv_apply,
    exp_pi_mul_half_mul_I] at h1
  norm_num at h1

/-- Nontrivial B-field phase shift witness: `(shear 1).phaseMap (1 / 2) ∈ Set.Ioo 0 (1 / 2)`. -/
theorem shear_one_phaseMap_half_mem_Ioo :
    (shear 1).phaseMap (1 / 2) ∈ Set.Ioo 0 (1 / 2) := by
  have hpos : 0 < (shear 1).phaseMap (1 / 2) := by
    have h0 : (shear 1).phaseMap 0 = 0 := by simpa using shear_phaseMap_int 1 0
    have hlt := (shear 1).strictMono_phaseMap (by norm_num : (0 : ℝ) < 1 / 2)
    rwa [h0] at hlt
  refine ⟨hpos, ?_⟩
  rw [shear, ofUpperHalfPlanePreserving_phaseMap_of_mem_Ioc _ _ _ _ ⟨by norm_num, by norm_num⟩,
    exp_pi_mul_half_mul_I, shearLinEquiv_apply,
    show (((Complex.I.re + 1 * Complex.I.im : ℝ) : ℂ) + (Complex.I.im : ℂ) * Complex.I) =
      1 + Complex.I by simp]
  have hlt := (Complex.bridgelandPhase_lt_iff (Or.inl (by simp) :
    (1 + Complex.I : ℂ).MemSemiClosedUpperHalfPlane)
    (Or.inl (by simp) : Complex.I.MemSemiClosedUpperHalfPlane)).mpr (by simp)
  have hphI : Complex.I.bridgelandPhase = 1 / 2 := by
    rw [Complex.bridgelandPhase_def, Complex.arg_I]; field_simp
  rwa [hphI] at hlt
end UniversalCoverGL2Pos
end Complex

namespace CategoryTheory.Triangulated
open Category Limits Preadditive Pretriangulated ZeroObject
universe w v u

/-! ### Left action of `Complex.UniversalCoverGL2Pos` on slicings and metric bounds -/

section SlicingAction
variable {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor D n).Additive] [Pretriangulated D]

/-- Reindex the phases of a Harder–Narasimhan tower along an order-isomorphism `f : ℝ ≃o ℝ`. -/
def HarderNarasimhanTower.mapOrderIso {slice : ℝ → ObjectProperty D} {E : D}
    (T : HarderNarasimhanTower slice E) (f : ℝ ≃o ℝ) :
    HarderNarasimhanTower (fun φ ↦ slice (f.symm φ)) E :=
  { length := T.length, obj := T.obj, grade := T.grade, phase := fun i ↦ f (T.phase i),
    isZero_zero := T.isZero_zero, isoLast := T.isoLast,
    phase_strictAnti := fun _ _ hij ↦ f.strictMono (T.phase_strictAnti hij),
    grade_mem := fun i ↦ by rw [f.symm_apply_apply]; exact T.grade_mem i,
    not_isZero_grade := T.not_isZero_grade, mor₁ := T.mor₁, mor₂ := T.mor₂, mor₃ := T.mor₃,
    distinguished := T.distinguished }

namespace Slicing
/-- Left action of `Complex.UniversalCoverGL2Pos` on `Slicing D` via
`(g • P).slice φ = P.slice (g⁻¹.phaseMap φ)`. -/
noncomputable instance instMulActionUniversalCoverGL2Pos :
    MulAction Complex.UniversalCoverGL2Pos (Slicing D) where
  smul g P :=
    { slice := fun φ ↦ P.slice (g⁻¹.phaseMap φ)
      slice_shift := fun n φ X ↦ by
        rw [g⁻¹.phaseMap_add_int φ n]; exact P.slice_shift n (g⁻¹.phaseMap φ) X
      hom_eq_zero := fun _ _ hφ _ _ hX hY f ↦ P.hom_eq_zero (g⁻¹.strictMono_phaseMap hφ) hX hY f
      exists_harderNarasimhan := fun E ↦
        ⟨(P.exists_harderNarasimhan E).some.mapOrderIso g.phaseOrderIso⟩ }
  one_smul P := by
    ext φ E
    change P.slice ((1 : Complex.UniversalCoverGL2Pos)⁻¹.phaseMap φ) E ↔ P.slice φ E
    simp
  mul_smul g₁ g₂ P := by
    ext φ E
    change P.slice ((g₁ * g₂)⁻¹.phaseMap φ) E ↔ P.slice (g₂⁻¹.phaseMap (g₁⁻¹.phaseMap φ)) E
    rw [mul_inv_rev, Complex.UniversalCoverGL2Pos.mul_phaseMap_apply]

/-- Slice reindexing formula `(g • P).slice φ = P.slice (g⁻¹.phaseMap φ)`. -/
@[simp, grind =] theorem smul_slice (g : Complex.UniversalCoverGL2Pos) (P : Slicing D) (φ : ℝ) :
    (g • P).slice φ = P.slice (g⁻¹.phaseMap φ) := rfl

/-- Equivariance of maximal Harder–Narasimhan phases: `(g • P).topPhase E hE = g.phaseMap (...)`. -/
@[simp, grind =] theorem smul_topPhase (g : Complex.UniversalCoverGL2Pos) (P : Slicing D)
    (E : D) (hE : ¬ IsZero E) :
    (g • P).topPhase E hE = g.phaseMap (P.topPhase E hE) := by
  let T := (P.exists_harderNarasimhan E).some
  rw [(g • P).topPhase_eq_tower_phase hE (T.mapOrderIso g.phaseOrderIso),
    P.topPhase_eq_tower_phase hE T]; rfl

/-- Equivariance of minimal Harder–Narasimhan phases: `(g • P).botPhase E hE = g.phaseMap (...)`. -/
@[simp, grind =] theorem smul_botPhase (g : Complex.UniversalCoverGL2Pos) (P : Slicing D)
    (E : D) (hE : ¬ IsZero E) :
    (g • P).botPhase E hE = g.phaseMap (P.botPhase E hE) := by
  let T := (P.exists_harderNarasimhan E).some
  rw [(g • P).botPhase_eq_tower_phase hE (T.mapOrderIso g.phaseOrderIso),
    P.botPhase_eq_tower_phase hE T]; rfl

/-- Uniform displacement bound: if `|g.phaseMap φ - φ| ≤ δ` for all `φ`, then
`(g • P).edist P ≤ ENNReal.ofReal δ`. -/
theorem edist_smul_self_le (g : Complex.UniversalCoverGL2Pos) (P : Slicing D) {δ : ℝ}
    (hδ : ∀ φ : ℝ, |g.phaseMap φ - φ| ≤ δ) :
    (g • P).edist P ≤ ENNReal.ofReal δ := by
  rw [Slicing.edist_def]; refine iSup₂_le fun E hE ↦ ?_
  rw [smul_topPhase, smul_botPhase]; exact ENNReal.ofReal_le_ofReal (max_le (hδ _) (hδ _))

/-- Scaled rotations act on slicings as `Slicing.translate θ`. -/
@[simp, grind =] theorem scaledRotate_smul (θ : ℝ) {c : ℝ} (hc : 0 < c) (P : Slicing D) :
    Complex.UniversalCoverGL2Pos.scaledRotate θ c hc • P = P.translate θ := by
  ext φ E; simp [sub_eq_add_neg]

/-- Pure rotations act on slicings as `Slicing.translate θ`. -/
@[simp, grind =] theorem rotate_smul (θ : ℝ) (P : Slicing D) :
    Complex.UniversalCoverGL2Pos.rotate θ • P = P.translate θ :=
  scaledRotate_smul θ zero_lt_one P

/-- Deck transformations act on slicings as `Slicing.translate (2 * k)`. -/
@[simp, grind =] theorem deck_smul (k : ℤ) (P : Slicing D) :
    Complex.UniversalCoverGL2Pos.deck k • P = P.translate (2 * k) :=
  rotate_smul (2 * k) P

/-- Phase translation acts isometrically with respect to `Slicing.edist`. -/
@[simp, grind =] theorem edist_translate (θ : ℝ) (P Q : Slicing D) :
    (P.translate θ).edist (Q.translate θ) = P.edist Q := by
  simp only [Slicing.edist_def, topPhase_translate, botPhase_translate, add_sub_add_right_eq_sub]

/-- Scaled rotations act isometrically with respect to `Slicing.edist`. -/
theorem edist_scaledRotate_smul (θ : ℝ) {c : ℝ} (hc : 0 < c) (P Q : Slicing D) :
    (Complex.UniversalCoverGL2Pos.scaledRotate θ c hc • P).edist
      (Complex.UniversalCoverGL2Pos.scaledRotate θ c hc • Q) = P.edist Q := by simp

/-- Pure rotations act isometrically with respect to `Slicing.edist`. -/
theorem edist_rotate_smul (θ : ℝ) (P Q : Slicing D) :
    (Complex.UniversalCoverGL2Pos.rotate θ • P).edist
      (Complex.UniversalCoverGL2Pos.rotate θ • Q) = P.edist Q := by simp
end Slicing
end SlicingAction

/-! ### Action on `BridgelandPreStability D` and invariance of `HasSupportProperty` -/

section PreStabilityAction
variable {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor D n).Additive] [Pretriangulated D]
  [EssentiallySmall.{w} D]

namespace BridgelandPreStability
/-- Left action of `Complex.UniversalCoverGL2Pos` on `BridgelandPreStability D` via
`g • (Z, P) = (g.linEquiv ∘ Z, g • P)`. -/
noncomputable instance instMulActionUniversalCoverGL2Pos :
    MulAction Complex.UniversalCoverGL2Pos (BridgelandPreStability D) where
  smul g σ :=
    { charge := g.linEquiv.toLinearMap.toAddMonoidHom.comp σ.charge
      slicing := g • σ.slicing
      exists_pos_charge_eq := fun φ E hslice hE ↦ by
        rw [Slicing.smul_slice] at hslice
        obtain ⟨m, hm, hZ⟩ := σ.exists_pos_charge_eq (g⁻¹.phaseMap φ) hslice hE
        obtain ⟨r, hr, hray⟩ := g.exists_pos_linEquiv_exp (g⁻¹.phaseMap φ)
        rw [g.phaseMap_inv_phaseMap] at hray
        refine ⟨m * r, mul_pos hm hr, ?_⟩
        change g.linEquiv (σ.charge (TauCeti.TriangulatedK0.of E)) = _
        have hm_smul : (m : ℂ) * Complex.exp (Real.pi * (g⁻¹.phaseMap φ : ℂ) * Complex.I) =
            m • Complex.exp (Real.pi * (g⁻¹.phaseMap φ : ℂ) * Complex.I) := by
          rw [Complex.real_smul]
        rw [hZ, hm_smul, map_smul, Complex.real_smul, hray, Complex.ofReal_mul]; ring }
  one_smul σ := BridgelandPreStability.ext (AddMonoidHom.ext fun _ ↦ rfl) (one_smul _ σ.slicing)
  mul_smul g₁ g₂ σ :=
    BridgelandPreStability.ext (AddMonoidHom.ext fun _ ↦ rfl) (mul_smul g₁ g₂ σ.slicing)

/-- Central charge evaluation `(g • σ).charge x = g.linEquiv (σ.charge x)`. -/
@[simp, grind =] theorem smul_charge_apply (g : Complex.UniversalCoverGL2Pos)
    (σ : BridgelandPreStability D) (x : TauCeti.TriangulatedK0 D) :
    (g • σ).charge x = g.linEquiv (σ.charge x) := rfl

/-- Slicing component of the left action: `(g • σ).slicing = g • σ.slicing`. -/
@[simp, grind =] theorem smul_slicing (g : Complex.UniversalCoverGL2Pos)
    (σ : BridgelandPreStability D) :
    (g • σ).slicing = g • σ.slicing := rfl

/-- Bridgeland's right action `σ.actRight g = g⁻¹ • σ = (g.linEquiv.symm ∘ Z, P ∘ g.phaseMap)`. -/
noncomputable def actRight (σ : BridgelandPreStability D) (g : Complex.UniversalCoverGL2Pos) :
    BridgelandPreStability D := g⁻¹ • σ

/-- Definitional expansion of Bridgeland's right action `σ.actRight g = g⁻¹ • σ`. -/
theorem actRight_def (σ : BridgelandPreStability D) (g : Complex.UniversalCoverGL2Pos) :
    σ.actRight g = g⁻¹ • σ := rfl

/-- Central charge evaluation `(σ.actRight g).charge x = g.linEquiv.symm (σ.charge x)`. -/
@[simp, grind =] theorem actRight_charge_apply (σ : BridgelandPreStability D)
    (g : Complex.UniversalCoverGL2Pos) (x : TauCeti.TriangulatedK0 D) :
    (σ.actRight g).charge x = g.linEquiv.symm (σ.charge x) := rfl

/-- Slice reindexing `(σ.actRight g).slicing.slice φ = σ.slicing.slice (g.phaseMap φ)`. -/
@[simp, grind =] theorem actRight_slicing_slice (σ : BridgelandPreStability D)
    (g : Complex.UniversalCoverGL2Pos) (φ : ℝ) :
    (σ.actRight g).slicing.slice φ = σ.slicing.slice (g.phaseMap φ) := by simp [actRight]

/-- Identity law `σ.actRight 1 = σ` for Bridgeland's right action. -/
@[simp, grind =] theorem actRight_one (σ : BridgelandPreStability D) : σ.actRight 1 = σ := by
  simp [actRight]

/-- Right-action associativity `(σ.actRight g₁).actRight g₂ = σ.actRight (g₁ * g₂)`. -/
@[simp, grind =] theorem actRight_actRight (σ : BridgelandPreStability D)
    (g₁ g₂ : Complex.UniversalCoverGL2Pos) :
    (σ.actRight g₁).actRight g₂ = σ.actRight (g₁ * g₂) := by
  rw [actRight, actRight, actRight, mul_inv_rev, mul_smul]

/-- Integer scaled rotations `scaledRotate n c hc` recover `BridgelandPreStability.shiftScale`. -/
theorem scaledRotate_int_smul (n : ℤ) {c : ℝ} (hc : 0 < c) (σ : BridgelandPreStability D) :
    Complex.UniversalCoverGL2Pos.scaledRotate n c hc • σ = σ.shiftScale n c hc := by
  refine BridgelandPreStability.ext (AddMonoidHom.ext fun x ↦ ?_) (by simp)
  rw [smul_charge_apply, Complex.UniversalCoverGL2Pos.scaledRotate_linEquiv_apply,
    shiftScale_charge_apply,
    show (Real.pi * ((n : ℝ) : ℂ) * Complex.I : ℂ) = n * (Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_intCast_mul, Complex.exp_pi_mul_I]

/-- Forward transport of `HasSupportProperty` along `g : Complex.UniversalCoverGL2Pos`. -/
theorem HasSupportProperty.smul {σ : BridgelandPreStability D} {V : Type*}
    [SeminormedAddCommGroup V] {v : TauCeti.TriangulatedK0 D →+ V}
    (hsupp : σ.HasSupportProperty v) (g : Complex.UniversalCoverGL2Pos) :
    (g • σ).HasSupportProperty v := by
  obtain ⟨C, hC, hbound⟩ := hasSupportProperty_iff.mp hsupp
  rw [hasSupportProperty_iff]
  let L : ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap g.linEquiv.symm.toLinearMap
  let B : ℝ := max ‖L‖ 1
  refine ⟨C * B, mul_pos hC (lt_of_lt_of_le zero_lt_one (le_max_right _ _)), fun φ E hslice hE ↦ ?_⟩
  rw [smul_slicing, Slicing.smul_slice] at hslice
  have hnorm : ‖σ.charge (TauCeti.TriangulatedK0.of E)‖ ≤
      B * ‖(g • σ).charge (TauCeti.TriangulatedK0.of E)‖ := by
    let z := σ.charge (TauCeti.TriangulatedK0.of E)
    calc ‖z‖ = ‖L (g.linEquiv z)‖ := by simp [L]
      _ ≤ ‖L‖ * ‖g.linEquiv z‖ := L.le_opNorm (g.linEquiv z)
      _ ≤ B * ‖(g • σ).charge (TauCeti.TriangulatedK0.of E)‖ :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  calc ‖v (TauCeti.TriangulatedK0.of E)‖
    _ ≤ C * ‖σ.charge (TauCeti.TriangulatedK0.of E)‖ := hbound (g⁻¹.phaseMap φ) hslice hE
    _ ≤ C * (B * ‖(g • σ).charge (TauCeti.TriangulatedK0.of E)‖) :=
      mul_le_mul_of_nonneg_left hnorm hC.le
    _ = C * B * ‖(g • σ).charge (TauCeti.TriangulatedK0.of E)‖ := (mul_assoc _ _ _).symm

/-- Exact invariance of `HasSupportProperty` under the left action of `UniversalCoverGL2Pos`. -/
theorem hasSupportProperty_smul_iff (g : Complex.UniversalCoverGL2Pos)
    (σ : BridgelandPreStability D) {V : Type*} [SeminormedAddCommGroup V]
    (v : TauCeti.TriangulatedK0 D →+ V) :
    (g • σ).HasSupportProperty v ↔ σ.HasSupportProperty v :=
  ⟨fun h ↦ by simpa using h.smul g⁻¹, fun h ↦ h.smul g⟩

/-- Exact invariance of `HasSupportProperty` under Bridgeland's right action `actRight`. -/
theorem hasSupportProperty_actRight_iff (σ : BridgelandPreStability D)
    (g : Complex.UniversalCoverGL2Pos) {V : Type*} [SeminormedAddCommGroup V]
    (v : TauCeti.TriangulatedK0 D →+ V) :
    (σ.actRight g).HasSupportProperty v ↔ σ.HasSupportProperty v :=
  hasSupportProperty_smul_iff g⁻¹ σ v
end BridgelandPreStability
end PreStabilityAction

/-! ### Deck separation witness on `DerivedCategory.Bounded (FGModuleCat.{0} ℚ)` -/

section ConcreteDeckWitness
attribute [local instance] HasDerivedCategory.standard
/-- Canonical `EssentiallySmall` instance on `DerivedCategory.Bounded (FGModuleCat.{0} ℚ)`. -/
local instance instEssentiallySmallBoundedDerivedRatGL2 :
    EssentiallySmall.{1} (DerivedCategory.Bounded (FGModuleCat.{0} ℚ)) :=
  essentiallySmallSelf.{0} _

/-- The central deck generator `deck 1` fixes the central charge of
`boundedDerivedRatPreStability`. -/
theorem deck_one_smul_boundedDerivedRatPreStability_charge :
    (Complex.UniversalCoverGL2Pos.deck 1 • boundedDerivedRatPreStability).charge =
      boundedDerivedRatPreStability.charge := by
  ext x; simp

/-- The central deck generator `deck 1` translates the slicing of `boundedDerivedRatPreStability`
to exact metric distance `2`. -/
theorem edist_deck_one_smul_boundedDerivedRatPreStability :
    ((Complex.UniversalCoverGL2Pos.deck 1 • boundedDerivedRatPreStability).slicing).edist
      boundedDerivedRatPreStability.slicing = 2 := by
  have hnz := hasSupportProperty_boundedDerivedRatPreStability.1
  rw [BridgelandPreStability.smul_slicing, Slicing.deck_smul,
    boundedDerivedRatPreStability.slicing.edist_translate_self (2 * (1 : ℤ))
      ⟨boundedDerivedRatLineObj, hnz⟩]
  norm_num
end ConcreteDeckWitness
end CategoryTheory.Triangulated
