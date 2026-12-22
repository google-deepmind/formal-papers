/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SymmetricFock.Squeezing
public import TauCeti.Analysis.Semigroups.Group.Stone.Unbounded
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Operator
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# One-Mode Bosonic Squeezing Unitary, Strongly Continuous Group, and Stone Generator

Constructs the one-mode bosonic squeezing unitary `SymmetricFock.squeezeOp` on `SymFock ℂ` from
`SymmetricFock.phaseOp` and `SymmetricFock.fockDilate`, establishes its Bogoliubov identities for
`annihilOp (1 : ℂ)` and `createOp (1 : ℂ)`, strong continuity and differentiability of
`fockDilate` and `squeezeOp`, the strongly continuous unitary group `SymmetricFock.squeezeGroup`,
and its complex and Stone generators on `(numberOp (H := ℂ)).domain`.

## Main declarations

* `SymmetricFock.squeezePolarOp`, `SymmetricFock.squeezePolarOp_symm_annihilOp_squeezePolarOp`,
  `SymmetricFock.squeezePolarOp_symm_createOp_squeezePolarOp`, `SymmetricFock.squeezePolarGroup`,
  `SymmetricFock.squeezePolarOp_eq_of_mul_exp_eq`
* `SymmetricFock.hasDerivAt_fockDilate_fockNumberVec`, `SymmetricFock.continuous_fockDilate`,
  `SymmetricFock.hasDerivAt_fockDilate_zero`
* `SymmetricFock.squeezeOp`, `SymmetricFock.squeezeOp_polar`, `SymmetricFock.squeezeOp_symm`,
  `SymmetricFock.squeezeOp_smul_add`, `SymmetricFock.squeezeGroup`,
  `SymmetricFock.hasDerivAt_squeezeOp_line`, `SymmetricFock.squeezeGroup_complexGenerator_apply`,
  `SymmetricFock.squeezeGroup_stoneGenerator_apply`
* `SymmetricFock.squeezeOp_symm_annihilOp_squeezeOp_polar`,
  `SymmetricFock.squeezeOp_symm_createOp_squeezeOp_polar`

## References

* Nick Laskin, *Stretched Coherent States*, arXiv:2302.07563 (2023) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Submodule TauCeti
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap NNReal Topology

namespace SymmetricFock

open PaperLib.SymmetricFock

/-! ### 1. Polar Squeezing Unitary and Bogoliubov Transformations -/

/-- Polar squeezing unitary $P(\varphi / 2) D(r) P(-\varphi / 2)$ on `SymFock ℂ`. -/
def squeezePolarOp (r φ : ℝ) : SymFock ℂ ≃ₗᵢ[ℂ] SymFock ℂ :=
  (phaseOp (-φ / 2)).trans ((fockDilate r).trans (phaseOp (φ / 2)))

/-- Unfolding lemma for `squeezePolarOp`. -/
theorem squeezePolarOp_def (r φ : ℝ) :
    squeezePolarOp r φ = (phaseOp (-φ / 2)).trans ((fockDilate r).trans (phaseOp (φ / 2))) := by
  rfl

private theorem squeezePolarOp_apply (r φ : ℝ) (Ψ : SymFock ℂ) :
    squeezePolarOp r φ Ψ = phaseOp (φ / 2) (fockDilate r (phaseOp (-φ / 2) Ψ)) := by
  rw [squeezePolarOp_def]; rfl

private theorem squeezePolarOp_symm_apply (r φ : ℝ) (X : SymFock ℂ) :
    (squeezePolarOp r φ).symm X =
      (phaseOp (-φ / 2)).symm ((fockDilate r).symm ((phaseOp (φ / 2)).symm X)) := by
  rw [squeezePolarOp_def, LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.symm_trans]; rfl

/-- Polar squeezing at parameter `0` is the identity unitary. -/
@[simp] theorem squeezePolarOp_zero (φ : ℝ) :
    squeezePolarOp 0 φ = LinearIsometryEquiv.refl ℂ (SymFock ℂ) := by
  refine LinearIsometryEquiv.ext fun Ψ ↦ ?_
  rw [squeezePolarOp_apply, fockDilate_zero, LinearIsometryEquiv.coe_refl, id_eq]
  change ((phaseOp (-φ / 2)).trans (phaseOp (φ / 2))) Ψ = Ψ
  rw [phaseOp_trans, neg_div, neg_add_cancel, phaseOp_zero]; rfl

/-- Adjoint/inverse of `squeezePolarOp r φ` is `squeezePolarOp (-r) φ`. -/
@[simp] theorem squeezePolarOp_symm (r φ : ℝ) :
    (squeezePolarOp r φ).symm = squeezePolarOp (-r) φ := by
  refine LinearIsometryEquiv.ext fun Ψ ↦ ?_
  rw [squeezePolarOp_symm_apply, phaseOp_symm, fockDilate_symm, phaseOp_symm,
    squeezePolarOp_apply, show -(φ / 2) = -φ / 2 by ring, show -(-φ / 2) = φ / 2 by ring]

/-- Composition law `squeezePolarOp r₁ φ (squeezePolarOp r₂ φ Ψ) = squeezePolarOp (r₁ + r₂) φ Ψ`.
-/
theorem squeezePolarOp_comp (r₁ r₂ φ : ℝ) (Ψ : SymFock ℂ) :
    squeezePolarOp r₁ φ (squeezePolarOp r₂ φ Ψ) = squeezePolarOp (r₁ + r₂) φ Ψ := by
  rw [squeezePolarOp_apply, squeezePolarOp_apply, squeezePolarOp_apply]
  change phaseOp (φ / 2) (fockDilate r₁ (((phaseOp (φ / 2)).trans (phaseOp (-φ / 2)))
    (fockDilate r₂ (phaseOp (-φ / 2) Ψ)))) = _
  rw [phaseOp_trans, show φ / 2 + -φ / 2 = 0 by ring, phaseOp_zero, LinearIsometryEquiv.coe_refl,
    id_eq, fockDilate_comp]

/-- Polar squeezing preserves `(numberOpSqrt (H := ℂ)).domain`. -/
theorem squeezePolarOp_mem_numberOpSqrt_domain (r φ : ℝ) {Ψ : SymFock ℂ}
    (hΨ : Ψ ∈ (numberOpSqrt (H := ℂ)).domain) :
    squeezePolarOp r φ Ψ ∈ (numberOpSqrt (H := ℂ)).domain := by
  rw [squeezePolarOp_apply]; exact phaseOp_mem_numberOpSqrt_domain _
    (fockDilate_mem_numberOpSqrt_domain r (phaseOp_mem_numberOpSqrt_domain _ hΨ))

/-- Polar squeezing preserves `(numberOp (H := ℂ)).domain`. -/
theorem squeezePolarOp_mem_numberOp_domain (r φ : ℝ) {Ψ : SymFock ℂ}
    (hΨ : Ψ ∈ (numberOp (H := ℂ)).domain) :
    squeezePolarOp r φ Ψ ∈ (numberOp (H := ℂ)).domain := by
  rw [squeezePolarOp_apply]; exact phaseOp_mem_numberOp_domain _
    (fockDilate_mem_numberOp_domain r (phaseOp_mem_numberOp_domain _ hΨ))

private theorem annihilOp_congr {X Y : SymFock ℂ}
    (hX : X ∈ (numberOpSqrt (H := ℂ)).domain) (hY : Y ∈ (numberOpSqrt (H := ℂ)).domain)
    (h : X = Y) : annihilOp (1 : ℂ) ⟨X, hX⟩ = annihilOp (1 : ℂ) ⟨Y, hY⟩ := by subst h; rfl

private theorem createOp_congr {X Y : SymFock ℂ}
    (hX : X ∈ (numberOpSqrt (H := ℂ)).domain) (hY : Y ∈ (numberOpSqrt (H := ℂ)).domain)
    (h : X = Y) : createOp (1 : ℂ) ⟨X, hX⟩ = createOp (1 : ℂ) ⟨Y, hY⟩ := by subst h; rfl

/-- Bogoliubov identity for annihilation under polar squeezing:
`S(r, φ)⁻¹ a S(r, φ) = cosh r · a - sinh r · e^{iφ} · a†`. -/
theorem squeezePolarOp_symm_annihilOp_squeezePolarOp (r φ : ℝ)
    (Ψ : (numberOpSqrt (H := ℂ)).domain) :
    (squeezePolarOp r φ).symm (annihilOp (1 : ℂ)
      ⟨squeezePolarOp r φ Ψ, squeezePolarOp_mem_numberOpSqrt_domain r φ Ψ.property⟩) =
      (Real.cosh r : ℂ) • annihilOp (1 : ℂ) Ψ -
        ((Real.sinh r : ℂ) * Complex.exp (Complex.I * φ)) • createOp (1 : ℂ) Ψ := by
  let Ψ₁ : (numberOpSqrt (H := ℂ)).domain :=
    ⟨phaseOp (-φ / 2) Ψ, phaseOp_mem_numberOpSqrt_domain _ Ψ.property⟩
  let Ψ₂ : (numberOpSqrt (H := ℂ)).domain :=
    ⟨fockDilate r Ψ₁, fockDilate_mem_numberOpSqrt_domain r Ψ₁.property⟩
  have h1 := annihilOp_congr (squeezePolarOp_mem_numberOpSqrt_domain r φ Ψ.property)
    (phaseOp_mem_numberOpSqrt_domain _ Ψ₂.property) (squeezePolarOp_apply r φ Ψ)
  have hfd : (fockDilate r).symm (annihilOp (1 : ℂ) Ψ₂) = _ :=
    fockDilate_symm_annihilOp_fockDilate r Ψ₁
  have hp1 : (phaseOp (-φ / 2)).symm (annihilOp (1 : ℂ) Ψ₁) = _ :=
    phaseOp_symm_annihilOp_phaseOp (-φ / 2) Ψ
  have hp2 : (phaseOp (-φ / 2)).symm (createOp (1 : ℂ) Ψ₁) = _ :=
    phaseOp_symm_createOp_phaseOp (-φ / 2) Ψ
  rw [squeezePolarOp_symm_apply, h1, phaseOp_symm_annihilOp_phaseOp (φ / 2) Ψ₂, map_smul, hfd,
    map_smul, map_sub, map_smul, map_smul, hp1, hp2, smul_sub, smul_smul, smul_smul, smul_smul,
    smul_smul]
  refine congrArg₂ (· - ·) (congrArg (· • annihilOp (1 : ℂ) Ψ) ?_)
    (congrArg (· • createOp (1 : ℂ) Ψ) ?_)
  · rw [mul_right_comm, ← Complex.exp_add, show Complex.I * ((φ / 2 : ℝ) : ℂ) +
      Complex.I * ((-φ / 2 : ℝ) : ℂ) = 0 by push_cast; ring, Complex.exp_zero, one_mul]
  · rw [mul_right_comm, ← Complex.exp_add, mul_comm (Real.sinh r : ℂ)]; congr 2; push_cast; ring

/-- Bogoliubov identity for creation under polar squeezing:
`S(r, φ)⁻¹ a† S(r, φ) = cosh r · a† - sinh r · e^{-iφ} · a`. -/
theorem squeezePolarOp_symm_createOp_squeezePolarOp (r φ : ℝ)
    (Ψ : (numberOpSqrt (H := ℂ)).domain) :
    (squeezePolarOp r φ).symm (createOp (1 : ℂ)
      ⟨squeezePolarOp r φ Ψ, squeezePolarOp_mem_numberOpSqrt_domain r φ Ψ.property⟩) =
      (Real.cosh r : ℂ) • createOp (1 : ℂ) Ψ -
        ((Real.sinh r : ℂ) * Complex.exp (-Complex.I * φ)) • annihilOp (1 : ℂ) Ψ := by
  let Ψ₁ : (numberOpSqrt (H := ℂ)).domain :=
    ⟨phaseOp (-φ / 2) Ψ, phaseOp_mem_numberOpSqrt_domain _ Ψ.property⟩
  let Ψ₂ : (numberOpSqrt (H := ℂ)).domain :=
    ⟨fockDilate r Ψ₁, fockDilate_mem_numberOpSqrt_domain r Ψ₁.property⟩
  have h1 := createOp_congr (squeezePolarOp_mem_numberOpSqrt_domain r φ Ψ.property)
    (phaseOp_mem_numberOpSqrt_domain _ Ψ₂.property) (squeezePolarOp_apply r φ Ψ)
  have hfd : (fockDilate r).symm (createOp (1 : ℂ) Ψ₂) = _ :=
    fockDilate_symm_createOp_fockDilate r Ψ₁
  have hp1 : (phaseOp (-φ / 2)).symm (createOp (1 : ℂ) Ψ₁) = _ :=
    phaseOp_symm_createOp_phaseOp (-φ / 2) Ψ
  have hp2 : (phaseOp (-φ / 2)).symm (annihilOp (1 : ℂ) Ψ₁) = _ :=
    phaseOp_symm_annihilOp_phaseOp (-φ / 2) Ψ
  rw [squeezePolarOp_symm_apply, h1, phaseOp_symm_createOp_phaseOp (φ / 2) Ψ₂, map_smul, hfd,
    map_smul, map_sub, map_smul, map_smul, hp1, hp2, smul_sub, smul_smul, smul_smul, smul_smul,
    smul_smul]
  refine congrArg₂ (· - ·) (congrArg (· • createOp (1 : ℂ) Ψ) ?_)
    (congrArg (· • annihilOp (1 : ℂ) Ψ) ?_)
  · rw [mul_right_comm, ← Complex.exp_add, show -Complex.I * ((φ / 2 : ℝ) : ℂ) +
      -Complex.I * ((-φ / 2 : ℝ) : ℂ) = 0 by push_cast; ring, Complex.exp_zero, one_mul]
  · rw [mul_right_comm, ← Complex.exp_add, mul_comm (Real.sinh r : ℂ)]; congr 2; push_cast; ring

/-! ### 2. Strong Continuity and Generator of Position Dilation -/

private def annihilToNumSqrt :
    (numberOp (H := ℂ)).domain →ₗ[ℂ] (numberOpSqrt (H := ℂ)).domain where
  toFun Ψ := ⟨annihilOp (1 : ℂ) ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain Ψ.property⟩,
    annihilOp_mem_numberOpSqrt_domain (1 : ℂ) Ψ.property⟩
  map_add' _ _ := Subtype.ext ((annihilOpLinear (1 : ℂ)).map_add ⟨_, _⟩ ⟨_, _⟩)
  map_smul' c _ := Subtype.ext ((annihilOpLinear (1 : ℂ)).map_smul c ⟨_, _⟩)

private def createToNumSqrt :
    (numberOp (H := ℂ)).domain →ₗ[ℂ] (numberOpSqrt (H := ℂ)).domain where
  toFun Ψ := ⟨createOp (1 : ℂ) ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain Ψ.property⟩,
    createOp_mem_numberOpSqrt_domain (1 : ℂ) Ψ.property⟩
  map_add' _ _ := Subtype.ext ((createOpLinear (1 : ℂ)).map_add ⟨_, _⟩ ⟨_, _⟩)
  map_smul' c _ := Subtype.ext ((createOpLinear (1 : ℂ)).map_smul c ⟨_, _⟩)

private def annihilSqLinear : (numberOp (H := ℂ)).domain →ₗ[ℂ] SymFock ℂ :=
  (annihilOpLinear (1 : ℂ)).comp annihilToNumSqrt

private def createSqLinear : (numberOp (H := ℂ)).domain →ₗ[ℂ] SymFock ℂ :=
  (createOpLinear (1 : ℂ)).comp createToNumSqrt

private def dilateGen : (numberOp (H := ℂ)).domain →ₗ[ℂ] SymFock ℂ :=
  (1 / 2 : ℂ) • (annihilSqLinear - createSqLinear)

private def schwartzToL2 (f : SchwartzMap ℝ ℝ) : Lp ℂ 2 (volume : Measure ℝ) :=
  ((f.memLp 2 (by norm_num) volume).ofReal (K := ℂ)).toLp _

private theorem schwartzToL2_apply_ae (f : SchwartzMap ℝ ℝ) :
    ⇑(schwartzToL2 f) =ᵐ[volume] fun x : ℝ ↦ (f x : ℂ) :=
  MemLp.coeFn_toLp ((f.memLp 2 (by norm_num) volume).ofReal (K := ℂ))

private def schwartzToFock (f : SchwartzMap ℝ ℝ) : SymFock ℂ :=
  hermiteFockEquiv.symm (schwartzToL2 f)

private theorem schwartzToFock_sub (f g : SchwartzMap ℝ ℝ) :
    schwartzToFock (f - g) = schwartzToFock f - schwartzToFock g := by
  rw [schwartzToFock, schwartzToFock, schwartzToFock, ← map_sub]; congr 1; refine Lp.ext ?_
  filter_upwards [schwartzToL2_apply_ae (f - g), schwartzToL2_apply_ae f,
    schwartzToL2_apply_ae g, Lp.coeFn_sub (schwartzToL2 f) (schwartzToL2 g)] with x h1 h2 h3 h4
  rw [h1, h4, Pi.sub_apply, h2, h3, sub_apply, Complex.ofReal_sub]

private theorem schwartzToFock_smul (c : ℝ) (f : SchwartzMap ℝ ℝ) :
    schwartzToFock (c • f) = (c : ℂ) • schwartzToFock f := by
  rw [schwartzToFock, schwartzToFock, ← map_smul]; congr 1; refine Lp.ext ?_
  filter_upwards [schwartzToL2_apply_ae (c • f), schwartzToL2_apply_ae f,
    Lp.coeFn_smul (c : ℂ) (schwartzToL2 f)] with x h1 h2 h3
  rw [h1, h3, Pi.smul_apply, h2, smul_apply, smul_eq_mul, smul_eq_mul, Complex.ofReal_mul]

private theorem schwartzToFock_hermiteSchwartzMap (n : ℕ) :
    schwartzToFock (TauCeti.hermiteSchwartzMap n) = fockNumberVec n := by
  rw [schwartzToFock, ← hermiteFockEquiv_symm_hermiteFunctionLp]; congr 1; refine Lp.ext ?_
  filter_upwards [schwartzToL2_apply_ae (TauCeti.hermiteSchwartzMap n),
    TauCeti.coeFn_hermiteFunctionLp (𝕜 := ℂ) n] with x h1 h2
  rw [h1, h2, TauCeti.hermiteSchwartzMap_apply, Complex.coe_algebraMap]

private def dilateCLE (r : ℝ) : ℝ ≃L[ℝ] ℝ where
  toFun x := Real.exp r * x; map_add' _ _ := mul_add _ _ _; invFun x := Real.exp (-r) * x
  map_smul' c x := by simp only [RingHom.id_apply, smul_eq_mul]; ring
  left_inv x := by dsimp; rw [← mul_assoc, ← Real.exp_add]; simp
  right_inv x := by dsimp; rw [← mul_assoc, ← Real.exp_add]; simp
  continuous_toFun := continuous_const_mul _; continuous_invFun := continuous_const_mul _

private def dilateSchwartz (r : ℝ) : SchwartzMap ℝ ℝ →L[ℝ] SchwartzMap ℝ ℝ :=
  Real.exp (r / 2) • SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (dilateCLE r)

private theorem dilateSchwartz_apply (r : ℝ) (f : SchwartzMap ℝ ℝ) (x : ℝ) :
    dilateSchwartz r f x = Real.exp (r / 2) * f (Real.exp r * x) := by
  rw [dilateSchwartz, smul_apply, smul_apply, smul_eq_mul,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply]; rfl

private theorem schwartzToFock_dilateSchwartz (r : ℝ) (f : SchwartzMap ℝ ℝ) :
    schwartzToFock (dilateSchwartz r f) = fockDilate r (schwartzToFock f) := by
  have hl2 : schwartzToL2 (dilateSchwartz r f) = l2Dilate r (schwartzToL2 f) := by
    refine Lp.ext ?_
    have hq : QuasiMeasurePreserving (fun x : ℝ ↦ Real.exp r * x) volume volume := by
      simpa only [smul_eq_mul] using
        Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (Real.exp_ne_zero r)
    filter_upwards [schwartzToL2_apply_ae (dilateSchwartz r f),
      l2Dilate_apply_ae r (schwartzToL2 f), hq.ae_eq_comp (schwartzToL2_apply_ae f)]
      with x h1 h2 h3
    simp only [Function.comp_apply] at h3
    rw [h1, h2, h3, dilateSchwartz_apply, Complex.ofReal_mul]
  rw [schwartzToFock, hl2, fockDilate_def]; simp [schwartzToFock]

private def dilateDerivSchwartz (f : SchwartzMap ℝ ℝ) : SchwartzMap ℝ ℝ :=
  (1 / 2 : ℝ) • f + SchwartzMap.smulLeftCLM ℝ (fun x : ℝ ↦ x) (SchwartzMap.derivCLM ℝ ℝ f)

private theorem hasDerivAt_dilateSchwartz (f : SchwartzMap ℝ ℝ) (x s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ dilateSchwartz u f x)
      (dilateSchwartz s (dilateDerivSchwartz f) x) s := by
  have he1 : HasDerivAt (fun u : ℝ ↦ Real.exp (u / 2)) ((1 / 2 : ℝ) * Real.exp (s / 2)) s := by
    simpa [mul_comm, div_eq_mul_inv] using ((hasDerivAt_id' s).div_const 2).exp
  have hf : HasDerivAt (fun u : ℝ ↦ f (Real.exp u * x))
      (deriv f (Real.exp s * x) * (Real.exp s * x)) s :=
    f.differentiableAt.hasDerivAt.comp s ((Real.hasDerivAt_exp s).mul_const x)
  refine (he1.mul hf).congr_of_eventuallyEq (Eventually.of_forall fun u ↦
    (dilateSchwartz_apply u f x).symm) |>.congr_deriv ?_
  rw [dilateSchwartz_apply, dilateDerivSchwartz, add_apply, smul_apply, smul_eq_mul,
    SchwartzMap.smulLeftCLM_apply_apply Function.HasTemperateGrowth.id', smul_eq_mul,
    SchwartzMap.derivCLM_apply]; ring

private theorem norm_dilateSchwartz_le_inv_one_add_sq (g : SchwartzMap ℝ ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Set.Icc (-1 : ℝ) 1, ∀ x : ℝ,
      ‖dilateSchwartz s g x‖ ≤ M / (1 + x ^ 2) := by
  let C0 := SchwartzMap.seminorm ℝ 0 0 g; let C2 := SchwartzMap.seminorm ℝ 2 0 g
  refine ⟨Real.exp (1 / 2) * (C0 + Real.exp 2 * C2), by positivity, fun s hs x ↦ ?_⟩
  let y : ℝ := Real.exp s * x
  have hh : Real.exp (s / 2) ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr (by linarith [hs.2])
  have hn : Real.exp (-2 * s) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by linarith [hs.1])
  have hy2 : y ^ 2 * ‖g y‖ ≤ C2 := by
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs, sq_abs] using g.le_seminorm ℝ 2 0 y
  have hx : x ^ 2 = Real.exp (-2 * s) * y ^ 2 := by
    dsimp only [y]; rw [mul_pow, ← mul_assoc, sq (Real.exp s), ← Real.exp_add, ← Real.exp_add]
    simp [two_mul]
  rw [le_div_iff₀ (by positivity : 0 < 1 + x ^ 2), dilateSchwartz_apply, Real.norm_eq_abs,
    abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (s / 2) * |g y| * (1 + x ^ 2)
      ≤ Real.exp (1 / 2) * (‖g y‖ + Real.exp (-2 * s) * (y ^ 2 * ‖g y‖)) := by
        rw [mul_assoc]; exact (mul_le_mul_of_nonneg_right hh (by positivity)).trans_eq
          (by rw [Real.norm_eq_abs, hx]; ring)
    _ ≤ Real.exp (1 / 2) * (C0 + Real.exp 2 * C2) := by gcongr; exact g.norm_le_seminorm ℝ y

private theorem norm_dilateSchwartz_sub_le (f : SchwartzMap ℝ ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ x : ℝ,
      ‖dilateSchwartz t f x - f x - t * dilateDerivSchwartz f x‖ ≤ M / (1 + x ^ 2) * t ^ 2 := by
  let f1 := dilateDerivSchwartz f
  obtain ⟨M, hM0, hM⟩ := norm_dilateSchwartz_le_inv_one_add_sq (dilateDerivSchwartz f1)
  refine ⟨M, hM0, fun t ht x ↦ ?_⟩
  have htabs : |t| ≤ 1 := abs_le.mpr ht
  have h0s : (0 : ℝ) ∈ Set.Icc (-|t|) |t| := ⟨neg_nonpos.mpr (abs_nonneg t), abs_nonneg t⟩
  have hb1 : ∀ u ∈ Set.Icc (-|t|) |t|,
      ‖dilateSchwartz u f1 x - f1 x‖ ≤ (M / (1 + x ^ 2)) * |t| := fun u hu ↦ by
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun v : ℝ ↦ dilateSchwartz v f1 x)
      (fun v _ ↦ (hasDerivAt_dilateSchwartz f1 x v).differentiableAt) (fun v hv ↦ by
        rw [(hasDerivAt_dilateSchwartz f1 x v).deriv]
        exact hM v ⟨by linarith [hv.1, htabs], by linarith [hv.2, htabs]⟩ x)
      (convex_Icc _ _) h0s hu
    simp only [dilateSchwartz_apply, zero_div, Real.exp_zero, one_mul, sub_zero,
      Real.norm_eq_abs] at hmv
    exact hmv.trans (mul_le_mul_of_nonneg_left (abs_le.mpr hu) (div_nonneg hM0 (by positivity)))
  let h : ℝ → ℝ := fun u ↦ dilateSchwartz u f x - u * f1 x
  have hh : ∀ u : ℝ, HasDerivAt h (dilateSchwartz u f1 x - f1 x) u := fun u ↦
    (hasDerivAt_dilateSchwartz f x u).sub (by simpa using (hasDerivAt_id u).mul_const (f1 x))
  have hmv2 := Convex.norm_image_sub_le_of_norm_deriv_le (f := h)
    (fun u _ ↦ (hh u).differentiableAt) (fun u hu ↦ by rw [(hh u).deriv]; exact hb1 u hu)
    (convex_Icc _ _) h0s ⟨neg_abs_le t, le_abs_self t⟩
  rw [show h t - h 0 = dilateSchwartz t f x - f x - t * f1 x by
    simp only [h, dilateSchwartz_apply, zero_div, Real.exp_zero, one_mul, zero_mul, sub_zero]; ring,
    sub_zero, Real.norm_eq_abs] at hmv2
  exact hmv2.trans_eq (by rw [Real.norm_eq_abs, mul_assoc, ← sq, sq_abs])

private theorem hasDerivAt_fockDilate_schwartzToFock (f : SchwartzMap ℝ ℝ) :
    HasDerivAt (fun t : ℝ ↦ fockDilate t (schwartzToFock f))
      (schwartzToFock (dilateDerivSchwartz f)) 0 := by
  obtain ⟨M, hM0, hM⟩ := norm_dilateSchwartz_sub_le f
  rw [hasDerivAt_iff_isLittleO_nhds_zero]; simp only [zero_add, fockDilate_zero,
    LinearIsometryEquiv.coe_refl, id_eq, Asymptotics.isLittleO_iff]; intro ε hε
  let C : ℝ := M * Real.sqrt Real.pi; have hC : 0 ≤ C := mul_nonneg hM0 (Real.sqrt_nonneg _)
  filter_upwards [Metric.ball_mem_nhds 0
    (lt_min one_pos (div_pos hε (add_pos_of_nonneg_of_pos hC one_pos)))] with t ht
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
  let R : SchwartzMap ℝ ℝ := dilateSchwartz t f - f - t • dilateDerivSchwartz f
  have hRf : fockDilate t (schwartzToFock f) - schwartzToFock f -
      t • schwartzToFock (dilateDerivSchwartz f) = schwartzToFock R := by
    rw [← schwartzToFock_dilateSchwartz, ← schwartzToFock_sub,
      show t • schwartzToFock (dilateDerivSchwartz f) =
        (t : ℂ) • schwartzToFock (dilateDerivSchwartz f) from rfl,
      ← schwartzToFock_smul, ← schwartzToFock_sub]
  have hint : Integrable (fun x : ℝ ↦ R x * R x) volume :=
    SchwartzMap.integrable_mul (μ := volume) R R
  have hns : ‖schwartzToFock R‖ ^ 2 = ∫ x : ℝ, (R x) ^ 2 := by
    have h : ⟪schwartzToL2 R, schwartzToL2 R⟫_ℂ = ((∫ x : ℝ, R x * R x : ℝ) : ℂ) := by
      rw [MeasureTheory.L2.inner_def, ← Complex.ofRealCLM_apply,
        ← Complex.ofRealCLM.integral_comp_comm hint]
      refine integral_congr_ae ?_; filter_upwards [schwartzToL2_apply_ae R] with x hx
      rw [hx, RCLike.inner_apply, Complex.conj_ofReal, Complex.ofRealCLM_apply, ← ofReal_mul]
    rw [inner_self_eq_norm_sq_to_K] at h; rw [schwartzToFock, hermiteFockEquiv.symm.norm_map]
    simpa [sq] using congrArg Complex.re h
  have hsq : ‖schwartzToFock R‖ ^ 2 ≤ (C * t ^ 2) ^ 2 := by
    rw [hns]; refine (integral_mono (by simpa only [sq] using hint)
      (integrable_inv_one_add_sq.const_mul (M ^ 2 * t ^ 4)) fun x ↦ ?_).trans_eq ?_
    · have hbd : |R x| ≤ M / (1 + x ^ 2) * t ^ 2 := by
        simpa [R, smul_eq_mul, Real.norm_eq_abs] using
          hM t (abs_le.mp (ht.le.trans (min_le_left _ _))) x
      rw [← sq_abs (R x)]
      refine ((pow_le_pow_left₀ (abs_nonneg _) hbd 2).trans_eq ?_).trans
        ((div_le_div_of_nonneg_left (by positivity) (by positivity)
          (by nlinarith [sq_nonneg x] : 1 + x ^ 2 ≤ (1 + x ^ 2) ^ 2)).trans_eq
          (div_eq_mul_inv _ _))
      rw [mul_pow, div_pow]; ring
    · rw [integral_const_mul, integral_univ_inv_one_add_sq]
      dsimp only [C]; rw [mul_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le]; ring
  have hRn : ‖schwartzToFock R‖ ≤ C * (|t| * |t|) := by
    have h0 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq; rwa [← sq_abs t, sq] at h0
  rw [hRf, Real.norm_eq_abs]
  have htε : (C + 1) * |t| ≤ ε :=
    (mul_le_mul_of_nonneg_left (ht.le.trans (min_le_right _ _)) (by linarith)).trans_eq
      (mul_div_cancel₀ _ (by linarith))
  exact hRn.trans ((mul_assoc C |t| |t|).symm ▸
    mul_le_mul_of_nonneg_right (by nlinarith [abs_nonneg t]) (abs_nonneg t))

private theorem dilateDerivSchwartz_eq_annihil_sub_create (f : SchwartzMap ℝ ℝ) :
    dilateDerivSchwartz f = (1 / 2 : ℝ) •
      (TauCeti.hermiteAnnihilationCLM (TauCeti.hermiteAnnihilationCLM f) -
        TauCeti.hermiteCreationCLM (TauCeti.hermiteCreationCLM f)) := by
  ext x
  have hdf : HasDerivAt (fun y : ℝ ↦ y * f y) (1 * f x + x * deriv f x) x :=
    ((hasDerivAt_id' x).mul f.differentiableAt.hasDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hddf : HasDerivAt (deriv f) (deriv (deriv f) x) x := by
    have h : HasDerivAt (SchwartzMap.derivCLM ℝ ℝ f)
        (deriv (SchwartzMap.derivCLM ℝ ℝ f) x) x :=
      (SchwartzMap.derivCLM ℝ ℝ f).differentiableAt.hasDerivAt
    rwa [show ⇑(SchwartzMap.derivCLM ℝ ℝ f) = deriv f from
      funext (SchwartzMap.derivCLM_apply ℝ f)] at h
  have hda : deriv (TauCeti.hermiteAnnihilationCLM f) x =
      (Real.sqrt 2)⁻¹ * ((1 * f x + x * deriv f x) + deriv (deriv f) x) := by
    rw [show ⇑(TauCeti.hermiteAnnihilationCLM f) = fun y ↦ (Real.sqrt 2)⁻¹ * (y * f y +
      deriv f y) from funext (TauCeti.hermiteAnnihilationCLM_apply_apply f)]
    exact ((hdf.add hddf).const_mul (Real.sqrt 2)⁻¹).deriv
  have hdc : deriv (TauCeti.hermiteCreationCLM f) x =
      (Real.sqrt 2)⁻¹ * ((1 * f x + x * deriv f x) - deriv (deriv f) x) := by
    rw [show ⇑(TauCeti.hermiteCreationCLM f) = fun y ↦ (Real.sqrt 2)⁻¹ * (y * f y -
      deriv f y) from funext (TauCeti.hermiteCreationCLM_apply_apply f)]
    exact ((hdf.sub hddf).const_mul (Real.sqrt 2)⁻¹).deriv
  rw [dilateDerivSchwartz, add_apply, smul_apply, smul_eq_mul,
    SchwartzMap.smulLeftCLM_apply_apply Function.HasTemperateGrowth.id', smul_eq_mul,
    SchwartzMap.derivCLM_apply, smul_apply, sub_apply, smul_eq_mul,
    TauCeti.hermiteAnnihilationCLM_apply_apply, TauCeti.hermiteAnnihilationCLM_apply_apply,
    TauCeti.hermiteCreationCLM_apply_apply, TauCeti.hermiteCreationCLM_apply_apply, hda, hdc]
  have hs2 : (Real.sqrt 2)⁻¹ ^ 2 = (1 / 2 : ℝ) := by
    rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]
  have hr : (1 / 2 : ℝ) * f x + x * deriv f x - (1 / 2 : ℝ) *
        ((Real.sqrt 2)⁻¹ * (x * ((Real.sqrt 2)⁻¹ * (x * f x + deriv f x)) +
            (Real.sqrt 2)⁻¹ * (1 * f x + x * deriv f x + deriv (deriv f) x)) -
          (Real.sqrt 2)⁻¹ * (x * ((Real.sqrt 2)⁻¹ * (x * f x - deriv f x)) -
            (Real.sqrt 2)⁻¹ * (1 * f x + x * deriv f x - deriv (deriv f) x))) =
      (1 / 2 - (Real.sqrt 2)⁻¹ ^ 2) * (f x + 2 * x * deriv f x) := by ring
  rw [hs2, sub_self, zero_mul, sub_eq_zero] at hr; exact hr

private theorem schwartzToFock_zero : schwartzToFock 0 = 0 := by
  rw [show (0 : SchwartzMap ℝ ℝ) = (0 : ℝ) • TauCeti.hermiteSchwartzMap 0 by simp,
    schwartzToFock_smul, Complex.ofReal_zero, zero_smul]

private theorem schwartzToFock_dilateDerivSchwartz_hermite (n : ℕ) :
    schwartzToFock (dilateDerivSchwartz (TauCeti.hermiteSchwartzMap n)) =
      dilateGen ⟨fockNumberVec n, fockNumberVec_mem_numberOp_domain n⟩ := by
  rw [dilateDerivSchwartz_eq_annihil_sub_create, schwartzToFock_smul, schwartzToFock_sub]
  push_cast
  change _ = (1 / 2 : ℂ) • (annihilOp (1 : ℂ) ⟨annihilOp (1 : ℂ)
      ⟨fockNumberVec n, fockNumberVec_mem_numberOpSqrt_domain n⟩,
      annihilOp_mem_numberOpSqrt_domain (1 : ℂ) (fockNumberVec_mem_numberOp_domain n)⟩ -
    createOp (1 : ℂ) ⟨createOp (1 : ℂ) ⟨fockNumberVec n, fockNumberVec_mem_numberOpSqrt_domain n⟩,
      createOp_mem_numberOpSqrt_domain (1 : ℂ) (fockNumberVec_mem_numberOp_domain n)⟩)
  refine congrArg₂ (· • ·) rfl (congrArg₂ (· - ·) ?_ ?_)
  · rcases n with _ | _ | m
    · simp only [TauCeti.hermiteAnnihilationCLM_apply_hermiteSchwartzMap, Nat.cast_zero,
        Real.sqrt_zero, zero_smul, map_zero, schwartzToFock_zero]
      exact ((annihilOp_congr _ (Submodule.zero_mem _) annihilOp_fockNumberVec_zero).trans
        (annihilOpLinear (1 : ℂ)).map_zero).symm
    · simp only [TauCeti.hermiteAnnihilationCLM_apply_hermiteSchwartzMap, Nat.add_sub_cancel,
        map_smul, Nat.cast_zero, Real.sqrt_zero, zero_smul, smul_zero, schwartzToFock_zero]
      have h1 : annihilOp (1 : ℂ) ⟨fockNumberVec 1, fockNumberVec_mem_numberOpSqrt_domain 1⟩ =
          fockNumberVec 0 := by simpa using annihilOp_fockNumberVec_succ 0
      exact ((annihilOp_congr _ (fockNumberVec_mem_numberOpSqrt_domain 0) h1).trans
        annihilOp_fockNumberVec_zero).symm
    · simp only [TauCeti.hermiteAnnihilationCLM_apply_hermiteSchwartzMap, Nat.add_sub_cancel,
        map_smul, schwartzToFock_smul, schwartzToFock_hermiteSchwartzMap, smul_smul]; symm
      have hmem := Submodule.smul_mem _ ((Real.sqrt ((m + 1 : ℕ) + 1 : ℝ) : ℝ) : ℂ)
        (fockNumberVec_mem_numberOpSqrt_domain (m + 1))
      have h2 : annihilOp (1 : ℂ) ⟨_, hmem⟩ = ((Real.sqrt ((m + 1 : ℕ) + 1 : ℝ) : ℝ) : ℂ) •
          annihilOp (1 : ℂ) ⟨fockNumberVec (m + 1), fockNumberVec_mem_numberOpSqrt_domain _⟩ :=
        (annihilOpLinear (1 : ℂ)).map_smul _ ⟨fockNumberVec (m + 1), _⟩
      rw [(annihilOp_congr _ hmem (annihilOp_fockNumberVec_succ (m + 1))).trans h2,
        annihilOp_fockNumberVec_succ m, smul_smul]; congr 2; push_cast; ring
  · simp only [TauCeti.hermiteCreationCLM_apply_hermiteSchwartzMap, map_smul,
      schwartzToFock_smul, schwartzToFock_hermiteSchwartzMap, smul_smul]; symm
    have hmem := Submodule.smul_mem _ ((Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ)
      (fockNumberVec_mem_numberOpSqrt_domain (n + 1))
    have h2 : createOp (1 : ℂ) ⟨_, hmem⟩ = ((Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ) • createOp (1 : ℂ)
        ⟨fockNumberVec (n + 1), fockNumberVec_mem_numberOpSqrt_domain (n + 1)⟩ :=
      (createOpLinear (1 : ℂ)).map_smul _ ⟨fockNumberVec (n + 1), _⟩
    rw [(createOp_congr _ hmem (createOp_fockNumberVec n)).trans h2,
      createOp_fockNumberVec (n + 1), smul_smul]; congr 2; push_cast; ring

/-- Derivative of `t ↦ fockDilate t |n⟩` at `t = 0`:
`(d/dt)|_{t=0} D(t) |n⟩ = (1/2) (a² |n⟩ - (a†)² |n⟩)`. -/
theorem hasDerivAt_fockDilate_fockNumberVec (n : ℕ) :
    HasDerivAt (fun t : ℝ ↦ fockDilate t (fockNumberVec n))
      ((1 / 2 : ℂ) •
        (annihilOp (1 : ℂ) ⟨annihilOp (1 : ℂ)
              ⟨fockNumberVec n, fockNumberVec_mem_numberOpSqrt_domain n⟩,
            annihilOp_mem_numberOpSqrt_domain (1 : ℂ) (fockNumberVec_mem_numberOp_domain n)⟩ -
          createOp (1 : ℂ) ⟨createOp (1 : ℂ)
              ⟨fockNumberVec n, fockNumberVec_mem_numberOpSqrt_domain n⟩,
            createOp_mem_numberOpSqrt_domain (1 : ℂ) (fockNumberVec_mem_numberOp_domain n)⟩))
      0 := by
  change HasDerivAt _ (dilateGen ⟨fockNumberVec n, fockNumberVec_mem_numberOp_domain n⟩) 0
  rw [← schwartzToFock_dilateDerivSchwartz_hermite]
  exact (hasDerivAt_fockDilate_schwartzToFock
    (TauCeti.hermiteSchwartzMap n)).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by rw [schwartzToFock_hermiteSchwartzMap])

private def fockTrunc (K : ℕ) (Ψ : SymFock ℂ) : SymFock ℂ :=
  ∑ n ∈ Finset.range K, ⟪fockNumberVec n, Ψ⟫_ℂ • fockNumberVec n

private theorem fockTrunc_mem_numberOp_domain (K : ℕ) (Ψ : SymFock ℂ) :
    fockTrunc K Ψ ∈ (numberOp (H := ℂ)).domain :=
  Submodule.sum_mem _ fun n _ ↦ Submodule.smul_mem _ _ (fockNumberVec_mem_numberOp_domain n)

private theorem coe_fockTrunc_domain (K : ℕ) (Ψ : SymFock ℂ) :
    (⟨fockTrunc K Ψ, fockTrunc_mem_numberOp_domain K Ψ⟩ : (numberOp (H := ℂ)).domain) =
      ∑ n ∈ Finset.range K, ⟪fockNumberVec n, Ψ⟫_ℂ •
        ⟨fockNumberVec n, fockNumberVec_mem_numberOp_domain n⟩ := by ext1; simp [fockTrunc]

private theorem tendsto_fockTrunc (Ψ : SymFock ℂ) :
    Tendsto (fun K ↦ fockTrunc K Ψ) atTop (𝓝 Ψ) := (hasSum_fockNumberVec Ψ).tendsto_sum_nat

private theorem numberOp_fockTrunc (K : ℕ) (Ψ : (numberOp (H := ℂ)).domain) :
    numberOp ⟨fockTrunc K Ψ, fockTrunc_mem_numberOp_domain K Ψ⟩ = fockTrunc K (numberOp Ψ) := by
  change (numberOp (H := ℂ)).toFun _ = _; rw [coe_fockTrunc_domain, map_sum, fockTrunc]
  refine Finset.sum_congr rfl fun n _ ↦ ?_; rw [map_smul]
  change _ • numberOp ⟨fockNumberVec n, fockNumberVec_mem_numberOp_domain n⟩ = _
  rw [numberOp_fockNumberVec, smul_smul, mul_comm]
  have hsym := (isSelfAdjoint_numberOp (H := ℂ)).isFormalAdjoint
    ⟨fockNumberVec n, fockNumberVec_mem_numberOp_domain n⟩ Ψ
  rw [numberOp_fockNumberVec, inner_smul_left, Complex.conj_natCast] at hsym; rw [hsym]

private theorem hasDerivAt_fockDilate_fockTrunc (K : ℕ) (Ψ : SymFock ℂ) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ fockDilate t (fockTrunc K Ψ))
      (fockDilate s (dilateGen ⟨fockTrunc K Ψ, fockTrunc_mem_numberOp_domain K Ψ⟩)) s := by
  have hnum : ∀ n : ℕ, HasDerivAt (fun t : ℝ ↦ fockDilate t (fockNumberVec n))
      (fockDilate s (dilateGen ⟨fockNumberVec n, fockNumberVec_mem_numberOp_domain n⟩)) s :=
    fun n ↦ by
      have h0' : HasDerivAt (fun t : ℝ ↦ fockDilate t (fockNumberVec n))
          (dilateGen ⟨fockNumberVec n, fockNumberVec_mem_numberOp_domain n⟩) 0 :=
        hasDerivAt_fockDilate_fockNumberVec n
      let L := (fockDilate s).toContinuousLinearEquiv.toContinuousLinearMap
      exact (((L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (h0'.scomp_of_eq s
        ((hasDerivAt_id' s).sub_const s) (sub_self s).symm)).congr_deriv (by simp [L])
        ).congr_of_eventuallyEq (Eventually.of_forall fun t ↦
          ((fockDilate_comp s (t - s) (fockNumberVec n)).trans (by rw [add_sub_cancel])).symm)
  have hrhs : fockDilate s (dilateGen ⟨fockTrunc K Ψ, fockTrunc_mem_numberOp_domain K Ψ⟩) =
      ∑ n ∈ Finset.range K, ⟪fockNumberVec n, Ψ⟫_ℂ •
        fockDilate s (dilateGen ⟨fockNumberVec n, fockNumberVec_mem_numberOp_domain n⟩) := by
    rw [coe_fockTrunc_domain, map_sum, map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, map_smul]
  rw [show (fun t : ℝ ↦ fockDilate t (fockTrunc K Ψ)) = fun t ↦ ∑ n ∈ Finset.range K,
      ⟪fockNumberVec n, Ψ⟫_ℂ • fockDilate t (fockNumberVec n) from
    funext fun _ ↦ by simp [fockTrunc], hrhs]
  exact HasDerivAt.fun_sum fun n _ ↦ (hnum n).const_smul ⟪fockNumberVec n, Ψ⟫_ℂ

/-- Strong continuity of position dilation `t ↦ fockDilate t Ψ` for all `Ψ : SymFock ℂ`. -/
theorem continuous_fockDilate (Ψ : SymFock ℂ) : Continuous (fun t : ℝ ↦ fockDilate t Ψ) := by
  have hcK : ∀ K : ℕ, Continuous (fun t : ℝ ↦ fockDilate t (fockTrunc K Ψ)) := fun K ↦
    continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_fockDilate_fockTrunc K Ψ s).continuousAt
  rw [continuous_iff_continuousAt]; intro t₀; rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨K, hK⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp (tendsto_fockTrunc Ψ))
    (ε / 3) (by positivity))
  have hK' : dist (fockTrunc K Ψ) Ψ < ε / 3 := hK K le_rfl
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp (hcK K).continuousAt (ε / 3)
    (by positivity)
  refine ⟨δ, hδ, fun {t} ht ↦ ?_⟩
  have h1 : dist (fockDilate t Ψ) (fockDilate t (fockTrunc K Ψ)) < ε / 3 := by
    simpa [dist_eq_norm, ← map_sub, (fockDilate t).norm_map, norm_sub_rev] using hK'
  have h3 : dist (fockDilate t₀ (fockTrunc K Ψ)) (fockDilate t₀ Ψ) < ε / 3 := by
    simpa [dist_eq_norm, ← map_sub, (fockDilate t₀).norm_map] using hK'
  linarith [dist_triangle (fockDilate t Ψ) (fockDilate t (fockTrunc K Ψ)) (fockDilate t₀ Ψ),
    dist_triangle (fockDilate t (fockTrunc K Ψ)) (fockDilate t₀ (fockTrunc K Ψ))
      (fockDilate t₀ Ψ), h1, hclose ht, h3]

/-- Derivative of `t ↦ fockDilate t Ψ` at `t = 0` for all `Ψ ∈ numberOp.domain`:
`(d/dt)|_{t=0} D(t) Ψ = (1/2) (a² Ψ - (a†)² Ψ)`. -/
theorem hasDerivAt_fockDilate_zero (Ψ : (numberOp (H := ℂ)).domain) :
    HasDerivAt (fun t : ℝ ↦ fockDilate t (Ψ : SymFock ℂ))
      ((1 / 2 : ℂ) •
        (annihilOp (1 : ℂ) ⟨annihilOp
            (1 : ℂ) ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain Ψ.property⟩,
            annihilOp_mem_numberOpSqrt_domain (1 : ℂ) Ψ.property⟩ -
          createOp (1 : ℂ) ⟨createOp (1 : ℂ) ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain Ψ.property⟩,
            createOp_mem_numberOpSqrt_domain (1 : ℂ) Ψ.property⟩)) 0 := by
  let gTrunc : ℕ → SymFock ℂ := fun K ↦
    dilateGen ⟨fockTrunc K Ψ, fockTrunc_mem_numberOp_domain K Ψ⟩
  have hg_tendsto : Tendsto gTrunc atTop (𝓝 (dilateGen Ψ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbound : ∀ K : ℕ, ‖gTrunc K - dilateGen Ψ‖ ≤
        (3 / 2 : ℝ) * ‖fockTrunc K (numberOp Ψ) - numberOp Ψ‖ +
          ‖fockTrunc K (Ψ : SymFock ℂ) - (Ψ : SymFock ℂ)‖ := fun K ↦ by
      let δ := ⟨fockTrunc K Ψ, fockTrunc_mem_numberOp_domain K Ψ⟩ - Ψ
      have hN : numberOp δ = fockTrunc K (numberOp Ψ) - numberOp Ψ := by
        change (numberOp (H := ℂ)).toFun _ = _; rw [map_sub]
        change numberOp ⟨fockTrunc K Ψ, fockTrunc_mem_numberOp_domain K Ψ⟩ - numberOp Ψ = _
        rw [numberOp_fockTrunc K Ψ]
      rw [(map_sub dilateGen _ Ψ).symm, ← hN]
      have ha := norm_annihilOp_annihilOp_le δ.property; have hc :=
          norm_createOp_createOp_le δ.property
      change ‖(1 / 2 : ℂ) • (annihilSqLinear δ - createSqLinear δ)‖ ≤ _
      rw [norm_smul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
      have hsub := (norm_sub_le (annihilSqLinear δ) (createSqLinear δ)).trans (add_le_add ha hc)
      have hN1 : numberOp ⟨(δ : SymFock ℂ), δ.property⟩ = numberOp δ := rfl
      have hδ1 : (δ : SymFock ℂ) = fockTrunc K Ψ - Ψ := rfl
      rw [hN1, hδ1] at hsub; linarith
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound (by
      simpa using ((tendsto_iff_norm_sub_tendsto_zero.mp
        (tendsto_fockTrunc (numberOp Ψ))).const_mul (3 / 2 : ℝ)).add
        (tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_fockTrunc (Ψ : SymFock ℂ))))
  have hmv_trunc : ∀ (K M : ℕ) (t : ℝ),
      ‖fockDilate t (fockTrunc M Ψ - fockTrunc K Ψ) - (fockTrunc M Ψ - fockTrunc K Ψ)‖ ≤
        ‖gTrunc M - gTrunc K‖ * |t| := fun K M t ↦ by
    let φ : ℝ → SymFock ℂ := fun s ↦ fockDilate s (fockTrunc M Ψ - fockTrunc K Ψ)
    have hderiv : ∀ s : ℝ, HasDerivAt φ (fockDilate s (gTrunc M - gTrunc K)) s := fun s ↦ by
      convert (hasDerivAt_fockDilate_fockTrunc M Ψ s).sub
        (hasDerivAt_fockDilate_fockTrunc K Ψ s) using 1
      · funext u; simp [φ, map_sub]
      · simp [gTrunc, map_sub]
    simpa only [φ, fockDilate_zero, LinearIsometryEquiv.coe_refl, id_eq, sub_zero,
      Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le (f := φ)
      (s := Set.Icc (min 0 t) (max 0 t)) (fun s _ ↦ (hderiv s).differentiableAt)
      (fun s _ ↦ by rw [(hderiv s).deriv, (fockDilate s).norm_map])
      (convex_Icc _ _) ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
  have hmv_full : ∀ (K : ℕ) (t : ℝ),
      ‖fockDilate t ((Ψ : SymFock ℂ) - fockTrunc K Ψ) - ((Ψ : SymFock ℂ) - fockTrunc K Ψ)‖ ≤
        ‖dilateGen Ψ - gTrunc K‖ * |t| := fun K t ↦
    le_of_tendsto_of_tendsto
      ((((fockDilate t).continuous.tendsto _).comp ((tendsto_fockTrunc _).sub_const _)).sub
        ((tendsto_fockTrunc _).sub_const _)).norm
      (((hg_tendsto.sub_const _).norm).mul_const |t|)
      (Eventually.of_forall fun M ↦ hmv_trunc K M t)
  change HasDerivAt (fun t : ℝ ↦ fockDilate t (Ψ : SymFock ℂ)) (dilateGen Ψ) 0
  rw [hasDerivAt_iff_isLittleO_nhds_zero]; simp only [zero_add, fockDilate_zero,
    LinearIsometryEquiv.coe_refl, id_eq, Asymptotics.isLittleO_iff]; intro ε hε
  obtain ⟨K, hK⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hg_tendsto) (ε / 3)
    (by positivity))
  have hK' : ‖dilateGen Ψ - gTrunc K‖ < ε / 3 := by
    simpa [dist_eq_norm, norm_sub_rev] using hK K le_rfl
  have htrunc0 := hasDerivAt_iff_isLittleO_nhds_zero.mp (hasDerivAt_fockDilate_fockTrunc K Ψ 0)
  simp only [zero_add, fockDilate_zero, LinearIsometryEquiv.coe_refl, id_eq] at htrunc0
  filter_upwards [(Asymptotics.isLittleO_iff.mp htrunc0) (c := ε / 3) (by positivity)] with t ht
  rw [Real.norm_eq_abs] at ht ⊢
  have hsplit : fockDilate t (Ψ : SymFock ℂ) - (Ψ : SymFock ℂ) - t • dilateGen Ψ =
      (fockDilate t ((Ψ : SymFock ℂ) - fockTrunc K Ψ) - ((Ψ : SymFock ℂ) - fockTrunc K Ψ)) +
        ((fockDilate t (fockTrunc K Ψ) - fockTrunc K Ψ - t • gTrunc K) +
          t • (gTrunc K - dilateGen Ψ)) := by rw [map_sub, smul_sub]; abel
  have hb1 := (hmv_full K t).trans (mul_le_mul_of_nonneg_right hK'.le (abs_nonneg t))
  have hb2 : ‖fockDilate t (fockTrunc K Ψ) - fockTrunc K Ψ - t • gTrunc K‖ ≤ (ε / 3) * |t| := ht
  have hb3 : ‖t • (gTrunc K - dilateGen Ψ)‖ ≤ (ε / 3) * |t| := by
    rw [norm_smul, Real.norm_eq_abs, norm_sub_rev]
    exact (mul_le_mul_of_nonneg_left hK'.le (abs_nonneg t)).trans_eq (mul_comm _ _)
  rw [hsplit]
  exact ((norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))).trans (by linarith)

/-! ### 3. Polar Squeezing Group, Generator, and Polar Uniqueness -/

private def squeezeGenVec (z : ℂ) (Ψ : (numberOp (H := ℂ)).domain) : SymFock ℂ :=
  (1 / 2 : ℂ) • (conj z • annihilSqLinear Ψ - z • createSqLinear Ψ)

private theorem hasDerivAt_squeezePolarOp_zero (r φ : ℝ) (Ψ : (numberOp (H := ℂ)).domain) :
    HasDerivAt (fun t : ℝ ↦ squeezePolarOp (t * r) φ (Ψ : SymFock ℂ))
      (squeezeGenVec ((r : ℂ) * Complex.exp (Complex.I * φ)) Ψ) 0 := by
  let Ψ₁ : (numberOp (H := ℂ)).domain := ⟨_, phaseOp_mem_numberOp_domain (-φ / 2) Ψ.property⟩
  have hd0 : HasDerivAt (fun u : ℝ ↦ fockDilate u (Ψ₁ : SymFock ℂ)) (dilateGen Ψ₁) 0 :=
    hasDerivAt_fockDilate_zero Ψ₁
  have hdu : HasDerivAt (fun t : ℝ ↦ fockDilate (t * r) (Ψ₁ : SymFock ℂ))
      (r • dilateGen Ψ₁) 0 := by
    simpa only [Function.comp_def, one_mul, id_eq] using
      hd0.scomp_of_eq 0 ((hasDerivAt_id' 0).mul_const r) (by simp)
  have hphase := (((phaseOp (φ / 2)).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars
    ℝ).hasFDerivAt).comp_hasDerivAt 0 hdu
  refine (hphase.congr_of_eventuallyEq (Eventually.of_forall fun t ↦
    (squeezePolarOp_apply (t * r) φ Ψ).symm)).congr_deriv ?_
  change phaseOp (φ / 2) ((r : ℂ) • dilateGen Ψ₁) = _
  have hps : phaseOp (φ / 2) = (phaseOp (-φ / 2)).symm := by rw [phaseOp_symm, neg_div, neg_neg]
  have ha2 : phaseOp (φ / 2) (annihilSqLinear Ψ₁) =
      conj (Complex.exp (Complex.I * φ)) • annihilSqLinear Ψ := by
    let q : (numberOpSqrt (H := ℂ)).domain := ⟨phaseOp (-φ / 2)
      (annihilToNumSqrt Ψ : SymFock ℂ), phaseOp_mem_numberOpSqrt_domain _
          (annihilToNumSqrt Ψ).property⟩
    have h0 := congrArg (phaseOp (-φ / 2)) (phaseOp_symm_annihilOp_phaseOp (-φ / 2)
      ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain Ψ.property⟩)
    rw [LinearIsometryEquiv.apply_symm_apply, map_smul] at h0
    have hann : (annihilOpLinear (1 : ℂ)) q =
        annihilOp (1 : ℂ) ⟨phaseOp (-φ / 2) (annihilToNumSqrt Ψ : SymFock ℂ),
          phaseOp_mem_numberOpSqrt_domain _ (annihilToNumSqrt Ψ).property⟩ := rfl
    change phaseOp (φ / 2) (annihilOpLinear (1 : ℂ) (annihilToNumSqrt Ψ₁)) = _
    rw [show annihilToNumSqrt Ψ₁ = Complex.exp (Complex.I * ((-φ / 2 : ℝ) : ℂ)) • q from
        Subtype.ext h0, map_smul, map_smul, hann, hps,
      phaseOp_symm_annihilOp_phaseOp (-φ / 2) (annihilToNumSqrt Ψ), smul_smul,
      ← Complex.exp_add, ← Complex.exp_conj]
    congr 2; simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]; push_cast; ring
  have hc2 : phaseOp (φ / 2) (createSqLinear Ψ₁) =
      Complex.exp (Complex.I * φ) • createSqLinear Ψ := by
    let q : (numberOpSqrt (H := ℂ)).domain := ⟨phaseOp (-φ / 2)
      (createToNumSqrt Ψ : SymFock ℂ), phaseOp_mem_numberOpSqrt_domain _
          (createToNumSqrt Ψ).property⟩
    have h0 := congrArg (phaseOp (-φ / 2)) (phaseOp_symm_createOp_phaseOp (-φ / 2)
      ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain Ψ.property⟩)
    rw [LinearIsometryEquiv.apply_symm_apply, map_smul] at h0
    have hcr : (createOpLinear (1 : ℂ)) q =
        createOp (1 : ℂ) ⟨phaseOp (-φ / 2) (createToNumSqrt Ψ : SymFock ℂ),
          phaseOp_mem_numberOpSqrt_domain _ (createToNumSqrt Ψ).property⟩ := rfl
    change phaseOp (φ / 2) (createOpLinear (1 : ℂ) (createToNumSqrt Ψ₁)) = _
    rw [show createToNumSqrt Ψ₁ = Complex.exp (-Complex.I * ((-φ / 2 : ℝ) : ℂ)) • q from
        Subtype.ext h0, map_smul, map_smul, hcr, hps,
      phaseOp_symm_createOp_phaseOp (-φ / 2) (createToNumSqrt Ψ), smul_smul, ← Complex.exp_add]
    congr 2; push_cast; ring
  dsimp only [dilateGen, LinearMap.smul_apply, LinearMap.sub_apply, squeezeGenVec]
  rw [map_smul, map_smul, map_sub, ha2, hc2, smul_comm (r : ℂ) (1 / 2 : ℂ), smul_sub,
    smul_smul, smul_smul, map_mul, Complex.conj_ofReal]

private def mkUnitaryGroup {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : ℝ → H ≃ₗᵢ[ℂ] H) (h0 : U 0 = LinearIsometryEquiv.refl ℂ H)
    (hadd : ∀ s t x, U (s + t) x = U s (U t x)) (hcont : ∀ x, ContinuousAt (fun t ↦ U t x) 0) :
    TauCeti.Semigroups.StronglyContinuousGroup H where
  toFun t := (U t).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  map_zero' := by ext x; simp [h0]
  map_add' s t := by ext x; simp [hadd]
  continuousAt_zero' := hcont

/-- Strongly continuous unitary group $t \mapsto S(tr, \varphi)$ on `SymFock ℂ`. -/
def squeezePolarGroup (r φ : ℝ) :
    @TauCeti.Semigroups.StronglyContinuousGroup (SymFock ℂ) _ NormedSpace.complexToReal :=
  mkUnitaryGroup (fun t ↦ squeezePolarOp (t * r) φ) (by simp)
    (fun s t Ψ ↦ by rw [add_mul, squeezePolarOp_comp]) fun Ψ ↦ by
      simp_rw [squeezePolarOp_apply]; exact ((phaseOp (φ / 2)).continuous.comp
        ((continuous_fockDilate _).comp (continuous_id.mul continuous_const))).continuousAt

/-- Application formula for `squeezePolarGroup`. -/
theorem squeezePolarGroup_apply (r φ t : ℝ) (Ψ : SymFock ℂ) :
    squeezePolarGroup r φ t Ψ = squeezePolarOp (t * r) φ Ψ := by rfl

/-- `squeezePolarGroup r φ` is a strongly continuous unitary group. -/
theorem isUnitary_squeezePolarGroup (r φ : ℝ) : (squeezePolarGroup r φ).IsUnitary :=
  TauCeti.Semigroups.StronglyContinuousGroup.IsUnitary.intro fun t x y ↦ by
    rw [squeezePolarGroup_apply, squeezePolarGroup_apply, LinearIsometryEquiv.inner_map_map]

private theorem tendsto_slope_squeezePolarOp (r φ : ℝ) (Ψ : (numberOp (H := ℂ)).domain) :
    Tendsto (fun t : ℝ ↦ @HSMul.hSMul ℝ (SymFock ℂ) (SymFock ℂ)
        (@instHSMul ℝ (SymFock ℂ) NormedSpace.complexToReal.toSMul) (1 / t)
        (squeezePolarGroup r φ t (Ψ : SymFock ℂ) - (Ψ : SymFock ℂ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (squeezeGenVec ((r : ℂ) * Complex.exp (Complex.I * φ)) Ψ)) := by
  refine ((hasDerivAt_iff_tendsto_slope_zero.mp (hasDerivAt_squeezePolarOp_zero r φ Ψ)).mono_left
    (nhdsWithin_mono 0 fun _ (ht : _ ∈ Set.Ioi (0 : ℝ)) ↦ ne_of_gt ht)).congr fun t ↦ ?_
  rw [zero_add, zero_mul, squeezePolarOp_zero, LinearIsometryEquiv.coe_refl, id_eq, ← one_div,
    (@Complex.coe_smul (SymFock ℂ) _ _ (1 / t) _).symm, squeezePolarGroup_apply,
    ← Complex.coe_algebraMap, IsScalarTower.algebraMap_smul]

/-- `(numberOp (H := ℂ)).domain` lies in the complex generator domain of `squeezePolarGroup`. -/
theorem numberOp_domain_le_squeezePolarGroup_complexDomain (r φ : ℝ) :
    (numberOp (H := ℂ)).domain ≤
      (squeezePolarGroup r φ).complexDomain (isUnitary_squeezePolarGroup r φ) := fun Ψ hΨ ↦ by
  rw [(squeezePolarGroup r φ).mem_complexDomain_iff (isUnitary_squeezePolarGroup r φ),
    (squeezePolarGroup r φ).mem_domain_iff_tendsto]
  exact ⟨_, tendsto_slope_squeezePolarOp r φ ⟨Ψ, hΨ⟩⟩

/-- Complex generator of `squeezePolarGroup r φ` on `(numberOp (H := ℂ)).domain`. -/
theorem squeezePolarGroup_complexGenerator_apply (r φ : ℝ) (Ψ : (numberOp (H := ℂ)).domain) :
    (squeezePolarGroup r φ).complexGenerator (isUnitary_squeezePolarGroup r φ)
        ⟨Ψ, by rw [(squeezePolarGroup r φ).complexGenerator_domain]
               exact numberOp_domain_le_squeezePolarGroup_complexDomain r φ Ψ.property⟩ =
      (1 / 2 : ℂ) • (conj ((r : ℂ) * Complex.exp (Complex.I * φ)) •
          annihilOp (1 : ℂ) ⟨annihilOp
              (1 : ℂ) ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain Ψ.property⟩,
            annihilOp_mem_numberOpSqrt_domain (1 : ℂ) Ψ.property⟩ -
        ((r : ℂ) * Complex.exp (Complex.I * φ)) •
          createOp (1 : ℂ) ⟨createOp (1 : ℂ) ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain Ψ.property⟩,
            createOp_mem_numberOpSqrt_domain (1 : ℂ) Ψ.property⟩) := by
  rw [(squeezePolarGroup r φ).complexGenerator_apply]
  exact (squeezePolarGroup r φ).generator_eq_of_tendsto
    (((squeezePolarGroup r φ).mem_complexDomain_iff _ _).mp
      (numberOp_domain_le_squeezePolarGroup_complexDomain r φ Ψ.property))
    (tendsto_slope_squeezePolarOp r φ Ψ)

/-- Uniqueness of `squeezePolarOp r φ` as a function of the complex parameter $r e^{i\varphi}$. -/
theorem squeezePolarOp_eq_of_mul_exp_eq {r₁ φ₁ r₂ φ₂ : ℝ}
    (h : (r₁ : ℂ) * Complex.exp (Complex.I * φ₁) = (r₂ : ℂ) * Complex.exp (Complex.I * φ₂)) :
    squeezePolarOp r₁ φ₁ = squeezePolarOp r₂ φ₂ := by
  have hprod0 : ∀ Φ : (numberOp (H := ℂ)).domain, HasDerivAt (fun t : ℝ ↦
      squeezePolarOp ((-t) * r₁) φ₁ (squeezePolarOp (t * r₂) φ₂ (Φ : SymFock ℂ))) 0 0 := by
    intro Φ; let v := squeezeGenVec ((r₁ : ℂ) * Complex.exp (Complex.I * φ₁)) Φ
    let U := fun t : ℝ ↦ squeezePolarOp ((-t) * r₁) φ₁
    let W := fun t : ℝ ↦ t⁻¹ • (squeezePolarOp (t * r₂) φ₂ (Φ : SymFock ℂ) - (Φ : SymFock ℂ))
    have ht2 : Tendsto W (𝓝[≠] 0) (𝓝 v) := by
      simpa only [zero_add, zero_mul, squeezePolarOp_zero, LinearIsometryEquiv.coe_refl, id_eq]
        using hasDerivAt_iff_tendsto_slope_zero.mp ((hasDerivAt_squeezePolarOp_zero r₂ φ₂ Φ
          ).congr_deriv (congrArg (fun z ↦ squeezeGenVec z Φ) h.symm))
    have ht1 : Tendsto (fun t : ℝ ↦ t⁻¹ • (U t (Φ : SymFock ℂ) - (Φ : SymFock ℂ)))
        (𝓝[≠] 0) (𝓝 (-v)) := by
      have hd1 : HasDerivAt (fun t : ℝ ↦ U t (Φ : SymFock ℂ)) (-v) 0 := by
        simpa only [Function.comp_def, neg_smul, one_smul] using
          (hasDerivAt_squeezePolarOp_zero r₁ φ₁ Φ).scomp_of_eq 0 (hasDerivAt_neg 0) neg_zero.symm
      simpa only [zero_add, neg_zero, zero_mul, U, squeezePolarOp_zero,
        LinearIsometryEquiv.coe_refl, id_eq] using hasDerivAt_iff_tendsto_slope_zero.mp hd1
    have htend : Tendsto (fun t : ℝ ↦ U t v) (𝓝[≠] 0) (𝓝 v) := by
      have hcont : Continuous (fun t : ℝ ↦ U t v) := by
        simp_rw [U, squeezePolarOp_apply]; exact (phaseOp (φ₁ / 2)).continuous.comp
          ((continuous_fockDilate _).comp (continuous_neg.mul continuous_const))
      simpa only [show U 0 v = v by simp [U]] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    have hUt : Tendsto (fun t : ℝ ↦ U t (W t)) (𝓝[≠] 0) (𝓝 v) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hsum : Tendsto (fun t : ℝ ↦ ‖W t - v‖ + ‖U t v - v‖) (𝓝[≠] 0) (𝓝 0) := by
        simpa only [add_zero] using
          (tendsto_iff_norm_sub_tendsto_zero.mp ht2).add
            (tendsto_iff_norm_sub_tendsto_zero.mp htend)
      exact squeeze_zero (g := fun t : ℝ ↦ ‖W t - v‖ + ‖U t v - v‖)
        (fun _ ↦ norm_nonneg _) (fun t ↦ by
          rw [show U t (W t) - v = U t (W t - v) + (U t v - v) by rw [map_sub]; abel,
            ← (U t).norm_map (W t - v)]
          exact norm_add_le _ _) hsum
    rw [hasDerivAt_iff_tendsto_slope_zero]; simp only [zero_add, zero_mul, neg_zero,
      squeezePolarOp_zero, LinearIsometryEquiv.coe_refl, id_eq]
    refine (by simpa using hUt.add ht1 : Tendsto (fun t : ℝ ↦ U t (W t) +
        t⁻¹ • (U t (Φ : SymFock ℂ) - (Φ : SymFock ℂ))) (𝓝[≠] 0) (𝓝 0)).congr'
      (eventually_nhdsWithin_of_forall fun t _ ↦ ?_)
    have hsm : ∀ (a : ℝ) (X : SymFock ℂ), U t (a • X) = a • U t X :=
      fun a X ↦ (U t).map_smul (a : ℂ) X
    dsimp only [W]; rw [hsm, map_sub, smul_sub, smul_sub, sub_add_sub_cancel, ← smul_sub]
  have hdom : ∀ Ψ : (numberOp (H := ℂ)).domain,
      squeezePolarOp r₁ φ₁ (Ψ : SymFock ℂ) = squeezePolarOp r₂ φ₂ (Ψ : SymFock ℂ) := fun Ψ ↦ by
    let γ : ℝ → SymFock ℂ := fun s ↦
      squeezePolarOp ((1 - s) * r₁) φ₁ (squeezePolarOp (s * r₂) φ₂ (Ψ : SymFock ℂ))
    have hγ : ∀ s₀ : ℝ, HasDerivAt γ 0 s₀ := fun s₀ ↦ by
      let Φ₀ : (numberOp (H := ℂ)).domain :=
        ⟨squeezePolarOp (s₀ * r₂) φ₂ Ψ, squeezePolarOp_mem_numberOp_domain _ _ Ψ.property⟩
      let L := (squeezePolarOp ((1 - s₀) * r₁) φ₁).toContinuousLinearEquiv.toContinuousLinearMap
      have hL : ∀ X : SymFock ℂ, (L.restrictScalars ℝ) X = squeezePolarOp ((1 - s₀) * r₁) φ₁ X :=
        fun _ ↦ rfl
      refine (((L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s₀ ((hprod0 Φ₀).scomp_of_eq s₀
        ((hasDerivAt_id' s₀).sub_const s₀) (sub_self s₀).symm)).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ ?_)).congr_deriv (by simp)
      dsimp only [Function.comp_def, γ, Φ₀]; rw [hL, squeezePolarOp_comp, squeezePolarOp_comp,
        show (1 - s₀) * r₁ + -(s - s₀) * r₁ = (1 - s) * r₁ by ring,
        show (s - s₀) * r₂ + s₀ * r₂ = s * r₂ by ring]
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (f := γ) (C := 0) (s := Set.univ)
      (fun s _ ↦ (hγ s).differentiableAt) (fun s _ ↦ by rw [(hγ s).deriv, norm_zero])
      convex_univ trivial trivial (x := (1 : ℝ)) (y := (0 : ℝ))
    simp only [zero_mul, norm_le_zero_iff, sub_eq_zero, γ, sub_self, zero_mul, one_mul, sub_zero,
      squeezePolarOp_zero, LinearIsometryEquiv.coe_refl, id_eq] at hmv; exact hmv
  refine LinearIsometryEquiv.ext fun Ψ ↦ tendsto_nhds_unique
    (((squeezePolarOp r₁ φ₁).continuous.tendsto Ψ).comp (tendsto_fockTrunc Ψ))
    ((((squeezePolarOp r₂ φ₂).continuous.tendsto Ψ).comp (tendsto_fockTrunc Ψ)).congr
      fun K ↦ (hdom ⟨fockTrunc K Ψ, fockTrunc_mem_numberOp_domain K Ψ⟩).symm)

/-! ### 4. Complex Squeezing Unitary `squeezeOp`, `squeezeGroup`, and Stone Generator -/

private theorem polar_repr (z : ℂ) : (‖z‖ : ℂ) * Complex.exp (Complex.I * Complex.arg z) = z := by
  rw [mul_comm Complex.I]; exact Complex.norm_mul_exp_arg_mul_I z

/-- One-mode bosonic squeezing unitary $S(z) = S(\|z\|, \arg z)$ on `SymFock ℂ`. -/
def squeezeOp (z : ℂ) : SymFock ℂ ≃ₗᵢ[ℂ] SymFock ℂ := squeezePolarOp ‖z‖ (Complex.arg z)

/-- Unfolding lemma for `squeezeOp`. -/
theorem squeezeOp_def (z : ℂ) : squeezeOp z = squeezePolarOp ‖z‖ (Complex.arg z) := by rfl

/-- Squeezing at `0` is the identity unitary. -/
@[simp] theorem squeezeOp_zero : squeezeOp 0 = LinearIsometryEquiv.refl ℂ (SymFock ℂ) := by
  rw [squeezeOp_def, norm_zero, squeezePolarOp_zero]

/-- Polar form of `squeezeOp`: `squeezeOp (r * e^{iφ}) = squeezePolarOp r φ`. -/
theorem squeezeOp_polar (r φ : ℝ) :
    squeezeOp ((r : ℂ) * Complex.exp (Complex.I * φ)) = squeezePolarOp r φ := by
  rw [squeezeOp_def]; exact squeezePolarOp_eq_of_mul_exp_eq (polar_repr _)

/-- Adjoint/inverse of `squeezeOp z` is `squeezeOp (-z)`. -/
@[simp] theorem squeezeOp_symm (z : ℂ) : (squeezeOp z).symm = squeezeOp (-z) := by
  rw [squeezeOp_def, squeezePolarOp_symm, squeezeOp_def]
  exact squeezePolarOp_eq_of_mul_exp_eq
    (by rw [Complex.ofReal_neg, neg_mul, polar_repr, polar_repr])

/-- One-parameter composition law:
`squeezeOp (s * z) (squeezeOp (t * z) Ψ) = squeezeOp ((s + t) * z) Ψ`. -/
theorem squeezeOp_smul_add (s t : ℝ) (z : ℂ) (Ψ : SymFock ℂ) :
    squeezeOp ((s : ℂ) * z) (squeezeOp ((t : ℂ) * z) Ψ) =
      squeezeOp (((s + t : ℝ) : ℂ) * z) Ψ := by
  have hmul : ∀ u : ℝ, (u : ℂ) * z = ((u * ‖z‖ : ℝ) : ℂ) *
      Complex.exp (Complex.I * Complex.arg z) := fun u ↦ by
    conv_lhs => rw [← polar_repr z]
    push_cast; ring
  rw [hmul s, hmul t, hmul (s + t), squeezeOp_polar, squeezeOp_polar, squeezeOp_polar,
    squeezePolarOp_comp, ← add_mul]

/-- Strongly continuous unitary squeezing group $t \mapsto S(tz)$ on `SymFock ℂ`. -/
def squeezeGroup (z : ℂ) :
    @TauCeti.Semigroups.StronglyContinuousGroup (SymFock ℂ) _ NormedSpace.complexToReal :=
  squeezePolarGroup ‖z‖ (Complex.arg z)

/-- Application formula for `squeezeGroup`. -/
theorem squeezeGroup_apply (z : ℂ) (t : ℝ) (Ψ : SymFock ℂ) :
    squeezeGroup z t Ψ = squeezeOp ((t : ℂ) * z) Ψ := by
  change squeezePolarOp (t * ‖z‖) (Complex.arg z) Ψ = _
  rw [← squeezeOp_polar (t * ‖z‖) (Complex.arg z)]; congr 2; push_cast; rw [mul_assoc, polar_repr]

/-- `squeezeGroup z` is a strongly continuous unitary group. -/
theorem isUnitary_squeezeGroup (z : ℂ) : (squeezeGroup z).IsUnitary :=
  isUnitary_squeezePolarGroup ‖z‖ (Complex.arg z)

/-- `(numberOp (H := ℂ)).domain` lies in the complex generator domain of `squeezeGroup z`. -/
theorem numberOp_domain_le_squeezeGroup_complexDomain (z : ℂ) :
    (numberOp (H := ℂ)).domain ≤ (squeezeGroup z).complexDomain (isUnitary_squeezeGroup z) :=
  numberOp_domain_le_squeezePolarGroup_complexDomain ‖z‖ (Complex.arg z)

/-- Differential equation along `t ↦ S(t z) Ψ` for `Ψ ∈ numberOp.domain`. -/
theorem hasDerivAt_squeezeOp_line (z : ℂ) (Ψ : (numberOp (H := ℂ)).domain) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ squeezeOp ((t : ℂ) * z) (Ψ : SymFock ℂ))
      (squeezeOp ((t₀ : ℂ) * z) ((1 / 2 : ℂ) • (conj z • annihilOp (1 : ℂ)
              ⟨annihilOp (1 : ℂ) ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain Ψ.property⟩,
                annihilOp_mem_numberOpSqrt_domain (1 : ℂ) Ψ.property⟩ -
            z • createOp (1 : ℂ)
              ⟨createOp (1 : ℂ) ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain Ψ.property⟩,
                createOp_mem_numberOpSqrt_domain (1 : ℂ) Ψ.property⟩))) t₀ := by
  have h0 : HasDerivAt (fun h : ℝ ↦ squeezeOp ((h : ℂ) * z) (Ψ : SymFock ℂ))
      (squeezeGenVec z Ψ) 0 := by
    have hp := hasDerivAt_squeezePolarOp_zero ‖z‖ (Complex.arg z) Ψ; rw [polar_repr] at hp
    refine hp.congr_of_eventuallyEq (Eventually.of_forall fun h ↦ ?_)
    change squeezeOp ((h : ℂ) * z) (Ψ : SymFock ℂ) = squeezePolarOp (h * ‖z‖) (Complex.arg z) Ψ
    rw [← squeezeOp_polar (h * ‖z‖) (Complex.arg z)]; congr 2; push_cast; rw [mul_assoc, polar_repr]
  let L := (squeezeOp ((t₀ : ℂ) * z)).toContinuousLinearEquiv.toContinuousLinearMap
  have hL : ∀ X : SymFock ℂ, (L.restrictScalars ℝ) X = squeezeOp ((t₀ : ℂ) * z) X := fun _ ↦ rfl
  refine (((L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t₀ (h0.scomp_of_eq t₀
    ((hasDerivAt_id' t₀).sub_const t₀) (sub_self t₀).symm)).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ ?_)).congr_deriv (by rw [one_smul, hL]; rfl)
  dsimp only [Function.comp_def]; rw [hL, squeezeOp_smul_add, add_sub_cancel]

/-- Complex generator of `squeezeGroup z` on `(numberOp (H := ℂ)).domain`:
`A_C Ψ = (1/2) (z̄ a² Ψ - z (a†)² Ψ)`. -/
theorem squeezeGroup_complexGenerator_apply (z : ℂ) (Ψ : (numberOp (H := ℂ)).domain) :
    (squeezeGroup z).complexGenerator (isUnitary_squeezeGroup z)
        ⟨Ψ, by rw [(squeezeGroup z).complexGenerator_domain]
               exact numberOp_domain_le_squeezeGroup_complexDomain z Ψ.property⟩ =
      (1 / 2 : ℂ) • (conj z • annihilOp (1 : ℂ)
            ⟨annihilOp (1 : ℂ) ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain Ψ.property⟩,
              annihilOp_mem_numberOpSqrt_domain (1 : ℂ) Ψ.property⟩ -
          z • createOp (1 : ℂ)
            ⟨createOp (1 : ℂ) ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain Ψ.property⟩,
              createOp_mem_numberOpSqrt_domain (1 : ℂ) Ψ.property⟩) := by
  have hg := squeezePolarGroup_complexGenerator_apply ‖z‖ (Complex.arg z) Ψ; rwa [polar_repr] at hg

/-- Stone generator of `squeezeGroup z` on `(numberOp (H := ℂ)).domain`:
`H(z) Ψ = (i/2) (z (a†)² Ψ - z̄ a² Ψ)`, satisfying `S(t z) = exp(t · i H(z))`. -/
theorem squeezeGroup_stoneGenerator_apply (z : ℂ) (Ψ : (numberOp (H := ℂ)).domain) :
    (squeezeGroup z).stoneGenerator (isUnitary_squeezeGroup z)
        ⟨Ψ, by rw [(squeezeGroup z).stoneGenerator_domain]
               exact numberOp_domain_le_squeezeGroup_complexDomain z Ψ.property⟩ =
      (Complex.I / 2 : ℂ) • (z • createOp (1 : ℂ)
            ⟨createOp (1 : ℂ) ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain Ψ.property⟩,
              createOp_mem_numberOpSqrt_domain (1 : ℂ) Ψ.property⟩ -
          conj z • annihilOp (1 : ℂ)
            ⟨annihilOp (1 : ℂ) ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain Ψ.property⟩,
              annihilOp_mem_numberOpSqrt_domain (1 : ℂ) Ψ.property⟩) := by
  rw [(squeezeGroup z).stoneGenerator_apply (isUnitary_squeezeGroup z)]
  have hsub : (⟨(Ψ : SymFock ℂ), by
      rw [(squeezeGroup z).complexGenerator_domain (isUnitary_squeezeGroup z)]
      exact numberOp_domain_le_squeezeGroup_complexDomain z Ψ.property⟩ :
      ((squeezeGroup z).complexGenerator (isUnitary_squeezeGroup z)).domain) =
      ⟨Ψ, by rw [(squeezeGroup z).complexGenerator_domain]
             exact numberOp_domain_le_squeezeGroup_complexDomain z Ψ.property⟩ := rfl
  rw [hsub, squeezeGroup_complexGenerator_apply z Ψ, smul_smul,
    show (-Complex.I) * (1 / 2 : ℂ) = -(Complex.I / 2 : ℂ) by ring, neg_smul, ← smul_neg, neg_sub]

/-- The Stone generator of `squeezeGroup z` is self-adjoint on `SymFock ℂ`. -/
theorem isSelfAdjoint_squeezeGroup_stoneGenerator (z : ℂ) :
    IsSelfAdjoint ((squeezeGroup z).stoneGenerator (isUnitary_squeezeGroup z)) :=
  (squeezeGroup z).isSelfAdjoint_stoneGenerator (isUnitary_squeezeGroup z)

/-! ### 5. Bogoliubov Identities for `squeezeOp` and Non-Vacuity Witnesses -/

/-- `squeezeOp z` preserves `(numberOpSqrt (H := ℂ)).domain`. -/
theorem squeezeOp_mem_numberOpSqrt_domain (z : ℂ) {Ψ : SymFock ℂ}
    (hΨ : Ψ ∈ (numberOpSqrt (H := ℂ)).domain) : squeezeOp z Ψ ∈ (numberOpSqrt (H := ℂ)).domain :=
  squeezePolarOp_mem_numberOpSqrt_domain ‖z‖ (Complex.arg z) hΨ

/-- `squeezeOp z` preserves `(numberOp (H := ℂ)).domain`. -/
theorem squeezeOp_mem_numberOp_domain (z : ℂ) {Ψ : SymFock ℂ}
    (hΨ : Ψ ∈ (numberOp (H := ℂ)).domain) : squeezeOp z Ψ ∈ (numberOp (H := ℂ)).domain :=
  squeezePolarOp_mem_numberOp_domain ‖z‖ (Complex.arg z) hΨ

/-- Bogoliubov identity for annihilation under `squeezeOp z`:
`S(z)⁻¹ a S(z) = cosh ‖z‖ · a - sinh ‖z‖ · e^{i arg z} · a†`. -/
theorem squeezeOp_symm_annihilOp_squeezeOp (z : ℂ) (Ψ : (numberOpSqrt (H := ℂ)).domain) :
    (squeezeOp z).symm (annihilOp (1 : ℂ)
      ⟨squeezeOp z Ψ, squeezeOp_mem_numberOpSqrt_domain z Ψ.property⟩) =
      (Real.cosh ‖z‖ : ℂ) • annihilOp (1 : ℂ) Ψ -
        ((Real.sinh ‖z‖ : ℂ) * Complex.exp (Complex.I * Complex.arg z)) • createOp (1 : ℂ) Ψ :=
  squeezePolarOp_symm_annihilOp_squeezePolarOp ‖z‖ (Complex.arg z) Ψ

/-- Bogoliubov identity for creation under `squeezeOp z`:
`S(z)⁻¹ a† S(z) = cosh ‖z‖ · a† - sinh ‖z‖ · e^{-i arg z} · a`. -/
theorem squeezeOp_symm_createOp_squeezeOp (z : ℂ) (Ψ : (numberOpSqrt (H := ℂ)).domain) :
    (squeezeOp z).symm (createOp (1 : ℂ)
      ⟨squeezeOp z Ψ, squeezeOp_mem_numberOpSqrt_domain z Ψ.property⟩) =
      (Real.cosh ‖z‖ : ℂ) • createOp (1 : ℂ) Ψ -
        ((Real.sinh ‖z‖ : ℂ) * Complex.exp (-Complex.I * Complex.arg z)) • annihilOp (1 : ℂ) Ψ :=
  squeezePolarOp_symm_createOp_squeezePolarOp ‖z‖ (Complex.arg z) Ψ

private theorem annihilOp_eq_of_equiv {E F : SymFock ℂ ≃ₗᵢ[ℂ] SymFock ℂ}
    (Ψ : (numberOpSqrt (H := ℂ)).domain) {hE : E (Ψ : SymFock ℂ) ∈ (numberOpSqrt (H := ℂ)).domain}
    {hF : F (Ψ : SymFock ℂ) ∈ (numberOpSqrt (H := ℂ)).domain} (h : E = F) :
    E.symm (annihilOp (1 : ℂ) ⟨E Ψ, hE⟩) = F.symm (annihilOp (1 : ℂ) ⟨F Ψ, hF⟩) := by subst h; rfl

private theorem createOp_eq_of_equiv {E F : SymFock ℂ ≃ₗᵢ[ℂ] SymFock ℂ}
    (Ψ : (numberOpSqrt (H := ℂ)).domain) {hE : E (Ψ : SymFock ℂ) ∈ (numberOpSqrt (H := ℂ)).domain}
    {hF : F (Ψ : SymFock ℂ) ∈ (numberOpSqrt (H := ℂ)).domain} (h : E = F) :
    E.symm (createOp (1 : ℂ) ⟨E Ψ, hE⟩) = F.symm (createOp (1 : ℂ) ⟨F Ψ, hF⟩) := by subst h; rfl

/-- Polar Bogoliubov identity for annihilation under `squeezeOp (r * e^{iφ})`. -/
theorem squeezeOp_symm_annihilOp_squeezeOp_polar (r φ : ℝ)
    (Ψ : (numberOpSqrt (H := ℂ)).domain) :
    (squeezeOp ((r : ℂ) * Complex.exp (Complex.I * φ))).symm
      (annihilOp (1 : ℂ) ⟨squeezeOp ((r : ℂ) * Complex.exp (Complex.I * φ)) Ψ,
        squeezeOp_mem_numberOpSqrt_domain _ Ψ.property⟩) =
      (Real.cosh r : ℂ) • annihilOp (1 : ℂ) Ψ -
        ((Real.sinh r : ℂ) * Complex.exp (Complex.I * φ)) • createOp (1 : ℂ) Ψ :=
  (annihilOp_eq_of_equiv Ψ (squeezeOp_polar r φ)).trans
    (squeezePolarOp_symm_annihilOp_squeezePolarOp r φ Ψ)

/-- Polar Bogoliubov identity for creation under `squeezeOp (r * e^{iφ})`. -/
theorem squeezeOp_symm_createOp_squeezeOp_polar (r φ : ℝ)
    (Ψ : (numberOpSqrt (H := ℂ)).domain) :
    (squeezeOp ((r : ℂ) * Complex.exp (Complex.I * φ))).symm
      (createOp (1 : ℂ) ⟨squeezeOp ((r : ℂ) * Complex.exp (Complex.I * φ)) Ψ,
        squeezeOp_mem_numberOpSqrt_domain _ Ψ.property⟩) =
      (Real.cosh r : ℂ) • createOp (1 : ℂ) Ψ -
        ((Real.sinh r : ℂ) * Complex.exp (-Complex.I * φ)) • annihilOp (1 : ℂ) Ψ :=
  (createOp_eq_of_equiv Ψ (squeezeOp_polar r φ)).trans
    (squeezePolarOp_symm_createOp_squeezePolarOp r φ Ψ)

/-- Bogoliubov identity for annihilation when $z \neq 0$:
`S(z)⁻¹ a S(z) = cosh ‖z‖ · a - sinh ‖z‖ · (z / ‖z‖) · a†`. -/
theorem squeezeOp_symm_annihilOp_squeezeOp_of_ne_zero {z : ℂ} (hz : z ≠ 0)
    (Ψ : (numberOpSqrt (H := ℂ)).domain) :
    (squeezeOp z).symm (annihilOp (1 : ℂ)
      ⟨squeezeOp z Ψ, squeezeOp_mem_numberOpSqrt_domain z Ψ.property⟩) =
      (Real.cosh ‖z‖ : ℂ) • annihilOp (1 : ℂ) Ψ -
        ((Real.sinh ‖z‖ : ℂ) * (z / (‖z‖ : ℂ))) • createOp (1 : ℂ) Ψ := by
  have hexp : Complex.exp (Complex.I * Complex.arg z) = z / (‖z‖ : ℂ) := by
    rw [eq_div_iff (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)), mul_comm, polar_repr]
  simpa only [hexp] using squeezeOp_symm_annihilOp_squeezeOp z Ψ

/-- Bogoliubov identity for creation when $z \neq 0$:
`S(z)⁻¹ a† S(z) = cosh ‖z‖ · a† - sinh ‖z‖ · (z̄ / ‖z‖) · a`. -/
theorem squeezeOp_symm_createOp_squeezeOp_of_ne_zero {z : ℂ} (hz : z ≠ 0)
    (Ψ : (numberOpSqrt (H := ℂ)).domain) :
    (squeezeOp z).symm (createOp (1 : ℂ)
      ⟨squeezeOp z Ψ, squeezeOp_mem_numberOpSqrt_domain z Ψ.property⟩) =
      (Real.cosh ‖z‖ : ℂ) • createOp (1 : ℂ) Ψ -
        ((Real.sinh ‖z‖ : ℂ) * (conj z / (‖z‖ : ℂ))) • annihilOp (1 : ℂ) Ψ := by
  have hexp : Complex.exp (-Complex.I * Complex.arg z) = conj z / (‖z‖ : ℂ) := by
    rw [show -Complex.I * (Complex.arg z : ℂ) = conj (Complex.I * Complex.arg z) by
      simp [Complex.conj_I, neg_mul], Complex.exp_conj,
      eq_div_iff (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)), mul_comm]
    simpa only [map_mul, Complex.conj_ofReal] using congrArg (starRingEnd ℂ) (polar_repr z)
  simpa only [hexp] using squeezeOp_symm_createOp_squeezeOp z Ψ

private theorem squeezeOp_real_vacuum_ne_vacuum {r : ℝ} (hr : r ≠ 0) :
    squeezeOp (r : ℂ) vacuum ≠ vacuum := by
  intro heq
  have hbog := squeezeOp_symm_annihilOp_squeezeOp_polar r 0
    ⟨vacuum, vacuum_mem_numberOpSqrt_domain⟩
  have h0 : (r : ℂ) * Complex.exp (Complex.I * (0 : ℝ)) = (r : ℂ) := by simp
  have ha := (annihilOp_congr
      (squeezeOp_mem_numberOpSqrt_domain ((r : ℂ) * Complex.exp (Complex.I * (0 : ℝ)))
        vacuum_mem_numberOpSqrt_domain)
      vacuum_mem_numberOpSqrt_domain (by rw [h0, heq])).trans (annihilOp_vacuum (1 : ℂ))
  have hc : createOp (1 : ℂ) ⟨vacuum, vacuum_mem_numberOpSqrt_domain⟩ = fockNumberVec 1 := by
    simpa using (createOp_congr vacuum_mem_numberOpSqrt_domain
      (fockNumberVec_mem_numberOpSqrt_domain 0)
      fockNumberVec_zero.symm).trans (createOp_fockNumberVec 0)
  have h1 := congrArg ((Real.cosh r : ℂ) • ·) (annihilOp_vacuum (1 : ℂ)); rw [smul_zero] at h1
  have h2 := congrArg (((Real.sinh r : ℂ) * Complex.exp (Complex.I * (0 : ℝ))) • ·) hc
  rw [ha, map_zero] at hbog
  have hnorm := congrArg norm (hbog.trans ((congrArg₂ (· - ·) h1 h2).trans (zero_sub _)))
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, norm_neg, norm_smul,
    Complex.norm_real, norm_fockNumberVec, mul_one, Real.norm_eq_abs, norm_zero] at hnorm
  exact hr (Real.sinh_eq_zero.mp (abs_eq_zero.mp hnorm.symm))

/-- Non-vacuity witness: squeezing the vacuum by `1` produces a state distinct from `vacuum`. -/
theorem squeezeOp_one_vacuum_ne_vacuum : squeezeOp (1 : ℂ) vacuum ≠ vacuum := by
  simpa only [Complex.ofReal_one] using squeezeOp_real_vacuum_ne_vacuum one_ne_zero

/-- Non-vacuity witness: `S(1) |0⟩ ≠ S(-1) |0⟩`. -/
theorem squeezeOp_one_vacuum_ne_squeezeOp_neg_one_vacuum :
    squeezeOp (1 : ℂ) vacuum ≠ squeezeOp (-1 : ℂ) vacuum := by
  intro heq
  have h := congrArg (squeezeOp (1 : ℂ)) heq
  have hL := squeezeOp_smul_add 1 1 (1 : ℂ) vacuum
  have hR := squeezeOp_smul_add 1 (-1) (1 : ℂ) vacuum
  norm_num at hL hR; rw [hL, hR] at h; exact squeezeOp_real_vacuum_ne_vacuum (by norm_num) h

/-- Non-vacuity witness: the squeezing groups `squeezeGroup 1` and `squeezeGroup I` differ. -/
theorem squeezeGroup_one_ne_squeezeGroup_I : squeezeGroup (1 : ℂ) ≠ squeezeGroup Complex.I := by
  intro heq
  let vac : (numberOp (H := ℂ)).domain := ⟨vacuum, vacuum_mem_numberOp_domain⟩
  have hfun : (fun t : ℝ ↦ squeezeOp ((t : ℂ) * (1 : ℂ)) vacuum) =
      fun t : ℝ ↦ squeezeOp ((t : ℂ) * Complex.I) vacuum := funext fun t ↦ by
    rw [← squeezeGroup_apply (1 : ℂ) t vacuum, ← squeezeGroup_apply Complex.I t vacuum, heq]
  have heqv := (hasDerivAt_squeezeOp_line (1 : ℂ) vac 0).unique
    (hfun ▸ hasDerivAt_squeezeOp_line Complex.I vac 0)
  simp only [Complex.ofReal_zero, zero_mul, squeezeOp_zero, LinearIsometryEquiv.coe_refl, id_eq,
    map_one] at heqv
  have ha2 : annihilOp (1 : ℂ) ⟨annihilOp (1 : ℂ) ⟨vacuum, numberOp_domain_le_numberOpSqrt_domain
      vacuum_mem_numberOp_domain⟩,
      annihilOp_mem_numberOpSqrt_domain (1 : ℂ) vacuum_mem_numberOp_domain⟩ = 0 :=
    (annihilOp_congr (annihilOp_mem_numberOpSqrt_domain (1 : ℂ) vacuum_mem_numberOp_domain)
      (Submodule.zero_mem _) ((annihilOp_congr _ _ rfl).trans
        (annihilOp_vacuum (1 : ℂ)))).trans (annihilOpLinear (1 : ℂ)).map_zero
  have hc2 : createOp (1 : ℂ) ⟨createOp (1 : ℂ) ⟨vacuum, numberOp_domain_le_numberOpSqrt_domain
      vacuum_mem_numberOp_domain⟩,
      createOp_mem_numberOpSqrt_domain (1 : ℂ) vacuum_mem_numberOp_domain⟩ =
      ((Real.sqrt 2 : ℝ) : ℂ) • fockNumberVec 2 := by
    have hc1 : createOp (1 : ℂ) ⟨vacuum, numberOp_domain_le_numberOpSqrt_domain
        vacuum_mem_numberOp_domain⟩ = fockNumberVec 1 := by
      simpa using (createOp_congr _ (fockNumberVec_mem_numberOpSqrt_domain 0)
        fockNumberVec_zero.symm).trans (createOp_fockNumberVec 0)
    simpa [one_add_one_eq_two] using
      (createOp_congr (createOp_mem_numberOpSqrt_domain (1 : ℂ) vacuum_mem_numberOp_domain)
        (fockNumberVec_mem_numberOpSqrt_domain 1) hc1).trans (createOp_fockNumberVec 1)
  rw [ha2, smul_zero, zero_sub, hc2, smul_smul, smul_smul, one_mul] at heqv
  have hin := congrArg (fun X : SymFock ℂ ↦ ⟪fockNumberVec 2, X⟫_ℂ) heqv
  simp only [inner_smul_right, inner_neg_right, inner_sub_right, inner_zero_right,
    inner_fockNumberVec, ↓reduceIte, mul_one] at hin
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have h1I := mul_right_cancel₀ hs2 (by linear_combination -2 * hin :
    (1 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = Complex.I * ((Real.sqrt 2 : ℝ) : ℂ))
  have hre := congrArg Complex.re h1I; norm_num at hre

end SymmetricFock

end
