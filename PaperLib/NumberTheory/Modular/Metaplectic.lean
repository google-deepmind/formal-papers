module

public import PaperLib.GroupTheory.Braid.ModularQuotient
public import PaperLib.NumberTheory.ModularForms.HalfIntegral.Basic
public import PaperLib.NumberTheory.Modular.LevelTwoDomain

import PaperLib.Analysis.Complex.Fuchsian.Sanov
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ModularGroup

/-!
# The Integral Metaplectic Cover $\mathrm{Mp}_2(\mathbb{Z})$ and the Odd Theta Subgroup

Formalization of the integral metaplectic double cover $\mathrm{Mp}_2(\mathbb{Z})$ of
$\mathrm{SL}_2(\mathbb{Z})$ inside `PaperLib.HalfIntegralModular.MetaplecticElem`, its
presentation as a quotient of `TauCeti.BraidGroup 3` and universal lifting property, the index-$3$
odd theta subgroup
$\Gamma_{\mathrm{odd}} = \langle T^2, S \rangle \le \mathrm{Mp}_2(\mathbb{Z})$ with its semidirect
product splitting over a rank-$2$ free Sanov subgroup, and congruence reduction surjectivity.

## Main declarations

- `ModularGroup.Mp2ZSubmonoid`, `ModularGroup.Mp2Z`, `ModularGroup.toSL2Z`,
  `ModularGroup.toSL2Z_surjective`, `ModularGroup.instInvMp2Z`, `ModularGroup.instGroupMp2Z`,
  `ModularGroup.mpS`, `ModularGroup.mpT`, `ModularGroup.mpZ`, `ModularGroup.mpJ`,
  `ModularGroup.mpNeg`, `ModularGroup.ker_toSL2Z_eq_zpowers_mpJ`, `ModularGroup.mpJ_ne_one`,
  `ModularGroup.mpJ_sq`, `ModularGroup.mpS_pow_eight`, `ModularGroup.mpZ_mem_center`,
  `ModularGroup.mpJ_mem_center`, `ModularGroup.mpS_sq`, `ModularGroup.closure_mpS_mpT`.
- `ModularGroup.braid3ToMp2Z`, `ModularGroup.braid3QuotientEquivMp2Z`,
  `ModularGroup.Mp2Z.lift`, `ModularGroup.Mp2Z.hom_ext`.
- `ModularGroup.gammaOdd`, `ModularGroup.gammaOdd_eq_comap_GammaTheta`,
  `ModularGroup.gammaOdd_left_coset_decomp`, `ModularGroup.gammaOddQuotientEquivFinThree`,
  `ModularGroup.index_gammaOdd`, `ModularGroup.sanovGensMp2Z`, `ModularGroup.sanovLiftMp2Z`,
  `ModularGroup.sanovSubgroupMp2Z`, `ModularGroup.sanovLiftMp2Z_injective`,
  `ModularGroup.sanovSubgroupMp2ZEquiv`, `ModularGroup.sanovSubgroupMp2Z_le_gammaOdd`,
  `ModularGroup.gammaOdd_le_normalizer_sanovSubgroupMp2Z`, `ModularGroup.sanovInGammaOdd`,
  `ModularGroup.zpowersInGammaOdd`, `ModularGroup.sanovSubgroupMp2Z_inf_zpowers_mpS`,
  `ModularGroup.sanovSubgroupMp2Z_sup_zpowers_mpS`, `ModularGroup.gammaOddEquivSemidirectProduct`.
- `ModularGroup.toSL2Z_comp_map_intCast_surjective`, `ModularGroup.gammaTwo_eq_closure_generators`,
  `ModularGroup.mpS_mem_gammaOdd`, `ModularGroup.mpT_sq_mem_gammaOdd`,
  `ModularGroup.mpT_notMem_gammaOdd`, `ModularGroup.mpS_mul_mpT_notMem_gammaOdd`,
  `ModularGroup.mpS_notMem_sanovSubgroupMp2Z`, `ModularGroup.mpJ_notMem_sanovSubgroupMp2Z`.

## References

* Shaul Zemel, *Integral Bases and Invariant Vectors for Weil Representations*, arXiv:2106.03247
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Complex PaperLib.HalfIntegralModular Matrix.SpecialLinearGroup TauCeti.ModularGroup
open UpperHalfPlane
open TauCeti (BraidGroup)
open Matrix hiding mul_inv_rev zpow_neg zpow_neg_one zpow_add zpow_mul
open scoped Manifold MatrixGroups

namespace ModularGroup

/-! ### 1. The Integral Metaplectic Cover `Mp2Z` -/

section MetaplecticCover

private lemma mapGL_real_det (M : SL(2, ℤ)) :
    (Matrix.SpecialLinearGroup.mapGL ℝ M).val.det = 1 := by
  rw [← Matrix.GeneralLinearGroup.val_det_apply, Matrix.SpecialLinearGroup.det_mapGL,
    Units.val_one]

private lemma mapGL_real_injective :
    Function.Injective (Matrix.SpecialLinearGroup.mapGL ℝ : SL(2, ℤ) →* GL (Fin 2) ℝ) := by
  intro A B h; ext i j
  have h' := congrArg (fun g : GL (Fin 2) ℝ ↦ (g : Matrix (Fin 2) (Fin 2) ℝ) i j) h
  simp only [Matrix.SpecialLinearGroup.mapGL_coe_matrix, algebraMap_int_eq] at h'
  exact Int.cast_inj.mp h'

private lemma gl_denom_inv (g : GL (Fin 2) ℝ) (hg : 0 < g.val.det) (z : ℍ) :
    UpperHalfPlane.denom g ((g⁻¹ • z : ℍ) : ℂ) * UpperHalfPlane.denom g⁻¹ z = 1 := by
  have h := UpperHalfPlane.denom_cocycle_σ g g⁻¹ z
  have hσ : UpperHalfPlane.σ g⁻¹ = ContinuousAlgEquiv.refl ℝ ℂ := by
    simp only [UpperHalfPlane.σ, map_inv, Units.val_inv_eq_inv_val, inv_pos]
    split_ifs with h0
    · rfl
    · exact absurd (by simpa [Matrix.GeneralLinearGroup.val_det_apply] using hg) h0
  rw [hσ, ContinuousAlgEquiv.refl_apply, mul_inv_cancel] at h; rw [← h]; simp [UpperHalfPlane.denom]

/-- The integral metaplectic submonoid inside `PaperLib.HalfIntegralModular.MetaplecticElem`,
consisting of pairs `(α, φ)` with `α = mapGL ℝ M` for `M : SL(2, ℤ)` and twist scalar `τ = 1`. -/
def Mp2ZSubmonoid : Submonoid PaperLib.HalfIntegralModular.MetaplecticElem where
  carrier := {ξ | ∃ M : SL(2, ℤ), ξ.mat = Matrix.SpecialLinearGroup.mapGL ℝ M ∧ ξ.tau = 1}
  one_mem' := ⟨1, by simp, rfl⟩
  mul_mem' := by rintro ξ₁ ξ₂ ⟨M₁, hm₁, ht₁⟩ ⟨M₂, hm₂, ht₂⟩; exact ⟨M₁ * M₂, by
    simp [hm₁, hm₂], by simp [ht₁, ht₂]⟩

/-- Definitional equation for `ModularGroup.Mp2ZSubmonoid`. -/
theorem Mp2ZSubmonoid_def :
    (Mp2ZSubmonoid : Set PaperLib.HalfIntegralModular.MetaplecticElem) =
      {ξ | ∃ M : SL(2, ℤ), ξ.mat = Matrix.SpecialLinearGroup.mapGL ℝ M ∧ ξ.tau = 1} := rfl

@[simp, grind =] theorem mem_Mp2ZSubmonoid_iff {ξ : PaperLib.HalfIntegralModular.MetaplecticElem} :
    ξ ∈ Mp2ZSubmonoid ↔
      ∃ M : SL(2, ℤ), ξ.mat = Matrix.SpecialLinearGroup.mapGL ℝ M ∧ ξ.tau = 1 := Iff.rfl

/-- The metaplectic double cover `Mp(2, ℤ)` of `SL(2, ℤ)`, realized as `↥Mp2ZSubmonoid`. -/
abbrev Mp2Z : Type := ↥Mp2ZSubmonoid

/-- Extensionality for `Mp2Z`: two metaplectic elements with equal matrix and factor coincide. -/
theorem Mp2Z.ext_of_mat_factor {ξ₁ ξ₂ : Mp2Z} (hm : ξ₁.val.mat = ξ₂.val.mat)
    (hf : ξ₁.val.factor = ξ₂.val.factor) : ξ₁ = ξ₂ :=
  Subtype.ext (MetaplecticElem.ext_of_mat_factor hm hf)

private lemma mapGL_choose (ξ : Mp2Z) :
    Matrix.SpecialLinearGroup.mapGL ℝ (Classical.choose ξ.property) = ξ.val.mat :=
  (Classical.choose_spec ξ.property).1.symm

private lemma tau_eq_one_of_mem_Mp2Z (ξ : Mp2Z) : ξ.val.tau = 1 :=
    (Classical.choose_spec ξ.property).2

/-- Canonical projection homomorphism `Mp2Z →* SL(2, ℤ)`. -/
noncomputable def toSL2Z : Mp2Z →* SL(2, ℤ) where
  toFun ξ := Classical.choose ξ.property
  map_one' := by exact mapGL_real_injective (by rw [mapGL_choose 1]; simp)
  map_mul' ξ₁ ξ₂ := by
    exact mapGL_real_injective
      (by rw [mapGL_choose (ξ₁ * ξ₂), map_mul, mapGL_choose ξ₁, mapGL_choose ξ₂]; rfl)

@[simp, grind =] theorem mapGL_toSL2Z (ξ : Mp2Z) :
    Matrix.SpecialLinearGroup.mapGL ℝ (toSL2Z ξ) = ξ.val.mat := mapGL_choose ξ

/-- Uniqueness characterization of `toSL2Z ξ` from the underlying `GL(2, ℝ)` matrix. -/
theorem toSL2Z_eq_of_mat_eq {ξ : Mp2Z} {M : SL(2, ℤ)}
    (hM : ξ.val.mat = Matrix.SpecialLinearGroup.mapGL ℝ M) : toSL2Z ξ = M :=
  mapGL_real_injective ((mapGL_toSL2Z ξ).trans hM)

/-- Explicit holomorphic inverse on `Mp2Z`, sending `(M, φ)` to `(M⁻¹, z ↦ (φ (M⁻¹ • z))⁻¹)`. -/
noncomputable instance instInvMp2Z : Inv Mp2Z where
  inv ξ :=
    ⟨{ mat := Matrix.SpecialLinearGroup.mapGL ℝ (toSL2Z ξ)⁻¹
       det_pos := by rw [mapGL_real_det]; exact one_pos
       factor := fun z ↦ (ξ.val.factor ((toSL2Z ξ)⁻¹ • z))⁻¹
       holo := by
         have hcomp : MDiff (fun w : ℍ ↦ ξ.val.factor ((toSL2Z ξ)⁻¹ • w)) :=
           ξ.val.holo.comp (UpperHalfPlane.mdifferentiable_smul
             (by rw [Matrix.SpecialLinearGroup.det_mapGL, Units.val_one]; exact one_pos))
         intro z; rw [UpperHalfPlane.mdifferentiableAt_iff]
         exact (UpperHalfPlane.mdifferentiableAt_iff.mp (hcomp z)).inv
           (by simpa [UpperHalfPlane.ofComplex_apply] using ξ.val.factor_ne_zero ((toSL2Z ξ)⁻¹ • z))
       tau := 1, norm_tau := norm_one
       sq_eq := fun z ↦ by
         have hsq := ξ.val.sq_eq ((toSL2Z ξ)⁻¹ • z)
         rw [tau_eq_one_of_mem_Mp2Z ξ, ← mapGL_toSL2Z ξ, mapGL_real_det, Complex.ofReal_one,
           Complex.one_cpow, one_mul, one_mul] at hsq
         have hmul := gl_denom_inv (Matrix.SpecialLinearGroup.mapGL ℝ (toSL2Z ξ))
           (mapGL_real_det (toSL2Z ξ) ▸ one_pos) z
         have hsmul : (Matrix.SpecialLinearGroup.mapGL ℝ (toSL2Z ξ))⁻¹ • z = (toSL2Z ξ)⁻¹ • z := by
           rw [← (Matrix.SpecialLinearGroup.mapGL ℝ).map_inv]; rfl
         rw [hsmul, ← (Matrix.SpecialLinearGroup.mapGL ℝ).map_inv] at hmul
         rw [mapGL_real_det ((toSL2Z ξ)⁻¹), Complex.ofReal_one, Complex.one_cpow, one_mul, one_mul,
           inv_pow, hsq, inv_eq_of_mul_eq_one_right hmul] },
     ⟨(toSL2Z ξ)⁻¹, rfl, rfl⟩⟩

/-- Bundled `DivInvMonoid` instance on `Mp2Z` reusing its `Submonoid` `Monoid` instance. -/
noncomputable instance instDivInvMonoidMp2Z : DivInvMonoid Mp2Z where
  toMonoid := inferInstance
  inv := Inv.inv

/-- Bundled group structure on `Mp2Z` extending its submonoid multiplication with the explicit
holomorphic inverse. -/
noncomputable instance instGroupMp2Z : Group Mp2Z where
  toDivInvMonoid := instDivInvMonoidMp2Z
  inv_mul_cancel ξ := by
    refine Mp2Z.ext_of_mat_factor ?_ ?_
    · change Matrix.SpecialLinearGroup.mapGL ℝ (toSL2Z ξ)⁻¹ * ξ.val.mat = 1
      rw [← mapGL_toSL2Z ξ, ← map_mul, inv_mul_cancel, map_one]
    · ext z; change (ξ.val.factor ((toSL2Z ξ)⁻¹ • (ξ.val.mat • z)))⁻¹ * ξ.val.factor z = 1
      have hsmul : (toSL2Z ξ)⁻¹ • (ξ.val.mat • z) = z := by
        rw [← mapGL_toSL2Z ξ]; exact inv_smul_smul (toSL2Z ξ) z
      rw [hsmul, inv_mul_cancel₀ (ξ.val.factor_ne_zero z)]

@[simp, grind =] theorem mp2Z_one_factor (z : ℍ) : (1 : Mp2Z).val.factor z = 1 := rfl

@[grind =] theorem mp2Z_mul_factor (ξ₁ ξ₂ : Mp2Z) (z : ℍ) :
    (ξ₁ * ξ₂).val.factor z = ξ₁.val.factor (toSL2Z ξ₂ • z) * ξ₂.val.factor z := by
  change ξ₁.val.factor (ξ₂.val.mat • z) * ξ₂.val.factor z = _; rw [← mapGL_toSL2Z ξ₂]; rfl

@[simp, grind =] theorem mp2Z_inv_factor (ξ : Mp2Z) (z : ℍ) :
    (ξ⁻¹ : Mp2Z).val.factor z = (ξ.val.factor ((toSL2Z ξ)⁻¹ • z))⁻¹ := rfl

/-- The canonical lift of `M : SL(2, ℤ)` into `Mp2Z` via
`PaperLib.HalfIntegralModular.metaplecticOfSL`. -/
noncomputable def mpOfSL (M : SL(2, ℤ)) : Mp2Z := ⟨metaplecticOfSL M, ⟨M, rfl, rfl⟩⟩

/-- Definitional equation for `ModularGroup.mpOfSL`. -/
theorem mpOfSL_def (M : SL(2, ℤ)) : mpOfSL M = ⟨metaplecticOfSL M, ⟨M, rfl, rfl⟩⟩ := rfl

@[simp, grind =] theorem toSL2Z_mpOfSL (M : SL(2, ℤ)) : toSL2Z (mpOfSL M) = M :=
  toSL2Z_eq_of_mat_eq rfl

@[simp, grind =] theorem mpOfSL_factor (M : SL(2, ℤ)) (z : ℍ) :
    (mpOfSL M).val.factor z = (UpperHalfPlane.denom M z) ^ (1 / 2 : ℂ) := rfl

/-- The canonical projection `toSL2Z : Mp2Z →* SL(2, ℤ)` is surjective. -/
theorem toSL2Z_surjective : Function.Surjective toSL2Z := fun M ↦ ⟨mpOfSL M, toSL2Z_mpOfSL M⟩

/-- Standard inversion generator `mpS ∈ Mp2Z` lifting `ModularGroup.S`. -/
noncomputable def mpS : Mp2Z := mpOfSL S

/-- Standard translation generator `mpT ∈ Mp2Z` lifting `ModularGroup.T`. -/
noncomputable def mpT : Mp2Z := mpOfSL T

/-- The central lift `mpZ := mpS ^ 2 ∈ Mp2Z` lifting `-1 ∈ SL(2, ℤ)`. -/
noncomputable def mpZ : Mp2Z := mpS ^ 2

/-- The nontrivial kernel generator `mpJ := mpS ^ 4 ∈ Mp2Z` lifting `1 ∈ SL(2, ℤ)`. -/
noncomputable def mpJ : Mp2Z := mpS ^ 4

/-- Definitional equation for `ModularGroup.mpS`. -/
theorem mpS_def : mpS = mpOfSL S := rfl

/-- Definitional equation for `ModularGroup.mpT`. -/
theorem mpT_def : mpT = mpOfSL T := rfl

/-- Definitional equation for `ModularGroup.mpZ`. -/
theorem mpZ_def : mpZ = mpS ^ 2 := rfl

/-- Definitional equation for `ModularGroup.mpJ`. -/
theorem mpJ_def : mpJ = mpS ^ 4 := rfl

/-- Negate the automorphy factor of an element of `Mp2Z`, realizing the deck involution. -/
noncomputable def mpNeg (ξ : Mp2Z) : Mp2Z :=
  ⟨{ mat := ξ.val.mat, det_pos := ξ.val.det_pos, factor := fun z ↦ -(ξ.val.factor z),
     holo := ξ.val.holo.neg, tau := ξ.val.tau, norm_tau := ξ.val.norm_tau,
     sq_eq := fun z ↦ by simpa [neg_sq] using ξ.val.sq_eq z }, ξ.property⟩

/-- Definitional equation for `ModularGroup.mpNeg`. -/
theorem mpNeg_def (ξ : Mp2Z) (z : ℍ) : (mpNeg ξ).val.factor z = -(ξ.val.factor z) := rfl

@[simp, grind =] theorem toSL2Z_mpS : toSL2Z mpS = S := toSL2Z_mpOfSL S

@[simp, grind =] theorem toSL2Z_mpT : toSL2Z mpT = T := toSL2Z_mpOfSL T

@[simp, grind =] theorem toSL2Z_mpZ : toSL2Z mpZ = (-1 : SL(2, ℤ)) := by
  rw [mpZ_def, map_pow, toSL2Z_mpS, S_sq]

@[simp, grind =] theorem toSL2Z_mpJ : toSL2Z mpJ = (1 : SL(2, ℤ)) := by
  rw [mpJ_def, map_pow, toSL2Z_mpS, S_pow_four]

@[simp, grind =] theorem toSL2Z_mpNeg (ξ : Mp2Z) : toSL2Z (mpNeg ξ) = toSL2Z ξ :=
  toSL2Z_eq_of_mat_eq (mapGL_toSL2Z ξ).symm

@[simp, grind =] theorem mpS_factor (z : ℍ) : mpS.val.factor z = (z : ℂ) ^ (1 / 2 : ℂ) := by
  simp [mpS_def, ModularGroup.denom_apply, coe_S]

@[simp, grind =] theorem mpT_factor (z : ℍ) : mpT.val.factor z = 1 := by
  simp [mpT_def, ModularGroup.denom_apply, coe_T]

private lemma arg_mem_Ioo_of_im_pos {w : ℂ} (hw : 0 < w.im) : w.arg ∈ Set.Ioo 0 Real.pi :=
  ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hw.le)
      fun e ↦ by have := Complex.arg_eq_zero_iff.mp e.symm; linarith,
    Complex.arg_lt_pi_iff.mpr (Or.inr hw.ne')⟩

private lemma cpow_half_re_pos_and_im_pos {w : ℂ} (hw : 0 < w.im) :
    0 < (w ^ (1 / 2 : ℂ)).re ∧ 0 < (w ^ (1 / 2 : ℂ)).im := by
  have hw0 : w ≠ 0 := fun h0 ↦ by simp [h0] at hw
  have harg := arg_mem_Ioo_of_im_pos hw
  have hcpow : w ^ (1 / 2 : ℂ) = Real.exp (Real.log ‖w‖ / 2) *
      (Real.cos (w.arg / 2) + Complex.I * Real.sin (w.arg / 2)) := by
    rw [Complex.cpow_def_of_ne_zero hw0]
    have hmul : Complex.log w * (1 / 2 : ℂ) =
        ((Real.log ‖w‖ / 2 : ℝ) : ℂ) + ((w.arg / 2 : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [Complex.log_re, Complex.log_im] <;> ring
    rw [hmul, Complex.exp_add, Complex.exp_ofReal_mul_I, Complex.ofReal_exp]; ring
  rw [hcpow]
  have hcos : 0 < Real.cos (w.arg / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [harg.1, Real.pi_pos], by linarith [harg.2]⟩
  have hsin : 0 < Real.sin (w.arg / 2) :=
    Real.sin_pos_of_mem_Ioo ⟨by linarith [harg.1], by linarith [harg.2, Real.pi_pos]⟩
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
    Complex.add_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero, zero_add,
    one_mul]
  exact ⟨mul_pos (Real.exp_pos _) hcos, mul_pos (Real.exp_pos _) hsin⟩

private lemma cpow_half_sq {w : ℂ} (hw : w ≠ 0) : (w ^ (1 / 2 : ℂ)) ^ 2 = w := by
  rw [sq, ← Complex.cpow_add _ _ hw]; norm_num

/-- On `ℍ`, the automorphy factor of `mpZ = mpS ^ 2` is identically `Complex.I`. -/
@[simp, grind =] theorem mpZ_factor (z : ℍ) : mpZ.val.factor z = Complex.I := by
  rw [show mpZ = mpS * mpS from by rw [mpZ_def, sq], mp2Z_mul_factor, toSL2Z_mpS,
    mpS_factor, mpS_factor]
  set u := ((S • z : ℍ) : ℂ) ^ (1 / 2 : ℂ); set v := (z : ℂ) ^ (1 / 2 : ℂ)
  obtain ⟨hu_re, hu_im⟩ := cpow_half_re_pos_and_im_pos (S • z).im_pos
  obtain ⟨hv_re, hv_im⟩ := cpow_half_re_pos_and_im_pos z.im_pos
  have him : 0 < (u * v).im := by
    rw [Complex.mul_im]; exact add_pos (mul_pos hu_re hv_im) (mul_pos hu_im hv_re)
  have hsq : (u * v) ^ 2 = Complex.I ^ 2 := by
    rw [mul_pow, cpow_half_sq (S • z).ne_zero, cpow_half_sq z.ne_zero,
      UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk, Complex.I_sq]; field_simp [z.ne_zero]
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).resolve_right fun h ↦ by
    rw [h, Complex.neg_im, Complex.I_im] at him; linarith

/-- On `ℍ`, the automorphy factor of `mpJ = mpS ^ 4` is identically `-1`. -/
@[simp, grind =] theorem mpJ_factor (z : ℍ) : mpJ.val.factor z = -1 := by
  rw [show mpJ = mpZ * mpZ from by rw [mpJ_def, mpZ_def, ← pow_add], mp2Z_mul_factor, mpZ_factor,
    mpZ_factor, Complex.I_mul_I]

/-- Positive/negative separation witness: `mpJ ≠ 1` in `Mp2Z`. -/
theorem mpJ_ne_one : mpJ ≠ 1 := fun h ↦ by
  have hf := congrArg (fun ξ : Mp2Z ↦ ξ.val.factor UpperHalfPlane.I) h
  rw [mpJ_factor, mp2Z_one_factor] at hf; norm_num at hf

/-- `mpJ ^ 2 = 1` in `Mp2Z`. -/
@[simp] theorem mpJ_sq : mpJ ^ 2 = 1 := by
  refine Mp2Z.ext_of_mat_factor ?_ ?_
  · rw [← mapGL_toSL2Z (mpJ ^ 2), map_pow, toSL2Z_mpJ, one_pow, map_one]; rfl
  · ext z; rw [sq, mp2Z_mul_factor, mpJ_factor, mpJ_factor, mp2Z_one_factor, neg_one_mul, neg_neg]

/-- `mpS ^ 8 = 1` in `Mp2Z`. -/
@[simp] theorem mpS_pow_eight : mpS ^ 8 = 1 := by
  rw [show (8 : ℕ) = 4 * 2 from rfl, pow_mul, ← mpJ_def, mpJ_sq]

/-- `mpZ` lies in the center of `Mp2Z`. -/
theorem mpZ_mem_center : mpZ ∈ Subgroup.center Mp2Z := by
  rw [Subgroup.mem_center_iff]; intro ξ; refine Mp2Z.ext_of_mat_factor ?_ ?_
  · simp only [← mapGL_toSL2Z, map_mul, toSL2Z_mpZ, mul_neg_one, neg_one_mul]
  · ext z; rw [mp2Z_mul_factor, mp2Z_mul_factor, toSL2Z_mpZ, SL_neg_smul, one_smul, mpZ_factor,
      mpZ_factor, mul_comm]

/-- `mpJ` lies in the center of `Mp2Z`. -/
theorem mpJ_mem_center : mpJ ∈ Subgroup.center Mp2Z := by
  rw [mpJ_def, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, ← mpZ_def]
  exact (Subgroup.center Mp2Z).pow_mem mpZ_mem_center 2

/-- Negating the automorphy factor agrees with left multiplication by `mpJ`. -/
theorem mpNeg_eq_mpJ_mul (ξ : Mp2Z) : mpNeg ξ = mpJ * ξ := by
  refine Mp2Z.ext_of_mat_factor ?_ ?_
  · simp only [← mapGL_toSL2Z, map_mul, toSL2Z_mpNeg, toSL2Z_mpJ, one_mul]
  · ext z; rw [mpNeg_def, mp2Z_mul_factor, mpJ_factor, neg_one_mul]

/-- Negating the automorphy factor agrees with right multiplication by `mpJ`. -/
theorem mpNeg_eq_mul_mpJ (ξ : Mp2Z) : mpNeg ξ = ξ * mpJ := by
  rw [mpNeg_eq_mpJ_mul, Subgroup.mem_center_iff.mp mpJ_mem_center ξ]

/-- The kernel of `toSL2Z : Mp2Z →* SL(2, ℤ)` is the cyclic subgroup generated by `mpJ`. -/
theorem ker_toSL2Z_eq_zpowers_mpJ : toSL2Z.ker = Subgroup.zpowers mpJ := by
  refine le_antisymm ?_ (Subgroup.zpowers_le.mpr (by simp))
  intro ξ hξ; rw [MonoidHom.mem_ker] at hξ
  have hmat : ξ.val.mat = 1 := by rw [← mapGL_toSL2Z ξ, hξ, map_one]
  have hsq : ∀ z : ℍ, ξ.val.factor z = 1 ∨ ξ.val.factor z = -1 := fun z ↦ by
    have h := ξ.val.sq_eq z; rw [tau_eq_one_of_mem_Mp2Z ξ, hmat] at h
    simp only [one_mul, UpperHalfPlane.denom] at h
    have h1 : (1 : GL (Fin 2) ℝ).val.det = 1 := by simp
    rw [h1, Complex.ofReal_one, Complex.one_cpow, one_mul] at h
    have hden : ((1 : GL (Fin 2) ℝ) 1 0 : ℂ) * (z : ℂ) + (1 : GL (Fin 2) ℝ) 1 1 = 1 := by simp
    rw [hden, ← one_pow 2] at h; exact sq_eq_sq_iff_eq_or_eq_neg.mp h
  let U₁ : Set ℍ := {z | 0 < (ξ.val.factor z).re}; let U₂ : Set ℍ := {z | (ξ.val.factor z).re < 0}
  have hcont := Complex.continuous_re.comp ξ.val.holo.continuous
  have hcov : (Set.univ : Set ℍ) ⊆ U₁ ∪ U₂ := fun z _ ↦ by
    rcases hsq z with h1 | h1 <;> [left; right] <;> simp [U₁, U₂, h1]
  have hdisj : (Set.univ : Set ℍ) ∩ (U₁ ∩ U₂) = ∅ := Set.eq_empty_iff_forall_notMem.mpr
    fun z ⟨_, h1, h2⟩ ↦ by dsimp only [U₁, U₂, Set.mem_ofPred_eq] at h1 h2; linarith
  rcases (isPreconnected_iff_subset_of_disjoint.mp isPreconnected_univ) U₁ U₂
      (isOpen_lt continuous_const hcont) (isOpen_lt hcont continuous_const) hcov hdisj with
      hsub | hsub
  · suffices ξ = 1 from this ▸ one_mem _
    exact Mp2Z.ext_of_mat_factor hmat (funext fun z ↦ (hsq z).resolve_right fun h1 ↦ by
      have hz := hsub (Set.mem_univ z); dsimp only [U₁, Set.mem_ofPred_eq] at hz
      rw [h1] at hz; norm_num at hz)
  · suffices ξ = mpJ from this ▸ Subgroup.mem_zpowers mpJ
    refine Mp2Z.ext_of_mat_factor (by rw [hmat, ← mapGL_toSL2Z mpJ, toSL2Z_mpJ, map_one]) ?_
    ext z; rw [mpJ_factor]
    exact (hsq z).resolve_left fun h1 ↦ by
      have hz := hsub (Set.mem_univ z); dsimp only [U₂, Set.mem_ofPred_eq] at hz
      rw [h1] at hz; norm_num at hz

private lemma cpow_half_div_eq_of_im_pos {w₁ w₂ : ℂ} (hw₁ : 0 < w₁.im) (hw₂ : 0 < w₂.im) :
    (w₁ / w₂) ^ (1 / 2 : ℂ) = w₁ ^ (1 / 2 : ℂ) / w₂ ^ (1 / 2 : ℂ) := by
  have hw₁0 : w₁ ≠ 0 := fun h0 ↦ by simp [h0] at hw₁
  have hw₂0 : w₂ ≠ 0 := fun h0 ↦ by simp [h0] at hw₂
  have h1 := arg_mem_Ioo_of_im_pos hw₁; have h2 := arg_mem_Ioo_of_im_pos hw₂
  have hre : 0 < (w₁ ^ (1 / 2 : ℂ) / w₂ ^ (1 / 2 : ℂ)).re := by
    rw [Complex.cpow_def_of_ne_zero hw₁0, Complex.cpow_def_of_ne_zero hw₂0, ← Complex.exp_sub,
      ← sub_mul, Complex.exp_re, show ((Complex.log w₁ - Complex.log w₂) * (1 / 2 : ℂ)).im =
        (w₁.arg - w₂.arg) / 2 by simp [Complex.log_im]; ring]
    exact mul_pos (Real.exp_pos _)
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩)
  have hsq : (w₁ ^ (1 / 2 : ℂ) / w₂ ^ (1 / 2 : ℂ)) ^ 2 = w₁ / w₂ := by
    rw [div_pow, cpow_half_sq hw₁0, cpow_half_sq hw₂0]
  simp only [one_div] at hre hsq ⊢; rw [← hsq]; exact Complex.sq_cpow_two_inv hre

/-- Defining metaplectic relation `mpS ^ 2 = (mpS * mpT) ^ 3` in `Mp2Z`. -/
theorem mpS_sq : mpS ^ 2 = (mpS * mpT) ^ 3 := by
  refine Mp2Z.ext_of_mat_factor ?_ ?_
  · rw [← mapGL_toSL2Z (mpS ^ 2), ← mapGL_toSL2Z ((mpS * mpT) ^ 3)]
    congr 1; rw [map_pow, map_pow, map_mul, toSL2Z_mpS, toSL2Z_mpT, S_sq, ← R_def, R_pow_three]
  · ext z
    have hST_factor (w : ℍ) : (mpS * mpT).val.factor w = ((w : ℂ) + 1) ^ (1 / 2 : ℂ) := by
      rw [mp2Z_mul_factor, mpT_factor, mul_one, toSL2Z_mpT, UpperHalfPlane.modular_T_smul,
        mpS_factor, UpperHalfPlane.coe_vadd]; simp [add_comm]
    conv_rhs =>
      rw [pow_three, mp2Z_mul_factor (mpS * mpT) ((mpS * mpT) * (mpS * mpT)) z,
        mp2Z_mul_factor (mpS * mpT) (mpS * mpT) z, hST_factor, hST_factor, hST_factor]
      simp only [map_mul, toSL2Z_mpS, toSL2Z_mpT]
    have hR1 : (((S * T) • z : ℍ) : ℂ) + 1 = (z : ℂ) / ((z : ℂ) + 1) := by
      have hz1 : 1 + (z : ℂ) ≠ 0 := fun h0 ↦ by
        have := congrArg Complex.im h0; simp at this; linarith [z.im_pos]
      rw [mul_smul, UpperHalfPlane.modular_T_smul, UpperHalfPlane.modular_S_smul,
        UpperHalfPlane.coe_mk, UpperHalfPlane.coe_vadd, Complex.ofReal_one]
      field_simp [hz1]; rw [add_comm 1 (z : ℂ)]
      field_simp [show (z : ℂ) + 1 ≠ 0 by rwa [add_comm]]; ring
    have hRR : ((S * T) * (S * T) : SL(2, ℤ)) 0 0 = -1 ∧
        ((S * T) * (S * T) : SL(2, ℤ)) 0 1 = -1 ∧ ((S * T) * (S * T) : SL(2, ℤ)) 1 0 = 1 ∧
        ((S * T) * (S * T) : SL(2, ℤ)) 1 1 = 0 := by
      simp [coe_mul, coe_S, coe_T, Matrix.mul_apply, Fin.sum_univ_two]
    have hR2 : (((S * T * (S * T)) • z : ℍ) : ℂ) + 1 = ((S • z : ℍ) : ℂ) := by
      have hL : (((S * T * (S * T)) • z : ℍ) : ℂ) = (-(z : ℂ) - 1) / (z : ℂ) := by
        rw [UpperHalfPlane.coe_specialLinearGroup_apply, hRR.1, hRR.2.1, hRR.2.2.1, hRR.2.2.2]
        simp; ring
      rw [hL, show ((S • z : ℍ) : ℂ) = -(z : ℂ)⁻¹ by
        rw [UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk, inv_neg]]
      field_simp [z.ne_zero]; ring
    have him1 : 0 < ((z : ℂ) + 1).im := by simp [z.im_pos]
    have hne : ((z : ℂ) + 1) ^ (1 / 2 : ℂ) ≠ 0 := by
      obtain ⟨hre, _⟩ := cpow_half_re_pos_and_im_pos him1
      exact fun h0 ↦ by rw [h0] at hre; simp at hre
    rw [hR2, hR1, cpow_half_div_eq_of_im_pos z.im_pos him1, ← mpS_factor, div_mul_cancel₀ _ hne,
      show mpS ^ 2 = mpS * mpS from sq mpS, mp2Z_mul_factor, toSL2Z_mpS, mpS_factor, mpS_factor]

/-- `mpS` and `mpT` generate `Mp2Z`. -/
theorem closure_mpS_mpT : Subgroup.closure {mpS, mpT} = ⊤ := by
  refine eq_top_iff.mpr fun ξ _ ↦ ?_; set H : Subgroup Mp2Z := Subgroup.closure {mpS, mpT}
  have hS : mpS ∈ H := Subgroup.subset_closure (by simp)
  have hT : mpT ∈ H := Subgroup.subset_closure (by simp)
  have hmap : H.map toSL2Z = ⊤ := by
    rw [eq_top_iff, ← _root_.SpecialLinearGroup.SL2Z_generators, Subgroup.closure_le]
    rintro _ (rfl | rfl) <;> [exact ⟨mpS, hS, toSL2Z_mpS⟩; exact ⟨mpT, hT, toSL2Z_mpT⟩]
  obtain ⟨η, hη, hη_eq⟩ := Subgroup.mem_map.mp (hmap ▸ Subgroup.mem_top (toSL2Z ξ))
  have hker : η⁻¹ * ξ ∈ toSL2Z.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hη_eq, inv_mul_cancel]
  rw [ker_toSL2Z_eq_zpowers_mpJ] at hker
  exact (mul_inv_cancel_left η ξ) ▸
    H.mul_mem hη ((Subgroup.zpowers_le.mpr (mpJ_def ▸ H.pow_mem hS 4)) hker)

/-! ### 2. Braid Group Presentation and Universal Property of `Mp2Z` -/

private lemma braid_rel_of_sq_eq_cube {G : Type*} [Group G] {s t : G} (hst : s ^ 2 = (s * t) ^ 3) :
    t * (s * t * s⁻¹) * t = s⁻¹ ∧ (s * t * s⁻¹) * t * (s * t * s⁻¹) = s⁻¹ := by
  have hz_st : s ^ 2 * (s * t) = (s * t) * s ^ 2 := by rw [hst, ← pow_succ, ← pow_succ']
  have hz_s : s ^ 2 * s = s * s ^ 2 := by rw [← pow_succ, ← pow_succ']
  have hz_t : s ^ 2 * t = t * s ^ 2 := mul_left_cancel (a := s) <| by
    rw [← mul_assoc, ← hz_s, mul_assoc, hz_st, mul_assoc]
  have hzt : (s ^ 2)⁻¹ * t = t * (s ^ 2)⁻¹ := (Commute.inv_left hz_t).eq
  have hzs : (s ^ 2)⁻¹ * s = s * (s ^ 2)⁻¹ := (Commute.inv_left hz_s).eq
  have hsinv : s⁻¹ = s * (s ^ 2)⁻¹ := by
    rw [sq, _root_.mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
  have hcube : t * s * t * s * t = s := mul_left_cancel (a := s) <| by
    simpa [pow_three, mul_assoc, sq] using hst.symm
  refine ⟨?_, ?_⟩
  · rw [hsinv]; calc t * (s * t * (s * (s ^ 2)⁻¹)) * t
        = t * s * t * s * ((s ^ 2)⁻¹ * t) := by simp only [mul_assoc]
      _ = (t * s * t * s * t) * (s ^ 2)⁻¹ := by rw [hzt]; simp only [mul_assoc]
      _ = s * (s ^ 2)⁻¹ := by rw [hcube]
  · rw [hsinv]; calc (s * t * (s * (s ^ 2)⁻¹)) * t * (s * t * (s * (s ^ 2)⁻¹))
        = s * t * s * ((s ^ 2)⁻¹ * t) * s * t * s * (s ^ 2)⁻¹ := by simp only [mul_assoc]
      _ = s * t * s * t * ((s ^ 2)⁻¹ * s) * t * s * (s ^ 2)⁻¹ := by rw [hzt]; simp only [mul_assoc]
      _ = s * t * s * t * s * ((s ^ 2)⁻¹ * t) * s * (s ^ 2)⁻¹ := by rw [hzs]; simp only [mul_assoc]
      _ = s * t * s * t * s * t * ((s ^ 2)⁻¹ * s) * (s ^ 2)⁻¹ := by rw [hzt]; simp only [mul_assoc]
      _ = (s * t) ^ 3 * s * ((s ^ 2)⁻¹ * (s ^ 2)⁻¹) := by rw [hzs, pow_three]; simp only [mul_assoc]
      _ = s * (s ^ 2)⁻¹ := by rw [← hst, hz_s, mul_assoc s, ← mul_assoc (s ^ 2), mul_inv_cancel,
          one_mul]

/-- Canonical homomorphism `BraidGroup 3 →* Mp2Z` sending `sigma 0 ↦ mpT` and
`sigma 1 ↦ mpS * mpT * mpS⁻¹`. -/
noncomputable def braid3ToMp2Z : BraidGroup 3 →* Mp2Z :=
  BraidGroup.liftBraid3 mpT (mpS * mpT * mpS⁻¹)
    (by have h := braid_rel_of_sq_eq_cube mpS_sq; exact h.1.trans h.2.symm)

/-- Definitional equation for `ModularGroup.braid3ToMp2Z`. -/
theorem braid3ToMp2Z_def : braid3ToMp2Z = BraidGroup.liftBraid3 mpT (mpS * mpT * mpS⁻¹)
    (by have h := braid_rel_of_sq_eq_cube mpS_sq; exact h.1.trans h.2.symm) := rfl

@[simp, grind =] theorem braid3ToMp2Z_sigma_zero :
    braid3ToMp2Z (BraidGroup.sigma (0 : Fin (3 - 1))) = mpT := BraidGroup.liftBraid3_sigma_zero ..

@[simp, grind =] theorem braid3ToMp2Z_sigma_one :
    braid3ToMp2Z (BraidGroup.sigma (1 : Fin (3 - 1))) = mpS * mpT * mpS⁻¹ :=
  BraidGroup.liftBraid3_sigma_one ..

@[simp, grind =] theorem braid3ToMp2Z_halfTwist :
    braid3ToMp2Z (BraidGroup.halfTwist 3) = mpS⁻¹ := by
  rw [BraidGroup.halfTwist_three, map_mul, map_mul, braid3ToMp2Z_sigma_zero,
    braid3ToMp2Z_sigma_one]; exact (braid_rel_of_sq_eq_cube mpS_sq).1

@[simp, grind =] theorem braid3ToMp2Z_fullTwist :
    braid3ToMp2Z (BraidGroup.fullTwist 3) = mpZ⁻¹ := by
  rw [BraidGroup.fullTwist_def, map_pow, braid3ToMp2Z_halfTwist, mpZ_def, inv_pow]

/-- `braid3ToMp2Z` is surjective onto `Mp2Z`. -/
theorem braid3ToMp2Z_surjective : Function.Surjective braid3ToMp2Z := by
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← closure_mpS_mpT, Subgroup.closure_le]
  exact Set.pair_subset ⟨(BraidGroup.halfTwist 3)⁻¹, by simp⟩
    ⟨BraidGroup.sigma (0 : Fin (3 - 1)), braid3ToMp2Z_sigma_zero⟩

private lemma psl_comp_toSL2Z_comp_braid3ToMp2Z :
    (QuotientGroup.mk' (Subgroup.center SL(2, ℤ))).comp (toSL2Z.comp braid3ToMp2Z) =
      BraidGroup.toPSL2Z := by
  refine BraidGroup.hom_ext fun i ↦ ?_; fin_cases i
  · simp [rademacherL_def]
  · simp [rademacherR_def, _root_.mul_inv_rev, coe_S_inv, mul_assoc]

/-- The cyclic subgroup generated by `BraidGroup.fullTwist 3 ^ 4` is normal in `BraidGroup 3`. -/
local instance instNormalZpowersFullTwistPowFour :
    (Subgroup.zpowers (BraidGroup.fullTwist 3 ^ 4)).Normal :=
  Subgroup.normal_of_le_center (Subgroup.zpowers_le.mpr
    ((Subgroup.center (BraidGroup 3)).pow_mem (BraidGroup.fullTwist_mem_center 3) 4))

/-- The kernel of `braid3ToMp2Z` is `Subgroup.zpowers (BraidGroup.fullTwist 3 ^ 4)`. -/
theorem ker_braid3ToMp2Z : braid3ToMp2Z.ker = Subgroup.zpowers (BraidGroup.fullTwist 3 ^ 4) := by
  refine le_antisymm ?_ (Subgroup.zpowers_le.mpr ?_)
  · intro b hb; rw [MonoidHom.mem_ker] at hb
    have hpsl : BraidGroup.toPSL2Z b = 1 := by
      rw [← psl_comp_toSL2Z_comp_braid3ToMp2Z, MonoidHom.comp_apply, MonoidHom.comp_apply, hb,
        map_one, map_one]
    have hb_ft : b ∈ Subgroup.zpowers (BraidGroup.fullTwist 3) := by
      rw [← BraidGroup.ker_toPSL2Z_eq_zpowers_fullTwist]; exact hpsl
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hb_ft
    rw [map_zpow, braid3ToMp2Z_fullTwist, _root_.inv_zpow, inv_eq_one] at hb
    have hSL : (-1 : SL(2, ℤ)) ^ k = 1 := by
      simpa only [map_zpow, toSL2Z_mpZ, map_one] using congrArg toSL2Z hb
    obtain ⟨m, rfl⟩ : 2 ∣ k := by
      obtain ⟨r, rfl | rfl⟩ := Int.even_or_odd' k
      · exact ⟨r, rfl⟩
      · exfalso; rw [_root_.zpow_add_one, _root_.zpow_mul,
          show (-1 : SL(2, ℤ)) ^ (2 : ℤ) = 1 by decide, _root_.one_zpow, one_mul] at hSL
        have h00 := congrArg (fun M : SL(2, ℤ) ↦ M 0 0) hSL; norm_num at h00
    have hmpZ2 : mpZ ^ (2 : ℤ) = mpJ := by
      rw [show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, mpZ_def, mpJ_def, ← pow_mul]
    rw [_root_.zpow_mul, hmpZ2] at hb
    obtain ⟨q, rfl⟩ : 2 ∣ m := by
      obtain ⟨q, rfl | rfl⟩ := Int.even_or_odd' m
      · exact ⟨q, rfl⟩
      · exfalso; rw [_root_.zpow_add_one, _root_.zpow_mul,
          show mpJ ^ (2 : ℤ) = 1 by simp, _root_.one_zpow, one_mul] at hb
        exact mpJ_ne_one hb
    refine ⟨q, ?_⟩
    change (BraidGroup.fullTwist 3 ^ 4) ^ q = BraidGroup.fullTwist 3 ^ (2 * (2 * q))
    rw [← zpow_natCast, ← _root_.zpow_mul]; congr 1; ring
  · rw [MonoidHom.mem_ker, map_pow, braid3ToMp2Z_fullTwist, inv_pow, mpZ_def, ← pow_mul,
      mpS_pow_eight, inv_one]

/-- Canonical isomorphism `BraidGroup 3 ⧸ Subgroup.zpowers (BraidGroup.fullTwist 3 ^ 4) ≃* Mp2Z`. -/
noncomputable def braid3QuotientEquivMp2Z :
    BraidGroup 3 ⧸ Subgroup.zpowers (BraidGroup.fullTwist 3 ^ 4) ≃* Mp2Z :=
  (QuotientGroup.quotientMulEquivOfEq ker_braid3ToMp2Z.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective braid3ToMp2Z braid3ToMp2Z_surjective)

/-- Definitional equation for `ModularGroup.braid3QuotientEquivMp2Z`. -/
theorem braid3QuotientEquivMp2Z_def : braid3QuotientEquivMp2Z =
    (QuotientGroup.quotientMulEquivOfEq ker_braid3ToMp2Z.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective braid3ToMp2Z braid3ToMp2Z_surjective) := rfl

@[simp, grind =] theorem braid3QuotientEquivMp2Z_mk (b : BraidGroup 3) :
    braid3QuotientEquivMp2Z (QuotientGroup.mk b) = braid3ToMp2Z b := rfl

@[simp, grind =] theorem braid3QuotientEquivMp2Z_symm_mpT :
    braid3QuotientEquivMp2Z.symm mpT = QuotientGroup.mk (BraidGroup.sigma (0 : Fin (3 - 1))) :=
  braid3QuotientEquivMp2Z.injective (by simp)

@[simp, grind =] theorem braid3QuotientEquivMp2Z_symm_mpS :
    braid3QuotientEquivMp2Z.symm mpS = QuotientGroup.mk (BraidGroup.halfTwist 3)⁻¹ :=
  braid3QuotientEquivMp2Z.injective (by simp)

/-- Universal property of `Mp2Z`: any pair `(s, t)` in a group `G` satisfying `s ^ 2 = (s * t) ^ 3`
and `s ^ 8 = 1` induces a group homomorphism `Mp2Z →* G` sending `mpS ↦ s` and `mpT ↦ t`. -/
noncomputable def Mp2Z.lift {G : Type*} [Group G] (s t : G) (hst : s ^ 2 = (s * t) ^ 3)
    (hs8 : s ^ 8 = 1) : Mp2Z →* G :=
  let φB : BraidGroup 3 →* G := BraidGroup.liftBraid3 t (s * t * s⁻¹)
    (by have h := braid_rel_of_sq_eq_cube hst; exact h.1.trans h.2.symm)
  have hker : Subgroup.zpowers (BraidGroup.fullTwist 3 ^ 4) ≤ φB.ker :=
    Subgroup.zpowers_le.mpr <| by
      rw [MonoidHom.mem_ker, map_pow, BraidGroup.fullTwist_def, map_pow,
        BraidGroup.halfTwist_three, map_mul, map_mul]
      simp only [φB, BraidGroup.liftBraid3_sigma_zero, BraidGroup.liftBraid3_sigma_one,
        (braid_rel_of_sq_eq_cube hst).1]
      rw [inv_pow, inv_pow, ← pow_mul, show 2 * 4 = 8 from rfl, hs8, inv_one]
  (QuotientGroup.lift (Subgroup.zpowers (BraidGroup.fullTwist 3 ^ 4)) φB hker).comp
    braid3QuotientEquivMp2Z.symm.toMonoidHom

@[simp, grind =] theorem Mp2Z.lift_mpS {G : Type*} [Group G] (s t : G)
    (hst : s ^ 2 = (s * t) ^ 3) (hs8 : s ^ 8 = 1) : Mp2Z.lift s t hst hs8 mpS = s := by
  simp only [Mp2Z.lift, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    braid3QuotientEquivMp2Z_symm_mpS, QuotientGroup.lift_mk, map_inv, BraidGroup.halfTwist_three,
    map_mul, BraidGroup.liftBraid3_sigma_zero, BraidGroup.liftBraid3_sigma_one]
  rw [(braid_rel_of_sq_eq_cube hst).1, inv_inv]

@[simp, grind =] theorem Mp2Z.lift_mpT {G : Type*} [Group G] (s t : G)
    (hst : s ^ 2 = (s * t) ^ 3) (hs8 : s ^ 8 = 1) : Mp2Z.lift s t hst hs8 mpT = t := by
  simp [Mp2Z.lift]

/-- Extensionality for homomorphisms out of `Mp2Z` on the generators `mpS` and `mpT`. -/
theorem Mp2Z.hom_ext {G : Type*} [Group G] {f g : Mp2Z →* G}
    (hS : f mpS = g mpS) (hT : f mpT = g mpT) : f = g :=
  MonoidHom.eq_of_eqOn_dense closure_mpS_mpT (by rintro _ (rfl | rfl) <;> assumption)

end MetaplecticCover

/-! ### 3. The Index-$3$ Subgroup `gammaOdd` and Semidirect Product Decomposition -/

section GammaOddSection

/-- The odd theta subgroup `Γ_odd := ⟨mpT ^ 2, mpS⟩ ≤ Mp2Z`. -/
noncomputable def gammaOdd : Subgroup Mp2Z := Subgroup.closure {mpT ^ 2, mpS}

/-- Definitional equation for `ModularGroup.gammaOdd`. -/
theorem gammaOdd_def : gammaOdd = Subgroup.closure {mpT ^ 2, mpS} := rfl

private lemma T_sq_mem_gammaTwo : T ^ (2 : ℤ) ∈ CongruenceSubgroup.Gamma 2 := by
  simpa using CongruenceSubgroup.ModularGroup_T_pow_mem_Gamma 2 2 dvd_rfl

private lemma exists_sign_two_mul_add_natAbs_lt {x y : ℤ} (hx : x ≠ 0)
    (hy : x.natAbs < y.natAbs) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ (y + 2 * ε * x).natAbs < y.natAbs := by
  by_cases h : (0 < x ∧ 0 < y) ∨ (x < 0 ∧ y < 0)
  · refine ⟨-1, .inr rfl, ?_⟩; rcases h with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  · refine ⟨1, .inl rfl, ?_⟩; omega

private lemma sl_mul_col0 {a b c d : ℤ} {B A : SL(2, ℤ)}
    (hB : B 0 0 = a ∧ B 0 1 = b ∧ B 1 0 = c ∧ B 1 1 = d) :
    (B * A) 0 0 = a * A 0 0 + b * A 1 0 ∧ (B * A) 1 0 = c * A 0 0 + d * A 1 0 := by
  simp only [coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hB.1, hB.2.1, hB.2.2.1, hB.2.2.2]
  exact ⟨trivial, trivial⟩

/-- The principal congruence subgroup `CongruenceSubgroup.Gamma 2` is generated by
`{T ^ 2, lowerShearTwo, (-1 : SL(2, ℤ))}`. -/
theorem gammaTwo_eq_closure_generators :
    CongruenceSubgroup.Gamma 2 =
      Subgroup.closure {T ^ 2, lowerShearTwo, (-1 : SL(2, ℤ))} := by
  refine le_antisymm ?_ ?_
  · let H : Subgroup SL(2, ℤ) := Subgroup.closure {T ^ 2, lowerShearTwo, (-1 : SL(2, ℤ))}
    have hT2 : T ^ 2 ∈ H := Subgroup.subset_closure (by simp)
    have hT2z : T ^ (2 : ℤ) ∈ H := by simpa using hT2
    have hB : lowerShearTwo ∈ H := Subgroup.subset_closure (by simp)
    have hneg : (-1 : SL(2, ℤ)) ∈ H := Subgroup.subset_closure (by simp)
    have hB_e : lowerShearTwo 0 0 = 1 ∧ lowerShearTwo 0 1 = 0 ∧
        lowerShearTwo 1 0 = 2 ∧ lowerShearTwo 1 1 = 1 := by simp [coe_lowerShearTwo]
    have hBinv_e : lowerShearTwo⁻¹ 0 0 = 1 ∧ lowerShearTwo⁻¹ 0 1 = 0 ∧
        lowerShearTwo⁻¹ 1 0 = -2 ∧ lowerShearTwo⁻¹ 1 1 = 1 := by
      rw [lowerShearTwo_inv_eq_S_mul_T_zpow_mul_S_inv, S_inv]; refine ⟨?_, ?_, ?_, ?_⟩ <;>
        (rw [coe_mul, coe_mul, coe_neg, coe_S, coe_T_zpow]
         simp [Matrix.mul_apply, Fin.sum_univ_two])
    have hT2_e : (T ^ (2 : ℤ)) 0 0 = 1 ∧ (T ^ (2 : ℤ)) 0 1 = 2 ∧
        (T ^ (2 : ℤ)) 1 0 = 0 ∧ (T ^ (2 : ℤ)) 1 1 = 1 := by rw [coe_T_zpow]; simp
    have hT2inv_e : ((T ^ (2 : ℤ))⁻¹) 0 0 = 1 ∧ ((T ^ (2 : ℤ))⁻¹) 0 1 = -2 ∧
        ((T ^ (2 : ℤ))⁻¹) 1 0 = 0 ∧ ((T ^ (2 : ℤ))⁻¹) 1 1 = 1 := by
      rw [← _root_.zpow_neg, coe_T_zpow]; simp
    intro M hM; suffices hmain : ∀ n : ℕ, ∀ A ∈ CongruenceSubgroup.Gamma 2,
        (A 0 0).natAbs + (A 1 0).natAbs = n → A ∈ H from hmain _ M hM rfl
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro A hA hsum; have hmem := CongruenceSubgroup.Gamma_mem.mp hA
      have ha_odd : A 0 0 % 2 = 1 := by
        have := ZMod.intCast_zmod_eq_zero_iff_dvd (A 0 0 - 1) 2 |>.mp (by
          push_cast; rw [hmem.1, sub_self]); omega
      have hb_even : 2 ∣ A 0 1 := ZMod.intCast_zmod_eq_zero_iff_dvd (A 0 1) 2 |>.mp hmem.2.1
      have hc_even : 2 ∣ A 1 0 := ZMod.intCast_zmod_eq_zero_iff_dvd (A 1 0) 2 |>.mp hmem.2.2.1
      by_cases hc : A 1 0 = 0
      · have hdet : A 0 0 * A 1 1 = 1 := by
          have := A.det_coe; rwa [Matrix.det_fin_two, hc, mul_zero, sub_zero] at this
        obtain ⟨k, hk⟩ := hb_even
        rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet with ⟨h00, h11⟩ | ⟨h00, h11⟩
        · have hEq : A = (T ^ 2) ^ k := by
            ext i j; rw [← zpow_natCast, ← _root_.zpow_mul, coe_T_zpow]
            fin_cases i <;> fin_cases j <;> simp [h00, hk, hc, h11]
          rw [hEq]; exact H.zpow_mem hT2 k
        · have hEq : A = (-1) * (T ^ 2) ^ (-k) := by
            ext i j; rw [coe_mul, coe_neg, _root_.Matrix.SpecialLinearGroup.coe_one,
              ← zpow_natCast, ← _root_.zpow_mul, coe_T_zpow]
            fin_cases i <;> fin_cases j <;>
              simp [Matrix.mul_apply, Fin.sum_univ_two, h00, hk, hc, h11]
          rw [hEq]; exact H.mul_mem hneg (H.zpow_mem hT2 (-k))
      · have step (B : SL(2, ℤ)) (hBG : B ∈ CongruenceSubgroup.Gamma 2) (hBH : B ∈ H)
            (hdec : ((B * A) 0 0).natAbs + ((B * A) 1 0).natAbs < n) : A ∈ H := by
          rw [← inv_mul_cancel_left B A]; exact H.mul_mem (H.inv_mem hBH)
            (ih _ hdec _ ((CongruenceSubgroup.Gamma 2).mul_mem hBG hA) rfl)
        have hne : (A 0 0).natAbs ≠ (A 1 0).natAbs := by obtain ⟨m, hm⟩ := hc_even; omega
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · obtain ⟨ε, rfl | rfl, hdec⟩ := exists_sign_two_mul_add_natAbs_lt (by omega) hlt
          · have ⟨h0, h1⟩ := sl_mul_col0 (A := A) hB_e
            exact step _ lowerShearTwo_mem_Gamma_two hB (by rw [← hsum, h0, h1]; omega)
          · have ⟨h0, h1⟩ := sl_mul_col0 (A := A) hBinv_e
            exact step _ ((CongruenceSubgroup.Gamma 2).inv_mem lowerShearTwo_mem_Gamma_two)
              (H.inv_mem hB) (by rw [← hsum, h0, h1]; omega)
        · obtain ⟨ε, rfl | rfl, hdec⟩ := exists_sign_two_mul_add_natAbs_lt hc hgt
          · have ⟨h0, h1⟩ := sl_mul_col0 (A := A) hT2_e
            exact step _ T_sq_mem_gammaTwo hT2z (by rw [← hsum, h0, h1]; omega)
          · have ⟨h0, h1⟩ := sl_mul_col0 (A := A) hT2inv_e
            exact step _ ((CongruenceSubgroup.Gamma 2).inv_mem T_sq_mem_gammaTwo)
              (H.inv_mem hT2z) (by rw [← hsum, h0, h1]; omega)
  · rw [Subgroup.closure_le]
    rintro _ (rfl | rfl | rfl)
    · simpa using T_sq_mem_gammaTwo
    · exact lowerShearTwo_mem_Gamma_two
    · change (-1 : SL(2, ℤ)) ∈ CongruenceSubgroup.Gamma 2
      rw [CongruenceSubgroup.Gamma_mem']
      ext i j; fin_cases i <;> fin_cases j <;> decide

private lemma gammaTwo_le_closure_T_sq_S :
    CongruenceSubgroup.Gamma 2 ≤ Subgroup.closure {T ^ 2, S} := by
  rw [gammaTwo_eq_closure_generators, Subgroup.closure_le]
  let H : Subgroup SL(2, ℤ) := Subgroup.closure {T ^ 2, S}
  have hT2 : T ^ 2 ∈ H := Subgroup.subset_closure (by simp)
  have hS : S ∈ H := Subgroup.subset_closure (by simp)
  rintro _ (rfl | rfl | rfl)
  · exact hT2
  · rw [lowerShearTwo_eq_S_mul_T_zpow_mul_S_inv, show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl,
      _root_.zpow_neg, zpow_natCast]
    exact H.mul_mem (H.mul_mem hS (H.inv_mem hT2)) (H.inv_mem hS)
  · exact S_sq ▸ H.pow_mem hS 2

private lemma gammaTheta_le_closure_T_sq_S : GammaTheta ≤ Subgroup.closure {T ^ 2, S} := by
  intro M hM; let H : Subgroup SL(2, ℤ) := Subgroup.closure {T ^ 2, S}
  have hS : S ∈ H := Subgroup.subset_closure (by simp)
  rcases Gamma_two_in_GammaTheta_coset_decomp hM with h2 | h2
  · exact gammaTwo_le_closure_T_sq_S h2
  · simpa [mul_assoc] using H.mul_mem (H.inv_mem hS) (gammaTwo_le_closure_T_sq_S h2)

/-- `gammaOdd` is the preimage of `ModularGroup.GammaTheta` along `toSL2Z : Mp2Z →* SL(2, ℤ)`. -/
theorem gammaOdd_eq_comap_GammaTheta : gammaOdd = GammaTheta.comap toSL2Z := by
  refine le_antisymm ?_ ?_
  · rw [gammaOdd_def, Subgroup.closure_le]; rintro _ (rfl | rfl)
    · change toSL2Z (mpT ^ 2) ∈ GammaTheta
      rw [map_pow, toSL2Z_mpT]; simpa using T_sq_mem_GammaTheta
    · change toSL2Z mpS ∈ GammaTheta; rw [toSL2Z_mpS]; exact S_mem_GammaTheta
  · intro ξ hξ
    have hmap : gammaOdd.map toSL2Z = GammaTheta := by
      refine le_antisymm ?_ (gammaTheta_le_closure_T_sq_S.trans ?_)
      · rw [Subgroup.map_le_iff_le_comap, gammaOdd_def, Subgroup.closure_le]
        rintro _ (rfl | rfl)
        · change toSL2Z (mpT ^ 2) ∈ GammaTheta
          rw [map_pow, toSL2Z_mpT]; simpa using T_sq_mem_GammaTheta
        · change toSL2Z mpS ∈ GammaTheta; rw [toSL2Z_mpS]; exact S_mem_GammaTheta
      · rw [Subgroup.closure_le]; rintro _ (rfl | rfl)
        · exact ⟨mpT ^ 2, Subgroup.subset_closure (by simp), by simp⟩
        · exact ⟨mpS, Subgroup.subset_closure (by simp), toSL2Z_mpS⟩
    obtain ⟨η, hη, hη_eq⟩ := Subgroup.mem_map.mp (hmap ▸ hξ)
    have hker : η⁻¹ * ξ ∈ toSL2Z.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hη_eq, inv_mul_cancel]
    rw [ker_toSL2Z_eq_zpowers_mpJ] at hker
    have hJ : mpJ ∈ gammaOdd := mpJ_def ▸ gammaOdd.pow_mem (Subgroup.subset_closure (by simp)) 4
    simpa using gammaOdd.mul_mem hη ((Subgroup.zpowers_le.mpr hJ) hker)

@[simp, grind =] theorem mem_gammaOdd_iff {ξ : Mp2Z} : ξ ∈ gammaOdd ↔ toSL2Z ξ ∈ GammaTheta := by
  rw [gammaOdd_eq_comap_GammaTheta, Subgroup.mem_comap]

/-- Explicit left coset decomposition of `Mp2Z` modulo `gammaOdd` with representatives `1`, `mpT`,
and `mpS * mpT`. -/
theorem gammaOdd_left_coset_decomp (ξ : Mp2Z) :
    ξ ∈ gammaOdd ∨ mpT⁻¹ * ξ ∈ gammaOdd ∨ (mpS * mpT)⁻¹ * ξ ∈ gammaOdd := by
  simpa [mem_gammaOdd_iff, map_mul, map_inv] using GammaTheta_left_coset_decomp (toSL2Z ξ)

/-- Explicit bijection between the left coset space `Mp2Z ⧸ gammaOdd` and `Fin 3`. -/
noncomputable def gammaOddQuotientEquivFinThree : Mp2Z ⧸ gammaOdd ≃ Fin 3 :=
  let toFun : Mp2Z ⧸ gammaOdd → SL(2, ℤ) ⧸ GammaTheta :=
    Quotient.lift (fun ξ ↦ (toSL2Z ξ : SL(2, ℤ) ⧸ GammaTheta)) fun ξ₁ ξ₂ h ↦
      QuotientGroup.eq.mpr (by
        rw [← map_inv, ← map_mul, ← mem_gammaOdd_iff]; exact QuotientGroup.leftRel_apply.mp h)
  have hbij : Function.Bijective toFun :=
    ⟨fun q₁ q₂ hq ↦ Quotient.inductionOn₂ q₁ q₂ (fun ξ₁ ξ₂ h ↦ QuotientGroup.eq.mpr (by
        rw [mem_gammaOdd_iff, map_mul, map_inv]; exact QuotientGroup.eq.mp h)) hq,
     fun q ↦ QuotientGroup.induction_on q fun M ↦ by
       obtain ⟨ξ, rfl⟩ := toSL2Z_surjective M; exact ⟨(ξ : Mp2Z ⧸ gammaOdd), rfl⟩⟩
  (Equiv.ofBijective toFun hbij).trans gammaThetaQuotientEquivFinThree

/-- `gammaOdd` has index `3` in `Mp2Z`. -/
@[simp] theorem index_gammaOdd : gammaOdd.index = 3 := by
  rw [Subgroup.index, Nat.card_congr gammaOddQuotientEquivFinThree, Nat.card_fin]

/-- Generating pair `![mpT ^ 2, mpS * mpT ^ 2 * mpS⁻¹]` of the free Sanov subgroup of `Mp2Z`. -/
noncomputable def sanovGensMp2Z : Fin 2 → Mp2Z := ![mpT ^ 2, mpS * mpT ^ 2 * mpS⁻¹]

/-- Definitional equation for `ModularGroup.sanovGensMp2Z`. -/
theorem sanovGensMp2Z_def : sanovGensMp2Z = ![mpT ^ 2, mpS * mpT ^ 2 * mpS⁻¹] := rfl

@[simp, grind =] theorem sanovGensMp2Z_zero : sanovGensMp2Z 0 = mpT ^ 2 := rfl

@[simp, grind =] theorem sanovGensMp2Z_one : sanovGensMp2Z 1 = mpS * mpT ^ 2 * mpS⁻¹ := rfl

/-- Free-group homomorphism `FreeGroup (Fin 2) →* Mp2Z` sending generators to `sanovGensMp2Z`. -/
noncomputable def sanovLiftMp2Z : FreeGroup (Fin 2) →* Mp2Z := FreeGroup.lift sanovGensMp2Z

/-- Definitional equation for `ModularGroup.sanovLiftMp2Z`. -/
theorem sanovLiftMp2Z_def : sanovLiftMp2Z = FreeGroup.lift sanovGensMp2Z := rfl

/-- The rank-two free Sanov subgroup of `Mp2Z` generated by `mpT ^ 2` and
`mpS * mpT ^ 2 * mpS⁻¹`. -/
noncomputable def sanovSubgroupMp2Z : Subgroup Mp2Z := sanovLiftMp2Z.range

/-- Definitional equation for `ModularGroup.sanovSubgroupMp2Z`. -/
theorem sanovSubgroupMp2Z_def : sanovSubgroupMp2Z = sanovLiftMp2Z.range := rfl

/-- `sanovSubgroupMp2Z` is the subgroup generated by `{mpT ^ 2, mpS * mpT ^ 2 * mpS⁻¹}`. -/
theorem sanovSubgroupMp2Z_eq_closure :
    sanovSubgroupMp2Z = Subgroup.closure {mpT ^ 2, mpS * mpT ^ 2 * mpS⁻¹} := by
  rw [sanovSubgroupMp2Z_def, sanovLiftMp2Z_def, FreeGroup.range_lift_eq_closure]
  congr 1; ext ξ; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff,
    Fin.exists_fin_two, sanovGensMp2Z_zero, sanovGensMp2Z_one]
  exact ⟨fun h ↦ h.imp Eq.symm Eq.symm, fun h ↦ h.imp Eq.symm Eq.symm⟩

private lemma sl2z_T_sq_eq_sanovMatA : (T ^ 2 : SL(2, ℤ)) = Fuchsian.sanovMatA := by
  ext i j; rw [← zpow_natCast, coe_T_zpow, Fuchsian.sanovMatA_coe]
  fin_cases i <;> fin_cases j <;> simp

private lemma sl2z_S_mul_T_sq_mul_S_inv_eq_sanovMatB_inv :
    (S * T ^ 2 * S⁻¹ : SL(2, ℤ)) = Fuchsian.sanovMatB⁻¹ := by
  ext i j; rw [S_inv, coe_mul, coe_mul, coe_neg, coe_S, ← zpow_natCast, coe_T_zpow,
    Fuchsian.sanovMatB_inv_coe]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma psl2r_comp_sanovLiftMp2Z_injective :
    Function.Injective ((_root_.sl2zToPSL2R.comp toSL2Z).comp sanovLiftMp2Z) := by
  let swapInv : FreeGroup (Fin 2) →* FreeGroup (Fin 2) :=
    FreeGroup.lift ![FreeGroup.of 0, (FreeGroup.of 1)⁻¹]
  have hswap : swapInv.comp swapInv = MonoidHom.id (FreeGroup (Fin 2)) := by
    apply FreeGroup.ext_hom; intro i; fin_cases i <;> simp [swapInv]
  have hcomp : (_root_.sl2zToPSL2R.comp toSL2Z).comp sanovLiftMp2Z =
      (FreeGroup.lift Fuchsian.sanovGens).comp swapInv := by
    apply FreeGroup.ext_hom; intro i; fin_cases i
    · simp [sanovLiftMp2Z_def, swapInv, sl2z_T_sq_eq_sanovMatA, Fuchsian.sanovA_def]
    · simp [sanovLiftMp2Z_def, swapInv, sl2z_S_mul_T_sq_mul_S_inv_eq_sanovMatB_inv,
        Fuchsian.sanovB_def]
  rw [hcomp]
  exact Fuchsian.sanov_free.comp (Function.LeftInverse.injective (g := swapInv)
    fun w ↦ DFunLike.congr_fun hswap w)

/-- The lift `sanovLiftMp2Z : FreeGroup (Fin 2) →* Mp2Z` is injective
(via `Fuchsian.sanov_free`). -/
theorem sanovLiftMp2Z_injective : Function.Injective sanovLiftMp2Z := fun _ _ h ↦
  psl2r_comp_sanovLiftMp2Z_injective (by simp [h])

/-- Canonical isomorphism `FreeGroup (Fin 2) ≃* sanovSubgroupMp2Z`. -/
noncomputable def sanovSubgroupMp2ZEquiv : FreeGroup (Fin 2) ≃* sanovSubgroupMp2Z :=
  MulEquiv.ofBijective sanovLiftMp2Z.rangeRestrict
    ⟨fun _ _ h ↦ sanovLiftMp2Z_injective (congrArg Subtype.val h),
      sanovLiftMp2Z.rangeRestrict_surjective⟩

@[simp, grind =] theorem sanovSubgroupMp2ZEquiv_apply (w : FreeGroup (Fin 2)) :
    (sanovSubgroupMp2ZEquiv w : Mp2Z) = sanovLiftMp2Z w := rfl

/-- `sanovSubgroupMp2Z` is contained in `gammaOdd`. -/
theorem sanovSubgroupMp2Z_le_gammaOdd : sanovSubgroupMp2Z ≤ gammaOdd := by
  rw [sanovSubgroupMp2Z_eq_closure, Subgroup.closure_le]
  have hT2 : mpT ^ 2 ∈ gammaOdd := Subgroup.subset_closure (by simp)
  have hS : mpS ∈ gammaOdd := Subgroup.subset_closure (by simp)
  exact Set.pair_subset hT2 (gammaOdd.mul_mem (gammaOdd.mul_mem hS hT2) (gammaOdd.inv_mem hS))

/-- `gammaOdd` normalizes `sanovSubgroupMp2Z`. -/
theorem gammaOdd_le_normalizer_sanovSubgroupMp2Z :
    gammaOdd ≤ Subgroup.normalizer (sanovSubgroupMp2Z : Set Mp2Z) := by
  rw [gammaOdd_def, Subgroup.closure_le]
  have ha : mpT ^ 2 ∈ sanovSubgroupMp2Z := ⟨FreeGroup.of 0, by simp [sanovLiftMp2Z_def]⟩
  have hSinv : mpS⁻¹ = mpZ⁻¹ * mpS := by
    rw [mpZ_def, sq, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  have hconj_S : ∀ x ∈ sanovSubgroupMp2Z, mpS * x * mpS⁻¹ ∈ sanovSubgroupMp2Z := by
    intro x hx; rw [sanovSubgroupMp2Z_eq_closure] at hx ⊢
    induction hx using Subgroup.closure_induction with
    | mem y hy =>
      rcases hy with rfl | rfl
      · simpa [mul_assoc] using Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
      · have hconj : mpS * (mpS * mpT ^ 2 * mpS⁻¹) * mpS⁻¹ = mpT ^ 2 := by
          calc mpS * (mpS * mpT ^ 2 * mpS⁻¹) * mpS⁻¹
              = (mpS * mpS) * mpT ^ 2 * (mpS⁻¹ * mpS⁻¹) := by simp only [mul_assoc]
            _ = mpZ * mpT ^ 2 * mpZ⁻¹ := by
                rw [← sq mpS, ← mpZ_def, ← _root_.mul_inv_rev, ← sq mpS, ← mpZ_def]
            _ = mpT ^ 2 := by
                rw [← Subgroup.mem_center_iff.mp mpZ_mem_center (mpT ^ 2), mul_inv_cancel_right]
        rw [hconj]; exact Subgroup.subset_closure (Set.mem_insert _ _)
    | one => simp
    | mul y z _ _ hy hz =>
      rw [show mpS * (y * z) * mpS⁻¹ = (mpS * y * mpS⁻¹) * (mpS * z * mpS⁻¹) by
        simp only [mul_assoc, inv_mul_cancel_left]]; exact Subgroup.mul_mem _ hy hz
    | inv y _ hy =>
      rw [show mpS * y⁻¹ * mpS⁻¹ = (mpS * y * mpS⁻¹)⁻¹ by simp [mul_assoc]]
      exact Subgroup.inv_mem _ hy
  have hconj_S_inv : ∀ x ∈ sanovSubgroupMp2Z, mpS⁻¹ * x * mpS ∈ sanovSubgroupMp2Z := fun x hx ↦ by
    have hS_eq : mpS = mpS⁻¹ * mpZ := by
      rw [hSinv, mul_assoc, Subgroup.mem_center_iff.mp mpZ_mem_center mpS, inv_mul_cancel_left]
    have heq : mpS⁻¹ * x * mpS = mpS * x * mpS⁻¹ := by
      calc mpS⁻¹ * x * mpS = (mpZ⁻¹ * mpS) * x * (mpS⁻¹ * mpZ) := by
            nth_rw 1 [hSinv]; nth_rw 2 [hS_eq]
        _ = mpZ⁻¹ * (mpS * x * mpS⁻¹) * mpZ := by simp only [mul_assoc]
        _ = mpS * x * mpS⁻¹ := by
            rw [mul_assoc, Subgroup.mem_center_iff.mp mpZ_mem_center _, inv_mul_cancel_left]
    rw [heq]; exact hconj_S x hx
  refine Set.pair_subset ?_ ?_
  · change mpT ^ 2 ∈ Subgroup.normalizer (sanovSubgroupMp2Z : Set Mp2Z)
    rw [Subgroup.mem_normalizer_iff]; intro x
    refine ⟨fun hx ↦ sanovSubgroupMp2Z.mul_mem (sanovSubgroupMp2Z.mul_mem ha hx)
        (sanovSubgroupMp2Z.inv_mem ha), fun hx ↦ ?_⟩
    have hmem := sanovSubgroupMp2Z.mul_mem
      (sanovSubgroupMp2Z.mul_mem (sanovSubgroupMp2Z.inv_mem ha) hx) ha
    simpa [mul_assoc] using hmem
  · change mpS ∈ Subgroup.normalizer (sanovSubgroupMp2Z : Set Mp2Z)
    rw [Subgroup.mem_normalizer_iff]; intro x
    exact ⟨fun hx ↦ hconj_S x hx, fun hx ↦ by
      simpa [mul_assoc] using hconj_S_inv (mpS * x * mpS⁻¹) hx⟩

/-- The free Sanov subgroup viewed as a subgroup of `gammaOdd`. -/
noncomputable def sanovInGammaOdd : Subgroup gammaOdd := sanovSubgroupMp2Z.subgroupOf gammaOdd

/-- `sanovInGammaOdd` is normal in `gammaOdd`. -/
instance instNormalSanovInGammaOdd : sanovInGammaOdd.Normal := by
  refine ⟨fun ⟨n, _⟩ hn' ⟨g, hg⟩ ↦ ?_⟩; change g * n * g⁻¹ ∈ sanovSubgroupMp2Z
  exact (Subgroup.mem_normalizer_iff.mp (gammaOdd_le_normalizer_sanovSubgroupMp2Z hg) n).mp hn'

/-- The cyclic subgroup `⟨mpS⟩` viewed as a subgroup of `gammaOdd`. -/
noncomputable def zpowersInGammaOdd : Subgroup gammaOdd :=
  (Subgroup.zpowers mpS).subgroupOf gammaOdd

/-- `sanovSubgroupMp2Z` meets `Subgroup.zpowers mpS` trivially. -/
theorem sanovSubgroupMp2Z_inf_zpowers_mpS : sanovSubgroupMp2Z ⊓ Subgroup.zpowers mpS = ⊥ := by
  rw [eq_bot_iff]; rintro x ⟨⟨w, rfl⟩, ⟨k, hk⟩⟩; rw [Subgroup.mem_bot]
  have hx8 : sanovLiftMp2Z w ^ 8 = 1 := by
    rw [← hk, ← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast,
      mpS_pow_eight, _root_.one_zpow]
  let π : Mp2Z →* PSL(2, ℝ) := _root_.sl2zToPSL2R.comp toSL2Z
  have hmem_sanov : π (sanovLiftMp2Z w) ∈ Fuchsian.sanovSubgroup := by
    have hle : (π.comp sanovLiftMp2Z).range ≤ Fuchsian.sanovSubgroup := by
      rw [MonoidHom.range_comp, sanovLiftMp2Z_def, FreeGroup.range_lift_eq_closure,
        MonoidHom.map_closure, Subgroup.closure_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; fin_cases i
      · simpa [π, sl2z_T_sq_eq_sanovMatA, Fuchsian.sanovA_def] using
          Fuchsian.sanovA_mem_sanovSubgroup
      · simpa [π, sl2z_S_mul_T_sq_mul_S_inv_eq_sanovMatB_inv, Fuchsian.sanovB_def] using
          Fuchsian.sanovSubgroup.inv_mem Fuchsian.sanovB_mem_sanovSubgroup
    exact hle ⟨w, rfl⟩
  have hπ1 : π (sanovLiftMp2Z w) = 1 :=
    Fuchsian.sanovSubgroup_torsionFree _ hmem_sanov 8 (by decide) (by rw [← map_pow, hx8, map_one])
  rw [psl2r_comp_sanovLiftMp2Z_injective (hπ1.trans (map_one _).symm), map_one]

/-- `sanovSubgroupMp2Z` and `Subgroup.zpowers mpS` generate `gammaOdd`. -/
theorem sanovSubgroupMp2Z_sup_zpowers_mpS :
    sanovSubgroupMp2Z ⊔ Subgroup.zpowers mpS = gammaOdd := by
  refine le_antisymm (sup_le sanovSubgroupMp2Z_le_gammaOdd
      (Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp)))) ?_
  rw [gammaOdd_def, Subgroup.closure_le]
  exact Set.pair_subset (Subgroup.mem_sup_left ⟨FreeGroup.of 0, by simp [sanovLiftMp2Z_def]⟩)
    (Subgroup.mem_sup_right (Subgroup.mem_zpowers mpS))

/-- `sanovInGammaOdd` and `zpowersInGammaOdd` are complementary subgroups inside `gammaOdd`. -/
theorem isComplement'_sanovInGammaOdd_zpowersInGammaOdd :
    sanovInGammaOdd.IsComplement' zpowersInGammaOdd := by
  refine ⟨Subgroup.mul_injective_of_disjoint ?_, fun ⟨x, hx⟩ ↦ ?_⟩
  · rw [disjoint_iff, eq_bot_iff]; rintro ⟨a, _⟩ ⟨ha1, ha2⟩
    have hbot : a ∈ sanovSubgroupMp2Z ⊓ Subgroup.zpowers mpS := ⟨ha1, ha2⟩
    exact Subtype.ext (Subgroup.mem_bot.mp (sanovSubgroupMp2Z_inf_zpowers_mpS ▸ hbot))
  · have hmem : x ∈ (Subgroup.closure {mpT ^ 2, mpS} : Subgroup Mp2Z) := hx
    induction hmem using Subgroup.closure_induction with
    | mem y hy =>
      rcases hy with rfl | rfl
      · exact ⟨(⟨⟨mpT ^ 2, Subgroup.subset_closure (by simp)⟩,
            ⟨FreeGroup.of 0, by simp [sanovLiftMp2Z_def]⟩⟩, 1), by simp⟩
      · exact ⟨(1, ⟨⟨mpS, Subgroup.subset_closure (by simp)⟩, Subgroup.mem_zpowers mpS⟩), by simp⟩
    | one => exact ⟨(1, 1), Subtype.ext (by simp)⟩
    | mul u v hu hv ihu ihv =>
      obtain ⟨⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩, h₁⟩ := ihu hu
      obtain ⟨⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩, h₂⟩ := ihv hv
      refine ⟨(⟨a₁ * (b₁ * a₂ * b₁⁻¹), sanovInGammaOdd.mul_mem ha₁
        (instNormalSanovInGammaOdd.conj_mem a₂ ha₂ b₁)⟩,
        ⟨b₁ * b₂, zpowersInGammaOdd.mul_mem hb₁ hb₂⟩), Subtype.ext ?_⟩
      have h1' : a₁.val * b₁.val = u := congrArg (fun p : gammaOdd ↦ p.val) h₁
      have h2' : a₂.val * b₂.val = v := congrArg (fun p : gammaOdd ↦ p.val) h₂
      change a₁.val * (b₁.val * a₂.val * b₁.val⁻¹) * (b₁.val * b₂.val) = u * v
      rw [← h1', ← h2']; simp only [mul_assoc, inv_mul_cancel_left]
    | inv u hu ihu =>
      obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, h₁⟩ := ihu hu
      refine ⟨(⟨b⁻¹ * a⁻¹ * (b⁻¹)⁻¹,
        instNormalSanovInGammaOdd.conj_mem a⁻¹ (sanovInGammaOdd.inv_mem ha) b⁻¹⟩,
        ⟨b⁻¹, zpowersInGammaOdd.inv_mem hb⟩), Subtype.ext ?_⟩
      have h1' : a.val * b.val = u := congrArg (fun p : gammaOdd ↦ p.val) h₁
      change (b.val⁻¹ * a.val⁻¹ * (b.val⁻¹)⁻¹) * b.val⁻¹ = u⁻¹
      rw [← h1', _root_.mul_inv_rev, inv_inv, mul_assoc, mul_assoc, mul_inv_cancel, mul_one]

/-- Semidirect product isomorphism `sanovInGammaOdd ⋊[...] zpowersInGammaOdd ≃* gammaOdd`. -/
noncomputable def gammaOddEquivSemidirectProduct :
    sanovInGammaOdd ⋊[(sanovInGammaOdd.normalizerMonoidHom).comp
      (Subgroup.inclusion (sanovInGammaOdd.normalizer_eq_top ▸ le_top))] zpowersInGammaOdd ≃*
      gammaOdd :=
  SemidirectProduct.mulEquivSubgroup isComplement'_sanovInGammaOdd_zpowersInGammaOdd

@[simp, grind =] theorem gammaOddEquivSemidirectProduct_inl (a : sanovInGammaOdd) :
    (gammaOddEquivSemidirectProduct (SemidirectProduct.inl a) : Mp2Z) = a.val := by
  simp [gammaOddEquivSemidirectProduct]

@[simp, grind =] theorem gammaOddEquivSemidirectProduct_inr (b : zpowersInGammaOdd) :
    (gammaOddEquivSemidirectProduct (SemidirectProduct.inr b) : Mp2Z) = b.val := by
  simp [gammaOddEquivSemidirectProduct]

end GammaOddSection

/-! ### 4. Congruence Reduction Surjectivity and Non-Vacuity Witnesses -/

section CongruenceAndWitnesses

/-- Surjectivity of congruence reduction `Mp2Z →* SL(2, ZMod N)` for every natural number `N`,
obtained by composing `toSL2Z` with strong approximation `SL(2, ℤ) →* SL(2, ZMod N)`. -/
theorem toSL2Z_comp_map_intCast_surjective (N : ℕ) :
    Function.Surjective
      ((Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N))).comp toSL2Z) :=
  (Matrix.SpecialLinearGroup.map_intCast_zmod_surjective (d := N)).comp toSL2Z_surjective

/-- Positive witness: `mpS ∈ gammaOdd`. -/
theorem mpS_mem_gammaOdd : mpS ∈ gammaOdd := Subgroup.subset_closure (by simp)

/-- Positive witness: `mpT ^ 2 ∈ gammaOdd`. -/
theorem mpT_sq_mem_gammaOdd : mpT ^ 2 ∈ gammaOdd := Subgroup.subset_closure (by simp)

/-- Negative witness: `mpT ∉ gammaOdd`. -/
theorem mpT_notMem_gammaOdd : mpT ∉ gammaOdd := by
  rw [mem_gammaOdd_iff, toSL2Z_mpT]; exact T_notMem_GammaTheta

/-- Negative witness: `mpS * mpT ∉ gammaOdd`. -/
theorem mpS_mul_mpT_notMem_gammaOdd : mpS * mpT ∉ gammaOdd := by
  rw [mem_gammaOdd_iff, map_mul, toSL2Z_mpS, toSL2Z_mpT]; intro hST
  have h1 : (S * T) 0 0 = 0 := rfl; have h2 : (S * T) 0 1 = -1 := rfl
  have h3 : (S * T) 1 0 = 1 := rfl; have h4 : (S * T) 1 1 = 1 := rfl
  rw [mem_GammaTheta_iff, h1, h2, h3, h4] at hST; omega

/-- Negative witness: `mpS ∉ sanovSubgroupMp2Z`. -/
theorem mpS_notMem_sanovSubgroupMp2Z : mpS ∉ sanovSubgroupMp2Z := by
  intro hS
  have hbot : mpS ∈ sanovSubgroupMp2Z ⊓ Subgroup.zpowers mpS := ⟨hS, Subgroup.mem_zpowers mpS⟩
  rw [sanovSubgroupMp2Z_inf_zpowers_mpS, Subgroup.mem_bot] at hbot
  have hSL := congrArg toSL2Z hbot; rw [toSL2Z_mpS, map_one] at hSL
  have h00 := congrArg (fun M : SL(2, ℤ) ↦ M 0 0) hSL; norm_num [coe_S] at h00

/-- Negative witness: `mpJ ∉ sanovSubgroupMp2Z`. -/
theorem mpJ_notMem_sanovSubgroupMp2Z : mpJ ∉ sanovSubgroupMp2Z := by
  intro hJ
  have hbot : mpJ ∈ sanovSubgroupMp2Z ⊓ Subgroup.zpowers mpS :=
    ⟨hJ, mpJ_def ▸ (Subgroup.zpowers mpS).pow_mem (Subgroup.mem_zpowers mpS) 4⟩
  rw [sanovSubgroupMp2Z_inf_zpowers_mpS, Subgroup.mem_bot] at hbot; exact mpJ_ne_one hbot

end CongruenceAndWitnesses

end ModularGroup
