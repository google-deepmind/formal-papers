/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.IdelicZeta.Sec3_2_2.PoissonTheta
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.NormLeOne
import Mathlib.NumberTheory.NumberField.ClassNumber
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Analysis.Distribution.SchwartzSpace.ZLattice
import TauCeti.NumberTheory.LFunctions.Theta.Gaussian
import TauCeti.NumberTheory.LFunctions.Theta.Inversion
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.UnitAction
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Compact

/-!
# Continuity, Uniform Rapid Decay, and Seminorm Bounds for the Global Adelic Theta Function

This module establishes the analytical regularity and rapid-decay estimates for the global adelic
theta function $\Phi_K(f)$ (`adelicTheta K f` and `adelicThetaClass K f`) of a number field `K`:

1. **Continuity** (`continuous_adelicTheta`, `continuous_adelicThetaClass`):
   `adelicTheta K f` is continuous on `IdeleGroup (𝓞 K) K` and `adelicThetaClass K f` is
   continuous on `IdeleClassGroup (𝓞 K) K`.
2. **Compact representative cover of `C_K¹`** (`exists_isCompact_ideleNormOne_cover`):
   every norm-one idele class admits a representative in a single compact subset `W ⊆ 𝕀_K` of
   norm-one ideles.
3. **Uniform Schwartz-seminorm rapid decay** (`exists_seminorm_bound_basisTheta_of_one_le`,
   `exists_seminorm_bound_basisTheta_of_le_one`, `exists_norm_adelicThetaClass_le_rpow_neg`,
   `exists_norm_adelicThetaClass_le_inv`, `exists_norm_adelicThetaClass_le_rpow_pos_of_vanish`):
   for every fixed finite-adelic component `(finCenter, finScale, finFreq)` and every $N$,
   there exist $C \ge 0$ and a seminorm index $k \in \mathbb{N}$ such that
   $\|\Phi_K(\varphi \otimes \mathbf{1}_{\dots})(x)\| \le C \cdot p_{k,0}(\varphi) \cdot |x|_K^{-N}$
   for all $|x|_K \ge 1$, together with the inverted bound $O(|x|_K^{-1})$ (and $O(|x|_K^N)$ when
   $f(0) = \hat{f}(0) = 0$) for $|x|_K \le 1$.
4. **Canonical vanishing-at-zero witness** (`vanishingAdelicSchwartz`):
   explicit construction of `f₀ : AdelicSchwartz K` with `f₀ 0 = 0`, `f₀.fourier 0 = 0`, and
   `∃ x, adelicThetaClass K f₀ x ≠ 0`.

## Main declarations

- `NumberField.IdelicZeta.continuous_adelicTheta`,
  `NumberField.IdelicZeta.continuous_adelicThetaClass`.
- `NumberField.IdelicZeta.exists_isCompact_ideleNormOne_cover`.
- `NumberField.IdelicZeta.archFourierSchwartzCLM`,
  `NumberField.IdelicZeta.exists_seminorm_bound_basisTheta_of_one_le`,
  `NumberField.IdelicZeta.exists_seminorm_bound_basisTheta_of_le_one`,
  `NumberField.IdelicZeta.exists_norm_adelicThetaClass_le_rpow_neg`,
  `NumberField.IdelicZeta.exists_norm_adelicThetaClass_le_inv`,
  `NumberField.IdelicZeta.exists_norm_adelicThetaClass_le_rpow_pos_of_vanish`.
- `NumberField.IdelicZeta.vanishingAdelicSchwartz`,
  `NumberField.IdelicZeta.vanishingAdelicSchwartz_apply_zero`,
  `NumberField.IdelicZeta.vanishingAdelicSchwartz_fourier_apply_zero`,
  `NumberField.IdelicZeta.exists_adelicThetaClass_vanishingAdelicSchwartz_ne_zero`.
-/

public section

noncomputable section

open Complex Filter IsDedekindDomain MeasureTheory NumberField NumberField.InfinitePlace
  NumberField.mixedEmbedding Set TauCeti TauCeti.GlobalNumberFields
  TauCeti.NumberField.mixedEmbedding Topology
open scoped BigOperators ENNReal FourierTransform NNReal NumberField Pointwise Real
  SchwartzMap nonZeroDivisors

namespace NumberField.IdelicZeta

attribute [local instance 10] Classical.propDecidable

variable {K : Type*} [Field K] [NumberField K]

/-! ### 1. Mixed-Space Norm Inequalities and Positive Diagonal Scaling -/

/-- Multiplication in `mixedSpace K` satisfies `‖a * b‖ ≤ ‖a‖ * ‖b‖`. -/
private theorem norm_mul_le_mixedSpace (a b : mixedSpace K) : ‖a * b‖ ≤ ‖a‖ * ‖b‖ := by
  classical
  rw [mixedEmbedding.norm_eq_sup'_normAtPlace]
  refine Finset.sup'_le _ _ fun w _ ↦ ?_
  rw [map_mul]
  have ha : mixedEmbedding.normAtPlace w a ≤ ‖a‖ := by
    rw [mixedEmbedding.norm_eq_sup'_normAtPlace]
    exact Finset.le_sup' (fun v : InfinitePlace K ↦ mixedEmbedding.normAtPlace v a)
      (Finset.mem_univ w)
  have hb : mixedEmbedding.normAtPlace w b ≤ ‖b‖ := by
    rw [mixedEmbedding.norm_eq_sup'_normAtPlace]
    exact Finset.le_sup' (fun v : InfinitePlace K ↦ mixedEmbedding.normAtPlace v b)
      (Finset.mem_univ w)
  exact mul_le_mul ha hb (mixedEmbedding.normAtPlace_nonneg w b) (norm_nonneg a)

/-- If `a` is a unit of `mixedSpace K`, then `‖b‖ ≤ ‖a⁻¹‖ * ‖a * b‖`. -/
private theorem norm_le_norm_inv_mul_norm_mul {a : (mixedSpace K)ˣ} (b : mixedSpace K) :
    ‖b‖ ≤ ‖(a⁻¹ : (mixedSpace K)ˣ).val‖ * ‖a.val * b‖ := by
  classical
  have hb : b = (a⁻¹ : (mixedSpace K)ˣ).val * (a.val * b) := by
    rw [← mul_assoc, Units.inv_mul, one_mul]
  conv_lhs => rw [hb]
  exact norm_mul_le_mixedSpace _ _

/-- Continuous map extracting the infinite-place unit in `(mixedSpace K)ˣ` from an idele. -/
private def ideleToMixedUnits (g : IdeleGroup (𝓞 K) K) : (mixedSpace K)ˣ :=
  Units.map ((InfiniteAdeleRing.ringEquiv_mixedSpace K :
    InfiniteAdeleRing K →* mixedSpace K).comp (MonoidHom.fst _ _)) g

private theorem ideleToMixedUnits_val (g : IdeleGroup (𝓞 K) K) :
    (ideleToMixedUnits g : mixedSpace K) =
      InfiniteAdeleRing.ringEquiv_mixedSpace K (g : AdeleRing (𝓞 K) K).1 := rfl

private theorem continuous_ideleToMixedUnits_val :
    Continuous (fun g : IdeleGroup (𝓞 K) K ↦ (ideleToMixedUnits g : mixedSpace K)) :=
  (InfiniteAdeleRing.continuous_ringEquiv_mixedSpace K).comp
    (continuous_fst.comp Units.continuous_val)

private theorem continuous_ideleToMixedUnits_inv_val :
    Continuous (fun g : IdeleGroup (𝓞 K) K ↦ ((ideleToMixedUnits g)⁻¹ : (mixedSpace K)ˣ).val) :=
  continuous_ideleToMixedUnits_val.comp continuous_inv

private theorem continuous_toFiniteIdele :
    Continuous (IdeleGroup.toFiniteIdele (𝓞 K) K :
      IdeleGroup (𝓞 K) K → (FiniteAdeleRing (𝓞 K) K)ˣ) := by
  refine Units.continuous_iff.mpr ⟨?_, ?_⟩
  · have h : (Units.val ∘ ⇑(IdeleGroup.toFiniteIdele (𝓞 K) K)) =
        fun g : IdeleGroup (𝓞 K) K ↦ (g : AdeleRing (𝓞 K) K).2 :=
      funext fun g ↦ IdeleGroup.coe_toFiniteIdele (𝓞 K) K g
    rw [h]
    exact continuous_snd.comp Units.continuous_val
  · have h : (fun x : IdeleGroup (𝓞 K) K ↦
        ((IdeleGroup.toFiniteIdele (𝓞 K) K x)⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val) =
        fun g : IdeleGroup (𝓞 K) K ↦ ((g⁻¹ : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K).2 :=
      funext fun g ↦ by rw [← map_inv, IdeleGroup.coe_toFiniteIdele]
    rw [h]
    exact continuous_snd.comp (Units.continuous_val.comp continuous_inv)

variable (K) in
/-- For a positive real `t > 0`, the diagonal archimedean idele `diagPosIdele K t` whose infinite
coordinates are all equal to `t ^ (1 / [K : ℚ])` and whose finite coordinates are all `1`. Its
idele norm equals `t`. -/
private def diagPosIdele (t : ℝ) (ht : 0 < t) :
    IdeleGroup (𝓞 K) K :=
  let s : ℝ := t ^ ((Module.finrank ℚ K : ℝ)⁻¹)
  have hs : 0 < s := Real.rpow_pos_of_pos ht _
  have hs_ne : s ≠ 0 := hs.ne'
  let a : InfiniteAdeleRing K :=
    (InfiniteAdeleRing.ringEquiv_mixedSpace K).symm (s • (1 : mixedSpace K))
  let ainv : InfiniteAdeleRing K :=
    (InfiniteAdeleRing.ringEquiv_mixedSpace K).symm (s⁻¹ • (1 : mixedSpace K))
  { val := (a, 1)
    inv := (ainv, 1)
    val_inv := Prod.ext (by
      change a * ainv = 1
      dsimp only [a, ainv]
      rw [← map_mul, smul_mul_smul_comm, mul_one, mul_inv_cancel₀ hs_ne, one_smul, map_one])
      (mul_one _)
    inv_val := Prod.ext (by
      change ainv * a = 1
      dsimp only [a, ainv]
      rw [← map_mul, smul_mul_smul_comm, mul_one, inv_mul_cancel₀ hs_ne, one_smul, map_one])
      (mul_one _) }

private theorem diagPosIdele_mixed (t : ℝ) (ht : 0 < t) :
    InfiniteAdeleRing.ringEquiv_mixedSpace K
        ((diagPosIdele K t ht : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K).1 =
      (t ^ ((Module.finrank ℚ K : ℝ)⁻¹)) • (1 : mixedSpace K) := by
  change InfiniteAdeleRing.ringEquiv_mixedSpace K
      ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm
        ((t ^ ((Module.finrank ℚ K : ℝ)⁻¹)) • (1 : mixedSpace K))) = _
  exact (InfiniteAdeleRing.ringEquiv_mixedSpace K).apply_symm_apply _

private theorem diagPosIdele_toFiniteIdele (t : ℝ) (ht : 0 < t) :
    IdeleGroup.toFiniteIdele (𝓞 K) K (diagPosIdele K t ht) = 1 :=
  Units.ext (by rw [IdeleGroup.coe_toFiniteIdele]; rfl)

private theorem ideleNormReal_diagPosIdele (t : ℝ) (ht : 0 < t) :
    ideleNormReal K (diagPosIdele K t ht) = t := by
  rw [ideleNormReal_eq_mixedNorm_mul_finite, diagPosIdele_mixed, diagPosIdele_toFiniteIdele,
    finiteIdeleNormReal_one, mul_one, mixedEmbedding.norm_smul, map_one, mul_one,
    abs_of_pos (Real.rpow_pos_of_pos ht _), ← Real.rpow_natCast, ← Real.rpow_mul ht.le]
  have hn : (Module.finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  rw [inv_mul_cancel₀ hn, Real.rpow_one]

private theorem diagPosIdele_mixed_mul (t : ℝ) (ht : 0 < t) (x : mixedSpace K) :
    InfiniteAdeleRing.ringEquiv_mixedSpace K
        ((diagPosIdele K t ht : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K).1 * x =
      (t ^ ((Module.finrank ℚ K : ℝ)⁻¹)) • x := by
  rw [diagPosIdele_mixed, smul_mul_assoc, one_mul]

/-! ### 2. Compact Representative Cover for `C_K¹` -/

variable (K) in
/-- Exact analogue of `TauCeti`'s compactness proof for `C_K¹`, exposing the compact representative
set `W ⊆ 𝕀_K` of norm-one ideles meeting every norm-one idele class. -/
theorem exists_isCompact_ideleNormOne_cover :
    ∃ W : Set (IdeleGroup (𝓞 K) K), IsCompact W ∧
      (∀ w ∈ W, ideleNorm w = 1) ∧
      ∀ x : IdeleClassGroup (𝓞 K) K, ideleClassNorm x = 1 →
        ∃ w ∈ W, (w : IdeleClassGroup (𝓞 K) K) = x := by
  classical
  let e := InfiniteAdeleRing.ringEquiv_mixedSpace K
  let F : Set (mixedSpace K) :=
    closure (fundamentalCone.normLeOne K) ∩ {x | mixedEmbedding.norm x = 1}
  have hF : IsCompact F := (fundamentalCone.isBounded_normLeOne K).isCompact_closure.inter_right
    (isClosed_eq (mixedEmbedding.continuous_norm K) continuous_const)
  have hFunit : ∀ x ∈ F, IsUnit x := fun x hx ↦
    TauCeti.NumberField.mixedEmbedding.isUnit_iff_norm_ne_zero.mpr (hx.2 ▸ one_ne_zero)
  let G : Set (mixedSpace K) := Ring.inverse '' F
  have hG : IsCompact G := hF.image_of_continuousOn fun x hx ↦
    (NormedRing.inverse_continuousAt (hFunit x hx).unit).continuousWithinAt
  let O : Set (FiniteAdeleRing (𝓞 K) K) := FiniteAdeleRing.integralAdeles (𝓞 K) K
  have hO : IsCompact O := FiniteAdeleRing.isCompact_integralAdeles
  let C : Set (AdeleRing (𝓞 K) K) := (e.symm '' F) ×ˢ O
  let D : Set (AdeleRing (𝓞 K) K) := (e.symm '' G) ×ˢ O
  have hC : IsCompact C :=
    (hF.image (InfiniteAdeleRing.continuous_ringEquiv_mixedSpace_symm K)).prod hO
  have hD : IsCompact D :=
    (hG.image (InfiniteAdeleRing.continuous_ringEquiv_mixedSpace_symm K)).prod hO
  let W₀ : Set (IdeleGroup (𝓞 K) K) :=
    {z | (z : AdeleRing (𝓞 K) K) ∈ C ∧ ((z⁻¹ : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K) ∈ D}
  have hW₀_compact : IsCompact W₀ :=
    Units.isClosedEmbedding_embedProduct.isCompact_preimage
      (hC.prod (MulOpposite.opHomeomorph.symm.isCompact_preimage.mpr hD))
  have hW₀_norm : ∀ z ∈ W₀, ideleNorm z = 1 := fun z hz ↦ by
    have hfin : IdeleGroup.toFiniteIdele (𝓞 K) K z ∈ FiniteAdeleRing.integralUnits (𝓞 K) K := by
      rw [FiniteAdeleRing.mem_integralUnits_iff_forall_mem_adicCompletionIntegers]
      intro v
      refine ⟨?_, ?_⟩
      · rw [IdeleGroup.coe_toFiniteIdele]
        exact FiniteAdeleRing.mem_integralAdeles.mp hz.1.2 v
      · rw [← map_inv, IdeleGroup.coe_toFiniteIdele]
        exact FiniteAdeleRing.mem_integralAdeles.mp hz.2.2 v
    have hmixed : mixedEmbedding.norm (e (z : AdeleRing (𝓞 K) K).1) = 1 := by
      obtain ⟨y, hyF, hy⟩ := hz.1.1
      rw [← hy, e.apply_symm_apply]
      exact hyF.2
    have hnorm := mixedEmbedding_norm_eq_ideleNorm (K := K) hfin
    rw [hmixed] at hnorm
    exact Units.ext (NNReal.eq hnorm.symm)
  have hW₀_mem : ∀ z : IdeleGroup (𝓞 K) K, ideleNorm z = 1 →
      IdeleGroup.toFiniteIdele (𝓞 K) K z ∈ FiniteAdeleRing.integralUnits (𝓞 K) K →
      ∃ u : (𝓞 K)ˣ,
        z * IdeleGroup.unitEmbedding (𝓞 K) K (Units.map (algebraMap (𝓞 K) K) u) ∈ W₀ := by
    intro z hz hzf
    have hnorm : mixedEmbedding.norm (e (z : AdeleRing (𝓞 K) K).1) = 1 := by
      rw [mixedEmbedding_norm_eq_ideleNorm (K := K) hzf, hz, Units.val_one, NNReal.coe_one]
    obtain ⟨u, hu⟩ := fundamentalCone.exists_unit_smul_mem (hnorm ▸ one_ne_zero)
    refine ⟨u, ?_⟩
    set z' := z * IdeleGroup.unitEmbedding (𝓞 K) K (Units.map (algebraMap (𝓞 K) K) u)
    have he : e (z' : AdeleRing (𝓞 K) K).1 = u • e (z : AdeleRing (𝓞 K) K).1 := by
      rw [unitSMul_smul, InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp, ← map_mul,
        show (z' : AdeleRing (𝓞 K) K).1 = (z : AdeleRing (𝓞 K) K).1 *
          (IdeleGroup.unitEmbedding (𝓞 K) K (Units.map (algebraMap (𝓞 K) K) u) :
            AdeleRing (𝓞 K) K).1 from rfl,
        IdeleGroup.val_unitEmbedding_apply, mul_comm]
      refine congrArg _ (congrArg (· * _) (funext fun w ↦ ?_))
      rw [AdeleRing.algebraMap_fst_apply, InfiniteAdeleRing.algebraMap_apply, Units.coe_map,
        MonoidHom.coe_ofClass]
    have hF' : e (z' : AdeleRing (𝓞 K) K).1 ∈ F := by
      rw [he]
      exact ⟨subset_closure ⟨hu, by simp [hnorm]⟩, by simp [hnorm]⟩
    have hf' : IdeleGroup.toFiniteIdele (𝓞 K) K z' ∈ FiniteAdeleRing.integralUnits (𝓞 K) K := by
      rw [map_mul, IdeleGroup.toFiniteIdele_unitEmbedding]
      exact mul_mem hzf (FiniteAdeleRing.unitEmbedding_map_algebraMap_mem_integralUnits u)
    have hint := FiniteAdeleRing.mem_integralUnits_iff_forall_mem_adicCompletionIntegers.mp hf'
    refine ⟨⟨⟨e (z' : AdeleRing (𝓞 K) K).1, hF', e.symm_apply_apply _⟩,
        FiniteAdeleRing.mem_integralAdeles.mpr fun v ↦ ?_⟩,
      ⟨⟨Ring.inverse (e (z' : AdeleRing (𝓞 K) K).1), ⟨_, hF', rfl⟩, ?_⟩,
        FiniteAdeleRing.mem_integralAdeles.mpr fun v ↦ ?_⟩⟩
    · simpa [IdeleGroup.coe_toFiniteIdele] using (hint v).1
    · rw [e.symm_apply_eq]
      exact Ring.inverse_unit (ideleToMixedUnits z')
    · simpa [← map_inv, IdeleGroup.coe_toFiniteIdele] using (hint v).2
  choose b hb1 hbc using ClassGroup.exists_ideleNorm_eq_one_and_toClassGroup_eq (K := K)
  refine ⟨⋃ c : ClassGroup (𝓞 K), (fun z ↦ b c * z) '' W₀,
    isCompact_iUnion fun c ↦ hW₀_compact.image (continuous_const.mul continuous_id),
    ?_, ?_⟩
  · intro w hw
    rw [Set.mem_iUnion] at hw
    obtain ⟨c, z, hz, rfl⟩ := hw
    rw [map_mul, hb1 c, hW₀_norm z hz, one_mul]
  · intro x hx
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    have ha : ideleNorm a = 1 := by simpa using hx
    set c := FiniteAdeleRing.toClassGroup (𝓞 K) K (IdeleGroup.toFiniteIdele (𝓞 K) K a)
    have hker : IdeleGroup.toFiniteIdele (𝓞 K) K (a * (b c)⁻¹) ∈
        FiniteAdeleRing.integralUnits (𝓞 K) K ⊔ (FiniteAdeleRing.unitEmbedding (𝓞 K) K).range := by
      rw [← FiniteAdeleRing.ker_toClassGroup, MonoidHom.mem_ker, map_mul, map_mul, map_inv, map_inv,
        hbc, mul_inv_cancel]
    obtain ⟨f, hf, _, ⟨y, rfl⟩, hfy⟩ := Subgroup.mem_sup.mp hker
    set z := a * (b c)⁻¹ * (IdeleGroup.unitEmbedding (𝓞 K) K y)⁻¹
    have hz1 : ideleNorm z = 1 := by simp [z, ha, hb1]
    have hzf : IdeleGroup.toFiniteIdele (𝓞 K) K z ∈ FiniteAdeleRing.integralUnits (𝓞 K) K := by
      rw [map_mul, map_inv, IdeleGroup.toFiniteIdele_unitEmbedding, ← hfy, mul_inv_cancel_right]
      exact hf
    obtain ⟨u, hu⟩ := hW₀_mem z hz1 hzf
    refine ⟨b c * (z * IdeleGroup.unitEmbedding (𝓞 K) K (Units.map (algebraMap (𝓞 K) K) u)),
      Set.mem_iUnion.mpr ⟨c, _, hu, rfl⟩, ?_⟩
    rw [QuotientGroup.eq]
    have h : (b c * (z * IdeleGroup.unitEmbedding (𝓞 K) K (Units.map (algebraMap (𝓞 K) K) u)))⁻¹ *
        a = IdeleGroup.unitEmbedding (𝓞 K) K (y * (Units.map (algebraMap (𝓞 K) K) u)⁻¹) := by
      simp only [z, map_mul, map_inv]
      simp [mul_comm, mul_left_comm]
    rw [h]
    exact ⟨_, rfl⟩

/-! ### 3. Shared Finite-Adelic Neighborhood Support Lemma and Continuity -/

/-- For any fixed finite-adelic test parameters `(finCenter, finScale)` and base idele `w₀`, the
open neighborhood `finNbhd` of `w₀` in `IdeleGroup (𝓞 K) K` on which the finite support of
`w ↦ 1_{finCenter + finScale · 𝒪̂_K}(w · q)` is contained in a fixed shifted fractional ideal
`q₀ + I` depending only on `w₀`. -/
private def finNbhd (finCenter : FiniteAdeleRing (𝓞 K) K)
    (finScale : (FiniteAdeleRing (𝓞 K) K)ˣ) (w₀ : IdeleGroup (𝓞 K) K) :
    Set (IdeleGroup (𝓞 K) K) :=
  {w | (IdeleGroup.toFiniteIdele (𝓞 K) K w₀)⁻¹ * IdeleGroup.toFiniteIdele (𝓞 K) K w ∈
      FiniteAdeleRing.integralUnits (𝓞 K) K ∧
    ((finScale⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val *
      ((((IdeleGroup.toFiniteIdele (𝓞 K) K w)⁻¹ *
          IdeleGroup.toFiniteIdele (𝓞 K) K w₀ : (FiniteAdeleRing (𝓞 K) K)ˣ).val - 1) *
        finCenter)) ∈ FiniteAdeleRing.integralAdeles (𝓞 K) K}

private theorem isOpen_finNbhd (finCenter : FiniteAdeleRing (𝓞 K) K)
    (finScale : (FiniteAdeleRing (𝓞 K) K)ˣ) (w₀ : IdeleGroup (𝓞 K) K) :
    IsOpen (finNbhd finCenter finScale w₀) := by
  have h1 : IsOpen {w : IdeleGroup (𝓞 K) K |
      (IdeleGroup.toFiniteIdele (𝓞 K) K w₀)⁻¹ * IdeleGroup.toFiniteIdele (𝓞 K) K w ∈
        FiniteAdeleRing.integralUnits (𝓞 K) K} :=
    (TauCeti.isOpen_integralUnits (𝓞 K) K).preimage
      (continuous_const.mul (continuous_toFiniteIdele (K := K)))
  have h2 : IsOpen {w : IdeleGroup (𝓞 K) K |
      ((finScale⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val *
        ((((IdeleGroup.toFiniteIdele (𝓞 K) K w)⁻¹ *
            IdeleGroup.toFiniteIdele (𝓞 K) K w₀ : (FiniteAdeleRing (𝓞 K) K)ˣ).val - 1) *
          finCenter)) ∈ FiniteAdeleRing.integralAdeles (𝓞 K) K} := by
    refine (FiniteAdeleRing.isOpen_integralAdeles (𝓞 K) K).preimage ?_
    have hcont : Continuous fun w : IdeleGroup (𝓞 K) K ↦
        (((IdeleGroup.toFiniteIdele (𝓞 K) K w)⁻¹ *
            IdeleGroup.toFiniteIdele (𝓞 K) K w₀ : (FiniteAdeleRing (𝓞 K) K)ˣ) :
          FiniteAdeleRing (𝓞 K) K) :=
      Units.continuous_val.comp
        ((continuous_toFiniteIdele (K := K)).inv.mul continuous_const)
    exact continuous_const.mul ((hcont.sub continuous_const).mul continuous_const)
  exact h1.inter h2

private theorem mem_finNbhd_self (finCenter : FiniteAdeleRing (𝓞 K) K)
    (finScale : (FiniteAdeleRing (𝓞 K) K)ˣ) (w₀ : IdeleGroup (𝓞 K) K) :
    w₀ ∈ finNbhd finCenter finScale w₀ := by
  refine ⟨?_, ?_⟩
  · rw [inv_mul_cancel]; exact one_mem _
  · rw [inv_mul_cancel, Units.val_one, sub_self, zero_mul, mul_zero]; exact zero_mem _

private theorem mem_ideal_of_mem_finNbhd {finCenter : FiniteAdeleRing (𝓞 K) K}
    {finScale : (FiniteAdeleRing (𝓞 K) K)ˣ} {w₀ w : IdeleGroup (𝓞 K) K}
    (hw : w ∈ finNbhd finCenter finScale w₀)
    {q₀ : K}
    (hq₀ : (((IdeleGroup.toFiniteIdele (𝓞 K) K w₀)⁻¹ * finScale)⁻¹ :
        (FiniteAdeleRing (𝓞 K) K)ˣ).val *
      (((IdeleGroup.toFiniteIdele (𝓞 K) K w₀)⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val * finCenter -
        algebraMap K (FiniteAdeleRing (𝓞 K) K) q₀) ∈ FiniteAdeleRing.integralAdeles (𝓞 K) K)
    {q : K}
    (hmem : ((finScale⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val *
      (((w : AdeleRing (𝓞 K) K) * algebraMap K (AdeleRing (𝓞 K) K) q).2 - finCenter)) ∈
        FiniteAdeleRing.integralAdeles (𝓞 K) K) :
    q - q₀ ∈ (FiniteAdeleRing.toFractionalIdeal
      ((IdeleGroup.toFiniteIdele (𝓞 K) K w₀)⁻¹ * finScale) : FractionalIdeal (𝓞 K)⁰ K) := by
  set gf₀ := IdeleGroup.toFiniteIdele (𝓞 K) K w₀
  set gf := IdeleGroup.toFiniteIdele (𝓞 K) K w
  set b' : (FiniteAdeleRing (𝓞 K) K)ˣ := gf₀⁻¹ * finScale
  set a' : FiniteAdeleRing (𝓞 K) K := (gf₀⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val * finCenter
  have hunit_inv : gf⁻¹ * gf₀ ∈ FiniteAdeleRing.integralUnits (𝓞 K) K := by
    have : gf⁻¹ * gf₀ = (gf₀⁻¹ * gf)⁻¹ := by group
    rw [this]; exact inv_mem hw.1
  have hunit_inv_int : ((gf⁻¹ * gf₀ : (FiniteAdeleRing (𝓞 K) K)ˣ) :
      FiniteAdeleRing (𝓞 K) K) ∈ FiniteAdeleRing.integralAdeles (𝓞 K) K :=
    FiniteAdeleRing.mem_integralAdeles.mpr fun v ↦
      (FiniteAdeleRing.mem_integralUnits_iff_forall_mem_adicCompletionIntegers.mp hunit_inv v).1
  have h2 : ((w : AdeleRing (𝓞 K) K) * algebraMap K (AdeleRing (𝓞 K) K) q).2 =
      (gf : FiniteAdeleRing (𝓞 K) K) * algebraMap K (FiniteAdeleRing (𝓞 K) K) q := by
    rw [IdeleGroup.coe_toFiniteIdele]; rfl
  rw [h2] at hmem
  have hmul1 : ((gf⁻¹ * gf₀ : (FiniteAdeleRing (𝓞 K) K)ˣ).val *
      ((finScale⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val *
        ((gf : FiniteAdeleRing (𝓞 K) K) * algebraMap K (FiniteAdeleRing (𝓞 K) K) q -
          finCenter))) ∈ FiniteAdeleRing.integralAdeles (𝓞 K) K :=
    mul_mem hunit_inv_int hmem
  have hdiff_id : ((b'⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val *
      algebraMap K (FiniteAdeleRing (𝓞 K) K) (q - q₀)) =
      ((gf⁻¹ * gf₀ : (FiniteAdeleRing (𝓞 K) K)ˣ).val *
        ((finScale⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val *
          ((gf : FiniteAdeleRing (𝓞 K) K) * algebraMap K (FiniteAdeleRing (𝓞 K) K) q -
            finCenter))) +
      ((finScale⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val *
        (((gf⁻¹ * gf₀ : (FiniteAdeleRing (𝓞 K) K)ˣ).val - 1) * finCenter)) +
      ((b'⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val *
        (a' - algebraMap K (FiniteAdeleRing (𝓞 K) K) q₀)) := by
    have hb'inv : (b'⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val =
        (finScale⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val * (gf₀ : FiniteAdeleRing (𝓞 K) K) := by
      simp only [b', mul_inv_rev, inv_inv, Units.val_mul]
    have hcancel1 : (gf⁻¹ * gf₀ : (FiniteAdeleRing (𝓞 K) K)ˣ).val *
        (gf : FiniteAdeleRing (𝓞 K) K) = (gf₀ : FiniteAdeleRing (𝓞 K) K) := by
      rw [← Units.val_mul]
      congr 1
      rw [mul_comm gf⁻¹ gf₀, mul_assoc, inv_mul_cancel, mul_one]
    have hcancel2 : (gf₀ : FiniteAdeleRing (𝓞 K) K) *
        (gf₀⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    rw [map_sub, hb'inv]
    dsimp only [a']
    calc (finScale⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val * (gf₀ : FiniteAdeleRing (𝓞 K) K) *
            (algebraMap K (FiniteAdeleRing (𝓞 K) K) q -
              algebraMap K (FiniteAdeleRing (𝓞 K) K) q₀)
        = (finScale⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val *
            ((gf⁻¹ * gf₀ : (FiniteAdeleRing (𝓞 K) K)ˣ).val * (gf : FiniteAdeleRing (𝓞 K) K)) *
            algebraMap K (FiniteAdeleRing (𝓞 K) K) q -
          (finScale⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val * (gf₀ : FiniteAdeleRing (𝓞 K) K) *
            algebraMap K (FiniteAdeleRing (𝓞 K) K) q₀ := by rw [hcancel1]; ring
      _ = (gf⁻¹ * gf₀ : (FiniteAdeleRing (𝓞 K) K)ˣ).val *
            ((finScale⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val *
              ((gf : FiniteAdeleRing (𝓞 K) K) * algebraMap K (FiniteAdeleRing (𝓞 K) K) q -
                finCenter)) +
          (finScale⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val *
            (((gf⁻¹ * gf₀ : (FiniteAdeleRing (𝓞 K) K)ˣ).val - 1) * finCenter) +
          ((finScale⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val *
            (((gf₀ : FiniteAdeleRing (𝓞 K) K) *
              (gf₀⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val) * finCenter) -
          (finScale⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val * (gf₀ : FiniteAdeleRing (𝓞 K) K) *
            algebraMap K (FiniteAdeleRing (𝓞 K) K) q₀) := by rw [hcancel2, one_mul]; ring
      _ = _ := by ring
  rw [← algebraMap_mem_mul_integralAdeles_iff b' (q - q₀), hdiff_id]
  exact add_mem (add_mem hmul1 hw.2) hq₀

/-- Continuity of the full `K`-sum of a single `AdelicBasisElem K` on `IdeleGroup (𝓞 K) K`. -/
private theorem continuous_tsum_basisElem_mul (e : AdelicBasisElem K) :
    Continuous fun g : IdeleGroup (𝓞 K) K ↦
      ∑' q : K, e.eval ((g : AdeleRing (𝓞 K) K) * algebraMap K (AdeleRing (𝓞 K) K) q) := by
  classical
  refine continuous_iff_continuousAt.mpr fun g₀ ↦ ?_
  set gf₀ := IdeleGroup.toFiniteIdele (𝓞 K) K g₀
  set M : ℝ := ‖((ideleToMixedUnits g₀)⁻¹ : (mixedSpace K)ˣ).val‖ + 1
  have hM_pos : 0 < M := by positivity
  let U_inf : Set (IdeleGroup (𝓞 K) K) :=
    {g | ‖((ideleToMixedUnits g)⁻¹ : (mixedSpace K)ˣ).val‖ < M}
  have hU_open : IsOpen (finNbhd e.finCenter e.finScale g₀ ∩ U_inf) :=
    (isOpen_finNbhd e.finCenter e.finScale g₀).inter
      (isOpen_lt (continuous_norm.comp continuous_ideleToMixedUnits_inv_val) continuous_const)
  have hg₀_U : g₀ ∈ finNbhd e.finCenter e.finScale g₀ ∩ U_inf :=
    ⟨mem_finNbhd_self e.finCenter e.finScale g₀,
      lt_add_one (‖((ideleToMixedUnits g₀)⁻¹ : (mixedSpace K)ˣ).val‖)⟩
  set b' : (FiniteAdeleRing (𝓞 K) K)ˣ := gf₀⁻¹ * e.finScale
  set a' : FiniteAdeleRing (𝓞 K) K := (gf₀⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val * e.finCenter
  obtain ⟨q₀, hq₀⟩ := exists_sub_algebraMap_mem_mul_integralAdeles b' a'
  set I : (FractionalIdeal (𝓞 K)⁰ K)ˣ := FiniteAdeleRing.toFractionalIdeal b'
  set L : Submodule ℤ (mixedSpace K) := mixedEmbedding.idealLattice K I
  set k : ℕ := Module.finrank ℤ L + 1
  set C : ℝ := 2 ^ k * (Finset.Iic (k, 0)).sup
    (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℝ m.1 m.2) e.arch
  have hC : ∀ y : mixedSpace K, (1 + ‖y‖) ^ k * ‖e.arch y‖ ≤ C := fun y ↦ by
    simpa [C] using e.arch.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k, 0)) (k := k) (n := 0)
      le_rfl le_rfl y
  have hC_nonneg : 0 ≤ C := by
    have := hC 0
    exact (show 0 ≤ (1 + ‖(0 : mixedSpace K)‖) ^ k * ‖e.arch 0‖ by positivity).trans this
  set R : ℝ := ‖mixedEmbedding K q₀‖
  let uL : L → ℝ := fun ℓ ↦
    C * (max 1 M * (1 + R)) ^ k * ((1 + ‖(ℓ : mixedSpace K)‖) ^ k)⁻¹
  have huL : Summable uL :=
    (ZLattice.summable_one_add_norm_pow_inv L (r := k) (by omega)).mul_left _
  let emb : L → K := fun ℓ ↦ q₀ + ((mixedEmbedding.mem_idealLattice K I).mp ℓ.property).choose
  have hemb_eq : ∀ ℓ : L,
      mixedEmbedding K (((mixedEmbedding.mem_idealLattice K I).mp ℓ.property).choose) = ℓ.val :=
    fun ℓ ↦ ((mixedEmbedding.mem_idealLattice K I).mp ℓ.property).choose_spec.2
  have hemb_inj : Function.Injective emb := fun ℓ₁ ℓ₂ h ↦ by
    apply Subtype.ext
    have h1 := add_left_cancel h
    rw [← hemb_eq ℓ₁, ← hemb_eq ℓ₂, h1]
  let uK : K → ℝ := fun q ↦
    if hq : q - q₀ ∈ (I : FractionalIdeal (𝓞 K)⁰ K) then
      uL ⟨mixedEmbedding K (q - q₀), (mixedEmbedding.mem_idealLattice K I).mpr ⟨q - q₀, hq, rfl⟩⟩
    else 0
  have huK : Summable uK := by
    refine (Function.Injective.summable_iff hemb_inj ?_).mp ?_
    · intro q hq
      by_cases hI : q - q₀ ∈ (I : FractionalIdeal (𝓞 K)⁰ K)
      · exfalso
        let ℓ : L := ⟨mixedEmbedding K (q - q₀),
          (mixedEmbedding.mem_idealLattice K I).mpr ⟨q - q₀, hI, rfl⟩⟩
        apply hq; refine ⟨ℓ, ?_⟩
        have hinj := mixedEmbedding_injective K (hemb_eq ℓ)
        dsimp only [emb]; rw [hinj]; abel
      · simp [uK, hI]
    · refine huL.congr fun ℓ ↦ ?_
      have hmem : emb ℓ - q₀ ∈ (I : FractionalIdeal (𝓞 K)⁰ K) := by
        simpa [emb] using ((mixedEmbedding.mem_idealLattice K I).mp ℓ.property).choose_spec.1
      change uL ℓ = if hq : emb ℓ - q₀ ∈ (I : FractionalIdeal (𝓞 K)⁰ K) then
        uL ⟨mixedEmbedding K (emb ℓ - q₀), _⟩ else 0
      simp only [hmem, ↓reduceDIte]
      congr 1; apply Subtype.ext; simpa [emb] using (hemb_eq ℓ).symm
  have hdom : ∀ q : K, ∀ g ∈ finNbhd e.finCenter e.finScale g₀ ∩ U_inf,
      ‖e.eval ((g : AdeleRing (𝓞 K) K) * algebraMap K (AdeleRing (𝓞 K) K) q)‖ ≤ uK q := by
    intro q g hg
    rw [AdelicBasisElem.eval_def]
    by_cases hmem : ((g : AdeleRing (𝓞 K) K) * algebraMap K (AdeleRing (𝓞 K) K) q) ∈
        {y : AdeleRing (𝓞 K) K |
          ((e.finScale⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val * (y.2 - e.finCenter)) ∈
            FiniteAdeleRing.integralAdeles (𝓞 K) K}
    · have hqI : q - q₀ ∈ (I : FractionalIdeal (𝓞 K)⁰ K) :=
        mem_ideal_of_mem_finNbhd hg.1 hq₀ hmem
      rw [Set.indicator_of_mem hmem, norm_mul, norm_finiteAddChar, mul_one]
      simp only [uK, hqI, ↓reduceDIte, uL]
      set y : mixedSpace K := InfiniteAdeleRing.ringEquiv_mixedSpace K
        ((g : AdeleRing (𝓞 K) K) * algebraMap K (AdeleRing (𝓞 K) K) q).1
      have hy_eq : y = (ideleToMixedUnits g : mixedSpace K) * mixedEmbedding K q := by
        simp only [y, ideleToMixedUnits_val, AdeleRing.fst_mul, map_mul,
          AdeleRing.algebraMap_fst_def, ← InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp]
      have hnorm_q : ‖mixedEmbedding K q‖ ≤ M * ‖y‖ := by
        have h1 := norm_le_norm_inv_mul_norm_mul (a := ideleToMixedUnits g) (mixedEmbedding K q)
        rw [← hy_eq] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right (le_of_lt hg.2) (norm_nonneg y))
      have hnorm_sub : ‖mixedEmbedding K (q - q₀)‖ ≤ R + ‖mixedEmbedding K q‖ := by
        rw [map_sub]; have := norm_sub_le (mixedEmbedding K q) (mixedEmbedding K q₀); linarith
      have hpeetre : 1 + ‖mixedEmbedding K (q - q₀)‖ ≤ (max 1 M * (1 + R)) * (1 + ‖y‖) := by
        have h1M : 1 ≤ max 1 M := le_max_left _ _
        have hMM : M ≤ max 1 M := le_max_right _ _
        have hR0 : 0 ≤ R := norm_nonneg _
        have hy0 : 0 ≤ ‖y‖ := norm_nonneg _
        have hM0 : 0 ≤ M := hM_pos.le
        have hRM : 0 ≤ R * (M * ‖y‖) := by positivity
        have hstep1 : 1 + ‖mixedEmbedding K (q - q₀)‖ ≤ (1 + R) + M * ‖y‖ := by linarith
        have hstep2 : (1 + R) + M * ‖y‖ ≤ (1 + R) * (1 + M * ‖y‖) := by linarith
        have hstep3 : 1 + M * ‖y‖ ≤ max 1 M * (1 + ‖y‖) := by nlinarith
        calc 1 + ‖mixedEmbedding K (q - q₀)‖ ≤ (1 + R) * (1 + M * ‖y‖) := hstep1.trans hstep2
          _ ≤ (1 + R) * (max 1 M * (1 + ‖y‖)) := mul_le_mul_of_nonneg_left hstep3 (by linarith)
          _ = (max 1 M * (1 + R)) * (1 + ‖y‖) := by ring
      have hpos : 0 < (1 + ‖mixedEmbedding K (q - q₀)‖) ^ k := by positivity
      rw [← div_eq_mul_inv, le_div_iff₀ hpos]
      calc ‖e.arch y‖ * (1 + ‖mixedEmbedding K (q - q₀)‖) ^ k
          ≤ ‖e.arch y‖ * ((max 1 M * (1 + R)) ^ k * (1 + ‖y‖) ^ k) := by rw [← mul_pow]; gcongr
        _ = (max 1 M * (1 + R)) ^ k * ((1 + ‖y‖) ^ k * ‖e.arch y‖) := by ring
        _ ≤ (max 1 M * (1 + R)) ^ k * C := by gcongr; exact hC y
        _ = C * (max 1 M * (1 + R)) ^ k := mul_comm _ _
    · rw [Set.indicator_of_notMem hmem, norm_zero]
      by_cases hqI : q - q₀ ∈ (I : FractionalIdeal (𝓞 K)⁰ K)
      · simp only [uK, hqI, ↓reduceDIte, uL]; have hR0 : 0 ≤ R := norm_nonneg _; positivity
      · simp [uK, hqI]
  exact (continuousOn_tsum
    (fun q ↦ (e.continuous_eval.comp (Units.continuous_val.mul continuous_const)).continuousOn)
    huK hdom).continuousAt (hU_open.mem_nhds hg₀_U)

/-- The global adelic theta function `adelicTheta K f` is continuous on `IdeleGroup (𝓞 K) K`. -/
@[continuity, fun_prop]
theorem continuous_adelicTheta (f : AdelicSchwartz K) : Continuous (adelicTheta K f) := by
  have htsum : Continuous fun g : IdeleGroup (𝓞 K) K ↦
      ∑' q : K, f ((g : AdeleRing (𝓞 K) K) * algebraMap K (AdeleRing (𝓞 K) K) q) := by
    simp_rw [AdelicSchwartz.eval_eq_sum]
    induction f.terms with
    | nil => simpa using continuous_const
    | cons e rest ih =>
      have hfun : (fun g : IdeleGroup (𝓞 K) K ↦
          ∑' q : K, ((e :: rest).map fun e' ↦
            e'.eval ((g : AdeleRing (𝓞 K) K) * algebraMap K (AdeleRing (𝓞 K) K) q)).sum) =
          fun g : IdeleGroup (𝓞 K) K ↦
            (∑' q : K, e.eval ((g : AdeleRing (𝓞 K) K) * algebraMap K (AdeleRing (𝓞 K) K) q)) +
            (∑' q : K, (rest.map fun e' ↦
              e'.eval ((g : AdeleRing (𝓞 K) K) * algebraMap K (AdeleRing (𝓞 K) K) q)).sum) := by
        funext g
        simp only [List.map_cons, List.sum_cons]
        have h1 := (summable_norm_basisElem_mul e g).of_norm
        have h2 : Summable fun q : K ↦ (rest.map fun e' ↦
            e'.eval ((g : AdeleRing (𝓞 K) K) * algebraMap K (AdeleRing (𝓞 K) K) q)).sum := by
          simpa only [AdelicSchwartz.eval_eq_sum] using summable_adelicSchwartz_mul ⟨rest⟩ g
        exact h1.tsum_add h2
      rw [hfun]
      exact (continuous_tsum_basisElem_mul e).add ih
  have heq : adelicTheta K f = fun g : IdeleGroup (𝓞 K) K ↦
      (∑' q : K, f ((g : AdeleRing (𝓞 K) K) * algebraMap K (AdeleRing (𝓞 K) K) q)) - f 0 := by
    funext g
    rw [tsum_adelicSchwartz_mul_eq_zero_add_adelicTheta, add_sub_cancel_left]
  rw [heq]
  exact htsum.sub continuous_const

/-- The global adelic theta function `adelicThetaClass K f` is continuous on
`IdeleClassGroup (𝓞 K) K`. -/
@[continuity, fun_prop]
theorem continuous_adelicThetaClass (f : AdelicSchwartz K) : Continuous (adelicThetaClass K f) := by
  refine (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr ?_
  have hcomp : adelicThetaClass K f ∘ (QuotientGroup.mk : IdeleGroup (𝓞 K) K →
      IdeleClassGroup (𝓞 K) K) = adelicTheta K f :=
    funext fun g ↦ adelicThetaClass_mk f g
  rw [hcomp]
  exact continuous_adelicTheta f

/-! ### 4. Uniform Schwartz-Seminorm Bounds and Rapid Decay -/

/-- Uniform Schwartz-seminorm rapid-decay bound on `|x|_K ≥ 1` for any fixed finite-adelic test
parameters `(finCenter, finScale, finFreq)` and any decay exponent `N : ℕ`. -/
theorem exists_seminorm_bound_basisTheta_of_one_le
    (finCenter : FiniteAdeleRing (𝓞 K) K)
    (finScale : (FiniteAdeleRing (𝓞 K) K)ˣ)
    (finFreq : FiniteAdeleRing (𝓞 K) K)
    (N : ℕ) :
    ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ (φ : 𝓢(mixedSpace K, ℂ)) (x : IdeleClassGroup (𝓞 K) K),
        1 ≤ ideleClassNormReal K x →
        ‖adelicThetaClass K (AdelicSchwartz.ofBasis ⟨φ, finCenter, finScale, finFreq⟩) x‖ ≤
          C * (SchwartzMap.seminorm ℝ k 0 φ) * (ideleClassNormReal K x) ^ (-(N : ℤ)) := by
  classical
  obtain ⟨W, hW_compact, _, hW_cover⟩ := exists_isCompact_ideleNormOne_cover K
  have hW_inv_cont : Continuous (fun w : IdeleGroup (𝓞 K) K ↦
      ‖((ideleToMixedUnits w)⁻¹ : (mixedSpace K)ˣ).val‖) :=
    continuous_norm.comp continuous_ideleToMixedUnits_inv_val
  obtain ⟨M_inf, hM_inf_bound⟩ :=
    (hW_compact.image hW_inv_cont).isBounded.subset_closedBall 0
  set M : ℝ := max 1 M_inf
  have hM_pos : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  have hW_inv_le : ∀ w ∈ W, ‖((ideleToMixedUnits w)⁻¹ : (mixedSpace K)ˣ).val‖ ≤ M := fun w hw ↦ by
    have hmem : ‖((ideleToMixedUnits w)⁻¹ : (mixedSpace K)ˣ).val‖ ∈ Metric.closedBall
        (0 : ℝ) M_inf :=
      hM_inf_bound ⟨w, hw, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      at hmem
    exact hmem.trans (le_max_right _ _)
  obtain ⟨S, hS_cover⟩ := hW_compact.elim_finite_subcover
    (finNbhd finCenter finScale) (isOpen_finNbhd finCenter finScale)
    (fun w _ ↦ Set.mem_iUnion.mpr ⟨w, mem_finNbhd_self finCenter finScale w⟩)
  let bOf (w₀ : IdeleGroup (𝓞 K) K) : (FiniteAdeleRing (𝓞 K) K)ˣ :=
    (IdeleGroup.toFiniteIdele (𝓞 K) K w₀)⁻¹ * finScale
  let aOf (w₀ : IdeleGroup (𝓞 K) K) : FiniteAdeleRing (𝓞 K) K :=
    ((IdeleGroup.toFiniteIdele (𝓞 K) K w₀)⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val * finCenter
  let qOf (w₀ : IdeleGroup (𝓞 K) K) : K :=
    (exists_sub_algebraMap_mem_mul_integralAdeles (bOf w₀) (aOf w₀)).choose
  have hqOf (w₀ : IdeleGroup (𝓞 K) K) :=
    (exists_sub_algebraMap_mem_mul_integralAdeles (bOf w₀) (aOf w₀)).choose_spec
  let IOf (w₀ : IdeleGroup (𝓞 K) K) : (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
    FiniteAdeleRing.toFractionalIdeal (bOf w₀)
  let LOf (w₀ : IdeleGroup (𝓞 K) K) : Submodule ℤ (mixedSpace K) :=
    mixedEmbedding.idealLattice K (IOf w₀)
  set d : ℕ := Module.finrank ℚ K
  have hd_pos : 0 < d := Module.finrank_pos
  set k : ℕ := max (N * d) (d + 1)
  have hk_rank : ∀ w₀ : IdeleGroup (𝓞 K) K, Module.finrank ℤ (LOf w₀) < k := fun w₀ ↦ by
    have hr : Module.finrank ℤ (LOf w₀) = d := by
      rw [ZLattice.rank ℝ (LOf w₀), mixedEmbedding.finrank]
    rw [hr]
    exact lt_of_lt_of_le (Nat.lt_succ_self d) (le_max_right _ _)
  have hsum_w₀ : ∀ w₀ : IdeleGroup (𝓞 K) K,
      Summable fun ℓ : LOf w₀ ↦
        if mixedEmbedding K (qOf w₀) + (ℓ : mixedSpace K) = 0 then (0 : ℝ)
        else ‖mixedEmbedding K (qOf w₀) + (ℓ : mixedSpace K)‖ ^ (-(k : ℤ)) := fun w₀ ↦ by
    have h := ZLattice.summable_norm_sub_inv_pow (LOf w₀) k (hk_rank w₀)
      (-mixedEmbedding K (qOf w₀))
    refine h.of_nonneg_of_le (fun ℓ ↦ by split_ifs <;> positivity) fun ℓ ↦ ?_
    split_ifs with h0
    · positivity
    · rw [sub_neg_eq_add, add_comm, zpow_neg, zpow_natCast, inv_pow]
  let Sval (w₀ : IdeleGroup (𝓞 K) K) : ℝ :=
    ∑' ℓ : LOf w₀,
      if mixedEmbedding K (qOf w₀) + (ℓ : mixedSpace K) = 0 then (0 : ℝ)
      else ‖mixedEmbedding K (qOf w₀) + (ℓ : mixedSpace K)‖ ^ (-(k : ℤ))
  have hSval_nonneg : ∀ w₀, 0 ≤ Sval w₀ := fun w₀ ↦
    tsum_nonneg fun _ ↦ by split_ifs <;> positivity
  set C_sum : ℝ := ∑ w₀ ∈ S, Sval w₀
  have hC_sum_nonneg : 0 ≤ C_sum := Finset.sum_nonneg fun w₀ _ ↦ hSval_nonneg w₀
  refine ⟨k, M ^ k * C_sum, by positivity, fun φ x hx_ge ↦ ?_⟩
  set t : ℝ := ideleClassNormReal K x
  have ht_pos : 0 < t := ideleClassNormReal_pos x
  set dt := diagPosIdele K t ht_pos
  have hdt_norm : ideleNormReal K dt = t := ideleNormReal_diagPosIdele t ht_pos
  set y : IdeleClassGroup (𝓞 K) K := (dt : IdeleClassGroup (𝓞 K) K)⁻¹ * x
  have hy_norm : ideleClassNorm y = 1 := by
    apply Units.ext; apply NNReal.eq
    change ideleClassNormReal K y = 1
    rw [ideleClassNormReal_mul, ideleClassNormReal_inv, ideleClassNormReal_mk, hdt_norm,
      inv_mul_cancel₀ ht_pos.ne']
  obtain ⟨w, hwW, hwy⟩ := hW_cover y hy_norm
  have hx_eq : x = ((dt * w : IdeleGroup (𝓞 K) K) : IdeleClassGroup (𝓞 K) K) := by
    change x = (dt : IdeleClassGroup (𝓞 K) K) * (w : IdeleClassGroup (𝓞 K) K)
    rw [hwy]; dsimp only [y]; rw [mul_inv_cancel_left]
  have hw_cov := hS_cover hwW
  simp only [Set.mem_iUnion] at hw_cov
  obtain ⟨w₀, hw₀S, hw_nbhd⟩ := hw_cov
  set eB : AdelicBasisElem K := ⟨φ, finCenter, finScale, finFreq⟩
  set g : IdeleGroup (𝓞 K) K := dt * w
  have htheta_eq : adelicThetaClass K (AdelicSchwartz.ofBasis eB) x =
      ∑' q : Kˣ, eB.eval ((g : AdeleRing (𝓞 K) K) * algebraMap K (AdeleRing (𝓞 K) K) (q : K)) := by
    rw [hx_eq, adelicThetaClass_mk, adelicTheta_def]
    exact tsum_congr fun q ↦ AdelicSchwartz.ofBasis_apply eB _
  rw [htheta_eq]
  set P : ℝ := SchwartzMap.seminorm ℝ k 0 φ
  have hP_nonneg : 0 ≤ P := apply_nonneg _ _
  have hterm_bound : ∀ q : Kˣ,
      ‖eB.eval ((g : AdeleRing (𝓞 K) K) * algebraMap K (AdeleRing (𝓞 K) K) (q : K))‖ ≤
        if (q : K) - qOf w₀ ∈ (IOf w₀ : FractionalIdeal (𝓞 K)⁰ K) then
          M ^ k * P * t ^ (-(N : ℤ)) * ‖mixedEmbedding K (q : K)‖ ^ (-(k : ℤ))
        else 0 := fun q ↦ by
    rw [AdelicBasisElem.eval_def]
    by_cases hmem : ((g : AdeleRing (𝓞 K) K) * algebraMap K (AdeleRing (𝓞 K) K) (q : K)) ∈
        {z : AdeleRing (𝓞 K) K |
          ((finScale⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val * (z.2 - finCenter)) ∈
            FiniteAdeleRing.integralAdeles (𝓞 K) K}
    · have hg2 : ((g : AdeleRing (𝓞 K) K) * algebraMap K (AdeleRing (𝓞 K) K) (q : K)).2 =
          ((w : AdeleRing (𝓞 K) K) * algebraMap K (AdeleRing (𝓞 K) K) (q : K)).2 := by
        have hdt2 : (dt : AdeleRing (𝓞 K) K).2 = 1 := rfl
        change (dt : AdeleRing (𝓞 K) K).2 * (w : AdeleRing (𝓞 K) K).2 *
          (algebraMap K (AdeleRing (𝓞 K) K) (q : K)).2 = _
        rw [hdt2, one_mul]; rfl
      have hmem_w : ((finScale⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val *
          (((w : AdeleRing (𝓞 K) K) * algebraMap K (AdeleRing (𝓞 K) K) (q : K)).2 - finCenter)) ∈
          FiniteAdeleRing.integralAdeles (𝓞 K) K := by rwa [← hg2]
      have hqI : (q : K) - qOf w₀ ∈ (IOf w₀ : FractionalIdeal (𝓞 K)⁰ K) :=
        mem_ideal_of_mem_finNbhd hw_nbhd (hqOf w₀) hmem_w
      rw [Set.indicator_of_mem hmem, norm_mul, norm_finiteAddChar, mul_one]
      simp only [hqI, ↓reduceIte]
      set z : mixedSpace K := InfiniteAdeleRing.ringEquiv_mixedSpace K
        ((g : AdeleRing (𝓞 K) K) * algebraMap K (AdeleRing (𝓞 K) K) (q : K)).1
      set s : ℝ := t ^ ((d : ℝ)⁻¹)
      have hs_pos : 0 < s := Real.rpow_pos_of_pos ht_pos _
      have hz_eq : z = s • ((ideleToMixedUnits w : mixedSpace K) * mixedEmbedding K (q : K)) := by
        simp only [z, g, Units.val_mul, AdeleRing.fst_mul, map_mul, mul_assoc,
          ideleToMixedUnits_val, AdeleRing.algebraMap_fst_def,
          ← InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp]
        exact diagPosIdele_mixed_mul t ht_pos _
      have hnorm_wq : ‖mixedEmbedding K (q : K)‖ ≤
          M * ‖(ideleToMixedUnits w : mixedSpace K) * mixedEmbedding K (q : K)‖ :=
        (norm_le_norm_inv_mul_norm_mul (a := ideleToMixedUnits w) _).trans
          (mul_le_mul_of_nonneg_right (hW_inv_le w hwW) (norm_nonneg _))
      have hnorm_z : ‖z‖ =
          s * ‖(ideleToMixedUnits w : mixedSpace K) * mixedEmbedding K (q : K)‖ := by
        rw [hz_eq, _root_.norm_smul, Real.norm_of_nonneg hs_pos.le]
      have hq_ne : mixedEmbedding K (q : K) ≠ 0 := fun h0 ↦
        q.ne_zero (mixedEmbedding_injective K (by simp at h0))
      have hq_norm_pos : 0 < ‖mixedEmbedding K (q : K)‖ := norm_pos_iff.mpr hq_ne
      have hz_lower : s * M⁻¹ * ‖mixedEmbedding K (q : K)‖ ≤ ‖z‖ := by
        rw [hnorm_z, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hs_pos.le
        rwa [inv_mul_le_iff₀ hM_pos]
      have hφ_le : ‖φ z‖ ≤ P * (s * M⁻¹ * ‖mixedEmbedding K (q : K)‖) ^ (-(k : ℤ)) := by
        have hpow_le : (s * M⁻¹ * ‖mixedEmbedding K (q : K)‖) ^ k ≤ ‖z‖ ^ k :=
          pow_le_pow_left₀ (by positivity) hz_lower k
        have h1 : (s * M⁻¹ * ‖mixedEmbedding K (q : K)‖) ^ k * ‖φ z‖ ≤ P :=
          (mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _)).trans
            (SchwartzMap.norm_pow_mul_le_seminorm ℝ φ k z)
        rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
        exact h1
      have hsk_le : s ^ (-(k : ℤ)) ≤ t ^ (-(N : ℤ)) := by
        have hsk_eq : s ^ (-(k : ℤ)) = t ^ (-((k : ℝ) / d)) := by
          dsimp only [s]; rw [← Real.rpow_intCast, ← Real.rpow_mul ht_pos.le]
          congr 1; push_cast; ring
        rw [hsk_eq, ← Real.rpow_intCast]
        refine Real.rpow_le_rpow_of_exponent_le hx_ge ?_
        have hkd : (N : ℝ) ≤ (k : ℝ) / d := by
          rw [le_div_iff₀ (Nat.cast_pos.mpr hd_pos)]
          exact_mod_cast le_max_left (N * d) (d + 1)
        push_cast; linarith
      have hexp : (s * M⁻¹ * ‖mixedEmbedding K (q : K)‖) ^ (-(k : ℤ)) =
          M ^ k * s ^ (-(k : ℤ)) * ‖mixedEmbedding K (q : K)‖ ^ (-(k : ℤ)) := by
        rw [mul_zpow, mul_zpow, inv_zpow, zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, inv_inv]
        ring
      calc ‖φ z‖ ≤ P * (s * M⁻¹ * ‖mixedEmbedding K (q : K)‖) ^ (-(k : ℤ)) := hφ_le
        _ = M ^ k * P * s ^ (-(k : ℤ)) * ‖mixedEmbedding K (q : K)‖ ^ (-(k : ℤ)) := by
            rw [hexp]; ring
        _ ≤ M ^ k * P * t ^ (-(N : ℤ)) * ‖mixedEmbedding K (q : K)‖ ^ (-(k : ℤ)) := by
            have h1 : 0 ≤ M ^ k * P := by positivity
            have h2 : 0 ≤ ‖mixedEmbedding K (q : K)‖ ^ (-(k : ℤ)) := by positivity
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsk_le h1) h2
    · rw [Set.indicator_of_notMem hmem, norm_zero]
      split_ifs <;> positivity
  have hsum_lhs : Summable fun q : Kˣ ↦
      ‖eB.eval ((g : AdeleRing (𝓞 K) K) * algebraMap K (AdeleRing (𝓞 K) K) (q : K))‖ :=
    (summable_norm_basisElem_mul eB g).comp_injective Units.val_injective
  let termL (ℓ : LOf w₀) : ℝ :=
    if mixedEmbedding K (qOf w₀) + (ℓ : mixedSpace K) = 0 then 0
    else ‖mixedEmbedding K (qOf w₀) + (ℓ : mixedSpace K)‖ ^ (-(k : ℤ))
  let fK : {q : Kˣ // (q : K) - qOf w₀ ∈ (IOf w₀ : FractionalIdeal (𝓞 K)⁰ K)} → LOf w₀ :=
    fun q ↦ ⟨mixedEmbedding K ((q.val : K) - qOf w₀),
      (mixedEmbedding.mem_idealLattice K (IOf w₀)).mpr ⟨(q.val : K) - qOf w₀, q.property, rfl⟩⟩
  have hfK_inj : Function.Injective fK := fun q₁ q₂ h ↦ by
    apply Subtype.ext; apply Units.ext
    exact sub_left_inj.mp (mixedEmbedding_injective K (congrArg Subtype.val h))
  have hcomp_sum : Summable fun ℓ : LOf w₀ ↦ M ^ k * P * t ^ (-(N : ℤ)) * termL ℓ :=
    (hsum_w₀ w₀).mul_left (M ^ k * P * t ^ (-(N : ℤ)))
  have hsum_sub : Summable fun q :
      {q : Kˣ // (q : K) - qOf w₀ ∈ (IOf w₀ : FractionalIdeal (𝓞 K)⁰ K)} ↦
      M ^ k * P * t ^ (-(N : ℤ)) * ‖mixedEmbedding K (q.val : K)‖ ^ (-(k : ℤ)) := by
    refine (hcomp_sum.comp_injective hfK_inj).congr fun q ↦ ?_
    have hadd : mixedEmbedding K (qOf w₀) + (fK q : mixedSpace K) =
        mixedEmbedding K (q.val : K) := by
      change mixedEmbedding K (qOf w₀) + mixedEmbedding K ((q.val : K) - qOf w₀) = _
      rw [← map_add, add_sub_cancel]
    have hne0 : mixedEmbedding K (q.val : K) ≠ 0 := fun h0 ↦
      q.val.ne_zero (mixedEmbedding_injective K (by simp at h0))
    simp only [Function.comp_apply, termL, hadd, hne0, ite_false]
  have hsum_rhs : Summable fun q : Kˣ ↦
      if (q : K) - qOf w₀ ∈ (IOf w₀ : FractionalIdeal (𝓞 K)⁰ K) then
        M ^ k * P * t ^ (-(N : ℤ)) * ‖mixedEmbedding K (q : K)‖ ^ (-(k : ℤ))
      else 0 := by
    refine (Function.Injective.summable_iff (Subtype.val_injective (p := fun q : Kˣ ↦
        (q : K) - qOf w₀ ∈ (IOf w₀ : FractionalIdeal (𝓞 K)⁰ K))) ?_).mp ?_
    · intro q hq
      by_cases hm : (q : K) - qOf w₀ ∈ (IOf w₀ : FractionalIdeal (𝓞 K)⁰ K)
      · exact (hq ⟨⟨q, hm⟩, rfl⟩).elim
      · simp [hm]
    · exact hsum_sub.congr fun q ↦ by simp [q.property]
  have htsum_le_Sval : (∑' q : Kˣ,
      if (q : K) - qOf w₀ ∈ (IOf w₀ : FractionalIdeal (𝓞 K)⁰ K) then
        M ^ k * P * t ^ (-(N : ℤ)) * ‖mixedEmbedding K (q : K)‖ ^ (-(k : ℤ))
      else 0) ≤ M ^ k * P * t ^ (-(N : ℤ)) * Sval w₀ := by
    rw [← tsum_mul_left]
    have hsplit : (∑' q : Kˣ,
        if (q : K) - qOf w₀ ∈ (IOf w₀ : FractionalIdeal (𝓞 K)⁰ K) then
          M ^ k * P * t ^ (-(N : ℤ)) * ‖mixedEmbedding K (q : K)‖ ^ (-(k : ℤ))
        else 0) =
        ∑' q : {q : Kˣ // (q : K) - qOf w₀ ∈ (IOf w₀ : FractionalIdeal (𝓞 K)⁰ K)},
          M ^ k * P * t ^ (-(N : ℤ)) * ‖mixedEmbedding K (q.val : K)‖ ^ (-(k : ℤ)) := by
      have h := (Subtype.val_injective (p := fun q : Kˣ ↦
          (q : K) - qOf w₀ ∈ (IOf w₀ : FractionalIdeal (𝓞 K)⁰ K))).tsum_eq
        (f := fun q : Kˣ ↦ if (q : K) - qOf w₀ ∈ (IOf w₀ : FractionalIdeal (𝓞 K)⁰ K) then
          M ^ k * P * t ^ (-(N : ℤ)) * ‖mixedEmbedding K (q : K)‖ ^ (-(k : ℤ)) else 0)
        fun q hq ↦ by
          by_cases hm : (q : K) - qOf w₀ ∈ (IOf w₀ : FractionalIdeal (𝓞 K)⁰ K)
          · exact ⟨⟨q, hm⟩, rfl⟩
          · exact (hq (by simp [hm])).elim
      rw [← h]
      exact tsum_congr fun q ↦ by simp [q.property]
    rw [hsplit]
    calc (∑' q : {q : Kˣ // (q : K) - qOf w₀ ∈ (IOf w₀ : FractionalIdeal (𝓞 K)⁰ K)},
            M ^ k * P * t ^ (-(N : ℤ)) * ‖mixedEmbedding K (q.val : K)‖ ^ (-(k : ℤ)))
        = ∑' q : {q : Kˣ // (q : K) - qOf w₀ ∈ (IOf w₀ : FractionalIdeal (𝓞 K)⁰ K)},
            M ^ k * P * t ^ (-(N : ℤ)) * termL (fK q) := by
          refine tsum_congr fun q ↦ ?_
          have hadd : mixedEmbedding K (qOf w₀) + (fK q : mixedSpace K) =
              mixedEmbedding K (q.val : K) := by
            change mixedEmbedding K (qOf w₀) + mixedEmbedding K ((q.val : K) - qOf w₀) = _
            rw [← map_add, add_sub_cancel]
          have hne0 : mixedEmbedding K (q.val : K) ≠ 0 := fun h0 ↦
            q.val.ne_zero (mixedEmbedding_injective K (by simp at h0))
          simp only [termL, hadd, hne0, ite_false]
      _ ≤ ∑' ℓ : LOf w₀, M ^ k * P * t ^ (-(N : ℤ)) * termL ℓ :=
          (hcomp_sum.comp_injective hfK_inj).tsum_le_tsum_of_inj fK hfK_inj
            (fun ℓ _ ↦ by dsimp only [termL]; split_ifs <;> positivity)
            (fun _ ↦ le_rfl) hcomp_sum
  have hSval_le : Sval w₀ ≤ C_sum :=
    Finset.single_le_sum (fun w' _ ↦ hSval_nonneg w') hw₀S
  calc ‖∑' q : Kˣ, eB.eval ((g : AdeleRing (𝓞 K) K) * algebraMap K (AdeleRing (𝓞 K) K) (q : K))‖
      ≤ ∑' q : Kˣ, ‖eB.eval ((g : AdeleRing (𝓞 K) K) * algebraMap K (AdeleRing (𝓞 K) K) (q : K))‖ :=
        norm_tsum_le_tsum_norm hsum_lhs
    _ ≤ ∑' q : Kˣ,
          if (q : K) - qOf w₀ ∈ (IOf w₀ : FractionalIdeal (𝓞 K)⁰ K) then
            M ^ k * P * t ^ (-(N : ℤ)) * ‖mixedEmbedding K (q : K)‖ ^ (-(k : ℤ))
          else 0 := hsum_lhs.tsum_le_tsum hterm_bound hsum_rhs
    _ ≤ M ^ k * P * t ^ (-(N : ℤ)) * Sval w₀ := htsum_le_Sval
    _ ≤ M ^ k * P * t ^ (-(N : ℤ)) * C_sum :=
        mul_le_mul_of_nonneg_left hSval_le (by positivity)
    _ = M ^ k * C_sum * P * t ^ (-(N : ℤ)) := by ring

variable (K) in
/-- Continuity of `archFourierSchwartz` as a continuous linear map
`𝓢(mixedSpace K, ℂ) →L[ℂ] 𝓢(mixedSpace K, ℂ)`. -/
def archFourierSchwartzCLM :
    𝓢(mixedSpace K, ℂ) →L[ℂ] 𝓢(mixedSpace K, ℂ) :=
  let e := euclidean.toMixed K
  let T : mixedSpace K ≃L[ℝ] mixedSpace K := traceToEuclidean K
  let L1 : 𝓢(mixedSpace K, ℂ) →L[ℂ] 𝓢(euclidean.mixedSpace K, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e
  let L2 : 𝓢(euclidean.mixedSpace K, ℂ) →L[ℂ] 𝓢(euclidean.mixedSpace K, ℂ) :=
    SchwartzMap.fourierTransformCLM ℂ
  let L3 : 𝓢(euclidean.mixedSpace K, ℂ) →L[ℂ] 𝓢(mixedSpace K, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (T.trans e.symm)
  (((2 : ℝ) ^ nrComplexPlaces K : ℂ)) • (L3.comp (L2.comp L1))

@[simp]
theorem archFourierSchwartzCLM_apply (φ : 𝓢(mixedSpace K, ℂ)) :
    archFourierSchwartzCLM K φ = archFourierSchwartz φ := by
  classical
  ext y
  change (((2 : ℝ) ^ nrComplexPlaces K : ℂ)) *
      (SchwartzMap.fourierTransformCLM ℂ
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (euclidean.toMixed K) φ))
        ((euclidean.toMixed K).symm (traceToEuclidean K y)) =
      archFourierSchwartz φ y
  rw [archFourierSchwartz_apply, SchwartzMap.fourierTransformCLM_apply]
  congr 1
  have h1 := mixedFourier_toMixed (K := K) (⇑φ) ((euclidean.toMixed K).symm (traceToEuclidean K y))
  rw [ContinuousLinearEquiv.apply_symm_apply] at h1
  rw [h1]
  rfl

/-- Uniform Schwartz-seminorm bound on `|x|_K ≤ 1` for fixed finite-adelic data
`(finCenter, finScale, finFreq)`. -/
theorem exists_seminorm_bound_basisTheta_of_le_one
    (finCenter : FiniteAdeleRing (𝓞 K) K)
    (finScale : (FiniteAdeleRing (𝓞 K) K)ˣ)
    (finFreq : FiniteAdeleRing (𝓞 K) K) :
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧
      ∀ (φ : 𝓢(mixedSpace K, ℂ)) (x : IdeleClassGroup (𝓞 K) K),
        ideleClassNormReal K x ≤ 1 →
        ‖adelicThetaClass K (AdelicSchwartz.ofBasis ⟨φ, finCenter, finScale, finFreq⟩) x‖ ≤
          C * (s.sup (schwartzSeminormFamily ℝ (mixedSpace K) ℂ) φ) *
            (ideleClassNormReal K x)⁻¹ := by
  classical
  obtain ⟨k, C₁, hC₁, hbound₁⟩ := exists_seminorm_bound_basisTheta_of_one_le
    (-finFreq) (differentFiniteIdele K * finScale⁻¹) finCenter 0
  let FR : 𝓢(mixedSpace K, ℂ) →ₗ[ℝ] 𝓢(mixedSpace K, ℂ) :=
    (archFourierSchwartzCLM K).toLinearMap.restrictScalars ℝ
  have hcont_F : Continuous FR := (archFourierSchwartzCLM K).continuous
  have hsem_F := Seminorm.bound_of_continuous (schwartz_withSeminorms ℝ (mixedSpace K) ℂ)
    ((schwartzSeminormFamily ℝ (mixedSpace K) ℂ (k, 0)).comp FR)
    (((schwartz_withSeminorms ℝ (mixedSpace K) ℂ).continuous_seminorm (k, 0)).comp hcont_F)
  obtain ⟨s₁, c₁, _, hle₁⟩ := hsem_F
  have hsem_F0 := Seminorm.bound_of_continuous (schwartz_withSeminorms ℝ (mixedSpace K) ℂ)
    ((schwartzSeminormFamily ℝ (mixedSpace K) ℂ (0, 0)).comp FR)
    (((schwartz_withSeminorms ℝ (mixedSpace K) ℂ).continuous_seminorm (0, 0)).comp hcont_F)
  obtain ⟨s₀, c₀, _, hle₀⟩ := hsem_F0
  set α : ℝ := finiteIdeleNormReal finScale / Real.sqrt |(discr K : ℝ)|
  have hα_nonneg : 0 ≤ α := div_nonneg (finiteIdeleNormReal_pos finScale).le (Real.sqrt_nonneg _)
  set s : Finset (ℕ × ℕ) := insert (0, 0) (s₁ ∪ s₀)
  set C : ℝ := 1 + α * (C₁ * (c₁ : ℝ) + (c₀ : ℝ))
  refine ⟨s, C, by positivity, fun φ x hx_le ↦ ?_⟩
  set eB : AdelicBasisElem K := ⟨φ, finCenter, finScale, finFreq⟩
  set f : AdelicSchwartz K := AdelicSchwartz.ofBasis eB
  have htheta_eq : adelicThetaClass K f x =
      ((ideleClassNormReal K x)⁻¹ : ℂ) * (adelicThetaClass K f.fourier x⁻¹ + f.fourier 0) - f 0 :=
    eq_sub_of_add_eq (adelicThetaClass_inversion f x)
  have hx_pos : 0 < ideleClassNormReal K x := ideleClassNormReal_pos x
  have h1_le_inv : 1 ≤ (ideleClassNormReal K x)⁻¹ := (one_le_inv₀ hx_pos).mpr hx_le
  have hinv_ge : 1 ≤ ideleClassNormReal K x⁻¹ := by rwa [ideleClassNormReal_inv]
  set coeff : ℂ := ((α : ℝ) : ℂ) * finiteAddChar (finCenter * finFreq)
  have hcoeff_norm : ‖coeff‖ = α := by
    simp only [coeff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hα_nonneg,
      norm_finiteAddChar, mul_one]
  set fHatUnit : AdelicSchwartz K :=
    AdelicSchwartz.ofBasis ⟨archFourierSchwartz φ, -finFreq, differentFiniteIdele K * finScale⁻¹,
      finCenter⟩
  have hfhat_eq : f.fourier = coeff • fHatUnit := AdelicSchwartz.fourier_ofBasis_eq_smul eB
  set P : ℝ := s.sup (schwartzSeminormFamily ℝ (mixedSpace K) ℂ) φ
  have hP_nonneg : 0 ≤ P := apply_nonneg _ _
  have h00_le : SchwartzMap.seminorm ℝ 0 0 φ ≤ P := by
    rw [← SchwartzMap.schwartzSeminormFamily_apply]
    exact Seminorm.le_def.mp (Finset.le_sup (f := schwartzSeminormFamily ℝ (mixedSpace K) ℂ)
      (Finset.mem_insert_self _ _)) φ
  have hs₁_le : s₁.sup (schwartzSeminormFamily ℝ (mixedSpace K) ℂ) φ ≤ P :=
    Seminorm.le_def.mp
      (Finset.sup_mono (Finset.subset_union_left.trans (Finset.subset_insert _ _))) φ
  have hs₀_le : s₀.sup (schwartzSeminormFamily ℝ (mixedSpace K) ℂ) φ ≤ P :=
    Seminorm.le_def.mp
      (Finset.sup_mono (Finset.subset_union_right.trans (Finset.subset_insert _ _))) φ
  have hf0_le : ‖f 0‖ ≤ P := by
    rw [show f 0 = eB.eval 0 from AdelicSchwartz.ofBasis_apply eB 0, AdelicBasisElem.eval_def]
    by_cases h0 : (0 : AdeleRing (𝓞 K) K) ∈ {y : AdeleRing (𝓞 K) K |
        ((finScale⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val * (y.2 - finCenter)) ∈
          FiniteAdeleRing.integralAdeles (𝓞 K) K}
    · rw [Set.indicator_of_mem h0, norm_mul, norm_finiteAddChar, mul_one]
      exact (SchwartzMap.norm_le_seminorm ℝ φ _).trans h00_le
    · rw [Set.indicator_of_notMem h0, norm_zero]; exact hP_nonneg
  have hfhat0_le : ‖f.fourier 0‖ ≤ α * (c₀ : ℝ) * P := by
    rw [hfhat_eq, AdelicSchwartz.smul_apply, norm_mul, hcoeff_norm]
    have hunit0 : ‖fHatUnit 0‖ ≤ (c₀ : ℝ) * P := by
      rw [AdelicSchwartz.ofBasis_apply, AdelicBasisElem.eval_def]
      by_cases h0 : (0 : AdeleRing (𝓞 K) K) ∈ {y : AdeleRing (𝓞 K) K |
          (((differentFiniteIdele K * finScale⁻¹)⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val *
            (y.2 - -finFreq)) ∈ FiniteAdeleRing.integralAdeles (𝓞 K) K}
      · rw [Set.indicator_of_mem h0, norm_mul, norm_finiteAddChar, mul_one]
        have h1 : ‖archFourierSchwartz φ
            (InfiniteAdeleRing.ringEquiv_mixedSpace K (0 : AdeleRing (𝓞 K) K).1)‖ ≤
            SchwartzMap.seminorm ℝ 0 0 (archFourierSchwartz φ) :=
          SchwartzMap.norm_le_seminorm ℝ (archFourierSchwartz φ) _
        have h2 : SchwartzMap.seminorm ℝ 0 0 (archFourierSchwartz φ) ≤
            (c₀ : ℝ) * s₀.sup (schwartzSeminormFamily ℝ (mixedSpace K) ℂ) φ := by
          have := Seminorm.le_def.mp hle₀ φ
          simpa [FR, SchwartzMap.schwartzSeminormFamily_apply, archFourierSchwartzCLM_apply,
            _root_.smul_apply, NNReal.smul_def, smul_eq_mul] using this
        exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left hs₀_le c₀.coe_nonneg))
      · rw [Set.indicator_of_notMem h0, norm_zero]; positivity
    calc α * ‖fHatUnit 0‖ ≤ α * ((c₀ : ℝ) * P) := mul_le_mul_of_nonneg_left hunit0 hα_nonneg
      _ = α * (c₀ : ℝ) * P := by ring
  have htheta_hat_le : ‖adelicThetaClass K f.fourier x⁻¹‖ ≤ α * C₁ * (c₁ : ℝ) * P := by
    rw [hfhat_eq, adelicThetaClass_smul, norm_mul, hcoeff_norm]
    have hb := hbound₁ (archFourierSchwartz φ) x⁻¹ hinv_ge
    simp only [Nat.cast_zero, neg_zero, zpow_zero, mul_one] at hb
    have h2 : SchwartzMap.seminorm ℝ k 0 (archFourierSchwartz φ) ≤
        (c₁ : ℝ) * s₁.sup (schwartzSeminormFamily ℝ (mixedSpace K) ℂ) φ := by
      have := Seminorm.le_def.mp hle₁ φ
      simpa [FR, SchwartzMap.schwartzSeminormFamily_apply, archFourierSchwartzCLM_apply,
        _root_.smul_apply, NNReal.smul_def, smul_eq_mul] using this
    have h3 : ‖adelicThetaClass K fHatUnit x⁻¹‖ ≤ C₁ * ((c₁ : ℝ) * P) :=
      hb.trans (mul_le_mul_of_nonneg_left
        (h2.trans (mul_le_mul_of_nonneg_left hs₁_le c₁.coe_nonneg)) hC₁)
    calc α * ‖adelicThetaClass K fHatUnit x⁻¹‖ ≤ α * (C₁ * ((c₁ : ℝ) * P)) :=
          mul_le_mul_of_nonneg_left h3 hα_nonneg
      _ = α * C₁ * (c₁ : ℝ) * P := by ring
  rw [htheta_eq]
  have hnorm_xinv : ‖((ideleClassNormReal K x)⁻¹ : ℂ)‖ = (ideleClassNormReal K x)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hx_pos.le]
  calc ‖((ideleClassNormReal K x)⁻¹ : ℂ) *
          (adelicThetaClass K f.fourier x⁻¹ + f.fourier 0) - f 0‖
      ≤ ‖((ideleClassNormReal K x)⁻¹ : ℂ) *
          (adelicThetaClass K f.fourier x⁻¹ + f.fourier 0)‖ + ‖f 0‖ := norm_sub_le _ _
    _ ≤ (ideleClassNormReal K x)⁻¹ *
          (‖adelicThetaClass K f.fourier x⁻¹‖ + ‖f.fourier 0‖) + ‖f 0‖ := by
        rw [norm_mul, hnorm_xinv]; gcongr; exact norm_add_le _ _
    _ ≤ (ideleClassNormReal K x)⁻¹ * (α * C₁ * (c₁ : ℝ) * P + α * (c₀ : ℝ) * P) +
          P * (ideleClassNormReal K x)⁻¹ := by
        have hP_inv : ‖f 0‖ ≤ P * (ideleClassNormReal K x)⁻¹ :=
          hf0_le.trans (le_mul_of_one_le_right hP_nonneg h1_le_inv)
        have hinv_pos : 0 ≤ (ideleClassNormReal K x)⁻¹ := (inv_pos.mpr hx_pos).le
        gcongr
    _ = C * P * (ideleClassNormReal K x)⁻¹ := by simp only [C]; ring

/-- **Rapid decay of $\Phi_K(f)$ at infinity**: for every `f : AdelicSchwartz K` and every
`N : ℕ`, there exists `C ≥ 0` such that `‖adelicThetaClass K f x‖ ≤ C * |x|_K ^ (-N)` for all
`x : IdeleClassGroup (𝓞 K) K` with `1 ≤ |x|_K`. -/
theorem exists_norm_adelicThetaClass_le_rpow_neg (f : AdelicSchwartz K) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ x : IdeleClassGroup (𝓞 K) K, 1 ≤ ideleClassNormReal K x →
        ‖adelicThetaClass K f x‖ ≤ C * (ideleClassNormReal K x) ^ (-(N : ℤ)) := by
  classical
  rcases f with ⟨terms⟩
  induction terms with
  | nil =>
    refine ⟨0, le_rfl, fun x _ ↦ ?_⟩
    have h0 : adelicThetaClass K (⟨[]⟩ : AdelicSchwartz K) x = 0 := by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
      rw [adelicThetaClass_mk, adelicTheta_def]
      simp [AdelicSchwartz.eval_eq_sum]
    simp [h0]
  | cons e rest ih =>
    obtain ⟨k, C₁, hC₁, hbound₁⟩ := exists_seminorm_bound_basisTheta_of_one_le
      e.finCenter e.finScale e.finFreq N
    obtain ⟨C₂, hC₂, hbound₂⟩ := ih
    refine ⟨C₁ * SchwartzMap.seminorm ℝ k 0 e.arch + C₂, by positivity, fun x hx ↦ ?_⟩
    rw [AdelicSchwartz.mk_cons_eq_ofBasis_add, adelicThetaClass_add]
    calc ‖adelicThetaClass K (AdelicSchwartz.ofBasis e) x + adelicThetaClass K ⟨rest⟩ x‖
        ≤ ‖adelicThetaClass K (AdelicSchwartz.ofBasis e) x‖ +
            ‖adelicThetaClass K ⟨rest⟩ x‖ := norm_add_le _ _
      _ ≤ C₁ * SchwartzMap.seminorm ℝ k 0 e.arch * (ideleClassNormReal K x) ^ (-(N : ℤ)) +
            C₂ * (ideleClassNormReal K x) ^ (-(N : ℤ)) :=
          add_le_add (hbound₁ e.arch x hx) (hbound₂ x hx)
      _ = (C₁ * SchwartzMap.seminorm ℝ k 0 e.arch + C₂) *
            (ideleClassNormReal K x) ^ (-(N : ℤ)) := by ring

/-- **Growth bound of $\Phi_K(f)$ near $0$**: for every `f : AdelicSchwartz K`, there exists
`C ≥ 0` such that `‖adelicThetaClass K f x‖ ≤ C * |x|_K⁻¹` for all `x ∈ C_K` with `|x|_K ≤ 1`. -/
theorem exists_norm_adelicThetaClass_le_inv (f : AdelicSchwartz K) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ x : IdeleClassGroup (𝓞 K) K, ideleClassNormReal K x ≤ 1 →
        ‖adelicThetaClass K f x‖ ≤ C * (ideleClassNormReal K x)⁻¹ := by
  obtain ⟨C₁, hC₁, hbound₁⟩ := exists_norm_adelicThetaClass_le_rpow_neg f.fourier 0
  refine ⟨C₁ + ‖f.fourier 0‖ + ‖f 0‖, by positivity, fun x hx ↦ ?_⟩
  have htheta_eq : adelicThetaClass K f x =
      ((ideleClassNormReal K x)⁻¹ : ℂ) * (adelicThetaClass K f.fourier x⁻¹ + f.fourier 0) - f 0 :=
    eq_sub_of_add_eq (adelicThetaClass_inversion f x)
  have hx_pos : 0 < ideleClassNormReal K x := ideleClassNormReal_pos x
  have h1_le : 1 ≤ (ideleClassNormReal K x)⁻¹ := (one_le_inv₀ hx_pos).mpr hx
  have hinv_ge : 1 ≤ ideleClassNormReal K x⁻¹ := by rwa [ideleClassNormReal_inv]
  have hb := hbound₁ x⁻¹ hinv_ge
  simp only [Nat.cast_zero, neg_zero, zpow_zero, mul_one] at hb
  rw [htheta_eq]
  have hnorm_xinv : ‖((ideleClassNormReal K x)⁻¹ : ℂ)‖ = (ideleClassNormReal K x)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hx_pos.le]
  calc ‖((ideleClassNormReal K x)⁻¹ : ℂ) *
          (adelicThetaClass K f.fourier x⁻¹ + f.fourier 0) - f 0‖
      ≤ ‖((ideleClassNormReal K x)⁻¹ : ℂ) *
          (adelicThetaClass K f.fourier x⁻¹ + f.fourier 0)‖ + ‖f 0‖ := norm_sub_le _ _
    _ ≤ (ideleClassNormReal K x)⁻¹ * (‖adelicThetaClass K f.fourier x⁻¹‖ + ‖f.fourier 0‖) +
          ‖f 0‖ * (ideleClassNormReal K x)⁻¹ := by
        rw [norm_mul, hnorm_xinv]
        have h1 : ‖f 0‖ ≤ ‖f 0‖ * (ideleClassNormReal K x)⁻¹ :=
          le_mul_of_one_le_right (norm_nonneg _) h1_le
        have h2 : 0 ≤ (ideleClassNormReal K x)⁻¹ := (inv_pos.mpr hx_pos).le
        exact add_le_add (mul_le_mul_of_nonneg_left (norm_add_le _ _) h2) h1
    _ ≤ (ideleClassNormReal K x)⁻¹ * (C₁ + ‖f.fourier 0‖) +
          ‖f 0‖ * (ideleClassNormReal K x)⁻¹ := by
        have h2 : 0 ≤ (ideleClassNormReal K x)⁻¹ := (inv_pos.mpr hx_pos).le
        gcongr
    _ = (C₁ + ‖f.fourier 0‖ + ‖f 0‖) * (ideleClassNormReal K x)⁻¹ := by ring

/-- **Rapid decay of $\Phi_K(f)$ near $0$ when $f(0) = \hat{f}(0) = 0$**: for every `N : ℕ`,
there exists `C ≥ 0` such that `‖adelicThetaClass K f x‖ ≤ C * |x|_K ^ N` for all `x ∈ C_K`
with `|x|_K ≤ 1`. -/
theorem exists_norm_adelicThetaClass_le_rpow_pos_of_vanish {f : AdelicSchwartz K}
    (hf0 : f 0 = 0) (hfhat0 : f.fourier 0 = 0) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ x : IdeleClassGroup (𝓞 K) K, ideleClassNormReal K x ≤ 1 →
        ‖adelicThetaClass K f x‖ ≤ C * (ideleClassNormReal K x) ^ N := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_adelicThetaClass_le_rpow_neg f.fourier (N + 1)
  refine ⟨C, hC, fun x hx ↦ ?_⟩
  rw [adelicThetaClass_inversion_of_vanish hf0 hfhat0 x, norm_mul]
  have hx_pos : 0 < ideleClassNormReal K x := ideleClassNormReal_pos x
  have hnorm_xinv : ‖((ideleClassNormReal K x)⁻¹ : ℂ)‖ = (ideleClassNormReal K x)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hx_pos.le]
  have hinv_ge : 1 ≤ ideleClassNormReal K x⁻¹ := by
    rw [ideleClassNormReal_inv]; exact (one_le_inv₀ hx_pos).mpr hx
  have hb := hbound x⁻¹ hinv_ge
  rw [ideleClassNormReal_inv, inv_zpow, zpow_neg, inv_inv, zpow_natCast, pow_succ] at hb
  rw [hnorm_xinv]
  calc (ideleClassNormReal K x)⁻¹ * ‖adelicThetaClass K f.fourier x⁻¹‖
      ≤ (ideleClassNormReal K x)⁻¹ *
          (C * ((ideleClassNormReal K x) ^ N * ideleClassNormReal K x)) :=
        mul_le_mul_of_nonneg_left hb (inv_pos.mpr hx_pos).le
    _ = C * (ideleClassNormReal K x) ^ N := by
        have hne := hx_pos.ne'
        field_simp [hne]

/-! ### 5. Explicit Non-Vacuous Witness with $f(0) = \hat{f}(0) = 0$ -/

variable (K) in
/-- A non-trivial global adelic Schwartz–Bruhat function `vanishingAdelicSchwartz K` satisfying
`f 0 = 0`, `f.fourier 0 = 0`, and `∃ x, adelicThetaClass K f x ≠ 0`. -/
def vanishingAdelicSchwartz : AdelicSchwartz K :=
  let g₁ := diagPosIdele K 2 (by norm_num)
  let g₂ := diagPosIdele K 4 (by norm_num)
  ((1 / 2 : ℂ) • AdelicSchwartz.gaussian K) +
    ((-(3 / 2 : ℂ)) • (AdelicSchwartz.gaussian K).mulAct g₁) +
    ((AdelicSchwartz.gaussian K).mulAct g₂)

private theorem mulAct_diagPosIdele_fourier_apply_zero (t : ℝ) (ht : 0 < t) :
    ((AdelicSchwartz.gaussian K).mulAct (diagPosIdele K t ht)).fourier (0 : AdeleRing (𝓞 K) K) =
      ((t⁻¹ : ℝ) : ℂ) * (AdelicSchwartz.gaussian K).fourier (0 : AdeleRing (𝓞 K) K) := by
  classical
  rw [AdelicSchwartz.gaussian_fourier_apply_zero]
  rw [AdelicSchwartz.gaussian_def, AdelicSchwartz.mulAct_ofBasis, AdelicSchwartz.fourier_ofBasis,
    AdelicSchwartz.ofBasis_apply, AdelicBasisElem.eval_fourier,
    AdelicSchwartz.mulActBasis_arch, AdelicSchwartz.mulActBasis_finCenter,
    AdelicSchwartz.mulActBasis_finScale, AdelicSchwartz.mulActBasis_finFreq]
  have hfin : IdeleGroup.toFiniteIdele (𝓞 K) K (diagPosIdele K t ht) = 1 :=
    diagPosIdele_toFiniteIdele t ht
  have h01 : ((0 : AdeleRing (𝓞 K) K)).1 = 0 := rfl
  have h02 : ((0 : AdeleRing (𝓞 K) K)).2 = 0 := rfl
  have hmem : (0 : AdeleRing (𝓞 K) K) ∈ {z : AdeleRing (𝓞 K) K |
      (((differentFiniteIdele K * ((IdeleGroup.toFiniteIdele (𝓞 K) K (diagPosIdele K t ht))⁻¹ *
        1)⁻¹)⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val *
        (z.2 + (IdeleGroup.toFiniteIdele (𝓞 K) K (diagPosIdele K t ht)).val * 0)) ∈
        FiniteAdeleRing.integralAdeles (𝓞 K) K} := by
    change (((differentFiniteIdele K * ((IdeleGroup.toFiniteIdele (𝓞 K) K (diagPosIdele K t ht))⁻¹ *
        1)⁻¹)⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val *
        ((0 : AdeleRing (𝓞 K) K).2 +
          (IdeleGroup.toFiniteIdele (𝓞 K) K (diagPosIdele K t ht)).val * 0)) ∈
        FiniteAdeleRing.integralAdeles (𝓞 K) K
    rw [h02]; simp
  rw [Set.indicator_of_mem hmem, hfin, inv_one, one_mul, finiteIdeleNormReal_one, h01, h02,
    mul_zero, add_zero, mul_zero, finiteAddChar_zero, mul_one, map_zero, archFourierSchwartz_apply,
    map_zero]
  set s : ℝ := t ^ ((Module.finrank ℚ K : ℝ)⁻¹)
  have hs_pos : 0 < s := Real.rpow_pos_of_pos ht _
  have hF : mixedFourier K (⇑(scaleMixedSchwartz (Units.map (MonoidHom.fst _ _)
      (diagPosIdele K t ht))
      (TauCeti.LFunctions.archGaussianSchwartz (K := K) 1 (fun _ ↦ zero_lt_one)))) 0 =
      ((t⁻¹ : ℝ) : ℂ) := by
    rw [mixedFourier_apply]
    set a : mixedSpace K := s • (1 : mixedSpace K)
    have ha_norm : mixedEmbedding.norm a = t := by
      dsimp only [a, s]
      rw [mixedEmbedding.norm_smul, map_one, mul_one, abs_of_pos hs_pos,
        ← Real.rpow_natCast, ← Real.rpow_mul ht.le,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Module.finrank_pos.ne'), Real.rpow_one]
    have hfun : (fun x : mixedSpace K ↦
        𝐞 (-mixedInner K x 0) •
          scaleMixedSchwartz (Units.map (MonoidHom.fst _ _) (diagPosIdele K t ht))
            (TauCeti.LFunctions.archGaussianSchwartz (K := K) 1 (fun _ ↦ zero_lt_one)) x) =
        fun x : mixedSpace K ↦
          TauCeti.LFunctions.archGaussianSchwartz (K := K) 1 (fun _ ↦ zero_lt_one) (a * x) := by
      funext x
      have hm0 : mixedInner K x 0 = 0 := by rw [← mixedInnerBilin_apply, map_zero]
      rw [hm0, neg_zero, AddChar.map_zero_eq_one, one_smul, scaleMixedSchwartz_apply]
      congr 1
      change InfiniteAdeleRing.ringEquiv_mixedSpace K
          ((diagPosIdele K t ht : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K).1 * x = _
      rw [diagPosIdele_mixed]
    rw [hfun, mixedEmbedding.integral_comp_mul_left _ a, ha_norm,
      Complex.real_smul]
    have hint1 : ∫ x : mixedSpace K,
        TauCeti.LFunctions.archGaussianSchwartz (K := K) 1 (fun _ ↦ zero_lt_one) x = 1 := by
      have h0 := TauCeti.LFunctions.mixedFourier_archGaussian_one (K := K) 0
      rw [mixedFourier_apply] at h0
      have hm0 : ∀ x : mixedSpace K, mixedInner K x 0 = 0 := fun x ↦ by
        rw [← mixedInnerBilin_apply, map_zero]
      simp only [hm0, neg_zero, AddChar.map_zero_eq_one, one_smul,
        TauCeti.LFunctions.archGaussian_zero] at h0
      simpa only [TauCeti.LFunctions.archGaussianSchwartz_apply] using h0
    rw [hint1, mul_one]
  rw [hF]
  push_cast
  ring

@[simp, grind =]
theorem vanishingAdelicSchwartz_apply_zero :
    vanishingAdelicSchwartz K (0 : AdeleRing (𝓞 K) K) = 0 := by
  simp only [vanishingAdelicSchwartz, AdelicSchwartz.add_apply, AdelicSchwartz.smul_apply,
    AdelicSchwartz.mulAct_apply, mul_zero, AdelicSchwartz.gaussian_apply_zero]
  ring

@[simp, grind =]
theorem vanishingAdelicSchwartz_fourier_apply_zero :
    (vanishingAdelicSchwartz K).fourier (0 : AdeleRing (𝓞 K) K) = 0 := by
  simp only [vanishingAdelicSchwartz, AdelicSchwartz.fourier_add, AdelicSchwartz.add_apply,
    AdelicSchwartz.fourier_smul, mulAct_diagPosIdele_fourier_apply_zero]
  push_cast
  ring

/-- Non-vacuity of `vanishingAdelicSchwartz K`: its adelic theta function is not identically
zero. -/
theorem exists_adelicThetaClass_vanishingAdelicSchwartz_ne_zero :
    ∃ x : IdeleClassGroup (𝓞 K) K,
      adelicThetaClass K (vanishingAdelicSchwartz K) x ≠ 0 := by
  classical
  let L : Submodule ℤ (mixedSpace K) := mixedEmbedding.idealLattice K 1
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_le_mixedInner (K := K) L
  set d : ℕ := Module.finrank ℚ K
  have hd_pos : 0 < d := Module.finrank_pos
  set α : ℝ := (2 : ℝ) ^ (2 / (d : ℝ))
  have hα_sub_pos : 0 < α - 1 := sub_pos.mpr (Real.one_lt_rpow one_lt_two (by positivity))
  set u₀ : ℝ := Real.log 4 / (α - 1)
  set s₀ : ℝ := max 1 (u₀ / (Real.pi * δ))
  have hs₀_pos : 0 < s₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set t : ℝ := s₀ ^ ((d : ℝ) / 2)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hs₀_pos _
  have ht_pow : t ^ (2 / (d : ℝ)) = s₀ := by
    dsimp only [t]
    rw [← Real.rpow_mul hs₀_pos.le]
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    have hmul : (d : ℝ) / 2 * (2 / (d : ℝ)) = 1 := by field_simp [hd_ne]
    rw [hmul, Real.rpow_one]
  set dt := diagPosIdele K t ht_pos
  refine ⟨(dt : IdeleClassGroup (𝓞 K) K), ?_⟩
  rw [adelicThetaClass_mk, adelicTheta_def]
  have hterm_re : ∀ q : Kˣ,
      (vanishingAdelicSchwartz K ((dt : AdeleRing (𝓞 K) K) *
        algebraMap K (AdeleRing (𝓞 K) K) (q : K))) =
      if (q : K) ∈ (1 : FractionalIdeal (𝓞 K)⁰ K) then
        let u := Real.pi * s₀ * mixedInner K (mixedEmbedding K (q : K)) (mixedEmbedding K (q : K))
        (((1 / 2 : ℝ) * Real.exp (-u) - (3 / 2 : ℝ) * Real.exp (-(α * u)) +
          Real.exp (-(α ^ 2 * u)) : ℝ) : ℂ)
      else 0 := fun q ↦ by
    have hgauss : ∀ (r : ℝ) (hr : 0 < r),
        AdelicSchwartz.gaussian K ((diagPosIdele K r hr : AdeleRing (𝓞 K) K) *
          (dt : AdeleRing (𝓞 K) K) * algebraMap K (AdeleRing (𝓞 K) K) (q : K)) =
        if (q : K) ∈ (1 : FractionalIdeal (𝓞 K)⁰ K) then
          ((Real.exp (-Real.pi * (r ^ (2 / (d : ℝ)) * s₀) *
            mixedInner K (mixedEmbedding K (q : K)) (mixedEmbedding K (q : K))) : ℝ) : ℂ)
        else 0 := fun r hr ↦ by
      rw [AdelicSchwartz.gaussian_def, AdelicSchwartz.ofBasis_apply, AdelicBasisElem.eval_def]
      have h2 : ((diagPosIdele K r hr : AdeleRing (𝓞 K) K) * (dt : AdeleRing (𝓞 K) K) *
          algebraMap K (AdeleRing (𝓞 K) K) (q : K)).2 =
          algebraMap K (FiniteAdeleRing (𝓞 K) K) (q : K) := by
        change (1 : FiniteAdeleRing (𝓞 K) K) * 1 *
          algebraMap K (FiniteAdeleRing (𝓞 K) K) (q : K) = _
        simp
      have hmem_iff : ((diagPosIdele K r hr : AdeleRing (𝓞 K) K) * (dt : AdeleRing (𝓞 K) K) *
          algebraMap K (AdeleRing (𝓞 K) K) (q : K)) ∈
          {y : AdeleRing (𝓞 K) K |
            ((1⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val * (y.2 - 0)) ∈
              FiniteAdeleRing.integralAdeles (𝓞 K) K} ↔
          (q : K) ∈ (1 : FractionalIdeal (𝓞 K)⁰ K) := by
        change ((1⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val *
          (((diagPosIdele K r hr : AdeleRing (𝓞 K) K) * (dt : AdeleRing (𝓞 K) K) *
            algebraMap K (AdeleRing (𝓞 K) K) (q : K)).2 - 0)) ∈
          FiniteAdeleRing.integralAdeles (𝓞 K) K ↔ _
        rw [h2, sub_zero]
        have h := algebraMap_mem_mul_integralAdeles_iff (K := K) 1 (q : K)
        simp only [inv_one, Units.val_one, one_mul, map_one, Units.val_one] at h ⊢
        exact h
      by_cases hq1 : (q : K) ∈ (1 : FractionalIdeal (𝓞 K)⁰ K)
      · rw [Set.indicator_of_mem (hmem_iff.mpr hq1), zero_mul, finiteAddChar_zero, mul_one,
          TauCeti.LFunctions.archGaussianSchwartz_apply, TauCeti.LFunctions.archGaussian_one]
        simp only [hq1, ↓reduceIte]
        congr 1; congr 1
        have hmx : InfiniteAdeleRing.ringEquiv_mixedSpace K
            ((diagPosIdele K r hr : AdeleRing (𝓞 K) K) * (dt : AdeleRing (𝓞 K) K) *
              algebraMap K (AdeleRing (𝓞 K) K) (q : K)).1 =
            (r ^ ((d : ℝ)⁻¹) * t ^ ((d : ℝ)⁻¹)) • mixedEmbedding K (q : K) := by
          rw [AdeleRing.fst_mul, AdeleRing.fst_mul, map_mul, map_mul, mul_assoc,
            diagPosIdele_mixed_mul t ht_pos, mul_smul_comm, diagPosIdele_mixed_mul r hr,
            AdeleRing.algebraMap_fst_def, ← InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp,
            smul_smul, mul_comm (t ^ ((d : ℝ)⁻¹))]
        rw [hmx]
        have hbilin : mixedInner K ((r ^ ((d : ℝ)⁻¹) * t ^ ((d : ℝ)⁻¹)) • mixedEmbedding K (q : K))
            ((r ^ ((d : ℝ)⁻¹) * t ^ ((d : ℝ)⁻¹)) • mixedEmbedding K (q : K)) =
            (r ^ ((d : ℝ)⁻¹) * t ^ ((d : ℝ)⁻¹)) ^ 2 *
              mixedInner K (mixedEmbedding K (q : K)) (mixedEmbedding K (q : K)) := by
          rw [← mixedInnerBilin_apply, map_smul, map_smul, LinearMap.smul_apply,
            mixedInnerBilin_apply, smul_eq_mul, smul_eq_mul]; ring
        rw [hbilin, mul_pow]
        have hr2 : (r ^ ((d : ℝ)⁻¹)) ^ 2 = r ^ (2 / (d : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]; congr 1; push_cast; ring
        have ht2 : (t ^ ((d : ℝ)⁻¹)) ^ 2 = s₀ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le, ← ht_pow]; congr 1; push_cast; ring
        rw [hr2, ht2]; ring
      · rw [Set.indicator_of_notMem (mt hmem_iff.mp hq1)]
        simp only [hq1, ↓reduceIte]
    have hgauss1 : AdelicSchwartz.gaussian K ((dt : AdeleRing (𝓞 K) K) *
        algebraMap K (AdeleRing (𝓞 K) K) (q : K)) =
        if (q : K) ∈ (1 : FractionalIdeal (𝓞 K)⁰ K) then
          ((Real.exp (-Real.pi * s₀ *
            mixedInner K (mixedEmbedding K (q : K)) (mixedEmbedding K (q : K))) : ℝ) : ℂ)
        else 0 := by
      have h := hgauss 1 zero_lt_one
      have hdiag1 : (diagPosIdele K 1 zero_lt_one : AdeleRing (𝓞 K) K) = 1 :=
        Prod.ext (by
          change (InfiniteAdeleRing.ringEquiv_mixedSpace K).symm
            ((1 : ℝ) ^ ((Module.finrank ℚ K : ℝ)⁻¹) • (1 : mixedSpace K)) = 1
          rw [Real.one_rpow, one_smul, map_one]) rfl
      rw [hdiag1, one_mul, Real.one_rpow, one_mul] at h
      exact h
    simp only [vanishingAdelicSchwartz, AdelicSchwartz.add_apply, AdelicSchwartz.smul_apply,
      AdelicSchwartz.mulAct_apply, ← mul_assoc, hgauss1, hgauss 2 (by norm_num),
      hgauss 4 (by norm_num)]
    by_cases hq1 : (q : K) ∈ (1 : FractionalIdeal (𝓞 K)⁰ K)
    · simp only [hq1, ↓reduceIte]
      have h4 : (4 : ℝ) ^ (2 / (d : ℝ)) = α ^ 2 := by
        dsimp only [α]
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
        congr 1; push_cast; ring
      have h2_eq : (2 : ℝ) ^ (2 / (d : ℝ)) = α := rfl
      rw [h4, h2_eq]
      set m := mixedInner K (mixedEmbedding K (q : K)) (mixedEmbedding K (q : K))
      have he0 : -Real.pi * s₀ * m = -(Real.pi * s₀ * m) := by ring
      have he1 : -Real.pi * α * s₀ * m = -(α * Real.pi * s₀ * m) := by ring
      have he2 : -Real.pi * α ^ 2 * s₀ * m = -(α ^ 2 * Real.pi * s₀ * m) := by ring
      rw [he0, he1, he2]
      push_cast; ring
    · simp [hq1]
  have hpos_val : ∀ u : ℝ, u₀ ≤ u →
      0 < (1 / 2 : ℝ) * Real.exp (-u) - (3 / 2 : ℝ) * Real.exp (-(α * u)) +
        Real.exp (-(α ^ 2 * u)) := fun u hu ↦ by
    have h1 : Real.exp (-(α * u)) = Real.exp (-u) * Real.exp (-((α - 1) * u)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (-((α - 1) * u)) ≤ 1 / 4 := by
      have hle : Real.log 4 ≤ (α - 1) * u := by
        calc Real.log 4 = (α - 1) * u₀ := by dsimp only [u₀]; field_simp [hα_sub_pos.ne']
          _ ≤ (α - 1) * u := mul_le_mul_of_nonneg_left hu hα_sub_pos.le
      calc Real.exp (-((α - 1) * u)) ≤ Real.exp (-Real.log 4) :=
            Real.exp_le_exp.mpr (neg_le_neg hle)
        _ = (Real.exp (Real.log 4))⁻¹ := Real.exp_neg _
        _ = 1 / 4 := by rw [Real.exp_log (by norm_num : (0 : ℝ) < 4)]; ring
    have he1 : 0 < Real.exp (-u) := Real.exp_pos _
    have he2 : 0 < Real.exp (-(α ^ 2 * u)) := Real.exp_pos _
    rw [h1]; nlinarith
  have hterm_re_nonneg : ∀ q : Kˣ,
      0 ≤ (vanishingAdelicSchwartz K ((dt : AdeleRing (𝓞 K) K) *
        algebraMap K (AdeleRing (𝓞 K) K) (q : K))).re := fun q ↦ by
    rw [hterm_re q]
    by_cases hq1 : (q : K) ∈ (1 : FractionalIdeal (𝓞 K)⁰ K)
    · simp only [hq1, ite_true, Complex.ofReal_re]
      have hL : mixedEmbedding K (q : K) ∈ L :=
        (mixedEmbedding.mem_idealLattice K 1).mpr ⟨(q : K), hq1, rfl⟩
      have hL_ne : (⟨mixedEmbedding K (q : K), hL⟩ : L) ≠ 0 := fun h0 ↦
        q.ne_zero (mixedEmbedding_injective K (by simpa using congrArg Subtype.val h0))
      have hinner_ge := hδ ⟨mixedEmbedding K (q : K), hL⟩ hL_ne
      have hu_ge : u₀ ≤ Real.pi * s₀ *
          mixedInner K (mixedEmbedding K (q : K)) (mixedEmbedding K (q : K)) := by
        have h1 : u₀ ≤ Real.pi * s₀ * δ := by
          have := (div_le_iff₀ (mul_pos Real.pi_pos hδ_pos)).mp
            (le_max_right 1 (u₀ / (Real.pi * δ)))
          linarith
        exact h1.trans (mul_le_mul_of_nonneg_left hinner_ge (by positivity))
      exact (hpos_val _ hu_ge).le
    · simp only [hq1, ite_false, Complex.zero_re]; exact le_rfl
  have hterm_re_one_pos :
      0 < (vanishingAdelicSchwartz K ((dt : AdeleRing (𝓞 K) K) *
        algebraMap K (AdeleRing (𝓞 K) K) ((1 : Kˣ) : K))).re := by
    rw [hterm_re 1]
    have h1mem : ((1 : Kˣ) : K) ∈ (1 : FractionalIdeal (𝓞 K)⁰ K) := by
      simp [FractionalIdeal.mem_one_iff]
    simp only [h1mem, ite_true, Complex.ofReal_re]
    have hL : mixedEmbedding K ((1 : Kˣ) : K) ∈ L :=
      (mixedEmbedding.mem_idealLattice K 1).mpr ⟨1, h1mem, rfl⟩
    have hL_ne : (⟨mixedEmbedding K ((1 : Kˣ) : K), hL⟩ : L) ≠ 0 := fun h0 ↦
      (1 : Kˣ).ne_zero (mixedEmbedding_injective K (by simpa using congrArg Subtype.val h0))
    have hinner_ge := hδ ⟨_, hL⟩ hL_ne
    have hu_ge : u₀ ≤ Real.pi * s₀ *
        mixedInner K (mixedEmbedding K ((1 : Kˣ) : K)) (mixedEmbedding K ((1 : Kˣ) : K)) := by
      have h1 : u₀ ≤ Real.pi * s₀ * δ := by
        have := (div_le_iff₀ (mul_pos Real.pi_pos hδ_pos)).mp
          (le_max_right 1 (u₀ / (Real.pi * δ)))
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_left hinner_ge (by positivity))
    exact hpos_val _ hu_ge
  have hsum : Summable fun q : Kˣ ↦
      vanishingAdelicSchwartz K ((dt : AdeleRing (𝓞 K) K) *
        algebraMap K (AdeleRing (𝓞 K) K) (q : K)) :=
    (summable_adelicSchwartz_mul (vanishingAdelicSchwartz K) dt).comp_injective Units.val_injective
  have hre_pos : 0 < (∑' q : Kˣ, vanishingAdelicSchwartz K ((dt : AdeleRing (𝓞 K) K) *
      algebraMap K (AdeleRing (𝓞 K) K) (q : K))).re := by
    rw [Complex.re_tsum hsum]
    have hsum_re : Summable fun q : Kˣ ↦
        (vanishingAdelicSchwartz K ((dt : AdeleRing (𝓞 K) K) *
          algebraMap K (AdeleRing (𝓞 K) K) (q : K))).re :=
      Complex.reCLM.summable hsum
    exact lt_of_lt_of_le hterm_re_one_pos
      (hsum_re.le_tsum (1 : Kˣ) fun q _ ↦ hterm_re_nonneg q)
  intro h0
  rw [h0, Complex.zero_re] at hre_pos
  exact lt_irrefl 0 hre_pos

end NumberField.IdelicZeta
