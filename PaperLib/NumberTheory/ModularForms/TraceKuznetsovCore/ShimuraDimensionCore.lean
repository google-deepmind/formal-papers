module

public import PaperLib.NumberTheory.ModularForms.TraceKuznetsovCore.ShimuraDivisorX0
public import Mathlib.NumberTheory.ModularForms.Basic

import Mathlib.Analysis.Complex.UpperHalfPlane.FixedPoints
import Mathlib.Tactic.LinearCombination
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Cusp.LocalMultiplicity
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Divisor
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Meromorphic
import TauCeti.Analysis.Complex.Fuchsian.Cusp.Conj
import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Cusp
import TauCeti.Analysis.Complex.ModularForms.LevelOne.JInputs
import TauCeti.Analysis.Complex.UpperHalfPlane.Meromorphic
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Translation
import TauCeti.Analysis.Meromorphic.Order
import TauCeti.NumberTheory.ModularForms.Basic
import TauCeti.NumberTheory.ModularForms.Order.OfVanishing

/-!
# Riemann--Roch Isomorphism for $S_{2k}(\Gamma_0(N))$

Constructs the canonical $\mathbb{C}$-linear isomorphism between the space of holomorphic cusp forms
$S_{2k}(\Gamma_0(N))$ ($N \ge 1$) and the Riemann--Roch space $L(D_{2k})$ of the canonical-twist
divisor `PaperLib.ModularForm.cuspDivisorX0` on $X_0(N)$ via `PaperLib.ModularForm.jDerivX0`,
under standard Lean axioms.

## Main definitions

* `PaperLib.ModularForm.cuspFormToRiemannRochSpace`: the canonical $\mathbb{C}$-linear map
  $S_{2k}(\Gamma_0(N)) \to L(D_{2k})$ sending $f$ to $f / (j')^k$.
* `PaperLib.ModularForm.cuspFormEquivRiemannRochSpace`: the resulting $\mathbb{C}$-linear
  isomorphism $S_{2k}(\Gamma_0(N)) \simeq_{\mathbb{C}} L(D_{2k})$.

## Main results

* `PaperLib.ModularForm.cuspFormEquivRiemannRochSpace_finitePart_eventuallyEq`: local evaluation
  of the image of a cusp form near any point of $X_0(N)$ at interior points $[z]$.

## References

* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Princeton
  University Press, 1971.
* F. Diamond and J. Shurman, *A First Course in Modular Forms*, Springer, 2005.
-/

public noncomputable section

open CongruenceSubgroup Filter Function Matrix Matrix.SpecialLinearGroup MulAction OnePoint
  PaperLib.ModularCurve Set Subgroup Subgroup.CompactifiedQuotient TauCeti
  TauCeti.AlgebraicGeometry TauCeti.Fuchsian TauCeti.ModularGroup TauCeti.RiemannSurface
  TauCeti.Subgroup.CuspDatum UpperHalfPlane
open scoped ContDiff Manifold MatrixGroups ModularForm PaperLib.ModularCurve Pointwise Topology

namespace PaperLib.ModularForm

private abbrev gamma0PSL (N : ℕ) : Subgroup PSL(2, ℝ) :=
  (CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R

private lemma det_mapGL_pos (γ : SL(2, ℤ)) : 0 < (mapGL ℝ γ).val.det := by
  rw [← Matrix.GeneralLinearGroup.val_det_apply, Matrix.SpecialLinearGroup.det_mapGL]
  exact one_pos

/-! ### 1. Cusp expansions and $q$-coordinate identifications -/

private lemma exists_cuspDatum_of_SL2Z (N : ℕ) [NeZero N] (γ : SL(2, ℤ)) :
    ∃ D : (gamma0PSL N).CuspDatum,
      D.cusp = sl2zToPSL2R γ • (∞ : OnePoint ℝ) ∧
      D.scaling = (sl2zToPSL2R γ)⁻¹ ∧
      D.cuspOrbit = (Gamma0 N).cuspOrbitOfSL2Z γ ∧
      D.width = (localMultiplicity (jGamma0 N) (.ofCusp D.cuspOrbit) : ℝ) := by
  have hc : (gamma0PSL N).IsCuspPoint (sl2zToPSL2R γ • (∞ : OnePoint ℝ)) :=
    (Gamma0 N).isCuspPoint_map_sl2zToPSL2R_smul_infty γ
  have hσ : (sl2zToPSL2R γ)⁻¹ • (sl2zToPSL2R γ • (∞ : OnePoint ℝ)) = (∞ : OnePoint ℝ) :=
    inv_smul_smul _ _
  obtain ⟨D, hDc, hDσ⟩ := hc.exists_cuspDatum hσ
  have hconj : ConjAct.toConjAct (sl2zToPSL2R γ) • psl2zToPSL2R.range = psl2zToPSL2R.range := by
    refine Subgroup.conjAct_pointwise_smul_eq_self (Subgroup.le_normalizer ?_)
    exact TauCeti.range_sl2zToPSL2R_eq_range_psl2zToPSL2R ▸ ⟨γ, rfl⟩
  let E : psl2zToPSL2R.range.CuspDatum := cuspDatumInfty.conj hconj
  have hDEσ : D.scaling = E.scaling := by
    rw [hDσ, Subgroup.CuspDatum.conj_scaling, cuspDatumInfty_scaling, one_mul]
  have hmult : localMultiplicity (jGamma0 N) (.ofCusp D.cuspOrbit) =
      widthIndex (Gamma0 N).map_sl2zToPSL2R_le_range_psl2zToPSL2R D E hDEσ := by
    rw [localMultiplicity_jGamma0,
      localMultiplicity_compactifiedQuotientMap_ofCusp_eq_widthIndex
        (Gamma0 N).map_sl2zToPSL2R_le_range_psl2zToPSL2R D E hDEσ]
  have hwidth : D.width = (localMultiplicity (jGamma0 N) (.ofCusp D.cuspOrbit) : ℝ) := by
    rw [hmult, width_eq_widthIndex_mul (Gamma0 N).map_sl2zToPSL2R_le_range_psl2zToPSL2R D E hDEσ,
      show E.width = 1 from by simp [E, Subgroup.CuspDatum.conj_width, cuspDatumInfty_width],
      mul_one]
  have horb : D.cuspOrbit = (Gamma0 N).cuspOrbitOfSL2Z γ := by
    apply Subtype.ext
    rw [D.cuspOrbit_val, Subgroup.cuspOrbitOfSL2Z_val, hDc]
  exact ⟨D, hDc, hDσ, horb, hwidth⟩

private lemma mapGL_real_eq_toGL (γ : SL(2, ℤ)) :
    mapGL ℝ γ = toGL ((SpecialLinearGroup.map (Int.castRingHom ℝ)) γ) := by
  ext i j; simp [Matrix.SpecialLinearGroup.mapGL_coe_matrix]

private lemma SL_slash_T_zpow_apply (g : ℍ → ℂ) (m n : ℤ) (z : ℍ) :
    (g ∣[m] (_root_.ModularGroup.T ^ n)) z = g ((n : ℝ) +ᵥ z) := by
  rw [ModularForm.SL_slash_apply]
  have hsmul : (_root_.ModularGroup.T ^ n) • z = (n : ℝ) +ᵥ z := by
    rw [← UpperHalfPlane.sl2zToPSL2R_smul, TauCeti.UpperHalfPlane.sl2zToPSL2R_T_zpow,
      TauCeti.UpperHalfPlane.upperRightHom_smul]
  have hden : denom (toGL ((SpecialLinearGroup.map (Int.castRingHom ℝ))
      (_root_.ModularGroup.T ^ n))) (z : ℂ) = 1 := by
    rw [← mapGL_real_eq_toGL, UpperHalfPlane.denom, Matrix.SpecialLinearGroup.mapGL_coe_matrix,
      Matrix.SpecialLinearGroup.map_apply_coe, _root_.ModularGroup.coe_T_zpow]
    simp
  rw [hsmul, hden, _root_.one_zpow, mul_one]

private lemma SL_slash_neg_even (g : ℍ → ℂ) (k : ℕ) (γ : SL(2, ℤ)) :
    g ∣[(2 * (k : ℤ))] (-γ) = g ∣[(2 * (k : ℤ))] γ := by
  rw [TauCeti.ModularForm.SL_slash_neg, Even.neg_one_zpow (even_two_mul _), one_smul]

private lemma cuspForm_SL_slash_periodic {N k : ℕ} [NeZero N]
    (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) (2 * (k : ℤ)))
    {γ : SL(2, ℤ)} {D : (gamma0PSL N).CuspDatum}
    (hDσ : D.scaling = (sl2zToPSL2R γ)⁻¹)
    (hDw : D.width = (localMultiplicity (jGamma0 N) (.ofCusp D.cuspOrbit) : ℝ)) :
    Function.Periodic ((f.toFun ∣[(2 * (k : ℤ))] γ) ∘ UpperHalfPlane.ofComplex)
      ((localMultiplicity (jGamma0 N) (.ofCusp D.cuspOrbit) : ℕ) : ℝ) := by
  set e : ℕ := localMultiplicity (jGamma0 N) (.ofCusp D.cuspOrbit)
  obtain ⟨σ, hσ, hgen⟩ := D.generator.property
  have hconj_eq : sl2zToPSL2R (γ⁻¹ * σ * γ) =
      sl2zToPSL2R (_root_.ModularGroup.T ^ (e : ℤ)) := by
    have h1 := D.scaling_mul_generator_zpow_mul_inv 1
    rw [zpow_one, hDσ, ← hgen, hDw, Int.cast_one, one_mul, inv_inv, ← map_inv, ← map_mul,
      ← map_mul] at h1
    rw [h1, TauCeti.UpperHalfPlane.sl2zToPSL2R_T_zpow]; rfl
  have hker : (γ⁻¹ * σ * γ) * (_root_.ModularGroup.T ^ (e : ℤ))⁻¹ ∈ Subgroup.center SL(2, ℤ) := by
    rw [← sl2zToPSL2R_ker, MonoidHom.mem_ker, map_mul, map_inv, hconj_eq, mul_inv_cancel]
  rw [Matrix.SpecialLinearGroup.mem_center_iff] at hker
  obtain ⟨r, hr2, hrsc⟩ := hker
  have hr1 : r = 1 ∨ r = -1 := by
    rw [Fintype.card_fin] at hr2
    exact mul_self_eq_one_iff.mp (by simpa [sq] using hr2)
  have hmul : σ * γ = γ * _root_.ModularGroup.T ^ (e : ℤ) ∨
      σ * γ = -(γ * _root_.ModularGroup.T ^ (e : ℤ)) := by
    rcases hr1 with rfl | rfl
    · left
      have hmat : ((γ⁻¹ * σ * γ) * (_root_.ModularGroup.T ^ (e : ℤ))⁻¹ : SL(2, ℤ)) = 1 := by
        ext i j; rw [← hrsc]; simp
      calc σ * γ = γ * ((γ⁻¹ * σ * γ) * (_root_.ModularGroup.T ^ (e : ℤ))⁻¹) *
            _root_.ModularGroup.T ^ (e : ℤ) := by group
        _ = γ * _root_.ModularGroup.T ^ (e : ℤ) := by rw [hmat, mul_one]
    · right
      have hmat : ((γ⁻¹ * σ * γ) * (_root_.ModularGroup.T ^ (e : ℤ))⁻¹ : SL(2, ℤ)) = -1 := by
        ext i j; rw [← hrsc]; simp
      calc σ * γ = γ * ((γ⁻¹ * σ * γ) * (_root_.ModularGroup.T ^ (e : ℤ))⁻¹) *
            _root_.ModularGroup.T ^ (e : ℤ) := by group
        _ = -(γ * _root_.ModularGroup.T ^ (e : ℤ)) := by rw [hmat]; simp
  have hslash : (f.toFun ∣[(2 * (k : ℤ))] γ) ∣[(2 * (k : ℤ))] (_root_.ModularGroup.T ^ (e : ℤ)) =
      f.toFun ∣[(2 * (k : ℤ))] γ := by
    rw [← SlashAction.slash_mul]
    have hσ_eq : f.toFun ∣[(2 * (k : ℤ))] σ = f.toFun :=
      SlashInvariantFormClass.SL_slash_eq f σ hσ
    rcases hmul with h | h
    · rw [← h, SlashAction.slash_mul, hσ_eq]
    · have hneg : γ * _root_.ModularGroup.T ^ (e : ℤ) = -(σ * γ) := by rw [h, neg_neg]
      rw [hneg, SL_slash_neg_even, SlashAction.slash_mul, hσ_eq]
  intro w
  by_cases hw : 0 < w.im
  · have hw' : 0 < (w + (e : ℝ)).im := by simpa using hw
    simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hw,
      UpperHalfPlane.ofComplex_apply_of_im_pos hw']
    have hvadd : (⟨w + (e : ℝ), hw'⟩ : ℍ) = ((e : ℤ) : ℝ) +ᵥ (⟨w, hw⟩ : ℍ) := by
      apply UpperHalfPlane.ext; rw [UpperHalfPlane.coe_vadd]; push_cast; ring
    rw [hvadd, ← SL_slash_T_zpow_apply (f.toFun ∣[(2 * (k : ℤ))] γ) (2 * (k : ℤ)) (e : ℤ)
      ⟨w, hw⟩, hslash]
  · have hw' : ¬ 0 < (w + (e : ℝ)).im := by simpa using hw
    simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_nonpos (not_lt.mp hw),
      UpperHalfPlane.ofComplex_apply_of_im_nonpos (not_lt.mp hw')]

private lemma qParam_natCast_pow {e : ℕ} (he : 1 ≤ e) (z : ℂ) :
    Function.Periodic.qParam (e : ℝ) z ^ e = Function.Periodic.qParam 1 z := by
  simp only [Function.Periodic.qParam, ← Complex.exp_natCast_mul]; congr 1
  have heR : (e : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast; field_simp [heR]

private lemma meromorphicAt_jDerivCuspH_pow (e k : ℕ) :
    _root_.MeromorphicAt (fun q : ℂ ↦ jDerivCuspH (q ^ e) ^ k) 0 := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp only [pow_zero]; exact analyticAt_const.meromorphicAt
  · have hg : AnalyticAt ℂ (fun q : ℂ ↦ q ^ e) (0 : ℂ) := analyticAt_id.pow e
    have h0 : (0 : ℂ) ^ e = 0 := zero_pow he.ne'
    have hcomp : _root_.MeromorphicAt (jDerivCuspH ∘ fun q : ℂ ↦ q ^ e) (0 : ℂ) := by
      refine _root_.MeromorphicAt.comp_analyticAt ?_ hg
      rw [h0]; exact meromorphicAt_jDerivCuspH_zero
    exact hcomp.pow k

private lemma meromorphicOrderAt_jDerivCuspH_pow {e : ℕ} (he : 1 ≤ e) (k : ℕ) :
    _root_.meromorphicOrderAt (fun q : ℂ ↦ jDerivCuspH (q ^ e) ^ k) 0 =
      -(((k * e : ℕ) : ℤ) : WithTop ℤ) := by
  have hg : AnalyticAt ℂ (fun q : ℂ ↦ q ^ e) (0 : ℂ) := analyticAt_id.pow e
  have hnc : ¬ EventuallyConst (fun q : ℂ ↦ q ^ e) (𝓝 (0 : ℂ)) := by
    refine (TauCeti.RiemannSurface.localMultiplicity_pos_iff
      (.of_forall fun _ ↦ (differentiableAt_id.pow e).mdifferentiableAt)).mp ?_
    rw [TauCeti.RiemannSurface.localMultiplicity_pow_zero]; omega
  have h0 : (0 : ℂ) ^ e = 0 := zero_pow (by omega : e ≠ 0)
  have hm0 : _root_.MeromorphicAt jDerivCuspH ((fun q : ℂ ↦ q ^ e) (0 : ℂ)) := by
    change _root_.MeromorphicAt jDerivCuspH ((0 : ℂ) ^ e)
    rw [h0]; exact meromorphicAt_jDerivCuspH_zero
  have hcomp : _root_.meromorphicOrderAt (jDerivCuspH ∘ fun q : ℂ ↦ q ^ e) (0 : ℂ) =
      (-(e : ℤ) : WithTop ℤ) := by
    have h := _root_.MeromorphicAt.meromorphicOrderAt_comp (f := jDerivCuspH)
      (g := fun q : ℂ ↦ q ^ e) hm0 hg hnc
    rw [show (fun x_1 : ℂ ↦ x_1 ^ e - (fun q : ℂ ↦ q ^ e) (0 : ℂ)) = fun q : ℂ ↦ q ^ e from
      by ext q; simp [h0]] at h
    have ha : analyticOrderAt (fun q : ℂ ↦ q ^ e) (0 : ℂ) = e := by
      rw [show (fun q : ℂ ↦ q ^ e) = (id : ℂ → ℂ) ^ e from rfl,
        analyticOrderAt_pow analyticAt_id e, analyticOrderAt_id, nsmul_one]
    rw [h, h0, meromorphicOrderAt_jDerivCuspH_zero, ha]
    simp only [ENat.map_natCast]; norm_cast; omega
  have hpow : _root_.meromorphicOrderAt ((jDerivCuspH ∘ fun q : ℂ ↦ q ^ e) ^ k) (0 : ℂ) =
      (k : ℤ) * _root_.meromorphicOrderAt (jDerivCuspH ∘ fun q : ℂ ↦ q ^ e) (0 : ℂ) :=
    _root_.meromorphicOrderAt_pow (f := jDerivCuspH ∘ fun q : ℂ ↦ q ^ e) (x := (0 : ℂ))
      (_root_.MeromorphicAt.comp_analyticAt (𝕜 := ℂ) (𝕜' := ℂ) hm0 hg) (n := k)
  change _root_.meromorphicOrderAt ((jDerivCuspH ∘ fun q : ℂ ↦ q ^ e) ^ k) (0 : ℂ) = _
  rw [hpow, hcomp]; norm_cast; push_cast; ring

private lemma cusp_eventuallyEq_cuspFunction {N k : ℕ} [NeZero N]
    (gH : ℍ → ℂ) (fγ : ℍ → ℂ) (γ : SL(2, ℤ)) {D : (gamma0PSL N).CuspDatum}
    (hDσ : D.scaling = (sl2zToPSL2R γ)⁻¹)
    (hDw : D.width = (localMultiplicity (jGamma0 N) (.ofCusp D.cuspOrbit) : ℝ))
    (hper : Function.Periodic (fγ ∘ UpperHalfPlane.ofComplex)
      ((localMultiplicity (jGamma0 N) (.ofCusp D.cuspOrbit) : ℕ) : ℝ))
    (hinv : ∀ (δ : gamma0PSL N) (z : ℍ), gH (δ • z) = gH z)
    (hrel : ∀ᶠ z in atImInfty, gH (γ • z) * jDerivX0 z ^ k = fγ z) :
    (cuspExtension D gH * fun q : ℂ ↦
        jDerivCuspH (q ^ localMultiplicity (jGamma0 N) (.ofCusp D.cuspOrbit)) ^ k) =ᶠ[𝓝[≠] 0]
      UpperHalfPlane.cuspFunction (localMultiplicity (jGamma0 N) (.ofCusp D.cuspOrbit)) fγ := by
  set e := localMultiplicity (jGamma0 N) (.ofCusp D.cuspOrbit)
  have he : 1 ≤ e := localMultiplicity_pos (jGamma0 N) (.ofCusp D.cuspOrbit)
  have hepos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr he
  change ∀ᶠ q in 𝓝[≠] (0 : ℂ), _ = _
  rw [← TauCeti.UpperHalfPlane.map_qParam_atImInfty hepos, Filter.eventually_map]
  filter_upwards [hrel, jDerivX0_eventuallyEq_jDerivCuspH_atImInfty] with z hz hjz
  simp only [Pi.mul_apply]
  have hcoord : D.coordinate (γ • z) = Function.Periodic.qParam (e : ℝ) (z : ℂ) := by
    rw [D.coordinate_apply, hDσ, hDw, ← UpperHalfPlane.sl2zToPSL2R_smul, inv_smul_smul]
  have hgH : cuspExtension D gH (Function.Periodic.qParam (e : ℝ) (z : ℂ)) = gH (γ • z) := by
    rw [← hcoord]
    exact D.cuspExtension_coordinate gH (fun δ w ↦ hinv δ w) (γ • z)
  have hjpow : jDerivCuspH (Function.Periodic.qParam (e : ℝ) (z : ℂ) ^ e) ^ k =
      jDerivX0 z ^ k := by
    rw [qParam_natCast_pow he, ← hjz]
  have hfγ : UpperHalfPlane.cuspFunction (e : ℝ) fγ
      (Function.Periodic.qParam (e : ℝ) (z : ℂ)) = fγ z :=
    UpperHalfPlane.eq_cuspFunction z hepos.ne' hper
  rw [hgH, hjpow, hfγ, hz]

/-! ### 4. Isomorphism between $S_{2k}(\Gamma_0(N))$ and $L(D_{2k})$ -/

private lemma eventually_notMem_of_finite_nhdsNE {X : Type*} [TopologicalSpace X] [T1Space X]
    {S : Set X} (hS : S.Finite) (x : X) : ∀ᶠ y in 𝓝[≠] x, y ∉ S := by
  rw [eventually_nhdsWithin_iff]
  have hfin : (S \ {x}).Finite := hS.sdiff
  filter_upwards [hfin.isClosed.isOpen_compl.mem_nhds fun h ↦ h.2 rfl] with y hy hne hyS
  exact hy ⟨hyS, hne⟩

private lemma eventually_mem_range_ofQuotient_nhdsNE (N : ℕ) [NeZero N] (x : X0 N) :
    ∀ᶠ y in 𝓝[≠] x, y ∈ Set.range (ofQuotient : orbitRel.Quotient (gamma0PSL N) ℍ → X0 N) := by
  cases x with
  | ofQuotient q => exact nhdsWithin_le_nhds (isOpen_range_ofQuotient.mem_nhds ⟨q, rfl⟩)
  | ofCusp C =>
    filter_upwards [eventually_notMem_of_finite_nhdsNE (finite_cuspSetX0 N) (.ofCusp C)]
      with y hy
    by_contra h
    rw [← Set.mem_compl_iff, compl_range_ofQuotient] at h
    rw [cuspSetX0_def] at hy
    exact hy h

private lemma meromorphicOrderAt_jDerivX0_pow (k : ℕ) (z : ℍ) :
    RiemannSurface.meromorphicOrderAt (fun w : ℍ ↦ jDerivX0 w ^ k) z =
      ((k : ℤ) * ((Nat.card (stabilizer psl2zToPSL2R.range z) : ℤ) - 1) : WithTop ℤ) := by
  rw [TauCeti.UpperHalfPlane.meromorphicOrderAt_eq_meromorphicOrderAt_comp_ofComplex]
  have hcomp : ((fun w : ℍ ↦ jDerivX0 w ^ k) ∘ UpperHalfPlane.ofComplex) =
      (jDerivX0 ∘ UpperHalfPlane.ofComplex) ^ k := rfl
  rw [hcomp, _root_.meromorphicOrderAt_pow
    (TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex mdifferentiable_jDerivX0
      z.im_pos).meromorphicAt, meromorphicOrderAt_jDerivX0_eq]
  norm_cast

private lemma tendsto_smul_nhdsNE (γ : SL(2, ℤ)) (z : ℍ) :
    Tendsto (fun w : ℍ ↦ mapGL ℝ γ • w) (𝓝[≠] z) (𝓝[≠] (mapGL ℝ γ • z)) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨(Homeomorph.smul (mapGL ℝ γ)).continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_iff.mpr (.of_forall fun _ hw heq ↦
        hw ((Homeomorph.smul (mapGL ℝ γ)).injective heq))⟩

private lemma sl2zToPSL2R_smul_onePoint (γ : SL(2, ℤ)) (c : OnePoint ℝ) :
    sl2zToPSL2R γ • c = mapGL ℝ γ • c := by
  rw [sl2zToPSL2R_apply, OnePoint.pslMk_smul, mapGL_real_eq_toGL]

private lemma exists_SL2Z_smul_infty_of_isCusp {N : ℕ} [NeZero N] {c : OnePoint ℝ}
    (hc : IsCusp c ((Gamma0 N).map (mapGL ℝ))) :
    ∃ γ : SL(2, ℤ), mapGL ℝ γ • (∞ : OnePoint ℝ) = c := by
  have hc1 : IsCusp c (mapGL ℝ).range :=
    (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mp hc
  have hc2 : psl2zToPSL2R.range.IsCuspPoint c :=
    (TauCeti.ModularGroup.isCuspPoint_iff_isCusp c).mpr hc1
  obtain ⟨⟨_, p, rfl⟩, hp⟩ := mem_orbit_iff.mp (TauCeti.ModularGroup.cuspPoint_mem_orbit_infty hc2)
  induction p using QuotientGroup.induction_on with
  | H γ =>
    refine ⟨γ, ?_⟩
    rw [← hp, ← sl2zToPSL2R_smul_onePoint]
    change sl2zToPSL2R γ • (∞ : OnePoint ℝ) = psl2zToPSL2R (γ : PSL(2, ℤ)) • (∞ : OnePoint ℝ)
    rw [psl2zToPSL2R_mk]

private lemma abs_det_mapGL_real (γ : SL(2, ℤ)) : |(mapGL ℝ γ).det.val| = 1 := by
  rw [Matrix.SpecialLinearGroup.det_mapGL]; simp

private def cuspFormRatioH (N k : ℕ)
    (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) (2 * (k : ℤ))) (τ : ℍ) : ℂ :=
  f τ / jDerivX0 τ ^ k

private lemma cuspFormRatioH_meromorphicAt (N k : ℕ)
    (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) (2 * (k : ℤ))) (τ : ℍ) :
    RiemannSurface.MeromorphicAt (cuspFormRatioH N k f) τ :=
  (meromorphicAt_of_eventually_mdifferentiableAt (.of_forall f.holo')).mul
    (meromorphicAt_of_eventually_mdifferentiableAt
      (.of_forall fun z ↦ (mdifferentiable_jDerivX0 z).pow k)).inv

private lemma cuspFormRatioH_invariant (N k : ℕ)
    (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) (2 * (k : ℤ)))
    (δ : gamma0PSL N) (τ : ℍ) :
    cuspFormRatioH N k f (δ • τ) = cuspFormRatioH N k f τ := by
  obtain ⟨γ, hγ, hδ⟩ := δ.property
  have hsmul : δ • τ = γ • τ := by
    change (δ : PSL(2, ℝ)) • τ = γ • τ
    rw [← hδ, UpperHalfPlane.sl2zToPSL2R_smul]
  have hf : f (γ • τ) = denom (mapGL ℝ γ) (τ : ℂ) ^ (2 * (k : ℤ)) * f τ := by
    have h := SlashInvariantForm.slash_action_eqn_of_det_pos f (Subgroup.mem_map_of_mem _ hγ)
      (det_mapGL_pos γ) τ
    rwa [abs_det_mapGL_real γ, Complex.ofReal_one, _root_.one_zpow, one_mul,
      Matrix.SpecialLinearGroup.mapGL_smul] at h
  have hden : denom (mapGL ℝ γ) (τ : ℂ) ^ (2 * (k : ℤ)) ≠ 0 :=
    zpow_ne_zero _ (denom_ne_zero (mapGL ℝ γ) τ)
  rw [hsmul, cuspFormRatioH, cuspFormRatioH, hf, jDerivX0_zpow_smul_eq, mul_div_mul_left _ _ hden]

private noncomputable def cuspFormDescendQ (N k : ℕ)
    (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) (2 * (k : ℤ))) :
    orbitRel.Quotient (gamma0PSL N) ℍ → ℂ :=
  (Subgroup.existsUnique_meromorphicAt_quotientMk (gamma0PSL N) (cuspFormRatioH N k f)
    (cuspFormRatioH_invariant N k f) (cuspFormRatioH_meromorphicAt N k f)).choose

private lemma cuspFormDescendQ_spec (N k : ℕ)
    (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) (2 * (k : ℤ))) :
    (∀ q, RiemannSurface.MeromorphicAt (cuspFormDescendQ N k f) q) ∧
      cuspFormDescendQ N k f ∘ Quotient.mk (orbitRel (gamma0PSL N) ℍ) =
        cuspFormRatioH N k f :=
  (Subgroup.existsUnique_meromorphicAt_quotientMk (gamma0PSL N) (cuspFormRatioH N k f)
    (cuspFormRatioH_invariant N k f) (cuspFormRatioH_meromorphicAt N k f)).choose_spec.1

private noncomputable def cuspFormDescendX0 (N k : ℕ)
    (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) (2 * (k : ℤ))) : X0 N → ℂ
  | .ofQuotient q => cuspFormDescendQ N k f q
  | .ofCusp _ => 0

private lemma cuspFormDescendX0_comp (N k : ℕ)
    (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) (2 * (k : ℤ))) (z : ℍ) :
    cuspFormDescendX0 N k f (.ofQuotient (Quotient.mk (orbitRel (gamma0PSL N) ℍ) z)) =
      cuspFormRatioH N k f z :=
  congrFun (cuspFormDescendQ_spec N k f).2 z

private lemma cuspForm_SL_slash_analyticAt_cuspFunction {N k : ℕ} [NeZero N]
    (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) (2 * (k : ℤ)))
    {γ : SL(2, ℤ)} {D : (gamma0PSL N).CuspDatum}
    (hDσ : D.scaling = (sl2zToPSL2R γ)⁻¹)
    (hDw : D.width = (localMultiplicity (jGamma0 N) (.ofCusp D.cuspOrbit) : ℝ)) :
    let e := localMultiplicity (jGamma0 N) (.ofCusp D.cuspOrbit)
    let fγ := f.toFun ∣[(2 * (k : ℤ))] γ
    AnalyticAt ℂ (UpperHalfPlane.cuspFunction (e : ℝ) fγ) 0 ∧
      UpperHalfPlane.cuspFunction (e : ℝ) fγ 0 = 0 := by
  intro e fγ
  have he : 1 ≤ e := localMultiplicity_pos (jGamma0 N) (.ofCusp D.cuspOrbit)
  have hepos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr he
  have hper := cuspForm_SL_slash_periodic f hDσ hDw
  have hcusp : IsCusp (mapGL ℝ γ • (∞ : OnePoint ℝ)) ((Gamma0 N).map (mapGL ℝ)) := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z,
      ← TauCeti.ModularGroup.isCuspPoint_iff_isCusp, ← sl2zToPSL2R_smul_onePoint]
    exact TauCeti.ModularGroup.isCuspPoint_infty.smul ⟨sl2zToPSL2R γ,
      TauCeti.range_sl2zToPSL2R_eq_range_psl2zToPSL2R ▸ ⟨γ, rfl⟩⟩
  have hzero : IsZeroAtImInfty fγ := by
    have hz := f.zero_at_cusps' hcusp
    rw [OnePoint.isZeroAt_iff (g := mapGL ℝ γ) rfl] at hz
    simpa [fγ, ModularForm.SL_slash, mapGL_real_eq_toGL] using hz
  have han : AnalyticAt ℂ (UpperHalfPlane.cuspFunction (e : ℝ) fγ) 0 :=
    UpperHalfPlane.analyticAt_cuspFunction_zero hepos hper
      (fun τ ↦ (f.holo' _).slash (2 * (k : ℤ))) hzero.isBoundedAtImInfty
  have ht1 : Tendsto (fun z : ℍ ↦ UpperHalfPlane.cuspFunction (e : ℝ) fγ
      (Function.Periodic.qParam (e : ℝ) (z : ℂ))) atImInfty (𝓝 0) :=
    hzero.congr' (.of_forall fun z ↦ (UpperHalfPlane.eq_cuspFunction z hepos.ne' hper).symm)
  have ht2 : Tendsto (fun z : ℍ ↦ UpperHalfPlane.cuspFunction (e : ℝ) fγ
      (Function.Periodic.qParam (e : ℝ) (z : ℂ))) atImInfty
      (𝓝 (UpperHalfPlane.cuspFunction (e : ℝ) fγ 0)) :=
    han.continuousAt.tendsto.comp
      ((TauCeti.UpperHalfPlane.tendsto_qParam_atImInfty hepos).mono_right nhdsWithin_le_nhds)
  exact ⟨han, tendsto_nhds_unique ht2 ht1⟩

private lemma cuspForm_cuspExtension_eventuallyEq {N k : ℕ} [NeZero N]
    (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) (2 * (k : ℤ)))
    {γ : SL(2, ℤ)} {D : (gamma0PSL N).CuspDatum}
    (hDσ : D.scaling = (sl2zToPSL2R γ)⁻¹)
    (hDw : D.width = (localMultiplicity (jGamma0 N) (.ofCusp D.cuspOrbit) : ℝ)) :
    let e := localMultiplicity (jGamma0 N) (.ofCusp D.cuspOrbit)
    let fγ := f.toFun ∣[(2 * (k : ℤ))] γ
    (cuspExtension D (cuspFormRatioH N k f) * fun q : ℂ ↦ jDerivCuspH (q ^ e) ^ k) =ᶠ[𝓝[≠] 0]
      UpperHalfPlane.cuspFunction (e : ℝ) fγ := by
  intro e fγ
  refine cusp_eventuallyEq_cuspFunction (cuspFormRatioH N k f) fγ γ hDσ hDw
    (cuspForm_SL_slash_periodic f hDσ hDw) (cuspFormRatioH_invariant N k f) ?_
  have hne0 : ∀ᶠ q in 𝓝[≠] (0 : ℂ), jDerivCuspH q ≠ 0 :=
    (_root_.meromorphicOrderAt_ne_top_iff_eventually_ne_zero meromorphicAt_jDerivCuspH_zero).mp
      (by rw [meromorphicOrderAt_jDerivCuspH_zero]; exact WithTop.coe_ne_top)
  filter_upwards [jDerivX0_eventuallyEq_jDerivCuspH_atImInfty,
    (TauCeti.UpperHalfPlane.tendsto_qParam_atImInfty one_pos).eventually hne0] with z hz _
  have hjne : jDerivX0 z ≠ 0 := by rwa [hz]
  rw [cuspFormRatioH, jDerivX0_zpow_smul_eq, div_eq_mul_inv, mul_inv, mul_assoc,
    mul_assoc (denom (mapGL ℝ γ) (z : ℂ) ^ (2 * (k : ℤ)))⁻¹ (jDerivX0 z ^ k)⁻¹,
    inv_mul_cancel₀ (pow_ne_zero k hjne), mul_one, ← _root_.zpow_neg]
  simp [fγ, ModularForm.SL_slash_apply, mapGL_real_eq_toGL]

private lemma cuspFormDescendX0_meromorphicAt (N k : ℕ) [NeZero N]
    (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) (2 * (k : ℤ))) (x : X0 N) :
    RiemannSurface.MeromorphicAt (cuspFormDescendX0 N k f) x := by
  cases x with
  | ofQuotient q =>
    rw [CompactifiedQuotient.meromorphicAt_ofQuotient_iff]
    exact (cuspFormDescendQ_spec N k f).1 q
  | ofCusp C =>
    obtain ⟨γ, rfl⟩ := (Gamma0 N).cuspOrbitOfSL2Z_surjective C
    obtain ⟨D, -, hDσ, hDorb, hDw⟩ := exists_cuspDatum_of_SL2Z N γ
    rw [← hDorb, CompactifiedQuotient.meromorphicAt_ofCusp_iff D (cuspFormDescendX0_comp N k f)]
    set e := localMultiplicity (jGamma0 N) (.ofCusp D.cuspOrbit)
    have he : 1 ≤ e := localMultiplicity_pos (jGamma0 N) (.ofCusp D.cuspOrbit)
    obtain ⟨han, -⟩ := cuspForm_SL_slash_analyticAt_cuspFunction f hDσ hDw
    have hJ := meromorphicAt_jDerivCuspH_pow e k
    have hJne : ∀ᶠ q in 𝓝[≠] (0 : ℂ), jDerivCuspH (q ^ e) ^ k ≠ 0 :=
      (_root_.meromorphicOrderAt_ne_top_iff_eventually_ne_zero hJ).mp
        (by rw [meromorphicOrderAt_jDerivCuspH_pow he]; exact WithTop.coe_ne_top)
    have heq : cuspExtension D (cuspFormRatioH N k f) =ᶠ[𝓝[≠] 0]
        (UpperHalfPlane.cuspFunction (e : ℝ) (f.toFun ∣[(2 * (k : ℤ))] γ) *
          (fun q : ℂ ↦ jDerivCuspH (q ^ e) ^ k)⁻¹) := by
      filter_upwards [cuspForm_cuspExtension_eventuallyEq f hDσ hDw, hJne] with q hq hqne
      simp only [Pi.mul_apply, Pi.inv_apply] at hq ⊢
      rw [← hq, mul_assoc, mul_inv_cancel₀ hqne, mul_one]
    exact (han.meromorphicAt.mul hJ.inv).congr heq.symm

private noncomputable def cuspFormToMeromorphic (N k : ℕ) [NeZero N]
    (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) (2 * (k : ℤ))) : MeromorphicFunction (X0 N) :=
  MeromorphicFunction.ofMeromorphic (cuspFormDescendX0_meromorphicAt N k f)

private lemma cuspFormToMeromorphic_finitePart_eventuallyEq (N k : ℕ) [NeZero N]
    (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) (2 * (k : ℤ))) (x : X0 N) :
    (cuspFormToMeromorphic N k f).finitePart =ᶠ[𝓝[≠] x] cuspFormDescendX0 N k f :=
  MeromorphicFunction.finitePart_ofMeromorphic_eventuallyEq
    (cuspFormDescendX0_meromorphicAt N k f) x

private lemma cuspFormToMeromorphic_mem (N k : ℕ) [NeZero N]
    (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) (2 * (k : ℤ))) :
    cuspFormToMeromorphic N k f ∈ TauCeti.riemannRochSpace (cuspDivisorX0 N k) := by
  by_cases hg0 : cuspFormToMeromorphic N k f = 0
  · rw [hg0]; exact Submodule.zero_mem _
  rw [TauCeti.mem_riemannRochSpace_iff_neg_le_ord hg0]
  intro P
  obtain ⟨x, rfl⟩ := (placeEquivX0 N).surjective P
  rw [← WithTop.coe_le_coe, ← order_eq_ord_placeEquivX0 N x hg0,
    MeromorphicFunction.order_apply]
  have hord_eq : RiemannSurface.meromorphicOrderAt (cuspFormToMeromorphic N k f).finitePart x =
      RiemannSurface.meromorphicOrderAt (cuspFormDescendX0 N k f) x :=
    RiemannSurface.meromorphicOrderAt_congr
      (cuspFormToMeromorphic_finitePart_eventuallyEq N k f x)
  rw [hord_eq]
  cases x with
  | ofQuotient q =>
    induction q using Quotient.inductionOn with
    | h z =>
      have hnt : RiemannSurface.meromorphicOrderAt (cuspFormDescendX0 N k f)
          (.ofQuotient (Quotient.mk'' z)) ≠ ⊤ := by
        rw [← hord_eq, ← MeromorphicFunction.order_apply, order_eq_ord_placeEquivX0 N _ hg0]
        exact WithTop.coe_ne_top
      obtain ⟨y, hy⟩ := WithTop.ne_top_iff_exists.mp hnt
      rw [← hy, WithTop.coe_le_coe]
      have hmult := CompactifiedQuotient.meromorphicOrderAt_comp_ofQuotient_mk
        (cuspFormDescendX0 N k f) z
      have hcomp_eq :
          (cuspFormDescendX0 N k f ∘ ofQuotient ∘ Quotient.mk (orbitRel (gamma0PSL N) ℍ)) =
            cuspFormRatioH N k f := funext (cuspFormDescendX0_comp N k f)
      rw [hcomp_eq, ← Quotient.mk''_eq_mk, ← hy] at hmult
      have hf_eq : (f : ℍ → ℂ) =ᶠ[𝓝[≠] z]
          (fun w : ℍ ↦ cuspFormRatioH N k f w * jDerivX0 w ^ k) := by
        filter_upwards [jDerivX0_ne_zero_eventually z] with w hw
        simp only [cuspFormRatioH, div_mul_cancel₀ _ (pow_ne_zero k hw)]
      have hf_nn : (0 : WithTop ℤ) ≤ RiemannSurface.meromorphicOrderAt (f : ℍ → ℂ) z := by
        rw [TauCeti.UpperHalfPlane.meromorphicOrderAt_eq_meromorphicOrderAt_comp_ofComplex]
        exact (TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex f.holo'
          z.im_pos).meromorphicOrderAt_nonneg
      have hmul_ord := RiemannSurface.meromorphicOrderAt_mul (cuspFormRatioH_meromorphicAt N k f z)
        (meromorphicAt_of_eventually_mdifferentiableAt
          (.of_forall fun w ↦ (mdifferentiable_jDerivX0 w).pow k))
      change RiemannSurface.meromorphicOrderAt
          (fun w : ℍ ↦ cuspFormRatioH N k f w * jDerivX0 w ^ k) z =
        RiemannSurface.meromorphicOrderAt (cuspFormRatioH N k f) z +
          RiemannSurface.meromorphicOrderAt (fun w : ℍ ↦ jDerivX0 w ^ k) z at hmul_ord
      rw [RiemannSurface.meromorphicOrderAt_congr hf_eq, hmul_ord,
        hmult, meromorphicOrderAt_jDerivX0_pow] at hf_nn
      have hle_int : (0 : ℤ) ≤ (Nat.card (stabilizer (gamma0PSL N) z) : ℤ) * y +
          (k : ℤ) * ((Nat.card (stabilizer psl2zToPSL2R.range z) : ℤ) - 1) := by
        rw [← WithTop.coe_le_coe]; push_cast; exact hf_nn
      exact (interior_order_iff_neg_coeff_le N k z y).mp hle_int
  | ofCusp C =>
    obtain ⟨γ, rfl⟩ := (Gamma0 N).cuspOrbitOfSL2Z_surjective C
    obtain ⟨D, -, hDσ, hDorb, hDw⟩ := exists_cuspDatum_of_SL2Z N γ
    rw [← hDorb, CompactifiedQuotient.meromorphicOrderAt_ofCusp D (cuspFormDescendX0_comp N k f),
      coeff_cuspDivisorX0_ofCusp_eq]
    set e := localMultiplicity (jGamma0 N) (.ofCusp D.cuspOrbit)
    have he : 1 ≤ e := localMultiplicity_pos (jGamma0 N) (.ofCusp D.cuspOrbit)
    obtain ⟨han, hval⟩ := cuspForm_SL_slash_analyticAt_cuspFunction f hDσ hDw
    have hF1 : (1 : WithTop ℤ) ≤ _root_.meromorphicOrderAt
        (UpperHalfPlane.cuspFunction (e : ℝ) (f.toFun ∣[(2 * (k : ℤ))] γ)) 0 := by
      rw [han.meromorphicOrderAt_eq]
      have hne0 := han.analyticOrderAt_ne_zero.mpr hval
      cases ho : analyticOrderAt (UpperHalfPlane.cuspFunction (e : ℝ)
          (f.toFun ∣[(2 * (k : ℤ))] γ)) 0 with
      | top => simp
      | coe m =>
        rw [ho] at hne0
        have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hne0)
        rw [ENat.map_natCast]; exact_mod_cast hm1
    have hmul_ord := _root_.meromorphicOrderAt_mul
      ((CompactifiedQuotient.meromorphicAt_ofCusp_iff D (cuspFormDescendX0_comp N k f)).mp
        (cuspFormDescendX0_meromorphicAt N k f (.ofCusp D.cuspOrbit)))
      (meromorphicAt_jDerivCuspH_pow e k)
    rw [_root_.meromorphicOrderAt_congr (cuspForm_cuspExtension_eventuallyEq f hDσ hDw),
      meromorphicOrderAt_jDerivCuspH_pow he k] at hmul_ord
    have hge : (1 : WithTop ℤ) ≤
        _root_.meromorphicOrderAt (cuspExtension D (cuspFormRatioH N k f)) 0 +
          (-(((k * e : ℕ) : ℤ) : WithTop ℤ)) := hmul_ord ▸ hF1
    have hnt_ext : _root_.meromorphicOrderAt (cuspExtension D (cuspFormRatioH N k f)) 0 ≠ ⊤ := by
      intro htop
      rw [← hDorb] at hord_eq
      rw [← CompactifiedQuotient.meromorphicOrderAt_ofCusp D (cuspFormDescendX0_comp N k f),
        ← hord_eq, ← MeromorphicFunction.order_apply, order_eq_ord_placeEquivX0 N _ hg0] at htop
      exact WithTop.coe_ne_top htop
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hnt_ext
    rw [← hm, WithTop.coe_le_coe]
    have hm_int : (1 : ℤ) ≤ m + -((k * e : ℕ) : ℤ) :=
      WithTop.coe_le_coe.mp (by simpa [← hm] using hge)
    push_cast at hm_int ⊢; linarith

private lemma cuspFormToMeromorphic_add (N k : ℕ) [NeZero N]
    (f₁ f₂ : CuspForm ((Gamma0 N).map (mapGL ℝ)) (2 * (k : ℤ))) :
    cuspFormToMeromorphic N k (f₁ + f₂) =
      cuspFormToMeromorphic N k f₁ + cuspFormToMeromorphic N k f₂ := by
  refine MeromorphicFunction.eq_of_eventuallyEq_finitePart fun x ↦ ?_
  filter_upwards [cuspFormToMeromorphic_finitePart_eventuallyEq N k (f₁ + f₂) x,
    cuspFormToMeromorphic_finitePart_eventuallyEq N k f₁ x,
    cuspFormToMeromorphic_finitePart_eventuallyEq N k f₂ x,
    MeromorphicFunction.finitePart_add_eventuallyEq
      (cuspFormToMeromorphic N k f₁) (cuspFormToMeromorphic N k f₂) x,
    eventually_mem_range_ofQuotient_nhdsNE N x] with y hy0 hy1 hy2 hyadd hq
  obtain ⟨q, rfl⟩ := hq
  induction q using Quotient.inductionOn with
  | h z =>
    rw [hy0, hyadd, Pi.add_apply, hy1, hy2, cuspFormDescendX0_comp, cuspFormDescendX0_comp,
      cuspFormDescendX0_comp, cuspFormRatioH, cuspFormRatioH, cuspFormRatioH, FunLike.coe_add,
      Pi.add_apply, add_div]

private lemma cuspFormToMeromorphic_smul (N k : ℕ) [NeZero N] (c : ℂ)
    (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) (2 * (k : ℤ))) :
    cuspFormToMeromorphic N k (c • f) = c • cuspFormToMeromorphic N k f := by
  refine MeromorphicFunction.eq_of_eventuallyEq_finitePart fun x ↦ ?_
  rw [Algebra.smul_def]
  filter_upwards [cuspFormToMeromorphic_finitePart_eventuallyEq N k (c • f) x,
    cuspFormToMeromorphic_finitePart_eventuallyEq N k f x,
    MeromorphicFunction.finitePart_mul_eventuallyEq
      (algebraMap ℂ (MeromorphicFunction (X0 N)) c) (cuspFormToMeromorphic N k f) x,
    eventually_mem_range_ofQuotient_nhdsNE N x] with y hy0 hy1 hymul hq
  obtain ⟨q, rfl⟩ := hq
  induction q using Quotient.inductionOn with
  | h z =>
    rw [hy0, hymul, Pi.mul_apply, MeromorphicFunction.finitePart_algebraMap, hy1,
      cuspFormDescendX0_comp, cuspFormDescendX0_comp, cuspFormRatioH, cuspFormRatioH,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_div_assoc]

/-- The canonical $\mathbb{C}$-linear map from $S_{2k}(\Gamma_0(N))$ to the Riemann--Roch space
$L(D_{2k})$ sending $f$ to $f(\tau) / j'(\tau)^k$. -/
noncomputable def cuspFormToRiemannRochSpace (N k : ℕ) [NeZero N] :
    CuspForm ((Gamma0 N).map (mapGL ℝ)) (2 * (k : ℤ)) →ₗ[ℂ]
      TauCeti.riemannRochSpace (cuspDivisorX0 N k) where
  toFun f := ⟨cuspFormToMeromorphic N k f, cuspFormToMeromorphic_mem N k f⟩
  map_add' f₁ f₂ := Subtype.ext (cuspFormToMeromorphic_add N k f₁ f₂)
  map_smul' c f := Subtype.ext (cuspFormToMeromorphic_smul N k c f)

private lemma cuspFormToRiemannRochSpace_injective (N k : ℕ) [NeZero N] :
    Function.Injective (cuspFormToRiemannRochSpace N k) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  have hzero : cuspFormToMeromorphic N k f = 0 := congrArg Subtype.val hf
  ext z
  have hord : RiemannSurface.meromorphicOrderAt (cuspFormDescendX0 N k f)
      (.ofQuotient (Quotient.mk'' z)) = ⊤ := by
    have h := congrArg (MeromorphicFunction.order (.ofQuotient (Quotient.mk'' z))) hzero
    rw [AddValuation.map_zero, MeromorphicFunction.order_apply,
      RiemannSurface.meromorphicOrderAt_congr
        (cuspFormToMeromorphic_finitePart_eventuallyEq N k f _)] at h
    exact h
  have hcomp := CompactifiedQuotient.meromorphicOrderAt_comp_ofQuotient_mk
    (cuspFormDescendX0 N k f) z
  have hcomp_eq : (cuspFormDescendX0 N k f ∘ ofQuotient ∘ Quotient.mk (orbitRel (gamma0PSL N) ℍ)) =
      cuspFormRatioH N k f := funext (cuspFormDescendX0_comp N k f)
  rw [hcomp_eq, ← Quotient.mk''_eq_mk, hord] at hcomp
  have hm_ne : (Nat.card (stabilizer (gamma0PSL N) z) : WithTop ℤ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := ↥(stabilizer (gamma0PSL N) z))).ne'
  have htop : RiemannSurface.meromorphicOrderAt (cuspFormRatioH N k f) z = ⊤ := by
    rw [hcomp, WithTop.mul_top hm_ne]
  rw [TauCeti.UpperHalfPlane.meromorphicOrderAt_eq_meromorphicOrderAt_comp_ofComplex,
    _root_.meromorphicOrderAt_eq_top_iff] at htop
  have hlim_z : Tendsto (fun w : ℍ ↦ f w) (𝓝[≠] z) (𝓝 (f z)) :=
    f.holo'.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hev_z : ∀ᶠ w in 𝓝[≠] z, f w = 0 := by
    have htend : Tendsto ((↑) : ℍ → ℂ) (𝓝[≠] z) (𝓝[≠] (z : ℂ)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨UpperHalfPlane.continuous_coe.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_iff.mpr (.of_forall fun w (hw : w ≠ z) ↦
            by simp [UpperHalfPlane.coe_injective.ne hw])⟩
    filter_upwards [htend.eventually htop, jDerivX0_ne_zero_eventually z] with w hw hjw
    simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply] at hw
    rw [cuspFormRatioH, div_eq_zero_iff] at hw
    exact hw.resolve_right (pow_ne_zero k hjw)
  exact tendsto_nhds_unique hlim_z (tendsto_const_nhds.congr' (hev_z.mono fun _ hw ↦ hw.symm))

private lemma riemannRoch_lift_meromorphic {N k : ℕ} [NeZero N]
    {g : MeromorphicFunction (X0 N)} (hg : g ∈ TauCeti.riemannRochSpace (cuspDivisorX0 N k)) :
    let h : ℍ → ℂ := fun z ↦ g.finitePart (.ofQuotient (Quotient.mk'' z)) * jDerivX0 z ^ k
    (∀ z : ℍ, RiemannSurface.MeromorphicAt h z) ∧
      (∀ z : ℍ, 0 ≤ RiemannSurface.meromorphicOrderAt h z) := by
  intro h
  have hmer_gH : ∀ z : ℍ,
      RiemannSurface.MeromorphicAt (fun w : ℍ ↦ g.finitePart (.ofQuotient (Quotient.mk'' w))) z :=
    fun z ↦ by
      have h1 := g.meromorphicAt_finitePart (.ofQuotient (Quotient.mk'' z))
      rw [CompactifiedQuotient.meromorphicAt_ofQuotient_mk_iff] at h1
      exact h1.congr (.of_forall fun _ ↦ rfl)
  have hmer_h : ∀ z : ℍ, RiemannSurface.MeromorphicAt h z := fun z ↦
    (hmer_gH z).mul (meromorphicAt_of_eventually_mdifferentiableAt
      (.of_forall fun w ↦ (mdifferentiable_jDerivX0 w).pow k))
  refine ⟨hmer_h, fun z ↦ ?_⟩
  by_cases hg0 : g = 0
  · subst hg0; simp [h, RiemannSurface.meromorphicOrderAt_const]
  have hmem := (TauCeti.mem_riemannRochSpace_iff_neg_le_ord hg0).mp hg
    (placeEquivX0 N (.ofQuotient (Quotient.mk'' z)))
  have hmult := CompactifiedQuotient.meromorphicOrderAt_comp_ofQuotient_mk g.finitePart z
  have hcomp_eq : (g.finitePart ∘ ofQuotient ∘ Quotient.mk (orbitRel (gamma0PSL N) ℍ)) =
      fun w : ℍ ↦ g.finitePart (.ofQuotient (Quotient.mk'' w)) :=
    rfl
  rw [hcomp_eq, ← Quotient.mk''_eq_mk, ← MeromorphicFunction.order_apply] at hmult
  have hle_int : (0 : ℤ) ≤ (Nat.card (stabilizer (gamma0PSL N) z) : ℤ) *
      ((placeEquivX0 N (.ofQuotient (Quotient.mk'' z))).ord g) +
      (k : ℤ) * ((Nat.card (stabilizer psl2zToPSL2R.range z) : ℤ) - 1) :=
    (interior_order_iff_neg_coeff_le N k z _).mpr hmem
  have hnt_ord : MeromorphicFunction.order (.ofQuotient (Quotient.mk'' z)) g ≠ ⊤ := by
    rw [order_eq_ord_placeEquivX0 N _ hg0]; exact WithTop.coe_ne_top
  obtain ⟨y, hy⟩ := WithTop.ne_top_iff_exists.mp hnt_ord
  have hmul_ord := RiemannSurface.meromorphicOrderAt_mul (hmer_gH z)
    (meromorphicAt_of_eventually_mdifferentiableAt
      (.of_forall fun w ↦ (mdifferentiable_jDerivX0 w).pow k))
  change RiemannSurface.meromorphicOrderAt h z =
    RiemannSurface.meromorphicOrderAt (fun w : ℍ ↦ g.finitePart (.ofQuotient (Quotient.mk'' w))) z +
      RiemannSurface.meromorphicOrderAt (fun w : ℍ ↦ jDerivX0 w ^ k) z at hmul_ord
  have hy_eq : (placeEquivX0 N (.ofQuotient (Quotient.mk'' z))).ord g = y := by
    rw [← WithTop.coe_inj, ← order_eq_ord_placeEquivX0 N _ hg0, ← hy]
  rw [hy_eq] at hle_int
  rw [hmul_ord, hmult, meromorphicOrderAt_jDerivX0_pow, ← hy]
  exact_mod_cast hle_int

private lemma riemannRoch_lift_slash_eq (k : ℕ) {N : ℕ}
    (g : MeromorphicFunction (X0 N)) (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 N) (w : ℍ) :
    ((fun z : ℍ ↦ g.finitePart (.ofQuotient (Quotient.mk'' z)) * jDerivX0 z ^ k) ∣[(2 * (k : ℤ))]
        (mapGL ℝ γ)) w =
      g.finitePart (.ofQuotient (Quotient.mk'' w)) * jDerivX0 w ^ k := by
  rw [ModularForm.slash_apply_of_det_pos (2 * (k : ℤ)) (det_mapGL_pos γ), abs_det_mapGL_real γ,
    Complex.ofReal_one, _root_.one_zpow, mul_one]
  have hsmul : mapGL ℝ γ • w = γ • w := rfl
  have hinv : g.finitePart (.ofQuotient (Quotient.mk'' (γ • w))) =
      g.finitePart (.ofQuotient (Quotient.mk'' w)) := by
    have hq : (Quotient.mk'' (γ • w) : orbitRel.Quotient (gamma0PSL N) ℍ) = Quotient.mk'' w :=
      Quotient.sound' (orbitRel_apply.mpr
        ⟨⟨sl2zToPSL2R γ, Subgroup.mem_map_of_mem _ hγ⟩, UpperHalfPlane.sl2zToPSL2R_smul γ w⟩)
    rw [hq]
  have hcancel : denom (mapGL ℝ γ) (w : ℂ) ^ (2 * (k : ℤ)) * jDerivX0 w ^ k *
      denom (mapGL ℝ γ) (w : ℂ) ^ (-(2 * (k : ℤ))) = jDerivX0 w ^ k := by
    rw [mul_right_comm, ← _root_.zpow_add₀ (denom_ne_zero (mapGL ℝ γ) w), add_neg_cancel,
      _root_.zpow_zero, one_mul]
  rw [hsmul, hinv, jDerivX0_zpow_smul_eq, mul_assoc, hcancel]

private lemma cuspFormToRiemannRochSpace_surjective (N k : ℕ) [NeZero N] :
    Function.Surjective (cuspFormToRiemannRochSpace N k) := by
  rintro ⟨g, hg⟩
  by_cases hg0 : g = 0
  · subst hg0; exact ⟨0, Subtype.ext (by simp)⟩
  let gH : ℍ → ℂ := fun z ↦ g.finitePart (.ofQuotient (Quotient.mk'' z))
  let h : ℍ → ℂ := fun z ↦ gH z * jDerivX0 z ^ k
  obtain ⟨hmer_h, hord_h⟩ := riemannRoch_lift_meromorphic hg
  let fFun : ℍ → ℂ := fun τ ↦ OnePoint.affineChart (RiemannSurface.sphereMap h τ)
  have hf_md : MDiff fFun := fun τ ↦
    (contMDiffAt_affineChart_sphereMap (hmer_h τ) (hord_h τ)).mdifferentiableAt (by simp)
  have hf_slash : ∀ γ ∈ (Gamma0 N).map (mapGL ℝ), fFun ∣[(2 * (k : ℤ))] γ = fFun := by
    rintro _ ⟨γ, hγ, rfl⟩
    ext τ
    have hev_eq : (fFun ∣[(2 * (k : ℤ))] (mapGL ℝ γ)) =ᶠ[𝓝[≠] τ] fFun := by
      filter_upwards [(tendsto_smul_nhdsNE γ τ).eventually
        (affineChart_sphereMap_eventuallyEq (hmer_h (mapGL ℝ γ • τ))),
        affineChart_sphereMap_eventuallyEq (hmer_h τ)] with w hw1 hw2
      rw [ModularForm.slash_apply_of_det_pos (2 * (k : ℤ)) (det_mapGL_pos γ)]
      have h1 := riemannRoch_lift_slash_eq k g γ hγ w
      rw [ModularForm.slash_apply_of_det_pos (2 * (k : ℤ)) (det_mapGL_pos γ)] at h1
      dsimp only [fFun] at hw1 hw2 ⊢; rw [hw1, h1, ← hw2]
    exact tendsto_nhds_unique
      (((hf_md (mapGL ℝ γ • τ)).slash (2 * (k : ℤ))).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds)
      (((hf_md τ).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hev_eq.symm)
  have hf_zero : ∀ c : OnePoint ℝ, IsCusp c ((Gamma0 N).map (mapGL ℝ)) →
      c.IsZeroAt fFun (2 * (k : ℤ)) := fun c hc ↦ by
    obtain ⟨γ, rfl⟩ := exists_SL2Z_smul_infty_of_isCusp hc
    rw [OnePoint.isZeroAt_iff (g := mapGL ℝ γ) rfl]
    obtain ⟨D, -, hDσ, -, hDw⟩ := exists_cuspDatum_of_SL2Z N γ
    set e := localMultiplicity (jGamma0 N) (.ofCusp D.cuspOrbit)
    have he : 1 ≤ e := localMultiplicity_pos (jGamma0 N) (.ofCusp D.cuspOrbit)
    have hepos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr he
    let Fγ : ℂ → ℂ := cuspExtension D gH * fun q : ℂ ↦ jDerivCuspH (q ^ e) ^ k
    have hm_ext : _root_.MeromorphicAt (cuspExtension D gH) 0 := by
      rw [← CompactifiedQuotient.meromorphicAt_ofCusp_iff D (fun _ ↦ rfl)]
      exact g.meromorphicAt_finitePart (.ofCusp D.cuspOrbit)
    have hm_Fγ : _root_.MeromorphicAt Fγ 0 := hm_ext.mul (meromorphicAt_jDerivCuspH_pow e k)
    have hord_Fγ : (0 : WithTop ℤ) < _root_.meromorphicOrderAt Fγ 0 := by
      have hmem := (TauCeti.mem_riemannRochSpace_iff_neg_le_ord hg0).mp hg
        (placeEquivX0 N (.ofCusp D.cuspOrbit))
      rw [coeff_cuspDivisorX0_ofCusp_eq] at hmem
      have hnt_ext : _root_.meromorphicOrderAt (cuspExtension D gH) 0 ≠ ⊤ := by
        intro htop
        rw [← CompactifiedQuotient.meromorphicOrderAt_ofCusp D (fun _ ↦ rfl),
          ← MeromorphicFunction.order_apply, order_eq_ord_placeEquivX0 N _ hg0] at htop
        exact WithTop.coe_ne_top htop
      obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hnt_ext
      have hm_eq : (placeEquivX0 N (.ofCusp D.cuspOrbit)).ord g = m := by
        rw [← WithTop.coe_inj, ← order_eq_ord_placeEquivX0 N _ hg0,
          MeromorphicFunction.order_apply, CompactifiedQuotient.meromorphicOrderAt_ofCusp D
            (fun _ ↦ rfl), ← hm]
      rw [hm_eq] at hmem
      rw [_root_.meromorphicOrderAt_mul hm_ext (meromorphicAt_jDerivCuspH_pow e k),
        meromorphicOrderAt_jDerivCuspH_pow he k, ← hm]
      norm_cast; push_cast at hmem ⊢; linarith
    have ht_comp : Tendsto (fun z : ℍ ↦ Fγ (Function.Periodic.qParam (e : ℝ) (z : ℂ)))
        atImInfty (𝓝 0) :=
      (_root_.tendsto_zero_of_meromorphicOrderAt_pos hord_Fγ).comp
        (TauCeti.UpperHalfPlane.tendsto_qParam_atImInfty hepos)
    have hcont_Fγ : ∀ᶠ z : ℍ in atImInfty,
        ContinuousAt (fun w : ℍ ↦ Fγ (Function.Periodic.qParam (e : ℝ) (w : ℂ))) z := by
      filter_upwards [(TauCeti.UpperHalfPlane.tendsto_qParam_atImInfty hepos).eventually
        hm_Fγ.eventually_analyticAt] with z hz
      exact ContinuousAt.comp (f := fun w : ℍ ↦ Function.Periodic.qParam (e : ℝ) (w : ℂ))
        hz.continuousAt ((TauCeti.Periodic.hasDerivAt_qParam (e : ℝ)
          (z : ℂ)).continuousAt.comp UpperHalfPlane.continuous_coe.continuousAt)
    have hrel_Fγ : ∀ᶠ z : ℍ in atImInfty,
        Fγ (Function.Periodic.qParam (e : ℝ) (z : ℂ)) =
          (h ∣[(2 * (k : ℤ))] (mapGL ℝ γ)) z := by
      filter_upwards [jDerivX0_eventuallyEq_jDerivCuspH_atImInfty] with z hjz
      have hcoord : D.coordinate (γ • z) = Function.Periodic.qParam (e : ℝ) (z : ℂ) := by
        rw [D.coordinate_apply, hDσ, hDw, ← UpperHalfPlane.sl2zToPSL2R_smul, inv_smul_smul]
      have hgH : cuspExtension D gH (Function.Periodic.qParam (e : ℝ) (z : ℂ)) = gH (γ • z) := by
        rw [← hcoord]
        exact D.cuspExtension_coordinate gH (fun δ w ↦ by
          have hq : (Quotient.mk'' (δ • w) : orbitRel.Quotient (gamma0PSL N) ℍ) =
              Quotient.mk'' w := Quotient.sound' (orbitRel_apply.mpr ⟨(δ : gamma0PSL N), rfl⟩)
          dsimp [gH]; rw [hq]) (γ • z)
      have hjpow : jDerivCuspH (Function.Periodic.qParam (e : ℝ) (z : ℂ) ^ e) ^ k =
          jDerivX0 z ^ k := by rw [qParam_natCast_pow he, ← hjz]
      dsimp only [Fγ, Pi.mul_apply]
      rw [hgH, hjpow, ModularForm.slash_apply_of_det_pos (2 * (k : ℤ)) (det_mapGL_pos γ),
        abs_det_mapGL_real γ, Complex.ofReal_one, _root_.one_zpow, mul_one]
      have hsmul : mapGL ℝ γ • z = γ • z := rfl
      have hcancel : denom (mapGL ℝ γ) (z : ℂ) ^ (2 * (k : ℤ)) * jDerivX0 z ^ k *
          denom (mapGL ℝ γ) (z : ℂ) ^ (-(2 * (k : ℤ))) = jDerivX0 z ^ k := by
        rw [mul_right_comm, ← _root_.zpow_add₀ (denom_ne_zero (mapGL ℝ γ) z), add_neg_cancel,
          _root_.zpow_zero, one_mul]
      dsimp only [h]; rw [hsmul, jDerivX0_zpow_smul_eq, mul_assoc, hcancel]
    have hEv : {z : ℍ |
        ContinuousAt (fun w : ℍ ↦ Fγ (Function.Periodic.qParam (e : ℝ) (w : ℂ))) z ∧
          Fγ (Function.Periodic.qParam (e : ℝ) (z : ℂ)) =
            (h ∣[(2 * (k : ℤ))] (mapGL ℝ γ)) z} ∈ atImInfty :=
      hcont_Fγ.and hrel_Fγ
    obtain ⟨A, hA⟩ := (UpperHalfPlane.atImInfty_mem _).mp hEv
    have hfγ_eq : (fun z : ℍ ↦ (fFun ∣[(2 * (k : ℤ))] (mapGL ℝ γ)) z) =ᶠ[atImInfty]
        (fun z : ℍ ↦ Fγ (Function.Periodic.qParam (e : ℝ) (z : ℂ))) := by
      refine (UpperHalfPlane.atImInfty_mem _).mpr ⟨A + 1, fun z hz ↦ ?_⟩
      have hev_nhds : (fFun ∣[(2 * (k : ℤ))] (mapGL ℝ γ)) =ᶠ[𝓝[≠] z]
          (fun w : ℍ ↦ Fγ (Function.Periodic.qParam (e : ℝ) (w : ℂ))) := by
        have hlt : A < UpperHalfPlane.im z := by linarith
        have hopen : {w : ℍ | A < UpperHalfPlane.im w} ∈ 𝓝 z :=
          (isOpen_lt continuous_const UpperHalfPlane.continuous_im).mem_nhds hlt
        filter_upwards [nhdsWithin_le_nhds hopen, (tendsto_smul_nhdsNE γ z).eventually
          (affineChart_sphereMap_eventuallyEq (hmer_h (mapGL ℝ γ • z)))] with w hwA hw_sp
        rw [(hA w hwA.le).2, ModularForm.slash_apply_of_det_pos (2 * (k : ℤ)) (det_mapGL_pos γ),
          ModularForm.slash_apply_of_det_pos (2 * (k : ℤ)) (det_mapGL_pos γ)]
        dsimp only [fFun]; rw [hw_sp]
      exact tendsto_nhds_unique
        (((hf_md (mapGL ℝ γ • z)).slash (2 * (k : ℤ))).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds)
        (((hA z (by linarith)).1.tendsto.mono_left nhdsWithin_le_nhds).congr' hev_nhds.symm)
    exact ht_comp.congr' (EventuallyEq.symm hfγ_eq)
  let fCusp : CuspForm ((Gamma0 N).map (mapGL ℝ)) (2 * (k : ℤ)) :=
    { toSlashInvariantForm := { toFun := fFun, slash_action_eq' := hf_slash }
      holo' := hf_md
      zero_at_cusps' := fun hc ↦ hf_zero _ hc }
  refine ⟨fCusp, Subtype.ext (MeromorphicFunction.eq_of_eventuallyEq_finitePart fun x ↦ ?_)⟩
  change (cuspFormToMeromorphic N k fCusp).finitePart =ᶠ[𝓝[≠] x] g.finitePart
  filter_upwards [cuspFormToMeromorphic_finitePart_eventuallyEq N k fCusp x,
    eventually_mem_range_ofQuotient_nhdsNE N x, g.eventually_ne_infty x,
    eventually_notMem_of_finite_nhdsNE
      ((jGamma0 N).finite_fiber (ModularForm.j UpperHalfPlane.ρ : OnePoint ℂ)) x,
    eventually_notMem_of_finite_nhdsNE
      ((jGamma0 N).finite_fiber (ModularForm.j UpperHalfPlane.I : OnePoint ℂ)) x] with
    y hy_fp hy_q hy_inf hy_ρ hy_I
  obtain ⟨q, rfl⟩ := hy_q; induction q using Quotient.inductionOn with
  | h z =>
    rw [hy_fp, cuspFormDescendX0_comp, cuspFormRatioH]
    have hne_ρ : (Quotient.mk'' z : orbitRel.Quotient SL(2, ℤ) ℍ) ≠
        Quotient.mk'' UpperHalfPlane.ρ := fun hq ↦ by
      obtain ⟨σ, hσ⟩ := mem_orbit_iff.mp (Quotient.exact' hq)
      have hj : ModularForm.j (σ • UpperHalfPlane.ρ) = ModularForm.j UpperHalfPlane.ρ :=
        TauCeti.ModularForm.j_smul σ UpperHalfPlane.ρ
      exact hy_ρ (by rw [Set.mem_preimage, Set.mem_singleton_iff,
        jGamma0_ofQuotient_mk, ← hσ, hj])
    have hne_I : (Quotient.mk'' z : orbitRel.Quotient SL(2, ℤ) ℍ) ≠
        Quotient.mk'' UpperHalfPlane.I := fun hq ↦ by
      obtain ⟨σ, hσ⟩ := mem_orbit_iff.mp (Quotient.exact' hq)
      have hj : ModularForm.j (σ • UpperHalfPlane.I) = ModularForm.j UpperHalfPlane.I :=
        TauCeti.ModularForm.j_smul σ UpperHalfPlane.I
      exact hy_I (by rw [Set.mem_preimage, Set.mem_singleton_iff,
        jGamma0_ofQuotient_mk, ← hσ, hj])
    have hcont_gH : ContinuousAt gH z := (g.continuousAt_finitePart hy_inf).comp
      (f := fun w : ℍ ↦ ofQuotient (Quotient.mk'' w))
      (continuous_ofQuotient.comp continuous_quotient_mk').continuousAt
    have hf_val : fCusp z = gH z * jDerivX0 z ^ k := by
      have hcont_h : ContinuousAt h z :=
        hcont_gH.mul ((mdifferentiable_jDerivX0 z).pow k).continuousAt
      change OnePoint.affineChart (RiemannSurface.sphereMap h z) = _
      rw [RiemannSurface.sphereMap_of_continuousAt hcont_h, OnePoint.affineChart_coe]
    rw [hf_val, mul_div_cancel_right₀ _ (pow_ne_zero k (jDerivX0_ne_zero_of_orbit_ne hne_I hne_ρ))]

/-- Canonical $\mathbb{C}$-linear isomorphism between $S_{2k}(\Gamma_0(N))$ and $L(D_{2k})$. -/
noncomputable def cuspFormEquivRiemannRochSpace (N k : ℕ) [NeZero N] :
    CuspForm ((Gamma0 N).map (mapGL ℝ)) (2 * (k : ℤ)) ≃ₗ[ℂ]
      TauCeti.riemannRochSpace (cuspDivisorX0 N k) :=
  LinearEquiv.ofBijective (cuspFormToRiemannRochSpace N k)
    ⟨cuspFormToRiemannRochSpace_injective N k, cuspFormToRiemannRochSpace_surjective N k⟩

/-- Near any point `x : X0 N`, the finite part of `cuspFormEquivRiemannRochSpace N k f`
eventually evaluates at interior points `[z]` to `f z / j'(z) ^ k`. -/
theorem cuspFormEquivRiemannRochSpace_finitePart_eventuallyEq (N k : ℕ) [NeZero N]
    (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) (2 * (k : ℤ))) (x : X0 N) :
    ∀ᶠ y in 𝓝[≠] x, ∀ z : ℍ, y = ofQuotient (Quotient.mk'' z) →
      (cuspFormEquivRiemannRochSpace N k f : MeromorphicFunction (X0 N)).finitePart y =
        f z / (deriv (TauCeti.ModularForm.j ∘ UpperHalfPlane.ofComplex) (z : ℂ)) ^ k := by
  filter_upwards [cuspFormToMeromorphic_finitePart_eventuallyEq N k f x] with y hy z hz
  change (cuspFormToMeromorphic N k f).finitePart y = _
  rw [hy, hz, Quotient.mk''_eq_mk, cuspFormDescendX0_comp, cuspFormRatioH, jDerivX0_def]

end PaperLib.ModularForm
