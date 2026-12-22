module

public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import PaperLib.NumberTheory.ModularForms.HilbertCuspForm
public import PaperLib.NumberTheory.ModularForms.HilbertNewform
public import TauCeti.NumberTheory.ModularForms.Newforms.Newform

import PaperLib.NumberTheory.ModularForms.DimensionTrace.AtkinLehnerLi
import PaperLib.NumberTheory.ModularForms.TraceKuznetsovCore.ShimuraDimensionFormula
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Index
import TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.Prime.Basic
import TauCeti.NumberTheory.ModularForms.HeckeSlash.Prime
import TauCeti.NumberTheory.ModularForms.Newforms.Associated

/-!
# Rational Weight-Two Hilbert Cusp Forms, Level-Two Vanishing, and Hecke Compatibility

This module establishes the $\mathbb{C}$-linear isomorphism between parallel weight-two Hilbert
cusp forms over $\mathbb{Q}$ at integral level $(N) \subseteq \mathcal{O}_{\mathbb{Q}}$ ($N \ge 1$)
and classical weight-two cusp forms $S_2(\Gamma_0(N))$, deduces the vanishing of weight-two
Hilbert cusp forms at level $(2)$ from Shimura's dimension formula, and proves
compatibility of the normalized first Fourier coefficient, good-prime Hecke operators, and oldform
subspaces. All declarations are proved unconditionally under standard Lean axioms.

## Main declarations

- `PaperLib.HilbertModular.finrank_cuspForm_gamma0_two_two`,
  `PaperLib.HilbertModular.subsingleton_cuspForm_gamma0_two_two`
- `PaperLib.HilbertModular.ratWeightTwoCuspFormToClassical`,
  `PaperLib.HilbertModular.classicalToRatWeightTwoCuspForm`,
  `PaperLib.HilbertModular.ratWeightTwoCuspFormEquivClassical`
- `PaperLib.HilbertModular.ratWeightTwoCuspFormToClassical_injective`,
  `PaperLib.HilbertModular.subsingleton_weightTwoCuspForm_rat_two`
- `PaperLib.HilbertModular.fourierCoeffOne_classicalToRatWeightTwoCuspForm`,
  `PaperLib.HilbertModular.heckeOpApply_rat_eq_classical`,
  `PaperLib.HilbertModular.isHeckeEigenformAt_rat_iff`,
  `PaperLib.HilbertModular.ratWeightTwoCuspFormToClassical_mem_cuspFormsOld`

## References

- G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Princeton
  University Press, 1971.
- G. Shimura, "The special values of the zeta functions associated with Hilbert modular forms",
  *Duke Math. J.* **45** (1978), 637–679.
- A. O. L. Atkin and J. Lehner, "Hecke operators on $\Gamma_0(m)$", *Math. Ann.* **185** (1970),
  134–160.
- F. Diamond and J. Shurman, *A First Course in Modular Forms*, Springer, 2005.
-/

public section

open scoped NumberField nonZeroDivisors MatrixGroups ModularForm
open CongruenceSubgroup Matrix Matrix.SpecialLinearGroup UpperHalfPlane

namespace PaperLib.HilbertModular

/-! ### 1. Level-Two Vanishing on $\Gamma_0(2)$ -/

/-- $\dim_{\mathbb{C}} S_2(\Gamma_0(2)) = 0$, via Shimura's dimension formula at $N = 2$,
$k = 1$. -/
theorem finrank_cuspForm_gamma0_two_two :
    Module.finrank ℂ
        (CuspForm ((CongruenceSubgroup.Gamma0 2).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) =
      0 := by
  have hp2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hform := PaperLib.ModularForm.finrank_cuspForm_gamma0_core 2 1 (le_refl 1)
  have hidx : (Gamma0 2).index = 3 := by simpa using Gamma0_prime_index 2 hp2.out
  have hcusp : Nat.card ((Gamma0 2).map _root_.sl2zToPSL2R).CuspOrbit = 2 :=
    TauCeti.card_cuspOrbit_Gamma0_of_prime
  have hell2 : Nat.card {q : MulAction.orbitRel.Quotient ((Gamma0 2).map _root_.sl2zToPSL2R) ℍ //
      TauCeti.cardStabilizerOnOrbit q = 2} = 1 := by
    rw [TauCeti.card_orderTwoElliptic_Gamma0 2, Nat.card_eq_fintype_card]; decide
  have hell3 : Nat.card {q : MulAction.orbitRel.Quotient ((Gamma0 2).map _root_.sl2zToPSL2R) ℍ //
      TauCeti.cardStabilizerOnOrbit q = 3} = 0 := by
    rw [TauCeti.card_orderThreeElliptic_Gamma0 2, Nat.card_eq_fintype_card]; decide
  change ((Module.finrank ℂ
      (CuspForm ((Gamma0 2).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) : ℕ) : ℚ) = _ at hform
  rw [hidx, hcusp, hell2, hell3] at hform; norm_num at hform; exact_mod_cast hform

/-- Every weight-$2$ holomorphic cusp form for $\Gamma_0(2)$ vanishes identically. -/
theorem subsingleton_cuspForm_gamma0_two_two :
    Subsingleton
      (CuspForm ((CongruenceSubgroup.Gamma0 2).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) :=
  Module.finrank_zero_iff.mp finrank_cuspForm_gamma0_two_two

/-! ### 2. Rational Equivalence Between Weight-Two Hilbert and Classical Cusp Forms -/

private lemma rat_realEmbedding_unique (σ : ℚ →+* ℝ) : σ = Rat.castHom ℝ := by ext q; simp

private lemma rat_ringOfIntegers_coe (r : 𝓞 ℚ) :
    ((r : 𝓞 ℚ) : ℚ) = (Rat.ringOfIntegersEquiv r : ℚ) := by
  rw [← Rat.ringOfIntegersEquiv.symm_apply_apply r]; simp [Rat.ringOfIntegersEquiv]

private lemma rat_fractionalIdeal_exists_pos_generator
    (𝔞 : FractionalIdeal (𝓞 ℚ)⁰ ℚ) (h𝔞 : 𝔞 ≠ 0) :
    ∃ q : ℚ, 0 < q ∧ FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ q = 𝔞 := by
  let e := Rat.ringOfIntegersEquiv
  obtain ⟨k, hk⟩ := IsPrincipalIdealRing.principal (𝔞.num.map e.toRingHom)
  have hnum : 𝔞.num = Ideal.span {e.symm k} := by
    have hmap : 𝔞.num = (𝔞.num.map e.toRingHom).map e.symm.toRingHom := by
      rw [Ideal.map_map]; convert (Ideal.map_id 𝔞.num).symm; ext x; simp
    rw [hmap, hk, Ideal.map_span, Set.image_singleton]; rfl
  let d : ℚ := ((𝔞.den : 𝓞 ℚ) : ℚ)
  have hd_ne : d ≠ 0 := by
    change algebraMap (𝓞 ℚ) ℚ (𝔞.den : 𝓞 ℚ) ≠ 0
    rw [NumberField.RingOfIntegers.coe_ne_zero_iff]; exact nonZeroDivisors.coe_ne_zero 𝔞.den
  have hspan : FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ (((e.symm k : 𝓞 ℚ) : ℚ) / d) = 𝔞 := by
    apply mul_left_cancel₀ (a := FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ d)
      ((FractionalIdeal.spanSingleton_eq_zero_iff).not.mpr hd_ne)
    rw [← map_mul, mul_div_cancel₀ _ hd_ne, FractionalIdeal.den_mul_self_eq_num' (𝓞 ℚ)⁰ ℚ 𝔞,
      hnum, FractionalIdeal.coeIdeal_span_singleton]
  have hne : ((e.symm k : 𝓞 ℚ) : ℚ) / d ≠ 0 := fun h0 ↦
    h𝔞 (by rw [h0, map_zero] at hspan; exact hspan.symm)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨-(((e.symm k : 𝓞 ℚ) : ℚ) / d), neg_pos.mpr hlt,
      (FractionalIdeal.spanSingleton_eq_spanSingleton.mpr ⟨-1, by simp⟩).trans hspan⟩
  · exact ⟨_, hgt, hspan⟩

private lemma eq_of_spanSingleton_eq_of_pos {q₁ q₂ : ℚ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (h : FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ q₁ = FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ q₂) :
    q₁ = q₂ := by
  obtain ⟨u, hu⟩ := FractionalIdeal.spanSingleton_eq_spanSingleton.mp h
  have hu' : ((u : 𝓞 ℚ) : ℚ) * q₁ = q₂ := by simpa [Units.smul_def, Algebra.smul_def] using hu
  rw [rat_ringOfIntegers_coe] at hu'
  rcases Int.units_eq_one_or (Units.map Rat.ringOfIntegersEquiv.toMonoidHom u) with h1 | hm1
  · have h1' : Rat.ringOfIntegersEquiv (u : 𝓞 ℚ) = 1 := congrArg Units.val h1
    rw [h1', Int.cast_one, one_mul] at hu'; exact hu'
  · have hm1' : Rat.ringOfIntegersEquiv (u : 𝓞 ℚ) = -1 := congrArg Units.val hm1
    rw [hm1', Int.cast_neg, Int.cast_one, neg_one_mul] at hu'; linarith

private noncomputable def posGen (𝔞 : {I : FractionalIdeal (𝓞 ℚ)⁰ ℚ // I ≠ 0}) : ℚ :=
  Classical.choose (rat_fractionalIdeal_exists_pos_generator 𝔞.val 𝔞.property)

private lemma posGen_pos (𝔞 : {I : FractionalIdeal (𝓞 ℚ)⁰ ℚ // I ≠ 0}) : 0 < posGen 𝔞 :=
  (Classical.choose_spec (rat_fractionalIdeal_exists_pos_generator 𝔞.val 𝔞.property)).1

private lemma spanSingleton_posGen (𝔞 : {I : FractionalIdeal (𝓞 ℚ)⁰ ℚ // I ≠ 0}) :
    FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ (posGen 𝔞) = 𝔞.val :=
  (Classical.choose_spec (rat_fractionalIdeal_exists_pos_generator 𝔞.val 𝔞.property)).2

private lemma posGen_eq_of_spanSingleton {𝔞 : {I : FractionalIdeal (𝓞 ℚ)⁰ ℚ // I ≠ 0}}
    {q : ℚ} (hq : 0 < q) (h : FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ q = 𝔞.val) : posGen 𝔞 = q :=
  eq_of_spanSingleton_eq_of_pos (posGen_pos 𝔞) hq ((spanSingleton_posGen 𝔞).trans h.symm)

private lemma mem_spanSingleton_rat_iff (q x : ℚ) :
    x ∈ FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ q ↔ ∃ k : ℤ, x = (k : ℚ) * q := by
  rw [FractionalIdeal.mem_spanSingleton]
  exact ⟨fun ⟨r, hr⟩ ↦ ⟨Rat.ringOfIntegersEquiv r, by
      rw [← hr, Algebra.smul_def]; change ((r : 𝓞 ℚ) : ℚ) * q = _; rw [rat_ringOfIntegers_coe]⟩,
    fun ⟨k, hk⟩ ↦ ⟨(k : 𝓞 ℚ), by simp [hk, Algebra.smul_def]⟩⟩

private lemma mem_one_rat_iff (x : ℚ) :
    x ∈ (1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ) ↔ ∃ k : ℤ, x = (k : ℚ) := by
  rw [← map_one (FractionalIdeal.spanSingleton (𝓞 ℚ)⁰), mem_spanSingleton_rat_iff]; simp

private noncomputable def posScale (q : ℚ) (hq : 0 < q) (τ : ℍ) : ℍ :=
  UpperHalfPlane.mk ((q : ℂ) * (τ : ℂ)) (by
    rw [Complex.mul_im, Complex.ratCast_re, Complex.ratCast_im, zero_mul, add_zero]
    exact mul_pos (Rat.cast_pos.mpr hq) τ.im_pos)

@[simp]
private lemma coe_posScale (q : ℚ) (hq : 0 < q) (τ : ℍ) :
    (posScale q hq τ : ℂ) = (q : ℂ) * (τ : ℂ) := rfl

private noncomputable def diagPosGL (q : ℚ) (hq : 0 < q) : GL (Fin 2) ℚ :=
  GeneralLinearGroup.mkOfDetNeZero !![q, 0; 0, 1] (by rw [Matrix.det_fin_two]; simp [hq.ne'])

private lemma mapGL_rat_det (γ : SL(2, ℤ)) : Matrix.det (mapGL ℚ γ).val = 1 := by
  rw [mapGL_coe_matrix]; change ((Int.castRingHom ℚ).mapMatrix γ.val).det = 1
  rw [← RingHom.map_det, γ.det_coe, map_one]

private lemma mapGL_rat_entry (γ : SL(2, ℤ)) (i j : Fin 2) : (mapGL ℚ γ).val i j = (γ i j : ℚ) := by
  simp [mapGL_coe_matrix]

private lemma mapGL_real_entry (γ : SL(2, ℤ)) (i j : Fin 2) :
    (mapGL ℝ γ).val i j = (γ i j : ℝ) := by simp [mapGL_coe_matrix]

private lemma map_ratCastHom_gl_det_pos (g : GL (Fin 2) ℚ) (hg : 0 < Matrix.det g.val) :
    0 < (GeneralLinearGroup.map (Rat.castHom ℝ) g).det.val := by
  have : (GeneralLinearGroup.map (Rat.castHom ℝ) g).det.val = ((Matrix.det g.val : ℚ) : ℝ) := by
    simp [Matrix.det_fin_two]
  rw [this]; exact Rat.cast_pos.mpr hg

private lemma slash_two_pos_apply (F : ℍ → ℂ) (g : GL (Fin 2) ℝ) (hg : 0 < g.det.val) (τ : ℍ) :
    (F ∣[(2 : ℤ)] g) τ = F (g • τ) * (g.det.val : ℂ) * (UpperHalfPlane.denom g τ) ^ (-2 : ℤ) := by
  rw [ModularForm.slash_apply]
  have hσ : UpperHalfPlane.σ g = ContinuousAlgEquiv.refl ℝ ℂ := by
    rw [UpperHalfPlane.σ, ite_eq_left_iff]; exact fun h ↦ absurd hg h
  rw [hσ, ContinuousAlgEquiv.refl_apply, abs_of_pos hg]; norm_num

private lemma slash_two_diagPosGL (F : ℍ → ℂ) (q : ℚ) (hq : 0 < q) (τ : ℍ) :
    (F ∣[(2 : ℤ)] GeneralLinearGroup.map (Rat.castHom ℝ) (diagPosGL q hq)) τ =
      (q : ℂ) * F (posScale q hq τ) := by
  have hdet : (GeneralLinearGroup.map (Rat.castHom ℝ) (diagPosGL q hq)).det.val = (q : ℝ) := by
    simp [diagPosGL, Matrix.det_fin_two]
  have hdet_pos : 0 < (GeneralLinearGroup.map (Rat.castHom ℝ) (diagPosGL q hq)).det.val := by
    rw [hdet]; exact Rat.cast_pos.mpr hq
  rw [slash_two_pos_apply _ _ hdet_pos, hdet]
  have hpt : GeneralLinearGroup.map (Rat.castHom ℝ) (diagPosGL q hq) • τ = posScale q hq τ := by
    ext; rw [UpperHalfPlane.coe_smul_of_det_pos hdet_pos, coe_posScale]
    simp [UpperHalfPlane.num, UpperHalfPlane.denom, diagPosGL]
  rw [show UpperHalfPlane.denom (GeneralLinearGroup.map (Rat.castHom ℝ) (diagPosGL q hq)) τ = 1 by
    simp [UpperHalfPlane.denom, diagPosGL], hpt, _root_.one_zpow, mul_one, mul_comm]; simp

private lemma slash_two_scalar (F : ℍ → ℂ) (r : ℝ) (hr : 0 < r) :
    F ∣[(2 : ℤ)] GeneralLinearGroup.mkOfDetNeZero !![r, 0; 0, r]
      (by rw [Matrix.det_fin_two]; simp [hr.ne']) = F := by
  let S : GL (Fin 2) ℝ := GeneralLinearGroup.mkOfDetNeZero !![r, 0; 0, r]
    (by rw [Matrix.det_fin_two]; simp [hr.ne'])
  have hdet : S.det.val = r * r := by simp [S, Matrix.det_fin_two]
  have hdet_pos : 0 < S.det.val := by rw [hdet]; exact mul_pos hr hr
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  ext τ; rw [slash_two_pos_apply _ _ hdet_pos, hdet]
  have hpt : S • τ = τ := by
    ext; rw [UpperHalfPlane.coe_smul_of_det_pos hdet_pos]
    simp [UpperHalfPlane.num, UpperHalfPlane.denom, S, hrc]
  rw [show UpperHalfPlane.denom S τ = (r : ℂ) by simp [UpperHalfPlane.denom, S], hpt]
  simp only [Complex.ofReal_mul, _root_.zpow_neg, zpow_two]; field_simp [hrc]

private lemma hilbertSlash_eq_classical_slash (F : ℍ → ℂ) (g : GL (Fin 2) ℚ)
    (hg : ∀ σ : ℚ →+* ℝ, 0 < σ (Matrix.det g.val)) (z : (ℚ →+* ℝ) → ℍ) :
    _root_.HilbertModular.hilbertWeightTwoSlash g hg (fun w ↦ F (w (Rat.castHom ℝ))) z =
      (F ∣[(2 : ℤ)] GeneralLinearGroup.map (Rat.castHom ℝ) g) (z (Rat.castHom ℝ)) := by
  have hdetR : (GeneralLinearGroup.map (Rat.castHom ℝ) g).det.val =
      ((Matrix.det g.val : ℚ) : ℝ) := by
    simp [Matrix.det_fin_two]
  have hdet_pos : 0 < (GeneralLinearGroup.map (Rat.castHom ℝ) g).det.val := by
    rw [hdetR]; exact Rat.cast_pos.mpr (by simpa using hg (Rat.castHom ℝ))
  rw [_root_.HilbertModular.hilbertWeightTwoSlash_apply, slash_two_pos_apply _ _ hdet_pos, hdetR]
  have : Unique (ℚ →+* ℝ) := ⟨⟨Rat.castHom ℝ⟩, rat_realEmbedding_unique⟩
  rw [Fintype.prod_unique, rat_realEmbedding_unique default]
  simp only [UpperHalfPlane.denom, _root_.zpow_neg, zpow_two, inv_pow, GeneralLinearGroup.map_apply,
    Rat.coe_castHom, Complex.ofReal_ratCast]; ring

private lemma ratLevel_slash_invariant (N : ℕ)
    (f : _root_.HilbertModular.WeightTwoCuspForm ℚ (Ideal.span {(N : 𝓞 ℚ)}))
    (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 N) :
    (fun τ : ℍ ↦ f.toFun ⟨1, one_ne_zero⟩ (fun _ ↦ τ)) ∣[(2 : ℤ)] mapGL ℝ γ =
      fun τ : ℍ ↦ f.toFun ⟨1, one_ne_zero⟩ (fun _ ↦ τ) := by
  have hγpos : ∀ σ : ℚ →+* ℝ, 0 < σ (Matrix.det (mapGL ℚ γ).val) := fun _ ↦ by
    rw [mapGL_rat_det, map_one]; exact zero_lt_one
  have hmem1 : ∀ z : ℤ, (z : ℚ) ∈ (1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ) := fun z ↦
    (mem_one_rat_iff _).mpr ⟨z, rfl⟩
  have h10 : (mapGL ℚ γ).val 1 0 ∈
      ((Ideal.span {(N : 𝓞 ℚ)} : Ideal (𝓞 ℚ)) : FractionalIdeal (𝓞 ℚ)⁰ ℚ) *
        (1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ)⁻¹ * 1 := by
    rw [inv_one, mul_one, mul_one, FractionalIdeal.coeIdeal_span_singleton,
      mem_spanSingleton_rat_iff]
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hγ)
    exact ⟨k, by rw [mapGL_rat_entry, hk]; push_cast; ring⟩
  have hmap : GeneralLinearGroup.map (Rat.castHom ℝ) (mapGL ℚ γ) = mapGL ℝ γ := by
    ext i j; simp [mapGL_coe_matrix]
  have hfun : f.toFun ⟨1, one_ne_zero⟩ =
      fun w ↦ f.toFun ⟨1, one_ne_zero⟩ (fun _ ↦ w (Rat.castHom ℝ)) := by
    funext w; congr 1; funext σ; rw [rat_realEmbedding_unique σ]
  ext τ
  have hinv := f.slash_invariant' ⟨1, one_ne_zero⟩ ⟨1, one_ne_zero⟩ ⟨1, one_ne_zero⟩
    (mapGL ℚ γ) hγpos (by rw [inv_one, mapGL_rat_entry]; exact hmem1 _)
    (by rw [mul_one, inv_one, mapGL_rat_entry]; exact hmem1 _) h10
    (by rw [inv_one, mul_one, mul_one, mapGL_rat_entry]; exact hmem1 _)
    (by rw [mapGL_rat_det, map_one, inv_one, mul_one, mul_one, mul_one]) (fun _ ↦ τ)
  rw [hfun] at hinv
  rw [← hmap, ← hilbertSlash_eq_classical_slash _ (mapGL ℚ γ) hγpos (fun _ ↦ τ), ← hinv, ← hfun]

/-- Projection of a weight-two Hilbert cusp form over $\mathbb{Q}$ of level $(N)$ to a classical
weight-two cusp form in $S_2(\Gamma_0(N))$, obtained by evaluating at the unit fractional ideal
$(1)$. -/
noncomputable def ratWeightTwoCuspFormToClassical (N : ℕ) :
    _root_.HilbertModular.WeightTwoCuspForm ℚ (Ideal.span {(N : 𝓞 ℚ)}) →ₗ[ℂ]
      CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2 where
  toFun f :=
    { toFun := fun τ ↦ f.toFun ⟨1, one_ne_zero⟩ (fun _ ↦ τ)
      slash_action_eq' := fun g hg ↦ by
        rcases Subgroup.mem_map.mp hg with ⟨γ, hγ, rfl⟩; exact ratLevel_slash_invariant N f γ hγ
      holo' := by
        rw [UpperHalfPlane.mdifferentiable_iff]
        let constMap : ℂ →L[ℂ] ((ℚ →+* ℝ) → ℂ) :=
          ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℂ ℂ
        exact (f.holomorphic' ⟨1, one_ne_zero⟩).comp constMap.differentiable.differentiableOn
          (fun z hz ↦ _root_.HilbertModular.mem_upperHalfProd_iff.mpr fun _ ↦ by
            simpa [constMap] using Set.mem_ofPred_eq.mp hz)
      zero_at_cusps' := by
        intro c hc
        obtain ⟨γ, rfl⟩ := isCusp_SL2Z_iff'.mp
          (hc.mono (by rintro _ ⟨γ, _, rfl⟩; exact ⟨γ, rfl⟩))
        rw [OnePoint.isZeroAt_iff (rfl : mapGL ℝ γ • (OnePoint.infty : OnePoint ℝ) = _),
          UpperHalfPlane.isZeroAtImInfty_iff]
        intro ε hε
        have hγpos : ∀ σ : ℚ →+* ℝ, 0 < σ (Matrix.det (mapGL ℚ γ).val) := fun _ ↦ by
          rw [mapGL_rat_det, map_one]; exact zero_lt_one
        have hmap : GeneralLinearGroup.map (Rat.castHom ℝ) (mapGL ℚ γ) = mapGL ℝ γ := by
          ext i j; simp [mapGL_coe_matrix]
        have hfun : f.toFun ⟨1, one_ne_zero⟩ =
            fun w ↦ f.toFun ⟨1, one_ne_zero⟩ (fun _ ↦ w (Rat.castHom ℝ)) := by
          funext w; congr 1; funext σ; rw [rat_realEmbedding_unique σ]
        obtain ⟨A, hA⟩ := f.cuspidal' ⟨1, one_ne_zero⟩ (mapGL ℚ γ) hγpos ε hε
        exact ⟨A, fun z hz ↦ by
          have h1 := hA (fun _ ↦ z) (fun _ ↦ hz)
          rw [hfun,
            hilbertSlash_eq_classical_slash (fun τ ↦ f.toFun ⟨1, one_ne_zero⟩ (fun _ ↦ τ))
              (mapGL ℚ γ) hγpos (fun _ ↦ z), hmap] at h1
          exact h1⟩ }
  map_add' _ _ := by ext τ; rfl
  map_smul' _ _ := by ext τ; rfl

/-- Evaluation formula for `PaperLib.HilbertModular.ratWeightTwoCuspFormToClassical`. -/
@[simp]
theorem ratWeightTwoCuspFormToClassical_apply (N : ℕ)
    (f : _root_.HilbertModular.WeightTwoCuspForm ℚ (Ideal.span {(N : 𝓞 ℚ)})) (τ : ℍ) :
    ratWeightTwoCuspFormToClassical N f τ = f.toFun ⟨1, one_ne_zero⟩ (fun _ ↦ τ) := by
  rw [ratWeightTwoCuspFormToClassical]; rfl

private lemma ratWeightTwoCuspForm_toFun_eq (N : ℕ)
    (f : _root_.HilbertModular.WeightTwoCuspForm ℚ (Ideal.span {(N : 𝓞 ℚ)}))
    (𝔞 : {I : FractionalIdeal (𝓞 ℚ)⁰ ℚ // I ≠ 0}) (z : (ℚ →+* ℝ) → ℍ) :
    f.toFun 𝔞 z = ((posGen 𝔞 : ℚ) : ℂ) *
      f.toFun ⟨1, one_ne_zero⟩
        (fun _ ↦ posScale (posGen 𝔞) (posGen_pos 𝔞) (z (Rat.castHom ℝ))) := by
  let q := posGen 𝔞; have hq := posGen_pos 𝔞
  let g : GL (Fin 2) ℚ := GeneralLinearGroup.mkOfDetNeZero !![1, 0; 0, q⁻¹]
    (by rw [Matrix.det_fin_two]; simp [q, hq.ne'])
  have hg_det : Matrix.det g.val = q⁻¹ := by rw [Matrix.det_fin_two]; simp [g]
  have hg_pos : ∀ σ : ℚ →+* ℝ, 0 < σ (Matrix.det g.val) := fun σ ↦ by
    rw [rat_realEmbedding_unique σ, hg_det, map_inv₀]; simpa using inv_pos.mpr hq
  have ha_inv : (𝔞.val)⁻¹ = FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ q⁻¹ := by
    rw [← spanSingleton_posGen 𝔞, map_inv₀]
  have hinv := f.slash_invariant' ⟨1, one_ne_zero⟩ 𝔞 ⟨1, one_ne_zero⟩ g hg_pos
    (by change (1 : ℚ) ∈ _; rw [inv_one]; exact FractionalIdeal.one_mem_one _)
    (FractionalIdeal.zero_mem _) (FractionalIdeal.zero_mem _)
    (by change q⁻¹ ∈ _; rw [inv_one, one_mul, one_mul, ha_inv]
        exact FractionalIdeal.mem_spanSingleton_self (𝓞 ℚ)⁰ q⁻¹)
    (by rw [inv_one, one_mul, one_mul, one_mul, hg_det, ha_inv]) z
  have hfun : f.toFun ⟨1, one_ne_zero⟩ =
      fun w ↦ f.toFun ⟨1, one_ne_zero⟩ (fun _ ↦ w (Rat.castHom ℝ)) := by
    funext w; congr 1; funext σ; rw [rat_realEmbedding_unique σ]
  rw [hfun] at hinv
  rw [hinv,
    hilbertSlash_eq_classical_slash (fun τ ↦ f.toFun ⟨1, one_ne_zero⟩ (fun _ ↦ τ)) g hg_pos z,
    slash_two_pos_apply _ _ (map_ratCastHom_gl_det_pos g (hg_det ▸ inv_pos.mpr hq))]
  have hpt : GeneralLinearGroup.map (Rat.castHom ℝ) g • z (Rat.castHom ℝ) =
      posScale q hq (z (Rat.castHom ℝ)) := by
    ext
    rw [UpperHalfPlane.coe_smul_of_det_pos (map_ratCastHom_gl_det_pos g (hg_det ▸ inv_pos.mpr hq)),
      coe_posScale]; simp [UpperHalfPlane.num, UpperHalfPlane.denom, g, div_inv_eq_mul, mul_comm]
  rw [show (GeneralLinearGroup.map (Rat.castHom ℝ) g).det.val = (q : ℝ)⁻¹ by
      simp [g, Matrix.det_fin_two],
    show UpperHalfPlane.denom (GeneralLinearGroup.map (Rat.castHom ℝ) g) (z (Rat.castHom ℝ)) =
      (q : ℂ)⁻¹ by simp [UpperHalfPlane.denom, g], hpt]
  have hqc : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  simp only [Complex.ofReal_inv, Complex.ofReal_ratCast, _root_.zpow_neg, zpow_two]
  field_simp [hqc]; ring

/-- The classical projection `PaperLib.HilbertModular.ratWeightTwoCuspFormToClassical` is injective
for every nonzero level $N \ge 1$. -/
theorem ratWeightTwoCuspFormToClassical_injective (N : ℕ) :
    Function.Injective (ratWeightTwoCuspFormToClassical N) := by
  intro f₁ f₂ h; ext 𝔞 z
  rw [ratWeightTwoCuspForm_toFun_eq N f₁, ratWeightTwoCuspForm_toFun_eq N f₂]
  have h1 := congrFun (congrArg DFunLike.coe h)
    (posScale (posGen 𝔞) (posGen_pos 𝔞) (z (Rat.castHom ℝ)))
  rw [ratWeightTwoCuspFormToClassical_apply, ratWeightTwoCuspFormToClassical_apply] at h1; rw [h1]

/-- Every weight-two Hilbert cusp form over $\mathbb{Q}$ of level $(2)$ vanishes identically. -/
theorem subsingleton_weightTwoCuspForm_rat_two :
    Subsingleton (_root_.HilbertModular.WeightTwoCuspForm ℚ (Ideal.span {(2 : 𝓞 ℚ)})) :=
  have := subsingleton_cuspForm_gamma0_two_two
  (ratWeightTwoCuspFormToClassical_injective 2).subsingleton

private lemma exists_sl2z_mul_upperTri_eq (g : GL (Fin 2) ℚ) (hdet : 0 < Matrix.det g.val) :
    ∃ (γ : SL(2, ℤ)) (a b d : ℚ), 0 < a ∧ 0 < d ∧ g.val = (mapGL ℚ γ).val * !![a, b; 0, d] := by
  let s : ℚ := (g.val 0 0).den * (g.val 1 0).den
  have hs_pos : 0 < s :=
      mul_pos (Nat.cast_pos.mpr (g.val 0 0).pos) (Nat.cast_pos.mpr (g.val 1 0).pos)
  let m : ℤ := (g.val 0 0).num * ((g.val 1 0).den : ℤ)
  let n : ℤ := (g.val 1 0).num * ((g.val 0 0).den : ℤ)
  have hm : (m : ℚ) = s * g.val 0 0 := by
    dsimp [m, s]; push_cast
    rw [mul_assoc, mul_comm ((g.val 1 0).den : ℚ), ← mul_assoc, mul_comm ((g.val 0 0).den : ℚ),
      Rat.mul_den_eq_num]
  have hn : (n : ℚ) = s * g.val 1 0 := by
    dsimp [n, s]; push_cast; rw [mul_assoc, mul_comm
        ((g.val 1 0).den : ℚ), Rat.mul_den_eq_num]; ring
  have hg₀_pos : 0 < Int.gcd m n := by
    by_contra h0
    have ⟨hm0, hn0⟩ := Int.gcd_eq_zero_iff.mp (Nat.eq_zero_of_not_pos h0)
    have h00 : g.val 0 0 = 0 :=
      (mul_eq_zero.mp (by rw [← hm, hm0, Int.cast_zero])).resolve_left hs_pos.ne'
    have h10 : g.val 1 0 = 0 :=
      (mul_eq_zero.mp (by rw [← hn, hn0, Int.cast_zero])).resolve_left hs_pos.ne'
    rw [Matrix.det_fin_two, h00, h10] at hdet; norm_num at hdet
  obtain ⟨u, hu⟩ := Int.gcd_dvd_left m n
  obtain ⟨v, hv⟩ := Int.gcd_dvd_right m n
  have hdet_uv : u * Int.gcdA m n + v * Int.gcdB m n = 1 := by
    apply mul_left_cancel₀ (Int.natCast_ne_zero.mpr hg₀_pos.ne')
    calc ((Int.gcd m n : ℕ) : ℤ) * (u * Int.gcdA m n + v * Int.gcdB m n)
          = ((Int.gcd m n : ℕ) : ℤ) * u * Int.gcdA m n +
              ((Int.gcd m n : ℕ) : ℤ) * v * Int.gcdB m n := by ring
      _ = m * Int.gcdA m n + n * Int.gcdB m n := by rw [← hu, ← hv]
      _ = ((Int.gcd m n : ℕ) : ℤ) * 1 := by rw [← Int.gcd_eq_gcd_ab m n, mul_one]
  let γ : SL(2, ℤ) := ⟨!![u, -Int.gcdB m n; v, Int.gcdA m n],
    by rw [Matrix.det_fin_two]; simp; linarith⟩
  let γInv : Matrix (Fin 2) (Fin 2) ℚ :=
    !![(Int.gcdA m n : ℚ), (Int.gcdB m n : ℚ); -(v : ℚ), (u : ℚ)]
  let U : Matrix (Fin 2) (Fin 2) ℚ := γInv * g.val
  have hcancel : (mapGL ℚ γ).val * γInv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      rw [Matrix.mul_apply, Fin.sum_univ_two, mapGL_rat_entry, mapGL_rat_entry]
    · simp only [γ, γInv, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.one_apply_eq, Fin.zero_eta,
        Int.cast_neg, neg_mul, mul_neg, neg_neg]
      exact_mod_cast (show u * Int.gcdA m n + Int.gcdB m n * v = 1 by linarith)
    · simp [γ, γInv]; ring
    · simp [γ, γInv]; ring
    · simp only [γ, γInv, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.one_apply_eq, Fin.mk_one]
      exact_mod_cast (show v * Int.gcdB m n + Int.gcdA m n * u = 1 by linarith)
  have hU00 : U 0 0 = (Int.gcd m n : ℚ) / s := by
    apply mul_left_cancel₀ hs_pos.ne'
    rw [show s * U 0 0 =
        (Int.gcdA m n : ℚ) * (s * g.val 0 0) + (Int.gcdB m n : ℚ) * (s * g.val 1 0) by
      simp [U, γInv, Matrix.vecMul, dotProduct, Fin.sum_univ_two]; ring, ← hm, ← hn,
      mul_div_cancel₀ _ hs_pos.ne']
    exact_mod_cast (show Int.gcdA m n * m + Int.gcdB m n * n = (Int.gcd m n : ℤ) by
      linarith [Int.gcd_eq_gcd_ab m n])
  have hU10 : U 1 0 = 0 := by
    apply mul_left_cancel₀ hs_pos.ne'
    rw [show s * U 1 0 = -(v : ℚ) * (s * g.val 0 0) + (u : ℚ) * (s * g.val 1 0) by
      simp [U, γInv, Matrix.vecMul, dotProduct, Fin.sum_univ_two]; ring, ← hm, ← hn, mul_zero]
    have hz : -(v : ℤ) * m + u * n = 0 := by
      calc -(v : ℤ) * m + u * n
            = -(v : ℤ) * (((Int.gcd m n : ℕ) : ℤ) * u) +
                u * (((Int.gcd m n : ℕ) : ℤ) * v) := by nth_rw 1 [hu]; nth_rw 2 [hv]
        _ = 0 := by ring
    exact_mod_cast hz
  have hU_det : Matrix.det U = Matrix.det g.val := by
    rw [show U = γInv * g.val from rfl, Matrix.det_mul,
      show Matrix.det γInv = 1 by
        rw [Matrix.det_fin_two]
        simp only [γInv, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_neg, sub_neg_eq_add]
        exact_mod_cast (show Int.gcdA m n * u + Int.gcdB m n * v = 1 by linarith), one_mul]
  have ha_pos : 0 < U 0 0 := by rw [hU00]; exact div_pos (Nat.cast_pos.mpr hg₀_pos) hs_pos
  have hd_pos : 0 < U 1 1 := pos_of_mul_pos_right
    (by rw [Matrix.det_fin_two, hU10, mul_zero, sub_zero] at hU_det; linarith) ha_pos.le
  refine ⟨γ, U 0 0, U 0 1, U 1 1, ha_pos, hd_pos, ?_⟩
  rw [show !![U 0 0, U 0 1; 0, U 1 1] = U by ext i j; fin_cases i <;> fin_cases j <;> simp [hU10],
    show U = γInv * g.val from rfl, ← Matrix.mul_assoc, hcancel, Matrix.one_mul]

private lemma classicalToRat_slash_invariant (N : ℕ)
    (F : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
    (𝔞 𝔞' 𝔠 : {I : FractionalIdeal (𝓞 ℚ)⁰ ℚ // I ≠ 0}) (g : GL (Fin 2) ℚ)
    (hg : ∀ σ : ℚ →+* ℝ, 0 < σ (Matrix.det g.val))
    (h00 : g.val 0 0 ∈ (𝔠.val)⁻¹) (h01 : g.val 0 1 ∈ (𝔠.val * 𝔞'.val)⁻¹)
    (h10 : g.val 1 0 ∈ ((Ideal.span {(N : 𝓞 ℚ)} : Ideal (𝓞 ℚ)) : FractionalIdeal (𝓞 ℚ)⁰ ℚ) *
      (𝔠.val)⁻¹ * 𝔞.val)
    (h11 : g.val 1 1 ∈ (𝔠.val)⁻¹ * 𝔞.val * (𝔞'.val)⁻¹)
    (hdet : FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ (Matrix.det g.val) =
      (𝔠.val)⁻¹ * (𝔠.val)⁻¹ * 𝔞.val * (𝔞'.val)⁻¹)
    (z : (ℚ →+* ℝ) → ℍ) :
    ((posGen 𝔞' : ℚ) : ℂ) * F (posScale (posGen 𝔞') (posGen_pos 𝔞') (z (Rat.castHom ℝ))) =
      _root_.HilbertModular.hilbertWeightTwoSlash g hg
        (fun w ↦ ((posGen 𝔞 : ℚ) : ℂ) *
          F (posScale (posGen 𝔞) (posGen_pos 𝔞) (w (Rat.castHom ℝ)))) z := by
  let q := posGen 𝔞; let q' := posGen 𝔞'; let r := posGen 𝔠
  have hq := posGen_pos 𝔞; have hq' := posGen_pos 𝔞'; have hr := posGen_pos 𝔠
  have hdet_eq : Matrix.det g.val = r⁻¹ * r⁻¹ * q * q'⁻¹ :=
    eq_of_spanSingleton_eq_of_pos (by simpa using hg (Rat.castHom ℝ)) (by positivity) (by
      rw [hdet, ← spanSingleton_posGen 𝔞, ← spanSingleton_posGen 𝔞', ← spanSingleton_posGen 𝔠]
      simp [q, q', r])
  obtain ⟨a, ha⟩ : ∃ a : ℤ, r * g.val 0 0 = a := by
    rw [← spanSingleton_posGen 𝔠, ← map_inv₀, mem_spanSingleton_rat_iff] at h00
    obtain ⟨a, ha⟩ := h00; exact ⟨a, by rw [ha]; dsimp [r]; field_simp [hr.ne']⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, r * q' * g.val 0 1 = b := by
    rw [← spanSingleton_posGen 𝔠, ← spanSingleton_posGen 𝔞', ← map_mul, ← map_inv₀,
      mem_spanSingleton_rat_iff] at h01
    obtain ⟨b, hb⟩ := h01; exact ⟨b, by rw [hb]; dsimp [q', r]; field_simp [hr.ne', hq'.ne']⟩
  obtain ⟨c, hc⟩ : ∃ c : ℤ, r * q⁻¹ * g.val 1 0 = (N : ℚ) * c := by
    rw [FractionalIdeal.coeIdeal_span_singleton, ← spanSingleton_posGen 𝔠,
      ← spanSingleton_posGen 𝔞, ← map_inv₀, ← map_mul, ← map_mul, mem_spanSingleton_rat_iff] at h10
    obtain ⟨c, hc⟩ := h10
    exact ⟨c, by rw [hc]; dsimp [q, r]; simp only [map_natCast]; field_simp [hr.ne', hq.ne']⟩
  obtain ⟨d, hd⟩ : ∃ d : ℤ, r * q⁻¹ * q' * g.val 1 1 = d := by
    rw [← spanSingleton_posGen 𝔠, ← spanSingleton_posGen 𝔞, ← spanSingleton_posGen 𝔞',
      ← map_inv₀, ← map_inv₀, ← map_mul, ← map_mul, mem_spanSingleton_rat_iff] at h11
    obtain ⟨d, hd⟩ := h11
    exact ⟨d, by rw [hd]; dsimp [q, q', r]; field_simp [hr.ne', hq.ne', hq'.ne']⟩
  have hdet_int : a * d - b * ((N : ℤ) * c) = 1 := by
    have hdg : g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 = r⁻¹ * r⁻¹ * q * q'⁻¹ := by
      rw [← Matrix.det_fin_two, hdet_eq]
    have hq_eq : ((a * d - b * ((N : ℤ) * c) : ℤ) : ℚ) = 1 := by
      push_cast; rw [← ha, ← hb, ← hc, ← hd]
      calc r * g.val 0 0 * (r * q⁻¹ * q' * g.val 1 1) - r * q' * g.val 0 1 * (r * q⁻¹ * g.val 1 0)
            = r ^ 2 * q⁻¹ * q' * (g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0) := by ring
        _ = 1 := by rw [hdg]; field_simp [hr.ne', hq.ne', hq'.ne']; exact div_self (by positivity)
    exact_mod_cast hq_eq
  let γ : SL(2, ℤ) := ⟨!![a, b; (N : ℤ) * c, d], by rw [Matrix.det_fin_two]; simpa using hdet_int⟩
  have hγ_mem : γ ∈ Gamma0 N := by rw [Gamma0_mem]; change (((N : ℤ) * c : ℤ) : ZMod N) = 0; simp
  let s : ℝ := (r : ℝ)⁻¹ * (q : ℝ) * (q' : ℝ)⁻¹
  have hs : 0 < s := by positivity
  let S : GL (Fin 2) ℝ := GeneralLinearGroup.mkOfDetNeZero !![s, 0; 0, s]
    (by rw [Matrix.det_fin_two]; simp [hs.ne'])
  have hmat : GeneralLinearGroup.map (Rat.castHom ℝ) (diagPosGL q hq) *
      GeneralLinearGroup.map (Rat.castHom ℝ) g =
      S * mapGL ℝ γ * GeneralLinearGroup.map (Rat.castHom ℝ) (diagPosGL q' hq') := by
    have haR : (γ 0 0 : ℝ) = (r : ℝ) * (g.val 0 0 : ℝ) := by
      change (a : ℝ) = _; exact_mod_cast ha.symm
    have hbR : (γ 0 1 : ℝ) = (r : ℝ) * (q' : ℝ) * (g.val 0 1 : ℝ) := by
      change (b : ℝ) = _; exact_mod_cast hb.symm
    have hcR : (γ 1 0 : ℝ) = (r : ℝ) * (q : ℝ)⁻¹ * (g.val 1 0 : ℝ) := by
      change (((N : ℤ) * c : ℤ) : ℝ) = _; exact_mod_cast hc.symm
    have hdR : (γ 1 1 : ℝ) = (r : ℝ) * (q : ℝ)⁻¹ * (q' : ℝ) * (g.val 1 1 : ℝ) := by
      change (d : ℝ) = _; exact_mod_cast hd.symm
    have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
    have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    have hq'R : (q' : ℝ) ≠ 0 := by exact_mod_cast hq'.ne'
    ext i j; fin_cases i <;> fin_cases j
    · suffices (q : ℝ) * (g.val 0 0 : ℝ) = s * (γ 0 0 : ℝ) * (q' : ℝ) by
        simpa [diagPosGL, S, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      rw [haR]; dsimp [s]; field_simp [hrR, hqR, hq'R]
    · suffices (q : ℝ) * (g.val 0 1 : ℝ) = s * (γ 0 1 : ℝ) by
        simpa [diagPosGL, S, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      rw [hbR]; dsimp [s]; field_simp [hrR, hqR, hq'R]
    · suffices (g.val 1 0 : ℝ) = s * (γ 1 0 : ℝ) * (q' : ℝ) by
        simpa [diagPosGL, S, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      rw [hcR]; dsimp [s]; field_simp [hrR, hqR, hq'R]
    · suffices (g.val 1 1 : ℝ) = s * (γ 1 1 : ℝ) by
        simpa [diagPosGL, S, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      rw [hdR]; dsimp [s]; field_simp [hrR, hqR, hq'R]
  have hfun : (fun w : (ℚ →+* ℝ) → ℍ ↦ ((posGen 𝔞 : ℚ) : ℂ) *
      F (posScale (posGen 𝔞) (posGen_pos 𝔞) (w (Rat.castHom ℝ)))) =
      fun w ↦ ((F : ℍ → ℂ) ∣[(2 : ℤ)] GeneralLinearGroup.map (Rat.castHom ℝ) (diagPosGL q hq))
        (w (Rat.castHom ℝ)) := funext fun w ↦ (slash_two_diagPosGL F q hq _).symm
  rw [hfun, hilbertSlash_eq_classical_slash, ← SlashAction.slash_mul, hmat,
    SlashAction.slash_mul, SlashAction.slash_mul, slash_two_scalar (F : ℍ → ℂ) s hs,
    SlashInvariantFormClass.slash_action_eq F (mapGL ℝ γ) (Subgroup.mem_map.mpr ⟨γ, hγ_mem, rfl⟩),
    slash_two_diagPosGL]

private lemma classicalToRat_cuspidal (N : ℕ) [NeZero N]
    (F : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
    (𝔞 : {I : FractionalIdeal (𝓞 ℚ)⁰ ℚ // I ≠ 0}) (g : GL (Fin 2) ℚ)
    (hg : ∀ σ : ℚ →+* ℝ, 0 < σ (Matrix.det g.val)) (ε : ℝ) (hε : 0 < ε) :
    ∃ A : ℝ, ∀ z : (ℚ →+* ℝ) → ℍ, (∀ σ : ℚ →+* ℝ, A ≤ (z σ).im) →
      ‖_root_.HilbertModular.hilbertWeightTwoSlash g hg
        (fun w ↦ ((posGen 𝔞 : ℚ) : ℂ) *
          F (posScale (posGen 𝔞) (posGen_pos 𝔞) (w (Rat.castHom ℝ)))) z‖ ≤ ε := by
  let q := posGen 𝔞; have hq := posGen_pos 𝔞
  let g' : GL (Fin 2) ℚ := diagPosGL q hq * g
  have hg'_det : 0 < Matrix.det g'.val := by
    change 0 < Matrix.det ((diagPosGL q hq).val * g.val)
    rw [Matrix.det_mul,
      show Matrix.det (diagPosGL q hq).val = q by rw [Matrix.det_fin_two]; simp [diagPosGL]]
    exact mul_pos hq (by simpa using hg (Rat.castHom ℝ))
  obtain ⟨γ, a, b, d, ha, hd, hg'_eq⟩ := exists_sl2z_mul_upperTri_eq g' hg'_det
  let U : GL (Fin 2) ℝ := GeneralLinearGroup.mkOfDetNeZero !![(a : ℝ), (b : ℝ); 0, (d : ℝ)]
    (by rw [Matrix.det_fin_two]; simp [ha.ne', hd.ne'])
  have hmat : GeneralLinearGroup.map (Rat.castHom ℝ) (diagPosGL q hq) *
      GeneralLinearGroup.map (Rat.castHom ℝ) g = mapGL ℝ γ * U := by
    ext i j
    have hijR : ((g'.val i j : ℚ) : ℝ) = (((mapGL ℚ γ).val * !![a, b; 0, d]) i j : ℝ) :=
      congrArg Rat.cast (congrFun (congrFun hg'_eq i) j)
    fin_cases i <;> fin_cases j <;>
      simpa [g', U, Matrix.mul_apply, Fin.sum_univ_two, mapGL_rat_entry,
        mapGL_real_entry] using hijR
  have hzero := F.zero_at_cusps'
    ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mpr (isCusp_SL2Z_iff'.mpr ⟨γ, rfl⟩))
  rw [OnePoint.isZeroAt_iff (rfl : mapGL ℝ γ • (OnePoint.infty : OnePoint ℝ) = _),
    UpperHalfPlane.isZeroAtImInfty_iff] at hzero
  let C : ℝ := (a : ℝ) / (d : ℝ)
  have hC_pos : 0 < C := div_pos (Rat.cast_pos.mpr ha) (Rat.cast_pos.mpr hd)
  obtain ⟨B, hB⟩ := hzero (ε / C) (div_pos hε hC_pos)
  refine ⟨B / C, fun z hz ↦ ?_⟩
  let τ := z (Rat.castHom ℝ)
  have hdetU : U.det.val = (a : ℝ) * (d : ℝ) := by simp [U, Matrix.det_fin_two]
  have hdetU_pos : 0 < U.det.val := hdetU ▸ mul_pos (Rat.cast_pos.mpr ha) (Rat.cast_pos.mpr hd)
  have hUim : (U • τ).im = C * τ.im := by
    have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    have hval : ((U • τ : ℍ) : ℂ) = ((a : ℂ) * (τ : ℂ) + (b : ℂ)) / (d : ℂ) := by
      simpa [UpperHalfPlane.num, UpperHalfPlane.denom, U] using
        UpperHalfPlane.coe_smul_of_det_pos hdetU_pos (z := τ)
    rw [show (U • τ).im = ((U • τ : ℍ) : ℂ).im from rfl, hval]
    simp [Complex.add_im, Complex.mul_im, C, div_eq_mul_inv]; field_simp [hdR]
  have hw_im : B ≤ (U • τ).im := by
    rw [hUim]; calc B = C * (B / C) := (mul_div_cancel₀ B hC_pos.ne').symm
      _ ≤ C * τ.im := mul_le_mul_of_nonneg_left (hz (Rat.castHom ℝ)) hC_pos.le
  have hfun : (fun w : (ℚ →+* ℝ) → ℍ ↦ ((posGen 𝔞 : ℚ) : ℂ) *
      F (posScale (posGen 𝔞) (posGen_pos 𝔞) (w (Rat.castHom ℝ)))) =
      fun w ↦ ((F : ℍ → ℂ) ∣[(2 : ℤ)] GeneralLinearGroup.map (Rat.castHom ℝ) (diagPosGL q hq))
        (w (Rat.castHom ℝ)) := funext fun w ↦ (slash_two_diagPosGL F q hq _).symm
  rw [hfun, hilbertSlash_eq_classical_slash, ← SlashAction.slash_mul, hmat, SlashAction.slash_mul,
    slash_two_pos_apply _ _ hdetU_pos, hdetU,
    show UpperHalfPlane.denom U τ = (d : ℂ) by simp [UpperHalfPlane.denom, U]]
  have hCeq : (((a : ℝ) * (d : ℝ) : ℝ) : ℂ) * ((d : ℂ) ^ (-2 : ℤ)) = (C : ℂ) := by
    have hdc : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    simp only [Complex.ofReal_mul, _root_.zpow_neg, zpow_two, C, Complex.ofReal_div]
    push_cast; field_simp [hdc]
  rw [mul_assoc, hCeq, norm_mul, Complex.norm_of_nonneg hC_pos.le, mul_comm]
  calc C * ‖(⇑F ∣[(2 : ℤ)] mapGL ℝ γ) (U • τ)‖ ≤ C * (ε / C) :=
        mul_le_mul_of_nonneg_left (hB (U • τ) hw_im) hC_pos.le
    _ = ε := mul_div_cancel₀ ε hC_pos.ne'

/-- Lift of a classical weight-two cusp form in $S_2(\Gamma_0(N))$ to a weight-two Hilbert cusp
form over $\mathbb{Q}$ of level $(N)$, sending $F$ to the family
$f_{\mathfrak{a}}(z) = q(\mathfrak{a})\, F(q(\mathfrak{a}) \cdot z(\iota))$ where
$q(\mathfrak{a}) \in \mathbb{Q}_{>0}$ is the unique positive generator of $\mathfrak{a}$. -/
noncomputable def classicalToRatWeightTwoCuspForm (N : ℕ) [NeZero N] :
    CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2 →ₗ[ℂ]
      _root_.HilbertModular.WeightTwoCuspForm ℚ (Ideal.span {(N : 𝓞 ℚ)}) where
  toFun F :=
    { toFun := fun 𝔞 z ↦
        ((posGen 𝔞 : ℚ) : ℂ) * F (posScale (posGen 𝔞) (posGen_pos 𝔞) (z (Rat.castHom ℝ)))
      holomorphic' := fun 𝔞 ↦ by
        let q := posGen 𝔞; have hq := posGen_pos 𝔞
        let L : ((ℚ →+* ℝ) → ℂ) →L[ℂ] ℂ :=
          (q : ℂ) • ContinuousLinearMap.proj (R := ℂ) (Rat.castHom ℝ)
        have hmaps : Set.MapsTo L (_root_.HilbertModular.upperHalfProd ℚ) {w : ℂ | 0 < w.im} := by
          intro w hw
          have him := (_root_.HilbertModular.mem_upperHalfProd_iff.mp hw) (Rat.castHom ℝ)
          change 0 < ((q : ℂ) * w (Rat.castHom ℝ)).im
          rw [Complex.mul_im, Complex.ratCast_re, Complex.ratCast_im, zero_mul, add_zero]
          exact mul_pos (Rat.cast_pos.mpr hq) him
        refine ((UpperHalfPlane.mdifferentiable_iff.mp F.holo').comp
          L.differentiable.differentiableOn hmaps |>.const_mul (q : ℂ)).congr fun w hw ↦ ?_
        have him := (_root_.HilbertModular.mem_upperHalfProd_iff.mp hw) (Rat.castHom ℝ)
        dsimp [Function.comp]; congr 2
        rw [UpperHalfPlane.ofComplex_apply_of_im_pos (hmaps hw),
          UpperHalfPlane.ofComplex_apply_of_im_pos him]; ext; simp [posScale, L, q]
      slash_invariant' := classicalToRat_slash_invariant N F
      cuspidal' := classicalToRat_cuspidal N F }
  map_add' F₁ F₂ := by ext 𝔞 z; change _ * (F₁ _ + F₂ _) = _ + _; ring
  map_smul' c F := by ext 𝔞 z; change _ * (c * F _) = c * (_ * F _); ring

/-- Component formula for `PaperLib.HilbertModular.classicalToRatWeightTwoCuspForm` at any
nonzero fractional ideal $\mathfrak{a} = q \mathcal{O}_{\mathbb{Q}}$ ($q > 0$). -/
theorem classicalToRatWeightTwoCuspForm_toFun (N : ℕ) [NeZero N]
    (F : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
    (𝔞 : {I : FractionalIdeal (𝓞 ℚ)⁰ ℚ // I ≠ 0}) (q : ℚ) (hq : 0 < q)
    (hspan : FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ q = 𝔞.val) (z : (ℚ →+* ℝ) → ℍ) :
    (classicalToRatWeightTwoCuspForm N F).toFun 𝔞 z =
      (q : ℂ) * F (UpperHalfPlane.mk ((q : ℂ) * (z (Rat.castHom ℝ) : ℂ)) (by
        rw [Complex.mul_im, Complex.ratCast_re, Complex.ratCast_im, zero_mul, add_zero]
        exact mul_pos (Rat.cast_pos.mpr hq) (z (Rat.castHom ℝ)).im_pos)) := by
  have hqeq : posGen 𝔞 = q := posGen_eq_of_spanSingleton hq hspan
  rw [classicalToRatWeightTwoCuspForm]; dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  congr 1; · exact congrArg (Rat.cast : ℚ → ℂ) hqeq
  · congr 1; ext; simp [posScale, hqeq]

/-- Right inverse identity: projecting the Hilbert lift recovers the classical cusp form. -/
@[simp]
theorem ratWeightTwoCuspFormToClassical_classicalToRat (N : ℕ) [NeZero N]
    (F : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) :
    ratWeightTwoCuspFormToClassical N (classicalToRatWeightTwoCuspForm N F) = F := by
  ext τ
  rw [ratWeightTwoCuspFormToClassical_apply,
    classicalToRatWeightTwoCuspForm_toFun N F ⟨1, one_ne_zero⟩ 1 zero_lt_one (by simp)]
  simp only [Rat.cast_one, one_mul]

/-- Left inverse identity: lifting the classical projection recovers the Hilbert cusp form. -/
@[simp]
theorem classicalToRat_ratWeightTwoCuspFormToClassical (N : ℕ) [NeZero N]
    (f : _root_.HilbertModular.WeightTwoCuspForm ℚ (Ideal.span {(N : 𝓞 ℚ)})) :
    classicalToRatWeightTwoCuspForm N (ratWeightTwoCuspFormToClassical N f) = f :=
  ratWeightTwoCuspFormToClassical_injective N
    (ratWeightTwoCuspFormToClassical_classicalToRat N (ratWeightTwoCuspFormToClassical N f))

/-- $\mathbb{C}$-linear isomorphism between weight-two Hilbert cusp forms over $\mathbb{Q}$ of
level $(N)$ and classical weight-two cusp forms in $S_2(\Gamma_0(N))$. -/
noncomputable def ratWeightTwoCuspFormEquivClassical (N : ℕ) [NeZero N] :
    _root_.HilbertModular.WeightTwoCuspForm ℚ (Ideal.span {(N : 𝓞 ℚ)}) ≃ₗ[ℂ]
      CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2 :=
  LinearEquiv.ofLinearMap (ratWeightTwoCuspFormToClassical N) (classicalToRatWeightTwoCuspForm N)
    (LinearMap.ext (ratWeightTwoCuspFormToClassical_classicalToRat N))
    (LinearMap.ext (classicalToRat_ratWeightTwoCuspFormToClassical N))

/-! ### 3. First Fourier Coefficient, Hecke Operators, and Oldforms over $\mathbb{Q}$ -/

private lemma differentIdeal_rat_eq_top : differentIdeal ℤ (𝓞 ℚ) = ⊤ := by
  have hmap : (differentIdeal ℤ (𝓞 ℚ)).map Rat.ringOfIntegersEquiv.toRingHom =
      differentIdeal ℤ ℤ :=
    RingEquiv.map_differentIdeal_of_equiv (RingEquiv.refl ℤ) (RingEquiv.refl ℚ)
      Rat.ringOfIntegersEquiv (RingEquiv.refl ℚ) (fun _ ↦ rfl)
      (fun b ↦ by
        change ((b : 𝓞 ℚ) : ℚ) = (Rat.ringOfIntegersEquiv b : ℚ)
        exact rat_ringOfIntegers_coe b)
      (by ext; rfl)
  rw [TauCeti.differentIdeal_self] at hmap
  have htop : (differentIdeal ℤ (𝓞 ℚ)) =
      ((differentIdeal ℤ (𝓞 ℚ)).map Rat.ringOfIntegersEquiv.toRingHom).map
        Rat.ringOfIntegersEquiv.symm.toRingHom := by
    rw [Ideal.map_map]; convert (Ideal.map_id _).symm; ext x; simp
  rw [htop, hmap, Ideal.map_top]

/-- The normalized first Fourier coefficient of the Hilbert lift of a classical cusp form
$F \in S_2(\Gamma_0(N))$ equals the first $q$-expansion coefficient $a_1(F)$ at $\infty$. -/
theorem fourierCoeffOne_classicalToRatWeightTwoCuspForm (N : ℕ) [NeZero N]
    (F : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) :
    _root_.HilbertModular.fourierCoeffOne (classicalToRatWeightTwoCuspForm N F) =
      (UpperHalfPlane.qExpansion 1 (F : ℍ → ℂ)).coeff 1 := by
  rw [_root_.HilbertModular.fourierCoeffOne_apply, NumberField.discr_rat, Module.finrank_self]
  simp only [Int.natAbs_one, Nat.cast_one, inv_one, one_mul, mul_one]
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 ℚ)) = 1 := by
    have := Module.finrank_eq_card_chooseBasisIndex (R := ℤ) (M := 𝓞 ℚ)
    have hrank : Module.finrank ℤ (𝓞 ℚ) = 1 := by
      rw [Rat.ringOfIntegersEquiv.toAddEquiv.toIntLinearEquiv.finrank_eq, Module.finrank_self]
    linarith
  have : Unique (Module.Free.ChooseBasisIndex ℤ (𝓞 ℚ)) :=
    (Fintype.card_eq_one_iff_nonempty_unique.mp hcard).some
  let j₀ : Module.Free.ChooseBasisIndex ℤ (𝓞 ℚ) := default
  let b₀ : 𝓞 ℚ := NumberField.RingOfIntegers.basis ℚ j₀
  let ε : ℤ := Rat.ringOfIntegersEquiv b₀
  have hε_unit : IsUnit ε := by
    have hmem : Rat.ringOfIntegersEquiv.symm 1 ∈
        Submodule.span ℤ (Set.range (NumberField.RingOfIntegers.basis ℚ)) := by
      rw [(NumberField.RingOfIntegers.basis ℚ).span_eq]; trivial
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fintype.sum_unique] at hc
    have h1 := congrArg Rat.ringOfIntegersEquiv hc
    simp only [zsmul_eq_mul, map_mul, map_intCast, RingEquiv.apply_symm_apply] at h1
    exact isUnit_iff_exists_inv'.mpr ⟨c j₀, h1⟩
  have hε_pm : ε = 1 ∨ ε = -1 :=
    (Int.units_eq_one_or hε_unit.unit).imp (congrArg Units.val) (congrArg Units.val)
  have htrace : Algebra.trace ℤ (𝓞 ℚ) b₀ = ε := by
    let e : 𝓞 ℚ ≃ₐ[ℤ] ℤ := AlgEquiv.ofCommutes Rat.ringOfIntegersEquiv fun _ ↦ by simp
    rw [← Algebra.trace_eq_of_algEquiv e]; simp [e, ε]
  have hb₀_coe : ((b₀ : 𝓞 ℚ) : ℚ) = (ε : ℚ) := rat_ringOfIntegers_coe b₀
  have hdiff : ((differentIdeal ℤ (𝓞 ℚ) : FractionalIdeal (𝓞 ℚ)⁰ ℚ)) =
      FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ 1 := by
    rw [differentIdeal_rat_eq_top, FractionalIdeal.coeIdeal_top, map_one]
  let h : ℝ → ℂ := fun t ↦ Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ)) *
    F (UpperHalfPlane.ofComplex ((t : ℂ) + Complex.I))
  have hint_eq :
      (∫ x in Set.pi Set.univ fun _ : Module.Free.ChooseBasisIndex ℤ (𝓞 ℚ) ↦ Set.Icc (0 : ℝ) 1,
        Complex.exp (-2 * Real.pi * Complex.I *
          ∑ j, (x j : ℂ) * (Algebra.trace ℤ (𝓞 ℚ) (NumberField.RingOfIntegers.basis ℚ j) : ℂ)) *
          (classicalToRatWeightTwoCuspForm N F).toFun
            ⟨(differentIdeal ℤ (𝓞 ℚ) : FractionalIdeal (𝓞 ℚ)⁰ ℚ),
              FractionalIdeal.coeIdeal_ne_zero.mpr (differentIdeal_ne_bot (A := ℤ) (B := 𝓞 ℚ))⟩
            (fun σ ↦ UpperHalfPlane.ofComplex ((∑ j, (x j : ℂ) *
              ((σ ((NumberField.RingOfIntegers.basis ℚ j : 𝓞 ℚ) : ℚ) : ℝ) : ℂ)) + Complex.I))) =
      ∫ t in (0 : ℝ)..1, h ((ε : ℝ) * t) := by
    let e := MeasurableEquiv.funUnique (Module.Free.ChooseBasisIndex ℤ (𝓞 ℚ)) ℝ
    have hmp := MeasureTheory.volume_preserving_funUnique (Module.Free.ChooseBasisIndex ℤ (𝓞 ℚ)) ℝ
    have hpre : Set.pi Set.univ (fun _ : Module.Free.ChooseBasisIndex ℤ (𝓞 ℚ) ↦ Set.Icc (0 : ℝ) 1) =
        e ⁻¹' Set.Icc (0 : ℝ) 1 := by ext x; simp [e, Pi.le_def, Unique.forall_iff]
    rw [hpre]
    have hchg : (∫ x in e ⁻¹' Set.Icc (0 : ℝ) 1, h ((ε : ℝ) * e x)) =
        ∫ t in Set.Icc (0 : ℝ) 1, h ((ε : ℝ) * t) := by
      convert hmp.setIntegral_preimage_emb e.measurableEmbedding
        (fun t : ℝ ↦ h ((ε : ℝ) * t)) (Set.Icc (0 : ℝ) 1)
    have hIcc : (∫ t in Set.Icc (0 : ℝ) 1, h ((ε : ℝ) * t)) =
        ∫ t in (0 : ℝ)..1, h ((ε : ℝ) * t) := by
      rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact MeasureTheory.integral_Icc_eq_integral_Ioc
        (μ := MeasureTheory.volume) (f := fun t : ℝ ↦ h ((ε : ℝ) * t))
    rw [← hIcc, ← hchg]
    refine MeasureTheory.setIntegral_congr_fun
      ((measurableSet_Icc (a := (0 : ℝ)) (b := 1)).preimage e.measurable) fun x _ ↦ ?_
    simp_rw [Fintype.sum_unique]
    simp only [e, MeasurableEquiv.funUnique_apply]
    rw [show default = j₀ from rfl]
    change Complex.exp (-2 * Real.pi * Complex.I * ((x j₀ : ℂ) * (Algebra.trace ℤ (𝓞 ℚ) b₀ : ℂ))) *
        (classicalToRatWeightTwoCuspForm N F).toFun
          ⟨(differentIdeal ℤ (𝓞 ℚ) : FractionalIdeal (𝓞 ℚ)⁰ ℚ), _⟩
          (fun σ ↦ UpperHalfPlane.ofComplex
            ((x j₀ : ℂ) * ((σ ((b₀ : 𝓞 ℚ) : ℚ) : ℝ) : ℂ) + Complex.I)) =
      h ((ε : ℝ) * x j₀)
    rw [classicalToRatWeightTwoCuspForm_toFun N F _ 1 zero_lt_one hdiff.symm, htrace]
    simp only [Rat.cast_one, one_mul]
    dsimp [h]; push_cast
    rw [mul_comm (x j₀ : ℂ) (ε : ℂ)]; congr 2; ext
    rw [UpperHalfPlane.coe_mk, hb₀_coe, Rat.cast_intCast, mul_comm]
  rw [hint_eq]
  have hperF : Function.Periodic ((⇑F : ℍ → ℂ) ∘ UpperHalfPlane.ofComplex) (1 : ℂ) :=
    SlashInvariantFormClass.periodic_comp_ofComplex F (TauCeti.one_mem_strictPeriods_Gamma0_map N)
  have hper_h : Function.Periodic h 1 := fun t ↦ by
    dsimp [h]
    have hexp : Complex.exp (-2 * Real.pi * Complex.I * ((t + 1 : ℝ) : ℂ)) =
        Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ)) := by
      rw [show -2 * Real.pi * Complex.I * ((t + 1 : ℝ) : ℂ) =
          -2 * Real.pi * Complex.I * (t : ℂ) + (-1 : ℤ) * (2 * Real.pi * Complex.I) by
            push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hexp, show ((t + 1 : ℝ) : ℂ) + Complex.I = ((t : ℂ) + Complex.I) + 1 by push_cast; ring]
    exact congrArg _ (hperF ((t : ℂ) + Complex.I))
  have hsign : (∫ t in (0 : ℝ)..1, h ((ε : ℝ) * t)) = ∫ t in (0 : ℝ)..1, h t := by
    rcases hε_pm with h1 | hm1
    · simp [h1]
    · simp only [hm1, Int.cast_neg, Int.cast_one, neg_one_mul]
      rw [intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1) (f := h), neg_zero]
      simpa using hper_h.intervalIntegral_add_eq (-1) 0
  rw [hsign]
  have hRpos : 0 < Real.exp (-2 * Real.pi) := Real.exp_pos _
  have hbdd : IsBoundedAtImInfty (F : ℍ → ℂ) := by
    have : Fact (IsCusp OnePoint.infty ((Gamma0 N).map (mapGL ℝ))) :=
      ⟨(Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mpr (isCusp_SL2Z_iff'.mpr ⟨1, by simp⟩)⟩
    exact ModularFormClass.bdd_at_infty F
  rw [UpperHalfPlane.qExpansion_coeff_eq_circleIntegral zero_lt_one hperF F.holo'
    hbdd 1 hRpos (by rw [Real.exp_lt_one_iff]; linarith [Real.pi_pos]), circleIntegral]
  let gC : ℝ → ℂ := fun θ ↦ deriv (circleMap 0 (Real.exp (-2 * Real.pi))) θ •
    (UpperHalfPlane.cuspFunction 1 (F : ℍ → ℂ) (circleMap 0 (Real.exp (-2 * Real.pi)) θ) /
      circleMap 0 (Real.exp (-2 * Real.pi)) θ ^ 2)
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hpi_c : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast h2pi_ne
  have hchange := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1) (c := 2 * Real.pi)
    (f := gC) h2pi_ne
  simp only [mul_zero, mul_one] at hchange
  have hEqInt : (∫ θ in (0 : ℝ)..(2 * Real.pi), gC θ) =
      (2 * Real.pi : ℂ) * ∫ x in (0 : ℝ)..1, gC (2 * Real.pi * x) := by
    rw [hchange, Complex.real_smul]; push_cast; field_simp [hpi_c]
  change (Real.exp (2 * Real.pi) : ℂ) * ∫ t in (0 : ℝ)..1, h t =
    (2 * Real.pi * Complex.I)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), gC θ
  rw [hEqInt]
  have hpoint : ∀ x : ℝ, gC (2 * Real.pi * x) = (Complex.I * (Real.exp (2 * Real.pi) : ℂ)) * h x :=
    fun x ↦ by
      dsimp [gC, h]; rw [deriv_circleMap]
      have hq_eq : circleMap 0 (Real.exp (-2 * Real.pi)) (2 * Real.pi * x) =
          Function.Periodic.qParam 1
            ((UpperHalfPlane.ofComplex ((x : ℂ) + Complex.I) : ℍ) : ℂ) := by
        rw [UpperHalfPlane.ofComplex_apply_of_im_pos (by simp : 0 < ((x : ℂ) + Complex.I).im)]
        simp only [circleMap, zero_add, Function.Periodic.qParam, Complex.ofReal_one, div_one]
        rw [Complex.ofReal_exp, ← Complex.exp_add]
        congr 1; push_cast; ring_nf; rw [Complex.I_sq]; ring
      rw [hq_eq, UpperHalfPlane.eq_cuspFunction _ one_ne_zero hperF, ← hq_eq]
      simp only [circleMap, zero_add]
      have hexp1 : (Real.exp (-2 * Real.pi) : ℂ) ≠ 0 := by exact_mod_cast hRpos.ne'
      have hexp2 : Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) ≠ 0 :=
        Complex.exp_ne_zero _
      have hinv_r : ((Real.exp (-2 * Real.pi) : ℂ))⁻¹ = (Real.exp (2 * Real.pi) : ℂ) := by
        rw [← Complex.ofReal_inv, ← Real.exp_neg]; congr 2; ring
      have hinv_e : (Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I))⁻¹ =
          Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ)) := by
        rw [← Complex.exp_neg]; congr 1; push_cast; ring
      rw [← hinv_r, ← hinv_e]; field_simp [hexp1, hexp2]
  simp_rw [hpoint, intervalIntegral.integral_const_mul]; field_simp [hpi_c, Complex.I_ne_zero]

private lemma span_nat_dvd_span_nat_iff (a b : ℕ) :
    Ideal.span {(a : 𝓞 ℚ)} ∣ Ideal.span {(b : 𝓞 ℚ)} ↔ a ∣ b := by
  rw [Ideal.span_singleton_dvd_span_singleton_iff_dvd]
  exact ⟨fun ⟨r, hr⟩ ↦ Int.ofNat_dvd.mp ⟨Rat.ringOfIntegersEquiv r, by
      simpa [map_mul, map_natCast] using congrArg Rat.ringOfIntegersEquiv hr⟩,
    fun ⟨k, hk⟩ ↦ ⟨(k : 𝓞 ℚ), by exact_mod_cast hk⟩⟩

private lemma heightOneSpectrum_rat_asIdeal_eq_span
    (q : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) :
    q.asIdeal = Ideal.span {((Rat.HeightOneSpectrum.primesEquiv q : ℕ) : 𝓞 ℚ)} := by
  have hspan := Rat.HeightOneSpectrum.span_natGenerator q
  let e : 𝓞 ℚ ≃+* ℤ := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)
  have hback : q.asIdeal = (Ideal.map e.toRingHom q.asIdeal).map e.symm.toRingHom := by
    rw [Ideal.map_map]; convert (Ideal.map_id _).symm; ext x; simp
  have hspan' : Ideal.span {(Rat.HeightOneSpectrum.natGenerator q : ℤ)} =
      Ideal.map e.toRingHom q.asIdeal := hspan
  rw [hback, ← hspan', Ideal.map_span, Set.image_singleton]
  change Ideal.span {e.symm (Rat.HeightOneSpectrum.natGenerator q : ℤ)} =
    Ideal.span {(Rat.HeightOneSpectrum.natGenerator q : 𝓞 ℚ)}
  simp

private lemma not_dvd_rat_ideal_iff (N : ℕ) (q : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) :
    ¬ q.asIdeal ∣ Ideal.span {(N : 𝓞 ℚ)} ↔
      ((Rat.HeightOneSpectrum.primesEquiv q : ℕ)).Coprime N := by
  rw [heightOneSpectrum_rat_asIdeal_eq_span q, span_nat_dvd_span_nat_iff,
    (Rat.HeightOneSpectrum.primesEquiv q).prop.coprime_iff_not_dvd]

private noncomputable def ratHeckeMatInf (N : ℕ) (𝔞 : {I : FractionalIdeal (𝓞 ℚ)⁰ ℚ // I ≠ 0})
    (q : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) :
    _root_.HilbertModular.HeckeMatrix ℚ (Ideal.span {(N : 𝓞 ℚ)}) 𝔞 q :=
  let p : ℕ := Rat.HeightOneSpectrum.primesEquiv q
  have hp_ne : (p : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Rat.HeightOneSpectrum.primesEquiv q).prop.ne_zero
  { toGL := GeneralLinearGroup.mkOfDetNeZero !![(p : ℚ), 0; 0, (p : ℚ)⁻¹]
      (by rw [Matrix.det_fin_two]; simp [hp_ne])
    det_pos := fun σ ↦ by rw [rat_realEmbedding_unique σ, Matrix.det_fin_two]; simp [hp_ne]
    entry00_mem := (mem_one_rat_iff _).mpr ⟨(p : ℤ), by simp⟩
    entry01_mem := FractionalIdeal.zero_mem _
    entry10_mem := FractionalIdeal.zero_mem _
    entry11_mem := by
      change (p : ℚ)⁻¹ ∈ _
      rw [heightOneSpectrum_rat_asIdeal_eq_span q, FractionalIdeal.coeIdeal_span_singleton,
        ← map_inv₀, mem_spanSingleton_rat_iff]; exact ⟨1, by simp [p]⟩
    spanSingleton_det_eq := by
      change FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ (Matrix.det !![(p : ℚ), 0; 0, (p : ℚ)⁻¹]) = 1
      rw [Matrix.det_fin_two]; simp [hp_ne] }

private noncomputable def ratHeckeMatFin (N : ℕ) (𝔞 : {I : FractionalIdeal (𝓞 ℚ)⁰ ℚ // I ≠ 0})
    (q : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))
    (b : Fin (Rat.HeightOneSpectrum.primesEquiv q : ℕ)) :
    _root_.HilbertModular.HeckeMatrix ℚ (Ideal.span {(N : 𝓞 ℚ)}) 𝔞 q :=
  let p : ℕ := Rat.HeightOneSpectrum.primesEquiv q; let a : ℚ := posGen 𝔞
  { toGL := GeneralLinearGroup.mkOfDetNeZero !![1, (b.val : ℚ) / ((p : ℚ) * a); 0, 1]
      (by rw [Matrix.det_fin_two]; simp)
    det_pos := fun σ ↦ by rw [rat_realEmbedding_unique σ, Matrix.det_fin_two]; simp
    entry00_mem := FractionalIdeal.one_mem_one _
    entry01_mem := by
      change (b.val : ℚ) / ((p : ℚ) * a) ∈ _
      rw [heightOneSpectrum_rat_asIdeal_eq_span q, FractionalIdeal.coeIdeal_span_singleton,
        ← spanSingleton_posGen 𝔞, ← map_mul, ← map_inv₀, mem_spanSingleton_rat_iff]
      exact ⟨(b.val : ℤ), by simp [p, a, div_eq_mul_inv]⟩
    entry10_mem := FractionalIdeal.zero_mem _
    entry11_mem := by
      change (1 : ℚ) ∈ _
      rw [heightOneSpectrum_rat_asIdeal_eq_span q, FractionalIdeal.coeIdeal_span_singleton,
        ← map_inv₀, mem_spanSingleton_rat_iff]
      have hp_ne : (p : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Rat.HeightOneSpectrum.primesEquiv q).prop.ne_zero
      exact ⟨(p : ℤ), by simp [p, hp_ne]⟩
    spanSingleton_det_eq := by
      change FractionalIdeal.spanSingleton (𝓞 ℚ)⁰
        (Matrix.det !![1, (b.val : ℚ) / ((p : ℚ) * a); 0, 1]) = 1
      rw [Matrix.det_fin_two]; simp }

private lemma gl_inv_val_eq {M N : Matrix (Fin 2) (Fin 2) ℚ} (h : M * N = 1)
    (g : GL (Fin 2) ℚ) (hg : g.val = M) : (g⁻¹).val = N := by
  have h1 : g.val * (g⁻¹).val = 1 := by
    change ((g * g⁻¹ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) = 1; simp
  calc (g⁻¹).val = 1 * (g⁻¹).val := (Matrix.one_mul _).symm
    _ = (N * M) * (g⁻¹).val := by rw [mul_eq_one_comm.mp h]
    _ = N * (g.val * (g⁻¹).val) := by rw [Matrix.mul_assoc, hg]
    _ = N := by rw [h1, Matrix.mul_one]

private lemma ratHeckeMatInf_inv_val (N : ℕ) (𝔞 : {I : FractionalIdeal (𝓞 ℚ)⁰ ℚ // I ≠ 0})
    (q : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) :
    ((ratHeckeMatInf N 𝔞 q).toGL⁻¹).val =
      !![((Rat.HeightOneSpectrum.primesEquiv q : ℕ) : ℚ)⁻¹, 0;
        0, ((Rat.HeightOneSpectrum.primesEquiv q : ℕ) : ℚ)] := by
  have hp_ne : ((Rat.HeightOneSpectrum.primesEquiv q : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Rat.HeightOneSpectrum.primesEquiv q).prop.ne_zero
  exact gl_inv_val_eq (by ext i j; fin_cases i <;> fin_cases j <;>
    simp [ratHeckeMatInf, Matrix.mul_apply, Fin.sum_univ_two, hp_ne])
    (ratHeckeMatInf N 𝔞 q).toGL rfl

private lemma ratHeckeMatFin_inv_val (N : ℕ) (𝔞 : {I : FractionalIdeal (𝓞 ℚ)⁰ ℚ // I ≠ 0})
    (q : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))
    (b : Fin (Rat.HeightOneSpectrum.primesEquiv q : ℕ)) :
    ((ratHeckeMatFin N 𝔞 q b).toGL⁻¹).val =
      !![1, -((b.val : ℚ) / (((Rat.HeightOneSpectrum.primesEquiv q : ℕ) : ℚ) * posGen 𝔞)); 0, 1] :=
  gl_inv_val_eq (by ext i j; fin_cases i <;> fin_cases j <;>
    simp [ratHeckeMatFin, Matrix.mul_apply, Fin.sum_univ_two]) (ratHeckeMatFin N 𝔞 q b).toGL rfl

private noncomputable def ratHeckeCosetEquiv (N : ℕ)
    (𝔞 : {I : FractionalIdeal (𝓞 ℚ)⁰ ℚ // I ≠ 0})
    (q : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))
    (hq : ¬ q.asIdeal ∣ Ideal.span {(N : 𝓞 ℚ)}) :
    Option (Fin (Rat.HeightOneSpectrum.primesEquiv q : ℕ)) ≃
      _root_.HilbertModular.HeckeCoset ℚ (Ideal.span {(N : 𝓞 ℚ)}) 𝔞 q := by
  let p : ℕ := Rat.HeightOneSpectrum.primesEquiv q
  have hp : p.Prime := (Rat.HeightOneSpectrum.primesEquiv q).prop
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hcop : p.Coprime N := (not_dvd_rat_ideal_iff N q).mp hq
  let a : ℚ := posGen 𝔞; have ha_ne : a ≠ 0 := (posGen_pos 𝔞).ne'
  let f : Option (Fin p) → _root_.HilbertModular.HeckeCoset ℚ (Ideal.span {(N : 𝓞 ℚ)}) 𝔞 q :=
    fun o ↦ match o with
      | none => _root_.HilbertModular.HeckeCoset.mk (ratHeckeMatInf N 𝔞 q)
      | some b => _root_.HilbertModular.HeckeCoset.mk (ratHeckeMatFin N 𝔞 q b)
  have hne_inf_fin : ∀ b : Fin p,
      _root_.HilbertModular.HeckeCoset.mk (ratHeckeMatInf N 𝔞 q) ≠
        _root_.HilbertModular.HeckeCoset.mk (ratHeckeMatFin N 𝔞 q b) := fun b h ↦ by
    have h11 := ((_root_.HilbertModular.HeckeCoset.mk_eq_mk_iff _ _).mp h).2.2.2.1
    have hval : ((ratHeckeMatInf N 𝔞 q).toGL * (ratHeckeMatFin N 𝔞 q b).toGL⁻¹).val 1 1 =
        (p : ℚ)⁻¹ := by
      change ((ratHeckeMatInf N 𝔞 q).toGL.val * ((ratHeckeMatFin N 𝔞 q b).toGL⁻¹).val) 1 1 = _
      rw [ratHeckeMatFin_inv_val, Matrix.mul_apply, Fin.sum_univ_two]; simp [ratHeckeMatInf, p]
    rw [hval, mem_one_rat_iff] at h11; obtain ⟨k, hk⟩ := h11
    have hpk : (p : ℤ) * k = 1 := by
      exact_mod_cast (show (p : ℚ) * (k : ℚ) = 1 by rw [← hk]; exact mul_inv_cancel₀ hp_ne)
    exact hp.not_dvd_one (Int.ofNat_dvd.mp ⟨k, hpk.symm⟩)
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro o₁ o₂ h
    cases o₁ with
    | none => cases o₂ with | none => rfl | some b => exact absurd h (hne_inf_fin b)
    | some b₁ =>
      cases o₂ with
      | none => exact absurd h.symm (hne_inf_fin b₁)
      | some b₂ =>
        congr 1
        have h01 := ((_root_.HilbertModular.HeckeCoset.mk_eq_mk_iff _ _).mp h).2.1
        have hval : ((ratHeckeMatFin N 𝔞 q b₁).toGL * (ratHeckeMatFin N 𝔞 q b₂).toGL⁻¹).val 0 1 =
            ((b₁.val : ℚ) - (b₂.val : ℚ)) / ((p : ℚ) * a) := by
          change ((ratHeckeMatFin N 𝔞 q b₁).toGL.val *
              ((ratHeckeMatFin N 𝔞 q b₂).toGL⁻¹).val) 0 1 = _
          rw [ratHeckeMatFin_inv_val, Matrix.mul_apply, Fin.sum_univ_two]
          simp [ratHeckeMatFin, p, a]; ring
        rw [hval, ← spanSingleton_posGen 𝔞, ← map_inv₀, mem_spanSingleton_rat_iff] at h01
        obtain ⟨k, hk⟩ := h01
        have hdiff : ((b₁.val : ℤ) - (b₂.val : ℤ)) = k * (p : ℤ) := by
          have : (((b₁.val : ℤ) - (b₂.val : ℤ) : ℤ) : ℚ) = ((k * (p : ℤ) : ℤ) : ℚ) := by
            push_cast; have hk' : ((b₁.val : ℚ) - (b₂.val : ℚ)) / ((p : ℚ) * a) =
                (k : ℚ) * a⁻¹ := hk
            field_simp [hp_ne, ha_ne] at hk'; linarith
          exact_mod_cast this
        have hb1 : (b₁.val : ℤ) < (p : ℤ) := Int.ofNat_lt.mpr b₁.isLt
        have hb2 : (b₂.val : ℤ) < (p : ℤ) := Int.ofNat_lt.mpr b₂.isLt
        have hk0 : k = 0 := by nlinarith
        rw [hk0, zero_mul] at hdiff; ext; omega
  · intro c; let g := c.rep; rw [← c.mk_rep]
    have hg_det : Matrix.det g.toGL.val = 1 :=
      eq_of_spanSingleton_eq_of_pos (by simpa using g.det_pos (Rat.castHom ℝ)) zero_lt_one
        (by rw [g.spanSingleton_det_eq, map_one])
    obtain ⟨A, hA⟩ := (mem_one_rat_iff _).mp g.entry00_mem
    obtain ⟨B, hB⟩ := by
      have h := g.entry01_mem
      rw [heightOneSpectrum_rat_asIdeal_eq_span q, FractionalIdeal.coeIdeal_span_singleton,
        ← spanSingleton_posGen 𝔞, ← map_mul, ← map_inv₀, mem_spanSingleton_rat_iff] at h; exact h
    obtain ⟨C, hC⟩ := by
      have h := g.entry10_mem
      rw [FractionalIdeal.coeIdeal_span_singleton, ← spanSingleton_posGen 𝔞,
        ← map_mul, mem_spanSingleton_rat_iff] at h; exact h
    obtain ⟨D, hD⟩ := by
      have h := g.entry11_mem
      rw [heightOneSpectrum_rat_asIdeal_eq_span q, FractionalIdeal.coeIdeal_span_singleton,
        ← map_inv₀, mem_spanSingleton_rat_iff] at h; exact h
    have hB' : g.toGL.val 0 1 = (B : ℚ) / ((p : ℚ) * a) := by simpa [p, a, div_eq_mul_inv] using hB
    have hC' : g.toGL.val 1 0 = (C : ℚ) * (N : ℚ) * a := by
      have : g.toGL.val 1 0 = (C : ℚ) * ((N : ℚ) * a) := by simpa [a] using hC
      linarith
    have hD' : g.toGL.val 1 1 = (D : ℚ) / (p : ℚ) := by simpa [p, div_eq_mul_inv] using hD
    have hdet_eq : A * D - B * C * (N : ℤ) = (p : ℤ) := by
      have hd := hg_det; rw [Matrix.det_fin_two, hA, hB', hC', hD'] at hd
      field_simp [hp_ne, ha_ne] at hd
      exact_mod_cast (show ((A * D - B * C * (N : ℤ) : ℤ) : ℚ) = (p : ℚ) by push_cast; linarith)
    have mk_fin_of : ∀ b : Fin p, (p : ℤ) ∣ B - A * (b.val : ℤ) →
        (p : ℤ) ∣ D - C * (N : ℤ) * (b.val : ℤ) →
        _root_.HilbertModular.HeckeCoset.mk (ratHeckeMatFin N 𝔞 q b) =
          _root_.HilbertModular.HeckeCoset.mk g := fun b ⟨k1, hk1⟩ ⟨k2, hk2⟩ ↦ by
      symm; rw [_root_.HilbertModular.HeckeCoset.mk_eq_mk_iff]
      have hk1q : (B : ℚ) - (A : ℚ) * (b.val : ℚ) = (p : ℚ) * (k1 : ℚ) := by exact_mod_cast hk1
      have hk2q : (D : ℚ) - (C : ℚ) * (N : ℚ) * (b.val : ℚ) = (p : ℚ) * (k2 : ℚ) := by
        exact_mod_cast hk2
      refine ⟨?_, ?_, ?_, ?_, by
        rw [show Matrix.det (g.toGL * (ratHeckeMatFin N 𝔞 q b).toGL⁻¹).val = 1
          by simp [hg_det, ratHeckeMatFin, Matrix.det_fin_two], map_one]⟩
      · change (g.toGL.val * ((ratHeckeMatFin N 𝔞 q b).toGL⁻¹).val) 0 0 ∈ _
        rw [ratHeckeMatFin_inv_val, Matrix.mul_apply, Fin.sum_univ_two, hA]
        exact (mem_one_rat_iff _).mpr ⟨A, by simp⟩
      · change (g.toGL.val * ((ratHeckeMatFin N 𝔞 q b).toGL⁻¹).val) 0 1 ∈ (𝔞.val)⁻¹
        rw [ratHeckeMatFin_inv_val, Matrix.mul_apply, Fin.sum_univ_two, hA, hB',
          ← spanSingleton_posGen 𝔞, ← map_inv₀, mem_spanSingleton_rat_iff]
        refine ⟨k1, ?_⟩; simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one]
        change (A : ℚ) * -((b.val : ℚ) / ((p : ℚ) * a)) + (B : ℚ) / ((p : ℚ) * a) = (k1 : ℚ) * a⁻¹
        field_simp [hp_ne, ha_ne]; linarith
      · change (g.toGL.val * ((ratHeckeMatFin N 𝔞 q b).toGL⁻¹).val) 1 0 ∈ _
        rw [ratHeckeMatFin_inv_val, Matrix.mul_apply, Fin.sum_univ_two, hC',
          FractionalIdeal.coeIdeal_span_singleton, ← spanSingleton_posGen 𝔞, ← map_mul,
          mem_spanSingleton_rat_iff]; exact ⟨C, by simp [a]; ring⟩
      · change (g.toGL.val * ((ratHeckeMatFin N 𝔞 q b).toGL⁻¹).val) 1 1 ∈ _
        rw [ratHeckeMatFin_inv_val, Matrix.mul_apply, Fin.sum_univ_two, hC', hD', mem_one_rat_iff]
        refine ⟨k2, ?_⟩; simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one]
        change (C : ℚ) * (N : ℚ) * a * -((b.val : ℚ) / ((p : ℚ) * a)) + (D : ℚ) / (p : ℚ) = (k2 : ℚ)
        field_simp [hp_ne, ha_ne]; linarith
    have : Fact p.Prime := ⟨hp⟩
    by_cases hpC : (p : ℤ) ∣ C
    · by_cases hpA : (p : ℤ) ∣ A
      · refine ⟨none, ?_⟩; symm; rw [_root_.HilbertModular.HeckeCoset.mk_eq_mk_iff]
        obtain ⟨kA, hkA⟩ := hpA; obtain ⟨kC, hkC⟩ := hpC
        have hkAq : (A : ℚ) = (p : ℚ) * (kA : ℚ) := by exact_mod_cast hkA
        have hkCq : (C : ℚ) = (p : ℚ) * (kC : ℚ) := by exact_mod_cast hkC
        refine ⟨?_, ?_, ?_, ?_, by
          rw [show Matrix.det (g.toGL * (ratHeckeMatInf N 𝔞 q).toGL⁻¹).val = 1
            by simp [hg_det, ratHeckeMatInf, Matrix.det_fin_two], map_one]⟩
        · change (g.toGL.val * ((ratHeckeMatInf N 𝔞 q).toGL⁻¹).val) 0 0 ∈ _
          rw [ratHeckeMatInf_inv_val, Matrix.mul_apply, Fin.sum_univ_two, hA, mem_one_rat_iff]
          refine ⟨kA, ?_⟩; simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, add_zero]
          change (A : ℚ) * (p : ℚ)⁻¹ = (kA : ℚ); rw [hkAq]; field_simp [hp_ne]
        · change (g.toGL.val * ((ratHeckeMatInf N 𝔞 q).toGL⁻¹).val) 0 1 ∈ (𝔞.val)⁻¹
          rw [ratHeckeMatInf_inv_val, Matrix.mul_apply, Fin.sum_univ_two, hB',
            ← spanSingleton_posGen 𝔞, ← map_inv₀, mem_spanSingleton_rat_iff]
          refine ⟨B, ?_⟩; simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, zero_add]
          change (B : ℚ) / ((p : ℚ) * a) * (p : ℚ) = (B : ℚ) * a⁻¹; field_simp [hp_ne, ha_ne]
        · change (g.toGL.val * ((ratHeckeMatInf N 𝔞 q).toGL⁻¹).val) 1 0 ∈ _
          rw [ratHeckeMatInf_inv_val, Matrix.mul_apply, Fin.sum_univ_two, hC',
            FractionalIdeal.coeIdeal_span_singleton, ← spanSingleton_posGen 𝔞, ← map_mul,
            mem_spanSingleton_rat_iff]
          refine ⟨kC, ?_⟩; simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, add_zero, map_natCast]
          rw [hkCq]; change (p : ℚ) * (kC : ℚ) * (N : ℚ) * a * (p : ℚ)⁻¹ = (kC : ℚ) * ((N : ℚ) * a)
          field_simp [hp_ne]
        · change (g.toGL.val * ((ratHeckeMatInf N 𝔞 q).toGL⁻¹).val) 1 1 ∈ _
          rw [ratHeckeMatInf_inv_val, Matrix.mul_apply, Fin.sum_univ_two, hD', mem_one_rat_iff]
          refine ⟨D, ?_⟩; simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, zero_add]
          change (D : ℚ) / (p : ℚ) * (p : ℚ) = (D : ℚ); field_simp [hp_ne]
      · have hpD : (p : ℤ) ∣ D := by
          obtain ⟨kC, hkC⟩ := hpC
          exact ((Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_or_dvd
            ⟨1 + B * kC * N, by rw [hkC] at hdet_eq; linarith⟩).resolve_left hpA
        have hAz : (A : ZMod p) ≠ 0 := by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
        let bZ : ZMod p := (B : ZMod p) * (A : ZMod p)⁻¹
        let b : Fin p := ⟨bZ.val, ZMod.val_lt bZ⟩
        refine ⟨some b, mk_fin_of b ?_ ?_⟩
        · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [ZMod.natCast_zmod_val bZ]
          simp [bZ, mul_left_comm (A : ZMod p), mul_inv_cancel₀ hAz]
        · obtain ⟨kC, hkC⟩ := hpC; obtain ⟨kD, hkD⟩ := hpD
          exact ⟨kD - kC * N * b.val, by rw [hkC, hkD]; ring⟩
    · have hpCN : ¬ (p : ℤ) ∣ C * (N : ℤ) := fun hdvd ↦ by
        rcases (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_or_dvd hdvd with h | h
        · exact hpC h
        · exact hp.coprime_iff_not_dvd.mp hcop (Int.ofNat_dvd.mp h)
      have hCNz : (C : ZMod p) * (N : ZMod p) ≠ 0 := by
        simpa [Int.cast_mul] using (ZMod.intCast_zmod_eq_zero_iff_dvd (C * (N : ℤ)) p).not.mpr hpCN
      let bZ : ZMod p := (D : ZMod p) * ((C : ZMod p) * (N : ZMod p))⁻¹
      let b : Fin p := ⟨bZ.val, ZMod.val_lt bZ⟩
      have hcb : (C : ZMod p) * (N : ZMod p) * bZ = (D : ZMod p) := by
        dsimp [bZ]; rw [mul_comm _ ((D : ZMod p) * _), mul_assoc, inv_mul_cancel₀ hCNz, mul_one]
      refine ⟨some b, mk_fin_of b ?_ ?_⟩
      · have hdetZ :
            (A : ZMod p) * (D : ZMod p) - (B : ZMod p) * (C : ZMod p) * (N : ZMod p) = 0 := by
          simpa using congrArg (Int.cast : ℤ → ZMod p) hdet_eq
        have hmod : ((C : ZMod p) * (N : ZMod p)) * ((B - A * (b.val : ℤ) : ℤ) : ZMod p) = 0 := by
          push_cast; rw [ZMod.natCast_zmod_val bZ]
          calc (C : ZMod p) * (N : ZMod p) * ((B : ZMod p) - (A : ZMod p) * bZ)
                = (B : ZMod p) * (C : ZMod p) * (N : ZMod p) -
                    (A : ZMod p) * ((C : ZMod p) * (N : ZMod p) * bZ) := by ring
            _ = -((A : ZMod p) * (D : ZMod p) - (B : ZMod p) * (C : ZMod p) * (N : ZMod p)) := by
                rw [hcb]; ring
            _ = 0 := by rw [hdetZ, neg_zero]
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; exact (mul_eq_zero.mp hmod).resolve_left hCNz
      · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
        rw [ZMod.natCast_zmod_val bZ, hcb, sub_self]

/-- Explicit identification of the Hilbert Hecke operator $T_q$ over $\mathbb{Q}$ at level $(N)$
with the classical weight-two Hecke operator `HeckeRing.GL2.heckeTCuspNat 2 p` for
$p = \mathrm{primesEquiv}(q) \nmid N$. -/
theorem heckeOpApply_rat_eq_classical (N : ℕ) [NeZero N]
    (q : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))
    (hq : ¬ q.asIdeal ∣ Ideal.span {(N : 𝓞 ℚ)})
    (g : _root_.HilbertModular.WeightTwoCuspForm ℚ (Ideal.span {(N : 𝓞 ℚ)}))
    (𝔞 : {I : FractionalIdeal (𝓞 ℚ)⁰ ℚ // I ≠ 0}) (a : ℚ) (ha : 0 < a)
    (hspan : FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ a = 𝔞.val)
    (z : (ℚ →+* ℝ) → ℍ) [NeZero (Rat.HeightOneSpectrum.primesEquiv q : ℕ)] :
    _root_.HilbertModular.heckeOpApply q hq g 𝔞 z =
      (((Rat.HeightOneSpectrum.primesEquiv q : ℕ) : ℂ) * (a : ℂ)) *
        (HeckeRing.GL2.heckeTCuspNat 2 (Rat.HeightOneSpectrum.primesEquiv q : ℕ)
          (CuspForm.restrict (Gamma1_map_le_Gamma0_map N)
            (ratWeightTwoCuspFormToClassical N g)))
          (UpperHalfPlane.mk
            ((((Rat.HeightOneSpectrum.primesEquiv q : ℕ) : ℂ) * (a : ℂ)) *
              (z (Rat.castHom ℝ) : ℂ)) (by
              have him : ((((Rat.HeightOneSpectrum.primesEquiv q : ℕ) : ℂ) * (a : ℂ)) *
                  (z (Rat.castHom ℝ) : ℂ)).im =
                  ((Rat.HeightOneSpectrum.primesEquiv q : ℕ) : ℝ) * (a : ℝ) *
                    (z (Rat.castHom ℝ)).im := by
                simp only [Complex.mul_im, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
                  Complex.ratCast_re, Complex.ratCast_im, mul_zero, zero_mul, sub_zero, add_zero]
                rfl
              rw [him]; exact mul_pos (mul_pos (Nat.cast_pos.mpr
                (Rat.HeightOneSpectrum.primesEquiv q).prop.pos) (Rat.cast_pos.mpr ha))
                (z (Rat.castHom ℝ)).im_pos)) := by
  let p : ℕ := Rat.HeightOneSpectrum.primesEquiv q
  have hp : p.Prime := (Rat.HeightOneSpectrum.primesEquiv q).prop
  have hp_pos : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp.pos
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have haR : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have hcop : p.Coprime N := (not_dvd_rat_ideal_iff N q).mp hq
  have ha_eq : posGen 𝔞 = a := posGen_eq_of_spanSingleton ha hspan
  let G := ratWeightTwoCuspFormToClassical N g
  let G₁ := CuspForm.restrict (Gamma1_map_le_Gamma0_map N) G
  have hG₁_char : G₁ ∈ TauCeti.cuspFormCharSpace 2 (1 : (ZMod N)ˣ →* ℂˣ) := by
    have h1 := ((TauCeti.cuspFormCharSpaceOneEquiv N 2).symm G).property
    rwa [TauCeti.coe_cuspFormCharSpaceOneEquiv_symm_apply G] at h1
  let e := ratHeckeCosetEquiv N 𝔞 q hq
  have : Fintype (_root_.HilbertModular.HeckeCoset ℚ (Ideal.span {(N : 𝓞 ℚ)}) 𝔞 q) :=
    Fintype.ofEquiv _ e
  rw [_root_.HilbertModular.heckeOpApply_eq_sum, ← Equiv.sum_comp e, Fintype.sum_option]
  let w := posScale ((p : ℚ) * a) (mul_pos hp_pos ha) (z (Rat.castHom ℝ))
  let S : GL (Fin 2) ℝ := GeneralLinearGroup.mkOfDetNeZero !![(p : ℝ)⁻¹, 0; 0, (p : ℝ)⁻¹]
    (by rw [Matrix.det_fin_two]; simp [hp.ne_zero])
  have htoFun_a : g.toFun 𝔞 =
      fun u ↦ ((G₁ : ℍ → ℂ) ∣[(2 : ℤ)] GeneralLinearGroup.map (Rat.castHom ℝ) (diagPosGL a ha))
        (u (Rat.castHom ℝ)) := by
    funext u; rw [slash_two_diagPosGL, ratWeightTwoCuspForm_toFun_eq N g 𝔞 u]
    congr 1; · exact congrArg (Rat.cast : ℚ → ℂ) ha_eq
    · change g.toFun ⟨1, one_ne_zero⟩ (fun _ ↦ posScale (posGen 𝔞) (posGen_pos 𝔞) _) =
        g.toFun ⟨1, one_ne_zero⟩ (fun _ ↦ posScale a ha _)
      congr 1; funext _; ext; simp [posScale, ha_eq]
  have hinf_eq :
      _root_.HilbertModular.hilbertWeightTwoSlash (e none).rep.toGL (e none).rep.det_pos
        (g.toFun 𝔞) z =
      ((p : ℂ) * (a : ℂ)) * (((G₁ : ℍ → ℂ) ∣[(2 : ℤ)] HeckeRing.GL2.scaleRep p) w) := by
    change _root_.HilbertModular.hilbertWeightTwoSlash
      (_root_.HilbertModular.HeckeCoset.mk (ratHeckeMatInf N 𝔞 q)).rep.toGL _ (g.toFun 𝔞) z = _
    rw [_root_.HilbertModular.HeckeCoset.slash_rep_eq, htoFun_a, hilbertSlash_eq_classical_slash,
      ← SlashAction.slash_mul]
    have hM : GeneralLinearGroup.map (Rat.castHom ℝ) (diagPosGL a ha) *
        GeneralLinearGroup.map (Rat.castHom ℝ) (ratHeckeMatInf N 𝔞 q).toGL =
        S * (GeneralLinearGroup.map (algebraMap ℚ ℝ) (HeckeRing.GL2.scaleRep p) *
          GeneralLinearGroup.map (Rat.castHom ℝ)
            (diagPosGL ((p : ℚ) * a) (mul_pos hp_pos ha))) := by
      have hsc := HeckeRing.GL2.coe_scaleRep p hp.pos
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [S, diagPosGL, ratHeckeMatInf, hsc, Matrix.mul_apply, Fin.sum_univ_two, p]
      · field_simp [hpR]
    rw [hM, SlashAction.slash_mul,
      slash_two_scalar (G₁ : ℍ → ℂ) (p : ℝ)⁻¹ (inv_pos.mpr (Nat.cast_pos.mpr hp.pos)),
      SlashAction.slash_mul, slash_two_diagPosGL _ ((p : ℚ) * a) (mul_pos hp_pos ha),
      Rat.cast_mul, Rat.cast_natCast]; rfl
  have hfin_eq : ∀ b : Fin p,
      _root_.HilbertModular.hilbertWeightTwoSlash (e (some b)).rep.toGL (e (some b)).rep.det_pos
        (g.toFun 𝔞) z =
      ((p : ℂ) * (a : ℂ)) *
        (((G₁ : ℍ → ℂ) ∣[(2 : ℤ)] HeckeRing.GL2.upperTriRep p b) w) := fun b ↦ by
    change _root_.HilbertModular.hilbertWeightTwoSlash
      (_root_.HilbertModular.HeckeCoset.mk (ratHeckeMatFin N 𝔞 q b)).rep.toGL _ (g.toFun 𝔞) z = _
    rw [_root_.HilbertModular.HeckeCoset.slash_rep_eq, htoFun_a, hilbertSlash_eq_classical_slash,
      ← SlashAction.slash_mul]
    have hM : GeneralLinearGroup.map (Rat.castHom ℝ) (diagPosGL a ha) *
        GeneralLinearGroup.map (Rat.castHom ℝ) (ratHeckeMatFin N 𝔞 q b).toGL =
        S * (GeneralLinearGroup.map (algebraMap ℚ ℝ) (HeckeRing.GL2.upperTriRep p b) *
          GeneralLinearGroup.map (Rat.castHom ℝ)
            (diagPosGL ((p : ℚ) * a) (mul_pos hp_pos ha))) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [S, diagPosGL, ratHeckeMatFin, ha_eq, HeckeRing.GL2.coe_upperTriRep, Matrix.mul_apply,
          Fin.sum_univ_two, p]
      · dsimp [p] at hpR; field_simp [hpR]
      · dsimp [p] at hpR; field_simp [hpR, haR]
    rw [hM, SlashAction.slash_mul,
      slash_two_scalar (G₁ : ℍ → ℂ) (p : ℝ)⁻¹ (inv_pos.mpr (Nat.cast_pos.mpr hp.pos)),
      SlashAction.slash_mul, slash_two_diagPosGL _ ((p : ℚ) * a) (mul_pos hp_pos ha),
      Rat.cast_mul, Rat.cast_natCast]; rfl
  rw [hinf_eq]; simp_rw [hfin_eq]; rw [← Finset.mul_sum, ← mul_add]
  have hhecke := congrFun (HeckeRing.GL2.coe_heckeTCuspNat_prime 2 hp G₁) w
  have hdiam : TauCeti.diamondOpCuspNat 2 p G₁ = G₁ := by
    rw [TauCeti.diamondOpCuspNat_of_coprime 2 hcop]
    simpa using (TauCeti.mem_cuspFormCharSpace_iff 2 (1 : (ZMod N)ˣ →* ℂˣ) G₁).mp hG₁_char
      (ZMod.unitOfCoprime p hcop)
  rw [hdiam] at hhecke
  have hhecke' : (HeckeRing.GL2.heckeTCuspNat 2 p G₁) w =
      ((G₁ : ℍ → ℂ) ∣[(2 : ℤ)] HeckeRing.GL2.scaleRep p) w +
      ∑ b : Fin p, ((G₁ : ℍ → ℂ) ∣[(2 : ℤ)] HeckeRing.GL2.upperTriRep p b) w := by
    rw [hhecke, Pi.add_apply, HeckeRing.GL2.heckeSlashUpperTri_apply, add_comm]
  rw [← hhecke']; congr 1; congr 1; ext; simp [w, posScale, p]

/-- Over $\mathbb{Q}$ at level $(N)$, a weight-two Hilbert cusp form is a Hecke eigenform at a
good prime $q \nmid (N)$ with eigenvalue $\lambda$ if and only if its classical projection is an
eigenform of `HeckeRing.GL2.heckeTCuspNat 2 p` with eigenvalue $\lambda$. -/
theorem isHeckeEigenformAt_rat_iff (N : ℕ) [NeZero N]
    (q : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))
    (hq : ¬ q.asIdeal ∣ Ideal.span {(N : 𝓞 ℚ)}) (lam : ℂ)
    (g : _root_.HilbertModular.WeightTwoCuspForm ℚ (Ideal.span {(N : 𝓞 ℚ)}))
    [NeZero (Rat.HeightOneSpectrum.primesEquiv q : ℕ)] :
    _root_.HilbertModular.IsHeckeEigenformAt q hq lam g ↔
      HeckeRing.GL2.heckeTCuspNat 2 (Rat.HeightOneSpectrum.primesEquiv q : ℕ)
        (CuspForm.restrict (Gamma1_map_le_Gamma0_map N)
          (ratWeightTwoCuspFormToClassical N g)) =
      lam • CuspForm.restrict (Gamma1_map_le_Gamma0_map N)
        (ratWeightTwoCuspFormToClassical N g) := by
  let p : ℕ := Rat.HeightOneSpectrum.primesEquiv q
  have hp : p.Prime := (Rat.HeightOneSpectrum.primesEquiv q).prop
  have hp_pos : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp.pos
  have hpc : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rw [_root_.HilbertModular.isHeckeEigenformAt_iff]
  constructor
  · intro heig; ext τ
    let a : ℚ := (p : ℚ)⁻¹; have ha : 0 < a := inv_pos.mpr hp_pos
    let 𝔞 : {I : FractionalIdeal (𝓞 ℚ)⁰ ℚ // I ≠ 0} :=
      ⟨FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ a,
        (FractionalIdeal.spanSingleton_eq_zero_iff).not.mpr ha.ne'⟩
    have h1 := heig 𝔞 (fun _ ↦ τ)
    rw [heckeOpApply_rat_eq_classical N q hq g 𝔞 a ha rfl] at h1
    have hpa : ((Rat.HeightOneSpectrum.primesEquiv q : ℕ) : ℂ) * (a : ℂ) = 1 := by
      dsimp [a, p]; push_cast; exact mul_inv_cancel₀ hpc
    have hqa : FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ 1 =
        (q.asIdeal : FractionalIdeal (𝓞 ℚ)⁰ ℚ) * 𝔞.val := by
      rw [heightOneSpectrum_rat_asIdeal_eq_span q, FractionalIdeal.coeIdeal_span_singleton]
      change FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ 1 =
        FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ ((p : 𝓞 ℚ) : ℚ) *
          FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ (p : ℚ)⁻¹
      rw [← map_mul]; simp [hp_pos.ne']
    let q𝔞 : {I : FractionalIdeal (𝓞 ℚ)⁰ ℚ // I ≠ 0} :=
      ⟨(q.asIdeal : FractionalIdeal (𝓞 ℚ)⁰ ℚ) * 𝔞.val,
        mul_ne_zero (FractionalIdeal.coeIdeal_ne_zero.mpr q.ne_bot) 𝔞.property⟩
    have hq_gen : posGen q𝔞 = 1 := posGen_eq_of_spanSingleton zero_lt_one hqa
    rw [ratWeightTwoCuspForm_toFun_eq N g q𝔞 (fun _ ↦ τ)] at h1
    have hpa_im : 0 < (((Rat.HeightOneSpectrum.primesEquiv q : ℕ) : ℂ) * (a : ℂ) * (τ : ℂ)).im := by
      rw [hpa, one_mul]; exact τ.im_pos
    have hpt1 : UpperHalfPlane.mk
        (((Rat.HeightOneSpectrum.primesEquiv q : ℕ) : ℂ) * (a : ℂ) * (τ : ℂ)) hpa_im = τ := by
      ext; simp [hpa]
    have hpt2 : posScale (posGen q𝔞) (posGen_pos q𝔞) τ = τ := by ext; simp [hq_gen]
    rw [hpt1, hpa, one_mul, hpt2, hq_gen, Rat.cast_one, one_mul] at h1
    exact h1
  · intro heig 𝔞 z
    let a := posGen 𝔞; have ha := posGen_pos 𝔞
    rw [heckeOpApply_rat_eq_classical N q hq g 𝔞 a ha (spanSingleton_posGen 𝔞) z]
    have hqa : FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ ((p : ℚ) * a) =
        (q.asIdeal : FractionalIdeal (𝓞 ℚ)⁰ ℚ) * 𝔞.val := by
      rw [heightOneSpectrum_rat_asIdeal_eq_span q, FractionalIdeal.coeIdeal_span_singleton,
        ← spanSingleton_posGen 𝔞, ← map_mul]; simp [p, a]
    let q𝔞 : {I : FractionalIdeal (𝓞 ℚ)⁰ ℚ // I ≠ 0} :=
      ⟨(q.asIdeal : FractionalIdeal (𝓞 ℚ)⁰ ℚ) * 𝔞.val,
        mul_ne_zero (FractionalIdeal.coeIdeal_ne_zero.mpr q.ne_bot) 𝔞.property⟩
    have hq_gen : posGen q𝔞 = (p : ℚ) * a := posGen_eq_of_spanSingleton (mul_pos hp_pos ha) hqa
    rw [ratWeightTwoCuspForm_toFun_eq N g q𝔞 z]
    have heig_pt := congrFun (congrArg DFunLike.coe heig)
      (posScale ((p : ℚ) * a) (mul_pos hp_pos ha) (z (Rat.castHom ℝ)))
    have hpa_im : 0 < (((p : ℂ) * (a : ℂ)) * (z (Rat.castHom ℝ) : ℂ)).im := by
      have : (((p : ℂ) * (a : ℂ)) * (z (Rat.castHom ℝ) : ℂ)) =
          (posScale ((p : ℚ) * a) (mul_pos hp_pos ha) (z (Rat.castHom ℝ)) : ℂ) := by
        simp [posScale]
      rw [this]; exact (posScale ((p : ℚ) * a) (mul_pos hp_pos ha) (z (Rat.castHom ℝ))).im_pos
    have hpt1 : UpperHalfPlane.mk (((p : ℂ) * (a : ℂ)) * (z (Rat.castHom ℝ) : ℂ)) hpa_im =
        posScale ((p : ℚ) * a) (mul_pos hp_pos ha) (z (Rat.castHom ℝ)) := by ext; simp [posScale]
    have hpt2 : posScale (posGen q𝔞) (posGen_pos q𝔞) (z (Rat.castHom ℝ)) =
        posScale ((p : ℚ) * a) (mul_pos hp_pos ha) (z (Rat.castHom ℝ)) := by
      ext; simp [posScale, hq_gen]
    rw [hpt1, hpt2, hq_gen, heig_pt]
    change ((p : ℂ) * (a : ℂ)) * (lam * g.toFun ⟨1, one_ne_zero⟩ _) =
      lam * ((((p : ℚ) * a : ℚ) : ℂ) * g.toFun ⟨1, one_ne_zero⟩ _)
    push_cast; ring

private lemma ideal_rat_eq_span_nat (I : Ideal (𝓞 ℚ)) (hI : I ≠ ⊥) :
    ∃ M : ℕ, 0 < M ∧ I = Ideal.span {(M : 𝓞 ℚ)} := by
  let J : Ideal ℤ := I.map Rat.ringOfIntegersEquiv.toRingHom
  obtain ⟨k, hk⟩ := IsPrincipalIdealRing.principal J
  have hk_ne : k ≠ 0 := fun h0 ↦ hI ((Ideal.map_eq_bot_iff_of_injective
    Rat.ringOfIntegersEquiv.injective).mp
      (by change J = ⊥; rw [hk, h0, Ideal.span_singleton_eq_bot]))
  refine ⟨k.natAbs, Int.natAbs_pos.mpr hk_ne, ?_⟩
  have hJ' : J = Ideal.span {((k.natAbs : ℕ) : ℤ)} := by
    rw [hk, Ideal.span_singleton_eq_span_singleton]; exact Int.associated_natAbs k
  have hback : I = J.map Rat.ringOfIntegersEquiv.symm.toRingHom := by
    dsimp [J]; rw [Ideal.map_map]; convert (Ideal.map_id I).symm; ext x; simp
  rw [hback, hJ', Ideal.map_span, Set.image_singleton]; congr 1; ext x; simp

/-- Every Hilbert oldform over $\mathbb{Q}$ of level $(N)$ projects under
`PaperLib.HilbertModular.ratWeightTwoCuspFormToClassical` (restricted to $\Gamma_1(N)$) into
the classical oldform subspace `TauCeti.cuspFormsOld N 2`. -/
theorem ratWeightTwoCuspFormToClassical_mem_cuspFormsOld (N : ℕ) [NeZero N]
    {g : _root_.HilbertModular.WeightTwoCuspForm ℚ (Ideal.span {(N : 𝓞 ℚ)})}
    (hg : g ∈ _root_.HilbertModular.oldformSubmodule ℚ (Ideal.span {(N : 𝓞 ℚ)})) :
    CuspForm.restrict (Gamma1_map_le_Gamma0_map N) (ratWeightTwoCuspFormToClassical N g) ∈
      TauCeti.cuspFormsOld N 2 := by
  let Φ : _root_.HilbertModular.WeightTwoCuspForm ℚ (Ideal.span {(N : 𝓞 ℚ)}) →ₗ[ℂ]
      CuspForm ((Gamma1 N).map (mapGL ℝ)) 2 :=
    (CuspForm.restrictₗ 2 ℂ (Gamma1_map_le_Gamma0_map N)).comp (ratWeightTwoCuspFormToClassical N)
  have hle : _root_.HilbertModular.oldformSubmodule ℚ (Ideal.span {(N : 𝓞 ℚ)}) ≤
      (TauCeti.cuspFormsOld N 2).comap Φ := by
    rw [_root_.HilbertModular.oldformSubmodule_def]
    refine iSup_le fun ⟨m, hm_ne, hm_dvd, hm_ne_n⟩ ↦ iSup_le fun ⟨d, hd_ne, hdm_dvd⟩ ↦ ?_
    rintro _ ⟨h, rfl⟩
    obtain ⟨M, hM_pos, rfl⟩ := ideal_rat_eq_span_nat m hm_ne
    obtain ⟨D, hD_pos, rfl⟩ := ideal_rat_eq_span_nat d hd_ne
    have : NeZero M := ⟨hM_pos.ne'⟩; have : NeZero D := ⟨hD_pos.ne'⟩
    have hDM_dvd : D * M ∣ N := (span_nat_dvd_span_nat_iff (D * M) N).mp (by
      simpa [Ideal.span_singleton_mul_span_singleton] using hdm_dvd)
    have hLR_mem := TauCeti.levelRaise_mem_cuspFormsOld (M := M) (d := D) (N := N) hDM_dvd
      (fun hEq ↦ hm_ne_n (by rw [hEq])) 2
      (CuspForm.restrict (Gamma1_map_le_Gamma0_map M) (ratWeightTwoCuspFormToClassical M h))
    have hEq_smul : Φ (_root_.HilbertModular.degeneracyLift hm_ne hd_ne hdm_dvd h) =
        (D : ℂ) • TauCeti.CuspForm.levelRaise D
          (TauCeti.Gamma1_map_le_conjAct_scaleGL_of_dvd hDM_dvd)
          (CuspForm.restrict (Gamma1_map_le_Gamma0_map M)
            (ratWeightTwoCuspFormToClassical M h)) := by
      ext τ
      rw [LinearMap.comp_apply, CuspForm.restrictₗ_apply, CuspForm.coe_restrict,
        ratWeightTwoCuspFormToClassical_apply, _root_.HilbertModular.degeneracyLift_apply,
        smul_apply, smul_eq_mul, TauCeti.CuspForm.levelRaise_apply,
        ratWeightTwoCuspForm_toFun_eq M h]
      let d1 : {I : FractionalIdeal (𝓞 ℚ)⁰ ℚ // I ≠ 0} :=
        ⟨((Ideal.span {(D : 𝓞 ℚ)} : Ideal (𝓞 ℚ)) : FractionalIdeal (𝓞 ℚ)⁰ ℚ) * 1,
          mul_ne_zero (FractionalIdeal.coeIdeal_ne_zero.mpr hd_ne) one_ne_zero⟩
      have hD_span : FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ (D : ℚ) = d1.val := by
        dsimp [d1]; rw [mul_one, FractionalIdeal.coeIdeal_span_singleton]; simp
      have hD_gen : posGen d1 = (D : ℚ) :=
        posGen_eq_of_spanSingleton (Nat.cast_pos.mpr hD_pos) hD_span
      congr 1; · rw [hD_gen, Rat.cast_natCast]
      · change h.toFun ⟨1, one_ne_zero⟩ (fun _ ↦ posScale (posGen d1) (posGen_pos d1) τ) =
          h.toFun ⟨1, one_ne_zero⟩ (fun _ ↦ TauCeti.scaleGL D • τ)
        congr 1; funext _; ext
        rw [coe_posScale, UpperHalfPlane.coe_smul_of_det_pos (by
          rw [show (TauCeti.scaleGL D).det.val = (D : ℝ) by
            simp [TauCeti.coe_scaleGL, Matrix.det_fin_two]]
          exact Nat.cast_pos.mpr hD_pos)]
        simp [UpperHalfPlane.num, UpperHalfPlane.denom, TauCeti.coe_scaleGL, hD_gen]
    rw [Submodule.mem_comap, hEq_smul]
    exact (TauCeti.cuspFormsOld N 2).smul_mem (D : ℂ) hLR_mem
  have hmem := hle hg; simpa [Φ] using hmem

end PaperLib.HilbertModular
