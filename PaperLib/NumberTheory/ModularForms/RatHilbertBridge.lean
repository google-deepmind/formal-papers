module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.NumberTheory.ModularForms.Basic
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import PaperLib.NumberTheory.ModularForms.HilbertNewform

import PaperLib.Meta.Megatheorem
import PaperLib.NumberTheory.Langlands.NewformConductorInterop.AtkinLehnerNewform
import PaperLib.NumberTheory.ModularForms.DimensionTrace.AtkinLehnerLi
import PaperLib.NumberTheory.ModularForms.Gamma0Dimension
import PaperLib.NumberTheory.ModularForms.HeckeCoordinates
import PaperLib.NumberTheory.ModularForms.RatEllipticConductor
import PaperLib.NumberTheory.ModularForms.RatHilbertHecke
import PaperLib.NumberTheory.ModularityLifting.EllipticModularityCorollaries
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Index
import TauCeti.NumberTheory.ModularForms.QExpansion.Basic
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# Equivalence of Rational Hilbert Cusp Forms with $\Gamma_0(N)$ and Rational Hilbert Modularity

This module bridges weight-two Hilbert cusp forms and newforms over $\mathbb{Q}$ at nonzero
principal level $(N) \subseteq \mathcal{O}_{\mathbb{Q}}$ with classical weight-two cusp forms on
$\Gamma_0(N)$:

1. **Linear equivalence (`PaperLib.HilbertModular.ratCuspFormEquivGamma0`)**: constructs a
   $\mathbb{C}$-linear isomorphism between `HilbertModular.WeightTwoCuspForm ℚ (Ideal.span {(N)})`
   and `CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2` under
   standard Lean axioms, sending $f$ to $\tau \mapsto f_{(1)}(\sigma \mapsto \tau)$ with inverse
   $F \mapsto (\mathfrak{a}, z \mapsto q_{\mathfrak{a}} F(q_{\mathfrak{a}} z(\iota_{\mathbb{Q}})))$
   where $q_{\mathfrak{a}} > 0$ is the unique positive rational generator of $\mathfrak{a}$.
2. **Genus-zero vanishing**: deduces `Subsingleton` of weight-two rational Hilbert cusp forms and
   `IsEmpty` of weight-two rational Hilbert newforms whenever $\dim_{\mathbb{C}} S_2(\Gamma_0(N))
   = 0$ (`PaperLib.HilbertModular.subsingleton_weightTwoCuspForm_rat_of_finrank_eq_zero`,
   `PaperLib.HilbertModular.isEmpty_newform_rat_of_finrank_eq_zero`), and proves emptiness at
   genus-zero levels $N = 2$ and $N = 6$ (`PaperLib.HilbertModular.isEmpty_newform_rat_two`,
   `PaperLib.HilbertModular.isEmpty_newform_rat_six`) under standard Lean axioms via
   `CuspForm.finrank_Gamma0_le`.
3. **Hilbert modularity over $\mathbb{Q}$ (`PaperLib.HilbertModular.isHilbertModular_rat`)**:
   deduces `E.IsHilbertModular ℚ` for every elliptic curve $E/\mathbb{Q}$ as a
   `@[megatheorem_corollary]` of `WeierstrassCurve.isModular_at_conductor`, transporting the
   conductor-level classical newform across `ratCuspFormEquivGamma0` and verifying normalization,
   Hecke eigenform equations, oldform exclusion, strict newness via Atkin–Lehner–Li, Hasse bounds,
   and bad-prime eigenvalues.

## Main declarations

- `PaperLib.HilbertModular.ratCuspFormEquivGamma0`
- `PaperLib.HilbertModular.subsingleton_weightTwoCuspForm_rat_of_finrank_eq_zero`
- `PaperLib.HilbertModular.isEmpty_newform_rat_of_finrank_eq_zero`
- `PaperLib.HilbertModular.isEmpty_newform_rat_two`
- `PaperLib.HilbertModular.isEmpty_newform_rat_six`
- `PaperLib.HilbertModular.isHilbertModular_rat`

## References

- C. Breuil, B. Conrad, F. Diamond, and R. Taylor, *On the modularity of elliptic curves over
  $\mathbb{Q}$: Wild 3-adic exercises*, J. Amer. Math. Soc. 14 (2001), 843–939.
  DOI: `10.1090/s0894-0347-01-00370-8`.
- H. Carayol, *Sur les représentations $\ell$-adiques associées aux formes modulaires de Hilbert*,
  Ann. Sci. École Norm. Sup. (4) 19 (1986), 409–468. DOI: `10.24033/asens.1512`.
- F. Diamond and J. Shurman, *A First Course in Modular Forms*, Graduate Texts in Mathematics 228,
  Springer, 2005. DOI: `10.1007/b138781`.
- E. Freitag, *Hilbert Modular Forms*, Springer-Verlag, Berlin, 1990.
  DOI: `10.1007/978-3-662-02638-0`.
- H. Hida, *Hilbert Modular Forms and Iwasawa Theory*, Oxford University Press, 2006.
  DOI: `10.1093/acprof:oso/9780198571025.001.0001`.
- T. Miyake, *Modular Forms*, Springer-Verlag, Berlin, 1989. DOI: `10.1007/3-540-29593-3`.
- A. Wiles, *Modular elliptic curves and Fermat's Last Theorem*, Ann. of Math. 141 (1995),
  443–551. DOI: `10.2307/2118559`.
-/

public section

open scoped NumberField nonZeroDivisors MatrixGroups ModularForm

namespace PaperLib.HilbertModular

section RatCuspFormEquiv

private lemma rat_realEmbedding_unique (σ : ℚ →+* ℝ) : σ = Rat.castHom ℝ := by
  ext q; simp

private lemma ratCastHom_apply (q : ℚ) : (Rat.castHom ℝ) q = (q : ℝ) := rfl

private lemma rat_ofReal_ratCast (q : ℚ) : (((Rat.castHom ℝ) q : ℝ) : ℂ) = (q : ℂ) := by
  rw [ratCastHom_apply, Complex.ofReal_ratCast]

private lemma rat_ringOfIntegers_coe (r : 𝓞 ℚ) : (r : ℚ) = (Rat.ringOfIntegersEquiv r : ℚ) := by
  have hr : r = (Rat.ringOfIntegersEquiv r : 𝓞 ℚ) :=
    Rat.ringOfIntegersEquiv.injective (map_intCast Rat.ringOfIntegersEquiv _).symm
  conv_lhs => rw [hr]
  exact map_intCast (algebraMap (𝓞 ℚ) ℚ) (Rat.ringOfIntegersEquiv r)

private lemma rat_mem_one_iff (x : ℚ) :
    x ∈ (1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ) ↔ ∃ k : ℤ, (k : ℚ) = x := by
  rw [FractionalIdeal.mem_one_iff (𝓞 ℚ)⁰]
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨Rat.ringOfIntegersEquiv r, (rat_ringOfIntegers_coe r).symm⟩
  · rintro ⟨k, rfl⟩
    exact ⟨(k : 𝓞 ℚ), map_intCast (algebraMap (𝓞 ℚ) ℚ) k⟩

private lemma rat_mem_spanSingleton_iff {q x : ℚ} (_hq : q ≠ 0) :
    x ∈ FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ q ↔ ∃ k : ℤ, (k : ℚ) * q = x := by
  rw [FractionalIdeal.mem_spanSingleton]
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨Rat.ringOfIntegersEquiv r, ?_⟩
    rw [Algebra.smul_def] at hr
    rwa [← rat_ringOfIntegers_coe r]
  · rintro ⟨k, hk⟩
    refine ⟨(k : 𝓞 ℚ), ?_⟩
    rw [Algebra.smul_def, map_intCast]
    exact hk

private lemma rat_spanSingleton_pos_unique {q₁ q₂ : ℚ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (h : FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ q₁ = FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ q₂) :
    q₁ = q₂ := by
  let 𝔞 : {I : FractionalIdeal (𝓞 ℚ)⁰ ℚ // I ≠ 0} :=
    ⟨FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ q₁,
      (FractionalIdeal.spanSingleton_eq_zero_iff).not.mpr hq₁.ne'⟩
  rw [← ratFractionalIdealPosGen_eq_of_span (𝔞 := 𝔞) hq₁ rfl,
    ratFractionalIdealPosGen_eq_of_span (𝔞 := 𝔞) hq₂ h.symm]

private lemma gl_rat_map_det_pos (g : GL (Fin 2) ℚ)
    (hg : ∀ σ : ℚ →+* ℝ, 0 < σ (Matrix.det g.val)) :
    0 < (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) g).det.val := by
  rw [Matrix.GeneralLinearGroup.map_det, Units.coe_map, RingHom.toMonoidHom_mk,
    Matrix.GeneralLinearGroup.val_det_apply]
  exact hg (Rat.castHom ℝ)

private lemma gl_rat_map_entry (g : GL (Fin 2) ℚ) (i j : Fin 2) :
    (((Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) g).val i j : ℝ) : ℂ) = (g.val i j : ℂ) := by
  simp [Matrix.GeneralLinearGroup.map_apply]

private lemma sl_mapGL_real_entry (γ : SL(2, ℤ)) (i j : Fin 2) :
    (((Matrix.SpecialLinearGroup.mapGL ℝ γ).val i j : ℝ) : ℂ) = (γ i j : ℂ) := by
  simp [Matrix.SpecialLinearGroup.mapGL_coe_matrix]

private lemma sigma_sl2z_eq_refl (γ : SL(2, ℤ)) :
    UpperHalfPlane.σ (Matrix.SpecialLinearGroup.mapGL ℝ γ) = ContinuousAlgEquiv.refl ℝ ℂ := by
  rw [UpperHalfPlane.σ, ite_eq_left_iff]
  intro hnot
  exact absurd (by simp : 0 < (Matrix.SpecialLinearGroup.mapGL ℝ γ).det.val) hnot

private lemma rat_hilbertWeightTwoSlash_eq_slash {N : ℕ}
    (f : _root_.HilbertModular.WeightTwoCuspForm ℚ (Ideal.span {(N : 𝓞 ℚ)}))
    (γ : SL(2, ℤ)) (τ : UpperHalfPlane) :
    ((fun τ : UpperHalfPlane ↦ f.toFun ⟨1, one_ne_zero⟩ (fun _ ↦ τ)) ∣[(2 : ℤ)]
        Matrix.SpecialLinearGroup.mapGL ℝ γ) τ =
      _root_.HilbertModular.hilbertWeightTwoSlash (Matrix.SpecialLinearGroup.mapGL ℚ γ)
        (fun σ ↦ by
          rw [Matrix.SpecialLinearGroup.mapGL_coe_matrix]
          change 0 < σ ((Int.castRingHom ℚ).mapMatrix γ.val).det
          rw [← RingHom.map_det, γ.det_coe, map_one, map_one]; exact zero_lt_one)
        (f.toFun ⟨1, one_ne_zero⟩) (fun _ ↦ τ) := by
  let γℚ : GL (Fin 2) ℚ := Matrix.SpecialLinearGroup.mapGL ℚ γ
  have hγℚ_det : Matrix.det γℚ.val = 1 := by
    rw [show γℚ = Matrix.SpecialLinearGroup.mapGL ℚ γ from rfl,
      Matrix.SpecialLinearGroup.mapGL_coe_matrix]
    change ((Int.castRingHom ℚ).mapMatrix γ.val).det = 1
    rw [← RingHom.map_det, γ.det_coe, map_one]
  have hσ_eq : ∀ σ : ℚ →+* ℝ,
      Matrix.GeneralLinearGroup.map σ γℚ = Matrix.SpecialLinearGroup.mapGL ℝ γ := fun σ ↦ by
    rw [rat_realEmbedding_unique σ]; ext i j
    simp [γℚ, Matrix.SpecialLinearGroup.mapGL_coe_matrix]
  have hprod_eq :
      (∏ σ : ℚ →+* ℝ,
        ((σ (Matrix.det γℚ.val) : ℂ) *
          (((σ (γℚ.val 1 0) : ℂ) * (τ : ℂ) + (σ (γℚ.val 1 1) : ℂ))⁻¹) ^ 2)) =
        ((UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ : ℂ)) ^ (-2 : ℤ) := by
    have : Unique (ℚ →+* ℝ) := ⟨⟨Rat.castHom ℝ⟩, rat_realEmbedding_unique⟩
    rw [Fintype.prod_unique, rat_realEmbedding_unique default]
    have h10' : (Rat.castHom ℝ) (γℚ.val 1 0) = (γ 1 0 : ℝ) := by
      simp [γℚ, Matrix.SpecialLinearGroup.mapGL_coe_matrix]
    have h11' : (Rat.castHom ℝ) (γℚ.val 1 1) = (γ 1 1 : ℝ) := by
      simp [γℚ, Matrix.SpecialLinearGroup.mapGL_coe_matrix]
    rw [hγℚ_det, map_one, Complex.ofReal_one, one_mul, h10', h11']
    simp [UpperHalfPlane.denom, zpow_neg, inv_pow, Matrix.SpecialLinearGroup.mapGL_coe_matrix]
  rw [ModularForm.slash_apply, sigma_sl2z_eq_refl, ContinuousAlgEquiv.refl_apply,
    show (Matrix.SpecialLinearGroup.mapGL ℝ γ).det.val = 1 by simp]
  simp only [abs_one, Complex.ofReal_one, one_zpow, mul_one]
  rw [mul_comm, _root_.HilbertModular.hilbertWeightTwoSlash_apply, hprod_eq]
  congr 2; funext σ; congr 1; exact (hσ_eq σ).symm

private lemma rat_slash_invariant_gamma0 {N : ℕ}
    (f : _root_.HilbertModular.WeightTwoCuspForm ℚ (Ideal.span {(N : 𝓞 ℚ)}))
    {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 N) :
    (fun τ : UpperHalfPlane ↦ f.toFun ⟨1, one_ne_zero⟩ (fun _ ↦ τ)) ∣[(2 : ℤ)]
        Matrix.SpecialLinearGroup.mapGL ℝ γ =
      fun τ : UpperHalfPlane ↦ f.toFun ⟨1, one_ne_zero⟩ (fun _ ↦ τ) := by
  let γℚ : GL (Fin 2) ℚ := Matrix.SpecialLinearGroup.mapGL ℚ γ
  have hγℚ_det : Matrix.det γℚ.val = 1 := by
    rw [show γℚ = Matrix.SpecialLinearGroup.mapGL ℚ γ from rfl,
      Matrix.SpecialLinearGroup.mapGL_coe_matrix]
    change ((Int.castRingHom ℚ).mapMatrix γ.val).det = 1
    rw [← RingHom.map_det, γ.det_coe, map_one]
  have hγℚ_pos : ∀ σ : ℚ →+* ℝ, 0 < σ (Matrix.det γℚ.val) := fun σ ↦ by
    rw [hγℚ_det, map_one]; exact zero_lt_one
  have hmem_int : ∀ z : ℤ, (z : ℚ) ∈ (1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ) := fun z ↦
    (rat_mem_one_iff (z : ℚ)).mpr ⟨z, rfl⟩
  have h00 : γℚ.val 0 0 ∈ (⟨1, one_ne_zero⟩ : {I : FractionalIdeal (𝓞 ℚ)⁰ ℚ // I ≠ 0}).val⁻¹ := by
    rw [inv_one]; simpa [γℚ, Matrix.SpecialLinearGroup.mapGL_coe_matrix] using hmem_int (γ 0 0)
  have h01 : γℚ.val 0 1 ∈ ((1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ) * 1)⁻¹ := by
    rw [mul_one, inv_one]
    simpa [γℚ, Matrix.SpecialLinearGroup.mapGL_coe_matrix] using hmem_int (γ 0 1)
  have h10 : γℚ.val 1 0 ∈
      ((Ideal.span {(N : 𝓞 ℚ)} : Ideal (𝓞 ℚ)) : FractionalIdeal (𝓞 ℚ)⁰ ℚ) *
        (1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ)⁻¹ * 1 := by
    rw [inv_one, mul_one, mul_one, FractionalIdeal.coeIdeal_span_singleton]
    have hdvd : (N : ℤ) ∣ γ 1 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 0) N).mp (CongruenceSubgroup.Gamma0_mem.mp hγ)
    obtain ⟨k, hk⟩ := hdvd
    rw [FractionalIdeal.mem_spanSingleton]
    refine ⟨(k : 𝓞 ℚ), ?_⟩
    have h10_eq : γℚ.val 1 0 = ((γ 1 0 : ℤ) : ℚ) := by
      simp [γℚ, Matrix.SpecialLinearGroup.mapGL_coe_matrix]
    rw [h10_eq, hk, Algebra.smul_def, map_intCast, map_natCast]; push_cast; ring
  have h11 : γℚ.val 1 1 ∈ (1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ)⁻¹ * 1 * 1⁻¹ := by
    rw [inv_one, mul_one, mul_one]
    simpa [γℚ, Matrix.SpecialLinearGroup.mapGL_coe_matrix] using hmem_int (γ 1 1)
  have hdet : FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ (Matrix.det γℚ.val) =
      (1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ)⁻¹ * (1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ)⁻¹ * 1 * 1⁻¹ := by
    rw [hγℚ_det, map_one, inv_one, mul_one, mul_one, mul_one]
  ext τ
  rw [rat_hilbertWeightTwoSlash_eq_slash f γ τ]
  exact (f.slash_invariant' ⟨1, one_ne_zero⟩ ⟨1, one_ne_zero⟩ ⟨1, one_ne_zero⟩
    γℚ hγℚ_pos h00 h01 h10 h11 hdet (fun _ ↦ τ)).symm

private noncomputable def ratToGamma0 {N : ℕ} [NeZero N]
    (f : _root_.HilbertModular.WeightTwoCuspForm ℚ (Ideal.span {(N : 𝓞 ℚ)})) :
    CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2 where
  toFun τ := f.toFun ⟨1, one_ne_zero⟩ (fun _ ↦ τ)
  slash_action_eq' g hg := by
    rcases hg with ⟨γ, hγ, rfl⟩
    exact rat_slash_invariant_gamma0 f hγ
  holo' := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    let constMap : ℂ →L[ℂ] ((ℚ →+* ℝ) → ℂ) :=
      ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℂ ℂ
    refine (f.holomorphic' ⟨1, one_ne_zero⟩).comp constMap.differentiable.differentiableOn ?_
    intro z hz
    rw [_root_.HilbertModular.mem_upperHalfProd_iff]
    intro σ
    simpa [constMap] using Set.mem_ofPred_eq.mp hz
  zero_at_cusps' := by
    intro c hc
    have hc_sl : IsCusp c 𝒮ℒ :=
      (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z
        (𝒢 := (CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ))).mp hc
    obtain ⟨γ, rfl⟩ := isCusp_SL2Z_iff'.mp hc_sl
    rw [OnePoint.isZeroAt_iff
      (rfl : Matrix.SpecialLinearGroup.mapGL ℝ γ • (OnePoint.infty : OnePoint ℝ) = _),
      UpperHalfPlane.isZeroAtImInfty_iff]
    intro ε hε
    let γℚ : GL (Fin 2) ℚ := Matrix.SpecialLinearGroup.mapGL ℚ γ
    have hγℚ_pos : ∀ σ : ℚ →+* ℝ, 0 < σ (Matrix.det γℚ.val) := fun σ ↦ by
      rw [show γℚ = Matrix.SpecialLinearGroup.mapGL ℚ γ from rfl,
        Matrix.SpecialLinearGroup.mapGL_coe_matrix]
      change 0 < σ ((Int.castRingHom ℚ).mapMatrix γ.val).det
      rw [← RingHom.map_det, γ.det_coe, map_one, map_one]; exact zero_lt_one
    obtain ⟨A, hA⟩ := f.cuspidal' ⟨1, one_ne_zero⟩ γℚ hγℚ_pos ε hε
    refine ⟨A, fun τ hτ ↦ ?_⟩
    rw [rat_hilbertWeightTwoSlash_eq_slash f γ τ]
    exact hA (fun _ ↦ τ) (fun _ ↦ hτ)

private lemma rat_pos_smul_im_pos {q : ℚ} (hq : 0 < q) (τ : UpperHalfPlane) :
    0 < ((q : ℂ) * (τ : ℂ)).im := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have him : ((q : ℂ) * (τ : ℂ)).im = (q : ℝ) * τ.im := by
    rw [show (q : ℂ) = ((q : ℝ) : ℂ) by norm_cast, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]; rfl
  rw [him]
  exact mul_pos hqR τ.im_pos

private noncomputable def scaleUHP {q : ℚ} (hq : 0 < q) (τ : UpperHalfPlane) : UpperHalfPlane :=
  ⟨(q : ℂ) * (τ : ℂ), rat_pos_smul_im_pos hq τ⟩

private lemma scaleUHP_coe {q : ℚ} (hq : 0 < q) (τ : UpperHalfPlane) :
    ((scaleUHP hq τ : UpperHalfPlane) : ℂ) = (q : ℂ) * (τ : ℂ) := rfl

private noncomputable def gamma0ToRat {N : ℕ} [NeZero N]
    (F : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) :
    _root_.HilbertModular.WeightTwoCuspForm ℚ (Ideal.span {(N : 𝓞 ℚ)}) where
  toFun 𝔞 z := (ratFractionalIdealPosGen 𝔞 : ℂ) *
    F (scaleUHP (ratFractionalIdealPosGen_pos 𝔞) (z (Rat.castHom ℝ)))
  holomorphic' 𝔞 := by
    let q := ratFractionalIdealPosGen 𝔞
    have hq_pos : 0 < q := ratFractionalIdealPosGen_pos 𝔞
    let L : ((ℚ →+* ℝ) → ℂ) →L[ℂ] ℂ :=
      (q : ℂ) • ContinuousLinearMap.proj (R := ℂ) (Rat.castHom ℝ)
    have hL_im : ∀ w : (ℚ →+* ℝ) → ℂ, (L w).im = (q : ℝ) * (w (Rat.castHom ℝ)).im := fun w ↦ by
      have hLw_eq : L w = (q : ℂ) * w (Rat.castHom ℝ) := rfl
      rw [hLw_eq, show (q : ℂ) = ((q : ℝ) : ℂ) by norm_cast, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
    have hF_holo : DifferentiableOn ℂ (F ∘ UpperHalfPlane.ofComplex) {w : ℂ | 0 < w.im} :=
      UpperHalfPlane.mdifferentiable_iff.mp F.holo'
    have hcomp : DifferentiableOn ℂ ((F ∘ UpperHalfPlane.ofComplex) ∘ L)
        (_root_.HilbertModular.upperHalfProd ℚ) := by
      refine hF_holo.comp L.differentiable.differentiableOn fun w hw ↦ ?_
      have hw' : 0 < (w (Rat.castHom ℝ)).im :=
        (_root_.HilbertModular.mem_upperHalfProd_iff.mp hw) (Rat.castHom ℝ)
      have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
      change 0 < (L w).im; rw [hL_im w]; exact mul_pos hqR hw'
    refine (hcomp.const_mul (q : ℂ)).congr fun w hw ↦ ?_
    have hw' : 0 < (w (Rat.castHom ℝ)).im :=
      (_root_.HilbertModular.mem_upperHalfProd_iff.mp hw) (Rat.castHom ℝ)
    have hLw : 0 < (L w).im := by
      have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
      rw [hL_im w]; exact mul_pos hqR hw'
    simp only [Function.comp_apply]
    have hpt : scaleUHP (ratFractionalIdealPosGen_pos 𝔞)
        (UpperHalfPlane.ofComplex (w (Rat.castHom ℝ))) = UpperHalfPlane.ofComplex (L w) := by
      apply UpperHalfPlane.ext
      rw [scaleUHP_coe, UpperHalfPlane.ofComplex_apply_of_im_pos hw',
        UpperHalfPlane.ofComplex_apply_of_im_pos hLw]
      rfl
    rw [hpt]
  slash_invariant' 𝔞 𝔞' 𝔠 g hg h00 h01 h10 h11 hdet z := by
    let qa := ratFractionalIdealPosGen 𝔞
    let qa' := ratFractionalIdealPosGen 𝔞'
    let qc := ratFractionalIdealPosGen 𝔠
    have hqa : 0 < qa := ratFractionalIdealPosGen_pos 𝔞
    have hqa' : 0 < qa' := ratFractionalIdealPosGen_pos 𝔞'
    have hqc : 0 < qc := ratFractionalIdealPosGen_pos 𝔠
    have hqa_ne : qa ≠ 0 := hqa.ne'
    have hqa'_ne : qa' ≠ 0 := hqa'.ne'
    have hqc_ne : qc ≠ 0 := hqc.ne'
    have ha_span : 𝔞.val = FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ qa :=
      (ratFractionalIdealPosGen_span 𝔞).symm
    have ha'_span : 𝔞'.val = FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ qa' :=
      (ratFractionalIdealPosGen_span 𝔞').symm
    have hc_span : 𝔠.val = FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ qc :=
      (ratFractionalIdealPosGen_span 𝔠).symm
    have hdet_val : Matrix.det g.val = qc⁻¹ * qc⁻¹ * qa * qa'⁻¹ := by
      have hg_pos : 0 < Matrix.det g.val := by
        have h1 : (0 : ℝ) < ((Matrix.det g.val : ℚ) : ℝ) := hg (Rat.castHom ℝ)
        exact_mod_cast h1
      apply rat_spanSingleton_pos_unique hg_pos (by positivity)
      rw [hdet, ha_span, ha'_span, hc_span]; simp [map_mul, map_inv₀]
    obtain ⟨m00, hm00⟩ : ∃ m : ℤ, (m : ℚ) = qc * g.val 0 0 := by
      rw [hc_span, ← map_inv₀, rat_mem_spanSingleton_iff (inv_ne_zero hqc_ne)] at h00
      obtain ⟨m, hm⟩ := h00; exact ⟨m, by rw [← hm]; field_simp⟩
    obtain ⟨m01, hm01⟩ : ∃ m : ℤ, (m : ℚ) = qc * qa' * g.val 0 1 := by
      rw [hc_span, ha'_span, ← map_mul, ← map_inv₀,
        rat_mem_spanSingleton_iff (inv_ne_zero (mul_ne_zero hqc_ne hqa'_ne))] at h01
      obtain ⟨m, hm⟩ := h01; exact ⟨m, by rw [← hm]; field_simp⟩
    obtain ⟨k10, hk10⟩ : ∃ k : ℤ, (k : ℚ) * (N : ℚ) = qc * qa⁻¹ * g.val 1 0 := by
      have hN_span : ((Ideal.span {(N : 𝓞 ℚ)} : Ideal (𝓞 ℚ)) : FractionalIdeal (𝓞 ℚ)⁰ ℚ) =
          FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ (N : ℚ) := by
        rw [FractionalIdeal.coeIdeal_span_singleton]; simp
      rw [hN_span, hc_span, ha_span, ← map_inv₀, ← map_mul, ← map_mul,
        rat_mem_spanSingleton_iff (mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne N))
          (inv_ne_zero hqc_ne)) hqa_ne)] at h10
      obtain ⟨k, hk⟩ := h10; exact ⟨k, by rw [← hk]; field_simp⟩
    obtain ⟨m11, hm11⟩ : ∃ m : ℤ, (m : ℚ) = qc * qa⁻¹ * qa' * g.val 1 1 := by
      rw [hc_span, ha_span, ha'_span, ← map_inv₀, ← map_inv₀, ← map_mul, ← map_mul,
        rat_mem_spanSingleton_iff (mul_ne_zero (mul_ne_zero (inv_ne_zero hqc_ne) hqa_ne)
          (inv_ne_zero hqa'_ne))] at h11
      obtain ⟨m, hm⟩ := h11; exact ⟨m, by rw [← hm]; field_simp⟩
    let m10 : ℤ := k10 * (N : ℤ)
    have hm10 : (m10 : ℚ) = qc * qa⁻¹ * g.val 1 0 := by dsimp only [m10]; push_cast; exact hk10
    have hdetγ : m00 * m11 - m01 * m10 = 1 := by
      have hq : ((m00 * m11 - m01 * m10 : ℤ) : ℚ) = 1 := by
        push_cast; rw [hm00, hm01, hm10, hm11]
        have hdet_exp : g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 =
            qc⁻¹ * qc⁻¹ * qa * qa'⁻¹ := by
          rw [← Matrix.det_fin_two, hdet_val]
        calc
          qc * g.val 0 0 * (qc * qa⁻¹ * qa' * g.val 1 1) -
              qc * qa' * g.val 0 1 * (qc * qa⁻¹ * g.val 1 0) =
              qc ^ 2 * qa⁻¹ * qa' * (g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0) := by ring
          _ = qc ^ 2 * qa⁻¹ * qa' * (qc⁻¹ * qc⁻¹ * qa * qa'⁻¹) := by rw [hdet_exp]
          _ = 1 := by field_simp
      exact_mod_cast hq
    let γ : SL(2, ℤ) :=
      ⟨Matrix.of fun i j : Fin 2 ↦
        match i, j with | 0, 0 => m00 | 0, 1 => m01 | 1, 0 => m10 | 1, 1 => m11,
        by rw [Matrix.det_fin_two]; exact hdetγ⟩
    have hγ_mem : γ ∈ CongruenceSubgroup.Gamma0 N := by
      rw [CongruenceSubgroup.Gamma0_mem]; change ((k10 * (N : ℤ) : ℤ) : ZMod N) = 0; simp
    have hF_inv := congrFun (F.slash_action_eq' (Matrix.SpecialLinearGroup.mapGL ℝ γ)
      ⟨γ, hγ_mem, rfl⟩) (scaleUHP hqa' (z (Rat.castHom ℝ)))
    let τ : UpperHalfPlane := z (Rat.castHom ℝ)
    let gℝ : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) g
    have hγ_entries :
        ((Matrix.SpecialLinearGroup.mapGL ℝ γ).val 0 0 : ℂ) = (m00 : ℂ) ∧
        ((Matrix.SpecialLinearGroup.mapGL ℝ γ).val 0 1 : ℂ) = (m01 : ℂ) ∧
        ((Matrix.SpecialLinearGroup.mapGL ℝ γ).val 1 0 : ℂ) = (m10 : ℂ) ∧
        ((Matrix.SpecialLinearGroup.mapGL ℝ γ).val 1 1 : ℂ) = (m11 : ℂ) :=
      ⟨sl_mapGL_real_entry γ 0 0, sl_mapGL_real_entry γ 0 1,
        sl_mapGL_real_entry γ 1 0, sl_mapGL_real_entry γ 1 1⟩
    have hm00C : (m00 : ℂ) = (qc : ℂ) * (g.val 0 0 : ℂ) := by exact_mod_cast hm00
    have hm01C : (m01 : ℂ) = (qc : ℂ) * (qa' : ℂ) * (g.val 0 1 : ℂ) := by exact_mod_cast hm01
    have hm10C : (m10 : ℂ) = (qc : ℂ) * (qa : ℂ)⁻¹ * (g.val 1 0 : ℂ) := by exact_mod_cast hm10
    have hm11C : (m11 : ℂ) = (qc : ℂ) * (qa : ℂ)⁻¹ * (qa' : ℂ) * (g.val 1 1 : ℂ) := by
      exact_mod_cast hm11
    have hqaC : (qa : ℂ) ≠ 0 := by exact_mod_cast hqa_ne
    have hqa'C : (qa' : ℂ) ≠ 0 := by exact_mod_cast hqa'_ne
    have hqcC : (qc : ℂ) ≠ 0 := by exact_mod_cast hqc_ne
    have hden_ne : ((g.val 1 0 : ℂ) * (τ : ℂ) + (g.val 1 1 : ℂ)) ≠ 0 := by
      have := UpperHalfPlane.denom_ne_zero gℝ τ
      simpa [UpperHalfPlane.denom, gℝ, gl_rat_map_entry] using this
    have hpt :
        scaleUHP hqa (gℝ • τ) = Matrix.SpecialLinearGroup.mapGL ℝ γ • scaleUHP hqa' τ := by
      apply UpperHalfPlane.ext
      rw [scaleUHP_coe, UpperHalfPlane.coe_smul_of_det_pos (gl_rat_map_det_pos g hg),
        UpperHalfPlane.coe_smul_of_det_pos (by simp)]
      simp only [UpperHalfPlane.num, UpperHalfPlane.denom, scaleUHP_coe,
        hγ_entries.1, hγ_entries.2.1, hγ_entries.2.2.1, hγ_entries.2.2.2, gl_rat_map_entry]
      rw [hm00C, hm01C, hm10C, hm11C]
      have hden2 :
          ((qc : ℂ) * (qa : ℂ)⁻¹ * (g.val 1 0 : ℂ) * ((qa' : ℂ) * (τ : ℂ)) +
            (qc : ℂ) * (qa : ℂ)⁻¹ * (qa' : ℂ) * (g.val 1 1 : ℂ)) =
          ((qc : ℂ) * (qa : ℂ)⁻¹ * (qa' : ℂ)) * ((g.val 1 0 : ℂ) * (τ : ℂ) + (g.val 1 1 : ℂ)) := by
        ring
      rw [hden2]
      have hfac_ne : (qc : ℂ) * (qa : ℂ)⁻¹ * (qa' : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero hqcC (inv_ne_zero hqaC)) hqa'C
      field_simp
    have hdenom_eq :
        (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) (scaleUHP hqa' τ) : ℂ) =
          ((qc : ℂ) * (qa : ℂ)⁻¹ * (qa' : ℂ)) * ((g.val 1 0 : ℂ) * (τ : ℂ) + (g.val 1 1 : ℂ)) := by
      simp only [UpperHalfPlane.denom, scaleUHP_coe, hγ_entries.2.2.1, hγ_entries.2.2.2]
      rw [hm10C, hm11C]; ring
    rw [ModularForm.slash_apply, sigma_sl2z_eq_refl, ContinuousAlgEquiv.refl_apply,
      show (Matrix.SpecialLinearGroup.mapGL ℝ γ).det.val = 1 by simp,
      abs_one, Complex.ofReal_one, one_zpow, mul_one, ← hpt, hdenom_eq] at hF_inv
    rw [_root_.HilbertModular.hilbertWeightTwoSlash_apply]
    have : Unique (ℚ →+* ℝ) := ⟨⟨Rat.castHom ℝ⟩, rat_realEmbedding_unique⟩
    rw [Fintype.prod_unique, rat_realEmbedding_unique default]
    simp only [rat_ofReal_ratCast]
    have hdetC : ((Matrix.det g.val : ℚ) : ℂ) =
        (qc : ℂ)⁻¹ * (qc : ℂ)⁻¹ * (qa : ℂ) * (qa' : ℂ)⁻¹ := by
      exact_mod_cast hdet_val
    have hF_eq :
        F (scaleUHP hqa (gℝ • τ)) =
          (((qc : ℂ) * (qa : ℂ)⁻¹ * (qa' : ℂ)) * ((g.val 1 0 : ℂ) * (τ : ℂ) +
              (g.val 1 1 : ℂ))) ^ 2 *
            F (scaleUHP hqa' τ) := by
      have h1 : F (scaleUHP hqa (gℝ • τ)) *
          ((((qc : ℂ) * (qa : ℂ)⁻¹ * (qa' : ℂ)) *
            ((g.val 1 0 : ℂ) * (τ : ℂ) + (g.val 1 1 : ℂ))) ^ 2)⁻¹ = F (scaleUHP hqa' τ) := by
        simpa [zpow_neg, zpow_two, sq] using hF_inv
      have hsq_ne :
          (((qc : ℂ) * (qa : ℂ)⁻¹ * (qa' : ℂ)) * ((g.val 1 0 : ℂ) * (τ : ℂ) +
              (g.val 1 1 : ℂ))) ^ 2 ≠
            0 :=
        pow_ne_zero 2
          (mul_ne_zero (mul_ne_zero (mul_ne_zero hqcC (inv_ne_zero hqaC)) hqa'C) hden_ne)
      rw [← h1]; field_simp
    change (qa' : ℂ) * F (scaleUHP hqa' τ) =
      (((Matrix.det g.val : ℚ) : ℂ) * (((g.val 1 0 : ℂ) * (τ : ℂ) + (g.val 1 1 : ℂ))⁻¹) ^ 2) *
        ((qa : ℂ) * F (scaleUHP hqa (gℝ • τ)))
    rw [hF_eq, hdetC]; field_simp
  cuspidal' 𝔞 g hg ε hε := by
    let qa := ratFractionalIdealPosGen 𝔞
    have hqa : 0 < qa := ratFractionalIdealPosGen_pos 𝔞
    have hg_pos : 0 < Matrix.det g.val := by
      have h1 : (0 : ℝ) < ((Matrix.det g.val : ℚ) : ℝ) := hg (Rat.castHom ℝ)
      exact_mod_cast h1
    let D : GL (Fin 2) ℚ :=
      Matrix.GeneralLinearGroup.mkOfDetNeZero
        (Matrix.of fun i j : Fin 2 ↦
          match i, j with | 0, 0 => qa | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 1)
        (by rw [Matrix.det_fin_two]; simp [hqa.ne'])
    let h : GL (Fin 2) ℚ := D * g
    have hh_det : Matrix.det h.val = qa * Matrix.det g.val := by
      dsimp only [h]; rw [Units.val_mul, Matrix.det_mul]
      have hD : Matrix.det D.val = qa := by rw [Matrix.det_fin_two]; simp [D]
      rw [hD]
    obtain ⟨γ, α, β, δ, hα, hδ, hfac⟩ :=
      gl2_rat_factor_sl2z h (by rw [hh_det]; exact mul_pos hqa hg_pos)
    have hcusp : IsCusp (Matrix.SpecialLinearGroup.mapGL ℝ γ • (OnePoint.infty : OnePoint ℝ))
        ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) :=
      (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z
        (𝒢 := (CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ))).mpr
        (isCusp_SL2Z_iff'.mpr ⟨γ, rfl⟩)
    have hzero := F.zero_at_cusps' hcusp
    rw [OnePoint.isZeroAt_iff
      (rfl : Matrix.SpecialLinearGroup.mapGL ℝ γ • (OnePoint.infty : OnePoint ℝ) = _),
      UpperHalfPlane.isZeroAtImInfty_iff] at hzero
    have hαR : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα
    have hδR : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ
    have hratio_pos : (0 : ℝ) < (α : ℝ) / (δ : ℝ) := div_pos hαR hδR
    obtain ⟨A', hA'⟩ := hzero (ε * ((δ : ℝ) / (α : ℝ))) (mul_pos hε (div_pos hδR hαR))
    refine ⟨A' * ((δ : ℝ) / (α : ℝ)), fun z hz ↦ ?_⟩
    let τ : UpperHalfPlane := z (Rat.castHom ℝ)
    have hτ'_im : 0 < (((α : ℂ) / (δ : ℂ)) * (τ : ℂ) + (β : ℂ) / (δ : ℂ)).im := by
      have him : (((α : ℂ) / (δ : ℂ)) * (τ : ℂ) + (β : ℂ) / (δ : ℂ)).im =
          ((α : ℝ) / (δ : ℝ)) * τ.im := by
        rw [show (α : ℂ) / (δ : ℂ) = (((α : ℝ) / (δ : ℝ) : ℝ) : ℂ) by push_cast; rfl,
          show (β : ℂ) / (δ : ℂ) = (((β : ℝ) / (δ : ℝ) : ℝ) : ℂ) by push_cast; rfl]
        simp [Complex.add_im, Complex.mul_im]
      rw [him]; exact mul_pos hratio_pos τ.im_pos
    let τ' : UpperHalfPlane := ⟨((α : ℂ) / (δ : ℂ)) * (τ : ℂ) + (β : ℂ) / (δ : ℂ), hτ'_im⟩
    have hτ'_ge : A' ≤ τ'.im := by
      have him : τ'.im = ((α : ℝ) / (δ : ℝ)) * τ.im := by
        change (((α : ℂ) / (δ : ℂ)) * (τ : ℂ) + (β : ℂ) / (δ : ℂ)).im = _
        rw [show (α : ℂ) / (δ : ℂ) = (((α : ℝ) / (δ : ℝ) : ℝ) : ℂ) by push_cast; rfl,
          show (β : ℂ) / (δ : ℂ) = (((β : ℝ) / (δ : ℝ) : ℝ) : ℂ) by push_cast; rfl]
        simp [Complex.add_im, Complex.mul_im]
      rw [him]
      calc
        A' = ((α : ℝ) / (δ : ℝ)) * (A' * ((δ : ℝ) / (α : ℝ))) := by field_simp
        _ ≤ ((α : ℝ) / (δ : ℝ)) * τ.im :=
          mul_le_mul_of_nonneg_left (hz (Rat.castHom ℝ)) hratio_pos.le
    have hbound := hA' τ' hτ'_ge
    have h10_eq : h.val 1 0 = g.val 1 0 := by
      dsimp only [h]; rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]; simp [D]
    have h11_eq : h.val 1 1 = g.val 1 1 := by
      dsimp only [h]; rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]; simp [D]
    have h00_eq : h.val 0 0 = qa * g.val 0 0 := by
      dsimp only [h]; rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]; simp [D]
    have h01_eq : h.val 0 1 = qa * g.val 0 1 := by
      dsimp only [h]; rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]; simp [D]
    have hfac_entries :
        h.val 0 0 = (γ 0 0 : ℚ) * α ∧
        h.val 0 1 = (γ 0 0 : ℚ) * β + (γ 0 1 : ℚ) * δ ∧
        h.val 1 0 = (γ 1 0 : ℚ) * α ∧
        h.val 1 1 = (γ 1 0 : ℚ) * β + (γ 1 1 : ℚ) * δ := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        (rw [hfac, Matrix.mul_apply, Fin.sum_univ_two]
         simp [Matrix.SpecialLinearGroup.mapGL_coe_matrix])
    have hdet_h_eq : Matrix.det h.val = α * δ := by
      have h1 : Matrix.det (Matrix.SpecialLinearGroup.mapGL ℚ γ).val = 1 := by
        rw [Matrix.SpecialLinearGroup.mapGL_coe_matrix]
        change ((Int.castRingHom ℚ).mapMatrix γ.val).det = 1
        rw [← RingHom.map_det, γ.det_coe, map_one]
      have h2 : Matrix.det (Matrix.of fun i j : Fin 2 ↦
          match i, j with | 0, 0 => α | 0, 1 => β | 1, 0 => 0 | 1, 1 => δ) = α * δ := by
        rw [Matrix.det_fin_two]; simp
      rw [hfac, Matrix.det_mul, h1, one_mul]; exact h2
    let gℝ : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) g
    have h00C : (qa : ℂ) * (g.val 0 0 : ℂ) = (γ 0 0 : ℂ) * (α : ℂ) := by
      exact_mod_cast h00_eq.symm.trans hfac_entries.1
    have h01C : (qa : ℂ) * (g.val 0 1 : ℂ) = (γ 0 0 : ℂ) * (β : ℂ) + (γ 0 1 : ℂ) * (δ : ℂ) := by
      exact_mod_cast h01_eq.symm.trans hfac_entries.2.1
    have h10C : (g.val 1 0 : ℂ) = (γ 1 0 : ℂ) * (α : ℂ) := by
      exact_mod_cast h10_eq.symm.trans hfac_entries.2.2.1
    have h11C : (g.val 1 1 : ℂ) = (γ 1 0 : ℂ) * (β : ℂ) + (γ 1 1 : ℂ) * (δ : ℂ) := by
      exact_mod_cast h11_eq.symm.trans hfac_entries.2.2.2
    have hδC : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
    have hpt_eq : scaleUHP hqa (gℝ • τ) = Matrix.SpecialLinearGroup.mapGL ℝ γ • τ' := by
      apply UpperHalfPlane.ext
      rw [scaleUHP_coe, UpperHalfPlane.coe_smul_of_det_pos (gl_rat_map_det_pos g hg),
        UpperHalfPlane.coe_smul_of_det_pos (by simp)]
      simp only [UpperHalfPlane.num, UpperHalfPlane.denom, sl_mapGL_real_entry, gl_rat_map_entry]
      have hτ'_coe : (τ' : ℂ) = ((α : ℂ) / (δ : ℂ)) * (τ : ℂ) + (β : ℂ) / (δ : ℂ) := rfl
      rw [hτ'_coe]
      have hnum_eq :
          (qa : ℂ) * ((g.val 0 0 : ℂ) * (τ : ℂ) + (g.val 0 1 : ℂ)) =
            (δ : ℂ) * ((γ 0 0 : ℂ) * (((α : ℂ) / (δ : ℂ)) * (τ : ℂ) + (β : ℂ) / (δ : ℂ)) +
              (γ 0 1 : ℂ)) := by
        calc
          (qa : ℂ) * ((g.val 0 0 : ℂ) * (τ : ℂ) + (g.val 0 1 : ℂ)) =
              ((qa : ℂ) * (g.val 0 0 : ℂ)) * (τ : ℂ) + (qa : ℂ) * (g.val 0 1 : ℂ) := by ring
          _ = (γ 0 0 : ℂ) * (α : ℂ) * (τ : ℂ) +
              ((γ 0 0 : ℂ) * (β : ℂ) + (γ 0 1 : ℂ) * (δ : ℂ)) := by rw [h00C, h01C]
          _ = (δ : ℂ) * ((γ 0 0 : ℂ) * (((α : ℂ) / (δ : ℂ)) * (τ : ℂ) + (β : ℂ) / (δ : ℂ)) +
              (γ 0 1 : ℂ)) := by field_simp; ring
      have hden_eq :
          (g.val 1 0 : ℂ) * (τ : ℂ) + (g.val 1 1 : ℂ) =
            (δ : ℂ) * ((γ 1 0 : ℂ) * (((α : ℂ) / (δ : ℂ)) * (τ : ℂ) + (β : ℂ) / (δ : ℂ)) +
              (γ 1 1 : ℂ)) := by
        rw [h10C, h11C]; field_simp; ring
      rw [mul_div_assoc', hnum_eq, hden_eq, mul_div_mul_left _ _ hδC]
    have hslash_eq :
        _root_.HilbertModular.hilbertWeightTwoSlash g hg
            (fun w ↦ (qa : ℂ) * F (scaleUHP hqa (w (Rat.castHom ℝ)))) z =
          ((α : ℂ) / (δ : ℂ)) * ((⇑F ∣[(2 : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ γ) τ') := by
      rw [_root_.HilbertModular.hilbertWeightTwoSlash_apply]
      have : Unique (ℚ →+* ℝ) := ⟨⟨Rat.castHom ℝ⟩, rat_realEmbedding_unique⟩
      rw [Fintype.prod_unique, rat_realEmbedding_unique default]
      simp only [rat_ofReal_ratCast]
      rw [ModularForm.slash_apply, sigma_sl2z_eq_refl, ContinuousAlgEquiv.refl_apply,
        show (Matrix.SpecialLinearGroup.mapGL ℝ γ).det.val = 1 by simp,
        abs_one, Complex.ofReal_one, one_zpow, mul_one, ← hpt_eq]
      have hdetC : (qa : ℂ) * ((Matrix.det g.val : ℚ) : ℂ) = (α : ℂ) * (δ : ℂ) := by
        exact_mod_cast hh_det.symm.trans hdet_h_eq
      have hden_eq :
          (g.val 1 0 : ℂ) * (τ : ℂ) + (g.val 1 1 : ℂ) =
            (δ : ℂ) * (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ' : ℂ) := by
        simp only [UpperHalfPlane.denom, sl_mapGL_real_entry]
        change (g.val 1 0 : ℂ) * (τ : ℂ) + (g.val 1 1 : ℂ) =
          (δ : ℂ) * ((γ 1 0 : ℂ) * (((α : ℂ) / (δ : ℂ)) * (τ : ℂ) + (β : ℂ) / (δ : ℂ)) +
            (γ 1 1 : ℂ))
        rw [h10C, h11C]; field_simp; ring
      let dγ : ℂ := UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ'
      have hden'_ne : dγ ≠ 0 :=
        UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ'
      rw [hden_eq, show dγ ^ (-2 : ℤ) = (dγ⁻¹) ^ 2 by rw [zpow_neg, inv_pow]; rfl]
      change (((Matrix.det g.val : ℚ) : ℂ) * (((δ : ℂ) * dγ)⁻¹) ^ 2) *
          ((qa : ℂ) * F (scaleUHP hqa (gℝ • τ))) = _
      calc
        (((Matrix.det g.val : ℚ) : ℂ) * (((δ : ℂ) * dγ)⁻¹) ^ 2) *
            ((qa : ℂ) * F (scaleUHP hqa (gℝ • τ)))
          = ((qa : ℂ) * ((Matrix.det g.val : ℚ) : ℂ)) * (((δ : ℂ) * dγ)⁻¹) ^ 2 *
              F (scaleUHP hqa (gℝ • τ)) := by ring
        _ = ((α : ℂ) * (δ : ℂ)) * (((δ : ℂ) * dγ)⁻¹) ^ 2 *
              F (scaleUHP hqa (gℝ • τ)) := by rw [hdetC]
        _ = ((α : ℂ) / (δ : ℂ)) * (F (scaleUHP hqa (gℝ • τ)) * (dγ⁻¹) ^ 2) := by
          field_simp
    rw [hslash_eq, norm_mul]
    have hnorm_ratio : ‖(α : ℂ) / (δ : ℂ)‖ = (α : ℝ) / (δ : ℝ) := by
      rw [norm_div, show (α : ℂ) = ((α : ℝ) : ℂ) by norm_cast,
        show (δ : ℂ) = ((δ : ℝ) : ℂ) by norm_cast, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hαR.le, Real.norm_of_nonneg hδR.le]
    rw [hnorm_ratio]
    calc
      (α : ℝ) / (δ : ℝ) * ‖(⇑F ∣[(2 : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ γ) τ'‖
        ≤ (α : ℝ) / (δ : ℝ) * (ε * ((δ : ℝ) / (α : ℝ))) :=
          mul_le_mul_of_nonneg_left hbound hratio_pos.le
      _ = ε := by field_simp

private lemma ratToGamma0_left_inv {N : ℕ} [NeZero N]
    (f : _root_.HilbertModular.WeightTwoCuspForm ℚ (Ideal.span {(N : 𝓞 ℚ)})) :
    gamma0ToRat (ratToGamma0 f) = f := by
  ext 𝔞 z
  let q := ratFractionalIdealPosGen 𝔞
  have hq_pos : 0 < q := ratFractionalIdealPosGen_pos 𝔞
  have hq_ne : q ≠ 0 := hq_pos.ne'
  have hq_span : FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ q = 𝔞.val := ratFractionalIdealPosGen_span 𝔞
  let M : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j : Fin 2 ↦
    match i, j with | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => q⁻¹
  let g : GL (Fin 2) ℚ := Matrix.GeneralLinearGroup.mkOfDetNeZero M (by
    rw [Matrix.det_fin_two]; simp [M, hq_ne])
  have hg_det : Matrix.det g.val = q⁻¹ := by
    rw [Matrix.det_fin_two]; change (1 : ℚ) * q⁻¹ - 0 * 0 = q⁻¹; ring
  have hg_pos : ∀ σ : ℚ →+* ℝ, 0 < σ (Matrix.det g.val) := fun σ ↦ by
    rw [rat_realEmbedding_unique σ, hg_det, map_inv₀]; simpa using inv_pos.mpr hq_pos
  have h00 : g.val 0 0 ∈ (⟨1, one_ne_zero⟩ : {I : FractionalIdeal (𝓞 ℚ)⁰ ℚ // I ≠ 0}).val⁻¹ := by
    change (1 : ℚ) ∈ _; rw [inv_one]; exact FractionalIdeal.one_mem_one _
  have h01 : g.val 0 1 ∈ ((1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ) * 𝔞.val)⁻¹ := FractionalIdeal.zero_mem _
  have h10 : g.val 1 0 ∈ ((Ideal.span {(N : 𝓞 ℚ)} : Ideal (𝓞 ℚ)) : FractionalIdeal (𝓞 ℚ)⁰ ℚ) *
      (1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ)⁻¹ * 1 := FractionalIdeal.zero_mem _
  have ha_inv : (𝔞.val)⁻¹ = FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ q⁻¹ := by rw [← hq_span, map_inv₀]
  have h11 : g.val 1 1 ∈ (1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ)⁻¹ * 1 * (𝔞.val)⁻¹ := by
    change q⁻¹ ∈ _; rw [inv_one, one_mul, one_mul, ha_inv]
    exact FractionalIdeal.mem_spanSingleton_self (𝓞 ℚ)⁰ q⁻¹
  have hdet : FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ (Matrix.det g.val) =
      (1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ)⁻¹ * (1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ)⁻¹ * 1 * (𝔞.val)⁻¹ := by
    rw [inv_one, one_mul, one_mul, one_mul, hg_det, ha_inv]
  have hinv := f.slash_invariant' ⟨1, one_ne_zero⟩ 𝔞 ⟨1, one_ne_zero⟩
    g hg_pos h00 h01 h10 h11 hdet z
  rw [hinv, _root_.HilbertModular.hilbertWeightTwoSlash_apply]
  have : Unique (ℚ →+* ℝ) := ⟨⟨Rat.castHom ℝ⟩, rat_realEmbedding_unique⟩
  rw [Fintype.prod_unique, rat_realEmbedding_unique default]
  have hg00 : g.val 0 0 = 1 := rfl
  have hg01 : g.val 0 1 = 0 := rfl
  have hg10 : g.val 1 0 = 0 := rfl
  have hg11 : g.val 1 1 = q⁻¹ := rfl
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq_ne
  have hpt : (fun σ : ℚ →+* ℝ ↦ Matrix.GeneralLinearGroup.map σ g • z σ) =
      fun _ ↦ scaleUHP hq_pos (z (Rat.castHom ℝ)) := by
    ext1 σ; rw [rat_realEmbedding_unique σ]; apply UpperHalfPlane.ext
    rw [scaleUHP_coe, UpperHalfPlane.coe_smul_of_det_pos (gl_rat_map_det_pos g hg_pos)]
    simp only [UpperHalfPlane.num, UpperHalfPlane.denom, Matrix.GeneralLinearGroup.map_apply,
      hg00, hg01, hg10, hg11, rat_ofReal_ratCast]
    push_cast; field_simp; ring
  rw [hpt, hg_det, hg10, hg11]
  simp only [rat_ofReal_ratCast, Rat.cast_zero, zero_mul, zero_add, Rat.cast_inv, inv_inv]
  change (q : ℂ) * f.toFun ⟨1, one_ne_zero⟩ (fun _ ↦ scaleUHP hq_pos (z (Rat.castHom ℝ))) =
    ((q : ℂ)⁻¹ * (q : ℂ) ^ 2) *
      f.toFun ⟨1, one_ne_zero⟩ (fun _ ↦ scaleUHP hq_pos (z (Rat.castHom ℝ)))
  field_simp

private lemma ratToGamma0_right_inv {N : ℕ} [NeZero N]
    (F : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) :
    ratToGamma0 (gamma0ToRat F) = F := by
  ext τ
  change (ratFractionalIdealPosGen ⟨1, one_ne_zero⟩ : ℂ) *
    F (scaleUHP (ratFractionalIdealPosGen_pos ⟨1, one_ne_zero⟩) τ) = F τ
  have hpt : scaleUHP (ratFractionalIdealPosGen_pos ⟨1, one_ne_zero⟩) τ = τ := by
    apply UpperHalfPlane.ext; rw [scaleUHP_coe, ratFractionalIdealPosGen_one]; simp
  rw [hpt, ratFractionalIdealPosGen_one]; simp

/-- Canonical $\mathbb{C}$-linear equivalence between weight-two Hilbert cusp forms over
$\mathbb{Q}$ of principal level $(N)$ and classical weight-two cusp forms on $\Gamma_0(N)$, proved
under standard Lean axioms. -/
noncomputable def ratCuspFormEquivGamma0 (N : ℕ) [NeZero N] :
    _root_.HilbertModular.WeightTwoCuspForm ℚ (Ideal.span {(N : 𝓞 ℚ)}) ≃ₗ[ℂ]
      CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2 where
  toFun := ratToGamma0
  map_add' _ _ := by ext τ; rfl
  map_smul' _ _ := by ext τ; rfl
  invFun := gamma0ToRat
  left_inv := ratToGamma0_left_inv
  right_inv := ratToGamma0_right_inv

/-- Evaluation of `ratCuspFormEquivGamma0` at a point `τ : ℍ`. -/
@[simp]
theorem ratCuspFormEquivGamma0_apply {N : ℕ} [NeZero N]
    (f : _root_.HilbertModular.WeightTwoCuspForm ℚ (Ideal.span {(N : 𝓞 ℚ)}))
    (τ : UpperHalfPlane) :
    ratCuspFormEquivGamma0 N f τ = f.toFun ⟨1, one_ne_zero⟩ (fun _ ↦ τ) := by
  dsimp [ratCuspFormEquivGamma0, ratToGamma0]
  rfl

/-- Evaluation of `(ratCuspFormEquivGamma0 N).symm` at a fractional ideal `𝔞` generated by a
positive rational `q > 0` and point `z`. -/
theorem ratCuspFormEquivGamma0_symm_apply {N : ℕ} [NeZero N]
    (F : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
    (𝔞 : {I : FractionalIdeal (𝓞 ℚ)⁰ ℚ // I ≠ 0})
    {q : ℚ} (hq : 0 < q) (hspan : FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ q = 𝔞.val)
    (z : (ℚ →+* ℝ) → UpperHalfPlane) :
    ((ratCuspFormEquivGamma0 N).symm F).toFun 𝔞 z =
      (q : ℂ) * F (UpperHalfPlane.mk ((q : ℝ) * (z (Rat.castHom ℝ) : ℂ))
        (by
          simpa [UpperHalfPlane.coe_im, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, add_zero] using
            mul_pos (by exact_mod_cast hq : (0 : ℝ) < (q : ℝ)) (z (Rat.castHom ℝ)).im_pos)) := by
  have hq_eq : ratFractionalIdealPosGen 𝔞 = q := ratFractionalIdealPosGen_eq_of_span hq hspan
  rw [show ((ratCuspFormEquivGamma0 N).symm F).toFun 𝔞 z =
    (ratFractionalIdealPosGen 𝔞 : ℂ) *
      F (scaleUHP (ratFractionalIdealPosGen_pos 𝔞) (z (Rat.castHom ℝ))) from rfl]
  simp_rw [hq_eq]
  congr 1

end RatCuspFormEquiv

section GenusZeroVanishing

/-- If $\dim_{\mathbb{C}} S_2(\Gamma_0(N)) = 0$, then the space of weight-two Hilbert cusp forms
over $\mathbb{Q}$ of level $(N)$ is a subsingleton (proved under standard Lean axioms). -/
theorem subsingleton_weightTwoCuspForm_rat_of_finrank_eq_zero {N : ℕ} [NeZero N]
    (h : Module.finrank ℂ
      (CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) = 0) :
    Subsingleton (_root_.HilbertModular.WeightTwoCuspForm ℚ (Ideal.span {(N : 𝓞 ℚ)})) := by
  have hsub : Subsingleton
      (CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) :=
    (Module.finrank_zero_iff (R := ℂ)).mp h
  exact (ratCuspFormEquivGamma0 N).toEquiv.subsingleton

/-- If $\dim_{\mathbb{C}} S_2(\Gamma_0(N)) = 0$, then there are no weight-two Hilbert newforms over
$\mathbb{Q}$ of level $(N)$ (proved under standard Lean axioms). -/
theorem isEmpty_newform_rat_of_finrank_eq_zero {N : ℕ} [NeZero N]
    (h : Module.finrank ℂ
      (CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) = 0) :
    IsEmpty (_root_.HilbertModular.Newform ℚ (Ideal.span {(N : 𝓞 ℚ)})) := by
  have hsub := subsingleton_weightTwoCuspForm_rat_of_finrank_eq_zero h
  exact ⟨fun f ↦ f.toCuspForm_ne_zero (hsub.elim f.toCuspForm 0)⟩

/-- There are no weight-two Hilbert newforms over $\mathbb{Q}$ of level $(2)$ (proved under
standard Lean axioms from `CuspForm.finrank_Gamma0_le`). -/
theorem isEmpty_newform_rat_two :
    IsEmpty (_root_.HilbertModular.Newform ℚ (Ideal.span {(2 : 𝓞 ℚ)})) := by
  have hle := CuspForm.finrank_Gamma0_le 2 2
  have hidx : (CongruenceSubgroup.Gamma0 2).index = 3 := by
    rw [CongruenceSubgroup.Gamma0_prime_index 2 Nat.prime_two]
  have hcusp : ∑ d ∈ (2 : ℕ).divisors, Nat.totient (Nat.gcd d (2 / d)) = 2 := by decide
  rw [hidx, hcusp] at hle
  have h0 : Module.finrank ℂ
      (CuspForm ((CongruenceSubgroup.Gamma0 2).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) = 0 :=
    Nat.eq_zero_of_le_zero (by simpa using hle)
  exact isEmpty_newform_rat_of_finrank_eq_zero h0

/-- There are no weight-two Hilbert newforms over $\mathbb{Q}$ of level $(6)$ (proved under
standard Lean axioms from `CuspForm.finrank_Gamma0_le`). -/
theorem isEmpty_newform_rat_six :
    IsEmpty (_root_.HilbertModular.Newform ℚ (Ideal.span {(6 : 𝓞 ℚ)})) := by
  have hle := CuspForm.finrank_Gamma0_le 6 2
  have hidx : (CongruenceSubgroup.Gamma0 6).index = 12 := by
    have h6 : (6 : ℕ) = 2 * 3 := rfl
    rw [h6, CongruenceSubgroup.Gamma0_index_mul_of_coprime (by decide : Nat.Coprime 2 3),
      CongruenceSubgroup.Gamma0_prime_index 2 Nat.prime_two,
      CongruenceSubgroup.Gamma0_prime_index 3 Nat.prime_three]
  have hcusp : ∑ d ∈ (6 : ℕ).divisors, Nat.totient (Nat.gcd d (6 / d)) = 4 := by decide
  rw [hidx, hcusp] at hle
  have h0 : Module.finrank ℂ
      (CuspForm ((CongruenceSubgroup.Gamma0 6).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) = 0 :=
    Nat.eq_zero_of_le_zero (by simpa using hle)
  exact isEmpty_newform_rat_of_finrank_eq_zero h0

end GenusZeroVanishing

section FourierAndHeckeBridge

private lemma fourierCoeffOne_gamma0ToRat {N : ℕ} [NeZero N]
    (F : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) :
    _root_.HilbertModular.fourierCoeffOne (gamma0ToRat F) =
      (UpperHalfPlane.qExpansion 1 F).coeff 1 := by
  let ι := Module.Free.ChooseBasisIndex ℤ (𝓞 ℚ)
  have hcard : Fintype.card ι = 1 := by
    have hr := Module.finrank_eq_card_basis (NumberField.RingOfIntegers.basis ℚ)
    rw [NumberField.RingOfIntegers.rank, Module.finrank_self] at hr
    exact hr.symm
  have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp hcard.le
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let _ : Unique ι := uniqueOfSubsingleton (Classical.arbitrary ι)
  let j₀ : ι := default
  let b₀ : 𝓞 ℚ := NumberField.RingOfIntegers.basis ℚ j₀
  have hb₀_unit : IsUnit (Rat.ringOfIntegersEquiv b₀) := by
    let bZ : Module.Basis ι ℤ ℤ :=
      (NumberField.RingOfIntegers.basis ℚ).map Rat.ringOfIntegersEquiv.toIntLinearEquiv
    have hspan : ∃ c : ℤ, c * Rat.ringOfIntegersEquiv b₀ = 1 := by
      have h1 := bZ.sum_repr 1
      rw [Fintype.sum_unique] at h1
      exact ⟨bZ.repr 1 j₀, by simpa [bZ, j₀, smul_eq_mul] using h1⟩
    exact isUnit_iff_exists_inv'.mpr hspan
  have hε : Rat.ringOfIntegersEquiv b₀ = 1 ∨ Rat.ringOfIntegersEquiv b₀ = -1 :=
    Int.isUnit_iff.mp hb₀_unit
  have hb₀_trace : Algebra.trace ℤ (𝓞 ℚ) b₀ = Rat.ringOfIntegersEquiv b₀ := by
    have htr1 : Algebra.trace ℤ (𝓞 ℚ) 1 = 1 := by
      rw [Algebra.trace_eq_matrix_trace (NumberField.RingOfIntegers.basis ℚ)]
      simp [Matrix.trace]
    have hb₀_eq : b₀ = Rat.ringOfIntegersEquiv b₀ • (1 : 𝓞 ℚ) := by
      apply Rat.ringOfIntegersEquiv.injective
      rw [map_zsmul, map_one, zsmul_eq_mul, mul_one, Int.cast_id]
    conv_lhs => rw [hb₀_eq]
    rw [map_zsmul, htr1, zsmul_eq_mul, mul_one, Int.cast_id]
  rw [congrFun (_root_.HilbertModular.fourierCoeffOne_def (K := ℚ)
    (n := Ideal.span {(N : 𝓞 ℚ)})) (gamma0ToRat F)]
  have hdiff_one : ratFractionalIdealPosGen ⟨(differentIdeal ℤ (𝓞 ℚ) : FractionalIdeal (𝓞 ℚ)⁰ ℚ),
      FractionalIdeal.coeIdeal_ne_zero.mpr (differentIdeal_ne_bot (A := ℤ) (B := 𝓞 ℚ))⟩ = 1 := by
    apply ratFractionalIdealPosGen_eq_of_span zero_lt_one
    change FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ 1 =
      (differentIdeal ℤ (𝓞 ℚ) : FractionalIdeal (𝓞 ℚ)⁰ ℚ)
    rw [differentIdeal_rat_eq_top]; simp
  rw [NumberField.discr_rat, Module.finrank_self]
  simp only [Int.natAbs_one, Nat.cast_one, inv_one, one_mul, mul_one]
  let e_pi : (ι → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique ι ℝ
  have hmp : MeasureTheory.MeasurePreserving e_pi MeasureTheory.volume MeasureTheory.volume := by
    convert MeasureTheory.volume_preserving_funUnique ι ℝ
  have hpre : e_pi ⁻¹' Set.Icc (0 : ℝ) 1 = Set.pi Set.univ fun _ : ι ↦ Set.Icc (0 : ℝ) 1 := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Icc, Set.mem_pi, Set.mem_univ, true_implies, e_pi,
      MeasurableEquiv.funUnique_apply]
    exact ⟨fun h i ↦ by rw [Subsingleton.elim i default]; exact h, fun h ↦ h default⟩
  have hε_im : ∀ t : ℝ, 0 < ((Rat.ringOfIntegersEquiv b₀ : ℂ) * (t : ℂ) + Complex.I).im := by
    intro t
    rcases hε with h1 | hm1
    · simp [h1]
    · simp [hm1]
  let g_t : ℝ → ℂ := fun t ↦
    Complex.exp (-2 * Real.pi * Complex.I * ((Rat.ringOfIntegersEquiv b₀ : ℂ) * (t : ℂ))) *
      F ⟨(Rat.ringOfIntegersEquiv b₀ : ℂ) * (t : ℂ) + Complex.I, hε_im t⟩
  have hint_eq :
      ∫ x in Set.pi Set.univ fun _ : ι ↦ Set.Icc (0 : ℝ) 1,
        Complex.exp (-2 * Real.pi * Complex.I *
          ∑ j : ι, (x j : ℂ) *
            (Algebra.trace ℤ (𝓞 ℚ) (NumberField.RingOfIntegers.basis ℚ j) : ℂ)) *
        (gamma0ToRat F).toFun ⟨(differentIdeal ℤ (𝓞 ℚ) : FractionalIdeal (𝓞 ℚ)⁰ ℚ),
          FractionalIdeal.coeIdeal_ne_zero.mpr (differentIdeal_ne_bot (A := ℤ) (B := 𝓞 ℚ))⟩
          (fun σ ↦ UpperHalfPlane.ofComplex
            ((∑ j : ι, (x j : ℂ) *
              ((σ ((NumberField.RingOfIntegers.basis ℚ j : 𝓞 ℚ) : ℚ) : ℝ) : ℂ)) + Complex.I)) =
      ∫ t in Set.Icc (0 : ℝ) 1,
        Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ)) * F ⟨(t : ℂ) + Complex.I, by simp⟩ := by
    rw [← hpre]
    have hfun : ∀ x : ι → ℝ,
        Complex.exp (-2 * Real.pi * Complex.I *
          ∑ j : ι, (x j : ℂ) *
            (Algebra.trace ℤ (𝓞 ℚ) (NumberField.RingOfIntegers.basis ℚ j) : ℂ)) *
        (gamma0ToRat F).toFun ⟨(differentIdeal ℤ (𝓞 ℚ) : FractionalIdeal (𝓞 ℚ)⁰ ℚ),
          FractionalIdeal.coeIdeal_ne_zero.mpr (differentIdeal_ne_bot (A := ℤ) (B := 𝓞 ℚ))⟩
          (fun σ ↦ UpperHalfPlane.ofComplex
            ((∑ j : ι, (x j : ℂ) *
              ((σ ((NumberField.RingOfIntegers.basis ℚ j : 𝓞 ℚ) : ℚ) : ℝ) : ℂ)) + Complex.I)) =
        g_t (e_pi x) := fun x ↦ by
      have hsum1 : ∑ j : ι, (x j : ℂ) *
          (Algebra.trace ℤ (𝓞 ℚ) (NumberField.RingOfIntegers.basis ℚ j) : ℂ) =
          (Rat.ringOfIntegersEquiv b₀ : ℂ) * (e_pi x : ℂ) := by
        rw [Fintype.sum_unique]; change (x j₀ : ℂ) * (Algebra.trace ℤ (𝓞 ℚ) b₀ : ℂ) = _
        rw [hb₀_trace]; simp [e_pi, j₀, mul_comm]
      have hsum2 : ∑ j : ι, (x j : ℂ) *
          (((Rat.castHom ℝ) ((NumberField.RingOfIntegers.basis ℚ j : 𝓞 ℚ) : ℚ) : ℝ) : ℂ) =
          (Rat.ringOfIntegersEquiv b₀ : ℂ) * (e_pi x : ℂ) := by
        rw [Fintype.sum_unique]
        change (x j₀ : ℂ) * (((Rat.castHom ℝ) (b₀ : ℚ) : ℝ) : ℂ) = _
        rw [rat_ofReal_ratCast, show ((b₀ : ℚ) : ℂ) = (Rat.ringOfIntegersEquiv b₀ : ℂ) by
          exact_mod_cast rat_ringOfIntegers_coe b₀]
        simp [e_pi, j₀, mul_comm]
      rw [hsum1]
      change _ * ((ratFractionalIdealPosGen _ : ℂ) * F (scaleUHP _ _)) = g_t (e_pi x)
      have hpt_uhp : scaleUHP (ratFractionalIdealPosGen_pos
            ⟨(differentIdeal ℤ (𝓞 ℚ) : FractionalIdeal (𝓞 ℚ)⁰ ℚ),
              FractionalIdeal.coeIdeal_ne_zero.mpr (differentIdeal_ne_bot (A := ℤ) (B := 𝓞 ℚ))⟩)
            (UpperHalfPlane.ofComplex ((∑ j : ι, (x j : ℂ) *
              (((Rat.castHom ℝ) ((NumberField.RingOfIntegers.basis ℚ j : 𝓞 ℚ) : ℚ) : ℝ) : ℂ)) +
                Complex.I)) =
          ⟨(Rat.ringOfIntegersEquiv b₀ : ℂ) * (e_pi x : ℂ) + Complex.I, hε_im (e_pi x)⟩ := by
        apply UpperHalfPlane.ext
        rw [scaleUHP_coe, hdiff_one, Rat.cast_one, one_mul, hsum2,
          UpperHalfPlane.ofComplex_apply_of_im_pos (hε_im (e_pi x))]
      rw [hpt_uhp, hdiff_one, Rat.cast_one, one_mul]
    simp_rw [hfun]
    rw [hmp.setIntegral_preimage_emb e_pi.measurableEmbedding]
    dsimp only [g_t]
    rcases hε with h1 | hm1
    · refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_; simp [h1]
    · rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
        ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
      have hsub := intervalIntegral.integral_comp_sub_left
        (f := fun t : ℝ ↦
          Complex.exp (-2 * Real.pi * Complex.I * ((Rat.ringOfIntegersEquiv b₀ : ℂ) * (t : ℂ))) *
            F ⟨(Rat.ringOfIntegersEquiv b₀ : ℂ) * (t : ℂ) + Complex.I, hε_im t⟩)
        (1 : ℝ) (a := (0 : ℝ)) (b := (1 : ℝ))
      simp only [sub_self, sub_zero] at hsub
      rw [← hsub]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      have hexp_eq :
          Complex.exp (-2 * Real.pi * Complex.I *
              ((Rat.ringOfIntegersEquiv b₀ : ℂ) * ((1 - u : ℝ) : ℂ))) =
            Complex.exp (-2 * Real.pi * Complex.I * (u : ℂ)) := by
        rw [hm1, Int.cast_neg, Int.cast_one, Complex.ofReal_sub, Complex.ofReal_one]
        have harg : -2 * Real.pi * Complex.I * (-1 * (1 - (u : ℂ))) =
            (-2 * Real.pi * Complex.I * (u : ℂ)) + (2 * Real.pi * Complex.I) := by ring
        rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      have hF_eq :
          F ⟨(Rat.ringOfIntegersEquiv b₀ : ℂ) * ((1 - u : ℝ) : ℂ) + Complex.I, hε_im (1 - u)⟩ =
            F ⟨(u : ℂ) + Complex.I, by simp⟩ := by
        have hpt : (⟨(u : ℂ) + Complex.I, by simp⟩ : UpperHalfPlane) =
            (1 : ℝ) +ᵥ (⟨(Rat.ringOfIntegersEquiv b₀ : ℂ) * ((1 - u : ℝ) : ℂ) + Complex.I,
              hε_im (1 - u)⟩ : UpperHalfPlane) := by
          apply UpperHalfPlane.ext
          simp only [UpperHalfPlane.coe_vadd, Complex.ofReal_one, hm1, Int.cast_neg, Int.cast_one,
            Complex.ofReal_sub]
          ring
        rw [hpt, gamma0_periodic_one F]
      rw [hexp_eq, hF_eq]
  rw [hint_eq]
  exact gamma0_fourierIntegral_eq_qExpansion_coeff_one F

private lemma heckeOpApply_gamma0ToRat {N : ℕ} [NeZero N]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))
    (hvn : ¬ v.asIdeal ∣ Ideal.span {(N : 𝓞 ℚ)})
    (F : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
    (𝔞 : {I : FractionalIdeal (𝓞 ℚ)⁰ ℚ // I ≠ 0}) (z : (ℚ →+* ℝ) → UpperHalfPlane) :
    let p := Ideal.absNorm v.asIdeal
    have hp : p.Prime := NumberTheory.ArtinNewformInterop.ratHeightOne_absNorm_prime v
    _root_.HilbertModular.heckeOpApply v hvn (gamma0ToRat F) 𝔞 z =
      (p : ℂ) * (ratFractionalIdealPosGen 𝔞 : ℂ) *
        HeckeRing.GL2.heckeTCuspNat (N := N) 2 p (_hn := ⟨hp.ne_zero⟩)
          (CuspForm.restrict (CongruenceSubgroup.Gamma1_map_le_Gamma0_map N) F)
          (scaleUHP (mul_pos (Nat.cast_pos.mpr hp.pos) (ratFractionalIdealPosGen_pos 𝔞))
            (z (Rat.castHom ℝ))) := by
  intro p hp
  let q : ℚ := ratFractionalIdealPosGen 𝔞
  have hq_pos : 0 < q := ratFractionalIdealPosGen_pos 𝔞
  have hpQ_pos : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp.pos
  have hpN : Nat.Coprime p N := hp.coprime_iff_not_dvd.mpr fun hdvd ↦
    hvn ((NumberTheory.ArtinNewformInterop.ratHeightOne_dvd_span_iff v N).mpr hdvd)
  let eqv := ratHeckeCosetEquiv (N := N) 𝔞 v hvn
  let _ : Fintype (_root_.HilbertModular.HeckeCoset ℚ (Ideal.span {(N : 𝓞 ℚ)}) 𝔞 v) :=
    Fintype.ofEquiv _ eqv
  rw [_root_.HilbertModular.heckeOpApply_eq_sum, ← Equiv.sum_comp eqv]
  simp only [eqv, ratHeckeCosetEquiv_apply]
  have hrep_eq : ∀ o : Option (Fin p),
      _root_.HilbertModular.hilbertWeightTwoSlash
        (_root_.HilbertModular.HeckeCoset.mk (ratHeckeRep (N := N) 𝔞 v o)).rep.toGL
        (_root_.HilbertModular.HeckeCoset.mk (ratHeckeRep (N := N) 𝔞 v o)).rep.det_pos
        ((gamma0ToRat F).toFun 𝔞) z =
      _root_.HilbertModular.hilbertWeightTwoSlash
        (ratHeckeRep (N := N) 𝔞 v o).toGL (ratHeckeRep (N := N) 𝔞 v o).det_pos
        ((gamma0ToRat F).toFun 𝔞) z := fun o ↦
    _root_.HilbertModular.HeckeCoset.slash_rep_eq (ratHeckeRep (N := N) 𝔞 v o) (gamma0ToRat F) z
  simp_rw [hrep_eq]
  rw [Fintype.sum_option]
  let τ : UpperHalfPlane := z (Rat.castHom ℝ)
  let w : UpperHalfPlane := scaleUHP (mul_pos hpQ_pos hq_pos) τ
  have : Unique (ℚ →+* ℝ) := ⟨⟨Rat.castHom ℝ⟩, rat_realEmbedding_unique⟩
  have hdet_one : ∀ o : Option (Fin p),
      Matrix.det (ratHeckeRep (N := N) 𝔞 v o).toGL.val = 1 := fun o ↦ by
    have hg_pos : 0 < Matrix.det (ratHeckeRep (N := N) 𝔞 v o).toGL.val := by
      have h1 : (0 : ℝ) < ((Matrix.det (ratHeckeRep (N := N) 𝔞 v o).toGL.val : ℚ) : ℝ) :=
        (ratHeckeRep (N := N) 𝔞 v o).det_pos (Rat.castHom ℝ)
      exact_mod_cast h1
    exact rat_spanSingleton_pos_unique hg_pos zero_lt_one
      (by simpa using (ratHeckeRep (N := N) 𝔞 v o).spanSingleton_det_eq)
  have hnone :
      _root_.HilbertModular.hilbertWeightTwoSlash
        (ratHeckeRep (N := N) 𝔞 v none).toGL (ratHeckeRep (N := N) 𝔞 v none).det_pos
        ((gamma0ToRat F).toFun 𝔞) z =
      (p : ℂ) ^ 2 * (q : ℂ) *
        F ⟨(p : ℂ) * (w : ℂ), PaperLib.ModularForm.im_natCast_mul_pos hp.pos w⟩ := by
    rw [_root_.HilbertModular.hilbertWeightTwoSlash_apply, Fintype.prod_unique,
      rat_realEmbedding_unique default]
    have hval := ratHeckeRep_none_val (N := N) 𝔞 v
    have h10 : (ratHeckeRep (N := N) 𝔞 v none).toGL.val 1 0 = 0 := by rw [hval]; rfl
    have h11 : (ratHeckeRep (N := N) 𝔞 v none).toGL.val 1 1 = (p : ℚ)⁻¹ := by
      rw [hval]; rfl
    have h00 : (ratHeckeRep (N := N) 𝔞 v none).toGL.val 0 0 = (p : ℚ) := by rw [hval]; rfl
    have h01 : (ratHeckeRep (N := N) 𝔞 v none).toGL.val 0 1 = 0 := by rw [hval]; rfl
    have hpt : scaleUHP hq_pos (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ)
        (ratHeckeRep (N := N) 𝔞 v none).toGL • τ) =
        ⟨(p : ℂ) * (w : ℂ), PaperLib.ModularForm.im_natCast_mul_pos hp.pos w⟩ := by
      apply UpperHalfPlane.ext
      rw [scaleUHP_coe, UpperHalfPlane.coe_smul_of_det_pos
        (gl_rat_map_det_pos _ (ratHeckeRep (N := N) 𝔞 v none).det_pos)]
      simp only [UpperHalfPlane.num, UpperHalfPlane.denom, gl_rat_map_entry, h00, h01, h10, h11,
        w, scaleUHP_coe]
      have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      push_cast; field_simp; ring
    rw [hdet_one none, h10, h11]
    simp only [rat_ofReal_ratCast, Rat.cast_one, Rat.cast_zero, zero_mul, zero_add, Rat.cast_inv,
      Rat.cast_natCast, inv_inv, one_mul]
    change (p : ℂ) ^ 2 * ((q : ℂ) * F (scaleUHP hq_pos _)) = _
    rw [hpt]; ring
  have hsome : ∀ j : Fin p,
      _root_.HilbertModular.hilbertWeightTwoSlash
        (ratHeckeRep (N := N) 𝔞 v (some j)).toGL (ratHeckeRep (N := N) 𝔞 v (some j)).det_pos
        ((gamma0ToRat F).toFun 𝔞) z =
      (q : ℂ) * F ⟨((w : ℂ) + (j.val : ℂ)) / (p : ℂ),
        PaperLib.ModularForm.im_add_natCast_div_pos w j.val hp.pos⟩ := fun j ↦ by
    rw [_root_.HilbertModular.hilbertWeightTwoSlash_apply, Fintype.prod_unique,
      rat_realEmbedding_unique default]
    have hval := ratHeckeRep_some_val (N := N) 𝔞 v j
    have h10 : (ratHeckeRep (N := N) 𝔞 v (some j)).toGL.val 1 0 = 0 := by rw [hval]; rfl
    have h11 : (ratHeckeRep (N := N) 𝔞 v (some j)).toGL.val 1 1 = 1 := by rw [hval]; rfl
    have h00 : (ratHeckeRep (N := N) 𝔞 v (some j)).toGL.val 0 0 = 1 := by rw [hval]; rfl
    have h01 : (ratHeckeRep (N := N) 𝔞 v (some j)).toGL.val 0 1 = (j.val : ℚ) / ((p : ℚ) * q) := by
      rw [hval]; rfl
    have hpt : scaleUHP hq_pos (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ)
        (ratHeckeRep (N := N) 𝔞 v (some j)).toGL • τ) =
        ⟨((w : ℂ) + (j.val : ℂ)) / (p : ℂ),
          PaperLib.ModularForm.im_add_natCast_div_pos w j.val hp.pos⟩ := by
      apply UpperHalfPlane.ext
      rw [scaleUHP_coe, UpperHalfPlane.coe_smul_of_det_pos
        (gl_rat_map_det_pos _ (ratHeckeRep (N := N) 𝔞 v (some j)).det_pos)]
      simp only [UpperHalfPlane.num, UpperHalfPlane.denom, gl_rat_map_entry, h00, h01, h10, h11,
        w, scaleUHP_coe]
      have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq_pos.ne'
      push_cast; field_simp; ring
    rw [hdet_one (some j), h10, h11]
    simp only [rat_ofReal_ratCast, Rat.cast_one, Rat.cast_zero, zero_mul, zero_add, inv_one,
      one_pow, one_mul]
    change (q : ℂ) * F (scaleUHP hq_pos _) = _
    rw [hpt]
  rw [hnone]
  simp_rw [hsome]
  have hchar := PaperLib.ModularForm.coe_heckeTCuspNat_prime_of_χ_one (N := N) (p := p) 2 hp hpN
    (TauCeti.restrict_mem_cuspFormCharSpace_one F) w
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rw [hchar]
  simp only [CuspForm.coe_restrict, show (2 : ℤ) - 1 = 1 by norm_num, zpow_one]
  rw [mul_add]
  congr 1
  · ring
  · rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (q : ℂ) * F _ = (p : ℂ) * (q : ℂ) * ((p : ℂ)⁻¹ * F _)
    field_simp

private lemma isHeckeEigenformAt_gamma0ToRat_iff {N : ℕ} [NeZero N]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))
    (hvn : ¬ v.asIdeal ∣ Ideal.span {(N : 𝓞 ℚ)}) (lam : ℂ)
    (F : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) :
    let p := Ideal.absNorm v.asIdeal
    have hp : p.Prime := NumberTheory.ArtinNewformInterop.ratHeightOne_absNorm_prime v
    _root_.HilbertModular.IsHeckeEigenformAt v hvn lam (gamma0ToRat F) ↔
      HeckeRing.GL2.heckeTCuspNat (N := N) 2 p (_hn := ⟨hp.ne_zero⟩)
          (CuspForm.restrict (CongruenceSubgroup.Gamma1_map_le_Gamma0_map N) F) =
        lam • CuspForm.restrict (CongruenceSubgroup.Gamma1_map_le_Gamma0_map N) F := by
  intro p hp
  have hpQ_pos : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp.pos
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpos_mul : ∀ 𝔞 : {I : FractionalIdeal (𝓞 ℚ)⁰ ℚ // I ≠ 0},
      ratFractionalIdealPosGen ⟨(v.asIdeal : FractionalIdeal (𝓞 ℚ)⁰ ℚ) * 𝔞.val,
        mul_ne_zero (FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot) 𝔞.property⟩ =
        (p : ℚ) * ratFractionalIdealPosGen 𝔞 := fun 𝔞 ↦ by
    apply ratFractionalIdealPosGen_eq_of_span (mul_pos hpQ_pos (ratFractionalIdealPosGen_pos 𝔞))
    rw [map_mul, ratFractionalIdealPosGen_span 𝔞]
    congr 1
    rw [← Rat.RingOfIntegers.ideal_span_absNorm_eq_self v.asIdeal,
      FractionalIdeal.coeIdeal_span_singleton]; simp [p]
  rw [_root_.HilbertModular.isHeckeEigenformAt_iff]
  constructor
  · intro heig
    ext w
    have hq_inv : (0 : ℚ) < (p : ℚ)⁻¹ := inv_pos.mpr hpQ_pos
    have h1 := heig ⟨1, one_ne_zero⟩ (fun _ ↦ scaleUHP hq_inv w)
    rw [heckeOpApply_gamma0ToRat] at h1
    change (p : ℂ) * (ratFractionalIdealPosGen ⟨1, one_ne_zero⟩ : ℂ) *
        HeckeRing.GL2.heckeTCuspNat (N := N) 2 p (_hn := ⟨hp.ne_zero⟩)
          (CuspForm.restrict (CongruenceSubgroup.Gamma1_map_le_Gamma0_map N) F)
          (scaleUHP _ (scaleUHP hq_inv w)) =
        lam * ((ratFractionalIdealPosGen ⟨(v.asIdeal : FractionalIdeal (𝓞 ℚ)⁰ ℚ) * 1, _⟩ : ℂ) *
          F (scaleUHP _ (scaleUHP hq_inv w))) at h1
    have hpt1 : scaleUHP (mul_pos hpQ_pos (ratFractionalIdealPosGen_pos ⟨1, one_ne_zero⟩))
        (scaleUHP hq_inv w) = w := by
      apply UpperHalfPlane.ext
      rw [scaleUHP_coe, scaleUHP_coe, ratFractionalIdealPosGen_one]; push_cast; field_simp
    have hpt2 : scaleUHP (ratFractionalIdealPosGen_pos ⟨(v.asIdeal : FractionalIdeal (𝓞 ℚ)⁰ ℚ) * 1,
        mul_ne_zero (FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot) one_ne_zero⟩)
        (scaleUHP hq_inv w) = w := by
      apply UpperHalfPlane.ext
      rw [scaleUHP_coe, scaleUHP_coe, hpos_mul ⟨1, one_ne_zero⟩, ratFractionalIdealPosGen_one]
      push_cast; field_simp
    rw [hpt1, hpt2, hpos_mul ⟨1, one_ne_zero⟩, ratFractionalIdealPosGen_one] at h1
    simp only [Rat.cast_one, mul_one, Rat.cast_natCast] at h1
    have h2 : (p : ℂ) * (HeckeRing.GL2.heckeTCuspNat (N := N) 2 p (_hn := ⟨hp.ne_zero⟩)
        (CuspForm.restrict (CongruenceSubgroup.Gamma1_map_le_Gamma0_map N) F) w) =
        (p : ℂ) * (lam * F w) := by linear_combination h1
    exact mul_left_cancel₀ hpC h2
  · intro hT 𝔞 z
    rw [heckeOpApply_gamma0ToRat, hT]
    have hpt : scaleUHP (mul_pos hpQ_pos (ratFractionalIdealPosGen_pos 𝔞)) (z (Rat.castHom ℝ)) =
        scaleUHP (ratFractionalIdealPosGen_pos ⟨(v.asIdeal : FractionalIdeal (𝓞 ℚ)⁰ ℚ) * 𝔞.val,
          mul_ne_zero (FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot) 𝔞.property⟩)
          (z (Rat.castHom ℝ)) := by
      apply UpperHalfPlane.ext; rw [scaleUHP_coe, scaleUHP_coe, hpos_mul 𝔞]
    change (p : ℂ) * (ratFractionalIdealPosGen 𝔞 : ℂ) * (lam * F (scaleUHP _ _)) =
      lam * ((ratFractionalIdealPosGen ⟨(v.asIdeal : FractionalIdeal (𝓞 ℚ)⁰ ℚ) * 𝔞.val, _⟩ : ℂ) *
        F (scaleUHP _ _))
    rw [← hpt, hpos_mul 𝔞]; push_cast; ring

end FourierAndHeckeBridge

section OldformAndStrictNewness

private lemma cast_weightTwoCuspForm_ne_zero {I J : Ideal (𝓞 ℚ)} (hIJ : I = J)
    {g : _root_.HilbertModular.WeightTwoCuspForm ℚ I} (hg : g ≠ 0) :
    (hIJ ▸ g : _root_.HilbertModular.WeightTwoCuspForm ℚ J) ≠ 0 := by
  subst hIJ; exact hg

private lemma cast_isHeckeEigenformAt {I J : Ideal (𝓞 ℚ)} (hIJ : I = J)
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)} {hI : ¬ v.asIdeal ∣ I} {lam : ℂ}
    {g : _root_.HilbertModular.WeightTwoCuspForm ℚ I}
    (hg : _root_.HilbertModular.IsHeckeEigenformAt v hI lam g) :
    _root_.HilbertModular.IsHeckeEigenformAt v (hIJ ▸ hI) lam
      (hIJ ▸ g : _root_.HilbertModular.WeightTwoCuspForm ℚ J) := by
  subst hIJ; exact hg

private lemma ratToGamma0_mem_cuspFormsOldGamma0_of_mem_oldformSubmodule {N : ℕ} [NeZero N]
    {f : _root_.HilbertModular.WeightTwoCuspForm ℚ (Ideal.span {(N : 𝓞 ℚ)})}
    (hf : f ∈ _root_.HilbertModular.oldformSubmodule ℚ (Ideal.span {(N : 𝓞 ℚ)})) :
    ratToGamma0 f ∈ ModularForm.cuspFormsOldGamma0 N 2 := by
  have hle : _root_.HilbertModular.oldformSubmodule ℚ (Ideal.span {(N : 𝓞 ℚ)}) ≤
      (ModularForm.cuspFormsOldGamma0 N 2).comap (ratCuspFormEquivGamma0 N).toLinearMap := by
    rw [_root_.HilbertModular.oldformSubmodule_def]
    refine iSup_le fun ⟨m, hm_ne, hm_dvd, hm_neN⟩ ↦ iSup_le fun ⟨d, hd_ne, hdm_dvd⟩ ↦ ?_
    rintro _ ⟨g, rfl⟩
    rw [Submodule.mem_comap, ModularForm.mem_cuspFormsOldGamma0_iff]
    let M : ℕ := Ideal.absNorm m
    let D : ℕ := Ideal.absNorm d
    have hM_ne : M ≠ 0 := by rw [ne_eq, Ideal.absNorm_eq_zero_iff]; exact hm_ne
    have hD_ne : D ≠ 0 := by rw [ne_eq, Ideal.absNorm_eq_zero_iff]; exact hd_ne
    have : NeZero M := ⟨hM_ne⟩
    have : NeZero D := ⟨hD_ne⟩
    have hm_eq : Ideal.span {(M : 𝓞 ℚ)} = m := Rat.RingOfIntegers.ideal_span_absNorm_eq_self m
    have hd_eq : Ideal.span {(D : 𝓞 ℚ)} = d := Rat.RingOfIntegers.ideal_span_absNorm_eq_self d
    have hDM_dvd : D * M ∣ N := by
      have h1 : Ideal.absNorm (d * m) ∣ Ideal.absNorm (Ideal.span {(N : 𝓞 ℚ)}) :=
        Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hdm_dvd)
      rwa [map_mul, NumberTheory.ArtinNewformInterop.ratIdeal_span_absNorm] at h1
    have hM_neN : M ≠ N := fun hMN ↦ hm_neN (by rw [← hm_eq, hMN])
    let g' : _root_.HilbertModular.WeightTwoCuspForm ℚ (Ideal.span {(M : 𝓞 ℚ)}) := hm_eq.symm ▸ g
    let G : CuspForm ((CongruenceSubgroup.Gamma0 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2 :=
      ratToGamma0 g'
    have hg_eq : g' = gamma0ToRat G := (ratToGamma0_left_inv g').symm
    have hd_gen : ratFractionalIdealPosGen ⟨(d : FractionalIdeal (𝓞 ℚ)⁰ ℚ) * 1,
        mul_ne_zero (FractionalIdeal.coeIdeal_ne_zero.mpr hd_ne) one_ne_zero⟩ = (D : ℚ) := by
      apply ratFractionalIdealPosGen_eq_of_span (Nat.cast_pos.mpr (NeZero.pos D))
      change FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ (D : ℚ) =
        (d : FractionalIdeal (𝓞 ℚ)⁰ ℚ) * 1
      rw [mul_one, ← hd_eq, FractionalIdeal.coeIdeal_span_singleton]; simp
    have hres_eq :
        CuspForm.restrict (CongruenceSubgroup.Gamma1_map_le_Gamma0_map N)
          (ratCuspFormEquivGamma0 N (_root_.HilbertModular.degeneracyLift hm_ne hd_ne hdm_dvd g)) =
        (D : ℂ) • TauCeti.CuspForm.levelRaise D
          (TauCeti.Gamma1_map_le_conjAct_scaleGL_of_dvd hDM_dvd)
          (CuspForm.restrict (CongruenceSubgroup.Gamma1_map_le_Gamma0_map M) G) := by
      ext τ
      have hcast_toFun : ∀ (I J : Ideal (𝓞 ℚ)) (hIJ : I = J)
          (u : _root_.HilbertModular.WeightTwoCuspForm ℚ I) 𝔞 z,
          (hIJ ▸ u : _root_.HilbertModular.WeightTwoCuspForm ℚ J).toFun 𝔞 z = u.toFun 𝔞 z := by
        intro I J hIJ u 𝔞 z; subst hIJ; rfl
      have h1 : (ratCuspFormEquivGamma0 N
          (_root_.HilbertModular.degeneracyLift hm_ne hd_ne hdm_dvd g)) τ =
          g'.toFun ⟨(d : FractionalIdeal (𝓞 ℚ)⁰ ℚ) * 1,
            mul_ne_zero (FractionalIdeal.coeIdeal_ne_zero.mpr hd_ne) one_ne_zero⟩ (fun _ ↦ τ) := by
        change (_root_.HilbertModular.degeneracyLift hm_ne hd_ne hdm_dvd g).toFun
          ⟨1, one_ne_zero⟩ (fun _ ↦ τ) = _
        rw [_root_.HilbertModular.degeneracyLift_apply, hcast_toFun m _ hm_eq.symm g]
      change (ratCuspFormEquivGamma0 N
          (_root_.HilbertModular.degeneracyLift hm_ne hd_ne hdm_dvd g)) τ = _
      rw [h1, hg_eq, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        TauCeti.CuspForm.levelRaise_apply, CuspForm.coe_restrict]
      change (ratFractionalIdealPosGen _ : ℂ) * G (scaleUHP _ τ) =
        (D : ℂ) * G (TauCeti.scaleGL D • τ)
      have hpt : scaleUHP (ratFractionalIdealPosGen_pos ⟨(d : FractionalIdeal (𝓞 ℚ)⁰ ℚ) * 1,
          mul_ne_zero (FractionalIdeal.coeIdeal_ne_zero.mpr hd_ne) one_ne_zero⟩) τ =
          TauCeti.scaleGL D • τ := by
        apply UpperHalfPlane.ext
        rw [scaleUHP_coe, hd_gen, TauCeti.coe_scaleGL_smul]; simp
      rw [hpt, hd_gen]; simp
    change CuspForm.restrict (CongruenceSubgroup.Gamma1_map_le_Gamma0_map N)
        (ratCuspFormEquivGamma0 N (_root_.HilbertModular.degeneracyLift hm_ne hd_ne hdm_dvd g)) ∈ _
    rw [hres_eq]
    refine Submodule.smul_mem _ _ ?_
    rw [TauCeti.cuspFormsOld_def]
    exact TauCeti.levelRaise_mem_cuspFormsOldOf hDM_dvd hM_neN 2 _
  exact hle hf

private lemma not_exists_lower_eigenform_of_newform {N : ℕ} [NeZero N]
    (f_cl : HeckeRing.GL2.Newform N 2) (hfχ : f_cl.χ = 1)
    (m : Ideal (𝓞 ℚ)) (hm : m ≠ ⊥) (hmdvd : m ∣ Ideal.span {(N : 𝓞 ℚ)})
    (hmne : m ≠ Ideal.span {(N : 𝓞 ℚ)}) (g : _root_.HilbertModular.WeightTwoCuspForm ℚ m)
    (hg_ne : g ≠ 0) :
    ¬ ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ),
        ¬ v.asIdeal ∣ Ideal.span {(N : 𝓞 ℚ)} → ∀ (hvm : ¬ v.asIdeal ∣ m),
          _root_.HilbertModular.IsHeckeEigenformAt v hvm
            ((UpperHalfPlane.qExpansion 1 f_cl.toCuspForm).coeff (Ideal.absNorm v.asIdeal)) g := by
  intro heig
  let M : ℕ := Ideal.absNorm m
  have hM_ne : M ≠ 0 := by rw [ne_eq, Ideal.absNorm_eq_zero_iff]; exact hm
  have : NeZero M := ⟨hM_ne⟩
  have hm_eq : Ideal.span {(M : 𝓞 ℚ)} = m := Rat.RingOfIntegers.ideal_span_absNorm_eq_self m
  have hMN : M ∣ N := by
    have h1 := Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hmdvd)
    rwa [NumberTheory.ArtinNewformInterop.ratIdeal_span_absNorm] at h1
  have hM_neN : M ≠ N := fun h ↦ hmne (by rw [← hm_eq, h])
  let g' : _root_.HilbertModular.WeightTwoCuspForm ℚ (Ideal.span {(M : 𝓞 ℚ)}) := hm_eq.symm ▸ g
  have hg'_ne : g' ≠ 0 := cast_weightTwoCuspForm_ne_zero hm_eq.symm hg_ne
  let G : CuspForm ((CongruenceSubgroup.Gamma0 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2 :=
    ratToGamma0 g'
  have hG_ne : G ≠ 0 := fun h0 ↦ hg'_ne (by
    have := congrArg gamma0ToRat h0
    rw [ratToGamma0_left_inv] at this
    exact this.trans (by ext 𝔞 z; change (ratFractionalIdealPosGen 𝔞 : ℂ) * (0 : ℂ) = 0; simp))
  let res := CuspForm.restrictₗ (2 : ℤ) ℂ (CongruenceSubgroup.Gamma1_map_le_Gamma0_map M)
  have hresG_ne : res G ≠ 0 := fun h0 ↦ hG_ne (by
    ext τ
    have h := congrArg (fun F : CuspForm _ 2 ↦ F τ) h0
    simpa [res, CuspForm.restrictₗ_apply] using h)
  let ι := {p : ℕ // p.Prime ∧ Nat.Coprime p N}
  let T : ι → Module.End ℂ
      (CuspForm ((CongruenceSubgroup.Gamma1 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) :=
    fun p ↦ HeckeRing.GL2.heckeTCuspNat (N := M) 2 p.val (_hn := ⟨p.property.1.ne_zero⟩)
  let eigF : ι → ℂ := fun p ↦ f_cl.eigenvalue ⟨p.val, p.property.1.pos⟩ p.property.2
  have hresG_eig : res G ∈ ⨅ p : ι, (T p).eigenspace (eigF p) := by
    refine (Submodule.mem_iInf _).mpr fun p ↦ Module.End.mem_eigenspace_iff.mpr ?_
    let v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) :=
      Rat.HeightOneSpectrum.primesEquiv.symm ⟨p.val, p.property.1⟩
    have hv_norm : Ideal.absNorm v.asIdeal = p.val := by
      rw [Rat.HeightOneSpectrum.absNorm_asIdeal]
      exact congrArg Subtype.val
        ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply ⟨p.val, p.property.1⟩)
    have hvn : ¬ v.asIdeal ∣ Ideal.span {(N : 𝓞 ℚ)} := by
      rw [NumberTheory.ArtinNewformInterop.ratHeightOne_dvd_span_iff, hv_norm]
      exact p.property.1.coprime_iff_not_dvd.mp p.property.2
    have hvm : ¬ v.asIdeal ∣ m := fun h ↦ hvn (h.trans hmdvd)
    have hvM : ¬ v.asIdeal ∣ Ideal.span {(M : 𝓞 ℚ)} := hm_eq.symm ▸ hvm
    have heig_v := heig v hvn hvm
    have heig_g' : _root_.HilbertModular.IsHeckeEigenformAt v hvM (eigF p) (gamma0ToRat G) := by
      change _root_.HilbertModular.IsHeckeEigenformAt v hvM (eigF p) (gamma0ToRat (ratToGamma0 g'))
      rw [ratToGamma0_left_inv g']
      have hlam : eigF p = (UpperHalfPlane.qExpansion 1 f_cl.toCuspForm).coeff p.val :=
        NumberTheory.ArtinNewformInterop.newform_eigenvalue_eq_qExpansion_coeff f_cl
          ⟨p.val, p.property.1.pos⟩ p.property.2
      rw [hlam, ← hv_norm]
      exact cast_isHeckeEigenformAt hm_eq.symm heig_v
    have hT_eq := (isHeckeEigenformAt_gamma0ToRat_iff v hvM (eigF p) G).mp heig_g'
    have hp_cast : Ideal.absNorm v.asIdeal = p.val := hv_norm
    simpa [T, res, CuspForm.restrictₗ_apply, hp_cast] using hT_eq
  let eigBlock : ModularForm.NewformBlockIndex M 2 → ι → ℂ := fun j p ↦
    let _ : NeZero j.1.val := ⟨(Nat.pos_of_mem_divisors j.1.property).ne'⟩
    j.2.val.eigenvalue ⟨p.val, p.property.1.pos⟩
      (p.property.2.coprime_dvd_right ((Nat.dvd_of_mem_divisors j.1.property).trans hMN))
  have hblock_le : ∀ j : ModularForm.NewformBlockIndex M 2,
      (ModularForm.cuspFormsNewformBlockOfIndex 2 j).map res ≤
        ⨅ p : ι, (T p).eigenspace (eigBlock j p) := by
    intro j
    let _ : NeZero j.1.val := ⟨(Nat.pos_of_mem_divisors j.1.property).ne'⟩
    change (ModularForm.cuspFormsNewformBlock
        (Nat.dvd_of_mem_divisors j.1.property) j.2.val j.2.property).map
        res ≤ _
    rw [ModularForm.cuspFormsNewformBlock_def, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨e, rfl⟩, rfl⟩
    have : NeZero e.val := ⟨(Nat.pos_of_mem_divisors e.property).ne'⟩
    refine (Submodule.mem_iInf _).mpr fun p ↦ Module.End.mem_eigenspace_iff.mpr ?_
    rw [CuspForm.restrictₗ_apply, ModularForm.restrict_levelRaiseNewformGamma0]
    exact j.2.val.heckeTCuspNat_levelRaise_eq_eigenvalue_smul
      (mul_comm j.1.val e.val ▸ Nat.mul_dvd_of_dvd_div
        (Nat.dvd_of_mem_divisors j.1.property) (Nat.dvd_of_mem_divisors e.property))
      p.property.1 (p.property.2.coprime_dvd_right hMN)
  have hneq : ∀ j : ModularForm.NewformBlockIndex M 2, eigBlock j ≠ eigF := by
    intro j heq
    let _ : NeZero j.1.val := ⟨(Nat.pos_of_mem_divisors j.1.property).ne'⟩
    have hM'M : j.1.val ∣ M := Nat.dvd_of_mem_divisors j.1.property
    have hχ : j.2.val.χ.comp (ZMod.unitsMap (Nat.dvd_lcm_left j.1.val N)) =
        f_cl.χ.comp (ZMod.unitsMap (Nat.dvd_lcm_right j.1.val N)) := by
      rw [j.2.property, hfχ]; ext; simp
    have hlevel := (NumberTheory.ArtinNewformInterop.newform_level_eq_of_agree_awayFromLevel
      j.2.val f_cl hχ (S := ∅) fun p hp _ hpN _ ↦ congrFun heq ⟨p, hp, hpN⟩).1
    have hleM : j.1.val ≤ M := Nat.le_of_dvd (NeZero.pos M) hM'M
    have hltN : M < N := lt_of_le_of_ne (Nat.le_of_dvd (NeZero.pos N) hMN) hM_neN
    omega
  have hmem_sup : res G ∈ ⨆ j : ModularForm.NewformBlockIndex M 2,
      ⨅ p : ι, (T p).eigenspace (eigBlock j p) := by
    have hG_top : G ∈ ⨆ j : ModularForm.NewformBlockIndex M 2,
        ModularForm.cuspFormsNewformBlockOfIndex 2 j := by
      rw [ModularForm.iSup_cuspFormsNewformBlock_eq_top M 2]; trivial
    have h1 : res G ∈ (⨆ j : ModularForm.NewformBlockIndex M 2,
        ModularForm.cuspFormsNewformBlockOfIndex 2 j).map res :=
      Submodule.mem_map_of_mem hG_top
    rw [Submodule.map_iSup] at h1
    exact (iSup_mono hblock_le) h1
  have hsup_le : (⨆ j : ModularForm.NewformBlockIndex M 2,
        ⨅ p : ι, (T p).eigenspace (eigBlock j p)) ≤
      ⨆ (μ : ι → ℂ) (_ : μ ≠ eigF), ⨅ p : ι, (T p).eigenspace (μ p) :=
    iSup_le fun j ↦ le_iSup₂_of_le (eigBlock j) (hneq j) le_rfl
  have hdisj := iSupIndep_def.mp (TauCeti.iSupIndep_iInf_eigenspace T) eigF
  exact hresG_ne ((Submodule.disjoint_def.mp hdisj) (res G) hresG_eig (hsup_le hmem_sup))

end OldformAndStrictNewness

section RationalHilbertModularity

private lemma isHilbertModular_of_level_eq {E : WeierstrassCurve ℚ} [E.IsElliptic]
    {n : Ideal (𝓞 ℚ)} (hn : n = E.algorithmicConductor (𝓞 ℚ))
    (f : _root_.HilbertModular.Newform ℚ n) (hf_cf : f.coeffField = ⊥)
    (hf_tr : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ), ¬ v.asIdeal ∣ n →
      (E.minimal (Localization.AtPrime v.asIdeal)).HasGoodReduction
        (Localization.AtPrime v.asIdeal) ∧
      (((E.minimal (Localization.AtPrime v.asIdeal)).reduction
          (Localization.AtPrime v.asIdeal)).frobeniusTrace : f.coeffField) =
        (f.heckeEigenvalue v : f.coeffField)) :
    E.IsHilbertModular ℚ := by
  subst hn
  exact (WeierstrassCurve.isHilbertModular_iff (K := ℚ) (W := E)).mpr ⟨f, hf_cf, hf_tr⟩

/-- **Hilbert modularity of elliptic curves over $\mathbb{Q}$**: every elliptic curve $E/\mathbb{Q}$
is Hilbert modular over $\mathbb{Q}$, deduced as a corollary of conductor-level classical
modularity (`WeierstrassCurve.isModular_at_conductor`). -/
@[megatheorem_corollary]
theorem isHilbertModular_rat (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    E.IsHilbertModular ℚ := by
  obtain ⟨hN_ne, f_cl, hfχ, hf_L⟩ := WeierstrassCurve.isModular_at_conductor E
  let N : ℕ := Ideal.absNorm (E.algorithmicConductor ℤ)
  have hcond : E.algorithmicConductor (𝓞 ℚ) = Ideal.span {(N : 𝓞 ℚ)} :=
    algorithmicConductor_ringOfIntegers_rat_eq_span E
  let F : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2 :=
    f_cl.toCuspFormGamma0 hfχ
  have hbot_nf : NumberField (⊥ : IntermediateField ℚ ℂ) := by
    let e : ℚ ≃ₐ[ℚ] (⊥ : IntermediateField ℚ ℂ) := (IntermediateField.botEquiv ℚ ℂ).symm
    have : FiniteDimensional ℚ (⊥ : IntermediateField ℚ ℂ) :=
      Module.Finite.equiv e.toLinearEquiv
    exact ⟨⟩
  let f_span : _root_.HilbertModular.Newform ℚ (Ideal.span {(N : 𝓞 ℚ)}) :=
    { toCuspForm := gamma0ToRat F
      coeffField := ⊥
      numberField_coeffField := hbot_nf
      heckeEigenvalue := fun v ↦
        ((E.LFunction (Ideal.absNorm v.asIdeal) : ℤ) : 𝓞 (⊥ : IntermediateField ℚ ℂ))
      level_ne_bot := by
        intro h0
        have := congrArg Ideal.absNorm h0
        rw [NumberTheory.ArtinNewformInterop.ratIdeal_span_absNorm, Ideal.absNorm_bot] at this
        exact NeZero.ne N this
      coeffField_eq_adjoin_cofinite := fun S _ ↦ by
        refine le_antisymm bot_le ?_
        rw [IntermediateField.adjoin_le_iff]
        rintro _ ⟨v, rfl⟩
        exact IntermediateField.intCast_mem ⊥ (E.LFunction (Ideal.absNorm v.val.asIdeal))
      heckeEigenvalue_bound := fun v hvn σ ↦ by
        have hndvd : ¬ v.asIdeal ∣ E.algorithmicConductor (𝓞 ℚ) := hcond.symm ▸ hvn
        have hhasse := (rat_goodReduction_frobeniusTrace_and_hasse E v hndvd).2.2
        have hcast :
            σ ((((E.LFunction (Ideal.absNorm v.asIdeal) : ℤ) :
              𝓞 (⊥ : IntermediateField ℚ ℂ)) : (⊥ : IntermediateField ℚ ℂ))) =
              (E.LFunction (Ideal.absNorm v.asIdeal) : ℂ) := by
          simp
        rw [hcast, Complex.norm_intCast]
        exact hhasse
      fourierCoeffOne_toCuspForm := by
        rw [fourierCoeffOne_gamma0ToRat, HeckeRing.GL2.Newform.coe_toCuspFormGamma0 f_cl hfχ,
          hf_L 1, WeierstrassCurve.LFunction_one, Int.cast_one]
      isHeckeEigenformAt_toCuspForm := fun v hvn ↦ by
        have hp : (Ideal.absNorm v.asIdeal).Prime :=
          NumberTheory.ArtinNewformInterop.ratHeightOne_absNorm_prime v
        have hcoe :
            (((((E.LFunction (Ideal.absNorm v.asIdeal) : ℤ) :
              𝓞 (⊥ : IntermediateField ℚ ℂ)) : (⊥ : IntermediateField ℚ ℂ)) : ℂ)) =
              (UpperHalfPlane.qExpansion 1 ⇑f_cl.toCuspForm).coeff (Ideal.absNorm v.asIdeal) := by
          rw [hf_L (Ideal.absNorm v.asIdeal)]; simp
        rw [hcoe]
        refine (isHeckeEigenformAt_gamma0ToRat_iff v hvn _ F).mpr ?_
        rw [HeckeRing.GL2.Newform.restrict_toCuspFormGamma0 f_cl hfχ]
        exact f_cl.heckeTCuspNat_eq_qExpansion_coeff_smul hp
      not_mem_oldformSubmodule := fun hold ↦ by
        have h1 := ratToGamma0_mem_cuspFormsOldGamma0_of_mem_oldformSubmodule hold
        rw [ratToGamma0_right_inv, ModularForm.mem_cuspFormsOldGamma0_iff,
          HeckeRing.GL2.Newform.restrict_toCuspFormGamma0 f_cl hfχ] at h1
        exact NumberTheory.ArtinNewformInterop.newform_not_mem_cuspFormsOld f_cl h1
      not_exists_lower_eigenform := fun m hm hmdvd hmne g hg_ne heig ↦ by
        apply not_exists_lower_eigenform_of_newform f_cl hfχ m hm hmdvd hmne g hg_ne
        intro v hvn hvm
        have heig' := heig v hvn hvm
        rw [hf_L (Ideal.absNorm v.asIdeal)]
        simpa using heig'
      badPrimeEigenvalue := fun v hdvd ↦ by
        have hdvd' : v.asIdeal ∣ E.algorithmicConductor (𝓞 ℚ) := hcond.symm ▸ hdvd
        obtain ⟨hadd, hmult⟩ := rat_badReduction_LFunction_eq E v hdvd'
        refine ⟨fun hsq ↦ ?_, fun hnsq ↦ ?_⟩
        · rw [hadd (hcond.symm ▸ hsq)]; simp
        · rcases hmult (fun h ↦ hnsq (hcond ▸ h)) with h1 | hm1
          · left; rw [h1]; simp
          · right; rw [hm1]; simp }
  refine isHilbertModular_of_level_eq hcond.symm f_span rfl fun v hndvd ↦ ?_
  have hndvd' : ¬ v.asIdeal ∣ E.algorithmicConductor (𝓞 ℚ) := hcond.symm ▸ hndvd
  have hgood := (rat_goodReduction_frobeniusTrace_and_hasse E v hndvd').1
  have htr := (rat_goodReduction_frobeniusTrace_and_hasse E v hndvd').2.1
  refine ⟨hgood, ?_⟩
  change ((((E.minimal (Localization.AtPrime v.asIdeal)).reduction
      (Localization.AtPrime v.asIdeal)).frobeniusTrace : ℤ) : (⊥ : IntermediateField ℚ ℂ)) =
    (((E.LFunction (Ideal.absNorm v.asIdeal) : ℤ) :
      𝓞 (⊥ : IntermediateField ℚ ℂ)) : (⊥ : IntermediateField ℚ ℂ))
  rw [htr]; simp

end RationalHilbertModularity

end PaperLib.HilbertModular
