/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.MargulisCusp
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Hyperbolic Volume, Borel Fundamental Domains, and Simultaneous Diagonalization

This file establishes the volume-theoretic and linear-algebraic foundation for cusp decomposition:

1. **Hyperbolic Volume & Finite Covolume**: defines `upperHalfSpaceVolume` as the Riemannian
   volume of `UpperHalfSpace E`, proves isometry invariance, the explicit coordinate integral
   `∫⁻ p, t⁻¹ ^ (finrank ℝ E + 1) ∂volume`, constructs strict Borel fundamental domains for
   discrete torsion-free subgroups, and defines `HasFiniteCovolume`.
2. **Simultaneous Unitary Diagonalization & Dirichlet Pigeonhole**: simultaneously diagonalizes
   commuting orthogonal operators over `ℂ` and extracts small-rotation products with controlled
   exponents via Dirichlet's box principle.
-/

@[expose] public section

open Bundle MeasureTheory Set Filter Function
open scoped ContDiff Manifold ENNReal InnerProductSpace Topology Pointwise

noncomputable section

namespace TauCeti

/-! ### 1. Hyperbolic Volume on `UpperHalfSpace E` and `HasFiniteCovolume` -/

section HyperbolicVolume

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- Homeomorphism identifying `UpperHalfSpace E` with the open upper half-space
`{p : WithLp 2 (E × ℝ) | 0 < p.snd}`. -/
def upperHalfSpaceHomeomorphHalfSpace :
    UpperHalfSpace E ≃ₜ {p : WithLp 2 (E × ℝ) | 0 < p.snd} where
  toFun x := ⟨(x : WithLp 2 (E × ℝ)),
    show 0 < (x : WithLp 2 (E × ℝ)).snd from
      (UpperHalfSpace.snd_coe x).symm ▸ UpperHalfSpace.height_pos x⟩
  invFun p := UpperHalfSpace.mk p.val p.property
  left_inv x := UpperHalfSpace.mk_coe x
  right_inv p := Subtype.ext (UpperHalfSpace.coe_mk p.val p.property)
  continuous_toFun := UpperHalfSpace.contMDiff_coe.continuous.subtype_mk _
  continuous_invFun := continuous_upperHalfSpace_of_coe (by
    have h : UpperHalfSpace.coe ∘
        (fun p : {p : WithLp 2 (E × ℝ) | 0 < p.snd} ↦ UpperHalfSpace.mk p.val p.property) =
        Subtype.val := funext fun p ↦ UpperHalfSpace.coe_mk p.val p.property
    rw [h]; exact continuous_subtypeVal)

omit [FiniteDimensional ℝ E] in
@[simp]
theorem upperHalfSpaceHomeomorphHalfSpace_coe (x : UpperHalfSpace E) :
    (upperHalfSpaceHomeomorphHalfSpace x : WithLp 2 (E × ℝ)) = x := rfl

omit [FiniteDimensional ℝ E] in
@[simp]
theorem upperHalfSpaceHomeomorphHalfSpace_symm_apply (p : {p : WithLp 2 (E × ℝ) | 0 < p.snd}) :
    upperHalfSpaceHomeomorphHalfSpace.symm p = UpperHalfSpace.mk p.val p.property := rfl

omit [FiniteDimensional ℝ E] in
theorem continuous_cayleyToHyperboloid : Continuous (cayleyToHyperboloid (E := E)) := by
  refine Continuous.subtype_mk ?_ _
  have hcoe : Continuous (UpperHalfSpace.coe : UpperHalfSpace E → WithLp 2 (E × ℝ)) :=
    UpperHalfSpace.contMDiff_coe.continuous
  have hfst : Continuous fun p : UpperHalfSpace E ↦ (p : WithLp 2 (E × ℝ)).fst :=
    (WithLp.fstL 2 ℝ E ℝ).continuous.comp hcoe
  have hsnd : Continuous fun p : UpperHalfSpace E ↦ (p : WithLp 2 (E × ℝ)).snd :=
    (WithLp.sndL 2 ℝ E ℝ).continuous.comp hcoe
  have hne : ∀ p : UpperHalfSpace E, (p : WithLp 2 (E × ℝ)).snd ≠ 0 := fun p ↦
    ((UpperHalfSpace.snd_coe p).symm ▸ UpperHalfSpace.height_pos p).ne'
  have h2ne : ∀ p : UpperHalfSpace E, 2 * (p : WithLp 2 (E × ℝ)).snd ≠ 0 := fun p ↦
    mul_ne_zero two_ne_zero (hne p)
  refine Continuous.prodMk ?_ ?_
  · exact (((continuous_const.add (hfst.norm.pow 2)).add (hsnd.pow 2)).div
      (continuous_const.mul hsnd) h2ne)
  · refine (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.comp (Continuous.prodMk ?_ ?_)
    · exact (hsnd.inv₀ hne).smul hfst
    · exact ((((hfst.norm.pow 2).add (hsnd.pow 2)).sub continuous_const).div
        (continuous_const.mul hsnd) h2ne)

omit [FiniteDimensional ℝ E] in
theorem continuous_hyperboloidDist_left (q₀ : hyperboloid (WithLp 2 (E × ℝ))) :
    Continuous (fun q : hyperboloid (WithLp 2 (E × ℝ)) ↦ Hyperboloid.hyperboloidDist q₀ q) := by
  let g : hyperboloid (WithLp 2 (E × ℝ)) → ℝ :=
    fun q ↦ -lorentzForm (q₀ : ℝ × WithLp 2 (E × ℝ)) (q : ℝ × WithLp 2 (E × ℝ))
  have hg_cont : Continuous g :=
    ((lorentzForm (q₀ : ℝ × WithLp 2 (E × ℝ))).continuous.comp continuous_subtypeVal).neg
  have h : (fun q : hyperboloid (WithLp 2 (E × ℝ)) ↦ Hyperboloid.hyperboloidDist q₀ q) =
      fun q ↦ Real.log (g q + √(g q ^ 2 - 1)) := funext fun q ↦ by
    rw [Hyperboloid.hyperboloidDist_def]; rfl
  rw [h]
  refine Continuous.log (hg_cont.add (((hg_cont.pow 2).sub continuous_const).sqrt)) fun q ↦ ?_
  have hge1 : 1 ≤ g q := by
    have hc : g q = Real.cosh (Hyperboloid.hyperboloidDist q₀ q) :=
      (Hyperboloid.cosh_hyperboloidDist q₀ q).symm
    rw [hc]; exact Real.one_le_cosh _
  have hsq_nn : 0 ≤ √(g q ^ 2 - 1) := Real.sqrt_nonneg _
  linarith

omit [FiniteDimensional ℝ E] in
theorem hyperboloidDist_pos_of_ne {p q : hyperboloid (WithLp 2 (E × ℝ))} (h : p ≠ q) :
    0 < Hyperboloid.hyperboloidDist p q := by
  refine lt_of_le_of_ne (Hyperboloid.hyperboloidDist_nonneg p q) fun h0 ↦ h ?_
  have hcosh : -lorentzForm (p : ℝ × WithLp 2 (E × ℝ)) (q : ℝ × WithLp 2 (E × ℝ)) = 1 := by
    rw [← Hyperboloid.cosh_hyperboloidDist, ← h0, Real.cosh_zero]
  rw [lorentzForm_apply] at hcosh
  have hp1 : 0 < (p : ℝ × WithLp 2 (E × ℝ)).1 := Hyperboloid.time_pos p
  have hq1 : 0 < (q : ℝ × WithLp 2 (E × ℝ)).1 := Hyperboloid.time_pos q
  have hpsq : (p : ℝ × WithLp 2 (E × ℝ)).1 ^ 2 = 1 + ‖(p : ℝ × WithLp 2 (E × ℝ)).2‖ ^ 2 :=
    Hyperboloid.time_sq p
  have hqsq : (q : ℝ × WithLp 2 (E × ℝ)).1 ^ 2 = 1 + ‖(q : ℝ × WithLp 2 (E × ℝ)).2‖ ^ 2 :=
    Hyperboloid.time_sq q
  have hprod : (p : ℝ × WithLp 2 (E × ℝ)).1 * (q : ℝ × WithLp 2 (E × ℝ)).1 =
      1 + ⟪(p : ℝ × WithLp 2 (E × ℝ)).2, (q : ℝ × WithLp 2 (E × ℝ)).2⟫_ℝ := by linarith
  have hcs : ⟪(p : ℝ × WithLp 2 (E × ℝ)).2, (q : ℝ × WithLp 2 (E × ℝ)).2⟫_ℝ ^ 2 ≤
      ‖(p : ℝ × WithLp 2 (E × ℝ)).2‖ ^ 2 * ‖(q : ℝ × WithLp 2 (E × ℝ)).2‖ ^ 2 := by
    have hab := abs_real_inner_le_norm (p : ℝ × WithLp 2 (E × ℝ)).2 (q : ℝ × WithLp 2 (E × ℝ)).2
    have h1 := sq_le_sq.mpr (hab.trans_eq (abs_of_nonneg (by positivity)).symm)
    simpa [mul_pow] using h1
  have hdiff0 : ‖(p : ℝ × WithLp 2 (E × ℝ)).2 - (q : ℝ × WithLp 2 (E × ℝ)).2‖ ^ 2 = 0 := by
    refine le_antisymm ?_ (sq_nonneg _)
    rw [norm_sub_sq_real]
    have hsq_prod : ((p : ℝ × WithLp 2 (E × ℝ)).1 * (q : ℝ × WithLp 2 (E × ℝ)).1) ^ 2 =
        (1 + ‖(p : ℝ × WithLp 2 (E × ℝ)).2‖ ^ 2) * (1 + ‖(q : ℝ × WithLp 2 (E × ℝ)).2‖ ^ 2) := by
      rw [mul_pow, hpsq, hqsq]
    have hsq_prod2 : ((p : ℝ × WithLp 2 (E × ℝ)).1 * (q : ℝ × WithLp 2 (E × ℝ)).1) ^ 2 =
        (1 + ⟪(p : ℝ × WithLp 2 (E × ℝ)).2, (q : ℝ × WithLp 2 (E × ℝ)).2⟫_ℝ) ^ 2 := by
      rw [hprod]
    nlinarith [hsq_prod, hsq_prod2, hcs]
  have h2eq : (p : ℝ × WithLp 2 (E × ℝ)).2 = (q : ℝ × WithLp 2 (E × ℝ)).2 :=
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff0))
  have h1eq : (p : ℝ × WithLp 2 (E × ℝ)).1 = (q : ℝ × WithLp 2 (E × ℝ)).1 := by
    rw [h2eq] at hpsq
    nlinarith [hpsq, hqsq, hp1, hq1]
  exact Subtype.ext (Prod.ext h1eq h2eq)

omit [FiniteDimensional ℝ E] in
/-- Continuous Riemannian bundle instance on `UpperHalfSpace E` derived from its smooth bundle. -/
theorem upperHalfSpaceContRiemannianBundle :
    IsContinuousRiemannianBundle (WithLp 2 (E × ℝ))
      (fun q : UpperHalfSpace E ↦ TangentSpace 𝓘(ℝ, WithLp 2 (E × ℝ)) q) :=
  inferInstance

/-- Hyperbolic Riemannian volume measure on `UpperHalfSpace E`. -/
def upperHalfSpaceVolume [MeasurableSpace (UpperHalfSpace E)] [BorelSpace (UpperHalfSpace E)] :
    Measure (UpperHalfSpace E) :=
  let _ := upperHalfSpaceContRiemannianBundle (E := E)
  riemannianVolume 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace E)

theorem lorentzToUpperHalfSpaceIsom_measurePreserving
    [MeasurableSpace (UpperHalfSpace E)] [BorelSpace (UpperHalfSpace E)]
    (g : OrthochronousLorentz (WithLp 2 (E × ℝ))) :
    MeasurePreserving (lorentzToUpperHalfSpaceIsom g)
      upperHalfSpaceVolume upperHalfSpaceVolume := by
  let _ := upperHalfSpaceContRiemannianBundle (E := E)
  exact (lorentzToUpperHalfSpaceIsom g).measurePreserving_riemannianVolume

theorem upperHalfSpaceVolume_image_lorentzToUpperHalfSpaceIsom
    [MeasurableSpace (UpperHalfSpace E)] [BorelSpace (UpperHalfSpace E)]
    (g : OrthochronousLorentz (WithLp 2 (E × ℝ))) (S : Set (UpperHalfSpace E)) :
    upperHalfSpaceVolume (lorentzToUpperHalfSpaceIsom g '' S) = upperHalfSpaceVolume S := by
  let Φ := lorentzToUpperHalfSpaceIsom g
  have hpre : Φ '' S = lorentzToUpperHalfSpaceIsom g⁻¹ ⁻¹' S := by
    ext y; simp only [mem_image, mem_preimage, Φ]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa [lorentzToUpperHalfSpaceIsom_apply, ← mul_smul] using hx
    · intro hy
      exact ⟨lorentzToUpperHalfSpaceIsom g⁻¹ y, hy, by
        simp [lorentzToUpperHalfSpaceIsom_apply, ← mul_smul]⟩
  rw [hpre]
  exact (lorentzToUpperHalfSpaceIsom_measurePreserving g⁻¹).measure_preimage_emb
    (lorentzToUpperHalfSpaceIsom g⁻¹).toDiffeomorph.toHomeomorph.measurableEmbedding S

/-- Coordinate formula for `upperHalfSpaceVolume`: for any measurable `S : Set (UpperHalfSpace E)`,
its hyperbolic volume equals `∫⁻ p in UpperHalfSpace.coe '' S, t⁻¹ ^ (finrank ℝ E + 1) ∂volume`. -/
theorem upperHalfSpaceVolume_eq_lintegral
    [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace (UpperHalfSpace E)] [BorelSpace (UpperHalfSpace E)]
    {S : Set (UpperHalfSpace E)} (hS : MeasurableSet S) :
    upperHalfSpaceVolume S =
      ∫⁻ p in UpperHalfSpace.coe '' S,
        ENNReal.ofReal ((p.snd : ℝ)⁻¹ ^ (Module.finrank ℝ E + 1)) ∂volume := by
  let _ := upperHalfSpaceContRiemannianBundle (E := E)
  let V := WithLp 2 (E × ℝ)
  let bV : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V := stdOrthonormalBasis ℝ V
  have hcoe_emb : MeasurableEmbedding (UpperHalfSpace.coe : UpperHalfSpace E → V) :=
    UpperHalfSpace.isOpenEmbedding_coe.measurableEmbedding
  -- First prove the formula for any measurable subset `T ⊆ (chartAt V α).source`.
  have hchart : ∀ (α : UpperHalfSpace E) {T : Set (UpperHalfSpace E)},
      MeasurableSet T → T ⊆ (chartAt V α).source →
      upperHalfSpaceVolume T =
        ∫⁻ p in UpperHalfSpace.coe '' T,
          ENNReal.ofReal ((p.snd : ℝ)⁻¹ ^ (Module.finrank ℝ E + 1)) ∂volume := by
    intro α T hT hT_sub
    let e := chartAt V α
    let f : V → UpperHalfSpace E := e.symm
    let s : Set V := UpperHalfSpace.coe '' T
    have hs_meas : MeasurableSet s := hcoe_emb.measurableSet_image.mpr hT
    have he_eq : ∀ y : UpperHalfSpace E, e y = UpperHalfSpace.coe y :=
      fun y ↦ UpperHalfSpace.chartAt_apply α y
    have hs_eq : s = e '' T := by
      ext p; simp only [s, mem_image, he_eq]
    have hs_tgt : s ⊆ e.target := by
      rw [hs_eq]; exact e.mapsTo.mono_left hT_sub |>.image_subset
    have hf_img : f '' s = T := by
      rw [hs_eq]; exact e.symm_image_image_of_subset_source hT_sub
    have hf_inj : InjOn f s := e.symm.injOn.mono hs_tgt
    have hf_mdiff : ∀ p ∈ s, MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) f p := fun p hp ↦
      ((contMDiffOn_chart_symm (I := 𝓘(ℝ, V)) (H := V) (x := α) (n := ∞)).contMDiffAt
        (e.open_target.mem_nhds (hs_tgt hp))).mdifferentiableAt (by simp)
    have hf_cast : ∀ p ∈ s, ∀ v : V,
        tangentSpaceCastModel 𝓘(ℝ, V) (f p) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) f p v) = v := by
      intro p hp v
      have h1 := (hf_mdiff p hp).tangentSpaceCastModel_mfderiv_apply (v : TangentSpace 𝓘(ℝ, V) p)
      have hev : writtenInExtChartAt 𝓘(ℝ, V) 𝓘(ℝ, V) p f =ᶠ[𝓝 p] id := by
        filter_upwards [e.open_target.mem_nhds (hs_tgt hp)] with q hq
        simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_model_space_eq_id,
          PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq, extChartAt_coe,
          modelWithCornersSelf_coe]
        change chartAt (WithLp 2 (E × ℝ)) (f p) (f q) = q
        rw [UpperHalfSpace.chartAt_apply, ← he_eq, e.right_inv hq]
      have hfd : fderiv ℝ (writtenInExtChartAt 𝓘(ℝ, V) 𝓘(ℝ, V) p f) p =
          ContinuousLinearMap.id ℝ V := by
        rw [hev.fderiv_eq, fderiv_id]
      rw [h1]
      simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq, hfd,
        ContinuousLinearMap.id_apply]
      rfl
    have hjac : ∀ p ∈ s, riemannianJacobian (I := 𝓘(ℝ, V)) bV.toBasis f p =
        (p.snd : ℝ)⁻¹ ^ (Module.finrank ℝ E + 1) := by
      intro p hp
      have hfp_coe : (f p : V) = p := by
        rw [← he_eq]; exact e.right_inv (hs_tgt hp)
      have hp_pos : 0 < p.snd := by
        rw [← hfp_coe, UpperHalfSpace.snd_coe]; exact UpperHalfSpace.height_pos (f p)
      rw [riemannianJacobian_eq_sqrt_det_gram]
      have hgram : Matrix.gram ℝ
            (fun i : Fin (Module.finrank ℝ V) ↦
              mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) f p (bV.toBasis i)) =
          ((p.snd ^ 2)⁻¹ : ℝ) • (1 : Matrix (Fin (Module.finrank ℝ V)) _ ℝ) := by
        ext i j
        rw [Matrix.gram_apply, UpperHalfSpace.inner_def, hf_cast p hp, hf_cast p hp,
          OrthonormalBasis.coe_toBasis, ← UpperHalfSpace.snd_coe, hfp_coe,
          orthonormal_iff_ite.mp bV.orthonormal i j]
        simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, div_eq_mul_inv]
        by_cases hij : i = j <;> simp [hij, mul_comm]
      have hdimV : Module.finrank ℝ V = Module.finrank ℝ E + 1 := by
        have h1 : Module.finrank ℝ (WithLp 2 (E × ℝ)) = Module.finrank ℝ (E × ℝ) :=
          (WithLp.linearEquiv 2 ℝ (E × ℝ)).finrank_eq
        rw [h1, Module.finrank_prod, Module.finrank_self]
      rw [hgram, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, hdimV]
      have hsq : ((p.snd ^ 2)⁻¹) ^ (Module.finrank ℝ E + 1) =
          ((p.snd)⁻¹ ^ (Module.finrank ℝ E + 1)) ^ 2 := by
        rw [inv_pow, ← pow_mul, mul_comm 2, pow_mul, inv_pow, inv_pow]
      rw [hsq, Real.sqrt_sq (by positivity)]
    have hcov := bV.toBasis.setLIntegral_riemannianVolume_image_of_injOn
      (I := 𝓘(ℝ, V)) (M := UpperHalfSpace E) rfl hs_meas hf_inj hf_mdiff (fun _ ↦ 1)
    rw [hf_img] at hcov
    simp only [lintegral_const, Measure.restrict_apply_univ, one_mul, mul_one] at hcov
    change upperHalfSpaceVolume T = _
    unfold upperHalfSpaceVolume
    rw [hcov, bV.addHaar_eq_volume]
    exact setLIntegral_congr_fun hs_meas fun p hp ↦ by rw [hjac p hp]
  -- Cover `UpperHalfSpace E` by countably many chart sources and disjointify.
  obtain ⟨t, ht_count, ht_cov⟩ :=
    LindelofSpace.elim_nhds_subcover (fun x : UpperHalfSpace E ↦ (chartAt V x).source)
      (fun x ↦ chart_source_mem_nhds V x)
  have ht_ne : t.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have h1 : (upperHalfSpaceBasePoint (E := E)) ∈ ⋃ x ∈ t, (chartAt V x).source := by
      rw [ht_cov]; trivial
    simp [hne] at h1
  obtain ⟨seq, hseq⟩ := ht_count.exists_eq_range ht_ne
  let A : ℕ → Set (UpperHalfSpace E) := disjointed fun n ↦ (chartAt V (seq n)).source
  have hA_meas : ∀ n, MeasurableSet (A n) :=
    MeasurableSet.disjointed fun n ↦ (chartAt V (seq n)).open_source.measurableSet
  have hA_disj : Pairwise (Disjoint on A) := disjoint_disjointed _
  have hA_cov : (⋃ n, A n) = Set.univ := by
    rw [iUnion_disjointed]
    ext y; simp only [mem_iUnion, mem_univ, iff_true]
    have h1 : y ∈ ⋃ x ∈ t, (chartAt V x).source := by rw [ht_cov]; trivial
    rw [hseq] at h1
    rcases mem_iUnion₂.mp h1 with ⟨_, ⟨n, rfl⟩, hy⟩
    exact ⟨n, hy⟩
  have hS_eq : S = ⋃ n, S ∩ A n := by rw [← inter_iUnion, hA_cov, inter_univ]
  have hS_disj : Pairwise (Disjoint on fun n ↦ S ∩ A n) := fun i j hij ↦
    (hA_disj hij).mono inter_subset_right inter_subset_right
  have himg_eq : UpperHalfSpace.coe '' S = ⋃ n, UpperHalfSpace.coe '' (S ∩ A n) := by
    rw [← image_iUnion, ← hS_eq]
  have himg_disj : Pairwise (Disjoint on fun n ↦ UpperHalfSpace.coe '' (S ∩ A n)) :=
    fun i j hij ↦ (hS_disj hij).image UpperHalfSpace.coe_injective.injOn (subset_univ _)
      (subset_univ _)
  conv_lhs => rw [hS_eq, measure_iUnion hS_disj (fun n ↦ hS.inter (hA_meas n))]
  conv_rhs =>
    rw [himg_eq,
      lintegral_iUnion (fun n ↦ hcoe_emb.measurableSet_image.mpr (hS.inter (hA_meas n))) himg_disj]
  refine tsum_congr fun n ↦ hchart (seq n) (hS.inter (hA_meas n))
    (inter_subset_right.trans (disjointed_subset _ n))

theorem upperHalfSpaceVolume_prod_eq
    [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace (UpperHalfSpace E)] [BorelSpace (UpperHalfSpace E)]
    {A : Set E} {I : Set ℝ} (hA : MeasurableSet A) (hI : MeasurableSet I) (hI_pos : I ⊆ Ioi 0) :
    upperHalfSpaceVolume
        {p : UpperHalfSpace E |
          (p : WithLp 2 (E × ℝ)).fst ∈ A ∧ UpperHalfSpace.height p ∈ I} =
      volume A * ∫⁻ t in I, ENNReal.ofReal (t⁻¹ ^ (Module.finrank ℝ E + 1)) ∂volume := by
  let S : Set (UpperHalfSpace E) :=
    {p | (p : WithLp 2 (E × ℝ)).fst ∈ A ∧ UpperHalfSpace.height p ∈ I}
  have hS_meas : MeasurableSet S := by
    have h1 : Continuous fun p : UpperHalfSpace E ↦ (p : WithLp 2 (E × ℝ)).fst :=
      (WithLp.fstL 2 ℝ E ℝ).continuous.comp UpperHalfSpace.contMDiff_coe.continuous
    have h2 : Continuous fun p : UpperHalfSpace E ↦ UpperHalfSpace.height p := by
      have heq : (UpperHalfSpace.height (E := E)) =
          (WithLp.sndL 2 ℝ E ℝ) ∘ UpperHalfSpace.coe :=
        funext fun p ↦ (UpperHalfSpace.snd_coe p).symm
      rw [heq]; exact (WithLp.sndL 2 ℝ E ℝ).continuous.comp UpperHalfSpace.contMDiff_coe.continuous
    exact (hA.preimage h1.measurable).inter (hI.preimage h2.measurable)
  have himg : UpperHalfSpace.coe '' S = (WithLp.toLp 2 : E × ℝ → WithLp 2 (E × ℝ)) '' (A ×ˢ I) := by
    ext p
    simp only [mem_image, mem_prod, S, mem_ofPred_eq]
    constructor
    · rintro ⟨q, ⟨hq1, hq2⟩, rfl⟩
      exact ⟨((q : WithLp 2 (E × ℝ)).fst, (q : WithLp 2 (E × ℝ)).snd),
        ⟨hq1, by rwa [UpperHalfSpace.snd_coe]⟩, rfl⟩
    · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
      have ht_pos : 0 < (WithLp.toLp 2 (x, t)).snd := hI_pos ht
      refine ⟨UpperHalfSpace.mk (WithLp.toLp 2 (x, t)) ht_pos, ?_,
        UpperHalfSpace.coe_mk _ _⟩
      exact ⟨by rw [UpperHalfSpace.coe_mk]; exact hx,
        by rw [UpperHalfSpace.height_mk]; exact ht⟩
  rw [upperHalfSpaceVolume_eq_lintegral hS_meas, himg]
  have hmp : MeasurePreserving (WithLp.toLp 2 : E × ℝ → WithLp 2 (E × ℝ)) volume volume :=
    WithLp.volume_preserving_toLp E ℝ
  have hemb : MeasurableEmbedding (WithLp.toLp 2 : E × ℝ → WithLp 2 (E × ℝ)) :=
    (WithLp.linearEquiv 2 ℝ (E × ℝ)).symm.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  have hAI_meas : MeasurableSet ((WithLp.toLp 2 : E × ℝ → WithLp 2 (E × ℝ)) '' (A ×ˢ I)) :=
    hemb.measurableSet_image.mpr (hA.prod hI)
  have hfn_meas : Measurable fun p : WithLp 2 (E × ℝ) ↦
      ENNReal.ofReal ((p.snd : ℝ)⁻¹ ^ (Module.finrank ℝ E + 1)) := by
    fun_prop
  rw [← hmp.map_eq, setLIntegral_map hAI_meas hfn_meas hemb.measurable,
    preimage_image_eq _ hemb.injective]
  have hprod : (volume : Measure (E × ℝ)) = volume.prod volume := rfl
  rw [hprod, ← Measure.prod_restrict, MeasureTheory.lintegral_prod _ (by fun_prop)]
  simp only [WithLp.toLp_snd, lintegral_const, Measure.restrict_apply_univ]
  rw [mul_comm]

/-- A subgroup `Γ ≤ O⁺(WithLp 2 (E × ℝ))` has **finite covolume** if every measurable subset of
`UpperHalfSpace E` with pairwise disjoint `Γ`-translates has hyperbolic volume bounded by a fixed
finite constant `V₀ < ⊤`. -/
def HasFiniteCovolume [MeasurableSpace (UpperHalfSpace E)] [BorelSpace (UpperHalfSpace E)]
    (Γ : Subgroup (OrthochronousLorentz (WithLp 2 (E × ℝ)))) : Prop :=
  ∃ V₀ : ℝ≥0∞, V₀ ≠ ⊤ ∧ ∀ S : Set (UpperHalfSpace E), MeasurableSet S →
    (∀ γ ∈ Γ, γ ≠ 1 → Disjoint (lorentzToUpperHalfSpaceIsom γ '' S) S) →
    upperHalfSpaceVolume S ≤ V₀

theorem hasFiniteCovolume_conj [MeasurableSpace (UpperHalfSpace E)] [BorelSpace (UpperHalfSpace E)]
    (h : OrthochronousLorentz (WithLp 2 (E × ℝ)))
    {Γ : Subgroup (OrthochronousLorentz (WithLp 2 (E × ℝ)))} (hΓ : HasFiniteCovolume Γ) :
    HasFiniteCovolume (conjSubgroup h Γ) := by
  obtain ⟨V₀, hV₀_ne, hV₀⟩ := hΓ
  refine ⟨V₀, hV₀_ne, fun S hS hdisj ↦ ?_⟩
  let S' := lorentzToUpperHalfSpaceIsom h⁻¹ '' S
  have hS'_meas : MeasurableSet S' :=
    (lorentzToUpperHalfSpaceIsom h⁻¹).toDiffeomorph.toHomeomorph.measurableEmbedding
      |>.measurableSet_image.mpr hS
  have hdisj' : ∀ γ ∈ Γ, γ ≠ 1 → Disjoint (lorentzToUpperHalfSpaceIsom γ '' S') S' := by
    intro γ hγ hne
    have hconj_mem : h * γ * h⁻¹ ∈ conjSubgroup h Γ := by
      rw [mem_conjSubgroup_iff]; simpa [mul_assoc] using hγ
    have hconj_ne : h * γ * h⁻¹ ≠ 1 := fun h1 ↦ hne (by
      have h2 := congrArg (fun u ↦ h⁻¹ * u * h) h1
      simpa [mul_assoc] using h2)
    have hsub : Disjoint (lorentzToUpperHalfSpaceIsom (h * γ * h⁻¹) '' S) S :=
      hdisj _ hconj_mem hconj_ne
    rw [Set.disjoint_left] at hsub ⊢
    rintro x ⟨y, ⟨z, hz, rfl⟩, rfl⟩ ⟨w, hw, hxw⟩
    have himg : lorentzToUpperHalfSpaceIsom (h * γ * h⁻¹) z = w := by
      apply (lorentzToUpperHalfSpaceIsom h⁻¹).injective
      change lorentzToUpperHalfSpaceIsom h⁻¹ (lorentzToUpperHalfSpaceIsom (h * γ * h⁻¹) z) =
        lorentzToUpperHalfSpaceIsom h⁻¹ w
      rw [hxw]
      simp [lorentzToUpperHalfSpaceIsom_apply, mul_smul]
    exact hsub ⟨z, hz, himg⟩ hw
  rw [← upperHalfSpaceVolume_image_lorentzToUpperHalfSpaceIsom h⁻¹ S]
  exact hV₀ S' hS'_meas hdisj'

theorem upperHalfSpaceVolume_ball_eq
    [MeasurableSpace (UpperHalfSpace E)] [BorelSpace (UpperHalfSpace E)]
    (x : UpperHalfSpace E) (r : ℝ) :
    upperHalfSpaceVolume
        {y : UpperHalfSpace E |
          Hyperboloid.hyperboloidDist (cayleyToHyperboloid x) (cayleyToHyperboloid y) < r} =
      upperHalfSpaceVolume
        {y : UpperHalfSpace E |
          Hyperboloid.hyperboloidDist
            (cayleyToHyperboloid (upperHalfSpaceBasePoint (E := E)))
            (cayleyToHyperboloid y) < r} := by
  let g : OrthochronousLorentz (WithLp 2 (E × ℝ)) :=
    lorentzSimilarity (UpperHalfSpace.height x) (UpperHalfSpace.height_pos x)
      (LinearIsometryEquiv.refl ℝ E) (x : WithLp 2 (E × ℝ)).fst
  have hg_base : lorentzToUpperHalfSpaceIsom g upperHalfSpaceBasePoint = x := by
    rw [lorentzToUpperHalfSpaceIsom_apply, ← cayleyToHyperboloid_similarity,
      hyperboloidToUpperHalfSpace_cayley]
    exact UpperHalfSpace.ext_fst_height (by simp) (by simp)
  have himg : lorentzToUpperHalfSpaceIsom g ''
      {y : UpperHalfSpace E |
        Hyperboloid.hyperboloidDist
          (cayleyToHyperboloid (upperHalfSpaceBasePoint (E := E)))
          (cayleyToHyperboloid y) < r} =
      {y : UpperHalfSpace E |
        Hyperboloid.hyperboloidDist (cayleyToHyperboloid x) (cayleyToHyperboloid y) < r} := by
    ext z
    simp only [mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [← hg_base, cayleyToHyperboloid_lorentzToUpperHalfSpaceIsom,
        cayleyToHyperboloid_lorentzToUpperHalfSpaceIsom, OrthochronousLorentz.hyperboloidDist_smul]
      exact hy
    · intro hz
      refine ⟨lorentzToUpperHalfSpaceIsom g⁻¹ z, ?_, by
        simp [lorentzToUpperHalfSpaceIsom_apply, ← mul_smul]⟩
      rw [← hg_base] at hz
      rw [cayleyToHyperboloid_lorentzToUpperHalfSpaceIsom,
        ← OrthochronousLorentz.hyperboloidDist_smul g, ← mul_smul, mul_inv_cancel, one_smul]
      simpa only [cayleyToHyperboloid_lorentzToUpperHalfSpaceIsom] using hz
  rw [← himg, upperHalfSpaceVolume_image_lorentzToUpperHalfSpaceIsom]

theorem upperHalfSpaceVolume_ball_pos
    [MeasurableSpace (UpperHalfSpace E)] [BorelSpace (UpperHalfSpace E)]
    (x : UpperHalfSpace E) {r : ℝ} (hr : 0 < r) :
    0 < upperHalfSpaceVolume
      {y : UpperHalfSpace E |
        Hyperboloid.hyperboloidDist (cayleyToHyperboloid x) (cayleyToHyperboloid y) < r} := by
  let _ := upperHalfSpaceContRiemannianBundle (E := E)
  have hopen : IsOpen {y : UpperHalfSpace E |
      Hyperboloid.hyperboloidDist (cayleyToHyperboloid x) (cayleyToHyperboloid y) < r} := by
    have hcont : Continuous fun y : UpperHalfSpace E ↦
        Hyperboloid.hyperboloidDist (cayleyToHyperboloid x) (cayleyToHyperboloid y) :=
      (continuous_hyperboloidDist_left (cayleyToHyperboloid x)).comp continuous_cayleyToHyperboloid
    exact isOpen_lt hcont continuous_const
  have hne : ({y : UpperHalfSpace E |
      Hyperboloid.hyperboloidDist (cayleyToHyperboloid x) (cayleyToHyperboloid y) < r}).Nonempty :=
    ⟨x, by simpa only [mem_ofPred_eq, Hyperboloid.hyperboloidDist_self] using hr⟩
  exact hopen.measure_pos (riemannianVolume 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace E)) hne

/-- Every discrete torsion-free subgroup `P ≤ O⁺(WithLp 2 (E × ℝ))` admits a strict Borel
fundamental domain in `UpperHalfSpace E`. -/
theorem exists_borel_fundamental_domain
    [MeasurableSpace (UpperHalfSpace E)] [BorelSpace (UpperHalfSpace E)]
    {P : Subgroup (OrthochronousLorentz (WithLp 2 (E × ℝ)))} [DiscreteTopology P]
    (hP_tf : IsTorsionFree P) :
    ∃ D : Set (UpperHalfSpace E),
      MeasurableSet D ∧
      (∀ p ∈ P, p ≠ 1 → Disjoint (lorentzToUpperHalfSpaceIsom p '' D) D) ∧
      (⋃ p : P, lorentzToUpperHalfSpaceIsom p.val '' D) = Set.univ := by
  let _ : SecondCountableTopology P := inferInstance
  let _ : Countable P := countable_univ_iff.mp isLindelof_univ.countable_of_discrete
  have hex_nbhd : ∀ x : UpperHalfSpace E, ∃ U : Set (UpperHalfSpace E),
      x ∈ U ∧ IsOpen U ∧ ∀ p ∈ P, p ≠ 1 → Disjoint (lorentzToUpperHalfSpaceIsom p '' U) U := by
    intro x
    let g := lorentzSimilarity (UpperHalfSpace.height x) (UpperHalfSpace.height_pos x)
      (LinearIsometryEquiv.refl ℝ E) (x : WithLp 2 (E × ℝ)).fst
    have hgx : g • cayleyToHyperboloid (upperHalfSpaceBasePoint (E := E)) =
        cayleyToHyperboloid x := by
      rw [← cayleyToHyperboloid_similarity]
      congr 1; exact UpperHalfSpace.ext_fst_height (by simp) (by simp)
    let K : Set (OrthochronousLorentz (WithLp 2 (E × ℝ))) :=
      {h | Hyperboloid.hyperboloidDist (cayleyToHyperboloid x) (h • cayleyToHyperboloid x) ≤ 2}
    have hK_comp : IsCompact K := by
      let K₀ : Set (OrthochronousLorentz (WithLp 2 (E × ℝ))) :=
        {h | Hyperboloid.hyperboloidDist
          (cayleyToHyperboloid (upperHalfSpaceBasePoint (E := E)))
          (h • cayleyToHyperboloid (upperHalfSpaceBasePoint (E := E))) ≤ 2}
      have hK₀_comp : IsCompact K₀ := by
        let f_time : OrthochronousLorentz (WithLp 2 (E × ℝ)) → ℝ := fun h ↦
          Hyperboloid.hyperboloidDist (cayleyToHyperboloid (upperHalfSpaceBasePoint (E := E)))
            (h • cayleyToHyperboloid (upperHalfSpaceBasePoint (E := E)))
        have hf_cont : Continuous f_time :=
          (continuous_hyperboloidDist_left _).comp
            (OrthochronousLorentz.continuous_smul_hyperboloid.comp
              (continuous_id.prodMk continuous_const))
        have hK₀_closed : IsClosed K₀ := isClosed_le hf_cont continuous_const
        let B : Set (OrthochronousLorentz (WithLp 2 (E × ℝ))) :=
          ((lorentzBaseStabilizer (WithLp 2 (E × ℝ)) : Set _) *
            (lorentzBoost (E := E) '' Set.Icc (0 : ℝ) 2)) *
            (lorentzBaseStabilizer (WithLp 2 (E × ℝ)) : Set _)
        have hB_comp : IsCompact B :=
          (isCompact_lorentzBaseStabilizer.mul
            (isCompact_Icc.image continuous_lorentzBoost)).mul isCompact_lorentzBaseStabilizer
        refine hB_comp.of_isClosed_subset hK₀_closed fun h hh ↦ ?_
        obtain ⟨k₁, k₂, ℓ, hℓ_nn, hℓ_eq, hdec⟩ := exists_cartan_decomp h
        have hℓ_le : ℓ ≤ 2 := hℓ_eq.symm ▸ hh
        rw [hdec]
        exact Set.mul_mem_mul (Set.mul_mem_mul k₁.property ⟨ℓ, ⟨hℓ_nn, hℓ_le⟩, rfl⟩) k₂.property
      have hK_eq : K = (fun u ↦ g * u * g⁻¹) '' K₀ := by
        ext h
        simp only [K, K₀, mem_image, mem_ofPred_eq]
        constructor
        · intro hh
          refine ⟨g⁻¹ * h * g, ?_, by group⟩
          rw [← OrthochronousLorentz.hyperboloidDist_smul g, hgx, ← mul_smul]
          have heq : g * (g⁻¹ * h * g) = h * g := by group
          rw [heq, mul_smul, hgx]; exact hh
        · rintro ⟨u, hu, rfl⟩
          rw [← hgx, ← mul_smul, show g * u * g⁻¹ * g = g * u by group, mul_smul,
            OrthochronousLorentz.hyperboloidDist_smul]
          exact hu
      rw [hK_eq]
      exact hK₀_comp.image ((continuous_const.mul continuous_id).mul continuous_const)
    have hfin : (K ∩ (P : Set _)).Finite := finite_inter_of_isCompact_discrete P hK_comp
    let F : Set (OrthochronousLorentz (WithLp 2 (E × ℝ))) := (K ∩ (P : Set _)) \ {1}
    have hF_fin : F.Finite := hfin.sdiff
    let r : ℝ := @dite ℝ F.Nonempty (Classical.propDecidable _)
      (fun hne ↦ (hF_fin.toFinset.inf' (hF_fin.toFinset_nonempty.mpr hne) (fun p ↦
        Hyperboloid.hyperboloidDist (cayleyToHyperboloid x) (p • cayleyToHyperboloid x))) / 3)
      (fun _ ↦ 1 / 2)
    have hr_pos : 0 < r := by
      dsimp only [r]
      split_ifs with hne
      · refine div_pos ?_ (by norm_num)
        rw [Finset.lt_inf'_iff]
        intro p hp
        rw [Set.Finite.mem_toFinset] at hp
        exact hyperboloidDist_pos_of_ne
          (hP_tf.smul_hyperboloid_ne hp.1.2 hp.2 (cayleyToHyperboloid x)).symm
      · norm_num
    let ρ := min r (1 / 2)
    have hρ_pos : 0 < ρ := lt_min hr_pos (by norm_num)
    let U : Set (UpperHalfSpace E) :=
      {y | Hyperboloid.hyperboloidDist (cayleyToHyperboloid x) (cayleyToHyperboloid y) < ρ}
    refine ⟨U, by simpa only [U, mem_ofPred_eq, Hyperboloid.hyperboloidDist_self] using hρ_pos,
      isOpen_lt ((continuous_hyperboloidDist_left (cayleyToHyperboloid x)).comp
        continuous_cayleyToHyperboloid) continuous_const, ?_⟩
    intro p hp hp_ne
    rw [Set.disjoint_left]
    rintro _ ⟨y, hy, rfl⟩ hpy
    have hdx_px : Hyperboloid.hyperboloidDist (cayleyToHyperboloid x)
        (p • cayleyToHyperboloid x) < 2 * ρ := by
      have h1 : Hyperboloid.hyperboloidDist (cayleyToHyperboloid x)
          (p • cayleyToHyperboloid y) < ρ := by
        simpa only [U, mem_ofPred_eq, cayleyToHyperboloid_lorentzToUpperHalfSpaceIsom] using hpy
      have h2 : Hyperboloid.hyperboloidDist (p • cayleyToHyperboloid y)
          (p • cayleyToHyperboloid x) < ρ := by
        rw [OrthochronousLorentz.hyperboloidDist_smul, Hyperboloid.hyperboloidDist_comm]
        exact hy
      exact (Hyperboloid.hyperboloidDist_triangle _ _ _).trans_lt (by linarith)
    have hpK : p ∈ K := by
      change Hyperboloid.hyperboloidDist _ _ ≤ 2
      linarith [min_le_right r (1 / 2)]
    have hpF : p ∈ F := ⟨⟨hpK, hp⟩, hp_ne⟩
    have h3r : 3 * r ≤ Hyperboloid.hyperboloidDist (cayleyToHyperboloid x)
        (p • cayleyToHyperboloid x) := by
      have hr_eq : r = (hF_fin.toFinset.inf' (hF_fin.toFinset_nonempty.mpr ⟨p, hpF⟩) (fun q ↦
          Hyperboloid.hyperboloidDist (cayleyToHyperboloid x) (q • cayleyToHyperboloid x))) / 3 :=
        dite_eq_left ⟨p, hpF⟩
      rw [hr_eq]; ring_nf
      exact Finset.inf'_le _ (hF_fin.mem_toFinset.mpr hpF)
    linarith [min_le_left r (1 / 2)]
  choose U hU_mem hU_open hU_disj using hex_nbhd
  obtain ⟨s, hs_count, hs_cov⟩ :=
    TopologicalSpace.isOpen_iUnion_countable U hU_open
  have hs_ne : s.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have h1 : (⋃ x ∈ s, U x) = ∅ := by simp [hne]
    rw [hs_cov] at h1
    have h2 : upperHalfSpaceBasePoint (E := E) ∈ ⋃ x, U x :=
      mem_iUnion.mpr ⟨upperHalfSpaceBasePoint, hU_mem _⟩
    rw [h1] at h2; exact h2
  obtain ⟨seq, hseq⟩ := hs_count.exists_eq_range hs_ne
  let V : ℕ → Set (UpperHalfSpace E) := fun n ↦ U (seq n)
  have hV_open : ∀ n, IsOpen (V n) := fun n ↦ hU_open (seq n)
  have hV_disj : ∀ n, ∀ p ∈ P, p ≠ 1 → Disjoint (lorentzToUpperHalfSpaceIsom p '' V n) (V n) :=
    fun n ↦ hU_disj (seq n)
  have hV_cov : (⋃ n : ℕ, V n) = Set.univ := by
    ext y
    simp only [mem_iUnion, mem_univ, iff_true]
    have h1 : y ∈ ⋃ x, U x := mem_iUnion.mpr ⟨y, hU_mem y⟩
    rw [← hs_cov, hseq] at h1
    rcases mem_iUnion₂.mp h1 with ⟨_, ⟨n, rfl⟩, hy⟩
    exact ⟨n, hy⟩
  let D_step : ℕ → Set (UpperHalfSpace E) := fun n ↦
    V n \ ⋃ k < n, ⋃ p : P, lorentzToUpperHalfSpaceIsom p.val '' V k
  let D : Set (UpperHalfSpace E) := ⋃ n : ℕ, D_step n
  refine ⟨D, ?_, ?_, ?_⟩
  · refine MeasurableSet.iUnion fun n ↦ (hV_open n).measurableSet.diff ?_
    refine MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun _ ↦
      MeasurableSet.iUnion fun p ↦ ?_
    exact (lorentzToUpperHalfSpaceIsom p.val).toDiffeomorph.toHomeomorph.isOpenMap _
      (hV_open k) |>.measurableSet
  · intro p hp hp_ne
    rw [Set.disjoint_left]
    rintro _ ⟨y, hyD, rfl⟩ hpyD
    rcases mem_iUnion.mp hyD with ⟨n, hyn, hyn_not⟩
    rcases mem_iUnion.mp hpyD with ⟨m, hpm, hpm_not⟩
    rcases lt_trichotomy n m with hlt | rfl | hgt
    · exact hpm_not (mem_iUnion₂.mpr ⟨n, hlt, mem_iUnion.mpr ⟨⟨p, hp⟩, ⟨y, hyn, rfl⟩⟩⟩)
    · exact Set.disjoint_left.mp (hV_disj n p hp hp_ne) ⟨y, hyn, rfl⟩ hpm
    · refine hyn_not (mem_iUnion₂.mpr ⟨m, hgt, mem_iUnion.mpr ⟨⟨p⁻¹, P.inv_mem hp⟩, ?_⟩⟩)
      exact ⟨lorentzToUpperHalfSpaceIsom p y, hpm, by
        simp [lorentzToUpperHalfSpaceIsom_apply, ← mul_smul]⟩
  · ext y
    simp only [mem_iUnion, mem_univ, iff_true]
    have hex : ∃ n : ℕ, ∃ p : P, lorentzToUpperHalfSpaceIsom p.val y ∈ V n := by
      have hy : y ∈ ⋃ n, V n := by rw [hV_cov]; trivial
      rcases mem_iUnion.mp hy with ⟨n, hn⟩
      exact ⟨n, 1, by simpa [lorentzToUpperHalfSpaceIsom_apply] using hn⟩
    let _ : DecidablePred (fun n : ℕ ↦ ∃ p : P, lorentzToUpperHalfSpaceIsom p.val y ∈ V n) :=
      Classical.decPred _
    let n₀ := Nat.find hex
    obtain ⟨p, hp⟩ := Nat.find_spec hex
    refine ⟨p⁻¹, lorentzToUpperHalfSpaceIsom p.val y, mem_iUnion.mpr ⟨n₀, hp, ?_⟩, by
      simp [lorentzToUpperHalfSpaceIsom_apply, ← mul_smul]⟩
    intro hmem
    rcases mem_iUnion₂.mp hmem with ⟨k, hk, hkmem⟩
    rcases mem_iUnion.mp hkmem with ⟨q, z, hz, hqz⟩
    refine Nat.find_min hex hk ⟨q⁻¹ * p, ?_⟩
    have heq : lorentzToUpperHalfSpaceIsom (q⁻¹ * p).val y = z := by
      apply (lorentzToUpperHalfSpaceIsom q.val).injective
      change lorentzToUpperHalfSpaceIsom q.val (lorentzToUpperHalfSpaceIsom (q⁻¹ * p).val y) =
        lorentzToUpperHalfSpaceIsom q.val z
      rw [hqz]
      simp [lorentzToUpperHalfSpaceIsom_apply, ← mul_smul]
    rwa [heq]

/-- If `P₀ ≤ P = parabolicSubgroup Γ sphereInfinity` has finite index in `P`, then any measurable
`P₀`-disjoint subset of `cayleyToHyperboloid ⁻¹' parabolicThin Γ (margulisConstant E)` has
hyperbolic volume at most `(P₀.subgroupOf P).index * V₀`. -/
theorem upperHalfSpaceVolume_le_of_finiteIndex_parabolicThin
    [MeasurableSpace (UpperHalfSpace E)] [BorelSpace (UpperHalfSpace E)]
    {Γ : Subgroup (OrthochronousLorentz (WithLp 2 (E × ℝ)))} [DiscreteTopology Γ]
    (hΓ_tf : IsTorsionFree Γ)
    {V₀ : ℝ≥0∞}
    (hV₀ : ∀ S : Set (UpperHalfSpace E), MeasurableSet S →
      (∀ γ ∈ Γ, γ ≠ 1 → Disjoint (lorentzToUpperHalfSpaceIsom γ '' S) S) →
      upperHalfSpaceVolume S ≤ V₀)
    (hξ : IsParabolicFixedPoint Γ (sphereInfinity (E := E)))
    {P₀ : Subgroup (OrthochronousLorentz (WithLp 2 (E × ℝ)))}
    (hP₀_le : P₀ ≤ parabolicSubgroup Γ (sphereInfinity (E := E)))
    (hfin : (P₀.subgroupOf (parabolicSubgroup Γ (sphereInfinity (E := E)))).FiniteIndex)
    {B : Set (UpperHalfSpace E)} (hB_meas : MeasurableSet B)
    (hB_thin : cayleyToHyperboloid '' B ⊆
      parabolicThin Γ (margulisConstant E) (sphereInfinity (E := E)))
    (hB_disj : ∀ g ∈ P₀, g ≠ 1 → Disjoint (lorentzToUpperHalfSpaceIsom g '' B) B) :
    upperHalfSpaceVolume B ≤
      ((P₀.subgroupOf (parabolicSubgroup Γ (sphereInfinity (E := E)))).index : ℝ≥0∞) * V₀ := by
  let P := parabolicSubgroup Γ (sphereInfinity (E := E))
  let _ : DiscreteTopology P :=
    (Topology.IsEmbedding.subtypeVal.of_comp_iff.mp Topology.IsEmbedding.subtypeVal :
      Topology.IsEmbedding
        (fun x : P ↦ (⟨x.val, parabolicSubgroup_le Γ _ x.property⟩ : Γ))).discreteTopology
  have hP_tf : IsTorsionFree P := fun g hg hne m hm ↦ hΓ_tf g (parabolicSubgroup_le Γ _ hg) hne m hm
  obtain ⟨D, hD_meas, hD_disj, hD_cov⟩ := exists_borel_fundamental_domain hP_tf
  let ThinU : Set (UpperHalfSpace E) :=
    cayleyToHyperboloid ⁻¹' parabolicThin Γ (margulisConstant E) (sphereInfinity (E := E))
  have hThinU_meas : MeasurableSet ThinU :=
    ((isOpen_parabolicThin Γ _ _).preimage continuous_cayleyToHyperboloid).measurableSet
  let S_P : Set (UpperHalfSpace E) := D ∩ ThinU
  have hSP_meas : MeasurableSet S_P := hD_meas.inter hThinU_meas
  have hSP_vol : upperHalfSpaceVolume S_P ≤ V₀ := by
    refine hV₀ S_P hSP_meas fun γ hγ hγ_ne ↦ ?_
    rw [Set.disjoint_left]
    rintro x ⟨y, ⟨hyD, hyT⟩, rfl⟩ ⟨hxD, hxT⟩
    have hγP : γ ∈ P := parabolicThin_precisely_invariant hΓ_tf hξ hγ
      ⟨cayleyToHyperboloid (lorentzToUpperHalfSpaceIsom γ y),
        ⟨cayleyToHyperboloid y, hyT,
          (cayleyToHyperboloid_lorentzToUpperHalfSpaceIsom γ y).symm⟩, hxT⟩
    exact Set.disjoint_left.mp (hD_disj γ hγP hγ_ne) ⟨y, hyD, rfl⟩ hxD
  let P₀_sub := P₀.subgroupOf P
  let _ : P₀_sub.FiniteIndex := hfin
  let _ : Finite (P ⧸ P₀_sub) := Subgroup.finite_quotient_of_finiteIndex
  let _ : Fintype (P ⧸ P₀_sub) := Fintype.ofFinite _
  let _ : DiscreteTopology P₀ :=
    (Topology.IsEmbedding.subtypeVal.of_comp_iff.mp Topology.IsEmbedding.subtypeVal :
      Topology.IsEmbedding (fun x : P₀ ↦ (⟨x.val, hP₀_le x.property⟩ : P))).discreteTopology
  let _ : SecondCountableTopology P₀ := inferInstance
  let _ : Countable P₀ := countable_univ_iff.mp isLindelof_univ.countable_of_discrete
  let rep : P ⧸ P₀_sub → P := fun q ↦ (Quotient.out q)⁻¹
  have hB_cov : B ⊆ ⋃ q : P ⧸ P₀_sub, ⋃ g : P₀,
      B ∩ lorentzToUpperHalfSpaceIsom (g.val * (rep q).val) '' S_P := by
    intro x hxB
    have hx_cov : x ∈ ⋃ p : P, lorentzToUpperHalfSpaceIsom p.val '' D := by rw [hD_cov]; trivial
    rcases mem_iUnion.mp hx_cov with ⟨p, d, hdD, hpd⟩
    have hd_thin : d ∈ ThinU := by
      have hxT : cayleyToHyperboloid x ∈
          parabolicThin Γ (margulisConstant E) (sphereInfinity (E := E)) := hB_thin ⟨x, hxB, rfl⟩
      rw [← hpd, cayleyToHyperboloid_lorentzToUpperHalfSpaceIsom] at hxT
      rcases hxT with ⟨γ, hγP, hγ_ne, hdist⟩
      refine ⟨p.val⁻¹ * γ * p.val,
        ⟨Γ.mul_mem (Γ.mul_mem (Γ.inv_mem (parabolicSubgroup_le Γ _ p.property))
          hγP.1) (parabolicSubgroup_le Γ _ p.property), ?_⟩,
        fun h1 ↦ hγ_ne (by
          have h2 := congrArg (fun u ↦ p.val * u * p.val⁻¹) h1; simpa [mul_assoc] using h2), ?_⟩
      · have hp_inv : p.val⁻¹ • (sphereInfinity (E := E)) = sphereInfinity := by
          calc p.val⁻¹ • (sphereInfinity (E := E)) = p.val⁻¹ • (p.val • sphereInfinity) := by
                rw [p.property.2]
            _ = sphereInfinity := by rw [← mul_smul, inv_mul_cancel, one_smul]
        rw [mul_smul, mul_smul, p.property.2, hγP.2, hp_inv]
      · rw [← OrthochronousLorentz.hyperboloidDist_smul p.val]
        simpa [mul_smul, mul_assoc] using hdist
    let q : P ⧸ P₀_sub := QuotientGroup.mk p⁻¹
    have hqp : (Quotient.out q)⁻¹ * p⁻¹ ∈ P₀_sub :=
      QuotientGroup.eq.mp (Quotient.out_eq q)
    have hg_mem : (p * Quotient.out q).val ∈ P₀ := by
      have h2 : (p * Quotient.out q) ∈ P₀_sub := by
        simpa [mul_inv_rev] using P₀_sub.inv_mem hqp
      exact h2
    let g : P₀ := ⟨(p * Quotient.out q).val, hg_mem⟩
    have hgp : g.val * (rep q).val = p.val := by
      change (p.val * (Quotient.out q).val) * ((Quotient.out q).val)⁻¹ = p.val
      group
    refine mem_iUnion.mpr ⟨q, mem_iUnion.mpr ⟨g, hxB, d, ⟨hdD, hd_thin⟩, ?_⟩⟩
    rwa [hgp]
  have hq_bound : ∀ q : P ⧸ P₀_sub,
      upperHalfSpaceVolume
        (⋃ g : P₀, B ∩ lorentzToUpperHalfSpaceIsom (g.val * (rep q).val) '' S_P) ≤ V₀ := by
    intro q
    let C : P₀ → Set (UpperHalfSpace E) := fun g ↦
      lorentzToUpperHalfSpaceIsom (g.val * (rep q).val)⁻¹ ''
        (B ∩ lorentzToUpperHalfSpaceIsom (g.val * (rep q).val) '' S_P)
    have hC_meas : ∀ g : P₀, MeasurableSet (C g) := fun g ↦ by
      have hS_img : MeasurableSet (lorentzToUpperHalfSpaceIsom (g.val * (rep q).val) '' S_P) :=
        (lorentzToUpperHalfSpaceIsom _).toDiffeomorph.toHomeomorph.measurableEmbedding
          |>.measurableSet_image.mpr hSP_meas
      exact (lorentzToUpperHalfSpaceIsom _).toDiffeomorph.toHomeomorph.measurableEmbedding
        |>.measurableSet_image.mpr (hB_meas.inter hS_img)
    have hC_sub : ∀ g : P₀, C g ⊆ S_P := fun g ↦ by
      rintro _ ⟨_, ⟨_, ⟨z, hz, rfl⟩⟩, rfl⟩
      simpa [lorentzToUpperHalfSpaceIsom_apply, ← mul_smul] using hz
    have hC_disj : Pairwise (Disjoint on C) := by
      intro g₁ g₂ hne
      rw [Function.onFun, Set.disjoint_left]
      rintro z ⟨x₁, ⟨hx₁B, _⟩, hx₁z⟩ ⟨x₂, ⟨hx₂B, _⟩, hx₂z⟩
      have h1 : x₁ = lorentzToUpperHalfSpaceIsom (g₁.val * (rep q).val) z := by
        rw [← hx₁z]; simp [lorentzToUpperHalfSpaceIsom_apply, ← mul_smul]
      have h2 : x₂ = lorentzToUpperHalfSpaceIsom (g₂.val * (rep q).val) z := by
        rw [← hx₂z]; simp [lorentzToUpperHalfSpaceIsom_apply, ← mul_smul]
      have hmove : lorentzToUpperHalfSpaceIsom (g₂.val * g₁.val⁻¹) x₁ = x₂ := by
        rw [h1, h2]
        simp only [lorentzToUpperHalfSpaceIsom_apply, cayley_hyperboloidToUpperHalfSpace,
          ← mul_smul]
        congr 2; group
      have hg_ne : g₂.val * g₁.val⁻¹ ≠ 1 := fun h0 ↦ hne (Subtype.ext (mul_inv_eq_one.mp h0).symm)
      exact Set.disjoint_left.mp (hB_disj _ (P₀.mul_mem g₂.property (P₀.inv_mem g₁.property)) hg_ne)
        ⟨x₁, hx₁B, hmove⟩ hx₂B
    calc upperHalfSpaceVolume
          (⋃ g : P₀, B ∩ lorentzToUpperHalfSpaceIsom (g.val * (rep q).val) '' S_P)
        ≤ ∑' g : P₀, upperHalfSpaceVolume
            (B ∩ lorentzToUpperHalfSpaceIsom (g.val * (rep q).val) '' S_P) :=
          measure_iUnion_le _
      _ = ∑' g : P₀, upperHalfSpaceVolume (C g) := by
          refine tsum_congr fun g ↦ ?_
          exact (upperHalfSpaceVolume_image_lorentzToUpperHalfSpaceIsom _ _).symm
      _ = upperHalfSpaceVolume (⋃ g : P₀, C g) :=
          (measure_iUnion hC_disj hC_meas).symm
      _ ≤ upperHalfSpaceVolume S_P := measure_mono (iUnion_subset hC_sub)
      _ ≤ V₀ := hSP_vol
  calc upperHalfSpaceVolume B
      ≤ upperHalfSpaceVolume (⋃ q : P ⧸ P₀_sub, ⋃ g : P₀,
          B ∩ lorentzToUpperHalfSpaceIsom (g.val * (rep q).val) '' S_P) := measure_mono hB_cov
    _ ≤ ∑ q : P ⧸ P₀_sub, upperHalfSpaceVolume
          (⋃ g : P₀, B ∩ lorentzToUpperHalfSpaceIsom (g.val * (rep q).val) '' S_P) :=
        measure_iUnion_fintype_le _ _
    _ ≤ ∑ _q : P ⧸ P₀_sub, V₀ := Finset.sum_le_sum fun q _ ↦ hq_bound q
    _ = (Fintype.card (P ⧸ P₀_sub) : ℝ≥0∞) * V₀ := by simp
    _ = (P₀_sub.index : ℝ≥0∞) * V₀ := by
        rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]

end HyperbolicVolume

/-! ### 2. Simultaneous Unitary Diagonalization & Dirichlet Pigeonhole -/

section SimultaneousDiagonalization

/-- **Simultaneous Unitary Diagonalization**: any pairwise commuting family of unitary operators
on a finite-dimensional complex inner product space admits a common orthonormal eigenbasis with
unit-modulus eigenvalues. -/
theorem exists_orthonormalBasis_simultaneous_eigenvectors.{u}
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {ι : Type*} (F : ι → (H ≃ₗᵢ[ℂ] H)) (hcomm : ∀ i j, F i * F j = F j * F i) :
    ∃ (u : OrthonormalBasis (Fin (Module.finrank ℂ H)) ℂ H)
      (ev : ι → Fin (Module.finrank ℂ H) → ℂ),
      (∀ i j, ‖ev i j‖ = 1) ∧ (∀ i j, F i (u j) = ev i j • u j) := by
  suffices hmain : ∀ (d : ℕ) (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [FiniteDimensional ℂ H], Module.finrank ℂ H = d →
      ∀ (F : ι → (H ≃ₗᵢ[ℂ] H)), (∀ i j, F i * F j = F j * F i) →
      ∃ (u : OrthonormalBasis (Fin d) ℂ H) (ev : ι → Fin d → ℂ),
        (∀ i j, ‖ev i j‖ = 1) ∧ (∀ i j, F i (u j) = ev i j • u j) by
    exact hmain (Module.finrank ℂ H) H rfl F hcomm
  intro d
  induction d with
  | zero =>
      intro H _ _ _ hdim F _
      have _ : Subsingleton H := Module.finrank_zero_iff.mp hdim
      let u : OrthonormalBasis (Fin 0) ℂ H :=
        (stdOrthonormalBasis ℂ H).reindex (Fintype.equivOfCardEq (by simp [hdim]))
      exact ⟨u, fun _ j ↦ Fin.elim0 j, fun _ j ↦ Fin.elim0 j, fun _ j ↦ Fin.elim0 j⟩
  | succ n ih =>
      intro H _ _ _ hdim F hcomm
      let Inv : Set (Submodule ℂ H) :=
        {K : Submodule ℂ H | 0 < Module.finrank ℂ K ∧ ∀ i : ι, ∀ x ∈ K, F i x ∈ K}
      have htop_mem : (⊤ : Submodule ℂ H) ∈ Inv :=
        ⟨by rw [finrank_top, hdim]; exact Nat.succ_pos n, fun _ _ _ ↦ trivial⟩
      let r₀ : ℕ := sInf {r : ℕ | ∃ K ∈ Inv, Module.finrank ℂ K = r}
      obtain ⟨K, ⟨hK_pos, hK_inv⟩, hK_rank⟩ :=
        Nat.sInf_mem (s := {r : ℕ | ∃ K ∈ Inv, Module.finrank ℂ K = r})
          ⟨n + 1, ⊤, htop_mem, by rw [finrank_top, hdim]⟩
      have hK_eig : ∀ i : ι, ∃ c : ℂ, ∀ x ∈ K, F i x = c • x := fun i ↦ by
        let _ : Nontrivial K := Module.nontrivial_of_finrank_pos hK_pos
        let Fi_K : Module.End ℂ K :=
          LinearMap.codRestrict K ((F i).toLinearMap.comp K.subtype)
            (fun x ↦ hK_inv i x.val x.property)
        obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue Fi_K
        refine ⟨c, ?_⟩
        let E_i : Submodule ℂ H :=
          Submodule.map K.subtype (Module.End.eigenspace Fi_K c)
        have hEi_le : E_i ≤ K := by rintro _ ⟨x, _, rfl⟩; exact x.property
        have hEi_pos : 0 < Module.finrank ℂ E_i := by
          have hne : Module.End.eigenspace Fi_K c ≠ ⊥ := hc
          obtain ⟨v, hv, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
          have hmem : (v.val : H) ∈ E_i := ⟨v, hv, rfl⟩
          have hv1_ne : (v.val : H) ≠ 0 := fun h0 ↦ hv_ne (Subtype.ext h0)
          exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨v.val, hmem⟩, fun h0 ↦
            hv1_ne (congrArg Subtype.val h0)⟩
        have hEi_inv : ∀ j : ι, ∀ x ∈ E_i, F j x ∈ E_i := by
          rintro j _ ⟨v, hv, rfl⟩
          have hv_eq : F i v.val = c • v.val :=
            congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hv)
          refine ⟨⟨F j v.val, hK_inv j v.val v.property⟩, ?_, rfl⟩
          change ⟨F j v.val, _⟩ ∈ Module.End.eigenspace Fi_K c
          rw [Module.End.mem_eigenspace_iff]
          apply Subtype.ext
          change F i (F j v.val) = c • F j v.val
          have hcj : F i (F j v.val) = F j (F i v.val) :=
            congrArg (fun T : H ≃ₗᵢ[ℂ] H ↦ T v.val) (hcomm i j)
          rw [hcj, hv_eq, map_smul]
        have hEi_eq : E_i = K := by
          apply Submodule.eq_of_le_of_finrank_eq hEi_le
          exact le_antisymm (Submodule.finrank_mono hEi_le)
            (hK_rank.symm ▸ Nat.sInf_le ⟨E_i, ⟨hEi_pos, hEi_inv⟩, rfl⟩)
        intro x hx
        rw [← hEi_eq] at hx
        rcases hx with ⟨v, hv, rfl⟩
        exact congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hv)
      choose c₀ hc₀ using hK_eig
      obtain ⟨v₀, hv₀_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hK_pos
      have hv₀_val_ne : (v₀.val : H) ≠ 0 := fun h0 ↦ hv₀_ne (Subtype.ext h0)
      let w : H := ((‖v₀.val‖ : ℝ)⁻¹ : ℂ) • v₀.val
      have hw_norm : ‖w‖ = 1 := by
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos
          (norm_pos_iff.mpr hv₀_val_ne), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀_val_ne)]
      have hw_eig : ∀ i : ι, F i w = c₀ i • w := fun i ↦ by
        dsimp only [w]
        rw [map_smul, hc₀ i v₀.val v₀.property, smul_comm]
      have hc₀_norm : ∀ i : ι, ‖c₀ i‖ = 1 := fun i ↦ by
        have h1 : ‖F i w‖ = 1 := by rw [(F i).norm_map, hw_norm]
        rw [hw_eig i, norm_smul, hw_norm, mul_one] at h1
        exact h1
      let L : Submodule ℂ H := Submodule.span ℂ {w}
      let K' : Submodule ℂ H := Lᗮ
      have hK'_dim : Module.finrank ℂ K' = n := by
        have hL_dim : Module.finrank ℂ L = 1 :=
          finrank_span_singleton (fun h0 ↦ by rw [h0, norm_zero] at hw_norm; norm_num at hw_norm)
        have hadd := Submodule.finrank_add_finrank_orthogonal L
        change Module.finrank ℂ Lᗮ = n
        omega
      have hK'_inv : ∀ i : ι, ∀ x ∈ K', F i x ∈ K' := by
        intro i x hx y hy
        rw [Submodule.mem_span_singleton] at hy
        rcases hy with ⟨a, rfl⟩
        have hinv_w : (F i).symm w = (c₀ i)⁻¹ • w := by
          have hc_ne : c₀ i ≠ 0 := fun h0 ↦ by
            have h1 := hc₀_norm i; rw [h0, norm_zero] at h1; norm_num at h1
          apply (F i).injective
          rw [LinearIsometryEquiv.apply_symm_apply, map_smul, hw_eig i, smul_smul,
            inv_mul_cancel₀ hc_ne, one_smul]
        rw [inner_smul_left, ← (F i).symm.inner_map_map w (F i x),
          LinearIsometryEquiv.symm_apply_apply, hinv_w, inner_smul_left,
          hx w (Submodule.subset_span (mem_singleton w)), mul_zero, mul_zero]
      have hK'_inv_symm : ∀ i : ι, ∀ x ∈ K', (F i).symm x ∈ K' := by
        intro i x hx y hy
        rw [Submodule.mem_span_singleton] at hy
        rcases hy with ⟨a, rfl⟩
        rw [inner_smul_left, ← (F i).inner_map_map w ((F i).symm x),
          LinearIsometryEquiv.apply_symm_apply, hw_eig i, inner_smul_left,
          hx w (Submodule.subset_span (mem_singleton w)), mul_zero, mul_zero]
      let F' : ι → (K' ≃ₗᵢ[ℂ] K') := fun i ↦
        { toFun := fun x ↦ ⟨F i x.val, hK'_inv i x.val x.property⟩
          invFun := fun x ↦ ⟨(F i).symm x.val, hK'_inv_symm i x.val x.property⟩
          map_add' := fun x y ↦ Subtype.ext (map_add (F i) x.val y.val)
          map_smul' := fun a x ↦ Subtype.ext (map_smul (F i) a x.val)
          left_inv := fun x ↦ Subtype.ext ((F i).symm_apply_apply x.val)
          right_inv := fun x ↦ Subtype.ext ((F i).apply_symm_apply x.val)
          norm_map' := fun x ↦ (F i).norm_map x.val }
      have hF'_comm : ∀ i j, F' i * F' j = F' j * F' i := fun i j ↦ by
        ext x
        exact congrArg (fun T : H ≃ₗᵢ[ℂ] H ↦ T x.val) (hcomm i j)
      obtain ⟨u', ev', hev'_norm, hev'_eq⟩ := ih K' hK'_dim F' hF'_comm
      let vvec : Fin (n + 1) → H := Fin.cons w (fun j ↦ (u' j : H))
      have hv_orth : Orthonormal ℂ vvec := by
        rw [orthonormal_iff_ite]
        intro a b
        refine Fin.cases ?_ (fun a' ↦ ?_) a <;> refine Fin.cases ?_ (fun b' ↦ ?_) b
        · simp [vvec, inner_self_eq_norm_sq_to_K, hw_norm]
        · simp only [vvec, Fin.cons_zero, Fin.cons_succ, (Fin.succ_ne_zero b').symm, ↓reduceIte]
          exact (u' b').property w (Submodule.subset_span (mem_singleton w))
        · simp only [vvec, Fin.cons_zero, Fin.cons_succ, Fin.succ_ne_zero, ↓reduceIte]
          rw [← inner_conj_symm,
            (u' a').property w (Submodule.subset_span (mem_singleton w)), map_zero]
        · simp only [vvec, Fin.cons_succ, Fin.succ_inj]
          exact orthonormal_iff_ite.mp u'.orthonormal a' b'
      let u : OrthonormalBasis (Fin (n + 1)) ℂ H :=
        OrthonormalBasis.mkOfOrthogonalEqBot hv_orth (by
          rw [Submodule.eq_bot_iff]
          intro z hz
          have hzw : z ∈ K' := by
            intro y hy
            rw [Submodule.mem_span_singleton] at hy
            rcases hy with ⟨a, rfl⟩
            rw [inner_smul_left, hz w (Submodule.subset_span ⟨0, rfl⟩), mul_zero]
          have hzu : (⟨z, hzw⟩ : K') = 0 := by
            rw [← u'.sum_repr ⟨z, hzw⟩]
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            have h0 : ⟪u' j, (⟨z, hzw⟩ : K')⟫_ℂ = 0 :=
              hz (u' j : H) (Submodule.subset_span ⟨j.succ, rfl⟩)
            rw [u'.repr_apply_apply, h0, zero_smul]
          exact congrArg Subtype.val hzu)
      let ev : ι → Fin (n + 1) → ℂ := fun i ↦ Fin.cons (c₀ i) (ev' i)
      refine ⟨u, ev, fun i j ↦ Fin.cases (hc₀_norm i) (hev'_norm i) j, fun i j ↦ ?_⟩
      refine Fin.cases ?_ (fun j' ↦ ?_) j
      · simpa only [u, OrthonormalBasis.coe_of_orthogonal_eq_bot_mk, vvec, ev,
          Fin.cons_zero] using hw_eig i
      · have h1 := congrArg Subtype.val (hev'_eq i j')
        have hu' : u j'.succ = (u' j' : H) := by
          simp only [u, OrthonormalBasis.coe_of_orthogonal_eq_bot_mk, vvec, Fin.cons_succ]
        rw [hu']
        exact h1

/-- **Dirichlet Pigeonhole for Commuting Orthogonal Operators**: given `k ≥ 1` pairwise commuting
linear isometries `A : Fin k → (U ≃ₗᵢ[ℝ] U)` on an `m`-dimensional real inner product space `U`
and an integer `M ≥ 1`, setting `N := Nat.ceil ((M : ℝ) ^ ((m : ℝ) / k))`, there exists a nonzero
exponent vector `c : Fin k → ℤ` with `∀ i, |c i| ≤ N` such that
`‖(∏ i, A i ^ c i) - 1‖_op ≤ 2π / M`. -/
theorem exists_small_rot_pow_of_commute
    {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
    {k : ℕ} (hk : 1 ≤ k) (A : Fin k → (U ≃ₗᵢ[ℝ] U)) (hcomm : ∀ i j, A i * A j = A j * A i)
    {M : ℕ} (hM : 1 ≤ M) :
    let m := Module.finrank ℝ U
    let N : ℕ := Nat.ceil ((M : ℝ) ^ ((m : ℝ) / k))
    ∃ c : Fin k → ℤ, c ≠ 0 ∧ (∀ i : Fin k, |c i| ≤ N) ∧
      ‖((List.ofFn fun i : Fin k ↦ A i ^ c i).prod).toContinuousLinearEquiv.toContinuousLinearMap
        - ContinuousLinearMap.id ℝ U‖ ≤ 2 * Real.pi / M := by
  intro m N
  let e : OrthonormalBasis (Fin m) ℝ U := stdOrthonormalBasis ℝ U
  let mat : (U ≃ₗᵢ[ℝ] U) → Matrix (Fin m) (Fin m) ℝ := fun B i j ↦ ⟪e i, B (e j)⟫_ℝ
  have hmat_mul : ∀ B₁ B₂ : U ≃ₗᵢ[ℝ] U, mat (B₁ * B₂) = mat B₁ * mat B₂ := fun B₁ B₂ ↦ by
    ext i j
    rw [Matrix.mul_apply]
    simp only [mat, LinearIsometryEquiv.coe_mul, Function.comp_apply]
    have hsum : B₂ (e j) = ∑ l : Fin m, ⟪e l, B₂ (e j)⟫_ℝ • e l := by
      simpa only [OrthonormalBasis.repr_apply_apply] using (e.sum_repr (B₂ (e j))).symm
    conv_lhs => rw [hsum, map_sum, inner_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_smul, inner_smul_right, mul_comm]
  have hmat_one : mat 1 = 1 := by
    ext i j; simp only [mat, LinearIsometryEquiv.coe_one, id_eq, Matrix.one_apply]
    exact orthonormal_iff_ite.mp e.orthonormal i j
  have hmat_orth : ∀ (B : U ≃ₗᵢ[ℝ] U) (i j : Fin m),
      ∑ l : Fin m, mat B l i * mat B l j = if i = j then 1 else 0 := fun B i j ↦ by
    have h1 : mat (B.symm * B) i j = (1 : Matrix (Fin m) (Fin m) ℝ) i j := by
      rw [show B.symm * B = 1 from inv_mul_cancel B, hmat_one]
    rw [hmat_mul, Matrix.mul_apply, Matrix.one_apply] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hsymm : mat B.symm i l = mat B l i := by
      simp only [mat]
      rw [← B.inner_map_map (e i) (B.symm (e l)), B.apply_symm_apply, real_inner_comm]
    rw [hsymm]
  let toU : (U ≃ₗᵢ[ℝ] U) → (EuclideanSpace ℂ (Fin m) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin m)) := fun B ↦
    { toFun := fun v ↦ WithLp.toLp 2 (fun i ↦ ∑ j : Fin m, (mat B i j : ℂ) * v j)
      invFun := fun v ↦ WithLp.toLp 2 (fun i ↦ ∑ j : Fin m, (mat B.symm i j : ℂ) * v j)
      map_add' := fun v w ↦ by
        apply (WithLp.ext_iff 2).mpr; ext i
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun a v ↦ by
        apply (WithLp.ext_iff 2).mpr; ext i
        simp [Finset.mul_sum, mul_left_comm]
      left_inv := fun v ↦ by
        apply (WithLp.ext_iff 2).mpr; ext i
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        have h1 : ∀ l : Fin m, ∑ j : Fin m, (mat B.symm i j : ℂ) * ((mat B j l : ℂ) * v l) =
            (if i = l then 1 else 0) * v l := fun l ↦ by
          have h2 : ∑ j : Fin m, (mat B.symm i j : ℂ) * (mat B j l : ℂ) =
              ((mat (B.symm * B) i l : ℝ) : ℂ) := by
            rw [hmat_mul, Matrix.mul_apply, Complex.ofReal_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by rw [Complex.ofReal_mul]
          rw [show B.symm * B = 1 from inv_mul_cancel B, hmat_one, Matrix.one_apply] at h2
          calc ∑ j : Fin m, (mat B.symm i j : ℂ) * ((mat B j l : ℂ) * v l)
              = (∑ j : Fin m, (mat B.symm i j : ℂ) * (mat B j l : ℂ)) * v l := by
                  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ by ring
            _ = (if i = l then 1 else 0) * v l := by
                  rw [h2]; split_ifs <;> simp
        simp [h1]
      right_inv := fun v ↦ by
        apply (WithLp.ext_iff 2).mpr; ext i
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        have h1 : ∀ l : Fin m, ∑ j : Fin m, (mat B i j : ℂ) * ((mat B.symm j l : ℂ) * v l) =
            (if i = l then 1 else 0) * v l := fun l ↦ by
          have h2 : ∑ j : Fin m, (mat B i j : ℂ) * (mat B.symm j l : ℂ) =
              ((mat (B * B.symm) i l : ℝ) : ℂ) := by
            rw [hmat_mul, Matrix.mul_apply, Complex.ofReal_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by rw [Complex.ofReal_mul]
          rw [show B * B.symm = 1 from mul_inv_cancel B, hmat_one, Matrix.one_apply] at h2
          calc ∑ j : Fin m, (mat B i j : ℂ) * ((mat B.symm j l : ℂ) * v l)
              = (∑ j : Fin m, (mat B i j : ℂ) * (mat B.symm j l : ℂ)) * v l := by
                  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ by ring
            _ = (if i = l then 1 else 0) * v l := by
                  rw [h2]; split_ifs <;> simp
        simp [h1]
      norm_map' := fun v ↦ by
        let w : EuclideanSpace ℂ (Fin m) :=
          WithLp.toLp 2 (fun i ↦ ∑ j : Fin m, (mat B i j : ℂ) * v j)
        have hsq : ‖w‖ ^ 2 = ‖v‖ ^ 2 := by
          have hinner : ∀ x : EuclideanSpace ℂ (Fin m),
              ((‖x‖ ^ 2 : ℝ) : ℂ) = ∑ i : Fin m, starRingEnd ℂ (x i) * x i := fun x ↦ by
            rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
          apply Complex.ofReal_injective
          rw [hinner w, hinner v]
          simp only [w, map_sum, map_mul, Complex.conj_ofReal, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_comm]
          have hsum_k : ∀ y : Fin m,
              ∑ x : Fin m, (mat B x y : ℂ) * starRingEnd ℂ (v y) * ((mat B x j : ℂ) * v j) =
                (if y = j then 1 else 0) * (starRingEnd ℂ (v y) * v j) := fun y ↦ by
            have h2 : ∑ x : Fin m, (mat B x y : ℂ) * (mat B x j : ℂ) =
                if y = j then 1 else 0 := by
              have h3 := congrArg Complex.ofReal (hmat_orth B y j)
              rw [Complex.ofReal_sum] at h3
              simpa [Complex.ofReal_mul, apply_ite Complex.ofReal] using h3
            calc ∑ x : Fin m, (mat B x y : ℂ) * starRingEnd ℂ (v y) * ((mat B x j : ℂ) * v j)
                = (∑ x : Fin m, (mat B x y : ℂ) * (mat B x j : ℂ)) *
                    (starRingEnd ℂ (v y) * v j) := by
                    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ ↦ by ring
              _ = _ := by rw [h2]
          rw [Finset.sum_congr rfl fun y _ ↦ hsum_k y]
          simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        change ‖w‖ = ‖v‖
        nlinarith [norm_nonneg w, norm_nonneg v] }
  have htoU_mul : ∀ B₁ B₂ : U ≃ₗᵢ[ℝ] U, toU (B₁ * B₂) = toU B₁ * toU B₂ := fun B₁ B₂ ↦ by
    ext v i
    change ∑ j : Fin m, (mat (B₁ * B₂) i j : ℂ) * v j =
      ∑ l : Fin m, (mat B₁ i l : ℂ) * ∑ j : Fin m, (mat B₂ l j : ℂ) * v j
    simp only [hmat_mul, Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have htoU_one : toU 1 = 1 := by
    ext v i
    change ∑ j : Fin m, (mat 1 i j : ℂ) * v j = v i
    rw [hmat_one]; simp [Matrix.one_apply, apply_ite Complex.ofReal]
  have htoU_pow : ∀ (B : U ≃ₗᵢ[ℝ] U) (n : ℕ), toU (B ^ n) = (toU B) ^ n := fun B n ↦ by
    induction n with
    | zero => simpa only [pow_zero] using htoU_one
    | succ r ih => rw [pow_succ, pow_succ, htoU_mul, ih]
  have htoU_inv : ∀ B : U ≃ₗᵢ[ℝ] U, toU B⁻¹ = (toU B)⁻¹ := fun B ↦
    (inv_eq_of_mul_eq_one_right (by rw [← htoU_mul, mul_inv_cancel, htoU_one])).symm
  have htoU_zpow : ∀ (B : U ≃ₗᵢ[ℝ] U) (n : ℤ), toU (B ^ n) = (toU B) ^ n := fun B n ↦ by
    cases n with
    | ofNat r => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using htoU_pow B r
    | negSucc r =>
        simp only [zpow_negSucc, htoU_inv, htoU_pow]
  have hU_comm : ∀ i j : Fin k, toU (A i) * toU (A j) = toU (A j) * toU (A i) := fun i j ↦ by
    rw [← htoU_mul, hcomm i j, htoU_mul]
  obtain ⟨u₀, ev₀, hev₀_norm, hev₀_eq⟩ := exists_orthonormalBasis_simultaneous_eigenvectors
    (fun i : Fin k ↦ toU (A i)) hU_comm
  let eIdx : Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin m))) ≃ Fin m :=
    finCongr (by rw [finrank_euclideanSpace_fin])
  let u : OrthonormalBasis (Fin m) ℂ (EuclideanSpace ℂ (Fin m)) := u₀.reindex eIdx
  let ev : Fin k → Fin m → ℂ := fun i j ↦ ev₀ i (eIdx.symm j)
  have hev_norm : ∀ i j, ‖ev i j‖ = 1 := fun i j ↦ hev₀_norm i (eIdx.symm j)
  have hev_eq : ∀ i j, toU (A i) (u j) = ev i j • u j := fun i j ↦ by
    simpa only [u, OrthonormalBasis.reindex_apply, ev] using hev₀_eq i (eIdx.symm j)
  -- Pigeonhole on `Fin k → Fin (N + 1)` mapped to `Fin m → Fin M` via angles of `∏ ev i j ^ a i`
  have hcard_lt : Fintype.card (Fin m → Fin M) < Fintype.card (Fin k → Fin (N + 1)) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hlt_real : ((M : ℝ) ^ m) < ((N + 1 : ℝ) ^ k) := by
      have h1 : (M : ℝ) ^ ((m : ℝ) / k) < (N : ℝ) + 1 :=
        lt_of_le_of_lt (Nat.le_ceil _) (lt_add_one _)
      have h2 := Real.rpow_lt_rpow (by positivity) h1 hk_pos
      rw [← Real.rpow_mul hM_pos.le, div_mul_cancel₀ _ hk_pos.ne', Real.rpow_natCast,
        Real.rpow_natCast] at h2
      exact h2
    exact_mod_cast hlt_real
  let box : (Fin k → Fin (N + 1)) → (Fin m → Fin M) := fun a j ↦
    let z : ℂ := ∏ i : Fin k, ev i j ^ (a i : ℕ)
    let θ : ℝ := Complex.arg z
    let idx : ℕ := min (M - 1) (Nat.floor ((M : ℝ) * (θ + Real.pi) / (2 * Real.pi)))
    ⟨idx, lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hM zero_lt_one)⟩
  obtain ⟨a, b, hab_ne, hab_box⟩ := Fintype.exists_ne_map_eq_of_card_lt box hcard_lt
  let c : Fin k → ℤ := fun i ↦ (a i : ℤ) - (b i : ℤ)
  have hc_ne : c ≠ 0 := fun h0 ↦ hab_ne (funext fun i ↦ by
    have h1 := congrFun h0 i
    simp only [c, Pi.zero_apply, sub_eq_zero, Int.natCast_inj] at h1
    exact Fin.ext h1)
  have hc_le : ∀ i : Fin k, |c i| ≤ N := fun i ↦ by
    have ha : (a i : ℤ) ≤ N := Int.ofNat_le.mpr (Nat.le_of_lt_succ (a i).isLt)
    have hb : (b i : ℤ) ≤ N := Int.ofNat_le.mpr (Nat.le_of_lt_succ (b i).isLt)
    have ha0 : 0 ≤ (a i : ℤ) := Int.natCast_nonneg _
    have hb0 : 0 ≤ (b i : ℤ) := Int.natCast_nonneg _
    rw [abs_le]; constructor <;> linarith
  refine ⟨c, hc_ne, hc_le, ?_⟩
  let P_rot : U ≃ₗᵢ[ℝ] U := (List.ofFn fun i : Fin k ↦ A i ^ c i).prod
  -- Eigenvalues of `toU P_rot` on `u j`
  have hP_eig : ∀ j : Fin m,
      toU P_rot (u j) = (∏ i : Fin k, ev i j ^ c i) • u j := by
    intro j
    have hprod_toU : toU P_rot = (List.ofFn fun i : Fin k ↦ toU (A i) ^ c i).prod := by
      have hlist : ∀ L : List (U ≃ₗᵢ[ℝ] U), toU L.prod = (L.map toU).prod := fun L ↦ by
        induction L with
        | nil => exact htoU_one
        | cons x xs ih => rw [List.prod_cons, List.map_cons, List.prod_cons, htoU_mul, ih]
      dsimp only [P_rot]
      rw [hlist, List.map_ofFn]
      congr 1; apply List.ofFn_inj.mpr; funext i; exact htoU_zpow (A i) (c i)
    have heig_zpow : ∀ (i : Fin k) (n : ℤ), (toU (A i) ^ n) (u j) = ev i j ^ n • u j := by
      intro i n
      have hne0 : ev i j ≠ 0 := fun h0 ↦ by
        have h1 := hev_norm i j; rw [h0, norm_zero] at h1; norm_num at h1
      refine Int.induction_on n (by simp) (fun r ih ↦ ?_) (fun r ih ↦ ?_)
      · rw [zpow_add, zpow_one, zpow_add₀ hne0, zpow_one, LinearIsometryEquiv.coe_mul,
          Function.comp_apply, hev_eq i j, map_smul, ih, smul_smul, mul_comm]
      · have hinv : (toU (A i))⁻¹ (u j) = (ev i j)⁻¹ • u j := by
          apply (toU (A i)).injective
          change (toU (A i)) ((toU (A i)).symm (u j)) = (toU (A i)) ((ev i j)⁻¹ • u j)
          rw [LinearIsometryEquiv.apply_symm_apply, map_smul, hev_eq i j, smul_smul,
            inv_mul_cancel₀ hne0, one_smul]
        rw [zpow_sub, zpow_one, zpow_sub₀ hne0, zpow_one, div_eq_mul_inv,
          LinearIsometryEquiv.coe_mul, Function.comp_apply, hinv, map_smul, ih, smul_smul,
          mul_comm]
    have hlist_eig : ∀ L : List (Fin k),
        (L.map fun i ↦ toU (A i) ^ c i).prod (u j) = (L.map fun i ↦ ev i j ^ c i).prod • u j := by
      intro L
      induction L with
      | nil => simp
      | cons i is ih =>
          rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons,
            LinearIsometryEquiv.coe_mul, Function.comp_apply, ih, map_smul, heig_zpow,
            smul_smul, mul_comm]
    rw [hprod_toU, List.ofFn_eq_map, hlist_eig, Fin.prod_univ_def]
  have heig_close : ∀ j : Fin m,
      ‖(∏ i : Fin k, ev i j ^ c i) - 1‖ ≤ 2 * Real.pi / M := by
    intro j
    let za : ℂ := ∏ i : Fin k, ev i j ^ (a i : ℕ)
    let zb : ℂ := ∏ i : Fin k, ev i j ^ (b i : ℕ)
    have hza_norm : ‖za‖ = 1 := by simp [za, norm_prod, hev_norm]
    have hzb_norm : ‖zb‖ = 1 := by simp [zb, norm_prod, hev_norm]
    have hratio : (∏ i : Fin k, ev i j ^ c i) = za / zb := by
      rw [div_eq_mul_inv, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hne0 : ev i j ≠ 0 := fun h0 ↦ by
        have h1 := hev_norm i j; rw [h0, norm_zero] at h1; norm_num at h1
      rw [show c i = (a i : ℤ) - (b i : ℤ) from rfl, zpow_sub₀ hne0, zpow_natCast, zpow_natCast,
        div_eq_mul_inv]
    have hθ_diff : |Complex.arg za - Complex.arg zb| ≤ 2 * Real.pi / M := by
      have hbox_eq : (box a j).val = (box b j).val := congrArg Fin.val (congrFun hab_box j)
      have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
      have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
      let xa : ℝ := (M : ℝ) * (Complex.arg za + Real.pi) / (2 * Real.pi)
      let xb : ℝ := (M : ℝ) * (Complex.arg zb + Real.pi) / (2 * Real.pi)
      have hxa_bounds : 0 < xa ∧ xa ≤ M := by
        have h1 := Complex.neg_pi_lt_arg za
        have h2 := Complex.arg_le_pi za
        refine ⟨div_pos (mul_pos hM_pos (by linarith)) (by positivity), ?_⟩
        rw [div_le_iff₀ (by positivity)]; nlinarith
      have hxb_bounds : 0 < xb ∧ xb ≤ M := by
        have h1 := Complex.neg_pi_lt_arg zb
        have h2 := Complex.arg_le_pi zb
        refine ⟨div_pos (mul_pos hM_pos (by linarith)) (by positivity), ?_⟩
        rw [div_le_iff₀ (by positivity)]; nlinarith
      have hbox_bounds : ∀ x : ℝ, 0 < x → x ≤ M →
          ((min (M - 1) (Nat.floor x) : ℕ) : ℝ) ≤ x ∧
            x ≤ ((min (M - 1) (Nat.floor x) : ℕ) : ℝ) + 1 := by
        intro x hx0 hxM
        by_cases hfl : Nat.floor x ≤ M - 1
        · rw [min_eq_right hfl]
          exact ⟨Nat.floor_le hx0.le, (Nat.lt_floor_add_one x).le⟩
        · have hge : M - 1 ≤ Nat.floor x := le_of_not_ge hfl
          rw [min_eq_left hge]
          have hM1 : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
            rw [Nat.cast_sub hM, Nat.cast_one]
          rw [hM1]
          have hx_ge : (M : ℝ) - 1 ≤ x := by
            have h2 : ((M - 1 : ℕ) : ℝ) ≤ (Nat.floor x : ℝ) := Nat.cast_le.mpr hge
            rw [hM1] at h2
            exact h2.trans (Nat.floor_le hx0.le)
          exact ⟨hx_ge, by linarith⟩
      obtain ⟨ha1, ha2⟩ := hbox_bounds xa hxa_bounds.1 hxa_bounds.2
      obtain ⟨hb1, hb2⟩ := hbox_bounds xb hxb_bounds.1 hxb_bounds.2
      have heq_cast : ((min (M - 1) (Nat.floor xa) : ℕ) : ℝ) =
          ((min (M - 1) (Nat.floor xb) : ℕ) : ℝ) := by exact_mod_cast hbox_eq
      have hdiff_x : |xa - xb| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith
      have hrel : xa - xb = (M : ℝ) * (Complex.arg za - Complex.arg zb) / (2 * Real.pi) := by
        dsimp only [xa, xb]; ring
      rw [hrel, abs_div, abs_mul, abs_of_pos hM_pos,
        abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), div_le_one (by positivity)] at hdiff_x
      rw [le_div_iff₀ hM_pos]; linarith
    have hexp_za : za = Complex.exp (Complex.arg za * Complex.I) := by
      have h1 := Complex.norm_mul_exp_arg_mul_I za
      rw [hza_norm, Complex.ofReal_one, one_mul] at h1; exact h1.symm
    have hexp_zb : zb = Complex.exp (Complex.arg zb * Complex.I) := by
      have h1 := Complex.norm_mul_exp_arg_mul_I zb
      rw [hzb_norm, Complex.ofReal_one, one_mul] at h1; exact h1.symm
    have hchord : ∀ t : ℝ, ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ≤ |t| := fun t ↦ by
      have hsq : ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ^ 2 ≤ |t| ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
          Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.one_re, Complex.one_im,
          sub_zero]
        have hcos : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
          have h1 := Real.cos_two_mul' (t / 2)
          have h2 : 2 * (t / 2) = t := by ring
          rw [h2] at h1
          have h3 := Real.sin_sq_add_cos_sq (t / 2)
          linarith
        have hsin_le : |Real.sin (t / 2)| ≤ |t / 2| := Real.abs_sin_le_abs
        have hsin_sq : Real.sin (t / 2) ^ 2 ≤ (t / 2) ^ 2 := by
          have h1 := sq_le_sq.mpr hsin_le
          simpa using h1
        have htrig := Real.sin_sq_add_cos_sq t
        rw [sq_abs]
        nlinarith [htrig, hcos, hsin_sq]
      nlinarith [norm_nonneg (Complex.exp ((t : ℂ) * Complex.I) - 1), abs_nonneg t]
    rw [hratio, hexp_za, hexp_zb, ← Complex.exp_sub,
      show (Complex.arg za : ℂ) * Complex.I - (Complex.arg zb : ℂ) * Complex.I =
        ((Complex.arg za - Complex.arg zb : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact (hchord _).trans hθ_diff
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  let xℂ : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2 (fun i ↦ (e.repr x i : ℂ))
  have hx_norm : ‖xℂ‖ = ‖x‖ := by
    have hsq : ‖xℂ‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, ← e.repr.norm_map x, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [xℂ]
    nlinarith [norm_nonneg xℂ, norm_nonneg x]
  have hdiff_norm : ‖P_rot x - x‖ = ‖toU P_rot xℂ - xℂ‖ := by
    have hsq : ‖P_rot x - x‖ ^ 2 = ‖toU P_rot xℂ - xℂ‖ ^ 2 := by
      rw [← e.repr.norm_map (P_rot x - x), EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hcoord : (e.repr (P_rot x) i : ℂ) = (toU P_rot xℂ) i := by
        rw [e.repr_apply_apply]
        change (⟪e i, P_rot x⟫_ℝ : ℂ) = ∑ j : Fin m, (mat P_rot i j : ℂ) * (e.repr x j : ℂ)
        have hsum : x = ∑ j : Fin m, e.repr x j • e j := (e.sum_repr x).symm
        conv_lhs => rw [hsum, map_sum, inner_sum]
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, inner_smul_right, Complex.ofReal_mul, mul_comm]
      have hsub : ((e.repr (P_rot x - x) i : ℝ) : ℂ) = (toU P_rot xℂ - xℂ) i := by
        simp only [map_sub, PiLp.sub_apply, Complex.ofReal_sub, hcoord, xℂ]
      rw [← Complex.norm_real, hsub]
    nlinarith [norm_nonneg (P_rot x - x), norm_nonneg (toU P_rot xℂ - xℂ)]
  change ‖P_rot x - x‖ ≤ (2 * Real.pi / M) * ‖x‖
  rw [hdiff_norm, ← hx_norm]
  have hsq : ‖toU P_rot xℂ - xℂ‖ ^ 2 ≤ ((2 * Real.pi / M) * ‖xℂ‖) ^ 2 := by
    rw [mul_pow, ← u.repr.norm_map (toU P_rot xℂ - xℂ), ← u.repr.norm_map xℂ,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hcoef : u.repr (toU P_rot xℂ - xℂ) j =
        ((∏ i : Fin k, ev i j ^ c i) - 1) * u.repr xℂ j := by
      have h1 : ⟪u j, toU P_rot xℂ⟫_ℂ = (∏ i : Fin k, ev i j ^ c i) * ⟪u j, xℂ⟫_ℂ := by
        conv_lhs => rw [← u.sum_repr xℂ, map_sum, inner_sum]
        rw [Finset.sum_eq_single j]
        · rw [map_smul, hP_eig j, inner_smul_right, inner_smul_right,
            orthonormal_iff_ite.mp u.orthonormal j j,
            ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one, mul_comm, u.repr_apply_apply]
        · intro l _ hlj
          rw [map_smul, hP_eig l, inner_smul_right, inner_smul_right,
            orthonormal_iff_ite.mp u.orthonormal j l,
            ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hlj), mul_zero, mul_zero]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      rw [map_sub, PiLp.sub_apply, u.repr_apply_apply, u.repr_apply_apply, h1, sub_mul, one_mul]
    rw [hcoef, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (sq_le_sq' (by linarith [norm_nonneg ((∏ i : Fin k, ev i j ^ c i) - 1),
        show (0 : ℝ) ≤ 2 * Real.pi / M by positivity]) (heig_close j))
      (sq_nonneg _)
  have h1 := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at h1

end SimultaneousDiagonalization

end TauCeti
end
