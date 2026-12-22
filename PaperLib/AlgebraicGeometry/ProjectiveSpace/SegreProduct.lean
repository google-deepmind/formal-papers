module

public import PaperLib.AlgebraicGeometry.ProjectiveSpace.SegreCharts

import PaperLib.RingTheory.SegreSubalgebra.Basic

/-!
# Glued Projections and the Segre Fiber-Product Isomorphism

Building on the Segre graded presentation and affine chart `R`-algebra equivalences from
`PaperLib.AlgebraicGeometry.ProjectiveSpace.SegreCharts`, this module proves that the standard
Segre opens `D₊(g_{i, j})` cover `Proj (S_{R, σ, τ})`, glues the coordinate chart inclusions across
overlaps to construct the global projections `segreProjFst : Proj (S_{R, σ, τ}) ⟶ ℙ(σ; R)` and
`segreProjSnd : Proj (S_{R, σ, τ}) ⟶ ℙ(τ; R)` over `Spec R`, and proves that the induced comparison
morphism `segreProjToPullback` is an isomorphism of schemes, yielding the canonical `Spec R`-scheme
isomorphism `segreProductIso : ℙ(σ; R) ×_{Spec R} ℙ(τ; R) ≅ Proj (S_{R, σ, τ})`.

## Main declarations

- `AlgebraicGeometry.irrelevant_segre_le_span_gen`, `AlgebraicGeometry.iSup_basicOpen_segreGen`:
  the Segre generators `g_{i, j} = X_i Y_j` span the irrelevant ideal and their principal opens
  cover `Proj (S_{R, σ, τ})`.
- `AlgebraicGeometry.segreProjFst`, `AlgebraicGeometry.segreProjSnd`:
  global scheme projections `Proj (S_{R, σ, τ}) ⟶ ℙ(σ; R)` and `Proj (S_{R, σ, τ}) ⟶ ℙ(τ; R)`
  glued from `segreAwayAlgEquiv`.
- `AlgebraicGeometry.segreProjToPullback`, `AlgebraicGeometry.isIso_segreProjToPullback`,
  `AlgebraicGeometry.segreProductIso`:
  universal pullback comparison morphism and the global `Spec R`-isomorphism
  `ℙ(σ; R) ×_{Spec R} ℙ(τ; R) ≅ Proj (S_{R, σ, τ})`, with chart preimage compatibility
  `AlgebraicGeometry.segreProductIso_hom_preimage_basicOpen`.
-/

public section

open CategoryTheory CategoryTheory.Limits HomogeneousLocalization MvPolynomial
open scoped TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.SegreSubalgebra.gradedAlgebraLeft

local notation3 "segreGrading(" R ", " σ ", " τ ")" =>
  (MvPolynomial.segreSubalgebra R σ τ).grading
    (MvPolynomial.weightedHomogeneousSubmodule R (Sum.elim (1 : σ → ℕ) (0 : τ → ℕ)))

universe u

namespace AlgebraicGeometry

section SegreFiberProductIso

variable (R σ τ : Type u) [CommRing R]

/-- The irrelevant ideal of `segreGrading(R, σ, τ)` is contained in the ideal spanned by all
Segre generators `SegreSubalgebra.gen p.1 p.2` (`p : σ × τ`). -/
theorem irrelevant_segre_le_span_gen :
    (HomogeneousIdeal.irrelevant segreGrading(R, σ, τ)).toIdeal ≤
      Ideal.span (Set.range fun p : σ × τ ↦ SegreSubalgebra.gen (R := R) p.1 p.2) := by
  rw [HomogeneousIdeal.irrelevant_eq_span, Ideal.span_le]
  intro a ha
  simp only [Set.mem_iUnion, SetLike.mem_coe] at ha
  obtain ⟨m, hm, ha⟩ := ha
  have hdiag : a.val ∈ SegreSubalgebra.diagonalSubmodule R σ τ m := by
    rw [SegreSubalgebra.diagonalSubmodule_eq_inf_weightedLeft]
    exact ⟨a.property, (Subalgebra.mem_grading_iff _ _).mp ha⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have hc0 : constantCoeff a.val = 0 := by
    rw [constantCoeff_eq]
    by_contra hne
    have h0 := (SegreSubalgebra.mem_diagonalSubmodule_iff.mp hdiag hne).1
    rw [map_zero] at h0
    exact Nat.succ_ne_zero k h0.symm
  rw [← SegreSubalgebra.maxIdeal_def]
  exact SegreSubalgebra.mem_maxIdeal_iff.mpr hc0

/-- **Standard Segre open cover (`D₊(g_{i, j})`).** The principal homogeneous opens
`Proj.basicOpen segreGrading(R, σ, τ) (SegreSubalgebra.gen p.1 p.2)` cover `Proj (S_{R, σ, τ})`. -/
theorem iSup_basicOpen_segreGen :
    ⨆ p : σ × τ, Proj.basicOpen segreGrading(R, σ, τ) (SegreSubalgebra.gen p.1 p.2) = ⊤ :=
  Proj.iSup_basicOpen_eq_top _ _ (irrelevant_segre_le_span_gen R σ τ)

/-- The irrelevant ideal of `MvPolynomial.homogeneousSubmodule σ R` is contained in the ideal
spanned by the coordinate indeterminates `X i` (`i : σ`). -/
private lemma irrelevant_mvPolynomial_le_span_X {R' σ' : Type*} [CommRing R'] :
    (HomogeneousIdeal.irrelevant (homogeneousSubmodule σ' R')).toIdeal ≤
      Ideal.span (Set.range (X : σ' → MvPolynomial σ' R')) := by
  rw [HomogeneousIdeal.irrelevant_eq_span, Ideal.span_le]
  intro P hP
  simp only [Set.mem_iUnion, SetLike.mem_coe] at hP
  obtain ⟨m, hm, hP⟩ := hP
  have hPhom : P.IsHomogeneous m := (mem_homogeneousSubmodule m P).mp hP
  rw [← P.support_sum_monomial_coeff]
  refine Ideal.sum_mem _ fun d hd ↦ ?_
  have hdeg : d.degree = m := by
    rw [Finsupp.degree_eq_weight_one]
    exact hPhom (mem_support_iff.mp hd)
  have hd_ne : d ≠ 0 := by
    intro hd0
    rw [hd0, map_zero] at hdeg
    exact hm.ne hdeg
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hd_ne
  have hid : 1 ≤ d i := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
  have hle : Finsupp.single i 1 ≤ d := Finsupp.single_le_iff.mpr hid
  have hfac : monomial d (P.coeff d) = monomial (d - Finsupp.single i 1) (P.coeff d) * X i := by
    rw [X, monomial_mul_monomial, mul_one, tsub_add_cancel_of_le hle]
  rw [hfac]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

/-- The standard coordinate opens `D₊(X i)` (`i : σ`) cover
`Proj (MvPolynomial.homogeneousSubmodule σ R)`. -/
private lemma iSup_basicOpen_mvPolynomial_X (R' σ' : Type u) [CommRing R'] :
    ⨆ i : σ', Proj.basicOpen (homogeneousSubmodule σ' R') (X i) = ⊤ :=
  Proj.iSup_basicOpen_eq_top _ _ irrelevant_mvPolynomial_le_span_X

private noncomputable def segreAffineOpenCover :
    (Proj segreGrading(R, σ, τ)).AffineOpenCover :=
  Proj.affineOpenCoverOfIrrelevantLESpan segreGrading(R, σ, τ)
    (fun p : σ × τ ↦ SegreSubalgebra.gen p.1 p.2)
    (fun p ↦ segreGen_mem_grading_one p.1 p.2)
    (fun _ ↦ one_pos)
    (irrelevant_segre_le_span_gen R σ τ)

private noncomputable def segreChartFstRingHom (i : σ) (j : τ) :
    Away (homogeneousSubmodule σ R) (X i) →+*
      Away segreGrading(R, σ, τ) (SegreSubalgebra.gen (R := R) (σ := σ) (τ := τ) i j) :=
  (segreAwayAlgEquiv R σ τ i j).toRingHom.comp Algebra.TensorProduct.includeLeftRingHom

private noncomputable def segreChartSndRingHom (i : σ) (j : τ) :
    Away (homogeneousSubmodule τ R) (X j) →+*
      Away segreGrading(R, σ, τ) (SegreSubalgebra.gen (R := R) (σ := σ) (τ := τ) i j) :=
  (segreAwayAlgEquiv R σ τ i j).toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom

private noncomputable def segreChartToFst (p : σ × τ) :
    Spec (.of (Away segreGrading(R, σ, τ) (SegreSubalgebra.gen p.1 p.2))) ⟶
      Proj (homogeneousSubmodule σ R) :=
  Spec.map (CommRingCat.ofHom (segreChartFstRingHom R σ τ p.1 p.2)) ≫
    Proj.awayι (homogeneousSubmodule σ R) (X p.1) (mvX_mem_homogeneousSubmodule_one R p.1) one_pos

private noncomputable def segreChartToSnd (p : σ × τ) :
    Spec (.of (Away segreGrading(R, σ, τ) (SegreSubalgebra.gen p.1 p.2))) ⟶
      Proj (homogeneousSubmodule τ R) :=
  Spec.map (CommRingCat.ofHom (segreChartSndRingHom R σ τ p.1 p.2)) ≫
    Proj.awayι (homogeneousSubmodule τ R) (X p.2) (mvX_mem_homogeneousSubmodule_one R p.2) one_pos

private lemma segreChartFstRingHom_eq_lift (i : σ) (j : τ) :
    segreChartFstRingHom R σ τ i j =
      let φ : MvPolynomial σ R →+*
          Away segreGrading(R, σ, τ) (SegreSubalgebra.gen (R := R) (σ := σ) (τ := τ) i j) :=
        (eval₂Hom ((fromZeroRingHom segreGrading(R, σ, τ) _).comp
            (algebraMap R (segreGrading(R, σ, τ) 0)))
          (fun a ↦ segreGenOver R σ τ i j a j))
      Away.lift (homogeneousSubmodule σ R) φ (by
        change IsUnit (eval₂Hom _ _ (X i))
        rw [eval₂Hom_X', segreGenOver_self]
        exact isUnit_one) := by
  let φ : MvPolynomial σ R →+*
      Away segreGrading(R, σ, τ) (SegreSubalgebra.gen (R := R) (σ := σ) (τ := τ) i j) :=
    eval₂Hom ((fromZeroRingHom segreGrading(R, σ, τ) _).comp
        (algebraMap R (segreGrading(R, σ, τ) 0)))
      (fun a ↦ segreGenOver R σ τ i j a j)
  have hφi : φ (X i) = 1 := by
    change eval₂Hom _ _ (X i) = 1
    rw [eval₂Hom_X', segreGenOver_self]
  have hu : IsUnit (φ (X i)) := hφi ▸ isUnit_one
  have hu1 : hu.unit = 1 := Units.ext hφi
  let L : Away (homogeneousSubmodule σ R) (X i) →+* _ :=
    Away.lift (homogeneousSubmodule σ R) φ hu
  refine RingHom.ext fun z ↦ ?_
  rw [← (mvPolynomialAwayXAlgEquiv R σ i).symm_apply_apply z]
  have hf : (segreChartFstRingHom R σ τ i j).comp
      (mvPolynomialAwayXAlgEquiv R σ i).symm.toRingHom =
      L.comp (mvPolynomialAwayXAlgEquiv R σ i).symm.toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r ↦ ?_) (fun a ↦ ?_)
    · change segreAwayAlgEquiv R σ τ i j
          ((mvPolynomialAwayXAlgEquiv R σ i).symm (algebraMap R _ r) ⊗ₜ[R] 1) =
        Away.lift (homogeneousSubmodule σ R) φ hu
          ((mvPolynomialAwayXAlgEquiv R σ i).symm (algebraMap R _ r))
      rw [(mvPolynomialAwayXAlgEquiv R σ i).symm.commutes r,
        ← Algebra.TensorProduct.algebraMap_apply, segreAwayAlgEquiv_algebraMap]
      symm
      refine (Away.lift_algebraMap (𝒜 := homogeneousSubmodule σ R) φ hu
        (algebraMap R (homogeneousSubmodule σ R 0) r)).trans ?_
      rw [SetLike.GradeZero.coe_algebraMap, MvPolynomial.algebraMap_eq]
      exact eval₂Hom_C _ _ r
    · change segreAwayAlgEquiv R σ τ i j
          ((mvPolynomialAwayXAlgEquiv R σ i).symm (X a) ⊗ₜ[R] 1) =
        Away.lift (homogeneousSubmodule σ R) φ hu
          ((mvPolynomialAwayXAlgEquiv R σ i).symm (X a))
      rw [mvPolynomialAwayXAlgEquiv_symm_X, segreAwayAlgEquiv_X_tmul_one, ← segreGenOver_def,
        Away.lift_mk,
        hu1, one_pow, inv_one, Units.val_one, mul_one]
      exact (eval₂Hom_X' ((fromZeroRingHom segreGrading(R, σ, τ) _).comp
        (algebraMap R (segreGrading(R, σ, τ) 0)))
        (fun a ↦ segreGenOver R σ τ i j a j) a.val).symm
  exact RingHom.congr_fun hf (mvPolynomialAwayXAlgEquiv R σ i z)

private lemma segreChartSndRingHom_eq_lift (i : σ) (j : τ) :
    segreChartSndRingHom R σ τ i j =
      let ψ : MvPolynomial τ R →+*
          Away segreGrading(R, σ, τ) (SegreSubalgebra.gen (R := R) (σ := σ) (τ := τ) i j) :=
        (eval₂Hom ((fromZeroRingHom segreGrading(R, σ, τ) _).comp
            (algebraMap R (segreGrading(R, σ, τ) 0)))
          (fun b ↦ segreGenOver R σ τ i j i b))
      Away.lift (homogeneousSubmodule τ R) ψ (by
        change IsUnit (eval₂Hom _ _ (X j))
        rw [eval₂Hom_X', segreGenOver_self]
        exact isUnit_one) := by
  let ψ : MvPolynomial τ R →+*
      Away segreGrading(R, σ, τ) (SegreSubalgebra.gen (R := R) (σ := σ) (τ := τ) i j) :=
    eval₂Hom ((fromZeroRingHom segreGrading(R, σ, τ) _).comp
        (algebraMap R (segreGrading(R, σ, τ) 0)))
      (fun b ↦ segreGenOver R σ τ i j i b)
  have hψj : ψ (X j) = 1 := by
    change eval₂Hom _ _ (X j) = 1
    rw [eval₂Hom_X', segreGenOver_self]
  have hu : IsUnit (ψ (X j)) := hψj ▸ isUnit_one
  have hu1 : hu.unit = 1 := Units.ext hψj
  let L : Away (homogeneousSubmodule τ R) (X j) →+* _ :=
    Away.lift (homogeneousSubmodule τ R) ψ hu
  refine RingHom.ext fun z ↦ ?_
  rw [← (mvPolynomialAwayXAlgEquiv R τ j).symm_apply_apply z]
  have hf : (segreChartSndRingHom R σ τ i j).comp
      (mvPolynomialAwayXAlgEquiv R τ j).symm.toRingHom =
      L.comp (mvPolynomialAwayXAlgEquiv R τ j).symm.toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r ↦ ?_) (fun b ↦ ?_)
    · change segreAwayAlgEquiv R σ τ i j
          (1 ⊗ₜ[R] (mvPolynomialAwayXAlgEquiv R τ j).symm (algebraMap R _ r)) =
        Away.lift (homogeneousSubmodule τ R) ψ hu
          ((mvPolynomialAwayXAlgEquiv R τ j).symm (algebraMap R _ r))
      rw [(mvPolynomialAwayXAlgEquiv R τ j).symm.commutes r,
        ← Algebra.TensorProduct.tmul_one_eq_one_tmul,
        ← Algebra.TensorProduct.algebraMap_apply, segreAwayAlgEquiv_algebraMap]
      symm
      refine (Away.lift_algebraMap (𝒜 := homogeneousSubmodule τ R) ψ hu
        (algebraMap R (homogeneousSubmodule τ R 0) r)).trans ?_
      rw [SetLike.GradeZero.coe_algebraMap, MvPolynomial.algebraMap_eq]
      exact eval₂Hom_C _ _ r
    · change segreAwayAlgEquiv R σ τ i j
          (1 ⊗ₜ[R] (mvPolynomialAwayXAlgEquiv R τ j).symm (X b)) =
        Away.lift (homogeneousSubmodule τ R) ψ hu
          ((mvPolynomialAwayXAlgEquiv R τ j).symm (X b))
      rw [mvPolynomialAwayXAlgEquiv_symm_X, segreAwayAlgEquiv_one_tmul_X, ← segreGenOver_def,
        Away.lift_mk,
        hu1, one_pow, inv_one, Units.val_one, mul_one]
      exact (eval₂Hom_X' ((fromZeroRingHom segreGrading(R, σ, τ) _).comp
        (algebraMap R (segreGrading(R, σ, τ) 0)))
        (fun b ↦ segreGenOver R σ τ i j i b) b.val).symm
  exact RingHom.congr_fun hf (mvPolynomialAwayXAlgEquiv R τ j z)

private lemma ringHom_apply_const_mul_homogeneous {R' A S : Type*} [CommRing R'] [CommRing S]
    (φ₁ φ₂ : MvPolynomial A R' →+* S) (c : S)
    (hC : ∀ r : R', φ₁ (C r) = φ₂ (C r))
    (hX : ∀ a : A, φ₂ (X a) = c * φ₁ (X a))
    {n : ℕ} {P : MvPolynomial A R'} (hP : P ∈ homogeneousSubmodule A R' n) :
    φ₂ P = c ^ n * φ₁ P := by
  have hPhom : P.IsHomogeneous n := (mem_homogeneousSubmodule n P).mp hP
  rw [← P.support_sum_monomial_coeff, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_deg : d.degree = n := by
    rw [Finsupp.degree_eq_weight_one]
    exact hPhom (mem_support_iff.mp hd)
  rw [monomial_eq, map_mul, map_mul, ← hC (P.coeff d), Finsupp.prod, map_prod, map_prod]
  simp only [map_pow, hX, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hsum : (∑ a ∈ d.support, d a) = n := by
    rw [← hd_deg, Finsupp.degree_apply]
  rw [hsum]
  ring

private lemma segreChartToFst_glue (p p' : (segreAffineOpenCover R σ τ).openCover.I₀) :
    pullback.fst ((segreAffineOpenCover R σ τ).openCover.f p)
          ((segreAffineOpenCover R σ τ).openCover.f p') ≫ segreChartToFst R σ τ p =
      pullback.snd ((segreAffineOpenCover R σ τ).openCover.f p)
          ((segreAffineOpenCover R σ τ).openCover.f p') ≫ segreChartToFst R σ τ p' := by
  let i := p.1; let j := p.2; let i' := p'.1; let j' := p'.2
  have hp_mem := segreGen_mem_grading_one (R := R) (σ := σ) (τ := τ) i j
  have hp'_mem := segreGen_mem_grading_one (R := R) (σ := σ) (τ := τ) i' j'
  let iso := Proj.pullbackAwayιIso segreGrading(R, σ, τ) hp_mem one_pos hp'_mem one_pos
    (rfl : SegreSubalgebra.gen i j * SegreSubalgebra.gen i' j' = _)
  refine (cancel_epi iso.inv).mp ?_
  change (iso.inv ≫ pullback.fst _ _) ≫ segreChartToFst R σ τ (i, j) =
    (iso.inv ≫ pullback.snd _ _) ≫ segreChartToFst R σ τ (i', j')
  rw [Proj.pullbackAwayιIso_inv_fst segreGrading(R, σ, τ) hp_mem one_pos hp'_mem one_pos rfl,
    Proj.pullbackAwayιIso_inv_snd segreGrading(R, σ, τ) hp_mem one_pos hp'_mem one_pos rfl,
    segreChartToFst, segreChartToFst, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc,
    ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  let B := Away segreGrading(R, σ, τ)
    (SegreSubalgebra.gen (R := R) i j * SegreSubalgebra.gen i' j')
  let m₁ : Away segreGrading(R, σ, τ) (SegreSubalgebra.gen i j) →+* B :=
    awayMap segreGrading(R, σ, τ) hp'_mem rfl
  let m₂ : Away segreGrading(R, σ, τ) (SegreSubalgebra.gen i' j') →+* B :=
    awayMap segreGrading(R, σ, τ) hp_mem (mul_comm _ _)
  let φ₁ : MvPolynomial σ R →+* B :=
    m₁.comp (eval₂Hom ((fromZeroRingHom segreGrading(R, σ, τ) _).comp
        (algebraMap R (segreGrading(R, σ, τ) 0)))
      (fun a ↦ segreGenOver R σ τ i j a j))
  let φ₂ : MvPolynomial σ R →+* B :=
    m₂.comp (eval₂Hom ((fromZeroRingHom segreGrading(R, σ, τ) _).comp
        (algebraMap R (segreGrading(R, σ, τ) 0)))
      (fun a ↦ segreGenOver R σ τ i' j' a j'))
  have hu₁ : IsUnit (φ₁ (X i)) := by
    change IsUnit (m₁ (eval₂Hom _ _ (X i)))
    rw [eval₂Hom_X', segreGenOver_self, map_one]
    exact isUnit_one
  have hu₂ : IsUnit (φ₂ (X i')) := by
    change IsUnit (m₂ (eval₂Hom _ _ (X i')))
    rw [eval₂Hom_X', segreGenOver_self, map_one]
    exact isUnit_one
  have hlhs : m₁.comp (segreChartFstRingHom R σ τ i j) =
      Away.lift (homogeneousSubmodule σ R) φ₁ hu₁ := by
    rw [segreChartFstRingHom_eq_lift R σ τ i j, RingHom.comp_homogeneousLocalizationAwayLift]
  have hrhs : m₂.comp (segreChartFstRingHom R σ τ i' j') =
      Away.lift (homogeneousSubmodule σ R) φ₂ hu₂ := by
    rw [segreChartFstRingHom_eq_lift R σ τ i' j', RingHom.comp_homogeneousLocalizationAwayLift]
  rw [hlhs, hrhs]
  let c_pos : B := m₁ (segreGenOver R σ τ i j i' j)
  let c_neg : B := m₂ (segreGenOver R σ τ i' j' i j')
  have hunit_mul : c_pos * c_neg = 1 := by
    dsimp only [c_pos, c_neg, m₁, m₂]
    rw [segreGenOver_def, segreGenOver_def]
    apply val_injective
    rw [val_mul, awayMap_mk, awayMap_mk, Away.val_mk, Away.val_mk, val_one, Localization.mk_mul,
      ← Localization.mk_one, Localization.mk_eq_mk_iff]
    refine Localization.r_of_eq ?_
    simp only [OneMemClass.coe_one, Submonoid.coe_mul, pow_one, mul_one, one_mul]
    calc
      (SegreSubalgebra.gen (R := R) i' j * SegreSubalgebra.gen i' j') *
          (SegreSubalgebra.gen i j' * SegreSubalgebra.gen i j)
        = (SegreSubalgebra.gen i' j * SegreSubalgebra.gen i j') *
            (SegreSubalgebra.gen i j * SegreSubalgebra.gen i' j') := by ring
      _ = (SegreSubalgebra.gen i' j' * SegreSubalgebra.gen i j) *
            (SegreSubalgebra.gen i j * SegreSubalgebra.gen i' j') := by
          rw [segreGen_mul_swap i' i j j']
      _ = (SegreSubalgebra.gen i j * SegreSubalgebra.gen i' j') *
            (SegreSubalgebra.gen i j * SegreSubalgebra.gen i' j') := by ring
  let u : Bˣ := ⟨c_neg, c_pos, mul_comm c_pos c_neg ▸ hunit_mul, hunit_mul⟩
  have hφ_rel : ∀ a : σ, φ₂ (X a) = (u : B) * φ₁ (X a) := by
    intro a
    dsimp only [φ₁, φ₂, u, c_neg, m₁, m₂]
    rw [RingHom.comp_apply, RingHom.comp_apply, eval₂Hom_X', eval₂Hom_X',
      segreGenOver_def, segreGenOver_def, segreGenOver_def]
    apply val_injective
    rw [val_mul, awayMap_mk, awayMap_mk, awayMap_mk, Away.val_mk, Away.val_mk, Away.val_mk,
      Localization.mk_mul, Localization.mk_eq_mk_iff]
    refine Localization.r_of_eq ?_
    simp only [Submonoid.coe_mul, pow_one]
    calc
      (SegreSubalgebra.gen (R := R) i j * SegreSubalgebra.gen i' j') *
          (SegreSubalgebra.gen i j * SegreSubalgebra.gen i' j') *
          (SegreSubalgebra.gen a j' * SegreSubalgebra.gen i j)
        = (SegreSubalgebra.gen i' j' * SegreSubalgebra.gen i j) *
            (SegreSubalgebra.gen i j * (SegreSubalgebra.gen a j' * SegreSubalgebra.gen i j) *
              SegreSubalgebra.gen i' j') := by ring
      _ = (SegreSubalgebra.gen i' j' * SegreSubalgebra.gen i j) *
            (SegreSubalgebra.gen i j * (SegreSubalgebra.gen a j * SegreSubalgebra.gen i j') *
              SegreSubalgebra.gen i' j') := by
          rw [segreGen_mul_swap a i j' j]
      _ = (SegreSubalgebra.gen i j * SegreSubalgebra.gen i' j') *
            (SegreSubalgebra.gen i j' * SegreSubalgebra.gen i j *
              (SegreSubalgebra.gen a j * SegreSubalgebra.gen i' j')) := by ring
  have hφ_C : ∀ r : R, φ₁ (C r) = φ₂ (C r) := by
    intro r
    dsimp only [φ₁, φ₂, m₁, m₂]
    simp only [RingHom.comp_apply, eval₂Hom_C]
    exact (awayMap_fromZeroRingHom segreGrading(R, σ, τ) hp'_mem rfl _).trans
      (awayMap_fromZeroRingHom segreGrading(R, σ, τ) hp_mem (mul_comm _ _) _).symm
  have hφ_hom : ∀ (n : ℕ), ∀ P ∈ homogeneousSubmodule σ R n, φ₂ P = (u : B) ^ n * φ₁ P :=
    fun _ _ hP ↦ ringHom_apply_const_mul_homogeneous φ₁ φ₂ (u : B) hφ_C hφ_rel hP
  have hu₁' : IsUnit (φ₁ (X i')) := by
    have h : (↑u⁻¹ : B) * φ₂ (X i') = φ₁ (X i') := by rw [hφ_rel i', Units.inv_mul_cancel_left]
    exact h ▸ u⁻¹.isUnit.mul hu₂
  have heq_lift : Away.lift (homogeneousSubmodule σ R) φ₂ hu₂ =
      Away.lift (homogeneousSubmodule σ R) φ₁ hu₁' :=
    Away.lift_eq_of_forall_mem φ₁ φ₂ u hφ_hom (mvX_mem_homogeneousSubmodule_one R i') hu₂ hu₁'
  rw [heq_lift]
  exact Proj.SpecMap_awayLift_awayι_eq φ₁
    (mvX_mem_homogeneousSubmodule_one R i) one_pos
    (mvX_mem_homogeneousSubmodule_one R i') one_pos hu₁ hu₁'

private lemma segreChartToSnd_glue (p p' : (segreAffineOpenCover R σ τ).openCover.I₀) :
    pullback.fst ((segreAffineOpenCover R σ τ).openCover.f p)
          ((segreAffineOpenCover R σ τ).openCover.f p') ≫ segreChartToSnd R σ τ p =
      pullback.snd ((segreAffineOpenCover R σ τ).openCover.f p)
          ((segreAffineOpenCover R σ τ).openCover.f p') ≫ segreChartToSnd R σ τ p' := by
  let i := p.1; let j := p.2; let i' := p'.1; let j' := p'.2
  have hp_mem := segreGen_mem_grading_one (R := R) (σ := σ) (τ := τ) i j
  have hp'_mem := segreGen_mem_grading_one (R := R) (σ := σ) (τ := τ) i' j'
  let iso := Proj.pullbackAwayιIso segreGrading(R, σ, τ) hp_mem one_pos hp'_mem one_pos
    (rfl : SegreSubalgebra.gen i j * SegreSubalgebra.gen i' j' = _)
  refine (cancel_epi iso.inv).mp ?_
  change (iso.inv ≫ pullback.fst _ _) ≫ segreChartToSnd R σ τ (i, j) =
    (iso.inv ≫ pullback.snd _ _) ≫ segreChartToSnd R σ τ (i', j')
  rw [Proj.pullbackAwayιIso_inv_fst segreGrading(R, σ, τ) hp_mem one_pos hp'_mem one_pos rfl,
    Proj.pullbackAwayιIso_inv_snd segreGrading(R, σ, τ) hp_mem one_pos hp'_mem one_pos rfl,
    segreChartToSnd, segreChartToSnd, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc,
    ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  let B := Away segreGrading(R, σ, τ)
    (SegreSubalgebra.gen (R := R) i j * SegreSubalgebra.gen i' j')
  let m₁ : Away segreGrading(R, σ, τ) (SegreSubalgebra.gen i j) →+* B :=
    awayMap segreGrading(R, σ, τ) hp'_mem rfl
  let m₂ : Away segreGrading(R, σ, τ) (SegreSubalgebra.gen i' j') →+* B :=
    awayMap segreGrading(R, σ, τ) hp_mem (mul_comm _ _)
  let ψ₁ : MvPolynomial τ R →+* B :=
    m₁.comp (eval₂Hom ((fromZeroRingHom segreGrading(R, σ, τ) _).comp
        (algebraMap R (segreGrading(R, σ, τ) 0)))
      (fun b ↦ segreGenOver R σ τ i j i b))
  let ψ₂ : MvPolynomial τ R →+* B :=
    m₂.comp (eval₂Hom ((fromZeroRingHom segreGrading(R, σ, τ) _).comp
        (algebraMap R (segreGrading(R, σ, τ) 0)))
      (fun b ↦ segreGenOver R σ τ i' j' i' b))
  have hu₁ : IsUnit (ψ₁ (X j)) := by
    change IsUnit (m₁ (eval₂Hom _ _ (X j)))
    rw [eval₂Hom_X', segreGenOver_self, map_one]
    exact isUnit_one
  have hu₂ : IsUnit (ψ₂ (X j')) := by
    change IsUnit (m₂ (eval₂Hom _ _ (X j')))
    rw [eval₂Hom_X', segreGenOver_self, map_one]
    exact isUnit_one
  have hlhs : m₁.comp (segreChartSndRingHom R σ τ i j) =
      Away.lift (homogeneousSubmodule τ R) ψ₁ hu₁ := by
    rw [segreChartSndRingHom_eq_lift R σ τ i j, RingHom.comp_homogeneousLocalizationAwayLift]
  have hrhs : m₂.comp (segreChartSndRingHom R σ τ i' j') =
      Away.lift (homogeneousSubmodule τ R) ψ₂ hu₂ := by
    rw [segreChartSndRingHom_eq_lift R σ τ i' j', RingHom.comp_homogeneousLocalizationAwayLift]
  rw [hlhs, hrhs]
  let c_pos : B := m₁ (segreGenOver R σ τ i j i j')
  let c_neg : B := m₂ (segreGenOver R σ τ i' j' i' j)
  have hunit_mul : c_pos * c_neg = 1 := by
    dsimp only [c_pos, c_neg, m₁, m₂]
    rw [segreGenOver_def, segreGenOver_def]
    apply val_injective
    rw [val_mul, awayMap_mk, awayMap_mk, Away.val_mk, Away.val_mk, val_one, Localization.mk_mul,
      ← Localization.mk_one, Localization.mk_eq_mk_iff]
    refine Localization.r_of_eq ?_
    simp only [OneMemClass.coe_one, Submonoid.coe_mul, pow_one, mul_one, one_mul]
    calc
      (SegreSubalgebra.gen (R := R) i j' * SegreSubalgebra.gen i' j') *
          (SegreSubalgebra.gen i' j * SegreSubalgebra.gen i j)
        = (SegreSubalgebra.gen i j' * SegreSubalgebra.gen i' j) *
            (SegreSubalgebra.gen i j * SegreSubalgebra.gen i' j') := by ring
      _ = (SegreSubalgebra.gen i j * SegreSubalgebra.gen i' j') *
            (SegreSubalgebra.gen i j * SegreSubalgebra.gen i' j') := by
          rw [segreGen_mul_swap i i' j' j]
  let u : Bˣ := ⟨c_neg, c_pos, mul_comm c_pos c_neg ▸ hunit_mul, hunit_mul⟩
  have hψ_rel : ∀ b : τ, ψ₂ (X b) = (u : B) * ψ₁ (X b) := by
    intro b
    dsimp only [ψ₁, ψ₂, u, c_neg, m₁, m₂]
    rw [RingHom.comp_apply, RingHom.comp_apply, eval₂Hom_X', eval₂Hom_X',
      segreGenOver_def, segreGenOver_def, segreGenOver_def]
    apply val_injective
    rw [val_mul, awayMap_mk, awayMap_mk, awayMap_mk, Away.val_mk, Away.val_mk, Away.val_mk,
      Localization.mk_mul, Localization.mk_eq_mk_iff]
    refine Localization.r_of_eq ?_
    simp only [Submonoid.coe_mul, pow_one]
    calc
      (SegreSubalgebra.gen (R := R) i j * SegreSubalgebra.gen i' j') *
          (SegreSubalgebra.gen i j * SegreSubalgebra.gen i' j') *
          (SegreSubalgebra.gen i' b * SegreSubalgebra.gen i j)
        = (SegreSubalgebra.gen i' j' * SegreSubalgebra.gen i j) *
            (SegreSubalgebra.gen i j * (SegreSubalgebra.gen i' b * SegreSubalgebra.gen i j) *
              SegreSubalgebra.gen i' j') := by ring
      _ = (SegreSubalgebra.gen i' j' * SegreSubalgebra.gen i j) *
            (SegreSubalgebra.gen i j * (SegreSubalgebra.gen i' j * SegreSubalgebra.gen i b) *
              SegreSubalgebra.gen i' j') := by
          rw [segreGen_mul_swap i' i b j]
      _ = (SegreSubalgebra.gen i j * SegreSubalgebra.gen i' j') *
            (SegreSubalgebra.gen i' j * SegreSubalgebra.gen i j *
              (SegreSubalgebra.gen i b * SegreSubalgebra.gen i' j')) := by ring
  have hψ_C : ∀ r : R, ψ₁ (C r) = ψ₂ (C r) := by
    intro r
    dsimp only [ψ₁, ψ₂, m₁, m₂]
    simp only [RingHom.comp_apply, eval₂Hom_C]
    exact (awayMap_fromZeroRingHom segreGrading(R, σ, τ) hp'_mem rfl _).trans
      (awayMap_fromZeroRingHom segreGrading(R, σ, τ) hp_mem (mul_comm _ _) _).symm
  have hψ_hom : ∀ (n : ℕ), ∀ Q ∈ homogeneousSubmodule τ R n, ψ₂ Q = (u : B) ^ n * ψ₁ Q :=
    fun _ _ hQ ↦ ringHom_apply_const_mul_homogeneous ψ₁ ψ₂ (u : B) hψ_C hψ_rel hQ
  have hu₁' : IsUnit (ψ₁ (X j')) := by
    have h : (↑u⁻¹ : B) * ψ₂ (X j') = ψ₁ (X j') := by rw [hψ_rel j', Units.inv_mul_cancel_left]
    exact h ▸ u⁻¹.isUnit.mul hu₂
  have heq_lift : Away.lift (homogeneousSubmodule τ R) ψ₂ hu₂ =
      Away.lift (homogeneousSubmodule τ R) ψ₁ hu₁' :=
    Away.lift_eq_of_forall_mem ψ₁ ψ₂ u hψ_hom (mvX_mem_homogeneousSubmodule_one R j') hu₂ hu₁'
  rw [heq_lift]
  exact Proj.SpecMap_awayLift_awayι_eq ψ₁
    (mvX_mem_homogeneousSubmodule_one R j) one_pos
    (mvX_mem_homogeneousSubmodule_one R j') one_pos hu₁ hu₁'

/-- First projection `Proj (S_{R, σ, τ}) ⟶ Proj R[X_a]` glued from the Segre chart inclusions. -/
noncomputable def segreProjFst :
    Proj segreGrading(R, σ, τ) ⟶ Proj (homogeneousSubmodule σ R) :=
  (segreAffineOpenCover R σ τ).openCover.glueMorphisms
    (segreChartToFst R σ τ) (segreChartToFst_glue R σ τ)

/-- Second projection `Proj (S_{R, σ, τ}) ⟶ Proj R[Y_b]` glued from the Segre chart inclusions. -/
noncomputable def segreProjSnd :
    Proj segreGrading(R, σ, τ) ⟶ Proj (homogeneousSubmodule τ R) :=
  (segreAffineOpenCover R σ τ).openCover.glueMorphisms
    (segreChartToSnd R σ τ) (segreChartToSnd_glue R σ τ)

/-- On each Segre chart `D₊(gen i j)`, `segreProjFst` restricts to `Spec` of left tensor inclusion
followed by `segreAwayAlgEquiv`. -/
@[reassoc (attr := simp)]
theorem awayι_segreProjFst (i : σ) (j : τ) :
    Proj.awayι segreGrading(R, σ, τ) (SegreSubalgebra.gen i j)
        (segreGen_mem_grading_one i j) one_pos ≫
      segreProjFst R σ τ =
    Spec.map (CommRingCat.ofHom
        ((segreAwayAlgEquiv R σ τ i j).toRingHom.comp Algebra.TensorProduct.includeLeftRingHom)) ≫
      Proj.awayι (homogeneousSubmodule σ R) (X i) (mvX_mem_homogeneousSubmodule_one R i) one_pos :=
  (segreAffineOpenCover R σ τ).openCover.ι_glueMorphisms
    (segreChartToFst R σ τ) (segreChartToFst_glue R σ τ) (i, j)

/-- On each Segre chart `D₊(gen i j)`, `segreProjSnd` restricts to `Spec` of right tensor inclusion
followed by `segreAwayAlgEquiv`. -/
@[reassoc (attr := simp)]
theorem awayι_segreProjSnd (i : σ) (j : τ) :
    Proj.awayι segreGrading(R, σ, τ) (SegreSubalgebra.gen i j)
        (segreGen_mem_grading_one i j) one_pos ≫
      segreProjSnd R σ τ =
    Spec.map (CommRingCat.ofHom
        ((segreAwayAlgEquiv R σ τ i j).toRingHom.comp
          Algebra.TensorProduct.includeRight.toRingHom)) ≫
      Proj.awayι (homogeneousSubmodule τ R) (X j) (mvX_mem_homogeneousSubmodule_one R j) one_pos :=
  (segreAffineOpenCover R σ τ).openCover.ι_glueMorphisms
    (segreChartToSnd R σ τ) (segreChartToSnd_glue R σ τ) (i, j)

/-- `segreProjFst` commutes with the coefficient structure morphisms to `Spec R`. -/
@[reassoc (attr := simp)]
theorem segreProjFst_toSpecCoeff :
    segreProjFst R σ τ ≫ Proj.toSpecCoeff (homogeneousSubmodule σ R) =
      Proj.toSpecCoeff segreGrading(R, σ, τ) := by
  refine (segreAffineOpenCover R σ τ).openCover.hom_ext _ _ fun p ↦ ?_
  let i := p.1; let j := p.2
  change Proj.awayι segreGrading(R, σ, τ) (SegreSubalgebra.gen i j)
      (segreGen_mem_grading_one i j) one_pos ≫
      (segreProjFst R σ τ ≫ Proj.toSpecCoeff (homogeneousSubmodule σ R)) =
    Proj.awayι segreGrading(R, σ, τ) (SegreSubalgebra.gen i j)
      (segreGen_mem_grading_one i j) one_pos ≫
      Proj.toSpecCoeff segreGrading(R, σ, τ)
  rw [Proj.toSpecCoeff_def, Proj.toSpecCoeff_def, ← Category.assoc, awayι_segreProjFst,
    Category.assoc, Proj.awayι_toSpecZero_assoc, Proj.awayι_toSpecZero_assoc,
    ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  refine RingHom.ext fun r ↦ ?_
  change segreAwayAlgEquiv R σ τ i j
      ((fromZeroRingHom (homogeneousSubmodule σ R) _
        (algebraMap R (homogeneousSubmodule σ R 0) r)) ⊗ₜ[R] 1) =
    fromZeroRingHom segreGrading(R, σ, τ) _ (algebraMap R (segreGrading(R, σ, τ) 0) r)
  have h0 : fromZeroRingHom (homogeneousSubmodule σ R) (Submonoid.powers (X i))
      (algebraMap R (homogeneousSubmodule σ R 0) r) =
      algebraMap R (Away (homogeneousSubmodule σ R) (X i)) r := rfl
  rw [h0, ← Algebra.TensorProduct.algebraMap_apply]
  exact segreAwayAlgEquiv_algebraMap R σ τ i j r

/-- `segreProjSnd` commutes with the coefficient structure morphisms to `Spec R`. -/
@[reassoc (attr := simp)]
theorem segreProjSnd_toSpecCoeff :
    segreProjSnd R σ τ ≫ Proj.toSpecCoeff (homogeneousSubmodule τ R) =
      Proj.toSpecCoeff segreGrading(R, σ, τ) := by
  refine (segreAffineOpenCover R σ τ).openCover.hom_ext _ _ fun p ↦ ?_
  let i := p.1; let j := p.2
  change Proj.awayι segreGrading(R, σ, τ) (SegreSubalgebra.gen i j)
      (segreGen_mem_grading_one i j) one_pos ≫
      (segreProjSnd R σ τ ≫ Proj.toSpecCoeff (homogeneousSubmodule τ R)) =
    Proj.awayι segreGrading(R, σ, τ) (SegreSubalgebra.gen i j)
      (segreGen_mem_grading_one i j) one_pos ≫
      Proj.toSpecCoeff segreGrading(R, σ, τ)
  rw [Proj.toSpecCoeff_def, Proj.toSpecCoeff_def, ← Category.assoc, awayι_segreProjSnd,
    Category.assoc, Proj.awayι_toSpecZero_assoc, Proj.awayι_toSpecZero_assoc,
    ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  refine RingHom.ext fun r ↦ ?_
  have h1 : (Algebra.TensorProduct.includeRight.toRingHom
      (fromZeroRingHom (homogeneousSubmodule τ R) (Submonoid.powers (X j))
        (algebraMap R (homogeneousSubmodule τ R 0) r)) :
      Away (homogeneousSubmodule σ R) (X i) ⊗[R] Away (homogeneousSubmodule τ R) (X j)) =
      algebraMap R _ r := by
    change (1 : Away (homogeneousSubmodule σ R) (X i)) ⊗ₜ[R]
        algebraMap R (Away (homogeneousSubmodule τ R) (X j)) r = _
    rw [← Algebra.TensorProduct.tmul_one_eq_one_tmul, ← Algebra.TensorProduct.algebraMap_apply]
  change segreAwayAlgEquiv R σ τ i j
      (Algebra.TensorProduct.includeRight.toRingHom
        (fromZeroRingHom (homogeneousSubmodule τ R) (Submonoid.powers (X j))
          (algebraMap R (homogeneousSubmodule τ R 0) r))) =
    ((fromZeroRingHom segreGrading(R, σ, τ) _).comp
      (algebraMap R (segreGrading(R, σ, τ) 0))) r
  rw [h1]
  exact segreAwayAlgEquiv_algebraMap R σ τ i j r

/-- Universal comparison morphism from `Proj (S_{R, σ, τ})` into the fiber product
`ℙ(σ; R) ×_{Spec R} ℙ(τ; R)` over `Spec R`. -/
noncomputable def segreProjToPullback :
    Proj segreGrading(R, σ, τ) ⟶
      pullback (Proj.toSpecCoeff (homogeneousSubmodule σ R))
        (Proj.toSpecCoeff (homogeneousSubmodule τ R)) :=
  pullback.lift (segreProjFst R σ τ) (segreProjSnd R σ τ)
    ((segreProjFst_toSpecCoeff R σ τ).trans (segreProjSnd_toSpecCoeff R σ τ).symm)

/-- First projection of `segreProjToPullback` is `segreProjFst`. -/
@[reassoc (attr := simp)]
theorem segreProjToPullback_fst :
    segreProjToPullback R σ τ ≫ pullback.fst _ _ = segreProjFst R σ τ :=
  pullback.lift_fst _ _ _

/-- Second projection of `segreProjToPullback` is `segreProjSnd`. -/
@[reassoc (attr := simp)]
theorem segreProjToPullback_snd :
    segreProjToPullback R σ τ ≫ pullback.snd _ _ = segreProjSnd R σ τ :=
  pullback.lift_snd _ _ _

private lemma segreProjFst_preimage_basicOpen (i : σ) :
    segreProjFst R σ τ ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule σ R) (X i) =
      ⨆ j : τ, Proj.basicOpen segreGrading(R, σ, τ) (SegreSubalgebra.gen i j) := by
  ext x
  have hcov : x ∈ (⊤ : (Proj segreGrading(R, σ, τ)).Opens) := trivial
  rw [← iSup_basicOpen_segreGen R σ τ, TopologicalSpace.Opens.mem_iSup] at hcov
  obtain ⟨⟨i₀, j₀⟩, hx₀⟩ := hcov
  have hmem_range : x ∈ (Proj.awayι segreGrading(R, σ, τ) (SegreSubalgebra.gen i₀ j₀)
      (segreGen_mem_grading_one i₀ j₀) one_pos).opensRange := by
    rwa [Proj.opensRange_awayι]
  obtain ⟨y, rfl⟩ := hmem_range
  let ι₀ := Proj.awayι segreGrading(R, σ, τ) (SegreSubalgebra.gen i₀ j₀)
    (segreGen_mem_grading_one i₀ j₀) one_pos
  have hlhs : ι₀ y ∈ segreProjFst R σ τ ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule σ R) (X i) ↔
      ι₀ y ∈ Proj.basicOpen segreGrading(R, σ, τ) (SegreSubalgebra.gen i j₀) := by
    have hcomp := Scheme.Hom.comp_preimage ι₀ (segreProjFst R σ τ)
      (Proj.basicOpen (homogeneousSubmodule σ R) (X i))
    have h1 : ι₀ y ∈ segreProjFst R σ τ ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule σ R) (X i) ↔
        y ∈ (ι₀ ≫ segreProjFst R σ τ) ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule σ R) (X i) := by
      rw [hcomp]; rfl
    have himg : ((segreAwayAlgEquiv R σ τ i₀ j₀).toRingHom.comp
        Algebra.TensorProduct.includeLeftRingHom)
        (Away.isLocalizationElem (mvX_mem_homogeneousSubmodule_one R i₀)
          (mvX_mem_homogeneousSubmodule_one R i)) =
        Away.isLocalizationElem (segreGen_mem_grading_one i₀ j₀)
          (segreGen_mem_grading_one i j₀) := by
      change segreAwayAlgEquiv R σ τ i₀ j₀
          (Away.isLocalizationElem (mvX_mem_homogeneousSubmodule_one R i₀)
            (mvX_mem_homogeneousSubmodule_one R i) ⊗ₜ[R] 1) = _
      have hpow1 : (Away.isLocalizationElem (mvX_mem_homogeneousSubmodule_one R i₀)
          (mvX_mem_homogeneousSubmodule_one R i) : Away (homogeneousSubmodule σ R) (X i₀)) =
          Away.mk (homogeneousSubmodule σ R) (mvX_mem_homogeneousSubmodule_one R i₀) 1 (X i)
            (by simpa using mvX_mem_homogeneousSubmodule_one R i) := by
        apply val_injective
        simp [Away.isLocalizationElem, Away.val_mk]
      have hpow2 : (Away.isLocalizationElem (segreGen_mem_grading_one (R := R) i₀ j₀)
          (segreGen_mem_grading_one i j₀) :
          Away segreGrading(R, σ, τ) (SegreSubalgebra.gen i₀ j₀)) =
          Away.mk segreGrading(R, σ, τ) (segreGen_mem_grading_one i₀ j₀) 1
            (SegreSubalgebra.gen i j₀) (by simpa using segreGen_mem_grading_one i j₀) := by
        apply val_injective
        simp [Away.isLocalizationElem, Away.val_mk]
      rw [hpow1, hpow2, segreAwayAlgEquiv_X_tmul_one]
    have hopen :
        (ι₀ ≫ segreProjFst R σ τ) ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule σ R) (X i) =
          ι₀ ⁻¹ᵁ Proj.basicOpen segreGrading(R, σ, τ) (SegreSubalgebra.gen i j₀) := by
      rw [awayι_segreProjFst, Scheme.Hom.comp_preimage,
        Proj.awayι_preimage_basicOpen _ (mvX_mem_homogeneousSubmodule_one R i₀) one_pos
          (mvX_mem_homogeneousSubmodule_one R i) one_pos,
        SpecMap_preimage_basicOpen,
        Proj.awayι_preimage_basicOpen segreGrading(R, σ, τ)
          (segreGen_mem_grading_one i₀ j₀) one_pos (segreGen_mem_grading_one i j₀) one_pos]
      exact congrArg PrimeSpectrum.basicOpen himg
    rw [h1, hopen]
    rfl
  simp only [SetLike.mem_coe] at hlhs ⊢
  rw [hlhs, TopologicalSpace.Opens.mem_iSup]
  refine ⟨fun h ↦ ⟨j₀, h⟩, fun ⟨j, hj⟩ ↦ ?_⟩
  have hx₀' : ι₀ y ∈ Proj.basicOpen segreGrading(R, σ, τ) (SegreSubalgebra.gen i₀ j₀) := hx₀
  have hmul : ι₀ y ∈ Proj.basicOpen segreGrading(R, σ, τ)
      (SegreSubalgebra.gen i j * SegreSubalgebra.gen i₀ j₀) := by
    rw [Proj.basicOpen_mul]
    exact ⟨hj, hx₀'⟩
  rw [segreGen_mul_swap i i₀ j j₀, Proj.basicOpen_mul] at hmul
  exact hmul.1

private lemma segreProjSnd_preimage_basicOpen (j : τ) :
    segreProjSnd R σ τ ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule τ R) (X j) =
      ⨆ i : σ, Proj.basicOpen segreGrading(R, σ, τ) (SegreSubalgebra.gen i j) := by
  ext x
  have hcov : x ∈ (⊤ : (Proj segreGrading(R, σ, τ)).Opens) := trivial
  rw [← iSup_basicOpen_segreGen R σ τ, TopologicalSpace.Opens.mem_iSup] at hcov
  obtain ⟨⟨i₀, j₀⟩, hx₀⟩ := hcov
  have hmem_range : x ∈ (Proj.awayι segreGrading(R, σ, τ) (SegreSubalgebra.gen i₀ j₀)
      (segreGen_mem_grading_one i₀ j₀) one_pos).opensRange := by
    rwa [Proj.opensRange_awayι]
  obtain ⟨y, rfl⟩ := hmem_range
  let ι₀ := Proj.awayι segreGrading(R, σ, τ) (SegreSubalgebra.gen i₀ j₀)
    (segreGen_mem_grading_one i₀ j₀) one_pos
  have hlhs : ι₀ y ∈ segreProjSnd R σ τ ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule τ R) (X j) ↔
      ι₀ y ∈ Proj.basicOpen segreGrading(R, σ, τ) (SegreSubalgebra.gen i₀ j) := by
    have hcomp := Scheme.Hom.comp_preimage ι₀ (segreProjSnd R σ τ)
      (Proj.basicOpen (homogeneousSubmodule τ R) (X j))
    have h1 : ι₀ y ∈ segreProjSnd R σ τ ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule τ R) (X j) ↔
        y ∈ (ι₀ ≫ segreProjSnd R σ τ) ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule τ R) (X j) := by
      rw [hcomp]; rfl
    have himg : ((segreAwayAlgEquiv R σ τ i₀ j₀).toRingHom.comp
        Algebra.TensorProduct.includeRight.toRingHom)
        (Away.isLocalizationElem (mvX_mem_homogeneousSubmodule_one R j₀)
          (mvX_mem_homogeneousSubmodule_one R j)) =
        Away.isLocalizationElem (segreGen_mem_grading_one i₀ j₀)
          (segreGen_mem_grading_one i₀ j) := by
      change segreAwayAlgEquiv R σ τ i₀ j₀
          (1 ⊗ₜ[R] Away.isLocalizationElem (mvX_mem_homogeneousSubmodule_one R j₀)
            (mvX_mem_homogeneousSubmodule_one R j)) = _
      have hpow1 : (Away.isLocalizationElem (mvX_mem_homogeneousSubmodule_one R j₀)
          (mvX_mem_homogeneousSubmodule_one R j) : Away (homogeneousSubmodule τ R) (X j₀)) =
          Away.mk (homogeneousSubmodule τ R) (mvX_mem_homogeneousSubmodule_one R j₀) 1 (X j)
            (by simpa using mvX_mem_homogeneousSubmodule_one R j) := by
        apply val_injective
        simp [Away.isLocalizationElem, Away.val_mk]
      have hpow2 : (Away.isLocalizationElem (segreGen_mem_grading_one (R := R) i₀ j₀)
          (segreGen_mem_grading_one i₀ j) :
          Away segreGrading(R, σ, τ) (SegreSubalgebra.gen i₀ j₀)) =
          Away.mk segreGrading(R, σ, τ) (segreGen_mem_grading_one i₀ j₀) 1
            (SegreSubalgebra.gen i₀ j) (by simpa using segreGen_mem_grading_one i₀ j) := by
        apply val_injective
        simp [Away.isLocalizationElem, Away.val_mk]
      rw [hpow1, hpow2, segreAwayAlgEquiv_one_tmul_X]
    have hopen :
        (ι₀ ≫ segreProjSnd R σ τ) ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule τ R) (X j) =
          ι₀ ⁻¹ᵁ Proj.basicOpen segreGrading(R, σ, τ) (SegreSubalgebra.gen i₀ j) := by
      rw [awayι_segreProjSnd, Scheme.Hom.comp_preimage,
        Proj.awayι_preimage_basicOpen _ (mvX_mem_homogeneousSubmodule_one R j₀) one_pos
          (mvX_mem_homogeneousSubmodule_one R j) one_pos,
        SpecMap_preimage_basicOpen,
        Proj.awayι_preimage_basicOpen segreGrading(R, σ, τ)
          (segreGen_mem_grading_one i₀ j₀) one_pos (segreGen_mem_grading_one i₀ j) one_pos]
      exact congrArg PrimeSpectrum.basicOpen himg
    rw [h1, hopen]
    rfl
  simp only [SetLike.mem_coe] at hlhs ⊢
  rw [hlhs, TopologicalSpace.Opens.mem_iSup]
  refine ⟨fun h ↦ ⟨i₀, h⟩, fun ⟨i, hi⟩ ↦ ?_⟩
  have hx₀' : ι₀ y ∈ Proj.basicOpen segreGrading(R, σ, τ) (SegreSubalgebra.gen i₀ j₀) := hx₀
  have hmul : ι₀ y ∈ Proj.basicOpen segreGrading(R, σ, τ)
      (SegreSubalgebra.gen i j * SegreSubalgebra.gen i₀ j₀) := by
    rw [Proj.basicOpen_mul]
    exact ⟨hi, hx₀'⟩
  rw [segreGen_mul_swap i i₀ j j₀, Proj.basicOpen_mul] at hmul
  exact hmul.2

/-- Preimage of the product chart `p₁⁻¹(D₊(X i)) ⊓ p₂⁻¹(D₊(Y j))` under `segreProjToPullback`
is the Segre chart `D₊(gen i j)`. -/
theorem segreProjToPullback_preimage_inf_basicOpen (i : σ) (j : τ) :
    segreProjToPullback R σ τ ⁻¹ᵁ
      (pullback.fst (Proj.toSpecCoeff (homogeneousSubmodule σ R))
          (Proj.toSpecCoeff (homogeneousSubmodule τ R)) ⁻¹ᵁ
            Proj.basicOpen (homogeneousSubmodule σ R) (X i) ⊓
        pullback.snd (Proj.toSpecCoeff (homogeneousSubmodule σ R))
          (Proj.toSpecCoeff (homogeneousSubmodule τ R)) ⁻¹ᵁ
            Proj.basicOpen (homogeneousSubmodule τ R) (X j)) =
      Proj.basicOpen segreGrading(R, σ, τ) (SegreSubalgebra.gen i j) := by
  have hinf : segreProjToPullback R σ τ ⁻¹ᵁ
      (pullback.fst (Proj.toSpecCoeff (homogeneousSubmodule σ R))
          (Proj.toSpecCoeff (homogeneousSubmodule τ R)) ⁻¹ᵁ
            Proj.basicOpen (homogeneousSubmodule σ R) (X i) ⊓
        pullback.snd (Proj.toSpecCoeff (homogeneousSubmodule σ R))
          (Proj.toSpecCoeff (homogeneousSubmodule τ R)) ⁻¹ᵁ
            Proj.basicOpen (homogeneousSubmodule τ R) (X j)) =
      (segreProjToPullback R σ τ ≫ pullback.fst _ _) ⁻¹ᵁ
          Proj.basicOpen (homogeneousSubmodule σ R) (X i) ⊓
        (segreProjToPullback R σ τ ≫ pullback.snd _ _) ⁻¹ᵁ
          Proj.basicOpen (homogeneousSubmodule τ R) (X j) := by
    ext x
    rfl
  rw [hinf, segreProjToPullback_fst, segreProjToPullback_snd, segreProjFst_preimage_basicOpen,
    segreProjSnd_preimage_basicOpen]
  ext x
  simp only [TopologicalSpace.Opens.coe_inf, Set.mem_inter_iff, SetLike.mem_coe,
    TopologicalSpace.Opens.mem_iSup]
  refine ⟨fun ⟨⟨j', hj'⟩, ⟨i', hi'⟩⟩ ↦ ?_, fun h ↦ ⟨⟨j, h⟩, ⟨i, h⟩⟩⟩
  have hmul : x ∈ Proj.basicOpen segreGrading(R, σ, τ)
      (SegreSubalgebra.gen i j' * SegreSubalgebra.gen i' j) := by
    rw [Proj.basicOpen_mul]
    exact ⟨hj', hi'⟩
  rw [segreGen_mul_swap i i' j' j, Proj.basicOpen_mul] at hmul
  exact hmul.1

private lemma opensRange_pullback_map_awayι (i : σ) (j : τ) :
    (pullback.map
      (Proj.awayι (homogeneousSubmodule σ R) (X i) (mvX_mem_homogeneousSubmodule_one R i) one_pos ≫
        Proj.toSpecCoeff (homogeneousSubmodule σ R))
      (Proj.awayι (homogeneousSubmodule τ R) (X j) (mvX_mem_homogeneousSubmodule_one R j) one_pos ≫
        Proj.toSpecCoeff (homogeneousSubmodule τ R))
      (Proj.toSpecCoeff (homogeneousSubmodule σ R))
      (Proj.toSpecCoeff (homogeneousSubmodule τ R))
      (Proj.awayι (homogeneousSubmodule σ R) (X i) (mvX_mem_homogeneousSubmodule_one R i) one_pos)
      (Proj.awayι (homogeneousSubmodule τ R) (X j) (mvX_mem_homogeneousSubmodule_one R j) one_pos)
      (𝟙 (Spec (.of R))) (Category.comp_id _) (Category.comp_id _)).opensRange =
    (pullback.fst (Proj.toSpecCoeff (homogeneousSubmodule σ R))
        (Proj.toSpecCoeff (homogeneousSubmodule τ R)) ⁻¹ᵁ
          Proj.basicOpen (homogeneousSubmodule σ R) (X i) ⊓
      pullback.snd (Proj.toSpecCoeff (homogeneousSubmodule σ R))
        (Proj.toSpecCoeff (homogeneousSubmodule τ R)) ⁻¹ᵁ
          Proj.basicOpen (homogeneousSubmodule τ R) (X j)) := by
  let ι₁ := Proj.awayι (homogeneousSubmodule σ R) (X i)
    (mvX_mem_homogeneousSubmodule_one R i) one_pos
  let ι₂ := Proj.awayι (homogeneousSubmodule τ R) (X j)
    (mvX_mem_homogeneousSubmodule_one R j) one_pos
  let π₁ := Proj.toSpecCoeff (homogeneousSubmodule σ R)
  let π₂ := Proj.toSpecCoeff (homogeneousSubmodule τ R)
  have hsurj : Function.Surjective
      (pullbackFstFstIso (ι₁ ≫ π₁) (ι₂ ≫ π₂) π₁ π₂ ι₁ ι₂ (𝟙 _)
        (Category.comp_id _) (Category.comp_id _)).inv :=
    (pullbackFstFstIso (ι₁ ≫ π₁) (ι₂ ≫ π₂) π₁ π₂ ι₁ ι₂ (𝟙 _)
      (Category.comp_id _) (Category.comp_id _)).inv.homeomorph.surjective
  ext z
  rw [Scheme.Hom.coe_opensRange, pullback_map_eq_pullbackFstFstIso_inv,
    Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
    Set.range_eq_univ.mpr hsurj, Set.image_univ, ← pullback.condition,
    IsOpenImmersion.range_pullback_to_base_of_left,
    IsOpenImmersion.range_pullbackFst, IsOpenImmersion.range_pullbackFst,
    Proj.opensRange_awayι, Proj.opensRange_awayι]
  rfl

private lemma iSup_inf_preimage_basicOpen_pullback :
    (⨆ p : σ × τ,
      (pullback.fst (Proj.toSpecCoeff (homogeneousSubmodule σ R))
          (Proj.toSpecCoeff (homogeneousSubmodule τ R)) ⁻¹ᵁ
            Proj.basicOpen (homogeneousSubmodule σ R) (X p.1) ⊓
        pullback.snd (Proj.toSpecCoeff (homogeneousSubmodule σ R))
          (Proj.toSpecCoeff (homogeneousSubmodule τ R)) ⁻¹ᵁ
            Proj.basicOpen (homogeneousSubmodule τ R) (X p.2))) = ⊤ := by
  refine eq_top_iff.mpr fun z _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ?_
  have hz1 : pullback.fst (Proj.toSpecCoeff (homogeneousSubmodule σ R))
      (Proj.toSpecCoeff (homogeneousSubmodule τ R)) z ∈
      (⊤ : (Proj (homogeneousSubmodule σ R)).Opens) := trivial
  rw [← iSup_basicOpen_mvPolynomial_X R σ, TopologicalSpace.Opens.mem_iSup] at hz1
  obtain ⟨i, hi⟩ := hz1
  have hz2 : pullback.snd (Proj.toSpecCoeff (homogeneousSubmodule σ R))
      (Proj.toSpecCoeff (homogeneousSubmodule τ R)) z ∈
      (⊤ : (Proj (homogeneousSubmodule τ R)).Opens) := trivial
  rw [← iSup_basicOpen_mvPolynomial_X R τ, TopologicalSpace.Opens.mem_iSup] at hz2
  obtain ⟨j, hj⟩ := hz2
  exact ⟨(i, j), hi, hj⟩

private noncomputable abbrev segrePullbackOpen (i : σ) (j : τ) :
    (pullback (Proj.toSpecCoeff (homogeneousSubmodule σ R))
      (Proj.toSpecCoeff (homogeneousSubmodule τ R))).Opens :=
  pullback.fst (Proj.toSpecCoeff (homogeneousSubmodule σ R))
      (Proj.toSpecCoeff (homogeneousSubmodule τ R)) ⁻¹ᵁ
        Proj.basicOpen (homogeneousSubmodule σ R) (X i) ⊓
    pullback.snd (Proj.toSpecCoeff (homogeneousSubmodule σ R))
      (Proj.toSpecCoeff (homogeneousSubmodule τ R)) ⁻¹ᵁ
        Proj.basicOpen (homogeneousSubmodule τ R) (X j)

private noncomputable def segrePullbackChartMap (i : σ) (j : τ) :
    pullback
      (Proj.awayι (homogeneousSubmodule σ R) (X i) (mvX_mem_homogeneousSubmodule_one R i) one_pos ≫
        Proj.toSpecCoeff (homogeneousSubmodule σ R))
      (Proj.awayι (homogeneousSubmodule τ R) (X j) (mvX_mem_homogeneousSubmodule_one R j) one_pos ≫
        Proj.toSpecCoeff (homogeneousSubmodule τ R)) ⟶
    pullback (Proj.toSpecCoeff (homogeneousSubmodule σ R))
      (Proj.toSpecCoeff (homogeneousSubmodule τ R)) :=
  pullback.map
    (Proj.awayι (homogeneousSubmodule σ R) (X i) (mvX_mem_homogeneousSubmodule_one R i) one_pos ≫
      Proj.toSpecCoeff (homogeneousSubmodule σ R))
    (Proj.awayι (homogeneousSubmodule τ R) (X j) (mvX_mem_homogeneousSubmodule_one R j) one_pos ≫
      Proj.toSpecCoeff (homogeneousSubmodule τ R))
    (Proj.toSpecCoeff (homogeneousSubmodule σ R))
    (Proj.toSpecCoeff (homogeneousSubmodule τ R))
    (Proj.awayι (homogeneousSubmodule σ R) (X i) (mvX_mem_homogeneousSubmodule_one R i) one_pos)
    (Proj.awayι (homogeneousSubmodule τ R) (X j) (mvX_mem_homogeneousSubmodule_one R j) one_pos)
    (𝟙 (Spec (.of R))) (Category.comp_id _) (Category.comp_id _)

private instance isOpenImmersion_segrePullbackChartMap (i : σ) (j : τ) :
    IsOpenImmersion (segrePullbackChartMap R σ τ i j) := by
  dsimp only [segrePullbackChartMap]
  infer_instance

private lemma range_segrePullbackChartMap_eq_range_ι (i : σ) (j : τ) :
    Set.range (segrePullbackChartMap R σ τ i j) =
      Set.range (segrePullbackOpen R σ τ i j).ι := by
  rw [← Scheme.Hom.coe_opensRange, ← Scheme.Hom.coe_opensRange]
  exact congrArg SetLike.coe
    ((opensRange_pullback_map_awayι R σ τ i j).trans
      (Scheme.Opens.opensRange_ι (segrePullbackOpen R σ τ i j)).symm)

private noncomputable def segreChartSpecToPullback (i : σ) (j : τ) :
    Spec (.of (Away segreGrading(R, σ, τ) (SegreSubalgebra.gen i j))) ⟶
      pullback
        (Proj.awayι (homogeneousSubmodule σ R) (X i)
          (mvX_mem_homogeneousSubmodule_one R i) one_pos ≫
          Proj.toSpecCoeff (homogeneousSubmodule σ R))
        (Proj.awayι (homogeneousSubmodule τ R) (X j)
          (mvX_mem_homogeneousSubmodule_one R j) one_pos ≫
          Proj.toSpecCoeff (homogeneousSubmodule τ R)) :=
  Spec.map (CommRingCat.ofHom (segreAwayAlgEquiv R σ τ i j).toRingHom) ≫
    (pullbackSpecIso R (Away (homogeneousSubmodule σ R) (X i))
      (Away (homogeneousSubmodule τ R) (X j))).inv ≫
    (pullback.congrHom
      (Proj.awayι_toSpecCoeff (homogeneousSubmodule σ R)
        (mvX_mem_homogeneousSubmodule_one R i) one_pos)
      (Proj.awayι_toSpecCoeff (homogeneousSubmodule τ R)
        (mvX_mem_homogeneousSubmodule_one R j) one_pos)).inv

private instance isIso_segreChartSpecToPullback (i : σ) (j : τ) :
    IsIso (segreChartSpecToPullback R σ τ i j) := by
  have he_iso : IsIso
      (Spec.map (CommRingCat.ofHom (segreAwayAlgEquiv R σ τ i j).toRingHom)) :=
    ⟨Spec.map (CommRingCat.ofHom (segreAwayAlgEquiv R σ τ i j).symm.toRingHom), by
      rw [← Spec.map_comp]
      have hid : CommRingCat.ofHom (segreAwayAlgEquiv R σ τ i j).symm.toRingHom ≫
          CommRingCat.ofHom (segreAwayAlgEquiv R σ τ i j).toRingHom = 𝟙 _ :=
        CommRingCat.hom_ext (RingHom.ext (segreAwayAlgEquiv R σ τ i j).apply_symm_apply)
      rw [hid, Spec.map_id], by
      rw [← Spec.map_comp]
      have hid : CommRingCat.ofHom (segreAwayAlgEquiv R σ τ i j).toRingHom ≫
          CommRingCat.ofHom (segreAwayAlgEquiv R σ τ i j).symm.toRingHom = 𝟙 _ :=
        CommRingCat.hom_ext (RingHom.ext (segreAwayAlgEquiv R σ τ i j).symm_apply_apply)
      rw [hid, Spec.map_id]⟩
  dsimp only [segreChartSpecToPullback]
  infer_instance

private lemma segreChartSpecToPullback_fst (i : σ) (j : τ) :
    segreChartSpecToPullback R σ τ i j ≫
        pullback.fst
          (Proj.awayι (homogeneousSubmodule σ R) (X i)
            (mvX_mem_homogeneousSubmodule_one R i) one_pos ≫
            Proj.toSpecCoeff (homogeneousSubmodule σ R))
          (Proj.awayι (homogeneousSubmodule τ R) (X j)
            (mvX_mem_homogeneousSubmodule_one R j) one_pos ≫
            Proj.toSpecCoeff (homogeneousSubmodule τ R)) =
      Spec.map (CommRingCat.ofHom
        ((segreAwayAlgEquiv R σ τ i j).toRingHom.comp
          Algebra.TensorProduct.includeLeftRingHom)) := by
  let A₁ := Away (homogeneousSubmodule σ R) (X i)
  let A₂ := Away (homogeneousSubmodule τ R) (X j)
  have hc_fst :
      (pullback.congrHom
        (Proj.awayι_toSpecCoeff (homogeneousSubmodule σ R)
          (mvX_mem_homogeneousSubmodule_one R i) one_pos)
        (Proj.awayι_toSpecCoeff (homogeneousSubmodule τ R)
          (mvX_mem_homogeneousSubmodule_one R j) one_pos)).inv ≫
        pullback.fst _ _ =
      pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap R A₁)))
        (Spec.map (CommRingCat.ofHom (algebraMap R A₂))) := by
    rw [pullback.congrHom_inv, pullback.lift_fst, Category.comp_id]
  dsimp only [segreChartSpecToPullback]
  rw [Category.assoc, Category.assoc, hc_fst, pullbackSpecIso_inv_fst R A₁ A₂, ← Spec.map_comp]
  rfl

private lemma segreChartSpecToPullback_snd (i : σ) (j : τ) :
    segreChartSpecToPullback R σ τ i j ≫
        pullback.snd
          (Proj.awayι (homogeneousSubmodule σ R) (X i)
            (mvX_mem_homogeneousSubmodule_one R i) one_pos ≫
            Proj.toSpecCoeff (homogeneousSubmodule σ R))
          (Proj.awayι (homogeneousSubmodule τ R) (X j)
            (mvX_mem_homogeneousSubmodule_one R j) one_pos ≫
            Proj.toSpecCoeff (homogeneousSubmodule τ R)) =
      Spec.map (CommRingCat.ofHom
        ((segreAwayAlgEquiv R σ τ i j).toRingHom.comp
          Algebra.TensorProduct.includeRight.toRingHom)) := by
  let A₁ := Away (homogeneousSubmodule σ R) (X i)
  let A₂ := Away (homogeneousSubmodule τ R) (X j)
  have hc_snd :
      (pullback.congrHom
        (Proj.awayι_toSpecCoeff (homogeneousSubmodule σ R)
          (mvX_mem_homogeneousSubmodule_one R i) one_pos)
        (Proj.awayι_toSpecCoeff (homogeneousSubmodule τ R)
          (mvX_mem_homogeneousSubmodule_one R j) one_pos)).inv ≫
        pullback.snd _ _ =
      pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap R A₁)))
        (Spec.map (CommRingCat.ofHom (algebraMap R A₂))) := by
    rw [pullback.congrHom_inv, pullback.lift_snd, Category.comp_id]
  have hps : (pullbackSpecIso R A₁ A₂).inv ≫
      pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap R A₁)))
        (Spec.map (CommRingCat.ofHom (algebraMap R A₂))) =
      Spec.map (CommRingCat.ofHom (R := A₂) (S := A₁ ⊗[R] A₂)
        Algebra.TensorProduct.includeRight.toRingHom) :=
    pullbackSpecIso_inv_snd R A₁ A₂
  dsimp only [segreChartSpecToPullback]
  rw [Category.assoc, Category.assoc, hc_snd, hps, ← Spec.map_comp]
  rfl

private lemma awayι_comp_segreProjToPullback (i : σ) (j : τ) :
    Proj.awayι segreGrading(R, σ, τ) (SegreSubalgebra.gen i j)
        (segreGen_mem_grading_one i j) one_pos ≫
      segreProjToPullback R σ τ =
    segreChartSpecToPullback R σ τ i j ≫ segrePullbackChartMap R σ τ i j := by
  let ι₁ := Proj.awayι (homogeneousSubmodule σ R) (X i)
    (mvX_mem_homogeneousSubmodule_one R i) one_pos
  let ι₂ := Proj.awayι (homogeneousSubmodule τ R) (X j)
    (mvX_mem_homogeneousSubmodule_one R j) one_pos
  have hm_fst : segrePullbackChartMap R σ τ i j ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ ι₁ :=
    pullback.lift_fst _ _ _
  have hm_snd : segrePullbackChartMap R σ τ i j ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ ι₂ :=
    pullback.lift_snd _ _ _
  apply pullback.hom_ext
  · rw [Category.assoc, segreProjToPullback_fst, awayι_segreProjFst,
      Category.assoc, hm_fst, ← Category.assoc, segreChartSpecToPullback_fst]
  · rw [Category.assoc, segreProjToPullback_snd, awayι_segreProjSnd,
      Category.assoc, hm_snd, ← Category.assoc, segreChartSpecToPullback_snd]

private lemma isIso_resLE_segreProjToPullback (i : σ) (j : τ) :
    IsIso ((segreProjToPullback R σ τ).resLE (segrePullbackOpen R σ τ i j)
      (Proj.basicOpen segreGrading(R, σ, τ) (SegreSubalgebra.gen i j))
      (segreProjToPullback_preimage_inf_basicOpen R σ τ i j).ge) := by
  let bIso := Proj.basicOpenIsoSpec segreGrading(R, σ, τ) (SegreSubalgebra.gen i j)
    (segreGen_mem_grading_one i j) one_pos
  let iso_U := IsOpenImmersion.isoOfRangeEq (segrePullbackChartMap R σ τ i j)
    (segrePullbackOpen R σ τ i j).ι (range_segrePullbackChartMap_eq_range_ι R σ τ i j)
  have hb : bIso.hom ≫ Proj.awayι segreGrading(R, σ, τ) (SegreSubalgebra.gen i j)
      (segreGen_mem_grading_one i j) one_pos =
      (Proj.basicOpen segreGrading(R, σ, τ) (SegreSubalgebra.gen i j)).ι :=
    Iso.hom_inv_id_assoc bIso _
  have hres :
      (segreProjToPullback R σ τ).resLE (segrePullbackOpen R σ τ i j)
        (Proj.basicOpen segreGrading(R, σ, τ) (SegreSubalgebra.gen i j))
        (segreProjToPullback_preimage_inf_basicOpen R σ τ i j).ge =
      bIso.hom ≫ segreChartSpecToPullback R σ τ i j ≫ iso_U.hom := by
    rw [← cancel_mono (segrePullbackOpen R σ τ i j).ι, Scheme.Hom.resLE_comp_ι, ← hb,
      Category.assoc, awayι_comp_segreProjToPullback,
      Category.assoc, Category.assoc,
      IsOpenImmersion.isoOfRangeEq_hom_fac]
  rw [hres]
  infer_instance

/-- `segreProjToPullback R σ τ` is an isomorphism of schemes. -/
instance isIso_segreProjToPullback : IsIso (segreProjToPullback R σ τ) := by
  rw [← MorphismProperty.isomorphisms.iff]
  refine IsZariskiLocalAtTarget.of_iSup_eq_top
    (fun p : σ × τ ↦ segrePullbackOpen R σ τ p.1 p.2)
    (iSup_inf_preimage_basicOpen_pullback R σ τ) fun p ↦ ?_
  rw [← Scheme.Hom.resLE_eq_morphismRestrict,
    Scheme.Hom.resLE_congr (e₁ := rfl)
      (e₂ := segreProjToPullback_preimage_inf_basicOpen R σ τ p.1 p.2)
      (P := MorphismProperty.isomorphisms Scheme),
    MorphismProperty.isomorphisms.iff]
  exact isIso_resLE_segreProjToPullback R σ τ p.1 p.2

/-- **Global Segre fiber-product isomorphism.** For any commutative ring `R` and arbitrary index
types `σ` and `τ`, the fiber product `ℙ(σ; R) ×_{Spec R} ℙ(τ; R)` over `Spec R` is canonically
isomorphic to `Proj (S_{R, σ, τ})`. -/
noncomputable def segreProductIso :
    pullback (Proj.toSpecCoeff (homogeneousSubmodule σ R))
      (Proj.toSpecCoeff (homogeneousSubmodule τ R)) ≅
      Proj segreGrading(R, σ, τ) :=
  (asIso (segreProjToPullback R σ τ)).symm

/-- Inverse of `segreProductIso` is `segreProjToPullback`. -/
@[simp]
theorem segreProductIso_inv :
    (segreProductIso R σ τ).inv = segreProjToPullback R σ τ := by
  simp [segreProductIso]

/-- Composing `(segreProductIso R σ τ).hom` with `segreProjFst` recovers the first pullback
projection `pullback.fst`. -/
@[reassoc (attr := simp)]
theorem segreProductIso_hom_segreProjFst :
    (segreProductIso R σ τ).hom ≫ segreProjFst R σ τ =
      pullback.fst (Proj.toSpecCoeff (homogeneousSubmodule σ R))
        (Proj.toSpecCoeff (homogeneousSubmodule τ R)) := by
  rw [← cancel_epi (segreProductIso R σ τ).inv, Iso.inv_hom_id_assoc, segreProductIso_inv,
    segreProjToPullback_fst]

/-- Composing `(segreProductIso R σ τ).hom` with `segreProjSnd` recovers the second pullback
projection `pullback.snd`. -/
@[reassoc (attr := simp)]
theorem segreProductIso_hom_segreProjSnd :
    (segreProductIso R σ τ).hom ≫ segreProjSnd R σ τ =
      pullback.snd (Proj.toSpecCoeff (homogeneousSubmodule σ R))
        (Proj.toSpecCoeff (homogeneousSubmodule τ R)) := by
  rw [← cancel_epi (segreProductIso R σ τ).inv, Iso.inv_hom_id_assoc, segreProductIso_inv,
    segreProjToPullback_snd]

/-- `segreProductIso` commutes with the structure morphisms to `Spec R`. -/
@[reassoc (attr := simp)]
theorem segreProductIso_hom_toSpecCoeff :
    (segreProductIso R σ τ).hom ≫ Proj.toSpecCoeff segreGrading(R, σ, τ) =
      pullback.fst (Proj.toSpecCoeff (homogeneousSubmodule σ R))
        (Proj.toSpecCoeff (homogeneousSubmodule τ R)) ≫
        Proj.toSpecCoeff (homogeneousSubmodule σ R) := by
  rw [← segreProjFst_toSpecCoeff, ← Category.assoc, segreProductIso_hom_segreProjFst]

/-- Preimage of the Segre chart `D₊(gen i j)` under `(segreProductIso R σ τ).hom` equals the
intersection `p₁⁻¹(D₊(X i)) ⊓ p₂⁻¹(D₊(Y j))`. -/
@[simp]
theorem segreProductIso_hom_preimage_basicOpen (i : σ) (j : τ) :
    (segreProductIso R σ τ).hom ⁻¹ᵁ
        Proj.basicOpen segreGrading(R, σ, τ) (SegreSubalgebra.gen i j) =
      pullback.fst (Proj.toSpecCoeff (homogeneousSubmodule σ R))
          (Proj.toSpecCoeff (homogeneousSubmodule τ R)) ⁻¹ᵁ
            Proj.basicOpen (homogeneousSubmodule σ R) (X i) ⊓
        pullback.snd (Proj.toSpecCoeff (homogeneousSubmodule σ R))
          (Proj.toSpecCoeff (homogeneousSubmodule τ R)) ⁻¹ᵁ
            Proj.basicOpen (homogeneousSubmodule τ R) (X j) := by
  rw [← segreProjToPullback_preimage_inf_basicOpen R σ τ i j, ← segreProductIso_inv,
    ← Scheme.Hom.comp_preimage, Iso.hom_inv_id]
  rfl

end SegreFiberProductIso

end AlgebraicGeometry
