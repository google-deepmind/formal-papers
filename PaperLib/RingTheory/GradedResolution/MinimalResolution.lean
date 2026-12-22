module

public import PaperLib.RingTheory.GradedResolution.PolynomialBetti
public import TauCeti.Algebra.Category.GradedModuleCat.RestrictScalars

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.Algebra.Category.GradedModuleCat.Idempotent.MinimalResolution
import TauCeti.Algebra.Homology.Ext.Equivalence
import TauCeti.Algebra.Homology.Ext.Presentation
import TauCeti.RingTheory.MvPolynomial.Ideal

/-!
# Graded Automorphism Invariance and Minimal Graded Free Resolutions

Over a field `k` and finite variable types `V`, `W`, this module develops degree-preserving
`k`-algebra equivalence invariance for graded Betti data, existence of explicit minimal graded free
resolutions of finitely generated graded `MvPolynomial V k`-modules, the minimal-resolution
generator-count formula for `TauCeti.polyBetti`, and the homological degree shift relating
`TauCeti.polyBetti` of a proper homogeneous ideal `I` to its quotient `MvPolynomial V k ⧸ I`.

## Main declarations

* `TauCeti.rename_mem_mvPolynomialGrade`, `TauCeti.renameEquiv_mem_mvPolynomialGrade_iff`,
  `TauCeti.isHomogeneous_map_rename`, `TauCeti.isHomogeneous_map_of_gradedAlgEquiv`,
  `TauCeti.map_idealOfVars_of_gradedAlgEquiv`.
* `TauCeti.restrictScalarsQuotientIdealIsoOfGradedAlgEquiv`,
  `TauCeti.restrictScalarsResidueIsoOfGradedAlgEquiv`,
  `TauCeti.restrictScalarsOfIdealIsoOfGradedAlgEquiv`,
  `TauCeti.polyBetti_restrictScalars_of_gradedAlgEquiv`,
  `TauCeti.polyBetti_quotientIdealObj_of_gradedAlgEquiv`,
  `TauCeti.polyBetti_ofIdealObj_of_gradedAlgEquiv`, and their `polyBettiSeries`, `polyReg`,
  `polyPd`, and `renameEquiv` counterparts.
* `TauCeti.exists_minimal_free_resolution`, `TauCeti.polyBetti_eq_card_of_minimal_free`, and
  `TauCeti.polyBetti_ofIdealObj_eq_succ_quotient`.
* `TauCeti.witness_minimalResolution_renameEquiv_finTwo_rat`: concrete `[Nontrivial]` witness on
  `MvPolynomial (Fin 2) ℚ` swapping `0` and `1` via `Equiv.swap 0 1`.
-/

@[expose] public section

open scoped BigOperators DirectSum

namespace TauCeti

open CategoryTheory CategoryTheory.Abelian

/-! ### 1. Homogeneity under variable renaming and degree-preserving algebra equivalences -/

section HomogeneityHelpers

universe uV uW uk

variable {V : Type uV} {W : Type uW} {k : Type uk} [CommRing k]

attribute [local instance] mvPolynomialGradedAlgebra

private theorem eq_zero_of_degree_eq_zero {d : V →₀ ℕ} (hd : d.degree = 0) : d = 0 := by
  ext u
  simp only [Finsupp.degree] at hd
  by_cases hu : u ∈ d.support
  · exact Finset.sum_eq_zero_iff.mp hd u hu
  · exact Finsupp.notMem_support_iff.mp hu

/-- `MvPolynomial.rename f` maps each homogeneous piece `mvPolynomialGrade V k p` into
`mvPolynomialGrade W k p`. -/
theorem rename_mem_mvPolynomialGrade (f : V → W) {p : ℤ} {g : MvPolynomial V k}
    (hg : g ∈ mvPolynomialGrade V k p) :
    MvPolynomial.rename f g ∈ mvPolynomialGrade W k p := by
  rcases lt_or_ge p 0 with hneg | hnonneg
  · rw [mvPolynomialGrade_of_neg V k hneg, Submodule.mem_bot] at hg; simp [hg]
  · lift p to ℕ using hnonneg
    rw [mvPolynomialGrade_natCast, MvPolynomial.mem_homogeneousSubmodule] at hg ⊢
    rw [MvPolynomial.as_sum g, map_sum]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs ↦ ?_
    rw [MvPolynomial.rename_monomial]
    refine MvPolynomial.isHomogeneous_monomial _ ?_
    have hdeg : (Finsupp.weight 1) s = p := hg (MvPolynomial.mem_support_iff.mp hs)
    rw [← hdeg, Finsupp.weight_apply]
    simp only [Pi.one_apply, smul_eq_mul, mul_one]
    exact Finsupp.sum_mapDomain_index (f := f) (h := fun _ c ↦ c)
      (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

/-- For a bijection `e : V ≃ W`, `MvPolynomial.rename e` preserves and reflects membership in every
homogeneous piece `mvPolynomialGrade`. -/
@[simp, grind =]
theorem rename_mem_mvPolynomialGrade_iff (e : V ≃ W) {p : ℤ} {g : MvPolynomial V k} :
    MvPolynomial.rename e g ∈ mvPolynomialGrade W k p ↔ g ∈ mvPolynomialGrade V k p :=
  ⟨fun h ↦ by simpa using rename_mem_mvPolynomialGrade e.symm h,
    fun h ↦ rename_mem_mvPolynomialGrade e h⟩

/-- For a bijection `e : V ≃ W`, `MvPolynomial.renameEquiv k e` preserves and reflects membership
in every homogeneous piece `mvPolynomialGrade`. -/
theorem renameEquiv_mem_mvPolynomialGrade_iff (e : V ≃ W) {p : ℤ} {g : MvPolynomial V k} :
    MvPolynomial.renameEquiv k e g ∈ mvPolynomialGrade W k p ↔ g ∈ mvPolynomialGrade V k p := by
  simp

/-- Mapping a homogeneous ideal along `MvPolynomial.rename f` yields a homogeneous ideal. -/
theorem isHomogeneous_map_rename (f : V → W) {I : Ideal (MvPolynomial V k)}
    (hI : I.IsHomogeneous (mvPolynomialGrade V k)) :
    (Ideal.map (MvPolynomial.rename f).toRingHom I).IsHomogeneous (mvPolynomialGrade W k) := by
  obtain ⟨S, hS⟩ := (Ideal.IsHomogeneous.iff_exists (mvPolynomialGrade V k) I).mp hI
  rw [hS, Ideal.map_span]
  refine Ideal.homogeneous_span (mvPolynomialGrade W k) _ ?_
  rintro _ ⟨_, ⟨a, _, rfl⟩, rfl⟩
  obtain ⟨d, hd⟩ := a.property
  exact ⟨d, rename_mem_mvPolynomialGrade f hd⟩

/-- Mapping a homogeneous ideal along any degree-preserving `k`-algebra equivalence yields a
homogeneous ideal. -/
theorem isHomogeneous_map_of_gradedAlgEquiv (e : MvPolynomial V k ≃ₐ[k] MvPolynomial W k)
    (he : ∀ ⦃p : ℤ⦄ ⦃g : MvPolynomial V k⦄,
      e g ∈ mvPolynomialGrade W k p ↔ g ∈ mvPolynomialGrade V k p)
    {I : Ideal (MvPolynomial V k)} (hI : I.IsHomogeneous (mvPolynomialGrade V k)) :
    (Ideal.map e.toRingHom I).IsHomogeneous (mvPolynomialGrade W k) := by
  obtain ⟨S, hS⟩ := (Ideal.IsHomogeneous.iff_exists (mvPolynomialGrade V k) I).mp hI
  rw [hS, Ideal.map_span]
  refine Ideal.homogeneous_span (mvPolynomialGrade W k) _ ?_
  rintro _ ⟨_, ⟨a, _, rfl⟩, rfl⟩
  obtain ⟨d, hd⟩ := a.property
  exact ⟨d, he.mpr hd⟩

/-- Any degree-preserving `k`-algebra equivalence `e : MvPolynomial V k ≃ₐ[k] MvPolynomial W k`
maps `idealOfVars V k` onto `idealOfVars W k`. -/
theorem map_idealOfVars_of_gradedAlgEquiv (e : MvPolynomial V k ≃ₐ[k] MvPolynomial W k)
    (he : ∀ ⦃p : ℤ⦄ ⦃g : MvPolynomial V k⦄,
      e g ∈ mvPolynomialGrade W k p ↔ g ∈ mvPolynomialGrade V k p) :
    Ideal.map e.toRingHom (idealOfVars V k) = idealOfVars W k := by
  have hmemV : ∀ {f : MvPolynomial V k},
      f ∈ idealOfVars V k ↔ MvPolynomial.constantCoeff f = 0 := fun {f} ↦ by
    change f ∈ MvPolynomial.idealOfVars V k ↔ _
    rw [← MvPolynomial.ker_constantCoeff, RingHom.mem_ker]
  have hmemW : ∀ {f : MvPolynomial W k},
      f ∈ idealOfVars W k ↔ MvPolynomial.constantCoeff f = 0 := fun {f} ↦ by
    change f ∈ MvPolynomial.idealOfVars W k ↔ _
    rw [← MvPolynomial.ker_constantCoeff, RingHom.mem_ker]
  have hdeg0 : ∀ (g : MvPolynomial V k),
      MvPolynomial.constantCoeff (e g) = MvPolynomial.constantCoeff g := fun g ↦ by
    set h : MvPolynomial V k := g - MvPolynomial.C (MvPolynomial.constantCoeff g)
    have hh0 : h.coeff 0 = 0 := by rw [← MvPolynomial.constantCoeff_eq]; simp [h]
    have hcc : MvPolynomial.constantCoeff (e h) = 0 := by
      rw [MvPolynomial.as_sum h, map_sum, map_sum]
      refine Finset.sum_eq_zero fun d hd ↦ ?_
      have hdpos : 0 < d.degree := Nat.pos_of_ne_zero fun h0 ↦
        MvPolynomial.mem_support_iff.mp hd (eq_zero_of_degree_eq_zero h0 ▸ hh0)
      have hemd := he.mpr (monomial_mem_mvPolynomialGrade V k d (h.coeff d))
      rw [mvPolynomialGrade_natCast, MvPolynomial.mem_homogeneousSubmodule] at hemd
      rw [MvPolynomial.constantCoeff_eq]
      exact hemd.coeff_eq_zero (by simpa using hdpos.ne)
    have hC : e (MvPolynomial.C (MvPolynomial.constantCoeff g)) =
        MvPolynomial.C (MvPolynomial.constantCoeff g) := e.commutes (MvPolynomial.constantCoeff g)
    rw [map_sub, map_sub, hC, MvPolynomial.constantCoeff_C] at hcc
    exact sub_eq_zero.mp hcc
  ext y
  rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
  exact ⟨fun ⟨x, hx, hy⟩ ↦ hy ▸ hmemW.mpr ((hdeg0 x).trans (hmemV.mp hx)),
    fun hy ↦ ⟨e.symm y,
      hmemV.mpr (by rw [← hdeg0 (e.symm y), e.apply_symm_apply]; exact hmemW.mp hy),
      e.apply_symm_apply y⟩⟩

end HomogeneityHelpers

/-! ### 2. Invariance of graded Betti data under degree-preserving `k`-algebra equivalences -/

section GradedAlgEquivInvariance

universe u

variable {V W k : Type u} [Field k]

attribute [local instance] mvPolynomialGradedAlgebra

/-- Transporting `quotientIdealObj W k (Ideal.map e I)` along `e` is isomorphic in
`GradedModuleCat (mvPolynomialGrade V k)` to `quotientIdealObj V k I`. -/
noncomputable def restrictScalarsQuotientIdealIsoOfGradedAlgEquiv
    (e : MvPolynomial V k ≃ₐ[k] MvPolynomial W k)
    (he : ∀ ⦃p : ℤ⦄ ⦃g : MvPolynomial V k⦄,
      e g ∈ mvPolynomialGrade W k p ↔ g ∈ mvPolynomialGrade V k p)
    (I : Ideal (MvPolynomial V k)) (hI : I.IsHomogeneous (mvPolynomialGrade V k)) :
    GradedModuleCat.restrictScalarsObj e.toAlgHom
        (GradedModuleCat.map_mem_of_algEquiv he)
        (quotientIdealObj W k (Ideal.map e.toRingHom I)
          (isHomogeneous_map_of_gradedAlgEquiv e he hI)) ≅
      quotientIdealObj V k I hI := by
  let J := Ideal.map e.toRingHom I
  let qEquiv : (MvPolynomial V k ⧸ I) ≃+* (MvPolynomial W k ⧸ J) :=
    Ideal.quotientEquiv I J e.toRingEquiv rfl
  let M := GradedModuleCat.restrictScalarsObj e.toAlgHom
    (GradedModuleCat.map_mem_of_algEquiv he)
    (quotientIdealObj W k J (isHomogeneous_map_of_gradedAlgEquiv e he hI))
  let : Module (MvPolynomial V k) M := M.isModule
  refine GradedModuleCat.isoMk (M := M) (N := quotientIdealObj V k I hI)
    { toFun := fun x ↦ qEquiv.symm x
      invFun := fun y ↦ qEquiv y
      left_inv := fun x ↦ qEquiv.apply_symm_apply x
      right_inv := fun y ↦ qEquiv.symm_apply_apply y
      map_add' := fun x₁ x₂ ↦ qEquiv.symm.map_add x₁ x₂
      map_smul' := fun a x ↦ by
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective (I := J) x
        change qEquiv.symm (Ideal.Quotient.mk J (e a) * Ideal.Quotient.mk J b) =
          Ideal.Quotient.mk I a * qEquiv.symm (Ideal.Quotient.mk J b)
        rw [map_mul]; congr 1
        apply qEquiv.injective; rw [qEquiv.apply_symm_apply]; rfl } fun p x ↦ ?_
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective (I := J) x
  have hsymm : qEquiv.symm (Ideal.Quotient.mk J b) = Ideal.Quotient.mk I (e.symm b) := by
    apply qEquiv.injective; rw [qEquiv.apply_symm_apply]
    change Ideal.Quotient.mk J b = Ideal.Quotient.mk J (e (e.symm b)); rw [e.apply_symm_apply]
  change Ideal.Quotient.mk J b ∈
      (quotientIdealObj W k J (isHomogeneous_map_of_gradedAlgEquiv e he hI)).grading.piece p ↔
    qEquiv.symm (Ideal.Quotient.mk J b) ∈ (quotientIdealObj V k I hI).grading.piece p
  rw [hsymm, mem_quotientIdealGrading_piece_iff, mem_quotientIdealGrading_piece_iff]
  refine ⟨fun ⟨c, hc, hmk⟩ ↦ ⟨e.symm c, he.mp (by simpa using hc), ?_⟩,
    fun ⟨a, ha, hmk⟩ ↦ ⟨e a, he.mpr ha, Ideal.Quotient.eq.mpr
      (by simpa [J, map_sub] using
        Ideal.mem_map_of_mem e.toRingHom (Ideal.Quotient.eq.mp hmk))⟩⟩
  obtain ⟨x, hx, hxe⟩ :=
    (Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective).mp (Ideal.Quotient.eq.mp hmk)
  have hxeq : x = e.symm c - e.symm b := e.injective (by simpa [map_sub] using hxe)
  exact Ideal.Quotient.eq.mpr (hxeq ▸ hx)

/-- Applying the underlying linear map of `restrictScalarsQuotientIdealIsoOfGradedAlgEquiv` to a
residue class sends `mk J b` to `mk I (e.symm b)`. -/
theorem restrictScalarsQuotientIdealIsoOfGradedAlgEquiv_hom_mk
    (e : MvPolynomial V k ≃ₐ[k] MvPolynomial W k)
    (he : ∀ ⦃p : ℤ⦄ ⦃g : MvPolynomial V k⦄,
      e g ∈ mvPolynomialGrade W k p ↔ g ∈ mvPolynomialGrade V k p)
    (I : Ideal (MvPolynomial V k)) (hI : I.IsHomogeneous (mvPolynomialGrade V k))
    (b : MvPolynomial W k) :
    (restrictScalarsQuotientIdealIsoOfGradedAlgEquiv e he I hI).hom.hom
        (Ideal.Quotient.mk (Ideal.map e.toRingHom I) b) =
      Ideal.Quotient.mk I (e.symm b) := by
  let J := Ideal.map e.toRingHom I
  let qEquiv : (MvPolynomial V k ⧸ I) ≃+* (MvPolynomial W k ⧸ J) :=
    Ideal.quotientEquiv I J e.toRingEquiv rfl
  change qEquiv.symm (Ideal.Quotient.mk J b) = Ideal.Quotient.mk I (e.symm b)
  apply qEquiv.injective
  rw [qEquiv.apply_symm_apply]
  change Ideal.Quotient.mk J b = Ideal.Quotient.mk J (e (e.symm b))
  rw [e.apply_symm_apply]

/-- Applying the inverse linear map of `restrictScalarsQuotientIdealIsoOfGradedAlgEquiv` to a
residue class sends `mk I a` to `mk J (e a)`. -/
theorem restrictScalarsQuotientIdealIsoOfGradedAlgEquiv_inv_mk
    (e : MvPolynomial V k ≃ₐ[k] MvPolynomial W k)
    (he : ∀ ⦃p : ℤ⦄ ⦃g : MvPolynomial V k⦄,
      e g ∈ mvPolynomialGrade W k p ↔ g ∈ mvPolynomialGrade V k p)
    (I : Ideal (MvPolynomial V k)) (hI : I.IsHomogeneous (mvPolynomialGrade V k))
    (a : MvPolynomial V k) :
    (restrictScalarsQuotientIdealIsoOfGradedAlgEquiv e he I hI).inv.hom
        (Ideal.Quotient.mk I a) =
      Ideal.Quotient.mk (Ideal.map e.toRingHom I) (e a) := rfl

/-- Transporting `GradedModuleCat` along a degree-preserving `k`-algebra equivalence `e` sends
`mvPolynomialResidueObj W k` to an object isomorphic to `mvPolynomialResidueObj V k`. -/
noncomputable def restrictScalarsResidueIsoOfGradedAlgEquiv
    (e : MvPolynomial V k ≃ₐ[k] MvPolynomial W k)
    (he : ∀ ⦃p : ℤ⦄ ⦃g : MvPolynomial V k⦄,
      e g ∈ mvPolynomialGrade W k p ↔ g ∈ mvPolynomialGrade V k p) :
    GradedModuleCat.restrictScalarsObj e.toAlgHom
        (GradedModuleCat.map_mem_of_algEquiv he) (mvPolynomialResidueObj W k) ≅
      mvPolynomialResidueObj V k :=
  (GradedModuleCat.restrictScalars e.toAlgHom (GradedModuleCat.map_mem_of_algEquiv he)).mapIso
      (eqToIso (by
        have hmap := map_idealOfVars_of_gradedAlgEquiv e he
        change quotientIdealObj W k (idealOfVars W k) (isHomogeneous_idealOfVars W k) =
          quotientIdealObj W k (Ideal.map e.toRingHom (idealOfVars V k)) _
        congr 1
        exact hmap.symm)) ≪≫
    restrictScalarsQuotientIdealIsoOfGradedAlgEquiv e he (idealOfVars V k)
      (isHomogeneous_idealOfVars V k)

/-- Transporting `ofIdealObj W k (Ideal.map e I)` along `e` is isomorphic in
`GradedModuleCat (mvPolynomialGrade V k)` to `ofIdealObj V k I`. -/
noncomputable def restrictScalarsOfIdealIsoOfGradedAlgEquiv
    (e : MvPolynomial V k ≃ₐ[k] MvPolynomial W k)
    (he : ∀ ⦃p : ℤ⦄ ⦃g : MvPolynomial V k⦄,
      e g ∈ mvPolynomialGrade W k p ↔ g ∈ mvPolynomialGrade V k p)
    (I : Ideal (MvPolynomial V k)) (hI : I.IsHomogeneous (mvPolynomialGrade V k)) :
    GradedModuleCat.restrictScalarsObj e.toAlgHom
        (GradedModuleCat.map_mem_of_algEquiv he)
        (ofIdealObj W k (Ideal.map e.toRingHom I)
          (isHomogeneous_map_of_gradedAlgEquiv e he hI)) ≅
      ofIdealObj V k I hI := by
  let J := Ideal.map e.toRingHom I
  have hmem_symm : ∀ y ∈ J, e.symm y ∈ I := fun y hy ↦ by
    obtain ⟨x, hx, rfl⟩ := (Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective).mp hy
    simpa using hx
  let M := GradedModuleCat.restrictScalarsObj e.toAlgHom
    (GradedModuleCat.map_mem_of_algEquiv he)
    (ofIdealObj W k J (isHomogeneous_map_of_gradedAlgEquiv e he hI))
  let : Module (MvPolynomial V k) M := M.isModule
  refine GradedModuleCat.isoMk (M := M) (N := ofIdealObj V k I hI)
    { toFun := fun y ↦ ⟨e.symm (y : J).val, hmem_symm (y : J).val (y : J).property⟩
      invFun := fun x ↦ (⟨e x.val, Ideal.mem_map_of_mem e.toRingHom x.property⟩ : J)
      left_inv := fun y ↦ Subtype.ext (e.apply_symm_apply (y : J).val)
      right_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.val)
      map_add' := fun y₁ y₂ ↦ Subtype.ext (map_add e.symm (y₁ : J).val (y₂ : J).val)
      map_smul' := fun a y ↦ Subtype.ext <| by
        change e.symm (e a * (y : J).val) = a * e.symm (y : J).val
        rw [map_mul, e.symm_apply_apply] } fun p y ↦ ?_
  rw [show y ∈ M.grading.piece p ↔ (y : J).val ∈ mvPolynomialGrade W k p from
      GradedModuleCat.mem_ofIdeal_piece_iff (isHomogeneous_map_of_gradedAlgEquiv e he hI),
    show _ ∈ (ofIdealObj V k I hI).grading.piece p ↔
        e.symm (y : J).val ∈ mvPolynomialGrade V k p from
      GradedModuleCat.mem_ofIdeal_piece_iff hI]
  exact ((he (g := e.symm (y : J).val)).symm.trans (by simp)).symm

/-- Coercing the forward map of `restrictScalarsOfIdealIsoOfGradedAlgEquiv` applies `e.symm`. -/
theorem coe_restrictScalarsOfIdealIsoOfGradedAlgEquiv_hom_apply
    (e : MvPolynomial V k ≃ₐ[k] MvPolynomial W k)
    (he : ∀ ⦃p : ℤ⦄ ⦃g : MvPolynomial V k⦄,
      e g ∈ mvPolynomialGrade W k p ↔ g ∈ mvPolynomialGrade V k p)
    (I : Ideal (MvPolynomial V k)) (hI : I.IsHomogeneous (mvPolynomialGrade V k))
    (y : Ideal.map e.toRingHom I) :
    ((restrictScalarsOfIdealIsoOfGradedAlgEquiv e he I hI).hom.hom y : MvPolynomial V k) =
      e.symm y.val := rfl

/-- Coercing the inverse map of `restrictScalarsOfIdealIsoOfGradedAlgEquiv` applies `e`. -/
theorem coe_restrictScalarsOfIdealIsoOfGradedAlgEquiv_inv_apply
    (e : MvPolynomial V k ≃ₐ[k] MvPolynomial W k)
    (he : ∀ ⦃p : ℤ⦄ ⦃g : MvPolynomial V k⦄,
      e g ∈ mvPolynomialGrade W k p ↔ g ∈ mvPolynomialGrade V k p)
    (I : Ideal (MvPolynomial V k)) (hI : I.IsHomogeneous (mvPolynomialGrade V k))
    (x : I) :
    ((restrictScalarsOfIdealIsoOfGradedAlgEquiv e he I hI).inv.hom x : MvPolynomial W k) =
      e x.val := rfl

private noncomputable def restrictScalarsShiftPowIso
    (e : MvPolynomial V k ≃ₐ[k] MvPolynomial W k)
    (he : ∀ ⦃p : ℤ⦄ ⦃g : MvPolynomial V k⦄,
      e g ∈ mvPolynomialGrade W k p ↔ g ∈ mvPolynomialGrade V k p)
    (j : ℤ) (N : GradedModuleCat.{u} (mvPolynomialGrade W k)) :
    (GradedModuleCat.restrictScalars e.toAlgHom
        (GradedModuleCat.map_mem_of_algEquiv he)).obj
        (((GradedModuleCat.shift (mvPolynomialGrade W k)) ^ j).functor.obj N) ≅
      ((GradedModuleCat.shift (mvPolynomialGrade V k)) ^ j).functor.obj
        ((GradedModuleCat.restrictScalars e.toAlgHom
          (GradedModuleCat.map_mem_of_algEquiv he)).obj N) :=
  let F := GradedModuleCat.restrictScalars.{u} e.toAlgHom (GradedModuleCat.map_mem_of_algEquiv he)
  F.mapIso ((GradedModuleCat.shiftPowIso (mvPolynomialGrade W k) j).app N) ≪≫
    GradedModuleCat.isoMk (M := F.obj (N.shiftObj j)) (N := (F.obj N).shiftObj j)
      (LinearEquiv.refl (MvPolynomial V k) _) (fun _ _ ↦ Iff.rfl) ≪≫
    ((GradedModuleCat.shiftPowIso (mvPolynomialGrade V k) j).app (F.obj N)).symm

/-- Graded Betti numbers are invariant under restriction of scalars along any degree-preserving
`k`-algebra equivalence `e : MvPolynomial V k ≃ₐ[k] MvPolynomial W k`. -/
theorem polyBetti_restrictScalars_of_gradedAlgEquiv
    (e : MvPolynomial V k ≃ₐ[k] MvPolynomial W k)
    (he : ∀ ⦃p : ℤ⦄ ⦃g : MvPolynomial V k⦄,
      e g ∈ mvPolynomialGrade W k p ↔ g ∈ mvPolynomialGrade V k p)
    (M : GradedModuleCat.{u} (mvPolynomialGrade W k)) (i : ℕ) (j : ℤ) :
    polyBetti (GradedModuleCat.restrictScalarsObj e.toAlgHom
        (GradedModuleCat.map_mem_of_algEquiv he) M) i j =
      polyBetti M i j := by
  let E := GradedModuleCat.restrictScalarsEquivalenceOfAlgEquiv.{u} e he
  let F := GradedModuleCat.restrictScalars.{u} e.toAlgHom (GradedModuleCat.map_mem_of_algEquiv he)
  have hEF : E.functor = F := GradedModuleCat.restrictScalarsEquivalenceOfAlgEquiv_functor e he
  have : E.functor.Additive := hEF.symm ▸ (inferInstance : F.Additive)
  have : E.functor.Linear k := hEF.symm ▸ (inferInstance : F.Linear k)
  let isoM : E.functor.obj M ≅ GradedModuleCat.restrictScalarsObj e.toAlgHom
      (GradedModuleCat.map_mem_of_algEquiv he) M := eqToIso (by rw [hEF]; rfl)
  let isoTarget :
      E.functor.obj (((GradedModuleCat.shift (mvPolynomialGrade W k)) ^ j).functor.obj
        (mvPolynomialResidueObj W k)) ≅
      ((GradedModuleCat.shift (mvPolynomialGrade V k)) ^ j).functor.obj
        (mvPolynomialResidueObj V k) :=
    eqToIso (by rw [hEF]) ≪≫
      restrictScalarsShiftPowIso e he j (mvPolynomialResidueObj W k) ≪≫
      ((GradedModuleCat.shift (mvPolynomialGrade V k)) ^ j).functor.mapIso
        (restrictScalarsResidueIsoOfGradedAlgEquiv e he)
  exact ((extLinearEquivOfEquivalence k E M _ i).finrank_eq.trans
    (extLinearEquivOfIso k isoM isoTarget i).finrank_eq).symm

/-- Invariance of `polyBetti` of `quotientIdealObj` under a degree-preserving `k`-algebra
equivalence `e : MvPolynomial V k ≃ₐ[k] MvPolynomial W k`. -/
theorem polyBetti_quotientIdealObj_of_gradedAlgEquiv
    (e : MvPolynomial V k ≃ₐ[k] MvPolynomial W k)
    (he : ∀ ⦃p : ℤ⦄ ⦃g : MvPolynomial V k⦄,
      e g ∈ mvPolynomialGrade W k p ↔ g ∈ mvPolynomialGrade V k p)
    (I : Ideal (MvPolynomial V k)) (hI : I.IsHomogeneous (mvPolynomialGrade V k))
    (i : ℕ) (j : ℤ) :
    polyBetti (quotientIdealObj W k (Ideal.map e.toRingHom I)
        (isHomogeneous_map_of_gradedAlgEquiv e he hI)) i j =
      polyBetti (quotientIdealObj V k I hI) i j := by
  rw [← polyBetti_restrictScalars_of_gradedAlgEquiv e he]
  exact polyBetti_of_iso (restrictScalarsQuotientIdealIsoOfGradedAlgEquiv e he I hI) i j

/-- Invariance of `polyBetti` of `ofIdealObj` under a degree-preserving `k`-algebra
equivalence `e : MvPolynomial V k ≃ₐ[k] MvPolynomial W k`. -/
theorem polyBetti_ofIdealObj_of_gradedAlgEquiv
    (e : MvPolynomial V k ≃ₐ[k] MvPolynomial W k)
    (he : ∀ ⦃p : ℤ⦄ ⦃g : MvPolynomial V k⦄,
      e g ∈ mvPolynomialGrade W k p ↔ g ∈ mvPolynomialGrade V k p)
    (I : Ideal (MvPolynomial V k)) (hI : I.IsHomogeneous (mvPolynomialGrade V k))
    (i : ℕ) (j : ℤ) :
    polyBetti (ofIdealObj W k (Ideal.map e.toRingHom I)
        (isHomogeneous_map_of_gradedAlgEquiv e he hI)) i j =
      polyBetti (ofIdealObj V k I hI) i j := by
  rw [← polyBetti_restrictScalars_of_gradedAlgEquiv e he]
  exact polyBetti_of_iso (restrictScalarsOfIdealIsoOfGradedAlgEquiv e he I hI) i j

/-- Invariance of `polyBettiSeries` of `quotientIdealObj` under a degree-preserving `k`-algebra
equivalence. -/
theorem polyBettiSeries_quotientIdealObj_of_gradedAlgEquiv [Finite V] [Finite W]
    (e : MvPolynomial V k ≃ₐ[k] MvPolynomial W k)
    (he : ∀ ⦃p : ℤ⦄ ⦃g : MvPolynomial V k⦄,
      e g ∈ mvPolynomialGrade W k p ↔ g ∈ mvPolynomialGrade V k p)
    (I : Ideal (MvPolynomial V k)) (hI : I.IsHomogeneous (mvPolynomialGrade V k)) :
    polyBettiSeries (quotientIdealObj W k (Ideal.map e.toRingHom I)
        (isHomogeneous_map_of_gradedAlgEquiv e he hI)) =
      polyBettiSeries (quotientIdealObj V k I hI) := by
  ext ⟨m, j⟩
  simp only [coeff_polyBettiSeries, polyBetti_quotientIdealObj_of_gradedAlgEquiv e he I hI]

/-- Invariance of `polyBettiSeries` of `ofIdealObj` under a degree-preserving `k`-algebra
equivalence. -/
theorem polyBettiSeries_ofIdealObj_of_gradedAlgEquiv [Finite V] [Finite W]
    (e : MvPolynomial V k ≃ₐ[k] MvPolynomial W k)
    (he : ∀ ⦃p : ℤ⦄ ⦃g : MvPolynomial V k⦄,
      e g ∈ mvPolynomialGrade W k p ↔ g ∈ mvPolynomialGrade V k p)
    (I : Ideal (MvPolynomial V k)) (hI : I.IsHomogeneous (mvPolynomialGrade V k)) :
    polyBettiSeries (ofIdealObj W k (Ideal.map e.toRingHom I)
        (isHomogeneous_map_of_gradedAlgEquiv e he hI)) =
      polyBettiSeries (ofIdealObj V k I hI) := by
  ext ⟨m, j⟩
  simp only [coeff_polyBettiSeries, polyBetti_ofIdealObj_of_gradedAlgEquiv e he I hI]

/-- Invariance of `polyReg` of `quotientIdealObj` under a degree-preserving `k`-algebra
equivalence. -/
theorem polyReg_quotientIdealObj_of_gradedAlgEquiv [Finite V] [Finite W]
    (e : MvPolynomial V k ≃ₐ[k] MvPolynomial W k)
    (he : ∀ ⦃p : ℤ⦄ ⦃g : MvPolynomial V k⦄,
      e g ∈ mvPolynomialGrade W k p ↔ g ∈ mvPolynomialGrade V k p)
    (I : Ideal (MvPolynomial V k)) (hI : I.IsHomogeneous (mvPolynomialGrade V k)) :
    polyReg (quotientIdealObj W k (Ideal.map e.toRingHom I)
        (isHomogeneous_map_of_gradedAlgEquiv e he hI)) =
      polyReg (quotientIdealObj V k I hI) := by
  rw [polyReg_def, polyReg_def, polyBettiSeries_quotientIdealObj_of_gradedAlgEquiv e he I hI]

/-- Invariance of `polyReg` of `ofIdealObj` under a degree-preserving `k`-algebra equivalence. -/
theorem polyReg_ofIdealObj_of_gradedAlgEquiv [Finite V] [Finite W]
    (e : MvPolynomial V k ≃ₐ[k] MvPolynomial W k)
    (he : ∀ ⦃p : ℤ⦄ ⦃g : MvPolynomial V k⦄,
      e g ∈ mvPolynomialGrade W k p ↔ g ∈ mvPolynomialGrade V k p)
    (I : Ideal (MvPolynomial V k)) (hI : I.IsHomogeneous (mvPolynomialGrade V k)) :
    polyReg (ofIdealObj W k (Ideal.map e.toRingHom I)
        (isHomogeneous_map_of_gradedAlgEquiv e he hI)) =
      polyReg (ofIdealObj V k I hI) := by
  rw [polyReg_def, polyReg_def, polyBettiSeries_ofIdealObj_of_gradedAlgEquiv e he I hI]

private theorem polyPd_eq_of_subsingleton_iff_of_polyBetti_eq [Finite V] [Finite W]
    {M : GradedModuleCat.{u} (mvPolynomialGrade W k)}
    {N : GradedModuleCat.{u} (mvPolynomialGrade V k)}
    [Module.Finite (MvPolynomial W k) M] [Module.Finite (MvPolynomial V k) N]
    (hsub : Subsingleton M ↔ Subsingleton N)
    (hbetti : ∀ (i : ℕ) (j : ℤ), polyBetti M i j = polyBetti N i j) :
    polyPd M = polyPd N := by
  refine eq_of_forall_ge_iff fun d ↦ ?_
  cases d with
  | bot => rw [le_bot_iff, le_bot_iff, polyPd_eq_bot_iff, polyPd_eq_bot_iff, hsub]
  | coe n =>
      exact (polyPd_le_iff M n).trans <|
        (forall₂_congr fun i _ ↦ forall_congr' fun j ↦ by rw [hbetti i j]).trans
          (polyPd_le_iff N n).symm

/-- Invariance of `polyPd` of `quotientIdealObj` under a degree-preserving `k`-algebra
equivalence. -/
theorem polyPd_quotientIdealObj_of_gradedAlgEquiv [Finite V] [Finite W]
    (e : MvPolynomial V k ≃ₐ[k] MvPolynomial W k)
    (he : ∀ ⦃p : ℤ⦄ ⦃g : MvPolynomial V k⦄,
      e g ∈ mvPolynomialGrade W k p ↔ g ∈ mvPolynomialGrade V k p)
    (I : Ideal (MvPolynomial V k)) (hI : I.IsHomogeneous (mvPolynomialGrade V k)) :
    polyPd (quotientIdealObj W k (Ideal.map e.toRingHom I)
        (isHomogeneous_map_of_gradedAlgEquiv e he hI)) =
      polyPd (quotientIdealObj V k I hI) :=
  polyPd_eq_of_subsingleton_iff_of_polyBetti_eq
    (Ideal.quotientEquiv I (Ideal.map e.toRingHom I)
      e.toRingEquiv rfl).symm.toEquiv.subsingleton_congr
    (polyBetti_quotientIdealObj_of_gradedAlgEquiv e he I hI)

/-- Invariance of `polyPd` of `ofIdealObj` under a degree-preserving `k`-algebra equivalence. -/
theorem polyPd_ofIdealObj_of_gradedAlgEquiv [Finite V] [Finite W]
    (e : MvPolynomial V k ≃ₐ[k] MvPolynomial W k)
    (he : ∀ ⦃p : ℤ⦄ ⦃g : MvPolynomial V k⦄,
      e g ∈ mvPolynomialGrade W k p ↔ g ∈ mvPolynomialGrade V k p)
    (I : Ideal (MvPolynomial V k)) (hI : I.IsHomogeneous (mvPolynomialGrade V k)) :
    polyPd (ofIdealObj W k (Ideal.map e.toRingHom I)
        (isHomogeneous_map_of_gradedAlgEquiv e he hI)) =
      polyPd (ofIdealObj V k I hI) := by
  refine polyPd_eq_of_subsingleton_iff_of_polyBetti_eq ?_
    (polyBetti_ofIdealObj_of_gradedAlgEquiv e he I hI)
  have hmem_symm : ∀ y ∈ Ideal.map e.toRingHom I, e.symm y ∈ I := fun y hy ↦ by
    obtain ⟨x, hx, rfl⟩ := (Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective).mp hy
    simpa using hx
  exact (Equiv.mk (fun y : Ideal.map e.toRingHom I ↦
      (⟨e.symm y.val, hmem_symm y.val y.property⟩ : I))
    (fun x : I ↦ ⟨e x.val, Ideal.mem_map_of_mem e.toRingHom x.property⟩)
    (fun y ↦ Subtype.ext (e.apply_symm_apply y.val))
    (fun x ↦ Subtype.ext (e.symm_apply_apply x.val))).subsingleton_congr

/-- Variable reindexing `e : V ≃ W` preserves `polyBetti` of `quotientIdealObj`. -/
theorem polyBetti_quotientIdealObj_renameEquiv (e : V ≃ W)
    (I : Ideal (MvPolynomial V k)) (hI : I.IsHomogeneous (mvPolynomialGrade V k))
    (i : ℕ) (j : ℤ) :
    polyBetti (quotientIdealObj W k (Ideal.map (MvPolynomial.rename e).toRingHom I)
        (isHomogeneous_map_rename e hI)) i j =
      polyBetti (quotientIdealObj V k I hI) i j :=
  polyBetti_quotientIdealObj_of_gradedAlgEquiv (MvPolynomial.renameEquiv k e)
    (fun _ _ ↦ renameEquiv_mem_mvPolynomialGrade_iff e) I hI i j

/-- Variable reindexing `e : V ≃ W` preserves `polyBetti` of `ofIdealObj`. -/
theorem polyBetti_ofIdealObj_renameEquiv (e : V ≃ W)
    (I : Ideal (MvPolynomial V k)) (hI : I.IsHomogeneous (mvPolynomialGrade V k))
    (i : ℕ) (j : ℤ) :
    polyBetti (ofIdealObj W k (Ideal.map (MvPolynomial.rename e).toRingHom I)
        (isHomogeneous_map_rename e hI)) i j =
      polyBetti (ofIdealObj V k I hI) i j :=
  polyBetti_ofIdealObj_of_gradedAlgEquiv (MvPolynomial.renameEquiv k e)
    (fun _ _ ↦ renameEquiv_mem_mvPolynomialGrade_iff e) I hI i j

/-- Variable reindexing `e : V ≃ W` preserves `polyBettiSeries` of `quotientIdealObj`. -/
theorem polyBettiSeries_quotientIdealObj_renameEquiv [Finite V] (e : V ≃ W)
    (I : Ideal (MvPolynomial V k)) (hI : I.IsHomogeneous (mvPolynomialGrade V k)) :
    have : Finite W := Finite.of_equiv V e
    polyBettiSeries (quotientIdealObj W k (Ideal.map (MvPolynomial.rename e).toRingHom I)
        (isHomogeneous_map_rename e hI)) =
      polyBettiSeries (quotientIdealObj V k I hI) :=
  let : Finite W := Finite.of_equiv V e
  polyBettiSeries_quotientIdealObj_of_gradedAlgEquiv (MvPolynomial.renameEquiv k e)
    (fun _ _ ↦ renameEquiv_mem_mvPolynomialGrade_iff e) I hI

/-- Variable reindexing `e : V ≃ W` preserves `polyBettiSeries` of `ofIdealObj`. -/
theorem polyBettiSeries_ofIdealObj_renameEquiv [Finite V] (e : V ≃ W)
    (I : Ideal (MvPolynomial V k)) (hI : I.IsHomogeneous (mvPolynomialGrade V k)) :
    have : Finite W := Finite.of_equiv V e
    polyBettiSeries (ofIdealObj W k (Ideal.map (MvPolynomial.rename e).toRingHom I)
        (isHomogeneous_map_rename e hI)) =
      polyBettiSeries (ofIdealObj V k I hI) :=
  let : Finite W := Finite.of_equiv V e
  polyBettiSeries_ofIdealObj_of_gradedAlgEquiv (MvPolynomial.renameEquiv k e)
    (fun _ _ ↦ renameEquiv_mem_mvPolynomialGrade_iff e) I hI

/-- Variable reindexing `e : V ≃ W` preserves `polyReg` of `quotientIdealObj`. -/
theorem polyReg_quotientIdealObj_renameEquiv [Finite V] (e : V ≃ W)
    (I : Ideal (MvPolynomial V k)) (hI : I.IsHomogeneous (mvPolynomialGrade V k)) :
    have : Finite W := Finite.of_equiv V e
    polyReg (quotientIdealObj W k (Ideal.map (MvPolynomial.rename e).toRingHom I)
        (isHomogeneous_map_rename e hI)) =
      polyReg (quotientIdealObj V k I hI) :=
  let : Finite W := Finite.of_equiv V e
  polyReg_quotientIdealObj_of_gradedAlgEquiv (MvPolynomial.renameEquiv k e)
    (fun _ _ ↦ renameEquiv_mem_mvPolynomialGrade_iff e) I hI

/-- Variable reindexing `e : V ≃ W` preserves `polyReg` of `ofIdealObj`. -/
theorem polyReg_ofIdealObj_renameEquiv [Finite V] (e : V ≃ W)
    (I : Ideal (MvPolynomial V k)) (hI : I.IsHomogeneous (mvPolynomialGrade V k)) :
    have : Finite W := Finite.of_equiv V e
    polyReg (ofIdealObj W k (Ideal.map (MvPolynomial.rename e).toRingHom I)
        (isHomogeneous_map_rename e hI)) =
      polyReg (ofIdealObj V k I hI) :=
  let : Finite W := Finite.of_equiv V e
  polyReg_ofIdealObj_of_gradedAlgEquiv (MvPolynomial.renameEquiv k e)
    (fun _ _ ↦ renameEquiv_mem_mvPolynomialGrade_iff e) I hI

/-- Variable reindexing `e : V ≃ W` preserves `polyPd` of `quotientIdealObj`. -/
theorem polyPd_quotientIdealObj_renameEquiv [Finite V] (e : V ≃ W)
    (I : Ideal (MvPolynomial V k)) (hI : I.IsHomogeneous (mvPolynomialGrade V k)) :
    have : Finite W := Finite.of_equiv V e
    polyPd (quotientIdealObj W k (Ideal.map (MvPolynomial.rename e).toRingHom I)
        (isHomogeneous_map_rename e hI)) =
      polyPd (quotientIdealObj V k I hI) :=
  let : Finite W := Finite.of_equiv V e
  polyPd_quotientIdealObj_of_gradedAlgEquiv (MvPolynomial.renameEquiv k e)
    (fun _ _ ↦ renameEquiv_mem_mvPolynomialGrade_iff e) I hI

/-- Variable reindexing `e : V ≃ W` preserves `polyPd` of `ofIdealObj`. -/
theorem polyPd_ofIdealObj_renameEquiv [Finite V] (e : V ≃ W)
    (I : Ideal (MvPolynomial V k)) (hI : I.IsHomogeneous (mvPolynomialGrade V k)) :
    have : Finite W := Finite.of_equiv V e
    polyPd (ofIdealObj W k (Ideal.map (MvPolynomial.rename e).toRingHom I)
        (isHomogeneous_map_rename e hI)) =
      polyPd (ofIdealObj V k I hI) :=
  let : Finite W := Finite.of_equiv V e
  polyPd_ofIdealObj_of_gradedAlgEquiv (MvPolynomial.renameEquiv k e)
    (fun _ _ ↦ renameEquiv_mem_mvPolynomialGrade_iff e) I hI

end GradedAlgEquivInvariance

/-! ### 3. Minimal graded free resolutions over `MvPolynomial V k` -/

section MinimalFreeResolution

universe u

variable {V k : Type u} [Field k]

attribute [local instance] mvPolynomialGradedAlgebra

private theorem sub_C_constantCoeff_mem_pos (a : MvPolynomial V k) :
    a - MvPolynomial.C (MvPolynomial.constantCoeff a) ∈
      ⨆ (i : ℤ) (_ : 0 < i), mvPolynomialGrade V k i := by
  set r := a - MvPolynomial.C (MvPolynomial.constantCoeff a)
  have hr0 : r.coeff 0 = 0 := by rw [← MvPolynomial.constantCoeff_eq]; simp [r]
  rw [MvPolynomial.as_sum r]
  refine Submodule.sum_mem _ fun s hs ↦ ?_
  have hspos : 0 < s.degree := Nat.pos_of_ne_zero fun h0 ↦
    MvPolynomial.mem_support_iff.mp hs (eq_zero_of_degree_eq_zero h0 ▸ hr0)
  exact Submodule.mem_iSup_of_mem (s.degree : ℤ)
    (Submodule.mem_iSup_of_mem (Nat.cast_pos.mpr hspos)
      (monomial_mem_mvPolynomialGrade V k s (r.coeff s)))

private theorem exists_minimal_free_surjection
    (M : GradedModuleCat.{u} (mvPolynomialGrade V k)) [Module.Finite (MvPolynomial V k) M] :
    ∃ (I : Type u) (_ : Fintype I) (d : I → ℤ)
      (π : GradedModuleCat.free (mvPolynomialGrade V k) d ⟶ M),
      Function.Surjective π.hom ∧
      ∀ x, π.hom x = 0 →
        x ∈ (⨆ (i : ℤ) (_ : 0 < i), mvPolynomialGrade V k i) •
          (⊤ : Submodule k (GradedModuleCat.free (mvPolynomialGrade V k) d)) := by
  classical
  obtain ⟨I₀, hI₀fin, d₀, π₀, hπ₀⟩ :=
    GradedModuleCat.exists_finite_free_surjection M
  have : Fintype I₀ := Fintype.ofFinite I₀
  let b : ℤ := if h : Nonempty I₀ then Finset.univ.inf' Finset.univ_nonempty d₀ else 0
  have hbelow : ∀ p < b, M.grading.piece p = ⊥ := fun p hp ↦
    GradedModuleCat.piece_eq_bot_of_surjective π₀ hπ₀ p
      ((Submodule.eq_bot_iff _).mpr fun x hx ↦ by
        ext i : 1
        have hb : b ≤ d₀ i := by
          simp only [b, show Nonempty I₀ from ⟨i⟩, ↓reduceDIte]
          exact Finset.inf'_le d₀ (Finset.mem_univ i)
        have hxi := (GradedModuleCat.mem_free_piece_iff (mvPolynomialGrade V k) d₀ p x).mp hx i
        rwa [mvPolynomialGrade_of_neg V k (by omega), Submodule.mem_bot] at hxi)
  let Apos : Submodule k (MvPolynomial V k) := ⨆ (i : ℤ) (_ : 0 < i), mvPolynomialGrade V k i
  let posM : Submodule k M := Apos • (⊤ : Submodule k M)
  have hpos_hom : DirectSum.SetLike.IsHomogeneous M.grading.piece posM :=
    InternalGrading.isHomogeneous_positive_smul_top (mvPolynomialGrade V k)
  let Gspan : Submodule k M :=
    Submodule.span k (Set.range fun i : I₀ ↦ π₀.hom (GradedModuleCat.freeGenerator i))
  have hspan_k : ∀ y : M, y ∈ Gspan ⊔ posM := fun y ↦ by
    obtain ⟨x, rfl⟩ := hπ₀ y
    induction x using DirectSum.induction_on with
    | zero => simp
    | add u v hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
    | of i a =>
        have hhof : DirectSum.of (fun _ : I₀ ↦ MvPolynomial V k) i a =
            a • GradedModuleCat.freeGenerator (𝒜 := mvPolynomialGrade V k) (d := d₀) i := by
          rw [GradedModuleCat.freeGenerator_eq_lof, ← map_smul]; simp [DirectSum.lof_eq_of]
        rw [hhof, map_smul]
        set c : k := MvPolynomial.constantCoeff a
        have ha_eq : a • π₀.hom (GradedModuleCat.freeGenerator i) =
            c • π₀.hom (GradedModuleCat.freeGenerator i) +
              (a - MvPolynomial.C c) • π₀.hom (GradedModuleCat.freeGenerator i) := by
          conv_lhs => rw [show a = MvPolynomial.C c + (a - MvPolynomial.C c) by abel, add_smul]
          congr 1; exact algebraMap_smul (MvPolynomial V k) c _
        rw [ha_eq]
        exact Submodule.add_mem _
          (Submodule.mem_sup_left (Submodule.smul_mem _ c (Submodule.subset_span ⟨i, rfl⟩)))
          (Submodule.mem_sup_right (Submodule.smul_mem_smul (sub_C_constantCoeff_mem_pos a)
            Submodule.mem_top))
  let proj (p : ℤ) : M →ₗ[k] M.grading.piece p :=
    (DirectSum.component k ℤ (fun i ↦ M.grading.piece i) p).comp
      (DirectSum.decomposeLinearEquiv M.grading.piece).toLinearMap
  have hproj_apply : ∀ (p : ℤ) (u : M),
      (proj p u : M) = DirectSum.decompose M.grading.piece u p := fun _ _ ↦ rfl
  have hkill_off : ∀ p, p ∉ Finset.univ.image d₀ → M.grading.piece p ≤ posM := by
    intro p hp y hy
    obtain ⟨z, hz, w, hw, hzw⟩ := Submodule.mem_sup.mp (hspan_k y)
    have hdec := congrArg (fun u : M ↦ (proj p u : M)) hzw
    rw [map_add, Submodule.coe_add, hproj_apply p y,
      DirectSum.decompose_of_mem_same M.grading.piece hy] at hdec
    have hz0 : (proj p z : M) = 0 := by
      refine Submodule.span_induction (p := fun u _ ↦ (proj p u : M) = 0) ?_ (by simp)
        (fun u v _ _ hu hv ↦ by simp [hu, hv]) (fun c u _ hu ↦ by simp [hu]) hz
      rintro _ ⟨i, rfl⟩
      exact DirectSum.decompose_of_mem_ne M.grading.piece
        (GradedModuleCat.map_mem π₀ (GradedModuleCat.freeGenerator_mem_free_piece i))
        fun h ↦ hp (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h⟩)
    rw [hz0, zero_add] at hdec
    exact hdec ▸ hpos_hom p hw
  let S : Finset ℤ := Finset.univ.image d₀
  let Q (p : ℤ) := M.grading.piece p ⧸ posM.comap (M.grading.piece p).subtype
  have hQfin : ∀ p : S, Module.Finite k (Q p.val) := fun ⟨p, _⟩ ↦ by
    let f : (I₀ → k) →ₗ[k] Q p :=
      (Submodule.mkQ _).comp ((proj p).comp
        (Fintype.linearCombination k fun i : I₀ ↦ π₀.hom (GradedModuleCat.freeGenerator i)))
    refine Module.Finite.of_surjective f fun q ↦ ?_
    obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨z, hz, w, hw, hzw⟩ := Submodule.mem_sup.mp (hspan_k y)
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hz
    refine ⟨fun i ↦ c i, ?_⟩
    have hc_eq : (∑ i : I₀, c i • π₀.hom (GradedModuleCat.freeGenerator i)) =
        c.sum fun i r ↦ r • π₀.hom (GradedModuleCat.freeGenerator i) :=
      (Finsupp.sum_fintype c (fun i r ↦ r • π₀.hom (GradedModuleCat.freeGenerator i))
        fun _ ↦ zero_smul _ _).symm
    change Submodule.Quotient.mk (proj p (∑ i : I₀,
        c i • π₀.hom (GradedModuleCat.freeGenerator i))) = Submodule.Quotient.mk ⟨y, hy⟩
    rw [hc_eq, Submodule.Quotient.eq, Submodule.mem_comap, Submodule.subtype_apply,
      Submodule.coe_sub]
    have hdec := congrArg (fun u : M ↦ (proj p u : M)) hzw
    rw [map_add, Submodule.coe_add, hproj_apply p y,
      DirectSum.decompose_of_mem_same M.grading.piece hy] at hdec
    have hdiff : (proj p (c.sum fun i r ↦
        r • π₀.hom (GradedModuleCat.freeGenerator i)) : M) - y =
        -(proj p w : M) := by rw [← hdec]; abel
    rw [hdiff]; exact posM.neg_mem (hpos_hom p hw)
  let I : Type u := ULift.{u} (Σ p : S, Fin (Module.finrank k (Q p.val)))
  have : Fintype I := Fintype.ofEquiv _ Equiv.ulift.symm
  let d : I → ℤ := fun j ↦ j.down.1.val
  let B (p : S) : Module.Basis (Fin (Module.finrank k (Q p.val))) k (Q p.val) :=
    Module.finBasis k (Q p.val)
  choose liftQ hliftQ using fun (p : S) (r : Fin (Module.finrank k (Q p.val))) ↦
    Submodule.Quotient.mk_surjective (posM.comap (M.grading.piece p.val).subtype) (B p r)
  let xgen : ∀ j : I, M.grading.piece (d j) := fun j ↦ liftQ j.down.1 j.down.2
  let π : GradedModuleCat.free (mvPolynomialGrade V k) d ⟶ M := GradedModuleCat.freeLift xgen
  have hsurj : Function.Surjective π.hom := by
    rw [← LinearMap.range_eq_top]
    refine InternalGrading.eq_top_of_piece_le_sup_positive_smul_top (mvPolynomialGrade V k) _
      (LinearMap.IsHomogeneous.isHomogeneous_range π.isHomogeneous) b hbelow fun p y hy ↦ ?_
    by_cases hp : p ∈ S
    · let ps : S := ⟨p, hp⟩
      let q : Q p := Submodule.Quotient.mk ⟨y, hy⟩
      let coeffs := (B ps).repr q
      let zSub : M.grading.piece p := ∑ r : Fin (Module.finrank k (Q p)), coeffs r • liftQ ps r
      have hz_range : (zSub : M) ∈ LinearMap.range π.hom := by
        rw [Submodule.coe_sum]
        refine Submodule.sum_mem _ fun r _ ↦ ?_
        rw [SetLike.val_smul, ← algebraMap_smul (MvPolynomial V k) (coeffs r)]
        exact (LinearMap.range π.hom).smul_mem (MvPolynomial.C (coeffs r))
          ⟨GradedModuleCat.freeGenerator (ULift.up ⟨ps, r⟩),
            GradedModuleCat.freeLift_generator xgen (ULift.up ⟨ps, r⟩)⟩
      have hqeq : (Submodule.Quotient.mk zSub : Q p) = q := by
        change Submodule.mkQ _ zSub = q
        simp only [zSub, map_sum, map_smul, Submodule.mkQ_apply, hliftQ]; exact (B ps).sum_repr q
      exact Submodule.mem_sup.mpr ⟨zSub, hz_range, y - zSub,
        (Submodule.Quotient.eq (posM.comap (M.grading.piece p).subtype)).mp hqeq.symm, by abel⟩
    · exact Submodule.mem_sup_right (hkill_off p hp hy)
  have hmin : ∀ x, π.hom x = 0 →
      x ∈ Apos • (⊤ : Submodule k (GradedModuleCat.free (mvPolynomialGrade V k) d)) := by
    intro x hx
    let c : I → k := fun j ↦ MvPolynomial.constantCoeff (x j)
    let x₀ : GradedModuleCat.free (mvPolynomialGrade V k) d :=
      ∑ j : I, c j • GradedModuleCat.freeGenerator j
    have hdiff_pos : x - x₀ ∈ Apos •
        (⊤ : Submodule k (GradedModuleCat.free (mvPolynomialGrade V k) d)) := by
      have hxeq : ∀ y : GradedModuleCat.free (mvPolynomialGrade V k) d,
          y = ∑ j : I, y j • GradedModuleCat.freeGenerator j := fun y ↦ by
        induction y using DirectSum.induction_on with
        | zero => simp
        | add u v hu hv =>
            simp only [DirectSum.add_apply, add_smul, Finset.sum_add_distrib, ← hu, ← hv]
        | of i a =>
            symm; rw [Finset.sum_eq_single i]
            · rw [DirectSum.of_eq_same, GradedModuleCat.freeGenerator_eq_lof, ← map_smul]
              simp [DirectSum.lof_eq_of]
            · intro j _ hne
              rw [DirectSum.of_eq_of_ne (β := fun _ : I ↦ MvPolynomial V k) i j a hne, zero_smul]
            · intro h; exact absurd (Finset.mem_univ i) h
      have hdiff_eq : x - x₀ = ∑ j : I, (x j - MvPolynomial.C (c j)) •
          GradedModuleCat.freeGenerator (𝒜 := mvPolynomialGrade V k) (d := d) j := by
        conv_lhs => rw [hxeq x]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [sub_smul]; congr 1; exact (algebraMap_smul (MvPolynomial V k) (c j) _).symm
      rw [hdiff_eq]
      exact Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem_smul (sub_C_constantCoeff_mem_pos (x j)) Submodule.mem_top
    have hx₀_pos : π.hom x₀ ∈ posM := by
      have hmap : π.hom (x - x₀) ∈ posM :=
        Submodule.smul_induction_on hdiff_pos (fun a ha _ _ ↦ by
          rw [map_smul]; exact Submodule.smul_mem_smul ha Submodule.mem_top)
          (fun _ _ hu hv ↦ by rw [map_add]; exact posM.add_mem hu hv)
      rwa [map_sub, hx, zero_sub, neg_mem_iff] at hmap
    have hc_zero : ∀ j : I, c j = 0 := fun ⟨⟨ps, r⟩⟩ ↦ by
      have hdec_eq : proj ps.val (π.hom x₀) =
          ∑ r' : Fin (Module.finrank k (Q ps.val)), c (ULift.up ⟨ps, r'⟩) • liftQ ps r' := by
        apply Subtype.ext
        simp only [x₀, map_sum, LinearMap.map_smul_of_tower, Submodule.coe_sum, SetLike.val_smul]
        have hsum_eq : ∑ j : I,
              c j • (proj ps.val (π.hom (GradedModuleCat.freeGenerator j)) : M) =
            ∑ ps' : S, ∑ r' : Fin (Module.finrank k (Q ps'.val)),
              c (ULift.up ⟨ps', r'⟩) • (proj ps.val (liftQ ps' r' : M) : M) := by
          simp_rw [π, GradedModuleCat.freeLift_generator]
          rw [← Fintype.sum_equiv Equiv.ulift.symm _ _ (fun _ ↦ rfl), Fintype.sum_sigma]; rfl
        rw [hsum_eq, Finset.sum_eq_single ps]
        · exact Finset.sum_congr rfl fun r' _ ↦ by
            rw [hproj_apply, DirectSum.decompose_of_mem_same M.grading.piece (liftQ ps r').property]
        · intro ps' _ hne
          exact Finset.sum_eq_zero fun r' _ ↦ by
            rw [hproj_apply, DirectSum.decompose_of_mem_ne M.grading.piece (liftQ ps' r').property
              (fun h ↦ hne (Subtype.ext h)), smul_zero]
        · intro h; exact absurd (Finset.mem_univ ps) h
      have hmk0 : Submodule.mkQ (posM.comap (M.grading.piece ps.val).subtype)
          (proj ps.val (π.hom x₀)) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr (hpos_hom ps.val hx₀_pos)
      rw [hdec_eq, map_sum] at hmk0
      exact Fintype.linearIndependent_iff.mp (B ps).linearIndependent
        (fun r' ↦ c (ULift.up ⟨ps, r'⟩))
        (by simpa only [map_smul, Submodule.mkQ_apply, hliftQ] using hmk0) r
    have hx₀_zero : x₀ = 0 := Finset.sum_eq_zero fun j _ ↦ by rw [hc_zero j, zero_smul]
    rwa [hx₀_zero, sub_zero] at hdiff_pos
  exact ⟨I, inferInstance, d, π, hsurj, hmin⟩

/-- Every finitely generated graded `MvPolynomial V k`-module (`[Finite V]`, `[Field k]`) admits a
minimal graded projective resolution whose `n`-th term is explicitly a finite graded free module
`GradedModuleCat.free (mvPolynomialGrade V k) (d n)` with `[Fintype (I n)]`. -/
theorem exists_minimal_free_resolution [Finite V]
    (M : GradedModuleCat.{u} (mvPolynomialGrade V k)) [Module.Finite (MvPolynomial V k) M] :
    ∃ (I : ℕ → Type u) (_ : ∀ n, Fintype (I n)) (d : ∀ n, I n → ℤ)
      (r : GradedProjectiveResolution.{u, u, u, u} (mvPolynomialGrade V k) M.grading),
      r.IsMinimal ∧
        ∀ n, Nonempty (r.termObj n ≅ GradedModuleCat.free (mvPolynomialGrade V k) (d n)) := by
  classical
  have hcover : ∀ (N : GradedModuleCat.{u} (mvPolynomialGrade V k)),
      Module.Finite (MvPolynomial V k) N →
      ∃ (P : GradedModuleCat.{u} (mvPolynomialGrade V k)) (π : P ⟶ N),
        Module.Projective (MvPolynomial V k) P ∧ Function.Surjective π.hom ∧
        (∀ x, π.hom x = 0 →
          x ∈ (⨆ (i : ℤ) (_ : 0 < i), mvPolynomialGrade V k i) • (⊤ : Submodule k P)) ∧
        (∃ (J : Type u) (_ : Fintype J) (deg : J → ℤ),
          Nonempty (P ≅ GradedModuleCat.free (mvPolynomialGrade V k) deg)) ∧
        Module.Finite (MvPolynomial V k) (GradedModuleCat.kernelObj π) := fun N hN ↦ by
    obtain ⟨J, hJ, deg, π, hsurj, hmin⟩ := exists_minimal_free_surjection N
    have : Module.Finite (MvPolynomial V k) (GradedModuleCat.free (mvPolynomialGrade V k) deg) :=
      Module.Finite.instDirectSum _
    have : IsNoetherian (MvPolynomial V k) (GradedModuleCat.free (mvPolynomialGrade V k) deg) :=
      isNoetherian_of_isNoetherianRing_of_finite _ _
    exact ⟨GradedModuleCat.free (mvPolynomialGrade V k) deg, π,
      Module.Projective.directSum_iff.mpr fun _ ↦ inferInstance, hsurj, hmin,
      ⟨J, hJ, deg, ⟨Iso.refl _⟩⟩, Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)⟩
  obtain ⟨r, hr, hterms⟩ := GradedProjectiveResolution.exists_isMinimal_of_forall_cover
    (fun N ↦ Module.Finite (MvPolynomial V k) N)
    (fun P ↦ ∃ (J : Type u) (_ : Fintype J) (deg : J → ℤ),
      Nonempty (P ≅ GradedModuleCat.free (mvPolynomialGrade V k) deg))
    hcover M inferInstance
  choose I hI d hiso using hterms
  exact ⟨I, hI, d, r, hr, hiso⟩

/-- In a minimal graded free resolution of `M` over `MvPolynomial V k`, the graded Betti number
`polyBetti M n j` counts the basis generators in homological degree `n` of internal degree `j`. -/
theorem polyBetti_eq_card_of_minimal_free
    {M : GradedModuleCat.{u} (mvPolynomialGrade V k)}
    {r : GradedProjectiveResolution.{u, u, u, u} (mvPolynomialGrade V k) M.grading}
    (hr : r.IsMinimal) {n : ℕ} {I : Type u} [Fintype I] {d : I → ℤ}
    (e : r.termObj n ≅ GradedModuleCat.free (mvPolynomialGrade V k) d) (j : ℤ) :
    polyBetti M n j = (Finset.univ.filter fun i : I ↦ d i = j).card := by
  classical
  exact (extLinearEquivOfIso k (Iso.refl M)
    ((GradedModuleCat.shiftPowIso (mvPolynomialGrade V k) j).app (mvPolynomialResidueObj V k))
    n).finrank_eq.trans (hr.finrank_ext_shiftObj_of_iso_free_one e
      (N := mvPolynomialResidueObj V k) (fun _ hq ↦ mvPolynomialResidueObj_piece_eq_bot V k hq)
      (finrank_mvPolynomialResidueObj V k) j)

private theorem polyBetti_quotientIdealObj_zero [Finite V]
    {I : Ideal (MvPolynomial V k)} (hI : I.IsHomogeneous (mvPolynomialGrade V k))
    (hItop : I ≠ ⊤) (j : ℤ) :
    polyBetti (quotientIdealObj V k I hI) 0 j = if j = 0 then 1 else 0 := by
  have hS := idealShortComplex_shortExact I hI
  have hreg := polyBetti_regular (V := V) (k := k) 0 j
  simp only [true_and] at hreg
  let Y := ((GradedModuleCat.shift (mvPolynomialGrade V k)) ^ j).functor.obj
    (mvPolynomialResidueObj V k)
  have hfinReg : Module.Finite k (Ext.{u}
      (GradedModuleCat.regular (𝒜 := mvPolynomialGrade V k)) Y 0) :=
    ((GradedModuleCat.isGradedExtInternallyFinite_of_finite.{u}
      (GradedModuleCat.regular (𝒜 := mvPolynomialGrade V k))
      (mvPolynomialResidueObj V k)).finiteLaurentSupport 0).finiteDimensional j
  have hinj : Function.Injective
      (Ext.precompOfLinear (Ext.mk₀ (idealShortComplex I hI).g) k Y (zero_add 0)) := by
    have := hS.epi_g
    exact Ext.precomp_mk₀_injective_of_epi Y (idealShortComplex I hI).g
  by_cases hj : j = 0
  · subst hj
    simp only [↓reduceIte] at hreg ⊢
    have hle : polyBetti (quotientIdealObj V k I hI) 0 0 ≤ 1 :=
      (LinearMap.finrank_le_finrank_of_injective hinj).trans_eq hreg
    have hpos : 0 < polyBetti (quotientIdealObj V k I hI) 0 0 := by
      have hnt : Nontrivial (quotientIdealObj V k I hI ⟶ mvPolynomialResidueObj V k) := by
        have hleI : I ≤ idealOfVars V k := by
          classical
          intro f hf
          change f ∈ MvPolynomial.idealOfVars V k
          rw [← MvPolynomial.ker_constantCoeff, RingHom.mem_ker]
          let f0 : MvPolynomial V k := DirectSum.decompose (mvPolynomialGrade V k) f 0
          have hcc : MvPolynomial.constantCoeff f0 = MvPolynomial.constantCoeff f := by
            have hsum := DirectSum.sum_support_decompose (mvPolynomialGrade V k) f
            conv_rhs => rw [← hsum, map_sum]
            rw [Finset.sum_eq_single 0]
            · intro p _ hp0
              have hq0 : Ideal.Quotient.mk (idealOfVars V k)
                  (DirectSum.decompose (mvPolynomialGrade V k) f p : MvPolynomial V k) = 0 :=
                (Submodule.eq_bot_iff _).mp (mvPolynomialResidueObj_piece_eq_bot V k hp0) _
                  ((mem_quotientIdealGrading_piece_iff V k (isHomogeneous_idealOfVars V k)).mpr
                    ⟨_, (DirectSum.decompose (mvPolynomialGrade V k) f p).property, rfl⟩)
              exact RingHom.mem_ker.mp ((MvPolynomial.ker_constantCoeff (σ := V) (R := k)).symm ▸
                Ideal.Quotient.eq_zero_iff_mem.mp hq0)
            · intro h0
              have hz : DirectSum.decompose (mvPolynomialGrade V k) f 0 = 0 :=
                DFinsupp.notMem_support_iff.mp h0
              exact show MvPolynomial.constantCoeff f0 = 0 by simp [f0, hz]
          have hC : f0 = MvPolynomial.C (MvPolynomial.constantCoeff f) :=
            (congrArg Subtype.val ((mvPolynomialGradeZeroRingEquiv V k).left_inv
              ⟨f0, (DirectSum.decompose (mvPolynomialGrade V k) f 0).property⟩)).symm.trans (by
              change MvPolynomial.C (MvPolynomial.constantCoeff f0) = _; rw [hcc])
          exact by_contra fun hne ↦ hItop (Ideal.eq_top_of_isUnit_mem I (hC ▸ hI 0 hf)
            (IsUnit.map MvPolynomial.C (isUnit_iff_ne_zero.mpr hne)))
        let φ : quotientIdealObj V k I hI ⟶ mvPolynomialResidueObj V k :=
          GradedModuleCat.ofHom (Submodule.factor hleI)
            (LinearMap.isHomogeneous_def.mpr fun p y hy ↦ by
              rw [add_zero]
              obtain ⟨a, ha, rfl⟩ := (mem_quotientIdealGrading_piece_iff V k hI).mp hy
              exact (mem_quotientIdealGrading_piece_iff V k (isHomogeneous_idealOfVars V k)).mpr
                ⟨a, ha, rfl⟩)
        refine ⟨⟨φ, 0, fun h0 ↦ ?_⟩⟩
        have h1 : φ.hom (Ideal.Quotient.mk I 1) = (0 : MvPolynomial V k ⧸ idealOfVars V k) := by
          rw [h0]; rfl
        have h1' : Ideal.Quotient.mk (idealOfVars V k) (1 : MvPolynomial V k) = 0 := h1
        exact (idealOfVars_isMaximal V k).ne_top
          (Ideal.eq_top_of_isUnit_mem _ (Ideal.Quotient.eq_zero_iff_mem.mp h1') isUnit_one)
      let eIso : Y ≅ mvPolynomialResidueObj V k :=
        (GradedModuleCat.shiftPowIso (mvPolynomialGrade V k) 0).app
            (mvPolynomialResidueObj V k) ≪≫
          (GradedModuleCat.shiftFunctorZeroIso (mvPolynomialGrade V k)).app
            (mvPolynomialResidueObj V k)
      have hntExt : Nontrivial (Ext.{u} (quotientIdealObj V k I hI) Y 0) := by
        obtain ⟨φ, ψ, hne⟩ := hnt
        refine ⟨(Ext.linearEquiv₀ (R := k)).symm (φ ≫ eIso.inv),
          (Ext.linearEquiv₀ (R := k)).symm (ψ ≫ eIso.inv), fun h ↦ hne ?_⟩
        have h' := congrArg (fun f ↦ f ≫ eIso.hom)
          ((Ext.linearEquiv₀ (R := k)).symm.injective h)
        simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using h'
      exact Nat.pos_of_ne_zero fun h0 ↦
        not_subsingleton _ ((polyBetti_eq_zero_iff (quotientIdealObj V k I hI) 0 0).mp h0)
    omega
  · simp only [hj, ↓reduceIte] at hreg ⊢
    exact Nat.eq_zero_of_le_zero ((LinearMap.finrank_le_finrank_of_injective hinj).trans_eq hreg)

/-- **Homological shift of graded Betti numbers for a proper homogeneous ideal**:
for any proper homogeneous ideal `I ≠ ⊤` of `MvPolynomial V k` (`[Field k]`, `[Finite V]`),
`polyBetti (ofIdealObj V k I hI) i j = polyBetti (quotientIdealObj V k I hI) (i + 1) j`
for all `i : ℕ` and `j : ℤ`. -/
theorem polyBetti_ofIdealObj_eq_succ_quotient [Finite V]
    {I : Ideal (MvPolynomial V k)} (hI : I.IsHomogeneous (mvPolynomialGrade V k))
    (hItop : I ≠ ⊤) (i : ℕ) (j : ℤ) :
    polyBetti (ofIdealObj V k I hI) i j =
      polyBetti (quotientIdealObj V k I hI) (i + 1) j := by
  have hS : (idealShortComplex I hI).ShortExact := idealShortComplex_shortExact I hI
  have hProj : Projective (GradedModuleCat.regular (𝒜 := mvPolynomialGrade V k)) :=
    GradedModuleCat.projective_of_module_projective _
  let E := GradedModuleCat.shift (mvPolynomialGrade V k)
  let K := mvPolynomialResidueObj V k
  let Y := (E ^ j).functor.obj K
  cases i with
  | succ m =>
      let f : GradedExt.{u} E (ofIdealObj V k I hI) K (m + 1) j →ₗ[k]
          GradedExt.{u} E (quotientIdealObj V k I hI) K (m + 2) j :=
        Ext.precompOfLinear hS.extClass k Y (show 1 + (m + 1) = m + 2 by omega)
      have hbij : Function.Bijective f := precomp_extClass_bijective hS Y m
      exact (LinearEquiv.ofBijective f hbij).finrank_eq
  | zero =>
      let δ : Ext.{u} (ofIdealObj V k I hI) Y 0 →ₗ[k]
          Ext.{u} (quotientIdealObj V k I hI) Y 1 :=
        Ext.precompOfLinear hS.extClass k Y (show 1 + 0 = 1 by rfl)
      have hδ_surj : Function.Surjective δ := fun e ↦
        (exact_precomp₃ hS Y 0 1 rfl e).mp (Ext.eq_zero_of_projective _)
      have hδ_inj : Function.Injective δ := by
        by_cases hj : j = 0
        · subst hj
          let g0 : GradedExt.{u} E (quotientIdealObj V k I hI) K 0 0 →ₗ[k]
              GradedExt.{u} E (GradedModuleCat.regular (𝒜 := mvPolynomialGrade V k)) K 0 0 :=
            Ext.precompOfLinear (Ext.mk₀ (idealShortComplex I hI).g) k Y (zero_add 0)
          have hg0_inj : Function.Injective g0 := by
            have := hS.epi_g
            exact Ext.precomp_mk₀_injective_of_epi Y (idealShortComplex I hI).g
          have hfin0_cod : Module.Finite k
              (GradedExt.{u} E (GradedModuleCat.regular (𝒜 := mvPolynomialGrade V k)) K 0 0) :=
            ((GradedModuleCat.isGradedExtInternallyFinite_of_finite.{u}
              (GradedModuleCat.regular (𝒜 := mvPolynomialGrade V k))
              K).finiteLaurentSupport 0).finiteDimensional 0
          have hg0_surj : Function.Surjective g0 := by
            rw [← LinearMap.range_eq_top]
            refine Submodule.eq_top_of_finrank_eq ?_
            rw [LinearMap.finrank_range_of_inj hg0_inj]
            exact (polyBetti_quotientIdealObj_zero hI hItop 0).trans
              (polyBetti_regular (V := V) (k := k) 0 0).symm
          refine (injective_iff_map_eq_zero δ).mpr fun x hx ↦ ?_
          obtain ⟨y, hy⟩ := (exact_precomp₁ hS Y 0 1 rfl x).mp hx
          obtain ⟨z, rfl⟩ := hg0_surj y
          exact hy ▸ (exact_precomp hS Y 0 (g0 z)).mpr ⟨z, rfl⟩
        · have hsubReg : Subsingleton
              (Ext.{u} (GradedModuleCat.regular (𝒜 := mvPolynomialGrade V k)) Y 0) :=
            (polyBetti_eq_zero_iff
              (GradedModuleCat.regular (𝒜 := mvPolynomialGrade V k)) 0 j).mp
              (by simp [polyBetti_regular, hj])
          refine (injective_iff_map_eq_zero δ).mpr fun x hx ↦ ?_
          obtain ⟨y, hy⟩ := (exact_precomp₁ hS Y 0 1 rfl x).mp hx
          rw [← hy, Subsingleton.elim y 0, map_zero]
      exact (LinearEquiv.ofBijective δ ⟨hδ_inj, hδ_surj⟩).finrank_eq

end MinimalFreeResolution

/-! ### 4. Concrete `[Nontrivial]` witness on `MvPolynomial (Fin 2) ℚ` -/

section ConcreteWitness

attribute [local instance] mvPolynomialGradedAlgebra

/-- Concrete `[Nontrivial]` witness over `ℚ` verifying variable-swap invariance and
ideal-to-quotient Betti shifting on `MvPolynomial (Fin 2) ℚ` for `I = (X 0)` under
`Equiv.swap 0 1`. -/
theorem witness_minimalResolution_renameEquiv_finTwo_rat :
    let e : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
    let I : Ideal (MvPolynomial (Fin 2) ℚ) := Ideal.span {MvPolynomial.X (0 : Fin 2)}
    have hI : I.IsHomogeneous (mvPolynomialGrade (Fin 2) ℚ) :=
      Ideal.homogeneous_span _ _ (by rintro _ rfl; exact ⟨1, X_mem_mvPolynomialGrade_one _ _ 0⟩)
    polyBetti (ofIdealObj (Fin 2) ℚ I hI) 0 1 = 1 ∧
      polyBetti (quotientIdealObj (Fin 2) ℚ I hI) 1 1 = 1 ∧
      polyBetti (quotientIdealObj (Fin 2) ℚ (Ideal.map (MvPolynomial.rename e).toRingHom I)
        (isHomogeneous_map_rename e hI)) 1 1 = 1 ∧
      polyReg (ofIdealObj (Fin 2) ℚ (Ideal.map (MvPolynomial.rename e).toRingHom I)
        (isHomogeneous_map_rename e hI)) = 1 ∧
      polyPd (quotientIdealObj (Fin 2) ℚ (Ideal.map (MvPolynomial.rename e).toRingHom I)
        (isHomogeneous_map_rename e hI)) = 1 := by
  let e : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
  let I : Ideal (MvPolynomial (Fin 2) ℚ) := Ideal.span {MvPolynomial.X (0 : Fin 2)}
  have hI : I.IsHomogeneous (mvPolynomialGrade (Fin 2) ℚ) :=
    Ideal.homogeneous_span _ _ (by rintro _ rfl; exact ⟨1, X_mem_mvPolynomialGrade_one _ _ 0⟩)
  have hX0 : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ≠ 0 :=
    MvPolynomial.X_ne_zero 0
  have hIbot : I ≠ ⊥ := fun h ↦
    hX0 ((Submodule.eq_bot_iff _).mp h _ (Ideal.mem_span_singleton_self _))
  have hItop : I ≠ ⊤ := fun h ↦ by
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp
      (h ▸ Submodule.mem_top : (1 : MvPolynomial (Fin 2) ℚ) ∈ I)
    exact (one_ne_zero : (1 : ℚ) ≠ 0)
      (by simpa using (congrArg MvPolynomial.constantCoeff ha).symm)
  have hregI : polyReg (ofIdealObj (Fin 2) ℚ I hI) = 1 :=
    polyReg_ofIdealObj_span_singleton (X_mem_mvPolynomialGrade_one (Fin 2) ℚ 0) hX0 hI
  have hpdI : polyPd (ofIdealObj (Fin 2) ℚ I hI) = 0 :=
    polyPd_ofIdealObj_span_singleton (X_mem_mvPolynomialGrade_one (Fin 2) ℚ 0) hX0 hI
  have hpdQ : polyPd (quotientIdealObj (Fin 2) ℚ I hI) = 1 := by
    rw [← polyPd_ofIdealObj_add_one hI hIbot hItop, hpdI]; rfl
  have hbI01 : polyBetti (ofIdealObj (Fin 2) ℚ I hI) 0 1 = 1 := by
    have hiso : (GradedModuleCat.regular (𝒜 := mvPolynomialGrade (Fin 2) ℚ)).shiftObj 1 ≅
        ofIdealObj (Fin 2) ℚ I hI := by
      let g : (GradedModuleCat.regular (𝒜 := mvPolynomialGrade (Fin 2) ℚ)).shiftObj 1 ⟶
          ofIdealObj (Fin 2) ℚ I hI :=
        GradedModuleCat.ofHom
          { toFun := fun a ↦
              ⟨a * MvPolynomial.X 0, Ideal.mem_span_singleton'.mpr ⟨a, rfl⟩⟩
            map_add' := fun a b ↦ Subtype.ext (add_mul a b _)
            map_smul' := fun r a ↦ Subtype.ext (mul_assoc r a _) }
          (LinearMap.isHomogeneous_def.mpr fun p a ha ↦ by
            rw [add_zero, GradedModuleCat.mem_ofIdeal_piece_iff]
            rw [GradedModuleCat.mem_shiftObj_piece_iff,
              InternalGrading.ofDecomposition_piece] at ha
            simpa [sub_add_cancel] using
              SetLike.mul_mem_graded ha (X_mem_mvPolynomialGrade_one (Fin 2) ℚ 0))
      have : IsIso g := (GradedModuleCat.isIso_iff_bijective g).mpr
        ⟨fun _ _ hab ↦ mul_right_cancel₀ hX0 (congrArg Subtype.val hab),
          fun ⟨_, hy⟩ ↦
            let ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hy; ⟨a, Subtype.ext ha⟩⟩
      exact asIso g
    rw [← polyBetti_of_iso hiso, polyBetti_shiftObj, sub_self, polyBetti_regular]
    simp
  have hbQ11 : polyBetti (quotientIdealObj (Fin 2) ℚ I hI) 1 1 = 1 := by
    rw [← polyBetti_ofIdealObj_eq_succ_quotient hI hItop 0 1, hbI01]
  refine ⟨hbI01, hbQ11, ?_, ?_, ?_⟩
  · rw [polyBetti_quotientIdealObj_renameEquiv e I hI 1 1, hbQ11]
  · rw [polyReg_ofIdealObj_renameEquiv e I hI, hregI]
  · rw [polyPd_quotientIdealObj_renameEquiv e I hI, hpdQ]

end ConcreteWitness

end TauCeti
