module

public import PaperLib.Algebra.DifferentialGraded.Subalgebra.Truncation
public import PaperLib.RingTheory.DerivedMorita.KellerEquivalence
public import PaperLib.RingTheory.DerivedMorita.PerfectEquivalence
public import PaperLib.RingTheory.DerivedMorita.TiltingComplex.Invariants
public import PaperLib.RingTheory.DerivedMorita.TiltingComplex.Morita
public import PaperLib.RingTheory.Morita.BoundedFgDerived.Defs
public import PaperLib.RingTheory.Morita.TiltingComplex.Defs
public import TauCeti.CategoryTheory.DG.CochainComplex.Basic
public import TauCeti.CategoryTheory.DG.CochainComplex.HomotopyCategory
public import TauCeti.CategoryTheory.DG.EndAlgebra

/-!
# Tilting DG Endomorphism Model and Derived Tensor Equivalences

Given a commutative base ring `R₀ : Type u`, `R₀`-algebras `A, B : Type u`, a tilting complex
`T ∈ K^b(proj-B)`, and `φ₀ : A ≃ₐ[R₀] (End T)ᵐᵒᵖ`, this module builds Keller's nonpositive
truncated DG endomorphism algebra `Γ := τ_{≤ 0} DGEnd_{R₀}(P)` (`tiltingDGEnd`), the degree-`0`
algebra map `tiltingDGEndToEndAlgHom : Γ →ₐ[R₀] End T` inducing `H⁰(Γ) ≃ₗ[R₀] End T`, the DG
bimodules `tiltingBimoduleP` and `tiltingBimoduleA`, and their free-generator comparison lemmas.

## References

* Yanbo Li, Zeren Zheng, *Derivations and Hochschild cohomology of zigzag algebras*,
  arXiv:2303.00349 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
  CategoryTheory.Triangulated CochainComplex CochainComplex.HomComplex MulOpposite ZeroObject
open scoped DirectSum ModuleCat.Algebra

namespace TauCeti.DGTilting
open PaperLib.RingTheory.Morita

universe u w₁ w₂

/-! ### Section 1: Representative Complex and Truncated DG Endomorphism Algebra -/

section TiltingDGA

attribute [local implicit_reducible] ForgetEnrichment dgClosedToHomotopy
  DGHomotopyCategory.of DGHomotopyCategory.underlying

variable {R₀ : Type u} [CommRing R₀] {B : Type u} [Ring B] [Algebra R₀ B]

/-- The bounded cochain complex of finitely generated projective `B`-modules representing `T`. -/
noncomputable def tiltingRepComplex
    (T : HomotopyCategory.Bounded (finiteProjectiveModules B).FullSubcategory) :
    CochainComplex (ModuleCat.{u} B) ℤ :=
  ((finiteProjectiveModules B).ι.mapHomologicalComplex (.up ℤ)).obj
    (HomotopyCategory.Bounded.rep T)

/-- Canonical homotopy-category isomorphism identifying `Q.obj (tiltingRepComplex T)` with the image
of `T` in `K(Mod-B)`. -/
noncomputable def tiltingRepHomotopyIso
    (T : HomotopyCategory.Bounded (finiteProjectiveModules B).FullSubcategory) :
    (HomotopyCategory.quotient (ModuleCat.{u} B) (.up ℤ)).obj (tiltingRepComplex T) ≅
      ((finiteProjectiveModules B).ι.mapHomotopyCategoryBounded ⋙
        HomotopyCategory.Bounded.ι (ModuleCat.{u} B)).obj T :=
  (((finiteProjectiveModules B).ι.mapHomotopyCategoryFactors (.up ℤ)).symm.app _) ≪≫
    ((finiteProjectiveModules B).ι.mapHomotopyCategory (.up ℤ)).mapIso
      (eqToIso (HomotopyCategory.Bounded.quotient_obj_rep T)) ≪≫
    (finiteProjectiveModules B).ι.mapHomotopyCategoryBoundedCompι.symm.app T

/-- Canonical derived-category isomorphism identifying `DerivedCategory.Q.obj (tiltingRepComplex T)`
with `(boundedProjectiveToDerived B).obj T`. -/
noncomputable def tiltingRepDerivedIso [HasDerivedCategory.{w₂} (ModuleCat.{u} B)]
    (T : HomotopyCategory.Bounded (finiteProjectiveModules B).FullSubcategory) :
    DerivedCategory.Q.obj (tiltingRepComplex T) ≅ (boundedProjectiveToDerived B).obj T :=
  (DerivedCategory.quotientCompQhIso (ModuleCat.{u} B)).symm.app (tiltingRepComplex T) ≪≫
    DerivedCategory.Qh.mapIso (tiltingRepHomotopyIso T)

/-- Homogeneous projection of `x : DGEnd R₀ P` onto degree `p` recovers `lof p (x p)`. -/
theorem dgEnd_proj_eq_lof (P : CochainComplex (ModuleCat.{u} B) ℤ) (p : ℤ) (x : DGEnd R₀ P) :
    GradedRing.proj (DGEnd.grading R₀ P) p x =
      DirectSum.lof R₀ ℤ (fun n ↦ DGHom R₀ n P P) p (x p) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of q f =>
    rw [← DirectSum.lof_eq_of R₀, GradedRing.proj_apply]
    by_cases hqp : q = p
    · subst hqp
      rw [DirectSum.decompose_of_mem_same (DGEnd.grading R₀ P) (DGEnd.lof_mem_grading f),
        DirectSum.lof_eq_of, DirectSum.of_eq_same, DirectSum.lof_eq_of]
    · rw [DirectSum.decompose_of_mem_ne (DGEnd.grading R₀ P) (DGEnd.lof_mem_grading f) hqp,
        DirectSum.lof_eq_of, DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hqp),
        map_zero]
  | add x₁ x₂ h₁ h₂ =>
    rw [map_add, DirectSum.add_apply, map_add, h₁, h₂]

/-- For a pretilting complex `T`, the DG endomorphism algebra `DGEnd R₀ (tiltingRepComplex T)` has
vanishing cohomology in every nonzero degree. -/
theorem cohomologyGrading_dgEnd_eq_bot_of_ne_zero
    (T : HomotopyCategory.Bounded (finiteProjectiveModules B).FullSubcategory)
    (hT : IsPretilting T) {p : ℤ} (hp : p ≠ 0) :
    (DGEnd.isDGAlgebra (R := R₀) (X := tiltingRepComplex T)).cohomologyGrading p = ⊥ := by
  let P := tiltingRepComplex T
  let hE := DGEnd.isDGAlgebra (R := R₀) (X := P)
  rw [Submodule.eq_bot_iff]
  intro c hc
  obtain ⟨z, hz_deg, rfl⟩ := hE.mem_cohomologyGrading.mp hc
  rw [hE.quotientMk_eq_zero_iff, hE.mem_boundaries]
  obtain ⟨f, hf_eq⟩ := DGEnd.mem_grading_iff.mp hz_deg
  have hdz : DGEnd.differential R₀ P (z : DGEnd R₀ P) = 0 := hE.mem_cycles.mp z.property
  rw [← hf_eq, DGEnd.differential_lof] at hdz
  have hδf : δ p (p + 1) (f : Cochain P P p) = 0 := by
    have h0 := congrArg (fun u : DGEnd R₀ P ↦ u (p + 1)) hdz
    rw [DirectSum.lof_eq_of, DirectSum.of_eq_same, DirectSum.zero_apply] at h0
    exact (dgDifferential_linearHomComplex R₀ p f).symm.trans h0
  let zc : Cocycle P P p := Cocycle.mk f (p + 1) rfl hδf
  let g : P ⟶ P⟦p⟧ := Cocycle.equivHomShift.symm zc
  let Q₀ := HomotopyCategory.quotient (ModuleCat.{u} B) (.up ℤ)
  let Emb := (finiteProjectiveModules B).ι.mapHomotopyCategoryBounded ⋙
    HomotopyCategory.Bounded.ι (ModuleCat.{u} B)
  have : Emb.Full :=
    Functor.Full.of_iso (finiteProjectiveModules B).ι.mapHomotopyCategoryBoundedCompι.symm
  have : Emb.Faithful :=
    Functor.Faithful.of_iso (finiteProjectiveModules B).ι.mapHomotopyCategoryBoundedCompι.symm
  have hPreEmb : IsPretilting (Emb.obj T) := (isPretilting_map_iff Emb T).mpr hT
  have hPreP : IsPretilting (Q₀.obj P) :=
    (isPretilting_iff_of_iso (tiltingRepHomotopyIso T)).mpr hPreEmb
  have hQg : Q₀.map g = 0 := by
    have h0 := hPreP p hp (Q₀.map g ≫ (Q₀.commShiftIso p).hom.app P)
    rwa [← cancel_mono ((Q₀.commShiftIso p).hom.app P), zero_comp]
  have hH : Homotopy g 0 := HomotopyCategory.homotopyOfEq g 0 (hQg.trans (Q₀.map_zero _ _).symm)
  obtain ⟨h, hh⟩ := Cochain.equivHomotopy g 0 hH
  have hδh : δ (-1) 0 h = Cochain.ofHom g := by
    simpa only [Cochain.ofHom_zero, add_zero] using hh.symm
  have hShift : Cochain.ofHom g = (f : Cochain P P p).rightShift p 0 (zero_add p) := by
    change Cochain.ofHom (Cocycle.equivHomShift.symm zc) = _
    rw [Cocycle.equivHomShift_symm_apply]
    exact Cocycle.cochain_ofHom_homOf_eq_coe _
  let k : DGHom R₀ (p - 1) P P := p.negOnePow • h.rightUnshift (p - 1) (by omega)
  refine ⟨DirectSum.lof R₀ ℤ (fun n ↦ DGHom R₀ n P P) (p - 1) k, ?_⟩
  rw [DGEnd.differential_lof, ← hf_eq]
  have hstep : dgDifferential R₀ (p - 1) k =
      ((dgHomComplex R₀ P P).XIsoOfEq (sub_add_cancel p 1)).inv f := by
    rw [dgDifferential_linearHomComplex]
    change δ (p - 1) ((p - 1) + 1) (k : Cochain P P (p - 1)) = _
    apply Cochain.ext; intro i j hij
    have h1 : ∀ (m : ℤ) (hm : m = p) (hij' : i + m = j),
        (δ (p - 1) m (k : Cochain P P (p - 1))).v i j hij' =
          (δ (p - 1) p (k : Cochain P P (p - 1))).v i j (hm ▸ hij') := fun m hm hij' ↦ by
      subst hm; rfl
    rw [h1 ((p - 1) + 1) (sub_add_cancel p 1) hij]
    have h2 : δ (p - 1) p (k : Cochain P P (p - 1)) = f := by
      change δ (p - 1) p (p.negOnePow • h.rightUnshift (p - 1) (by omega)) = f
      rw [δ_units_smul, Cochain.δ_rightUnshift h (p - 1) (by omega) p 0 (zero_add p),
        smul_smul, Int.units_mul_self, one_smul, hδh, hShift,
        Cochain.rightUnshift_rightShift]
    rw [h2]
    exact (xIsoOfEq_hom_v R₀ (sub_add_cancel p 1).symm f i j hij).symm
  have heq : DirectSum.lof R₀ ℤ (fun n ↦ DGHom R₀ n P P) ((p - 1) + 1)
      (dgDifferential R₀ (p - 1) k) =
      DirectSum.lof R₀ ℤ (fun n ↦ DGHom R₀ n P P) p f := by
    have hp1 : (p - 1) + 1 = p := sub_add_cancel p 1
    ext q
    by_cases hqp : q = p
    · subst hqp
      rw [DirectSum.lof_eq_of, DirectSum.lof_eq_of, DirectSum.of_eq_same]
      have hsub : ∀ (m : ℤ) (hm : m = q) (u : DGHom R₀ m P P),
          DirectSum.of (fun n ↦ DGHom R₀ n P P) m u q =
            ((dgHomComplex R₀ P P).XIsoOfEq hm).hom u := by
        intro m hm u; subst hm; rw [DirectSum.of_eq_same]; rfl
      rw [hsub ((q - 1) + 1) hp1 (dgDifferential R₀ (q - 1) k), hstep]
      exact LinearMap.congr_fun
        (ModuleCat.hom_ext_iff.mp ((dgHomComplex R₀ P P).XIsoOfEq hp1).inv_hom_id) f
    · rw [DirectSum.lof_eq_of, DirectSum.lof_eq_of,
        DirectSum.of_eq_of_ne _ _ _ (by omega), DirectSum.of_eq_of_ne _ _ _ hqp]
  exact heq

variable (R₀) in
/-- Good nonpositive cochain truncation `Γ = τ_{≤ 0} DGEnd_{R₀}(P)` of the tilting endomorphism
DG algebra. -/
noncomputable def tiltingDGEnd
    (T : HomotopyCategory.Bounded (finiteProjectiveModules B).FullSubcategory) :
    Subalgebra R₀ (DGEnd R₀ (tiltingRepComplex T)) :=
  (DGEnd.isDGAlgebra (R := R₀) (X := tiltingRepComplex T)).goodTruncation

/-- `tiltingDGEnd R₀ T` is a DG subalgebra of `DGEnd R₀ (tiltingRepComplex T)`. -/
instance instIsDGSubalgebraTiltingDGEnd
    (T : HomotopyCategory.Bounded (finiteProjectiveModules B).FullSubcategory) :
    IsDGSubalgebra (DGEnd.grading R₀ (tiltingRepComplex T))
      (DGEnd.differential R₀ (tiltingRepComplex T)) (tiltingDGEnd R₀ T) :=
  (DGEnd.isDGAlgebra (R := R₀) (X := tiltingRepComplex T)).isDGSubalgebra_goodTruncation

/-- Inherited `ℤ`-grading on `tiltingDGEnd R₀ T`. -/
noncomputable instance instGradedAlgebraTiltingDGEnd
    (T : HomotopyCategory.Bounded (finiteProjectiveModules B).FullSubcategory) :
    GradedAlgebra ((tiltingDGEnd R₀ T).grading (DGEnd.grading R₀ (tiltingRepComplex T))) :=
  (DGEnd.isDGAlgebra (R := R₀) (X := tiltingRepComplex T)).instGradedAlgebraGoodTruncation

variable (R₀) in
/-- Restricted differential on `tiltingDGEnd R₀ T`. -/
noncomputable def tiltingDGEndDiff
    (T : HomotopyCategory.Bounded (finiteProjectiveModules B).FullSubcategory) :
    tiltingDGEnd R₀ T →ₗ[R₀] tiltingDGEnd R₀ T :=
  IsDGSubalgebra.restrictDifferential
    (𝒜 := DGEnd.grading R₀ (tiltingRepComplex T))
    (d := DGEnd.differential R₀ (tiltingRepComplex T))
    (tiltingDGEnd R₀ T)

variable (R₀) in
/-- Differential graded `R₀`-algebra structure on `tiltingDGEnd R₀ T`. -/
theorem tiltingDGEnd_isDGAlgebra
    (T : HomotopyCategory.Bounded (finiteProjectiveModules B).FullSubcategory) :
    IsDGAlgebra ((tiltingDGEnd R₀ T).grading (DGEnd.grading R₀ (tiltingRepComplex T)))
      (tiltingDGEndDiff R₀ T) :=
  (DGEnd.isDGAlgebra (R := R₀) (X := tiltingRepComplex T)).isDGAlgebra_goodTruncation

private theorem cohomologyGrading_goodTruncation_eq_bot_of_eq_bot
    {E : Type u} [Ring E] [Algebra R₀ E] {ℰ : ℤ → Submodule R₀ E} [GradedAlgebra ℰ]
    {dE : E →ₗ[R₀] E} (hE : IsDGAlgebra ℰ dE) {p : ℤ} (hp : p ≠ 0)
    (hbot : hE.cohomologyGrading p = ⊥) :
    hE.isDGAlgebra_goodTruncation.cohomologyGrading p = ⊥ := by
  rcases lt_or_gt_of_ne hp with _ | hp_pos
  · rw [Submodule.eq_bot_iff]
    intro c hc
    have hmap : hE.goodTruncationIncl.cohomologyMap c ∈ hE.cohomologyGrading p :=
      GradedFunLike.map_mem hE.goodTruncationIncl.cohomologyMap hc
    rw [hbot, Submodule.mem_bot] at hmap
    exact hE.cohomologyMap_goodTruncationIncl_injective (hmap.trans (map_zero _).symm)
  · exact hE.cohomologyGrading_goodTruncation_eq_bot_of_pos hp_pos

/-- For a pretilting complex `T`, the truncated DG algebra `tiltingDGEnd R₀ T` has vanishing
cohomology in every nonzero degree. -/
theorem cohomologyGrading_tiltingDGEnd_eq_bot_of_ne_zero
    (T : HomotopyCategory.Bounded (finiteProjectiveModules B).FullSubcategory)
    (hT : IsPretilting T) {p : ℤ} (hp : p ≠ 0) :
    (tiltingDGEnd_isDGAlgebra R₀ T).cohomologyGrading p = ⊥ :=
  cohomologyGrading_goodTruncation_eq_bot_of_eq_bot
    (DGEnd.isDGAlgebra (R := R₀) (X := tiltingRepComplex T)) hp
    (cohomologyGrading_dgEnd_eq_bot_of_ne_zero T hT hp)

/-- Elements of `tiltingDGEnd R₀ T` vanish in all strictly positive degrees. -/
theorem tiltingDGEnd_coeff_eq_zero_of_pos
    {T : HomotopyCategory.Bounded (finiteProjectiveModules B).FullSubcategory}
    (γ : tiltingDGEnd R₀ T) {p : ℤ} (hp : 0 < p) :
    (γ : DGEnd R₀ (tiltingRepComplex T)) p = 0 := by
  have hproj :=
    ((DGEnd.isDGAlgebra (R := R₀) (X :=
        tiltingRepComplex T)).mem_goodTruncation_iff.mp γ.property).2 p hp
  rw [dgEnd_proj_eq_lof] at hproj
  have h := congrArg (fun u : DGEnd R₀ (tiltingRepComplex T) ↦ u p) hproj
  simpa [DirectSum.lof_eq_of, DirectSum.of_eq_same] using h

/-- The degree-`0` component of any element of `tiltingDGEnd R₀ T` is a DG cycle. -/
theorem tiltingDGEnd_coeff_zero_mem_dgCycles
    {T : HomotopyCategory.Bounded (finiteProjectiveModules B).FullSubcategory}
    (γ : tiltingDGEnd R₀ T) :
    (γ : DGEnd R₀ (tiltingRepComplex T)) 0 ∈
      dgCycles R₀ (tiltingRepComplex T) (tiltingRepComplex T) := by
  rw [mem_dgCycles]
  have h0 :=
    ((DGEnd.isDGAlgebra (R := R₀) (X :=
        tiltingRepComplex T)).mem_goodTruncation_iff.mp γ.property).1
  rw [dgEnd_proj_eq_lof, DGEnd.differential_lof] at h0
  have h := congrArg (fun u : DGEnd R₀ (tiltingRepComplex T) ↦ u (0 + 1)) h0
  simpa [DirectSum.lof_eq_of, DirectSum.of_eq_same] using h

/-- The cochain endomorphism of `tiltingRepComplex T` extracted from the degree-`0` component of
`γ : tiltingDGEnd R₀ T`. -/
noncomputable def tiltingDGEndDegreeZeroHom
    {T : HomotopyCategory.Bounded (finiteProjectiveModules B).FullSubcategory}
    (γ : tiltingDGEnd R₀ T) : tiltingRepComplex T ⟶ tiltingRepComplex T :=
  (cochainHomLinearEquivDGCycles R₀ (tiltingRepComplex T) (tiltingRepComplex T)).symm
    ⟨(γ : DGEnd R₀ (tiltingRepComplex T)) 0, tiltingDGEnd_coeff_zero_mem_dgCycles γ⟩

/-- Degree-`0` cochain extraction as an `R₀`-algebra map `Γ →ₐ[R₀] End (tiltingRepComplex T)`. -/
noncomputable def tiltingDGEndToCochainEndAlgHom
    (T : HomotopyCategory.Bounded (finiteProjectiveModules B).FullSubcategory) :
    tiltingDGEnd R₀ T →ₐ[R₀] End (tiltingRepComplex T) where
  toFun γ := End.of (tiltingDGEndDegreeZeroHom γ)
  map_one' := by
    apply End.ext
    change tiltingDGEndDegreeZeroHom (1 : tiltingDGEnd R₀ T) = 𝟙 (tiltingRepComplex T)
    apply (cochainHomLinearEquivDGCycles R₀ (tiltingRepComplex T) (tiltingRepComplex T)).injective
    apply Subtype.ext
    rw [tiltingDGEndDegreeZeroHom, LinearEquiv.apply_symm_apply,
      cochainHomLinearEquivDGCycles_id]
    change ((1 : DGEnd R₀ (tiltingRepComplex T)) 0) = dgId R₀ (tiltingRepComplex T)
    rw [DGEnd.one_def, DirectSum.lof_eq_of, DirectSum.of_eq_same]
  map_mul' γ₁ γ₂ := by
    apply End.ext
    change tiltingDGEndDegreeZeroHom (γ₁ * γ₂) =
      tiltingDGEndDegreeZeroHom γ₂ ≫ tiltingDGEndDegreeZeroHom γ₁
    apply (cochainHomLinearEquivDGCycles R₀ (tiltingRepComplex T) (tiltingRepComplex T)).injective
    apply Subtype.ext
    rw [tiltingDGEndDegreeZeroHom, LinearEquiv.apply_symm_apply,
      cochainHomLinearEquivDGCycles_apply_coe R₀, ← dgCompZero_ofHom R₀,
      ← cochainHomLinearEquivDGCycles_apply_coe R₀, ← cochainHomLinearEquivDGCycles_apply_coe R₀,
      tiltingDGEndDegreeZeroHom, tiltingDGEndDegreeZeroHom,
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    change ((γ₁ : DGEnd R₀ (tiltingRepComplex T)) * (γ₂ : DGEnd R₀ (tiltingRepComplex T))) 0 =
      dgCompZero R₀ ((γ₂ : DGEnd R₀ (tiltingRepComplex T)) 0)
        ((γ₁ : DGEnd R₀ (tiltingRepComplex T)) 0)
    classical
    let P := tiltingRepComplex T
    have hmul : ∀ (x y : DGEnd R₀ P),
        (∀ p > 0, x p = 0) → (∀ q > 0, y q = 0) →
        (x * y) 0 = dgCompZero R₀ (y 0) (x 0) := by
      intro x y hx hy
      have hdecomp : ∀ u : DGEnd R₀ P,
          u = ∑ n ∈ u.support, DirectSum.lof R₀ ℤ (fun k ↦ DGHom R₀ k P P) n (u n) := fun u ↦ by
        simpa only [DirectSum.lof_eq_of] using (DirectSum.sum_support_of u).symm
      conv_lhs => rw [hdecomp x, hdecomp y, Finset.sum_mul]
      simp only [Finset.mul_sum, DirectSum.sum_apply]
      have hterm : ∀ i ∈ x.support, ∀ j ∈ y.support,
          (DirectSum.lof R₀ ℤ (fun k ↦ DGHom R₀ k P P) i (x i) *
            DirectSum.lof R₀ ℤ (fun k ↦ DGHom R₀ k P P) j (y j)) 0 =
            if i = 0 ∧ j = 0 then dgCompZero R₀ (y 0) (x 0) else 0 := by
        intro i hi j hj
        have hi0 : i ≤ 0 := le_of_not_gt fun hpos ↦ (DFinsupp.mem_support_iff.mp hi) (hx i hpos)
        have hj0 : j ≤ 0 := le_of_not_gt fun hpos ↦ (DFinsupp.mem_support_iff.mp hj) (hy j hpos)
        rw [DGEnd.lof_mul_lof (x i) (y j) rfl, DirectSum.lof_eq_of]
        by_cases hij : j + i = 0
        · have hi' : i = 0 := by omega
          have hj' : j = 0 := by omega
          subst hi'; subst hj'
          simp [DirectSum.of_eq_same, dgCompZero_def]
        · have hnot : ¬ (i = 0 ∧ j = 0) := fun ⟨h1, h2⟩ ↦ hij (by omega)
          simp only [hnot, ↓reduceIte, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hij)]
      have hsum :
          ∑ i ∈ x.support, ∑ j ∈ y.support,
            (DirectSum.lof R₀ ℤ (fun k ↦ DGHom R₀ k P P) i (x i) *
              DirectSum.lof R₀ ℤ (fun k ↦ DGHom R₀ k P P) j (y j)) 0 =
          ∑ i ∈ x.support, ∑ j ∈ y.support,
            if i = 0 ∧ j = 0 then dgCompZero R₀ (y 0) (x 0) else 0 :=
        Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ hterm i hi j hj
      rw [hsum]
      by_cases hx0 : (0 : ℤ) ∈ x.support
      · rw [Finset.sum_eq_single 0]
        · by_cases hy0 : (0 : ℤ) ∈ y.support
          · rw [Finset.sum_eq_single 0]
            · simp
            · intro j _ hj; simp [hj]
            · intro h; exact absurd hy0 h
          · have hyz : y 0 = 0 := DFinsupp.notMem_support_iff.mp hy0
            rw [hyz, dgCompZero_def, zero_dgComp]
            exact Finset.sum_eq_zero fun j hj ↦ by
              have : j ≠ 0 := fun h0 ↦ hy0 (h0 ▸ hj)
              simp [this]
        · intro i _ hi
          exact Finset.sum_eq_zero fun j _ ↦ by simp [hi]
        · intro h; exact absurd hx0 h
      · have hxz : x 0 = 0 := DFinsupp.notMem_support_iff.mp hx0
        rw [hxz, dgCompZero_def, dgComp_zero]
        exact Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j _ ↦ by
          have : i ≠ 0 := fun h0 ↦ hx0 (h0 ▸ hi)
          simp [this]
    exact hmul γ₁.val γ₂.val (fun p hp ↦ tiltingDGEnd_coeff_eq_zero_of_pos γ₁ hp)
      (fun q hq ↦ tiltingDGEnd_coeff_eq_zero_of_pos γ₂ hq)
  map_zero' := by
    apply End.ext
    change tiltingDGEndDegreeZeroHom (0 : tiltingDGEnd R₀ T) = 0
    apply (cochainHomLinearEquivDGCycles R₀ (tiltingRepComplex T) (tiltingRepComplex T)).injective
    apply Subtype.ext
    rw [tiltingDGEndDegreeZeroHom, LinearEquiv.apply_symm_apply, map_zero]
    rfl
  map_add' γ₁ γ₂ := by
    apply End.ext
    change tiltingDGEndDegreeZeroHom (γ₁ + γ₂) =
      tiltingDGEndDegreeZeroHom γ₁ + tiltingDGEndDegreeZeroHom γ₂
    apply (cochainHomLinearEquivDGCycles R₀ (tiltingRepComplex T) (tiltingRepComplex T)).injective
    apply Subtype.ext
    rw [tiltingDGEndDegreeZeroHom, LinearEquiv.apply_symm_apply, map_add,
      tiltingDGEndDegreeZeroHom, tiltingDGEndDegreeZeroHom,
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    rfl
  commutes' r := by
    apply End.ext
    change tiltingDGEndDegreeZeroHom (algebraMap R₀ (tiltingDGEnd R₀ T) r) =
      (algebraMap R₀ (End (tiltingRepComplex T)) r).asHom
    rw [Algebra.algebraMap_eq_smul_one (A := End (tiltingRepComplex T)),
      End.smul_asHom, End.one_asHom]
    apply (cochainHomLinearEquivDGCycles R₀ (tiltingRepComplex T) (tiltingRepComplex T)).injective
    apply Subtype.ext
    rw [tiltingDGEndDegreeZeroHom, LinearEquiv.apply_symm_apply, map_smul,
      Submodule.coe_smul, cochainHomLinearEquivDGCycles_id]
    change ((algebraMap R₀ (DGEnd R₀ (tiltingRepComplex T)) r) 0) =
      r • dgId R₀ (tiltingRepComplex T)
    rw [DGEnd.algebraMap_apply, DirectSum.lof_eq_of, DirectSum.of_eq_same]

variable (R₀) in
/-- Canonical `R₀`-algebra homomorphism `tiltingDGEnd R₀ T →ₐ[R₀] End T` passing through
degree-`0` cochain extraction, homotopy quotient, and `tiltingRepHomotopyIso T`. -/
noncomputable def tiltingDGEndToEndAlgHom
    (T : HomotopyCategory.Bounded (finiteProjectiveModules B).FullSubcategory) :
    tiltingDGEnd R₀ T →ₐ[R₀] End T :=
  let Emb := (finiteProjectiveModules B).ι.mapHomotopyCategoryBounded ⋙
    HomotopyCategory.Bounded.ι (ModuleCat.{u} B)
  have : Emb.Full :=
    Functor.Full.of_iso (finiteProjectiveModules B).ι.mapHomotopyCategoryBoundedCompι.symm
  have : Emb.Faithful :=
    Functor.Faithful.of_iso (finiteProjectiveModules B).ι.mapHomotopyCategoryBoundedCompι.symm
  have : Emb.Linear R₀ := inferInstance
  let eEnd : End T ≃ₐ[R₀] End (Emb.obj T) :=
    AlgEquiv.ofBijective (Emb.mapEndAlgHom R₀ T)
      ((Emb.mapEndAlgHom_bijective_iff R₀ T).mpr ⟨Emb.map_injective, Emb.map_surjective⟩)
  let eIso : End ((HomotopyCategory.quotient (ModuleCat.{u} B) (.up ℤ)).obj
      (tiltingRepComplex T)) ≃ₐ[R₀] End (Emb.obj T) :=
    { toFun := fun f ↦ End.of ((tiltingRepHomotopyIso T).inv ≫ f.asHom ≫
        (tiltingRepHomotopyIso T).hom)
      invFun := fun g ↦ End.of ((tiltingRepHomotopyIso T).hom ≫ g.asHom ≫
        (tiltingRepHomotopyIso T).inv)
      left_inv := fun f ↦ End.ext (by simp)
      right_inv := fun g ↦ End.ext (by simp)
      map_mul' := fun f g ↦ End.ext (by simp)
      map_add' := fun f g ↦ End.ext (by simp)
      map_smul' := fun r f ↦ End.ext (by simp) }
  eEnd.symm.toAlgHom.comp (eIso.toAlgHom.comp
    (((HomotopyCategory.quotient (ModuleCat.{u} B) (.up ℤ)).mapEndAlgHom R₀
      (tiltingRepComplex T)).comp (tiltingDGEndToCochainEndAlgHom T)))

/-- Image of `tiltingDGEndToEndAlgHom R₀ T γ` under the full embedding into `K(Mod-B)`. -/
private theorem emb_map_tiltingDGEndToEndAlgHom
    (T : HomotopyCategory.Bounded (finiteProjectiveModules B).FullSubcategory)
    (γ : tiltingDGEnd R₀ T) :
    ((finiteProjectiveModules B).ι.mapHomotopyCategoryBounded ⋙
        HomotopyCategory.Bounded.ι (ModuleCat.{u} B)).map (tiltingDGEndToEndAlgHom R₀ T γ).asHom =
      (tiltingRepHomotopyIso T).inv ≫
        (HomotopyCategory.quotient (ModuleCat.{u} B) (.up ℤ)).map
          (tiltingDGEndDegreeZeroHom γ) ≫
        (tiltingRepHomotopyIso T).hom := by
  let Emb := (finiteProjectiveModules B).ι.mapHomotopyCategoryBounded ⋙
    HomotopyCategory.Bounded.ι (ModuleCat.{u} B)
  have : Emb.Full :=
    Functor.Full.of_iso (finiteProjectiveModules B).ι.mapHomotopyCategoryBoundedCompι.symm
  have : Emb.Faithful :=
    Functor.Faithful.of_iso (finiteProjectiveModules B).ι.mapHomotopyCategoryBoundedCompι.symm
  have : Emb.Linear R₀ := inferInstance
  let eEnd : End T ≃ₐ[R₀] End (Emb.obj T) :=
    AlgEquiv.ofBijective (Emb.mapEndAlgHom R₀ T)
      ((Emb.mapEndAlgHom_bijective_iff R₀ T).mpr ⟨Emb.map_injective, Emb.map_surjective⟩)
  change Emb.map (tiltingDGEndToEndAlgHom R₀ T γ).asHom = _
  rw [← Functor.mapEndAlgHom_asHom (R := R₀) Emb T]
  change (eEnd (eEnd.symm (End.of ((tiltingRepHomotopyIso T).inv ≫
    ((HomotopyCategory.quotient (ModuleCat.{u} B) (.up ℤ)).mapEndAlgHom R₀
      (tiltingRepComplex T) (End.of (tiltingDGEndDegreeZeroHom γ))).asHom ≫
    (tiltingRepHomotopyIso T).hom)))).asHom = _
  rw [eEnd.apply_symm_apply]
  change (tiltingRepHomotopyIso T).inv ≫
    ((HomotopyCategory.quotient (ModuleCat.{u} B) (.up ℤ)).mapEndAlgHom R₀
      (tiltingRepComplex T) (End.of (tiltingDGEndDegreeZeroHom γ))).asHom ≫
    (tiltingRepHomotopyIso T).hom = _
  rw [Functor.mapEndAlgHom_asHom]

/-- Explicit formula relating `(boundedProjectiveToDerived B).map (tiltingDGEndToEndAlgHom R₀ T γ)`
to `DerivedCategory.Q.map (tiltingDGEndDegreeZeroHom γ)` via `tiltingRepDerivedIso T`. -/
theorem boundedProjectiveToDerived_map_tiltingDGEndToEndAlgHom
    [HasDerivedCategory.{w₂} (ModuleCat.{u} B)]
    (T : HomotopyCategory.Bounded (finiteProjectiveModules B).FullSubcategory)
    (γ : tiltingDGEnd R₀ T) :
    (boundedProjectiveToDerived B).map (tiltingDGEndToEndAlgHom R₀ T γ).asHom =
      (tiltingRepDerivedIso T).inv ≫
        DerivedCategory.Q.map (tiltingDGEndDegreeZeroHom γ) ≫
        (tiltingRepDerivedIso T).hom := by
  change DerivedCategory.Qh.map (((finiteProjectiveModules B).ι.mapHomotopyCategoryBounded ⋙
      HomotopyCategory.Bounded.ι (ModuleCat.{u} B)).map (tiltingDGEndToEndAlgHom R₀ T γ).asHom) = _
  rw [emb_map_tiltingDGEndToEndAlgHom, Functor.map_comp, Functor.map_comp]
  have hnat := (DerivedCategory.quotientCompQhIso (ModuleCat.{u} B)).hom.naturality
    (tiltingDGEndDegreeZeroHom γ)
  dsimp only [Functor.comp_map] at hnat
  change DerivedCategory.Qh.map (tiltingRepHomotopyIso T).inv ≫
      DerivedCategory.Qh.map
        ((HomotopyCategory.quotient (ModuleCat.{u} B) (.up ℤ)).map (tiltingDGEndDegreeZeroHom γ)) ≫
      DerivedCategory.Qh.map (tiltingRepHomotopyIso T).hom =
    (DerivedCategory.Qh.map (tiltingRepHomotopyIso T).inv ≫
        (DerivedCategory.quotientCompQhIso (ModuleCat.{u} B)).hom.app (tiltingRepComplex T)) ≫
      DerivedCategory.Q.map (tiltingDGEndDegreeZeroHom γ) ≫
      (DerivedCategory.quotientCompQhIso (ModuleCat.{u} B)).inv.app (tiltingRepComplex T) ≫
      DerivedCategory.Qh.map (tiltingRepHomotopyIso T).hom
  rw [Category.assoc,
    ← Category.assoc ((DerivedCategory.quotientCompQhIso (ModuleCat.{u} B)).hom.app _),
    ← hnat, Category.assoc, Iso.hom_inv_id_app_assoc]

/-- `tiltingDGEndToEndAlgHom` vanishes on every homogeneous element of nonzero degree. -/
theorem tiltingDGEndToEndAlgHom_eq_zero_of_mem_grading_ne
    (T : HomotopyCategory.Bounded (finiteProjectiveModules B).FullSubcategory)
    {p : ℤ} (hp : p ≠ 0) {γ : tiltingDGEnd R₀ T}
    (hγ : γ ∈ (tiltingDGEnd R₀ T).grading (DGEnd.grading R₀ (tiltingRepComplex T)) p) :
    tiltingDGEndToEndAlgHom R₀ T γ = 0 := by
  have hmem : (γ : DGEnd R₀ (tiltingRepComplex T)) ∈ DGEnd.grading R₀ (tiltingRepComplex T) p :=
    (Subalgebra.mem_grading_iff _ _).mp hγ
  obtain ⟨f, hf⟩ := DGEnd.mem_grading_iff.mp hmem
  have h0 : (γ : DGEnd R₀ (tiltingRepComplex T)) 0 = 0 := by
    rw [← hf, DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hp.symm]
  have hd0 : tiltingDGEndDegreeZeroHom γ = 0 := by
    apply (cochainHomLinearEquivDGCycles R₀ (tiltingRepComplex T) (tiltingRepComplex T)).injective
    apply Subtype.ext
    rw [tiltingDGEndDegreeZeroHom, LinearEquiv.apply_symm_apply, map_zero]
    exact h0
  have hEnd0 : tiltingDGEndToCochainEndAlgHom T γ = 0 := End.ext hd0
  dsimp only [tiltingDGEndToEndAlgHom, AlgHom.comp_apply]
  rw [hEnd0, map_zero, map_zero, map_zero]

/-- `tiltingDGEndToEndAlgHom` vanishes on every coboundary `d_Γ γ`. -/
theorem tiltingDGEndToEndAlgHom_diff
    (T : HomotopyCategory.Bounded (finiteProjectiveModules B).FullSubcategory)
    (γ : tiltingDGEnd R₀ T) :
    tiltingDGEndToEndAlgHom R₀ T (tiltingDGEndDiff R₀ T γ) = 0 := by
  let P := tiltingRepComplex T
  let Q₀ := HomotopyCategory.quotient (ModuleCat.{u} B) (.up ℤ)
  have hmem : (cochainHomLinearEquivDGCycles R₀ P P
      (tiltingDGEndDegreeZeroHom (tiltingDGEndDiff R₀ T γ)) : DGHom R₀ 0 P P) -
      cochainHomLinearEquivDGCycles R₀ P P 0 ∈ dgBoundaries R₀ P P := by
    rw [map_zero, ZeroMemClass.coe_zero, sub_zero, tiltingDGEndDegreeZeroHom,
      LinearEquiv.apply_symm_apply]
    change (DGEnd.differential R₀ P (γ : DGEnd R₀ P)) 0 ∈ dgBoundaries R₀ P P
    rw [mem_dgBoundaries]
    have hproj : (DGEnd.differential R₀ P (γ : DGEnd R₀ P)) 0 =
        dgDifferential R₀ (-1) ((γ : DGEnd R₀ P) (-1)) := by
      have hdec := ((DGEnd.isDGAlgebra (R := R₀) (X := P)).toIsNonUnitalDGAlgebra.map_decompose
        (-1) (γ : DGEnd R₀ P)).symm
      have h0 : (DirectSum.decompose (DGEnd.grading R₀ P)
          (DGEnd.differential R₀ P (γ : DGEnd R₀ P)) 0 : DGEnd R₀ P) =
        DGEnd.differential R₀ P (DirectSum.decompose (DGEnd.grading R₀ P)
          (γ : DGEnd R₀ P) (-1) : DGEnd R₀ P) := by
        simpa using hdec
      have h1 : (DirectSum.decompose (DGEnd.grading R₀ P)
          (DGEnd.differential R₀ P (γ : DGEnd R₀ P)) 0 : DGEnd R₀ P) =
        DirectSum.lof R₀ ℤ (fun n ↦ DGHom R₀ n P P) 0
          ((DGEnd.differential R₀ P (γ : DGEnd R₀ P)) 0) :=
        dgEnd_proj_eq_lof P 0 _
      have h2 : (DirectSum.decompose (DGEnd.grading R₀ P)
          (γ : DGEnd R₀ P) (-1) : DGEnd R₀ P) =
        DirectSum.lof R₀ ℤ (fun n ↦ DGHom R₀ n P P) (-1) ((γ : DGEnd R₀ P) (-1)) :=
        dgEnd_proj_eq_lof P (-1) _
      rw [h1, h2, DGEnd.differential_lof] at h0
      have h3 := congrArg (fun u : DGEnd R₀ P ↦ u 0) h0
      have h4 : (DirectSum.lof R₀ ℤ (fun n ↦ DGHom R₀ n P P) (-1 + 1)
          (dgDifferential R₀ (-1) ((γ : DGEnd R₀ P) (-1)))) 0 =
        dgDifferential R₀ (-1) ((γ : DGEnd R₀ P) (-1)) := by
        rw [DirectSum.lof_eq_of]
        have hsub : ∀ (m : ℤ) (hm : m = 0) (u : DGHom R₀ m P P),
            DirectSum.of (fun n ↦ DGHom R₀ n P P) m u 0 =
              ((dgHomComplex R₀ P P).XIsoOfEq hm).hom u := fun m hm u ↦ by
          subst hm; rw [DirectSum.of_eq_same]; rfl
        rw [hsub (-1 + 1) (by omega) _]; rfl
      rw [DirectSum.lof_eq_of, DirectSum.of_eq_same, h4] at h3; exact h3
    exact ⟨(γ : DGEnd R₀ P) (-1), hproj.symm⟩
  obtain ⟨H⟩ := (cochainHomLinearEquivDGCycles_sub_mem_dgBoundaries_iff R₀ _ _).mp hmem
  have hQ0 : Q₀.map (tiltingDGEndDegreeZeroHom (tiltingDGEndDiff R₀ T γ)) = 0 :=
    (HomotopyCategory.eq_of_homotopy _ _ H).trans (Q₀.map_zero _ _)
  have hQEnd : Q₀.mapEndAlgHom R₀ P (tiltingDGEndToCochainEndAlgHom T (tiltingDGEndDiff R₀ T γ)) =
      0 := End.ext (by rw [Functor.mapEndAlgHom_asHom]; exact hQ0)
  dsimp only [tiltingDGEndToEndAlgHom, AlgHom.comp_apply]
  rw [show Q₀.mapEndAlgHom R₀ P (tiltingDGEndToCochainEndAlgHom T (tiltingDGEndDiff R₀ T γ)) = 0
    from hQEnd, map_zero, map_zero]

/-- Induced linear isomorphism between codomains of two surjections with equal kernels. -/
noncomputable def linearEquivOfSurjectiveEqKer {M₀ N₁ N₂ : Type u}
    [AddCommGroup M₀] [Module R₀ M₀] [AddCommGroup N₁] [Module R₀ N₁]
    [AddCommGroup N₂] [Module R₀ N₂] (f : M₀ →ₗ[R₀] N₁) (g : M₀ →ₗ[R₀] N₂)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hker : LinearMap.ker f = LinearMap.ker g) : N₁ ≃ₗ[R₀] N₂ :=
  (LinearMap.quotKerEquivOfSurjective f hf).symm.trans
    ((Submodule.quotEquivOfEq _ _ hker).trans (LinearMap.quotKerEquivOfSurjective g hg))

private theorem linearEquivOfSurjectiveEqKer_apply {M₀ N₁ N₂ : Type u}
    [AddCommGroup M₀] [Module R₀ M₀] [AddCommGroup N₁] [Module R₀ N₁]
    [AddCommGroup N₂] [Module R₀ N₂] (f : M₀ →ₗ[R₀] N₁) (g : M₀ →ₗ[R₀] N₂)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hker : LinearMap.ker f = LinearMap.ker g) (x : M₀) :
    linearEquivOfSurjectiveEqKer f g hf hg hker (f x) = g x := by
  have h1 : (LinearMap.quotKerEquivOfSurjective f hf).symm (f x) = Submodule.Quotient.mk x :=
    (LinearMap.quotKerEquivOfSurjective f hf).injective (by rw [LinearEquiv.apply_symm_apply]; rfl)
  dsimp only [linearEquivOfSurjectiveEqKer, LinearEquiv.trans_apply]; rw [h1]; rfl

/-- Degree-`0` cohomology equivalence `H⁰(Γ) ≃ₗ[R₀] E` induced by a linear map `π : Γ →ₗ[R₀] E`. -/
noncomputable def freeObjCohomologyZeroEquivOfLinearMap
    {Γ : Type u} [Ring Γ] [Algebra R₀ Γ] {𝒢 : ℤ → Submodule R₀ Γ} [GradedAlgebra 𝒢]
    {dΓ : Γ →ₗ[R₀] Γ} (hΓ : IsDGAlgebra 𝒢 dΓ)
    {E : Type u} [AddCommGroup E] [Module R₀ E] (π : Γ →ₗ[R₀] E)
    (hsurj : ∀ e : E, ∃ γ : Γ, γ ∈ 𝒢 0 ∧ dΓ γ = 0 ∧ π γ = e)
    (hdiff : ∀ w : Γ, π (dΓ w) = 0)
    (hker : ∀ γ : Γ, γ ∈ 𝒢 0 → dΓ γ = 0 → π γ = 0 → ∃ w : Γ, dΓ w = γ) :
    (DGKProjective.freeObj hΓ).toDG.isDGRightModule.cohomologyGrading 0 ≃ₗ[R₀] E :=
  let M := (DGKProjective.freeObj hΓ).toDG.isDGRightModule
  let πZ : M.cyclesDeg 0 →ₗ[R₀] E :=
    { toFun := fun z ↦ π z.val.val, map_add' := fun _ _ ↦ map_add π _ _,
      map_smul' := fun r _ ↦ map_smul π r _ }
  let qZ : M.cyclesDeg 0 →ₗ[R₀] M.cohomologyGrading 0 :=
    { toFun := fun z ↦
        ⟨Submodule.Quotient.mk z.val, M.mem_cohomologyGrading.mpr ⟨z.val, M.mem_cyclesDeg.mp
            z.property, rfl⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (Submodule.Quotient.mk_add _)
      map_smul' := fun r x ↦ Subtype.ext (Submodule.Quotient.mk_smul _ r x.val) }
  have hqZ_surj : Function.Surjective qZ := by
    rintro ⟨c, hc⟩; obtain ⟨z, hz, rfl⟩ := M.mem_cohomologyGrading.mp hc
    exact ⟨⟨z, M.mem_cyclesDeg.mpr hz⟩, rfl⟩
  have hπZ_surj : Function.Surjective πZ := by
    intro e; obtain ⟨γ, hdeg, hcyc, hval⟩ := hsurj e
    exact ⟨⟨⟨γ, M.mem_cycles.mpr hcyc⟩, M.mem_cyclesDeg.mpr hdeg⟩, hval⟩
  have hker_eq : LinearMap.ker qZ = LinearMap.ker πZ := by
    ext z; rw [LinearMap.mem_ker, LinearMap.mem_ker]
    change (⟨Submodule.Quotient.mk z.val, _⟩ : M.cohomologyGrading 0) = 0 ↔ π z.val.val = 0
    rw [Subtype.ext_iff, Submodule.coe_zero, M.quotientMk_eq_zero_iff, M.mem_boundaries]
    exact ⟨fun ⟨w, hw⟩ ↦ by rw [← hw]; exact hdiff w,
      fun h0 ↦ hker z.val.val (M.mem_cyclesDeg.mp z.property) (M.mem_cycles.mp z.val.property) h0⟩
  linearEquivOfSurjectiveEqKer qZ πZ hqZ_surj hπZ_surj hker_eq

private theorem freeObjCohomologyZeroEquivOfLinearMap_mk
    {Γ : Type u} [Ring Γ] [Algebra R₀ Γ] {𝒢 : ℤ → Submodule R₀ Γ} [GradedAlgebra 𝒢]
    {dΓ : Γ →ₗ[R₀] Γ} (hΓ : IsDGAlgebra 𝒢 dΓ)
    {E : Type u} [AddCommGroup E] [Module R₀ E] (π : Γ →ₗ[R₀] E)
    (hsurj : ∀ e : E, ∃ γ : Γ, γ ∈ 𝒢 0 ∧ dΓ γ = 0 ∧ π γ = e)
    (hdiff : ∀ w : Γ, π (dΓ w) = 0)
    (hker : ∀ γ : Γ, γ ∈ 𝒢 0 → dΓ γ = 0 → π γ = 0 → ∃ w : Γ, dΓ w = γ)
    (z : (DGKProjective.freeObj hΓ).toDG.isDGRightModule.cyclesDeg 0) :
    freeObjCohomologyZeroEquivOfLinearMap hΓ π hsurj hdiff hker
      ⟨Submodule.Quotient.mk z.val,
        (DGKProjective.freeObj hΓ).toDG.isDGRightModule.mem_cohomologyGrading.mpr
          ⟨z.val, (DGKProjective.freeObj hΓ).toDG.isDGRightModule.mem_cyclesDeg.mp z.property,
              rfl⟩⟩ =
      π z.val.val :=
  linearEquivOfSurjectiveEqKer_apply _ _ _ _ _ z

variable (R₀) in
/-- `tiltingDGEndToEndAlgHom` induces an `R₀`-linear isomorphism between degree-`0` module
cohomology of `freeObj (tiltingDGEnd_isDGAlgebra R₀ T)` and `End T`. -/
noncomputable def tiltingDGEndCohomologyZeroEquivEnd
    (T : HomotopyCategory.Bounded (finiteProjectiveModules B).FullSubcategory) :
    (DGKProjective.freeObj (tiltingDGEnd_isDGAlgebra R₀ T)).toDG.isDGRightModule.cohomologyGrading
      0 ≃ₗ[R₀] End T :=
  freeObjCohomologyZeroEquivOfLinearMap (tiltingDGEnd_isDGAlgebra R₀ T)
    (tiltingDGEndToEndAlgHom R₀ T).toLinearMap
    (fun e ↦ by
      let P := tiltingRepComplex T
      let Emb := (finiteProjectiveModules B).ι.mapHomotopyCategoryBounded ⋙
        HomotopyCategory.Bounded.ι (ModuleCat.{u} B)
      have : Emb.Faithful :=
        Functor.Faithful.of_iso (finiteProjectiveModules B).ι.mapHomotopyCategoryBoundedCompι.symm
      let gQ := (tiltingRepHomotopyIso T).hom ≫ Emb.map e.asHom ≫ (tiltingRepHomotopyIso T).inv
      obtain ⟨f, hf⟩ := (HomotopyCategory.quotient (ModuleCat.{u} B) (.up ℤ)).map_surjective gQ
      let x : DGEnd R₀ P :=
        DirectSum.lof R₀ ℤ (fun n ↦ DGHom R₀ n P P) 0 (cochainHomLinearEquivDGCycles R₀ P P f).val
      have hx_deg : x ∈ DGEnd.grading R₀ P 0 := DGEnd.lof_mem_grading _
      have hdx : DGEnd.differential R₀ P x = 0 := by
        rw [DGEnd.differential_lof, (mem_dgCycles R₀).1
            (cochainHomLinearEquivDGCycles R₀ P P f).property,
          map_zero]
      have hx_mem : x ∈ tiltingDGEnd R₀ T :=
        ((DGEnd.isDGAlgebra (R := R₀) (X := P)).mem_goodTruncation_iff_of_mem_zero hx_deg).mpr hdx
      let γ : tiltingDGEnd R₀ T := ⟨x, hx_mem⟩
      refine ⟨γ, (Subalgebra.mem_grading_iff _ _).mpr hx_deg, Subtype.ext hdx, ?_⟩
      have hf_eq : tiltingDGEndDegreeZeroHom γ = f := by
        apply (cochainHomLinearEquivDGCycles R₀ P P).injective; apply Subtype.ext
        rw [tiltingDGEndDegreeZeroHom, LinearEquiv.apply_symm_apply]
        change (DirectSum.lof R₀ ℤ (fun n ↦ DGHom R₀ n P P) 0
          (cochainHomLinearEquivDGCycles R₀ P P f).val) 0 =
              (cochainHomLinearEquivDGCycles R₀ P P f).val
        rw [DirectSum.lof_eq_of, DirectSum.of_eq_same]
      apply End.ext; apply Emb.map_injective
      change Emb.map (tiltingDGEndToEndAlgHom R₀ T γ).asHom = Emb.map e.asHom
      rw [emb_map_tiltingDGEndToEndAlgHom T γ, hf_eq, hf]; simp [gQ])
    (fun w ↦ tiltingDGEndToEndAlgHom_diff T w)
    (fun γ hγ_deg _ h0 ↦ by
      let P := tiltingRepComplex T
      change tiltingDGEndToEndAlgHom R₀ T γ = 0 at h0
      have hQ0 : (HomotopyCategory.quotient (ModuleCat.{u} B) (.up ℤ)).map
          (tiltingDGEndDegreeZeroHom γ) = 0 := by
        have h1 : (tiltingRepHomotopyIso T).inv ≫
            (HomotopyCategory.quotient (ModuleCat.{u} B) (.up ℤ)).map
              (tiltingDGEndDegreeZeroHom γ) ≫
            (tiltingRepHomotopyIso T).hom = 0 := by
          rw [← emb_map_tiltingDGEndToEndAlgHom T γ, h0, End.zero_asHom, Functor.map_zero]
        rw [← cancel_epi (tiltingRepHomotopyIso T).inv, ← cancel_mono (tiltingRepHomotopyIso T).hom,
          Category.assoc, h1, comp_zero, zero_comp]
      have hH : Homotopy (tiltingDGEndDegreeZeroHom γ) 0 :=
        HomotopyCategory.homotopyOfEq _ 0
          (hQ0.trans ((HomotopyCategory.quotient (ModuleCat.{u} B) (.up ℤ)).map_zero _ _).symm)
      have hbd := (cochainHomLinearEquivDGCycles_sub_mem_dgBoundaries_iff R₀
        (tiltingDGEndDegreeZeroHom γ) 0).mpr ⟨hH⟩
      rw [map_zero, ZeroMemClass.coe_zero, sub_zero, tiltingDGEndDegreeZeroHom,
        LinearEquiv.apply_symm_apply, mem_dgBoundaries] at hbd
      obtain ⟨h, hh⟩ := hbd
      change dgDifferential R₀ (-1) h = (γ : DGEnd R₀ P) 0 at hh
      let w0 : DGEnd R₀ P := DirectSum.lof R₀ ℤ (fun n ↦ DGHom R₀ n P P) (-1) h
      have hw0_mem : w0 ∈ tiltingDGEnd R₀ T :=
        (DGEnd.isDGAlgebra (R := R₀) (X := P)).mem_goodTruncation_of_mem_of_neg (by omega)
          (DGEnd.lof_mem_grading h)
      refine ⟨⟨w0, hw0_mem⟩, Subtype.ext ?_⟩
      change DGEnd.differential R₀ P w0 = (γ : DGEnd R₀ P)
      have hz_mem : (γ : DGEnd R₀ P) ∈ DGEnd.grading R₀ P 0 :=
        (Subalgebra.mem_grading_iff _ _).mp hγ_deg
      obtain ⟨f0, hf0⟩ := DGEnd.mem_grading_iff.mp hz_mem
      have hf0_eq : f0 = (γ : DGEnd R₀ P) 0 := by
        rw [← hf0, DirectSum.lof_eq_of, DirectSum.of_eq_same]
      rw [← hf0, hf0_eq, ← hh, DGEnd.differential_lof]
      ext q; by_cases hq : q = 0
      · subst hq; rw [DirectSum.lof_eq_of, DirectSum.lof_eq_of, DirectSum.of_eq_same]
        have hsub : ∀ (m : ℤ) (hm : m = 0) (u : DGHom R₀ m P P),
            DirectSum.of (fun n ↦ DGHom R₀ n P P) m u 0 =
              ((dgHomComplex R₀ P P).XIsoOfEq hm).hom u := by
          intro m hm u; subst hm; rw [DirectSum.of_eq_same]; rfl
        rw [hsub (-1 + 1) (by omega) _]; rfl
      · rw [DirectSum.lof_eq_of, DirectSum.lof_eq_of,
          DirectSum.of_eq_of_ne _ _ _ (by omega), DirectSum.of_eq_of_ne _ _ _ hq])

variable (R₀) in
/-- Value of `tiltingDGEndCohomologyZeroEquivEnd` on a degree-`0` cycle `z`. -/
@[simp]
theorem tiltingDGEndCohomologyZeroEquivEnd_mk
    (T : HomotopyCategory.Bounded (finiteProjectiveModules B).FullSubcategory)
    (z : (DGKProjective.freeObj (tiltingDGEnd_isDGAlgebra R₀ T)).toDG.isDGRightModule.cyclesDeg 0) :
    tiltingDGEndCohomologyZeroEquivEnd R₀ T
      ⟨Submodule.Quotient.mk z.val,
        (DGKProjective.freeObj (tiltingDGEnd_isDGAlgebra R₀ T)).toDG.isDGRightModule
          |>.mem_cohomologyGrading.mpr ⟨z.val,
            (DGKProjective.freeObj (tiltingDGEnd_isDGAlgebra R₀ T)).toDG.isDGRightModule
              |>.mem_cyclesDeg.mp z.property, rfl⟩⟩ =
      tiltingDGEndToEndAlgHom R₀ T z.val.val :=
  freeObjCohomologyZeroEquivOfLinearMap_mk (tiltingDGEnd_isDGAlgebra R₀ T)
    (tiltingDGEndToEndAlgHom R₀ T).toLinearMap _ _ _ z

end TiltingDGA

/-! ### Section 2: Tilting DG Bimodules `X_P` and `X_A` -/

section TiltingBimodules

attribute [local implicit_reducible] ForgetEnrichment dgClosedToHomotopy
  DGHomotopyCategory.of DGHomotopyCategory.underlying

variable {R₀ : Type u} [CommRing R₀] {A B : Type u} [Ring A] [Ring B]
  [Algebra R₀ A] [Algebra R₀ B]

/-- Degreewise left evaluation map `(f, x) ↦ of (q + p) ⟨(f.v q (q + p) rfl).hom x⟩` defining the
left action of `DGEnd R₀ P` on `ofCochainObj R₀ B P`. -/
noncomputable def dgEndActLinearMap (P : CochainComplex (ModuleCat.{u} B) ℤ) :
    DGEnd R₀ P →ₗ[R₀]
      (⨁ q : ℤ, DGDerivedCompare.AsOpRight R₀ B (P.X q)) →ₗ[R₀]
      (⨁ q : ℤ, DGDerivedCompare.AsOpRight R₀ B (P.X q)) :=
  DirectSum.toModule R₀ ℤ _ fun p ↦
    { toFun := fun f ↦
        DirectSum.toModule R₀ ℤ _ fun q ↦
          (DirectSum.lof R₀ ℤ (fun r ↦ DGDerivedCompare.AsOpRight R₀ B (P.X r)) (q + p)).comp
            ({ toFun := fun x ↦ ⟨((f : Cochain P P p).v q (q + p) rfl).hom x.val⟩
               map_add' := fun x y ↦ DGDerivedCompare.AsOpRight.ext (map_add _ x.val y.val)
               map_smul' := fun r x ↦ DGDerivedCompare.AsOpRight.ext (by
                 dsimp only [RingHom.id_apply]
                 exact map_smul ((f : Cochain P P p).v q (q + p) rfl).hom
                   (algebraMap R₀ B r) x.val) } :
              DGDerivedCompare.AsOpRight R₀ B (P.X q) →ₗ[R₀]
                DGDerivedCompare.AsOpRight R₀ B (P.X (q + p)))
      map_add' := fun f₁ f₂ ↦ by
        apply DirectSum.linearMap_ext R₀; intro q; ext x
        simp only [LinearMap.add_apply, DirectSum.toModule_lof, LinearMap.comp_apply,
          LinearMap.coe_mk, AddHom.coe_mk, ← map_add]
        congr 1
      map_smul' := fun r f ↦ by
        apply DirectSum.linearMap_ext R₀; intro q; ext x
        simp only [RingHom.id_apply, LinearMap.smul_apply, DirectSum.toModule_lof,
          LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, ← map_smul]
        congr 1 }

@[simp]
theorem dgEndActLinearMap_lof_of (P : CochainComplex (ModuleCat.{u} B) ℤ) (p q : ℤ)
    (f : DGHom R₀ p P P) (x : DGDerivedCompare.AsOpRight R₀ B (P.X q)) :
    dgEndActLinearMap (R₀ := R₀) P (DirectSum.lof R₀ ℤ (fun n ↦ DGHom R₀ n P P) p f)
        (DirectSum.of (fun r ↦ DGDerivedCompare.AsOpRight R₀ B (P.X r)) q x) =
      DirectSum.of (fun r ↦ DGDerivedCompare.AsOpRight R₀ B (P.X r)) (q + p)
        ⟨((f : Cochain P P p).v q (q + p) rfl).hom x.val⟩ := by
  rw [dgEndActLinearMap, DirectSum.toModule_lof]
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [← DirectSum.lof_eq_of R₀, DirectSum.toModule_lof, LinearMap.comp_apply, DirectSum.lof_eq_of]
  rfl

/-- Left `DGEnd R₀ P`-module structure on `(DGDerivedCompare.ofCochainObj R₀ B P).carrier`. -/
@[instance_reducible]
noncomputable def dgEndLeftModule (P : CochainComplex (ModuleCat.{u} B) ℤ) :
    Module (DGEnd R₀ P) (DGDerivedCompare.ofCochainObj R₀ B P).carrier where
  smul a x := dgEndActLinearMap (R₀ := R₀) P a x
  one_smul x := by
    change dgEndActLinearMap (R₀ := R₀) P (1 : DGEnd R₀ P)
        (DGDerivedCompare.ofCochainCarrier P x) = DGDerivedCompare.ofCochainCarrier P x
    induction DGDerivedCompare.ofCochainCarrier P x using DirectSum.induction_on with
    | zero => simp
    | of q y =>
      rw [DGEnd.one_def, dgEndActLinearMap_lof_of, dgId_linearHomComplex]
      have h0 : ∀ (r : ℤ) (hr : r = q) (hqr : q + 0 = r),
          DirectSum.of (fun n ↦ DGDerivedCompare.AsOpRight R₀ B (P.X n)) r
              ⟨((Cochain.ofHom (𝟙 P)).v q r hqr).hom y.val⟩ =
            DirectSum.of (fun n ↦ DGDerivedCompare.AsOpRight R₀ B (P.X n)) q y := by
        intro r hr hqr; subst hr; rw [Cochain.ofHom_v]; rfl
      exact h0 (q + 0) (add_zero q) rfl
    | add x₁ x₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  mul_smul a b x := by
    change dgEndActLinearMap (R₀ := R₀) P (a * b) (DGDerivedCompare.ofCochainCarrier P x) =
      dgEndActLinearMap (R₀ := R₀) P a
        (dgEndActLinearMap (R₀ := R₀) P b (DGDerivedCompare.ofCochainCarrier P x))
    induction a using DirectSum.induction_on with
    | zero => simp
    | add a₁ a₂ h₁ h₂ => simp only [add_mul, map_add, LinearMap.add_apply, h₁, h₂]
    | of p₂ g =>
      induction b using DirectSum.induction_on with
      | zero => simp
      | add b₁ b₂ h₁ h₂ => simp only [mul_add, map_add, LinearMap.add_apply, h₁, h₂]
      | of p₁ f =>
        induction DGDerivedCompare.ofCochainCarrier P x using DirectSum.induction_on with
        | zero => simp
        | add x₁ x₂ h₁ h₂ => simp only [map_add, h₁, h₂]
        | of q y =>
          rw [← DirectSum.lof_eq_of R₀, ← DirectSum.lof_eq_of R₀,
            DGEnd.lof_mul_lof g f rfl, dgEndActLinearMap_lof_of, dgEndActLinearMap_lof_of,
            dgEndActLinearMap_lof_of]
          have hcomp : (((p₁ * p₂).negOnePow • dgComp R₀ f g rfl :
              DGHom R₀ (p₁ + p₂) P P) : Cochain P P (p₁ + p₂)).v q (q + (p₁ + p₂)) rfl =
            (f : Cochain P P p₁).v q (q + p₁) rfl ≫
              (g : Cochain P P p₂).v (q + p₁) (q + (p₁ + p₂)) (by omega) := by
            change (p₁ * p₂).negOnePow •
                (dgComp R₀ f g rfl : Cochain P P (p₁ + p₂)).v q (q + (p₁ + p₂)) rfl = _
            rw [dgComp_v R₀ f g rfl q (q + p₁) (q + (p₁ + p₂)) rfl (by omega),
              smul_smul, Int.units_mul_self, one_smul]
          have hof : ∀ (r : ℤ) (hr : r = q + p₁ + p₂) (φ : P.X q ⟶ P.X r),
              φ = (f : Cochain P P p₁).v q (q + p₁) rfl ≫
                (g : Cochain P P p₂).v (q + p₁) r (by omega) →
              DirectSum.of (fun n ↦ DGDerivedCompare.AsOpRight R₀ B (P.X n)) r ⟨φ.hom y.val⟩ =
                DirectSum.of (fun n ↦ DGDerivedCompare.AsOpRight R₀ B (P.X n)) (q + p₁ + p₂)
                  ⟨((g : Cochain P P p₂).v (q + p₁) (q + p₁ + p₂) rfl).hom
                    (((f : Cochain P P p₁).v q (q + p₁) rfl).hom y.val)⟩ := by
            intro r hr φ hφ; subst hr; subst hφ; rfl
          exact hof (q + (p₁ + p₂)) (add_assoc q p₁ p₂).symm _ hcomp
  smul_zero a := map_zero _
  smul_add a x y := map_add _ x y
  add_smul a b x := by
    change dgEndActLinearMap (R₀ := R₀) P (a + b) (DGDerivedCompare.ofCochainCarrier P x) =
      dgEndActLinearMap (R₀ := R₀) P a (DGDerivedCompare.ofCochainCarrier P x) +
      dgEndActLinearMap (R₀ := R₀) P b (DGDerivedCompare.ofCochainCarrier P x)
    rw [map_add, LinearMap.add_apply]
  zero_smul x := by
    change dgEndActLinearMap (R₀ := R₀) P 0 (DGDerivedCompare.ofCochainCarrier P x) = 0
    rw [map_zero, LinearMap.zero_apply]

/-- Assemble a `DGBimoduleCat` from an existing right DG module and explicit left-module data. -/
def mkDGBimodule
    {Γ Λ : Type u} [Ring Γ] [Ring Λ] [Algebra R₀ Γ] [Algebra R₀ Λ]
    {𝒢 : ℤ → Submodule R₀ Γ} [GradedAlgebra 𝒢] {dΓ : Γ →ₗ[R₀] Γ} (hΓ : IsDGAlgebra 𝒢 dΓ)
    {ℒ : ℤ → Submodule R₀ Λ} [GradedAlgebra ℒ] {dΛ : Λ →ₗ[R₀] Λ} {hΛ : IsDGAlgebra ℒ dΛ}
    (M : DGRightModuleCat.{u, u, u} hΛ)
    [instMod : Module Γ M.carrier] [instTower : IsScalarTower R₀ Γ M.carrier]
    [instComm : SMulCommClass Γ Λᵐᵒᵖ M.carrier] [instGraded : SetLike.GradedSMul 𝒢 M.grading]
    (hleibniz : ∀ {p : ℤ} {γ : Γ}, γ ∈ 𝒢 p → ∀ x : M.carrier,
      M.differential (γ • x) = dΓ γ • x + p.negOnePow • (γ • M.differential x)) :
    DGBimoduleCat.{u, u, u, u} hΓ hΛ where
  toDGRightModuleCat := M
  moduleLeft := instMod
  scalarTowerLeft := instTower
  commute := instComm
  gradedLeft := instGraded
  isDGLeftModule :=
    ⟨M.isDGRightModule.isHomogeneous, M.isDGRightModule.sq_zero, hleibniz⟩

/-- The DG `(tiltingDGEnd R₀ T, Bᵐᵒᵖ)`-bimodule `X_P` on the underlying right DG `Bᵐᵒᵖ`-module
`ofCochainObj R₀ B (tiltingRepComplex T)`. -/
noncomputable def tiltingBimoduleP
    (T : HomotopyCategory.Bounded (finiteProjectiveModules B).FullSubcategory) :
    DGBimoduleCat.{u, u, u, u} (tiltingDGEnd_isDGAlgebra R₀ T)
      (DGDerivedCompare.trivialOpDGAlgebra R₀ B) :=
  let P := tiltingRepComplex T
  let M := (DGDerivedCompare.ofCochainObj R₀ B P).toDG
  let _ : Module (DGEnd R₀ P) M.carrier := dgEndLeftModule (R₀ := R₀) P
  mkDGBimodule (tiltingDGEnd_isDGAlgebra R₀ T) M
    (instMod := Module.compHom M.carrier (tiltingDGEnd R₀ T).val.toRingHom)
    (instTower := ⟨fun r γ x ↦ by
      change dgEndActLinearMap (R₀ := R₀) P (r • (γ : DGEnd R₀ P))
          (DGDerivedCompare.ofCochainCarrier P x) =
        r • dgEndActLinearMap (R₀ := R₀) P (γ : DGEnd R₀ P)
          (DGDerivedCompare.ofCochainCarrier P x)
      rw [map_smul, LinearMap.smul_apply]⟩)
    (instComm := ⟨fun γ b x ↦ by
      change dgEndActLinearMap (R₀ := R₀) P (γ : DGEnd R₀ P)
          (b • DGDerivedCompare.ofCochainCarrier P x) =
        b • dgEndActLinearMap (R₀ := R₀) P (γ : DGEnd R₀ P)
          (DGDerivedCompare.ofCochainCarrier P x)
      induction (γ : DGEnd R₀ P) using DirectSum.induction_on with
      | zero => simp
      | add a₁ a₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, smul_add, h₁, h₂]
      | of p f =>
        induction DGDerivedCompare.ofCochainCarrier P x using DirectSum.induction_on with
        | zero => simp
        | add x₁ x₂ h₁ h₂ => simp only [smul_add, map_add, h₁, h₂]
        | of q y =>
          rw [← DirectSum.lof_eq_of R₀, ← DirectSum.of_smul, dgEndActLinearMap_lof_of,
            dgEndActLinearMap_lof_of, ← DirectSum.of_smul]
          congr 1; apply DGDerivedCompare.AsOpRight.ext
          exact map_smul ((f : Cochain P P p).v q (q + p) rfl).hom (unop (unop b)) y.val⟩)
    (instGraded := ⟨fun {p q γ x} hγ hx ↦ by
      have hγE : (γ : DGEnd R₀ P) ∈ DGEnd.grading R₀ P p := (Subalgebra.mem_grading_iff _ _).mp hγ
      obtain ⟨f, hf⟩ := DGEnd.mem_grading_iff.mp hγE
      let F : ℤ → ModuleCat R₀ :=
        fun n ↦ ModuleCat.of R₀ (DGDerivedCompare.AsOpRight R₀ B (P.X n))
      have hx' : DGDerivedCompare.ofCochainCarrier P x ∈
          (InternalGrading.ofGradedObject R₀ F).piece q := hx
      rw [InternalGrading.ofGradedObject_piece, LinearMap.mem_range] at hx'
      obtain ⟨y, hy⟩ := hx'
      rw [DirectSum.lof_eq_of] at hy
      change dgEndActLinearMap (R₀ := R₀) P (γ : DGEnd R₀ P)
          (DGDerivedCompare.ofCochainCarrier P x) ∈
        (InternalGrading.ofGradedObject R₀ F).piece (p + q)
      rw [← hf, ← hy, dgEndActLinearMap_lof_of,
        InternalGrading.ofGradedObject_piece, LinearMap.mem_range]
      have hmem : ∀ (r : ℤ) (hr : r = p + q) (u : P.X r),
          ∃ z : F (p + q),
            DirectSum.lof R₀ ℤ (fun n ↦ F n) (p + q) z =
              DirectSum.of (fun n ↦ F n) r ⟨u⟩ := by
        intro r hr u; subst hr; exact ⟨⟨u⟩, by rw [DirectSum.lof_eq_of]⟩
      exact hmem (q + p) (add_comm q p) _⟩)
    (fun {p γ} hγ x ↦ by
      have hγE : (γ : DGEnd R₀ P) ∈ DGEnd.grading R₀ P p :=
        (Subalgebra.mem_grading_iff _ _).mp hγ
      obtain ⟨f, hf⟩ := DGEnd.mem_grading_iff.mp hγE
      change DGDerivedCompare.ofCochainDiff R₀ B P
          (dgEndActLinearMap (R₀ := R₀) P (γ : DGEnd R₀ P)
            (DGDerivedCompare.ofCochainCarrier P x)) =
        dgEndActLinearMap (R₀ := R₀) P (DGEnd.differential R₀ P (γ : DGEnd R₀ P))
          (DGDerivedCompare.ofCochainCarrier P x) +
        p.negOnePow • dgEndActLinearMap (R₀ := R₀) P (γ : DGEnd R₀ P)
          (DGDerivedCompare.ofCochainDiff R₀ B P (DGDerivedCompare.ofCochainCarrier P x))
      rw [← hf, DGEnd.differential_lof]
      induction DGDerivedCompare.ofCochainCarrier P x using DirectSum.induction_on with
      | zero => simp
      | add x₁ x₂ h₁ h₂ => simp only [map_add, smul_add, h₁, h₂]; abel
      | of q y =>
        rw [dgEndActLinearMap_lof_of, dgEndActLinearMap_lof_of]
        have hd_of : ∀ (r : ℤ) (u : DGDerivedCompare.AsOpRight R₀ B (P.X r)),
            DGDerivedCompare.ofCochainDiff R₀ B P
              (DirectSum.of (fun n ↦ DGDerivedCompare.AsOpRight R₀ B (P.X n)) r u) =
            DirectSum.of (fun n ↦ DGDerivedCompare.AsOpRight R₀ B (P.X n)) (r + 1)
              ⟨(P.d r (r + 1)).hom u.val⟩ := fun r u ↦ by
          change DirectSum.toModule R₀ ℤ _ _
            (DirectSum.of (fun n ↦ DGDerivedCompare.AsOpRight R₀ B (P.X n)) r u) = _
          rw [← DirectSum.lof_eq_of R₀, DirectSum.toModule_lof,
            LinearMap.comp_apply, DirectSum.lof_eq_of]; rfl
        rw [hd_of (q + p), hd_of q, dgEndActLinearMap_lof_of, dgDifferential_linearHomComplex]
        have hδ := δ_v p (p + 1) rfl (f : Cochain P P p) q (q + (p + 1)) rfl
          (q + p) (q + 1) (by omega) (by omega)
        have hsum_deg : q + (p + 1) = q + p + 1 := (add_assoc q p 1).symm
        have hsum_deg2 : q + 1 + p = q + p + 1 := by omega
        have hof_eq : ∀ (r : ℤ) (hr : r = q + p + 1) (u : P.X r),
            DirectSum.of (fun n ↦ DGDerivedCompare.AsOpRight R₀ B (P.X n)) r ⟨u⟩ =
              DirectSum.of (fun n ↦ DGDerivedCompare.AsOpRight R₀ B (P.X n)) (q + p + 1)
                ⟨(eqToHom (congrArg P.X hr)).hom u⟩ := fun r hr u ↦ by subst hr; rfl
        rw [hof_eq (q + (p + 1)) hsum_deg _, hof_eq (q + 1 + p) hsum_deg2 _,
          Units.smul_def, ← map_zsmul, ← map_add]
        congr 1; apply DGDerivedCompare.AsOpRight.ext
        have hLHS : (eqToHom (congrArg P.X hsum_deg)).hom
            (((δ p (p + 1) (f : Cochain P P p)).v q (q + (p + 1)) rfl).hom y.val) =
          (P.d (q + p) (q + p + 1)).hom (((f : Cochain P P p).v q (q + p) rfl).hom y.val) +
            ((p + 1).negOnePow : ℤ) • (eqToHom (congrArg P.X hsum_deg2)).hom
              (((f : Cochain P P p).v (q + 1) (q + 1 + p) rfl).hom
                ((P.d q (q + 1)).hom y.val)) := by
          rw [hδ, ModuleCat.hom_add, LinearMap.add_apply, map_add, ModuleCat.hom_comp,
            LinearMap.comp_apply, Units.smul_def, ModuleCat.hom_zsmul, LinearMap.smul_apply,
            ModuleCat.hom_comp, LinearMap.comp_apply]
          congr 1
          · have hd_tr : ∀ (r : ℤ) (hr : r = q + p + 1) (w : P.X (q + p)),
                (eqToHom (congrArg P.X hr)).hom ((P.d (q + p) r).hom w) =
                  (P.d (q + p) (q + p + 1)).hom w := fun r hr w ↦ by subst hr; rfl
            exact hd_tr (q + (p + 1)) hsum_deg _
          · rw [map_zsmul]; congr 1
            have hf_tr : ∀ (r₁ r₂ : ℤ) (hr₁ : r₁ = q + p + 1) (hr₂ : r₂ = q + p + 1)
                (h1 : (q + 1) + p = r₁) (h2 : (q + 1) + p = r₂) (w : P.X (q + 1)),
                (eqToHom (congrArg P.X hr₁)).hom (((f : Cochain P P p).v (q + 1) r₁ h1).hom w) =
                  (eqToHom (congrArg P.X hr₂)).hom
                    (((f : Cochain P P p).v (q + 1) r₂ h2).hom w) :=
              fun r₁ r₂ hr₁ hr₂ h1 h2 w ↦ by subst hr₁; subst hr₂; rfl
            exact hf_tr (q + (p + 1)) (q + 1 + p) hsum_deg hsum_deg2 (by omega) rfl _
        change (P.d (q + p) (q + p + 1)).hom (((f : Cochain P P p).v q (q + p) rfl).hom y.val) =
          (eqToHom (congrArg P.X hsum_deg)).hom
            (((δ p (p + 1) (f : Cochain P P p)).v q (q + (p + 1)) rfl).hom y.val) +
          (p.negOnePow : ℤ) • (eqToHom (congrArg P.X hsum_deg2)).hom
            (((f : Cochain P P p).v (q + 1) (q + 1 + p) rfl).hom ((P.d q (q + 1)).hom y.val))
        have hcancel : ∀ u v : P.X (q + p + 1),
            u = u + ((p + 1).negOnePow : ℤ) • v + (p.negOnePow : ℤ) • v := fun u v ↦ by
          rw [add_assoc u, ← add_zsmul, show ((p + 1).negOnePow : ℤ) + (p.negOnePow : ℤ) = 0 by
            rw [Int.negOnePow_succ, Units.val_neg, neg_add_cancel], zero_zsmul, add_zero]
        rw [hLHS]; exact hcancel _ _)

variable (R₀) in
/-- The `R₀`-algebra map `tiltingDGEnd R₀ T →ₐ[R₀] Aᵐᵒᵖ` from `φ₀ : A ≃ₐ[R₀] (End T)ᵐᵒᵖ`. -/
noncomputable def tiltingDGEndToOpAlgHom
    (T : HomotopyCategory.Bounded (finiteProjectiveModules B).FullSubcategory)
    (φ₀ : A ≃ₐ[R₀] (End T)ᵐᵒᵖ) :
    tiltingDGEnd R₀ T →ₐ[R₀] Aᵐᵒᵖ :=
  let endToOpA : End T ≃ₐ[R₀] Aᵐᵒᵖ :=
    { toFun := fun e ↦ op (φ₀.symm (op e))
      invFun := fun a ↦ unop (φ₀ (unop a))
      left_inv := fun e ↦ by simp
      right_inv := fun a ↦ by simp
      map_mul' := fun e₁ e₂ ↦ by rw [op_mul, map_mul, ← op_mul]
      map_add' := fun e₁ e₂ ↦ by simp
      map_smul' := fun r e ↦ by simp }
  endToOpA.toAlgHom.comp (tiltingDGEndToEndAlgHom R₀ T)

/-- The DG `(tiltingDGEnd R₀ T, Aᵐᵒᵖ)`-bimodule `X_A` with underlying right DG `Aᵐᵒᵖ`-module
`freeObj (trivialOpDGAlgebra R₀ A)` and left action via `tiltingDGEndToOpAlgHom R₀ T φ₀`. -/
noncomputable def tiltingBimoduleA
    (T : HomotopyCategory.Bounded (finiteProjectiveModules B).FullSubcategory)
    (φ₀ : A ≃ₐ[R₀] (End T)ᵐᵒᵖ) :
    DGBimoduleCat.{u, u, u, u} (tiltingDGEnd_isDGAlgebra R₀ T)
      (DGDerivedCompare.trivialOpDGAlgebra R₀ A) :=
  let π := tiltingDGEndToOpAlgHom R₀ T φ₀
  let M := (DGKProjective.freeObj (DGDerivedCompare.trivialOpDGAlgebra R₀ A)).toDG
  let _ : Module Aᵐᵒᵖ M.carrier := (inferInstance : Module Aᵐᵒᵖ Aᵐᵒᵖ)
  let _ : Module (tiltingDGEnd R₀ T) M.carrier := Module.compHom M.carrier π.toRingHom
  mkDGBimodule (tiltingDGEnd_isDGAlgebra R₀ T) M
    (instMod := inferInstance)
    (instTower := ⟨fun r γ x ↦ by
      change π (r • γ) * x = r • (π γ * x); rw [map_smul, smul_mul_assoc]⟩)
    (instComm := ⟨fun γ b x ↦ by
      change π γ * (x * unop b) = (π γ * x) * unop b
      exact (mul_assoc (π γ) x (unop b)).symm⟩)
    (instGraded := ⟨fun {p q γ x} hγ hx ↦ by
      change x ∈ trivialGrading R₀ Aᵐᵒᵖ q at hx
      change π γ * x ∈ trivialGrading R₀ Aᵐᵒᵖ (p + q)
      rw [mem_trivialGrading_iff] at hx ⊢
      rcases hx with rfl | rfl
      · by_cases hp : p = 0
        · subst hp; exact Or.inl (add_zero 0)
        · right
          have h0 : tiltingDGEndToEndAlgHom R₀ T γ = 0 :=
            tiltingDGEndToEndAlgHom_eq_zero_of_mem_grading_ne T hp hγ
          have hπ0 : π γ = 0 := by
            change op (φ₀.symm (op (tiltingDGEndToEndAlgHom R₀ T γ))) = 0
            rw [h0, MulOpposite.op_zero, map_zero, MulOpposite.op_zero]
          rw [hπ0, zero_mul]
      · exact Or.inr (mul_zero _)⟩)
    (fun {p γ} _ x ↦ by
      change (0 : Aᵐᵒᵖ) = π (tiltingDGEndDiff R₀ T γ) * x + p.negOnePow • (π γ * 0)
      have h0 : tiltingDGEndToEndAlgHom R₀ T (tiltingDGEndDiff R₀ T γ) = 0 :=
        tiltingDGEndToEndAlgHom_diff T γ
      have hπ0 : π (tiltingDGEndDiff R₀ T γ) = 0 := by
        change op (φ₀.symm (op (tiltingDGEndToEndAlgHom R₀ T (tiltingDGEndDiff R₀ T γ)))) = 0
        rw [h0, MulOpposite.op_zero, map_zero, MulOpposite.op_zero]
      rw [hπ0, zero_mul, mul_zero, smul_zero, add_zero])

/-- Canonical derived-category isomorphism identifying `(derivedTensorFunctor X_P).obj Γ` with
`(boundedProjectiveToDerived B).obj T`. -/
noncomputable def derivedTensorBimodulePFreeIso [HasDerivedCategory.{w₂} (ModuleCat.{u} B)]
    (T : HomotopyCategory.Bounded (finiteProjectiveModules B).FullSubcategory) :
    (DGKeller.derivedTensorFunctor (tiltingBimoduleP (R₀ := R₀) T)).obj
        (DGKProjective.freeKProjectiveObj (tiltingDGEnd_isDGAlgebra R₀ T)) ≅
      (boundedProjectiveToDerived B).obj T :=
  DGKeller.derivedTensorFunctorFreeIso (tiltingBimoduleP (R₀ := R₀) T) ≪≫
    (DGDerivedCompare.dgClosedCompToDerivedIso R₀ B).app
      (ForgetEnrichment.of _ (DGDerivedCompare.ofCochainObj R₀ B (tiltingRepComplex T))) ≪≫
    DerivedCategory.Q.mapIso (DGDerivedCompare.toCochainObjOfCochainObjIso (tiltingRepComplex T)) ≪≫
    tiltingRepDerivedIso T

/-- Canonical derived-category isomorphism identifying `(derivedTensorFunctor X_A).obj Γ` with
`A[0]`. -/
noncomputable def derivedTensorBimoduleAFreeIso [HasDerivedCategory.{w₁} (ModuleCat.{u} A)]
    (T : HomotopyCategory.Bounded (finiteProjectiveModules B).FullSubcategory)
    (φ₀ : A ≃ₐ[R₀] (End T)ᵐᵒᵖ) :
    (DGKeller.derivedTensorFunctor (tiltingBimoduleA (R₀ := R₀) T φ₀)).obj
        (DGKProjective.freeKProjectiveObj (tiltingDGEnd_isDGAlgebra R₀ T)) ≅
      (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A) :=
  DGKeller.derivedTensorFunctorFreeIso (tiltingBimoduleA (R₀ := R₀) T φ₀) ≪≫
    DGDerivedCompare.toDerivedFunctorFreeIso R₀ A

/-- Conjugation formula for `derivedTensorFunctor X` on closed endomorphisms of the free generator
`Γ`, landing in `DerivedCategory.Q.map (toCochainMap ...)`. -/
theorem derivedTensorFunctor_map_freeEnd_conj
    {C : Type u} [Ring C] [Algebra R₀ C] [HasDerivedCategory.{w₁} (ModuleCat.{u} C)]
    {Γ : Type u} [Ring Γ] [Algebra R₀ Γ]
    {Γₙ : ℤ → Submodule R₀ Γ} [GradedAlgebra Γₙ] {dΓ : Γ →ₗ[R₀] Γ} {hΓ : IsDGAlgebra Γₙ dΓ}
    (X : DGBimoduleCat.{u, u, u, u} hΓ (DGDerivedCompare.trivialOpDGAlgebra R₀ C))
    (g : ForgetEnrichment.of (CochainComplex (ModuleCat.{u} R₀) ℤ) (DGKProjective.freeObj hΓ) ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat.{u} R₀) ℤ) (DGKProjective.freeObj hΓ)) :
    let e := DGKeller.derivedTensorFunctorFreeIso X ≪≫
      (DGDerivedCompare.dgClosedCompToDerivedIso R₀ C).app
        (ForgetEnrichment.of _ X.toDGRightModuleCat.toCurved)
    e.inv ≫
        (DGKeller.derivedTensorFunctor X).map
          (ObjectProperty.homMk (P := DGKProjective.IsKProjectiveDG hΓ)
            (X := DGKProjective.freeKProjectiveObj hΓ)
            (Y := DGKProjective.freeKProjectiveObj hΓ)
            ((dgClosedToHomotopy R₀).map g)) ≫
        e.hom =
      DerivedCategory.Q.map (DGDerivedCompare.toCochainMap
        ((DGKeller.freeTensorBimoduleClosedIso X).inv ≫
          (DGKeller.tensorBimoduleClosedFunctor X).map g ≫
          (DGKeller.freeTensorBimoduleClosedIso X).hom)) := by
  intro e
  let e1 := (DGKeller.dgClosedCompTensorHomotopyIso X).app
    (ForgetEnrichment.of _ (DGKProjective.freeObj hΓ))
  let e2 := (dgClosedToHomotopy R₀).mapIso (DGKeller.freeTensorBimoduleClosedIso X)
  let e3 := (DGDerivedCompare.dgClosedCompToDerivedIso R₀ C).app
    (ForgetEnrichment.of _ X.toDGRightModuleCat.toCurved)
  have h1 : e1.inv ≫
      (DGKeller.tensorBimoduleHomotopyFunctor X).map ((dgClosedToHomotopy R₀).map g) ≫
      e1.hom =
      (dgClosedToHomotopy R₀).map ((DGKeller.tensorBimoduleClosedFunctor X).map g) := by
    have hnat := (DGKeller.dgClosedCompTensorHomotopyIso X).hom.naturality g
    dsimp only [Functor.comp_map] at hnat
    rw [Iso.inv_comp_eq]
    exact hnat
  have h2 : e2.inv ≫
      (dgClosedToHomotopy R₀).map ((DGKeller.tensorBimoduleClosedFunctor X).map g) ≫
      e2.hom =
      (dgClosedToHomotopy R₀).map
        ((DGKeller.freeTensorBimoduleClosedIso X).inv ≫
          (DGKeller.tensorBimoduleClosedFunctor X).map g ≫
          (DGKeller.freeTensorBimoduleClosedIso X).hom) := by
    simp [e2]
  have h3 : e3.inv ≫
      (DGDerivedCompare.toDerivedFunctor R₀ C).map
        ((dgClosedToHomotopy R₀).map
          ((DGKeller.freeTensorBimoduleClosedIso X).inv ≫
            (DGKeller.tensorBimoduleClosedFunctor X).map g ≫
            (DGKeller.freeTensorBimoduleClosedIso X).hom)) ≫
      e3.hom =
      DerivedCategory.Q.map (DGDerivedCompare.toCochainMap
        ((DGKeller.freeTensorBimoduleClosedIso X).inv ≫
          (DGKeller.tensorBimoduleClosedFunctor X).map g ≫
          (DGKeller.freeTensorBimoduleClosedIso X).hom)) := by
    have hnat := (DGDerivedCompare.dgClosedCompToDerivedIso R₀ C).hom.naturality
      ((DGKeller.freeTensorBimoduleClosedIso X).inv ≫
        (DGKeller.tensorBimoduleClosedFunctor X).map g ≫
        (DGKeller.freeTensorBimoduleClosedIso X).hom)
    dsimp only [Functor.comp_map] at hnat
    rw [Iso.inv_comp_eq]
    exact hnat
  have hL : e.inv ≫
      (DGKeller.derivedTensorFunctor X).map
        (ObjectProperty.homMk (P := DGKProjective.IsKProjectiveDG hΓ)
          (X := DGKProjective.freeKProjectiveObj hΓ)
          (Y := DGKProjective.freeKProjectiveObj hΓ)
          ((dgClosedToHomotopy R₀).map g)) ≫
      e.hom =
    e3.inv ≫
      (DGDerivedCompare.toDerivedFunctor R₀ C).map
        (e2.inv ≫
          (e1.inv ≫
            (DGKeller.tensorBimoduleHomotopyFunctor X).map ((dgClosedToHomotopy R₀).map g) ≫
            e1.hom) ≫
          e2.hom) ≫
      e3.hom := by
    change (e3.inv ≫ (DGDerivedCompare.toDerivedFunctor R₀ C).map (e2.inv ≫ e1.inv)) ≫
      (DGDerivedCompare.toDerivedFunctor R₀ C).map
        ((DGKeller.tensorBimoduleHomotopyFunctor X).map ((dgClosedToHomotopy R₀).map g)) ≫
      ((DGDerivedCompare.toDerivedFunctor R₀ C).map (e1.hom ≫ e2.hom) ≫ e3.hom) = _
    simp only [Category.assoc, Functor.map_comp]
  rw [hL, h1, h2, h3]

/-- Identification of endomorphisms of the free K-projective generator `Γ` with `End T`. -/
noncomputable def freeKProjectiveEndEquivEnd
    (T : HomotopyCategory.Bounded (finiteProjectiveModules B).FullSubcategory) :
    (DGKProjective.freeKProjectiveObj (tiltingDGEnd_isDGAlgebra R₀ T) ⟶
      DGKProjective.freeKProjectiveObj (tiltingDGEnd_isDGAlgebra R₀ T)) ≃ End T :=
  let hΓ := tiltingDGEnd_isDGAlgebra R₀ T
  let eObj : (DGKProjective.freeKProjectiveObj hΓ ⟶ DGKProjective.freeKProjectiveObj hΓ) ≃
      (DGKProjective.freeHomotopyObj hΓ ⟶ DGKProjective.freeHomotopyObj hΓ) :=
    ⟨fun f ↦ f.hom, fun f ↦ ObjectProperty.homMk f, fun _ ↦ rfl, fun _ ↦ rfl⟩
  eObj.trans ((DGKProjective.freeHomLinearEquivCohomologyZero hΓ
    (DGKProjective.freeObj hΓ)).toEquiv.trans (tiltingDGEndCohomologyZeroEquivEnd R₀ T).toEquiv)

/-- A degree-`0` cycle of `freeObj hΓ` lies in the degree-`0` graded piece `𝒢 0`. -/
theorem freeObj_cyclesDeg_zero_mem_grading {Γ : Type u} [Ring Γ] [Algebra R₀ Γ]
    {𝒢 : ℤ → Submodule R₀ Γ} [GradedAlgebra 𝒢] {dΓ : Γ →ₗ[R₀] Γ} (hΓ : IsDGAlgebra 𝒢 dΓ)
    (z : (DGKProjective.freeObj hΓ).toDG.isDGRightModule.cyclesDeg 0) : z.val.val ∈ 𝒢 0 :=
  (DGKProjective.freeObj hΓ).toDG.isDGRightModule.mem_cyclesDeg.mp z.property

private theorem freeHomLinearEquivCohomologyZero_closedHomFromFree {Γ : Type u} [Ring Γ]
    [Algebra R₀ Γ] {𝒢 : ℤ → Submodule R₀ Γ} [GradedAlgebra 𝒢] {dΓ : Γ →ₗ[R₀] Γ}
    (hΓ : IsDGAlgebra 𝒢 dΓ) (M : CurvedDGRightModuleCat.{u, u, u} hΓ.isCurvedDGAlgebra_zero)
    (z : M.toDG.isDGRightModule.cyclesDeg 0) :
    DGKProjective.freeHomLinearEquivCohomologyZero hΓ M
        ((dgClosedToHomotopy R₀).map (DGKProjective.closedHomFromFree hΓ M z)) =
      ⟨Submodule.Quotient.mk z.val, M.toDG.isDGRightModule.mem_cohomologyGrading.mpr
        ⟨z.val, M.toDG.isDGRightModule.mem_cyclesDeg.mp z.property, rfl⟩⟩ := by
  apply (DGKProjective.freeHomLinearEquivCohomologyZero hΓ M).symm.injective
  rw [LinearEquiv.symm_apply_apply, DGKProjective.freeHomLinearEquivCohomologyZero_symm_mk]

/-- Every endomorphism of `freeKProjectiveObj hΓ` is represented by `closedHomFromFree` of a
degree-`0` cycle. -/
theorem freeKProjective_hom_eq_closedHomFromFree {Γ : Type u} [Ring Γ] [Algebra R₀ Γ]
    {𝒢 : ℤ → Submodule R₀ Γ} [GradedAlgebra 𝒢] {dΓ : Γ →ₗ[R₀] Γ} (hΓ : IsDGAlgebra 𝒢 dΓ)
    (f : DGKProjective.freeKProjectiveObj hΓ ⟶ DGKProjective.freeKProjectiveObj hΓ) :
    ∃ z : (DGKProjective.freeObj hΓ).toDG.isDGRightModule.cyclesDeg 0, f = ObjectProperty.homMk
      ((dgClosedToHomotopy R₀).map
        (DGKProjective.closedHomFromFree hΓ (DGKProjective.freeObj hΓ) z)) := by
  obtain ⟨f₀, hf₀⟩ := (dgClosedToHomotopy R₀).map_surjective f.hom
  refine ⟨DGKProjective.evalOneCycle hΓ (DGKProjective.freeObj hΓ) f₀, ?_⟩
  apply ObjectProperty.hom_ext
  rw [← hf₀, ← DGKProjective.closedHom_eq_closedHomFromFree_evalOneCycle hΓ _ f₀]; rfl

/-- Evaluation of `freeKProjectiveEndEquivEnd` on `closedHomFromFree` of a degree-`0` cycle. -/
theorem freeKProjectiveEndEquivEnd_closedHomFromFree
    (T : HomotopyCategory.Bounded (finiteProjectiveModules B).FullSubcategory)
    (z : (DGKProjective.freeObj (tiltingDGEnd_isDGAlgebra R₀ T)).toDG.isDGRightModule.cyclesDeg 0) :
    freeKProjectiveEndEquivEnd (R₀ := R₀) T (ObjectProperty.homMk
        ((dgClosedToHomotopy R₀).map
          (DGKProjective.closedHomFromFree (tiltingDGEnd_isDGAlgebra R₀ T)
            (DGKProjective.freeObj (tiltingDGEnd_isDGAlgebra R₀ T)) z))) =
      tiltingDGEndToEndAlgHom R₀ T z.val.val :=
  (congrArg (tiltingDGEndCohomologyZeroEquivEnd R₀ T)
    (freeHomLinearEquivCohomologyZero_closedHomFromFree (tiltingDGEnd_isDGAlgebra R₀ T)
      (DGKProjective.freeObj (tiltingDGEnd_isDGAlgebra R₀ T)) z)).trans
    (tiltingDGEndCohomologyZeroEquivEnd_mk R₀ T z)

/-- Underlying direct-sum value of `(toCochainObjOfCochainObjIso P).inv.f p`. -/
theorem toCochainVal_toCochainObjOfCochainObjIso_inv
    (P : CochainComplex (ModuleCat.{u} B) ℤ) (p : ℤ) (x : P.X p) :
    DGDerivedCompare.toCochainVal
        (((DGDerivedCompare.toCochainObjOfCochainObjIso (R₀ := R₀) P).inv.f p).hom x) =
      DirectSum.of (fun r ↦ DGDerivedCompare.AsOpRight R₀ B (P.X r)) p ⟨x⟩ :=
  DGDerivedCompare.toCochainVal_mk _ _

end TiltingBimodules

end TauCeti.DGTilting
