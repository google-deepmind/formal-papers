module

public import TauCeti.CategoryTheory.DG.Functor.Category
public import TauCeti.CategoryTheory.DG.QuasiEquivalence
public import TauCeti.CategoryTheory.DG.SingleObj

/-!
# Natural Homotopies and Two-Out-of-Three Laws for DG Categories

For differential graded categories `C` and `D` over a commutative ring `R`
(`TauCeti.DGCategory R C`), closed degree-zero DG natural transformations `DGNatTrans F G` admit
chain-level natural homotopies (`TauCeti.DGNatTrans.NatHomotopy`) forming an `R`-linear equivalence
relation compatible with vertical whiskering and descending to equality on `H⁰`. Pointwise homotopy
equivalences (`TauCeti.DGNatTrans.IsNaturalQuasiIso`) induce natural isomorphisms on `H⁰`,
quasi-isomorphisms on Hom cochain complexes, and equivalence of `IsQuasiFullyFaithful` and
`IsQuasiEquivalence` between `F` and `G`. We then prove cancellation, two-out-of-three, and opposite
laws for `IsQuasiFullyFaithful` and `IsQuasiEquivalence`.

## Main declarations

* `TauCeti.exists_homotopy_inv_of_isIso_homOf`, `TauCeti.dgPrecompCochainMap`,
  `TauCeti.dgPostcompCochainMap`, `TauCeti.quasiIso_dgPrecompCochainMap_of_isIso_homOf`, and
  `TauCeti.quasiIso_dgPostcompCochainMap_of_isIso_homOf`.
* `TauCeti.DGNatTrans.NatHomotopy`, `TauCeti.DGNatTrans.IsHomotopic`, and
  `TauCeti.DGNatTrans.IsNaturalQuasiIso` (`IsHomotopic.mapDGHomotopyCategory_eq`,
  `IsNaturalQuasiIso.mapDGHomotopyCategoryIso`, `IsNaturalQuasiIso.isQuasiFullyFaithful_iff`,
  `IsNaturalQuasiIso.isQuasiEquivalence_iff`), with `[Nontrivial R]` witnesses
  `exists_isHomotopic`, `exists_not_isHomotopic`, `exists_isNaturalQuasiIso`, and
  `exists_not_isNaturalQuasiIso`.
* `CategoryTheory.EnrichedFunctor.IsQuasiFullyFaithful.of_comp_right`,
  `CategoryTheory.EnrichedFunctor.isQuasiFullyFaithful_comp_iff_of_right`,
  `CategoryTheory.EnrichedFunctor.IsQuasiFullyFaithful.of_comp_left`,
  `CategoryTheory.EnrichedFunctor.isQuasiFullyFaithful_comp_iff_of_left`,
  `CategoryTheory.EnrichedFunctor.IsQuasiEquivalence.comp`,
  `CategoryTheory.EnrichedFunctor.IsQuasiEquivalence.of_comp_right`,
  `CategoryTheory.EnrichedFunctor.IsQuasiEquivalence.of_comp_left`, and
  `CategoryTheory.EnrichedFunctor.isQuasiEquivalence_op_iff`.

## References

* Yanbo Li, Zeren Zheng, *Derivations and Hochschild cohomology of zigzag algebras*,
  arXiv:2303.00349 (2023) (source licensed under CC BY 4.0).
-/

public section

open CategoryTheory Limits ZeroObject HomologicalComplex

universe v u₁ u₂ u₃

namespace TauCeti
section HomComplexComposition
variable (R : Type v) [CommRing R] {C : Type u₁} [DGCategory R C]

private lemma dgHomComplex_d_neg_one_zero {X Y : C} (h : DGHom R (-1) X Y) :
    ((dgHomComplex R X Y).d (-1) 0).hom h = dgDifferential R (-1) h := rfl

private lemma dgCompZero_sub_dgId_mem_dgBoundaries {X Y : C}
    {f : DGHom R 0 X Y} {g : DGHom R 0 Y X} (hf : f ∈ dgCycles R X Y) (hg : g ∈ dgCycles R Y X)
    (h : DGHomotopyCategory.homOf R f hf ≫ DGHomotopyCategory.homOf R g hg =
      𝟙 (DGHomotopyCategory.of R X)) :
    dgCompZero R f g - dgId R X ∈ dgBoundaries R X X := by
  rw [← DGHomotopyCategory.homOf_eq_iff R (dgCompZero_mem_dgCycles R hf hg)
      ((mem_dgCycles R).mpr (dgDifferential_dgId R X)),
    ← DGHomotopyCategory.homOf_comp R f g hf hg, DGHomotopyCategory.homOf_dgId]
  exact h

/-- A closed degree-zero morphism `f` whose class in `H⁰(C)` is an isomorphism admits a closed
degree-zero homotopy inverse `g` with degree-`(-1)` contracting homotopies on both sides. -/
theorem exists_homotopy_inv_of_isIso_homOf {X Y : C} (f : DGHom R 0 X Y)
    (hf : f ∈ dgCycles R X Y) (hIso : IsIso (DGHomotopyCategory.homOf R f hf)) :
    ∃ (g : DGHom R 0 Y X) (_ : g ∈ dgCycles R Y X) (u : DGHom R (-1) X X) (v : DGHom R (-1) Y Y),
      dgDifferential R (-1) u = dgCompZero R f g - dgId R X ∧
      dgDifferential R (-1) v = dgCompZero R g f - dgId R Y := by
  let e := asIso (DGHomotopyCategory.homOf R f hf)
  obtain ⟨g, hg, hge⟩ := DGHomotopyCategory.exists_homOf_eq R e.inv
  obtain ⟨u, hu⟩ := (mem_dgBoundaries R).mp
    (dgCompZero_sub_dgId_mem_dgBoundaries R hf hg (hge ▸ e.hom_inv_id))
  obtain ⟨v, hv⟩ := (mem_dgBoundaries R).mp
    (dgCompZero_sub_dgId_mem_dgBoundaries R hg hf (hge ▸ e.inv_hom_id))
  exact ⟨g, hg, u, v, hu, hv⟩

/-- Precomposition with a closed degree-zero morphism `f ∈ dgCycles R X' X` on `dgHomComplex`. -/
@[expose] noncomputable def dgPrecompCochainMap {X' X : C} (f : DGHom R 0 X' X)
    (hf : f ∈ dgCycles R X' X)
    (Y : C) : dgHomComplex R X Y ⟶ dgHomComplex R X' Y where
  f k := ModuleCat.ofHom { toFun u := dgComp R f u (zero_add k)
                           map_add' u v := dgComp_add R f u v (zero_add k)
                           map_smul' r u := dgComp_smul R r f u (zero_add k) }
  comm' p q hpq := by
    obtain rfl : p + 1 = q := hpq; ext u
    change dgDifferential R p (dgComp R f u (zero_add p)) =
      dgComp R f (dgDifferential R p u) (zero_add (p + 1))
    rw [dgDifferential_dgComp, (mem_dgCycles R).mp hf, zero_dgComp, zero_add,
      Int.negOnePow_zero, one_smul]

/-- Identification of `dgPrecompCochainMap` with enriched right whiskering. -/
theorem dgPrecompCochainMap_def {X' X : C} (f : DGHom R 0 X' X) (hf : f ∈ dgCycles R X' X)
    (Y : C) : dgPrecompCochainMap R f hf Y =
      eHomWhiskerRight (CochainComplex (ModuleCat.{v} R) ℤ) (dgClosedHomOf R f hf)
        (ForgetEnrichment.of (CochainComplex (ModuleCat.{v} R) ℤ) Y) := by
  ext k u; have hr := eHomWhiskerRight_f_apply R (dgClosedHomOf R f hf)
    (ForgetEnrichment.of (CochainComplex (ModuleCat.{v} R) ℤ) Y) k u
  rw [dgClosedHom_dgClosedHomOf] at hr; exact hr.symm

/-- Degree-`k` component of `dgPrecompCochainMap R f hf Y` acts by `dgComp R f -`. -/
@[simp, grind =] theorem dgPrecompCochainMap_f_apply {X' X : C} (f : DGHom R 0 X' X)
    (hf : f ∈ dgCycles R X' X) (Y : C) (k : ℤ) (u : DGHom R k X Y) :
    ((dgPrecompCochainMap R f hf Y).f k).hom u = dgComp R f u (zero_add k) := by rfl

/-- Precomposing with `dgId R X` induces the identity cochain map. -/
@[simp] theorem dgPrecompCochainMap_dgId (X Y : C) :
    dgPrecompCochainMap R (dgId R X) ((mem_dgCycles R).mpr (dgDifferential_dgId R X)) Y =
      𝟙 (dgHomComplex R X Y) := by ext k u; exact dgId_dgComp R u

/-- Precomposition with `dgCompZero R f' f` factors contravariantly as a composite. -/
@[simp] theorem dgPrecompCochainMap_dgCompZero {X'' X' X : C} (f' : DGHom R 0 X'' X')
    (f : DGHom R 0 X' X) (hf' : f' ∈ dgCycles R X'' X') (hf : f ∈ dgCycles R X' X) (Y : C) :
    dgPrecompCochainMap R (dgCompZero R f' f) (dgCompZero_mem_dgCycles R hf' hf) Y =
      dgPrecompCochainMap R f hf Y ≫ dgPrecompCochainMap R f' hf' Y := by
  ext k u; simp only [dgPrecompCochainMap_f_apply, dgCompZero_def, HomologicalComplex.comp_f,
    ModuleCat.hom_comp, LinearMap.comp_apply]
  exact dgComp_assoc R f' f u (zero_add 0) (zero_add k) (by omega)

/-- Postcomposition with a closed degree-zero morphism `g ∈ dgCycles R Y Y'` on `dgHomComplex`. -/
@[expose] noncomputable def dgPostcompCochainMap {Y Y' : C} (g : DGHom R 0 Y Y')
    (hg : g ∈ dgCycles R Y Y')
    (X : C) : dgHomComplex R X Y ⟶ dgHomComplex R X Y' where
  f k := ModuleCat.ofHom { toFun u := dgComp R u g (add_zero k)
                           map_add' u v := add_dgComp R u v g (add_zero k)
                           map_smul' r u := smul_dgComp R r u g (add_zero k) }
  comm' p q hpq := by
    obtain rfl : p + 1 = q := hpq; ext u
    change dgDifferential R p (dgComp R u g (add_zero p)) =
      dgComp R (dgDifferential R p u) g (add_zero (p + 1))
    rw [dgDifferential_dgComp, (mem_dgCycles R).mp hg, dgComp_zero, smul_zero, add_zero]

/-- Identification of `dgPostcompCochainMap` with enriched left whiskering. -/
theorem dgPostcompCochainMap_def {Y Y' : C} (g : DGHom R 0 Y Y') (hg : g ∈ dgCycles R Y Y')
    (X : C) : dgPostcompCochainMap R g hg X =
      eHomWhiskerLeft (CochainComplex (ModuleCat.{v} R) ℤ)
        (ForgetEnrichment.of (CochainComplex (ModuleCat.{v} R) ℤ) X) (dgClosedHomOf R g hg) := by
  ext k u; have hl := eHomWhiskerLeft_f_apply R
    (ForgetEnrichment.of (CochainComplex (ModuleCat.{v} R) ℤ) X) (dgClosedHomOf R g hg) k u
  rw [dgClosedHom_dgClosedHomOf] at hl; exact hl.symm

/-- Degree-`k` component of `dgPostcompCochainMap R g hg X` acts by `dgComp R - g`. -/
@[simp, grind =] theorem dgPostcompCochainMap_f_apply {Y Y' : C} (g : DGHom R 0 Y Y')
    (hg : g ∈ dgCycles R Y Y') (X : C) (k : ℤ) (u : DGHom R k X Y) :
    ((dgPostcompCochainMap R g hg X).f k).hom u = dgComp R u g (add_zero k) := by rfl

/-- Postcomposing with `dgId R Y` induces the identity cochain map. -/
@[simp] theorem dgPostcompCochainMap_dgId (X Y : C) :
    dgPostcompCochainMap R (dgId R Y) ((mem_dgCycles R).mpr (dgDifferential_dgId R Y)) X =
      𝟙 (dgHomComplex R X Y) := by ext k u; exact dgComp_dgId R u

/-- Postcomposition with `dgCompZero R g g'` factors covariantly as a composite. -/
@[simp] theorem dgPostcompCochainMap_dgCompZero {Y Y' Y'' : C} (g : DGHom R 0 Y Y')
    (g' : DGHom R 0 Y' Y'') (hg : g ∈ dgCycles R Y Y') (hg' : g' ∈ dgCycles R Y' Y'') (X : C) :
    dgPostcompCochainMap R (dgCompZero R g g') (dgCompZero_mem_dgCycles R hg hg') X =
      dgPostcompCochainMap R g hg X ≫ dgPostcompCochainMap R g' hg' X := by
  ext k u; simp only [dgPostcompCochainMap_f_apply, dgCompZero_def, HomologicalComplex.comp_f,
    ModuleCat.hom_comp, LinearMap.comp_apply]
  exact (dgComp_assoc R u g g' (add_zero k) (zero_add 0) (by omega)).symm

/-- Precomposition and postcomposition cochain maps commute on `dgHomComplex`. -/
theorem dgPrecompCochainMap_comp_dgPostcompCochainMap {X' X Y Y' : C}
    (f : DGHom R 0 X' X) (hf : f ∈ dgCycles R X' X)
    (g : DGHom R 0 Y Y') (hg : g ∈ dgCycles R Y Y') :
    dgPrecompCochainMap R f hf Y ≫ dgPostcompCochainMap R g hg X' =
      dgPostcompCochainMap R g hg X ≫ dgPrecompCochainMap R f hf Y' := by
  ext k u; simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    dgPrecompCochainMap_f_apply, dgPostcompCochainMap_f_apply]
  exact dgComp_assoc R f u g (zero_add k) (add_zero k) (by omega)

private noncomputable def dgPrecompHomotopy {X' X : C} {f f' : DGHom R 0 X' X}
    (hf : f ∈ dgCycles R X' X) (hf' : f' ∈ dgCycles R X' X)
    (h : DGHom R (-1) X' X) (hh : dgDifferential R (-1) h = f - f') (Y : C) :
    Homotopy (dgPrecompCochainMap R f hf Y) (dgPrecompCochainMap R f' hf' Y) where
  hom p q := if hpq : q + 1 = p then ModuleCat.ofHom
    { toFun u := dgComp R h u (by omega), map_add' u v := dgComp_add R h u v _
      map_smul' r u := dgComp_smul R r h u _ } else 0
  zero _ _ hpq := dite_eq_right_iff.mpr fun hrel ↦ (hpq hrel).elim
  comm p := by
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel p (p + 1) by simp),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (p - 1) p by simp),
      dite_eq_left (by omega : p + 1 = p + 1), dite_eq_left (by omega : p - 1 + 1 = p)]
    ext u; simp only [dgPrecompCochainMap, ModuleCat.hom_add, ModuleCat.hom_comp,
      ModuleCat.hom_ofHom, LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.coe_mk, AddHom.coe_mk]
    have hleib := dgHomComplex_d_dgComp R (neg_add_cancel 1) (rfl : p + 1 = p + 1)
      (sub_add_cancel p 1) h u (by omega : -1 + p = p - 1)
    rw [dgHomComplex_d_neg_one_zero R h, hh, Int.negOnePow_neg, Int.negOnePow_one,
      Units.neg_smul, one_smul] at hleib
    have heq : dgComp R (f - f') u (zero_add p) =
        ((dgHomComplex R X' Y).d (p - 1) p).hom (dgComp R h u (by omega)) +
          dgComp R h (((dgHomComplex R X Y).d p (p + 1)).hom u) (by omega) := by rw [hleib]; abel
    calc dgComp R f u (zero_add p)
        = dgComp R (f - f') u (zero_add p) + dgComp R f' u (zero_add p) := by
          rw [← add_dgComp, sub_add_cancel]
      _ = _ := by rw [heq]; abel

private noncomputable def dgPostcompHomotopy {Y Y' : C} {g g' : DGHom R 0 Y Y'}
    (hg : g ∈ dgCycles R Y Y') (hg' : g' ∈ dgCycles R Y Y')
    (k : DGHom R (-1) Y Y') (hk : dgDifferential R (-1) k = g - g') (X : C) :
    Homotopy (dgPostcompCochainMap R g hg X) (dgPostcompCochainMap R g' hg' X) where
  hom p q := if hpq : q + 1 = p then ModuleCat.ofHom
    { toFun u := p.negOnePow • dgComp R u k (by omega), map_add' u v := by rw [add_dgComp, smul_add]
      map_smul' r u := by rw [smul_dgComp, RingHom.id_apply, smul_comm] } else 0
  zero _ _ hpq := dite_eq_right_iff.mpr fun hrel ↦ (hpq hrel).elim
  comm p := by
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel p (p + 1) by simp),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (p - 1) p by simp),
      dite_eq_left (by omega : p + 1 = p + 1), dite_eq_left (by omega : p - 1 + 1 = p)]
    ext u; simp only [dgPostcompCochainMap, ModuleCat.hom_add, ModuleCat.hom_comp,
      ModuleCat.hom_ofHom, LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.coe_mk, AddHom.coe_mk]
    have hleib := dgHomComplex_d_dgComp R (rfl : p + 1 = p + 1) (neg_add_cancel 1)
      (sub_add_cancel p 1) u k (by omega : p + -1 = p - 1)
    rw [dgHomComplex_d_neg_one_zero R k, hk] at hleib
    rw [map_zsmul_unit ((dgHomComplex R X Y').d (p - 1) p).hom p.negOnePow _, hleib, smul_add,
      smul_smul, Int.units_mul_self, one_smul, Int.negOnePow_succ, Units.neg_smul]
    calc dgComp R u g (add_zero p)
        = dgComp R u (g - g') (add_zero p) + dgComp R u g' (add_zero p) := by
          rw [← dgComp_add, sub_add_cancel]
      _ = _ := by abel

/-- Precomposing `dgHomComplex` by any closed degree-zero morphism invertible in `H⁰(C)` is a
quasi-isomorphism. -/
theorem quasiIso_dgPrecompCochainMap_of_isIso_homOf {X' X : C} (f : DGHom R 0 X' X)
    (hf : f ∈ dgCycles R X' X) (hfIso : IsIso (DGHomotopyCategory.homOf R f hf)) (Y : C) :
    QuasiIso (dgPrecompCochainMap R f hf Y) := by
  obtain ⟨g, hg, u, v, hu, hv⟩ := exists_homotopy_inv_of_isIso_homOf R f hf hfIso
  refine (quasiIso_iff _).mpr fun n ↦ (quasiIsoAt_iff_isIso_homologyMap _ n).mpr
    ⟨⟨homologyMap (dgPrecompCochainMap R g hg Y) n, ?_, ?_⟩⟩
  · rw [← homologyMap_comp, ← dgPrecompCochainMap_dgCompZero, (dgPrecompHomotopy R
      (dgCompZero_mem_dgCycles R hg hf) ((mem_dgCycles R).mpr (dgDifferential_dgId R X))
      v hv Y).homologyMap_eq n, dgPrecompCochainMap_dgId, homologyMap_id]
  · rw [← homologyMap_comp, ← dgPrecompCochainMap_dgCompZero, (dgPrecompHomotopy R
      (dgCompZero_mem_dgCycles R hf hg) ((mem_dgCycles R).mpr (dgDifferential_dgId R X'))
      u hu Y).homologyMap_eq n, dgPrecompCochainMap_dgId, homologyMap_id]

/-- Postcomposing `dgHomComplex` by any closed degree-zero morphism invertible in `H⁰(C)` is a
quasi-isomorphism. -/
theorem quasiIso_dgPostcompCochainMap_of_isIso_homOf {Y Y' : C} (g : DGHom R 0 Y Y')
    (hg : g ∈ dgCycles R Y Y') (hgIso : IsIso (DGHomotopyCategory.homOf R g hg)) (X : C) :
    QuasiIso (dgPostcompCochainMap R g hg X) := by
  obtain ⟨f, hf, u, v, hu, hv⟩ := exists_homotopy_inv_of_isIso_homOf R g hg hgIso
  refine (quasiIso_iff _).mpr fun n ↦ (quasiIsoAt_iff_isIso_homologyMap _ n).mpr
    ⟨⟨homologyMap (dgPostcompCochainMap R f hf X) n, ?_, ?_⟩⟩
  · rw [← homologyMap_comp, ← dgPostcompCochainMap_dgCompZero, (dgPostcompHomotopy R
      (dgCompZero_mem_dgCycles R hg hf) ((mem_dgCycles R).mpr (dgDifferential_dgId R Y))
      u hu X).homologyMap_eq n, dgPostcompCochainMap_dgId, homologyMap_id]
  · rw [← homologyMap_comp, ← dgPostcompCochainMap_dgCompZero, (dgPostcompHomotopy R
      (dgCompZero_mem_dgCycles R hf hg) ((mem_dgCycles R).mpr (dgDifferential_dgId R Y'))
      v hv X).homologyMap_eq n, dgPostcompCochainMap_dgId, homologyMap_id]

end HomComplexComposition

namespace DGNatTrans
section Homotopy
variable {R : Type v} [CommRing R] {C : Type u₁} {D : Type u₂}
  [DGCategory R C] [DGCategory R D]
  {E F G H : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D}

/-- The components of `α : DGNatTrans F G` form a degree-zero natural family. -/
theorem isNatural_dgApp (α : DGNatTrans F G) :
    DGFunctor.IsNatural (F := ⟨F⟩) (G := ⟨G⟩) α.dgApp := by
  have helper : ∀ (F' G' : DGFunctor R C D)
      (β : DGNatTrans F'.toEnrichedFunctor G'.toEnrichedFunctor),
      DGFunctor.IsNatural (F := F') (G := G') β.dgApp := fun F' G' β ↦ by
    rw [DGFunctor.isNatural_def]; intro X Y p m f _ _; obtain rfl : p = m := by omega
    rw [mul_zero, Int.negOnePow_zero, one_smul]; exact β.dgComp_dgMap_dgApp f
  exact helper ⟨F⟩ ⟨G⟩ α

/-- Pointwise zero closed degree-zero DG natural transformation. -/
@[expose] noncomputable def zero (F G : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D) :
    DGNatTrans F G :=
  ofDGApp (fun _ ↦ 0) (fun X ↦ (dgCycles R (F.obj X) (G.obj X)).zero_mem)
    (fun _ _ ↦ by rw [dgComp_zero, zero_dgComp])

/-- Definitional formula for `DGNatTrans.zero`. -/
theorem zero_def (F G : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D) :
    zero F G = ofDGApp (fun _ ↦ 0) (fun X ↦ (dgCycles R (F.obj X) (G.obj X)).zero_mem)
      (fun _ _ ↦ by rw [dgComp_zero, zero_dgComp]) := rfl

/-- Pointwise sum of closed degree-zero DG natural transformations. -/
@[expose] noncomputable def add (α β : DGNatTrans F G) : DGNatTrans F G :=
  ofDGApp (fun X ↦ α.dgApp X + β.dgApp X)
    (fun X ↦ (dgCycles R _ _).add_mem (α.dgApp_mem_dgCycles X) (β.dgApp_mem_dgCycles X))
    (fun _ f ↦ by rw [dgComp_add, add_dgComp, α.dgComp_dgMap_dgApp f, β.dgComp_dgMap_dgApp f])

/-- Definitional formula for `DGNatTrans.add`. -/
theorem add_def (α β : DGNatTrans F G) : add α β = ofDGApp (fun X ↦ α.dgApp X + β.dgApp X)
    (fun X ↦ (dgCycles R _ _).add_mem (α.dgApp_mem_dgCycles X) (β.dgApp_mem_dgCycles X))
    (fun _ f ↦ by
      rw [dgComp_add, add_dgComp, α.dgComp_dgMap_dgApp f, β.dgComp_dgMap_dgApp f]) := rfl

/-- Pointwise negation of a closed degree-zero DG natural transformation. -/
@[expose] noncomputable def neg (α : DGNatTrans F G) : DGNatTrans F G :=
  ofDGApp (fun X ↦ -α.dgApp X) (fun X ↦ (dgCycles R _ _).neg_mem (α.dgApp_mem_dgCycles X))
    (fun _ f ↦ by rw [dgComp_neg, neg_dgComp, α.dgComp_dgMap_dgApp f])

/-- Definitional formula for `DGNatTrans.neg`. -/
theorem neg_def (α : DGNatTrans F G) : neg α = ofDGApp (fun X ↦ -α.dgApp X)
    (fun X ↦ (dgCycles R _ _).neg_mem (α.dgApp_mem_dgCycles X))
    (fun _ f ↦ by rw [dgComp_neg, neg_dgComp, α.dgComp_dgMap_dgApp f]) := rfl

/-- Pointwise `R`-scalar multiple of a closed degree-zero DG natural transformation. -/
@[expose] noncomputable def smul (r : R) (α : DGNatTrans F G) : DGNatTrans F G :=
  ofDGApp (fun X ↦ r • α.dgApp X) (fun X ↦ (dgCycles R _ _).smul_mem r (α.dgApp_mem_dgCycles X))
    (fun _ f ↦ by rw [dgComp_smul, smul_dgComp, α.dgComp_dgMap_dgApp f])

/-- Definitional formula for `DGNatTrans.smul`. -/
theorem smul_def (r : R) (α : DGNatTrans F G) : smul r α = ofDGApp (fun X ↦ r • α.dgApp X)
    (fun X ↦ (dgCycles R _ _).smul_mem r (α.dgApp_mem_dgCycles X))
    (fun _ f ↦ by rw [dgComp_smul, smul_dgComp, α.dgComp_dgMap_dgApp f]) := rfl

/-- Componentwise evaluation of `DGNatTrans.zero`. -/
@[simp, grind =] theorem dgApp_zero (X : C) : (zero F G).dgApp X = 0 :=
  dgApp_ofDGApp _ _ (fun _ _ ↦ by rw [dgComp_zero, zero_dgComp]) X

/-- Componentwise evaluation of `DGNatTrans.add`. -/
@[simp, grind =] theorem dgApp_add (α β : DGNatTrans F G) (X : C) :
    (add α β).dgApp X = α.dgApp X + β.dgApp X :=
  dgApp_ofDGApp _ _
    (fun _ f ↦ by rw [dgComp_add, add_dgComp, α.dgComp_dgMap_dgApp f, β.dgComp_dgMap_dgApp f]) X

/-- Componentwise evaluation of `DGNatTrans.neg`. -/
@[simp, grind =] theorem dgApp_neg (α : DGNatTrans F G) (X : C) : (neg α).dgApp X = -α.dgApp X :=
  dgApp_ofDGApp _ _ (fun _ f ↦ by rw [dgComp_neg, neg_dgComp, α.dgComp_dgMap_dgApp f]) X

/-- Componentwise evaluation of `DGNatTrans.smul`. -/
@[simp, grind =] theorem dgApp_smul (r : R) (α : DGNatTrans F G) (X : C) :
    (smul r α).dgApp X = r • α.dgApp X :=
  dgApp_ofDGApp _ _ (fun _ f ↦ by rw [dgComp_smul, smul_dgComp, α.dgComp_dgMap_dgApp f]) X

/-- Componentwise additive commutative group structure on `DGNatTrans F G`. -/
noncomputable instance instAddCommGroup : AddCommGroup (DGNatTrans F G) where
  add := add; zero := zero F G; neg := neg
  nsmul n α := smul (n : R) α; zsmul n α := smul (n : R) α
  add_assoc α β γ := ext_dgApp fun X ↦ by
    change ((α.add β).add γ).dgApp X = (α.add (β.add γ)).dgApp X; simp [add_assoc]
  zero_add α := ext_dgApp fun X ↦ by change ((zero F G).add α).dgApp X = α.dgApp X; simp
  add_zero α := ext_dgApp fun X ↦ by change (α.add (zero F G)).dgApp X = α.dgApp X; simp
  nsmul_zero α := ext_dgApp fun X ↦ by
    change (smul ((0 : ℕ) : R) α).dgApp X = (zero F G).dgApp X; simp
  nsmul_succ n α := ext_dgApp fun X ↦ by
    change (smul ((n + 1 : ℕ) : R) α).dgApp X = ((smul (n : R) α).add α).dgApp X
    simp [Nat.cast_add, add_smul]
  zsmul_zero' α := ext_dgApp fun X ↦ by
    change (smul ((0 : ℤ) : R) α).dgApp X = (zero F G).dgApp X; simp
  zsmul_succ' n α := ext_dgApp fun X ↦ by
    change (smul (Int.ofNat (n + 1) : R) α).dgApp X = ((smul (Int.ofNat n : R) α).add α).dgApp X
    simp [add_smul]
  zsmul_neg' n α := ext_dgApp fun X ↦ by
    change (smul (Int.negSucc n : R) α).dgApp X = (neg (smul (Int.ofNat (n + 1) : R) α)).dgApp X
    simp [Int.negSucc_eq, neg_smul, add_smul]
  neg_add_cancel α := ext_dgApp fun X ↦ by change ((neg α).add α).dgApp X = (zero F G).dgApp X; simp
  add_comm α β := ext_dgApp fun X ↦ by change (α.add β).dgApp X = (β.add α).dgApp X; simp [add_comm]

/-- Componentwise `R`-module structure on `DGNatTrans F G`. -/
noncomputable instance instModule : Module R (DGNatTrans F G) where
  smul := smul
  one_smul α := ext_dgApp fun X ↦ by change (smul (1 : R) α).dgApp X = α.dgApp X; simp
  mul_smul r s α := ext_dgApp fun X ↦ by
    change (smul (r * s) α).dgApp X = (smul r (smul s α)).dgApp X; simp [mul_smul]
  smul_zero r := ext_dgApp fun X ↦ by
    change (smul r (zero F G)).dgApp X = (zero F G).dgApp X; simp
  smul_add r α β := ext_dgApp fun X ↦ by
    change (smul r (add α β)).dgApp X = ((smul r α).add (smul r β)).dgApp X; simp [smul_add]
  add_smul r s α := ext_dgApp fun X ↦ by
    change (smul (r + s) α).dgApp X = ((smul r α).add (smul s α)).dgApp X; simp [add_smul]
  zero_smul α := ext_dgApp fun X ↦ by change (smul (0 : R) α).dgApp X = (zero F G).dgApp X; simp

/-- Every component of `0 : DGNatTrans F G` is `0`. -/
@[simp] theorem zero_dgApp (X : C) : (0 : DGNatTrans F G).dgApp X = 0 := dgApp_zero X

/-- Componentwise evaluation of `α + β`. -/
@[simp] theorem add_dgApp (α β : DGNatTrans F G) (X : C) :
    (α + β).dgApp X = α.dgApp X + β.dgApp X := dgApp_add α β X

/-- Componentwise evaluation of `-α`. -/
@[simp] theorem neg_dgApp (α : DGNatTrans F G) (X : C) : (-α).dgApp X = -α.dgApp X := dgApp_neg α X

/-- Componentwise evaluation of `α - β`. -/
@[simp] theorem sub_dgApp (α β : DGNatTrans F G) (X : C) :
    (α - β).dgApp X = α.dgApp X - β.dgApp X := by
  rw [sub_eq_add_neg, add_dgApp, neg_dgApp, sub_eq_add_neg]

/-- Componentwise evaluation of `r • α`. -/
@[simp] theorem smul_dgApp (r : R) (α : DGNatTrans F G) (X : C) :
    (r • α).dgApp X = r • α.dgApp X := dgApp_smul r α X

/-- `mapDGHomotopyCategory` maps `0 : DGNatTrans F G` to `0`. -/
@[simp] theorem mapDGHomotopyCategory_zero : (0 : DGNatTrans F G).mapDGHomotopyCategory = 0 := by
  ext X; obtain ⟨X, rfl⟩ := DGHomotopyCategory.of_surjective R X
  rw [mapDGHomotopyCategory_app_eq_homOf_dgApp, NatTrans.app_zero]
  change DGHomotopyCategory.homOf R _ _ = (0 : DGHomotopyCategory.of R (F.obj X) ⟶ _)
  rw [DGHomotopyCategory.homOf_eq_zero_iff, zero_dgApp]; exact (dgBoundaries R _ _).zero_mem

/-- `mapDGHomotopyCategory` preserves addition of closed degree-zero DG natural transformations. -/
@[simp] theorem mapDGHomotopyCategory_add (α β : DGNatTrans F G) :
    (α + β).mapDGHomotopyCategory = α.mapDGHomotopyCategory + β.mapDGHomotopyCategory := by
  ext X; obtain ⟨X, rfl⟩ := DGHomotopyCategory.of_surjective R X
  simp only [mapDGHomotopyCategory_app_eq_homOf_dgApp, NatTrans.app_add]
  change DGHomotopyCategory.homOf R ((α + β).dgApp X) _ =
    (DGHomotopyCategory.homOf R (α.dgApp X) _ : DGHomotopyCategory.of R (F.obj X) ⟶ _) +
      DGHomotopyCategory.homOf R (β.dgApp X) _
  rw [← DGHomotopyCategory.homOf_add, DGHomotopyCategory.homOf_eq_iff, add_dgApp, sub_self]
  exact (dgBoundaries R _ _).zero_mem

/-- `mapDGHomotopyCategory` respects negation of closed degree-zero DG natural transformations. -/
@[simp] theorem mapDGHomotopyCategory_neg (α : DGNatTrans F G) :
    (-α).mapDGHomotopyCategory = -α.mapDGHomotopyCategory := by
  rw [eq_neg_iff_add_eq_zero, ← mapDGHomotopyCategory_add, neg_add_cancel,
    mapDGHomotopyCategory_zero]

/-- `mapDGHomotopyCategory` respects `R`-scalar multiplication componentwise on `H⁰`. -/
@[simp] theorem mapDGHomotopyCategory_smul_app (r : R) (α : DGNatTrans F G)
    (X : DGHomotopyCategory R C) :
    (r • α).mapDGHomotopyCategory.app X = r • (α.mapDGHomotopyCategory.app X) := by
  obtain ⟨X, rfl⟩ := DGHomotopyCategory.of_surjective R X
  simp only [mapDGHomotopyCategory_app_eq_homOf_dgApp]
  change DGHomotopyCategory.homOf R ((r • α).dgApp X) _ =
    r • (DGHomotopyCategory.homOf R (α.dgApp X) _ : DGHomotopyCategory.of R (F.obj X) ⟶ _)
  rw [← DGHomotopyCategory.homOf_smul, DGHomotopyCategory.homOf_eq_iff, smul_dgApp, sub_self]
  exact (dgBoundaries R _ _).zero_mem

/-- A **differential graded natural homotopy** from `α` to `β` (`α, β : DGNatTrans F G`) is a
degree-`(-1)` Koszul-natural family `hom X` satisfying `d(hom X) = α.dgApp X - β.dgApp X`. -/
@[ext] structure NatHomotopy (α β : DGNatTrans F G) where
  /-- The degree-`(-1)` component `h_X : F(X) ⟶ G(X)` at `X : C`. -/
  hom (X : C) : DGHom R (-1) (F.obj X) (G.obj X)
  /-- Koszul-signed naturality of `hom` across all homogeneous morphisms. -/
  isNatural : DGFunctor.IsNatural (F := ⟨F⟩) (G := ⟨G⟩) hom
  /-- Boundary identity `d(h_X) = α_X - β_X` at every object `X : C`. -/
  dgDifferential_hom (X : C) : dgDifferential R (-1) (hom X) = α.dgApp X - β.dgApp X

/-- Reflexive natural homotopy given by `0`. -/
noncomputable def NatHomotopy.refl (α : DGNatTrans F G) : NatHomotopy α α :=
  ⟨0, DGFunctor.isNatural_zero (-1), fun _ ↦ by simp⟩

/-- Symmetric natural homotopy given by `-h.hom`. -/
noncomputable def NatHomotopy.symm {α β : DGNatTrans F G} (h : NatHomotopy α β) :
    NatHomotopy β α :=
  ⟨-h.hom, neg_one_smul R h.hom ▸ h.isNatural.smul (-1 : R),
    fun X ↦ by rw [Pi.neg_apply, map_neg, h.dgDifferential_hom, neg_sub]⟩

/-- Transitive natural homotopy given by `h₁.hom + h₂.hom`. -/
noncomputable def NatHomotopy.trans {α β γ : DGNatTrans F G} (h₁ : NatHomotopy α β)
    (h₂ : NatHomotopy β γ) : NatHomotopy α γ :=
  ⟨h₁.hom + h₂.hom, h₁.isNatural.add h₂.isNatural, fun X ↦ by
    rw [Pi.add_apply, map_add, h₁.dgDifferential_hom, h₂.dgDifferential_hom, sub_add_sub_cancel]⟩

/-- Pointwise addition of natural homotopies. -/
noncomputable def NatHomotopy.add {α₁ β₁ α₂ β₂ : DGNatTrans F G}
    (h₁ : NatHomotopy α₁ β₁) (h₂ : NatHomotopy α₂ β₂) : NatHomotopy (α₁ + α₂) (β₁ + β₂) :=
  ⟨h₁.hom + h₂.hom, h₁.isNatural.add h₂.isNatural, fun X ↦ by
    rw [Pi.add_apply, map_add, h₁.dgDifferential_hom, h₂.dgDifferential_hom, add_dgApp, add_dgApp]
    abel⟩

/-- Pointwise negation of a natural homotopy. -/
noncomputable def NatHomotopy.neg {α β : DGNatTrans F G} (h : NatHomotopy α β) :
    NatHomotopy (-α) (-β) :=
  ⟨-h.hom, neg_one_smul R h.hom ▸ h.isNatural.smul (-1 : R), fun X ↦ by
    rw [Pi.neg_apply, map_neg, h.dgDifferential_hom, neg_dgApp, neg_dgApp]; abel⟩

/-- Pointwise `R`-scalar multiplication of a natural homotopy. -/
noncomputable def NatHomotopy.smul (r : R) {α β : DGNatTrans F G} (h : NatHomotopy α β) :
    NatHomotopy (r • α) (r • β) :=
  ⟨r • h.hom, h.isNatural.smul r, fun X ↦ by
    rw [Pi.smul_apply, map_smul, h.dgDifferential_hom, smul_dgApp, smul_dgApp, smul_sub]⟩

/-- Left vertical whiskering of `h : NatHomotopy α β` by `γ : DGNatTrans E F`. -/
noncomputable def NatHomotopy.whiskerLeft (γ : DGNatTrans E F) {α β : DGNatTrans F G}
    (h : NatHomotopy α β) : NatHomotopy (γ.comp α) (γ.comp β) where
  hom X := dgComp R (γ.dgApp X) (h.hom X) (zero_add (-1))
  isNatural := (isNatural_dgApp γ).dgComp h.isNatural (zero_add (-1))
  dgDifferential_hom X := by
    rw [dgDifferential_dgComp, (mem_dgCycles R).mp (γ.dgApp_mem_dgCycles X), zero_dgComp,
      zero_add, Int.negOnePow_zero, one_smul, h.dgDifferential_hom, dgApp_comp, dgApp_comp,
      dgCompZero_def, dgCompZero_def, sub_eq_add_neg, dgComp_add, dgComp_neg, ← sub_eq_add_neg]

/-- Right vertical whiskering of `h : NatHomotopy α β` by `δ : DGNatTrans G H`. -/
noncomputable def NatHomotopy.whiskerRight {α β : DGNatTrans F G} (h : NatHomotopy α β)
    (δ : DGNatTrans G H) : NatHomotopy (α.comp δ) (β.comp δ) where
  hom X := dgComp R (h.hom X) (δ.dgApp X) (add_zero (-1))
  isNatural := h.isNatural.dgComp (isNatural_dgApp δ) (add_zero (-1))
  dgDifferential_hom X := by
    rw [dgDifferential_dgComp, (mem_dgCycles R).mp (δ.dgApp_mem_dgCycles X), dgComp_zero,
      smul_zero, add_zero, h.dgDifferential_hom, dgApp_comp, dgApp_comp, dgCompZero_def,
      dgCompZero_def, sub_eq_add_neg, add_dgComp, neg_dgComp, ← sub_eq_add_neg]

/-- Two closed degree-zero DG natural transformations are **naturally homotopic** when inhabited by
a `NatHomotopy`. -/
def IsHomotopic (α β : DGNatTrans F G) : Prop := Nonempty (NatHomotopy α β)

/-- Definitional unfolding of `IsHomotopic`. -/
theorem isHomotopic_def (α β : DGNatTrans F G) :
    IsHomotopic α β ↔ Nonempty (NatHomotopy α β) := Iff.rfl

/-- Characterization of `IsHomotopic` by existence of a degree-`(-1)` natural homotopy family. -/
@[grind =] theorem isHomotopic_iff {α β : DGNatTrans F G} :
    IsHomotopic α β ↔ ∃ h : ∀ X : C, DGHom R (-1) (F.obj X) (G.obj X),
      DGFunctor.IsNatural (F := ⟨F⟩) (G := ⟨G⟩) h ∧
        ∀ X : C, dgDifferential R (-1) (h X) = α.dgApp X - β.dgApp X :=
  ⟨fun ⟨H⟩ ↦ ⟨H.hom, H.isNatural, H.dgDifferential_hom⟩, fun ⟨h, hnat, hd⟩ ↦ ⟨⟨h, hnat, hd⟩⟩⟩

/-- Reflexivity of `IsHomotopic`. -/
@[refl] theorem IsHomotopic.refl (α : DGNatTrans F G) : IsHomotopic α α := ⟨NatHomotopy.refl α⟩

/-- Symmetry of `IsHomotopic`. -/
@[symm] theorem IsHomotopic.symm {α β : DGNatTrans F G} (h : IsHomotopic α β) : IsHomotopic β α :=
  h.map NatHomotopy.symm

/-- Transitivity of `IsHomotopic`. -/
@[trans] theorem IsHomotopic.trans {α β γ : DGNatTrans F G} (h₁ : IsHomotopic α β)
    (h₂ : IsHomotopic β γ) : IsHomotopic α γ := Nonempty.map2 NatHomotopy.trans h₁ h₂

/-- Natural homotopy is an equivalence relation on `DGNatTrans F G`. -/
theorem equivalence_isHomotopic : Equivalence (IsHomotopic (R := R) (F := F) (G := G)) :=
  ⟨IsHomotopic.refl, IsHomotopic.symm, IsHomotopic.trans⟩

/-- The setoid on `DGNatTrans F G` defined by `IsHomotopic`. -/
def instSetoid (F G : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D) :
    Setoid (DGNatTrans F G) := ⟨IsHomotopic, equivalence_isHomotopic⟩

/-- Natural homotopy respects addition. -/
theorem IsHomotopic.add {α₁ β₁ α₂ β₂ : DGNatTrans F G}
    (h₁ : IsHomotopic α₁ β₁) (h₂ : IsHomotopic α₂ β₂) : IsHomotopic (α₁ + α₂) (β₁ + β₂) :=
  Nonempty.map2 NatHomotopy.add h₁ h₂

/-- Natural homotopy respects negation. -/
theorem IsHomotopic.neg {α β : DGNatTrans F G} (h : IsHomotopic α β) : IsHomotopic (-α) (-β) :=
  h.map NatHomotopy.neg

/-- Natural homotopy respects `R`-scalar multiplication. -/
theorem IsHomotopic.smul (r : R) {α β : DGNatTrans F G} (h : IsHomotopic α β) :
    IsHomotopic (r • α) (r • β) := h.map (NatHomotopy.smul r)

/-- Natural homotopy respects left vertical whiskering. -/
theorem IsHomotopic.whiskerLeft (γ : DGNatTrans E F) {α β : DGNatTrans F G}
    (h : IsHomotopic α β) : IsHomotopic (γ.comp α) (γ.comp β) := h.map (NatHomotopy.whiskerLeft γ)

/-- Natural homotopy respects right vertical whiskering. -/
theorem IsHomotopic.whiskerRight {α β : DGNatTrans F G} (h : IsHomotopic α β)
    (δ : DGNatTrans G H) : IsHomotopic (α.comp δ) (β.comp δ) := h.map fun H₀ ↦ H₀.whiskerRight δ

/-- **Homotopy descent**: naturally homotopic DG natural transformations induce equal natural
transformations on `H⁰`. -/
theorem IsHomotopic.mapDGHomotopyCategory_eq {α β : DGNatTrans F G} (h : IsHomotopic α β) :
    α.mapDGHomotopyCategory = β.mapDGHomotopyCategory := by
  obtain ⟨H⟩ := h; ext X; obtain ⟨X, rfl⟩ := DGHomotopyCategory.of_surjective R X
  rw [mapDGHomotopyCategory_app_eq_homOf_dgApp, mapDGHomotopyCategory_app_eq_homOf_dgApp]
  exact (DGHomotopyCategory.homOf_eq_iff R (α.dgApp_mem_dgCycles X) (β.dgApp_mem_dgCycles X)).mpr
    ((mem_dgBoundaries R).mpr ⟨H.hom X, H.dgDifferential_hom X⟩)

/-- A closed degree-zero DG natural transformation `α : DGNatTrans F G` is a **natural
quasi-isomorphism** if `[α_X]_0` is an isomorphism in `H⁰(D)` for every `X : C`. -/
def IsNaturalQuasiIso (α : DGNatTrans F G) : Prop :=
  ∀ X : C, IsIso (DGHomotopyCategory.homOf R (α.dgApp X) (α.dgApp_mem_dgCycles X))

/-- Definitional unfolding of `IsNaturalQuasiIso`. -/
theorem isNaturalQuasiIso_def (α : DGNatTrans F G) : IsNaturalQuasiIso α ↔
    ∀ X : C, IsIso (DGHomotopyCategory.homOf R (α.dgApp X) (α.dgApp_mem_dgCycles X)) := Iff.rfl

/-- Characterization of `IsNaturalQuasiIso` via pointwise homotopy equivalences in `H⁰(D)`. -/
@[grind =] theorem isNaturalQuasiIso_iff {α : DGNatTrans F G} : IsNaturalQuasiIso α ↔
    ∀ X : C, IsIso (DGHomotopyCategory.homOf R (α.dgApp X) (α.dgApp_mem_dgCycles X)) := Iff.rfl

/-- The identity DG natural transformation `DGNatTrans.id F` is a natural quasi-isomorphism. -/
@[simp] theorem isNaturalQuasiIso_id
    (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D) :
    IsNaturalQuasiIso (DGNatTrans.id F) := fun X ↦ by
  have heq : DGHomotopyCategory.homOf R ((DGNatTrans.id F).dgApp X)
      ((DGNatTrans.id F).dgApp_mem_dgCycles X) = 𝟙 (DGHomotopyCategory.of R (F.obj X)) := by
    rw [← DGHomotopyCategory.homOf_dgId R (F.obj X), DGHomotopyCategory.homOf_eq_iff, dgApp_id,
      sub_self]
    exact (dgBoundaries R _ _).zero_mem
  rw [heq]; infer_instance

/-- Vertical composition of natural quasi-isomorphisms is a natural quasi-isomorphism. -/
theorem IsNaturalQuasiIso.comp {α : DGNatTrans F G} {β : DGNatTrans G H}
    (hα : IsNaturalQuasiIso α) (hβ : IsNaturalQuasiIso β) : IsNaturalQuasiIso (α.comp β) :=
  fun X ↦ by
    have heq : DGHomotopyCategory.homOf R ((α.comp β).dgApp X) ((α.comp β).dgApp_mem_dgCycles X) =
        DGHomotopyCategory.homOf R (α.dgApp X) (α.dgApp_mem_dgCycles X) ≫
          DGHomotopyCategory.homOf R (β.dgApp X) (β.dgApp_mem_dgCycles X) := by
      rw [DGHomotopyCategory.homOf_comp, DGHomotopyCategory.homOf_eq_iff, dgApp_comp, sub_self]
      exact (dgBoundaries R _ _).zero_mem
    have := hα X; have := hβ X; rw [heq]; infer_instance

/-- Being a natural quasi-isomorphism is invariant under natural homotopy. -/
theorem IsHomotopic.isNaturalQuasiIso_iff {α β : DGNatTrans F G} (h : IsHomotopic α β) :
    IsNaturalQuasiIso α ↔ IsNaturalQuasiIso β :=
  forall_congr' fun X ↦ by
    have hX := congrArg (fun τ ↦ τ.app (DGHomotopyCategory.of R X)) h.mapDGHomotopyCategory_eq
    rw [mapDGHomotopyCategory_app_eq_homOf_dgApp, mapDGHomotopyCategory_app_eq_homOf_dgApp] at hX
    exact hX ▸ Iff.rfl

/-- A natural quasi-isomorphism induces an isomorphism `H⁰(α)` in `H⁰(C) ⥤ H⁰(D)`. -/
theorem IsNaturalQuasiIso.isIso_mapDGHomotopyCategory {α : DGNatTrans F G}
    (hα : IsNaturalQuasiIso α) : IsIso α.mapDGHomotopyCategory := by
  have : ∀ X : DGHomotopyCategory R C, IsIso (α.mapDGHomotopyCategory.app X) := fun X ↦ by
    obtain ⟨X, rfl⟩ := DGHomotopyCategory.of_surjective R X
    rw [mapDGHomotopyCategory_app_eq_homOf_dgApp]; exact hα X
  exact NatIso.isIso_of_isIso_app α.mapDGHomotopyCategory

/-- The natural isomorphism `H⁰(F) ≅ H⁰(G)` induced by `hα : IsNaturalQuasiIso α`. -/
noncomputable def IsNaturalQuasiIso.mapDGHomotopyCategoryIso {α : DGNatTrans F G}
    (hα : IsNaturalQuasiIso α) : F.mapDGHomotopyCategory ≅ G.mapDGHomotopyCategory :=
  have := hα.isIso_mapDGHomotopyCategory; asIso α.mapDGHomotopyCategory

/-- Forward natural transformation of `hα.mapDGHomotopyCategoryIso` is `α.mapDGHomotopyCategory`. -/
@[simp] theorem IsNaturalQuasiIso.mapDGHomotopyCategoryIso_hom {α : DGNatTrans F G}
    (hα : IsNaturalQuasiIso α) : hα.mapDGHomotopyCategoryIso.hom = α.mapDGHomotopyCategory := by rfl

/-- Postcomposition with `α.dgApp X` is a quasi-isomorphism of Hom cochain complexes. -/
theorem IsNaturalQuasiIso.quasiIso_dgPostcompCochainMap {α : DGNatTrans F G}
    (hα : IsNaturalQuasiIso α) (X : C) (Z : D) :
    QuasiIso (dgPostcompCochainMap R (α.dgApp X) (α.dgApp_mem_dgCycles X) Z) :=
  quasiIso_dgPostcompCochainMap_of_isIso_homOf R (α.dgApp X) (α.dgApp_mem_dgCycles X) (hα X) Z

/-- Precomposition with `α.dgApp X` is a quasi-isomorphism of Hom cochain complexes. -/
theorem IsNaturalQuasiIso.quasiIso_dgPrecompCochainMap {α : DGNatTrans F G}
    (hα : IsNaturalQuasiIso α) (X : C) (Z : D) :
    QuasiIso (dgPrecompCochainMap R (α.dgApp X) (α.dgApp_mem_dgCycles X) Z) :=
  quasiIso_dgPrecompCochainMap_of_isIso_homOf R (α.dgApp X) (α.dgApp_mem_dgCycles X) (hα X) Z

/-- The cohomology linear equivalence `H^n(Hom_D(Z, F(X))) ≃ₗ[R]
H^n(Hom_D(Z, G(X)))`. -/
noncomputable def IsNaturalQuasiIso.homologyPostcompLinearEquiv {α : DGNatTrans F G}
    (hα : IsNaturalQuasiIso α) (X : C) (Z : D) (n : ℤ) :
    (dgHomComplex R Z (F.obj X)).homology n ≃ₗ[R] (dgHomComplex R Z (G.obj X)).homology n :=
  have := hα.quasiIso_dgPostcompCochainMap X Z
  (asIso (homologyMap (dgPostcompCochainMap R (α.dgApp X) (α.dgApp_mem_dgCycles X) Z)
    n)).toLinearEquiv

/-- The cohomology linear equivalence `H^n(Hom_D(G(X), Z)) ≃ₗ[R]
H^n(Hom_D(F(X), Z))`. -/
noncomputable def IsNaturalQuasiIso.homologyPrecompLinearEquiv {α : DGNatTrans F G}
    (hα : IsNaturalQuasiIso α) (X : C) (Z : D) (n : ℤ) :
    (dgHomComplex R (G.obj X) Z).homology n ≃ₗ[R] (dgHomComplex R (F.obj X) Z).homology n :=
  have := hα.quasiIso_dgPrecompCochainMap X Z
  (asIso (homologyMap (dgPrecompCochainMap R (α.dgApp X) (α.dgApp_mem_dgCycles X) Z)
    n)).toLinearEquiv

/-- Chain-level naturality square `F_{X,Y} ≫ (- ▹ α_Y) = G_{X,Y} ≫ (α_X ▹ -)`. -/
theorem map_comp_dgPostcompCochainMap_eq (α : DGNatTrans F G) (X Y : C) :
    F.map X Y ≫ dgPostcompCochainMap R (α.dgApp Y) (α.dgApp_mem_dgCycles Y) (F.obj X) =
      G.map X Y ≫ dgPrecompCochainMap R (α.dgApp X) (α.dgApp_mem_dgCycles X) (G.obj Y) := by
  ext n f; simp [← EnrichedFunctor.dgMap_apply, α.dgComp_dgMap_dgApp f]

/-- **Quasi-full-faithfulness invariance under natural quasi-isomorphism**. -/
theorem IsNaturalQuasiIso.isQuasiFullyFaithful_iff {α : DGNatTrans F G}
    (hα : IsNaturalQuasiIso α) : F.IsQuasiFullyFaithful ↔ G.IsQuasiFullyFaithful := by
  rw [EnrichedFunctor.isQuasiFullyFaithful_iff_isIso_homologyMap,
    EnrichedFunctor.isQuasiFullyFaithful_iff_isIso_homologyMap]
  refine forall_congr' fun X ↦ forall_congr' fun Y ↦ ?_
  simp only [← quasiIsoAt_iff_isIso_homologyMap, ← quasiIso_iff]
  have := hα.quasiIso_dgPostcompCochainMap Y (F.obj X)
  have := hα.quasiIso_dgPrecompCochainMap X (G.obj Y)
  rw [← quasiIso_iff_comp_right (F.map X Y)
      (dgPostcompCochainMap R (α.dgApp Y) (α.dgApp_mem_dgCycles Y) (F.obj X)),
    map_comp_dgPostcompCochainMap_eq α X Y,
    quasiIso_iff_comp_right (G.map X Y)
      (dgPrecompCochainMap R (α.dgApp X) (α.dgApp_mem_dgCycles X) (G.obj Y))]

/-- **Quasi-equivalence invariance under natural quasi-isomorphism**. -/
theorem IsNaturalQuasiIso.isQuasiEquivalence_iff {α : DGNatTrans F G}
    (hα : IsNaturalQuasiIso α) : F.IsQuasiEquivalence ↔ G.IsQuasiEquivalence := by
  rw [EnrichedFunctor.isQuasiEquivalence_iff_isQuasiFullyFaithful_and_essSurj,
    EnrichedFunctor.isQuasiEquivalence_iff_isQuasiFullyFaithful_and_essSurj,
    hα.isQuasiFullyFaithful_iff]
  exact and_congr_right fun _ ↦ ⟨fun _ ↦ Functor.essSurj_of_iso hα.mapDGHomotopyCategoryIso,
    fun _ ↦ Functor.essSurj_of_iso hα.mapDGHomotopyCategoryIso.symm⟩

end Homotopy

section Witnesses
variable (R : Type v) [CommRing R]

private lemma dgHom_neg_one_eq_zero_singleObj (h : DGHom R (-1)
    (DGSingleObj.star (isDGAlgebra_trivialGrading R))
    (DGSingleObj.star (isDGAlgebra_trivialGrading R))) : h = 0 := by
  let s := DGSingleObj.star (isDGAlgebra_trivialGrading R)
  have : Subsingleton (trivialGrading R R (-1)) := by
    rw [trivialGrading_eq_bot R R (by decide : (-1 : ℤ) ≠ 0)]; infer_instance
  exact (DGSingleObj.dgHomEquiv s s (-1)).injective (Subsingleton.elim _ _)

private lemma id_ne_zero_singleObj [Nontrivial R] :
    DGNatTrans.id (EnrichedFunctor.id (CochainComplex (ModuleCat.{v} R) ℤ)
      (DGSingleObj (isDGAlgebra_trivialGrading R))) ≠ 0 := fun heq ↦ by
  let s := DGSingleObj.star (isDGAlgebra_trivialGrading R)
  have h1 := congrArg (fun α ↦ (DGSingleObj.dgHomEquiv s s 0 (α.dgApp s) : R)) heq
  rw [dgApp_id, zero_dgApp, map_zero, ZeroMemClass.coe_zero, DGSingleObj.dgHomEquiv_dgId] at h1
  exact one_ne_zero h1

/-- Positive non-vacuity witness for `DGNatTrans.IsHomotopic` over any `[Nontrivial R]`. -/
theorem exists_isHomotopic [Nontrivial R] :
    let h0 := isDGAlgebra_trivialGrading R
    let Id := EnrichedFunctor.id (CochainComplex (ModuleCat.{v} R) ℤ) (DGSingleObj h0)
    ∃ α β : DGNatTrans Id Id, α ≠ 0 ∧ IsHomotopic α β :=
  ⟨DGNatTrans.id _, DGNatTrans.id _, id_ne_zero_singleObj R, IsHomotopic.refl _⟩

/-- Negative non-tautology witness for `DGNatTrans.IsHomotopic` over any `[Nontrivial R]`. -/
theorem exists_not_isHomotopic [Nontrivial R] :
    let h0 := isDGAlgebra_trivialGrading R
    let Id := EnrichedFunctor.id (CochainComplex (ModuleCat.{v} R) ℤ) (DGSingleObj h0)
    ∃ α β : DGNatTrans Id Id, ¬ IsHomotopic α β := by
  let s := DGSingleObj.star (isDGAlgebra_trivialGrading R)
  refine ⟨DGNatTrans.id _, 0, fun ⟨H⟩ ↦ ?_⟩
  have hd := H.dgDifferential_hom s
  rw [dgHom_neg_one_eq_zero_singleObj R (H.hom s), map_zero, dgApp_id, zero_dgApp, sub_zero] at hd
  have h1 := congrArg (fun x ↦ (DGSingleObj.dgHomEquiv s s 0 x : R)) hd
  rw [map_zero, ZeroMemClass.coe_zero, DGSingleObj.dgHomEquiv_dgId] at h1; exact zero_ne_one h1

/-- Positive non-vacuity witness for `DGNatTrans.IsNaturalQuasiIso` over any `[Nontrivial R]`. -/
theorem exists_isNaturalQuasiIso [Nontrivial R] :
    let h0 := isDGAlgebra_trivialGrading R
    let Id := EnrichedFunctor.id (CochainComplex (ModuleCat.{v} R) ℤ) (DGSingleObj h0)
    ∃ α : DGNatTrans Id Id, α ≠ 0 ∧ IsNaturalQuasiIso α :=
  ⟨DGNatTrans.id _, id_ne_zero_singleObj R, isNaturalQuasiIso_id _⟩

/-- Negative non-tautology witness for `DGNatTrans.IsNaturalQuasiIso` over any `[Nontrivial R]`. -/
theorem exists_not_isNaturalQuasiIso [Nontrivial R] :
    let h0 := isDGAlgebra_trivialGrading R
    let Id := EnrichedFunctor.id (CochainComplex (ModuleCat.{v} R) ℤ) (DGSingleObj h0)
    ∃ α : DGNatTrans Id Id, ¬ IsNaturalQuasiIso α := by
  let s := DGSingleObj.star (isDGAlgebra_trivialGrading R)
  refine ⟨0, fun hα ↦ ?_⟩
  have hIso := hα s
  rw [← mapDGHomotopyCategory_app_eq_homOf_dgApp, mapDGHomotopyCategory_zero,
    NatTrans.app_zero] at hIso
  let e := @asIso _ _ _ _ (0 : DGHomotopyCategory.of R s ⟶ DGHomotopyCategory.of R s) hIso
  have hid : (𝟙 (DGHomotopyCategory.of R s) : DGHomotopyCategory.of R s ⟶ _) = 0 :=
    e.hom_inv_id.symm.trans (zero_comp (f := e.inv))
  rw [← DGHomotopyCategory.homOf_dgId R s, DGHomotopyCategory.homOf_eq_zero_iff,
    mem_dgBoundaries] at hid
  obtain ⟨h, hh⟩ := hid; rw [dgHom_neg_one_eq_zero_singleObj R h, map_zero] at hh
  have h1 := congrArg (fun x ↦ (DGSingleObj.dgHomEquiv s s 0 x : R)) hh
  rw [map_zero, ZeroMemClass.coe_zero, DGSingleObj.dgHomEquiv_dgId] at h1; exact zero_ne_one h1

end Witnesses
end DGNatTrans
end TauCeti

namespace CategoryTheory.EnrichedFunctor
open TauCeti
section TwoOfThree
variable {R : Type v} [CommRing R] {C : Type u₁} {D : Type u₂} {E : Type u₃}
  [DGCategory R C] [DGCategory R D] [DGCategory R E]
  {F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D}
  {G : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) D E}

/-- Every morphism cochain map of a quasi-fully faithful DG functor is a quasi-isomorphism. -/
theorem quasiIso_map_of_isQuasiFullyFaithful (hF : F.IsQuasiFullyFaithful) (X Y : C) :
    QuasiIso (F.map X Y) :=
  (quasiIso_iff _).mpr fun n ↦
    (quasiIsoAt_iff_isIso_homologyMap _ n).mpr (hF.isIso_homologyMap X Y n)

/-- A DG functor is quasi-fully faithful if all of its morphism cochain maps are
quasi-isomorphisms. -/
theorem isQuasiFullyFaithful_of_forall_quasiIso
    (h : ∀ X Y : C, QuasiIso (F.map X Y)) : F.IsQuasiFullyFaithful :=
  (isQuasiFullyFaithful_iff_isIso_homologyMap F).mpr fun X Y _ ↦ by have := h X Y; infer_instance

private lemma isIso_homOf_dgMap_of_isIso {X Y : C} (f : DGHom R 0 X Y) (hf : f ∈ dgCycles R X Y)
    (hIso : IsIso (DGHomotopyCategory.homOf R f hf)) :
    IsIso (DGHomotopyCategory.homOf R (F.dgMap 0 f) (F.dgMap_mem_dgCycles hf)) := by
  rw [← F.mapDGHomotopyCategory_map_homOf f hf]
  exact Functor.map_isIso F.mapDGHomotopyCategory (DGHomotopyCategory.homOf R f hf)

/-- Characterization of `IsQuasiEquivalence` via `IsQuasiFullyFaithful` and objectwise essential
surjectivity in `H⁰`. -/
theorem isQuasiEquivalence_iff_forall
    (K : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D) :
    K.IsQuasiEquivalence ↔ K.IsQuasiFullyFaithful ∧
      ∀ Y : D, ∃ X : C,
        Nonempty (DGHomotopyCategory.of R (K.obj X) ≅ DGHomotopyCategory.of R Y) := by
  refine ⟨fun hK ↦ ⟨hK.isQuasiFullyFaithful, hK.essentiallySurjective⟩, fun ⟨hFF, hSurj⟩ ↦ ?_⟩
  rw [isQuasiEquivalence_iff_isQuasiFullyFaithful_and_essSurj]
  refine ⟨hFF, ⟨fun Y ↦ ?_⟩⟩
  obtain ⟨X, ⟨e⟩⟩ := hSurj (DGHomotopyCategory.underlying R Y)
  exact ⟨DGHomotopyCategory.of R X, ⟨e⟩⟩

/-- **Right cancellation for quasi-fully faithful DG functors**. -/
theorem IsQuasiFullyFaithful.of_comp_right
    (hFG : (F.comp (CochainComplex (ModuleCat.{v} R) ℤ) G).IsQuasiFullyFaithful)
    (hG : G.IsQuasiFullyFaithful) : F.IsQuasiFullyFaithful :=
  isQuasiFullyFaithful_of_forall_quasiIso fun X Y ↦ by
    have : QuasiIso (F.map X Y ≫ G.map (F.obj X) (F.obj Y)) :=
      EnrichedFunctor.comp_map _ F G X Y ▸ quasiIso_map_of_isQuasiFullyFaithful hFG X Y
    have := quasiIso_map_of_isQuasiFullyFaithful hG (F.obj X) (F.obj Y)
    exact quasiIso_of_comp_right (F.map X Y) (G.map (F.obj X) (F.obj Y))

/-- If `G` is quasi-fully faithful, `F.comp _ G` is quasi-fully faithful iff `F` is. -/
theorem isQuasiFullyFaithful_comp_iff_of_right (hG : G.IsQuasiFullyFaithful) :
    (F.comp (CochainComplex (ModuleCat.{v} R) ℤ) G).IsQuasiFullyFaithful ↔
      F.IsQuasiFullyFaithful :=
  ⟨fun hFG ↦ hFG.of_comp_right hG, fun hF ↦ hF.comp hG⟩

/-- **Left descent for quasi-fully faithful DG functors** along a quasi-equivalence. -/
theorem IsQuasiFullyFaithful.of_comp_left (hF : F.IsQuasiEquivalence)
    (hFG : (F.comp (CochainComplex (ModuleCat.{v} R) ℤ) G).IsQuasiFullyFaithful) :
    G.IsQuasiFullyFaithful := by
  have hG_im : ∀ X Y : C, QuasiIso (G.map (F.obj X) (F.obj Y)) := fun X Y ↦ by
    have : QuasiIso (F.map X Y ≫ G.map (F.obj X) (F.obj Y)) :=
      EnrichedFunctor.comp_map _ F G X Y ▸ quasiIso_map_of_isQuasiFullyFaithful hFG X Y
    have := quasiIso_map_of_isQuasiFullyFaithful hF.isQuasiFullyFaithful X Y
    exact quasiIso_of_comp_left (F.map X Y) (G.map (F.obj X) (F.obj Y))
  refine isQuasiFullyFaithful_of_forall_quasiIso fun U V ↦ ?_
  obtain ⟨X, ⟨eX⟩⟩ := hF.essentiallySurjective U; obtain ⟨Y, ⟨eY⟩⟩ := hF.essentiallySurjective V
  obtain ⟨φ, hφ, hφ_eq⟩ := DGHomotopyCategory.exists_homOf_eq R eX.hom
  obtain ⟨ψ', hψ', hψ'_eq⟩ := DGHomotopyCategory.exists_homOf_eq R eY.inv
  have hφIso : IsIso (DGHomotopyCategory.homOf R φ hφ) := hφ_eq ▸ inferInstance
  have hψ'Iso : IsIso (DGHomotopyCategory.homOf R ψ' hψ') := hψ'_eq ▸ inferInstance
  let Φ := dgPrecompCochainMap R φ hφ V ≫ dgPostcompCochainMap R ψ' hψ' (F.obj X)
  let Ψ := dgPrecompCochainMap R (G.dgMap 0 φ) (G.dgMap_mem_dgCycles hφ) (G.obj V) ≫
    dgPostcompCochainMap R (G.dgMap 0 ψ') (G.dgMap_mem_dgCycles hψ') (G.obj (F.obj X))
  have : QuasiIso Φ := by
    have := quasiIso_dgPrecompCochainMap_of_isIso_homOf R φ hφ hφIso V
    have := quasiIso_dgPostcompCochainMap_of_isIso_homOf R ψ' hψ' hψ'Iso (F.obj X)
    exact quasiIso_comp _ _
  have : QuasiIso Ψ := by
    have := quasiIso_dgPrecompCochainMap_of_isIso_homOf R (G.dgMap 0 φ) (G.dgMap_mem_dgCycles hφ)
      (isIso_homOf_dgMap_of_isIso φ hφ hφIso) (G.obj V)
    have := quasiIso_dgPostcompCochainMap_of_isIso_homOf R (G.dgMap 0 ψ') (G.dgMap_mem_dgCycles hψ')
      (isIso_homOf_dgMap_of_isIso ψ' hψ' hψ'Iso) (G.obj (F.obj X))
    exact quasiIso_comp _ _
  have hcomm : G.map U V ≫ Ψ = Φ ≫ G.map (F.obj X) (F.obj Y) := by
    ext n w; simp [Φ, Ψ, ← EnrichedFunctor.dgMap_apply, G.dgMap_dgComp]
  have := hG_im X Y; have : QuasiIso (G.map U V ≫ Ψ) := hcomm ▸ quasiIso_comp _ _
  exact quasiIso_of_comp_right (G.map U V) Ψ

/-- If `F` is a quasi-equivalence, `F.comp _ G` is quasi-fully faithful iff `G` is. -/
theorem isQuasiFullyFaithful_comp_iff_of_left (hF : F.IsQuasiEquivalence) :
    (F.comp (CochainComplex (ModuleCat.{v} R) ℤ) G).IsQuasiFullyFaithful ↔
      G.IsQuasiFullyFaithful :=
  ⟨IsQuasiFullyFaithful.of_comp_left hF, hF.isQuasiFullyFaithful.comp⟩

/-- **Composition of quasi-equivalences**. -/
theorem IsQuasiEquivalence.comp (hF : F.IsQuasiEquivalence) (hG : G.IsQuasiEquivalence) :
    (F.comp (CochainComplex (ModuleCat.{v} R) ℤ) G).IsQuasiEquivalence := by
  rw [isQuasiEquivalence_iff_isQuasiFullyFaithful_and_essSurj]
  have := hF.isEquivalence_mapDGHomotopyCategory; have := hG.isEquivalence_mapDGHomotopyCategory
  exact ⟨hF.isQuasiFullyFaithful.comp hG.isQuasiFullyFaithful,
    Functor.essSurj_of_iso (F.mapDGHomotopyCategoryCompIso G).symm⟩

/-- **Right two-out-of-three for quasi-equivalences**. -/
theorem IsQuasiEquivalence.of_comp_right
    (hFG : (F.comp (CochainComplex (ModuleCat.{v} R) ℤ) G).IsQuasiEquivalence)
    (hG : G.IsQuasiEquivalence) : F.IsQuasiEquivalence := by
  rw [isQuasiEquivalence_iff_isQuasiFullyFaithful_and_essSurj]
  have := hG.isEquivalence_mapDGHomotopyCategory; have := hFG.isEquivalence_mapDGHomotopyCategory
  have : (F.mapDGHomotopyCategory ⋙ G.mapDGHomotopyCategory).IsEquivalence :=
    Functor.isEquivalence_of_iso (F.mapDGHomotopyCategoryCompIso G)
  have : F.mapDGHomotopyCategory.IsEquivalence :=
    Functor.isEquivalence_of_comp_right F.mapDGHomotopyCategory G.mapDGHomotopyCategory
  exact ⟨hFG.isQuasiFullyFaithful.of_comp_right hG.isQuasiFullyFaithful, inferInstance⟩

/-- **Left two-out-of-three for quasi-equivalences**. -/
theorem IsQuasiEquivalence.of_comp_left (hF : F.IsQuasiEquivalence)
    (hFG : (F.comp (CochainComplex (ModuleCat.{v} R) ℤ) G).IsQuasiEquivalence) :
    G.IsQuasiEquivalence := by
  rw [isQuasiEquivalence_iff_isQuasiFullyFaithful_and_essSurj]
  have := hF.isEquivalence_mapDGHomotopyCategory; have := hFG.isEquivalence_mapDGHomotopyCategory
  have : (F.mapDGHomotopyCategory ⋙ G.mapDGHomotopyCategory).IsEquivalence :=
    Functor.isEquivalence_of_iso (F.mapDGHomotopyCategoryCompIso G)
  have : G.mapDGHomotopyCategory.IsEquivalence :=
    Functor.isEquivalence_of_comp_left F.mapDGHomotopyCategory G.mapDGHomotopyCategory
  exact ⟨IsQuasiFullyFaithful.of_comp_left hF hFG.isQuasiFullyFaithful, inferInstance⟩

private lemma nonempty_iso_op_iff {X Y : D} :
    Nonempty (DGHomotopyCategory.of R (Opposite.op X) ≅
        DGHomotopyCategory.of R (Opposite.op Y)) ↔
      Nonempty (DGHomotopyCategory.of R X ≅ DGHomotopyCategory.of R Y) := by
  have hCmp : ∀ {U V W : D} (a : DGHom R 0 V U) (b : DGHom R 0 W V),
      dgCompZero R (C := Dᵒᵖ) (X := Opposite.op U) (Y := Opposite.op V) (Z := Opposite.op W) a b =
        dgCompZero R b a := fun a b ↦ by
    rw [dgCompZero_def, dgComp_op, mul_zero, Int.negOnePow_zero, one_smul, dgCompZero_def]
  constructor
  · rintro ⟨e⟩
    obtain ⟨f, hf, hfe⟩ := DGHomotopyCategory.exists_homOf_eq R e.hom
    obtain ⟨g, hg, u, v, hu, hv⟩ := exists_homotopy_inv_of_isIso_homOf R f hf (hfe ▸ inferInstance)
    have hf' : f ∈ dgCycles R Y X := by
      rw [mem_dgCycles, ← dgDifferential_op, ← mem_dgCycles]; exact hf
    have hg' : g ∈ dgCycles R X Y := by
      rw [mem_dgCycles, ← dgDifferential_op, ← mem_dgCycles]; exact hg
    rw [dgDifferential_op, hCmp, dgId_op] at hu hv
    exact ⟨{
      hom := DGHomotopyCategory.homOf R g hg', inv := DGHomotopyCategory.homOf R f hf'
      hom_inv_id := by
        rw [DGHomotopyCategory.homOf_comp, ← DGHomotopyCategory.homOf_dgId R X,
          DGHomotopyCategory.homOf_eq_iff, mem_dgBoundaries]; exact ⟨u, hu⟩
      inv_hom_id := by
        rw [DGHomotopyCategory.homOf_comp, ← DGHomotopyCategory.homOf_dgId R Y,
          DGHomotopyCategory.homOf_eq_iff, mem_dgBoundaries]; exact ⟨v, hv⟩ }⟩
  · rintro ⟨e⟩
    obtain ⟨g, hg, hge⟩ := DGHomotopyCategory.exists_homOf_eq R e.hom
    obtain ⟨f, hf, u, v, hu, hv⟩ := exists_homotopy_inv_of_isIso_homOf R g hg (hge ▸ inferInstance)
    have hfOp : f ∈ dgCycles R (Opposite.op X) (Opposite.op Y) := by
      rw [mem_dgCycles, dgDifferential_op, ← mem_dgCycles]; exact hf
    have hgOp : g ∈ dgCycles R (Opposite.op Y) (Opposite.op X) := by
      rw [mem_dgCycles, dgDifferential_op, ← mem_dgCycles]; exact hg
    exact ⟨{
      hom := DGHomotopyCategory.homOf R f hfOp, inv := DGHomotopyCategory.homOf R g hgOp
      hom_inv_id := by
        rw [DGHomotopyCategory.homOf_comp, ← DGHomotopyCategory.homOf_dgId R (Opposite.op X),
          DGHomotopyCategory.homOf_eq_iff, hCmp, dgId_op, mem_dgBoundaries]
        exact ⟨u, (dgDifferential_op R (-1) u).trans hu⟩
      inv_hom_id := by
        rw [DGHomotopyCategory.homOf_comp, ← DGHomotopyCategory.homOf_dgId R (Opposite.op Y),
          DGHomotopyCategory.homOf_eq_iff, hCmp, dgId_op, mem_dgBoundaries]
        exact ⟨v, (dgDifferential_op R (-1) v).trans hv⟩ }⟩

/-- **Opposite invariance for quasi-equivalences**. -/
@[simp] theorem isQuasiEquivalence_op_iff
    (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D) :
    F.op.IsQuasiEquivalence ↔ F.IsQuasiEquivalence := by
  rw [isQuasiEquivalence_iff_forall, isQuasiEquivalence_iff_forall, isQuasiFullyFaithful_op_iff]
  refine and_congr_right fun _ ↦ ⟨fun hSurj Y ↦ ?_, fun hSurj Y ↦ ?_⟩
  · obtain ⟨X, hIso⟩ := hSurj (Opposite.op Y); exact ⟨X.unop, nonempty_iso_op_iff.mp hIso⟩
  · obtain ⟨X, hIso⟩ := hSurj Y.unop; exact ⟨Opposite.op X, nonempty_iso_op_iff.mpr hIso⟩

end TwoOfThree
end CategoryTheory.EnrichedFunctor
