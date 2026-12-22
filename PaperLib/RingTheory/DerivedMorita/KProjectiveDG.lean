module

public import PaperLib.RingTheory.DerivedMorita.Beilinson
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import TauCeti.Algebra.Homology.Curved.Module.Right.Cone.Triangulated
public import TauCeti.Algebra.Homology.Curved.Module.Right.Coproduct
public import TauCeti.Algebra.Homology.Curved.Module.Right.ZeroCurvature
public import TauCeti.Algebra.Homology.DG.Module.Right.Cohomology
public import TauCeti.Algebra.Homology.DG.Module.Right.Yoneda

/-!
# K-Projective Differential Graded Right Modules and Cell Resolutions

For a differential graded `R`-algebra `(A, 𝒜, d)` (regarded as a curved DG algebra of curvature
zero), this module develops the triangulated homotopy category `K(A)` of right DG `A`-modules,
its K-projective full triangulated subcategory `K_p(A)`, the degree-zero Yoneda identification
`Hom_{K(A)}(A, M) ≃ₗ[R] H⁰(M)`, compactness of the free rank-one module `A` in `K(A)`, and the
explicit Keller cell resolution theorem showing that every localizing subcategory of `K(A)`
containing `A` contains all of `K_p(A)`.

## Main declarations

* `TauCeti.DGKProjective.IsAcyclicDG`: acyclicity of an object of `K(A)`.
* `TauCeti.DGKProjective.IsKProjectiveDG`: left orthogonality to acyclic DG modules.
* `TauCeti.DGKProjective.freeObj`, `TauCeti.DGKProjective.freeHomotopyObj`,
  `TauCeti.DGKProjective.freeKProjectiveObj`: the free rank-one right DG module `A` in the closed,
  homotopy, and K-projective categories.
* `TauCeti.DGKProjective.freeHomLinearEquivCohomologyZero`: `R`-linear isomorphism
  `(freeHomotopyObj ⟶ M) ≃ₗ[R] H⁰(M)`.
* `TauCeti.DGKProjective.isPretilting_freeKProjectiveObj`: pretilting criterion when
  `Hᵖ(A) = ⊥` for `p ≠ 0`.
* `TauCeti.DGKProjective.exists_quasiIso_cellResolution`: explicit Milnor-telescope cell
  resolution of any right DG module inside any localizing subcategory containing `A`.
* `TauCeti.DGKProjective.isKProjectiveDG_le_of_localizing`: `K_p(A)` is contained in every
  `Type u`-coproduct-closed isomorphism-closed triangulated subcategory containing `A`.

## References

* Yanbo Li, Zeren Zheng, *Derivations and Hochschild cohomology of zigzag algebras*,
  arXiv:2303.00349 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
  CategoryTheory.Triangulated MulOpposite ZeroObject
open scoped DirectSum

namespace TauCeti.DGKProjective

universe u

attribute [local implicit_reducible] ForgetEnrichment dgClosedToHomotopy
  DGHomotopyCategory.of DGHomotopyCategory.underlying

section Basic

variable {R A : Type u} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} (hA : IsDGAlgebra 𝒜 d)

/-- The homotopy category of right DG modules over `(A, 𝒜, d)`, realized via zero-curvature
curved DG right modules. -/
abbrev DGHomotopyCat : Type (u + 1) :=
  DGHomotopyCategory R (CurvedDGRightModuleCat.{u, u, u} hA.isCurvedDGAlgebra_zero)

/-- A closed morphism between right DG modules (regarded as curved modules of curvature zero) is
a quasi-isomorphism if it induces a bijection on cohomology (equivalently on all homogeneous
cohomology pieces). -/
def IsQuasiIsoClosed {M N : CurvedDGRightModuleCat.{u, u, u} hA.isCurvedDGAlgebra_zero}
    (f : ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) M ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) N) : Prop :=
  (∀ y : N, N.differential y = 0 →
      ∃ (x : M) (w : N), M.differential x = 0 ∧ CurvedDGRightModuleCat.closedHom f x +
        N.differential w = y) ∧
    (∀ (x : M) (w : N), M.differential x = 0 →
      CurvedDGRightModuleCat.closedHom f x = N.differential w →
      ∃ u : M, M.differential u = x)

/-- An object of `K(A)` is acyclic if every cycle of its underlying DG module is a boundary. -/
def IsAcyclicDG : ObjectProperty (DGHomotopyCat hA) :=
  fun M ↦
    ∀ x : (DGHomotopyCategory.underlying R M).carrier,
      (DGHomotopyCategory.underlying R M).differential x = 0 →
      ∃ y : (DGHomotopyCategory.underlying R M).carrier,
        (DGHomotopyCategory.underlying R M).differential y = x

/-- Acyclicity of `DGHomotopyCategory.of R M` unfolds to exactness of `M.differential`. -/
theorem isAcyclicDG_of_iff (M : CurvedDGRightModuleCat.{u, u, u} hA.isCurvedDGAlgebra_zero) :
    IsAcyclicDG hA (DGHomotopyCategory.of R M) ↔
      ∀ x : M, M.differential x = 0 → ∃ y : M, M.differential y = x :=
  Iff.rfl

/-- An acyclic module has trivial homogeneous cohomology in every degree. -/
theorem isAcyclicDG_of_forall_deg (M : CurvedDGRightModuleCat.{u, u, u} hA.isCurvedDGAlgebra_zero)
    (h : ∀ (p : ℤ) (x : M), x ∈ M.grading p → M.differential x = 0 →
      ∃ y : M, y ∈ M.grading (p - 1) ∧ M.differential y = x) :
    IsAcyclicDG hA (DGHomotopyCategory.of R M) := by
  classical
  rw [isAcyclicDG_of_iff]
  intro x hx
  have hM := M.toDG.isDGRightModule
  have hx' : x ∈ hM.cycles := hM.mem_cycles.mpr hx
  rw [← DirectSum.sum_support_decompose M.grading x]
  have hpiece : ∀ p : ℤ, ∃ y : M, M.differential y = (DirectSum.decompose M.grading x p : M) := by
    intro p
    have hpx : (DirectSum.decompose M.grading x p : M) ∈ M.grading p :=
      (DirectSum.decompose M.grading x p).property
    have hdp : M.differential (DirectSum.decompose M.grading x p : M) = 0 :=
      hM.mem_cycles.mp (hM.isHomogeneous_cycles p hx')
    obtain ⟨y, _, hy⟩ := h p _ hpx hdp
    exact ⟨y, hy⟩
  choose y hy using hpiece
  refine ⟨∑ p ∈ (DirectSum.decompose M.grading x).support, y p, ?_⟩
  rw [map_sum]
  exact Finset.sum_congr rfl fun p _ ↦ hy p

/-- If `f : M ⟶ N` is a closed quasi-isomorphism, then `cone f` is acyclic. -/
theorem isAcyclicDG_cone_of_isQuasiIsoClosed
    {M N : CurvedDGRightModuleCat.{u, u, u} hA.isCurvedDGAlgebra_zero}
    (f : ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) M ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) N)
    (hf : IsQuasiIsoClosed hA f) :
    IsAcyclicDG hA (DGHomotopyCategory.of R (CurvedDGRightModuleCat.cone f)) := by
  rw [isAcyclicDG_of_iff]
  rintro ⟨x, y⟩ hxy
  have hx0 : M.differential x = 0 := by
    have h1 := congrArg Prod.fst hxy
    simp only [CurvedDGRightModuleCat.cone_differential_apply, Prod.fst_zero, neg_eq_zero] at h1
    exact h1
  have hy0 : CurvedDGRightModuleCat.closedHom f x + N.differential y = 0 := by
    have h2 := congrArg Prod.snd hxy
    simpa only [CurvedDGRightModuleCat.cone_differential_apply, Prod.snd_zero] using h2
  have hfx : CurvedDGRightModuleCat.closedHom f x = N.differential (-y) := by
    rw [map_neg]
    exact eq_neg_of_add_eq_zero_left hy0
  obtain ⟨u, hu⟩ := hf.2 x (-y) hx0 hfx
  have hcycle : N.differential (CurvedDGRightModuleCat.closedHom f u + y) = 0 := by
    rw [map_add, CurvedDGRightModuleCat.differential_closedHom, hu, hy0]
  obtain ⟨x', w', hx'0, hfx'⟩ := hf.1 (CurvedDGRightModuleCat.closedHom f u + y) hcycle
  refine ⟨(x' - u, w'), Prod.ext ?_ ?_⟩
  · simp only [CurvedDGRightModuleCat.cone_differential_apply, map_sub, hx'0, zero_sub, neg_neg, hu]
  · simp only [CurvedDGRightModuleCat.cone_differential_apply, map_sub]
    have : CurvedDGRightModuleCat.closedHom f x' - CurvedDGRightModuleCat.closedHom f u +
        N.differential w' =
        (CurvedDGRightModuleCat.closedHom f x' + N.differential w') -
          CurvedDGRightModuleCat.closedHom f u := by abel
    rw [this, hfx']
    abel

/-- `IsAcyclicDG hA` is stable under `ℤ`-shifts. -/
theorem isAcyclicDG_shift {M : DGHomotopyCat hA} (hM : IsAcyclicDG hA M) (n : ℤ) :
    IsAcyclicDG hA (M⟦n⟧) := by
  let M₀ := DGHomotopyCategory.underlying R M
  have hM' : ∀ x : M₀.carrier, M₀.differential x = 0 → ∃ y : M₀.carrier, M₀.differential y = x :=
    hM
  have hshift : M⟦n⟧ = DGHomotopyCategory.of R (M₀.shift n) := rfl
  rw [hshift, isAcyclicDG_of_iff]
  intro x hx
  rw [CurvedDGRightModuleCat.shift_differential_apply] at hx
  have hx' : M₀.differential x = 0 := by
    have := congrArg (fun z ↦ n.negOnePow • z) hx
    simpa only [smul_smul, Int.units_mul_self, one_smul, smul_zero] using this
  obtain ⟨y, hy⟩ := hM' x hx'
  refine ⟨n.negOnePow • y, ?_⟩
  rw [CurvedDGRightModuleCat.shift_differential_apply, map_zsmul_unit, smul_smul,
    Int.units_mul_self, one_smul, hy]

/-- A homotopy equivalence preserves acyclicity: if `M ≅ N` in `K(A)` and `M` is acyclic, then `N`
is acyclic. -/
instance instIsClosedUnderIsomorphismsIsAcyclicDG :
    (IsAcyclicDG hA).IsClosedUnderIsomorphisms where
  of_iso {M N} e hM := by
    let M₀ := DGHomotopyCategory.underlying R M
    let N₀ := DGHomotopyCategory.underlying R N
    obtain ⟨f, hf⟩ := (dgClosedToHomotopy R).map_surjective
      (X := ForgetEnrichment.of _ M₀) (Y := ForgetEnrichment.of _ N₀) e.hom
    obtain ⟨g, hg⟩ := (dgClosedToHomotopy R).map_surjective
      (X := ForgetEnrichment.of _ N₀) (Y := ForgetEnrichment.of _ M₀) e.inv
    have hgf : (dgClosedToHomotopy R).map (g ≫ f) = (dgClosedToHomotopy R).map (𝟙 _) := by
      rw [CategoryTheory.Functor.map_comp, hg, hf, e.inv_hom_id, CategoryTheory.Functor.map_id]
      rfl
    obtain ⟨k, hk⟩ := (CurvedDGRightModuleCat.quotient_map_eq_iff_exists_homotopy _ _).mp hgf
    intro y hy
    have hgy : M₀.differential (CurvedDGRightModuleCat.closedHom g y) = 0 := by
      rw [CurvedDGRightModuleCat.differential_closedHom,
        show N₀.differential y = 0 from hy, map_zero]
    obtain ⟨u, hu⟩ := hM (CurvedDGRightModuleCat.closedHom g y) hgy
    refine ⟨CurvedDGRightModuleCat.closedHom f u - k.val y, ?_⟩
    have hky := hk y
    rw [CurvedDGRightModuleCat.closedHom_comp, LinearMap.comp_apply,
      CurvedDGRightModuleCat.closedHom_id, LinearMap.id_apply,
      show N₀.differential y = 0 from hy, map_zero, add_zero] at hky
    rw [map_sub, CurvedDGRightModuleCat.differential_closedHom, hu]
    exact sub_eq_of_eq_add' (eq_sub_iff_add_eq.mp hky.symm).symm

/-- An object `P` of `K(A)` is **K-projective** if `Hom_{K(A)}(P, N) = 0` for every acyclic `N`. -/
def IsKProjectiveDG : ObjectProperty (DGHomotopyCat hA) :=
  fun P ↦ ∀ N : DGHomotopyCat hA, IsAcyclicDG hA N → Subsingleton (P ⟶ N)

theorem isKProjectiveDG_iff (P : DGHomotopyCat hA) :
    IsKProjectiveDG hA P ↔ ∀ N : DGHomotopyCat hA, IsAcyclicDG hA N → Subsingleton (P ⟶ N) :=
  Iff.rfl

instance instIsClosedUnderIsomorphismsIsKProjectiveDG :
    (IsKProjectiveDG hA).IsClosedUnderIsomorphisms where
  of_iso {P _Q} e hP N hN :=
    have : Subsingleton (P ⟶ N) := hP N hN
    (Iso.homCongr e (Iso.refl N)).symm.subsingleton

instance instContainsZeroIsKProjectiveDG : (IsKProjectiveDG hA).ContainsZero where
  exists_zero := ⟨0, Limits.isZero_zero _, fun _N _ ↦
    ⟨fun f g ↦ (Limits.isZero_zero _).eq_of_src f g⟩⟩

instance instIsStableUnderShiftIsKProjectiveDG : (IsKProjectiveDG hA).IsStableUnderShift ℤ where
  isStableUnderShiftBy a :=
    { le_shift := fun P hP N hN ↦ by
        have : Subsingleton (P ⟶ (shiftEquiv (DGHomotopyCat hA) a).inverse.obj N) :=
          hP (N⟦-a⟧) (isAcyclicDG_shift hA hN (-a))
        exact (shiftEquiv (DGHomotopyCat hA) a).toAdjunction.homEquiv P N |>.subsingleton }

instance instIsTriangulatedClosed₂IsKProjectiveDG :
    (IsKProjectiveDG hA).IsTriangulatedClosed₂ :=
  ObjectProperty.IsTriangulatedClosed₂.mk' fun T hT h₁ h₃ N hN ↦ by
    refine subsingleton_iff_forall_eq 0 |>.mpr fun f ↦ ?_
    have h₁N : Subsingleton (T.obj₁ ⟶ N) := h₁ N hN
    have h₃N : Subsingleton (T.obj₃ ⟶ N) := h₃ N hN
    have hcomp : T.mor₁ ≫ f = 0 := Subsingleton.elim _ _
    obtain ⟨g, rfl⟩ := T.yoneda_exact₂ hT f hcomp
    rw [Subsingleton.elim g 0, comp_zero]

instance instIsTriangulatedIsKProjectiveDG : (IsKProjectiveDG hA).IsTriangulated where

instance instIsClosedUnderColimitsOfShapeDiscreteIsKProjectiveDG (J : Type u) :
    (IsKProjectiveDG hA).IsClosedUnderColimitsOfShape (Discrete J) where
  colimitsOfShape_le := by
    rintro X ⟨p⟩ N hN
    refine subsingleton_iff_forall_eq 0 |>.mpr fun f ↦ p.isColimit.hom_ext fun j ↦ ?_
    have : Subsingleton (p.diag.obj j ⟶ N) := p.prop_diag_obj j N hN
    exact Subsingleton.elim _ _

instance instIsStableUnderRetractsIsKProjectiveDG :
    (IsKProjectiveDG hA).IsStableUnderRetracts where
  of_retract {X Y} r hY N hN := by
    have : Subsingleton (Y ⟶ N) := hY N hN
    refine subsingleton_iff_forall_eq 0 |>.mpr fun f ↦ ?_
    rw [← Category.id_comp f, ← r.retract, Category.assoc,
      Subsingleton.elim (r.r ≫ f) 0, comp_zero]

/-- The full triangulated subcategory `K_p(A)` of K-projective right DG `A`-modules. -/
abbrev KProjectiveCat : Type (u + 1) := (IsKProjectiveDG hA).FullSubcategory

/-- `K_p(A)` admits all `Type u`-indexed coproducts, created by the inclusion into `K(A)`. -/
instance instHasCoproductsOfShapeKProjectiveCat (J : Type u) :
    HasCoproductsOfShape J (KProjectiveCat hA) :=
  inferInstance

/-- The inclusion `K_p(A) ⥤ K(A)` preserves all `Type u`-indexed coproducts. -/
instance instPreservesColimitsOfShapeDiscreteιKProjectiveCat (J : Type u) :
    PreservesColimitsOfShape (Discrete J) (IsKProjectiveDG hA).ι :=
  inferInstance

/-- A closed quasi-isomorphism between K-projective DG modules is an isomorphism in `K(A)`. -/
theorem isIso_dgClosedToHomotopy_of_isQuasiIsoClosed
    {M N : CurvedDGRightModuleCat.{u, u, u} hA.isCurvedDGAlgebra_zero}
    (f : ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) M ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) N)
    (hf : IsQuasiIsoClosed hA f)
    (hM : IsKProjectiveDG hA (DGHomotopyCategory.of R M))
    (hN : IsKProjectiveDG hA (DGHomotopyCategory.of R N)) :
    IsIso ((dgClosedToHomotopy R).map f) := by
  have hConeKP : IsKProjectiveDG hA (DGHomotopyCategory.of R (CurvedDGRightModuleCat.cone f)) :=
    CurvedDGRightModuleCat.prop_cone f (IsKProjectiveDG hA) hM hN
  have hConeAc : IsAcyclicDG hA (DGHomotopyCategory.of R (CurvedDGRightModuleCat.cone f)) :=
    isAcyclicDG_cone_of_isQuasiIsoClosed hA f hf
  have hZero : IsZero (DGHomotopyCategory.of R (CurvedDGRightModuleCat.cone f)) :=
    (Limits.IsZero.iff_id_eq_zero _).mpr ((hConeKP _ hConeAc).elim _ _)
  exact (Triangle.isZero₃_iff_isIso₁ _
    (CurvedDGRightModuleCat.coneTriangle_distinguished f)).mp hZero

/-! ### The free rank-one right DG module and degree-zero Yoneda -/

/-- The free rank-one right DG `A`-module, regarded as a curved right module of curvature zero. -/
noncomputable abbrev freeObj :
    CurvedDGRightModuleCat.{u, u, u} hA.isCurvedDGAlgebra_zero :=
  (DGRightModuleCat.of hA.isDGRightModule).toCurved

/-- The free rank-one right DG `A`-module in the homotopy category `K(A)`. -/
noncomputable abbrev freeHomotopyObj : DGHomotopyCat hA :=
  DGHomotopyCategory.of R (freeObj hA)

/-- Closed morphism `A[-d] ⟶ M` induced by a degree-`d` cycle `z` of `M`, acting by
`a ↦ op a • z`. -/
noncomputable def closedHomFromShiftFree
    (M : CurvedDGRightModuleCat.{u, u, u} hA.isCurvedDGAlgebra_zero)
    (d₀ : ℤ) (z : M) (hz_deg : z ∈ M.grading d₀) (hz_cyc : M.differential z = 0) :
    ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) ((freeObj hA).shift (-d₀)) ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) M :=
  CurvedDGRightModuleCat.closedHomOf
    { toFun := fun (a : A) ↦ op a • z
      map_add' := fun (a b : A) ↦ by rw [MulOpposite.op_add, add_smul]
      map_smul' := fun (c : Aᵐᵒᵖ) (a : A) ↦ by
        simp only [RingHom.id_apply]
        change op (op c.unop • a) • z = c • (op a • z)
        rw [op_smul_eq_mul, op_mul, mul_smul, op_unop] }
    (fun p (a : A) ha ↦ by
      rw [CurvedDGRightModuleCat.shift_grading] at ha
      have hmem := SetLike.GradedSMul.smul_mem
        (((InternalGrading.ofDecomposition 𝒜).mem_opposite_piece_iff _ (op a)).mpr
          (by simpa only [InternalGrading.ofDecomposition_piece, unop_op] using ha)) hz_deg
      rw [vadd_eq_add, add_assoc, neg_add_cancel, add_zero] at hmem
      exact hmem)
    (fun (a : A) ↦ by
      let da : A := ((freeObj hA).shift (-d₀)).differential a
      change M.differential (op a • z) = op da • z
      rw [M.toDG.isDGRightModule.leibniz hz_deg a, hz_cyc, smul_zero, zero_add]
      have hda : da = (-d₀).negOnePow • d a :=
        CurvedDGRightModuleCat.shift_differential_apply (freeObj hA) (-d₀) a
      rw [hda, Int.negOnePow_neg]
      rcases Int.units_eq_one_or d₀.negOnePow with hu | hu
      · simp only [hu, one_smul]
      · simp only [hu, Units.smul_def, Units.val_neg, Units.val_one, one_zsmul,
          MulOpposite.op_neg, neg_smul])

@[simp]
theorem closedHom_closedHomFromShiftFree
    (M : CurvedDGRightModuleCat.{u, u, u} hA.isCurvedDGAlgebra_zero)
    (d₀ : ℤ) (z : M) (hz_deg : z ∈ M.grading d₀) (hz_cyc : M.differential z = 0)
    (a : ((freeObj hA).shift (-d₀)).carrier) :
    CurvedDGRightModuleCat.closedHom (closedHomFromShiftFree hA M d₀ z hz_deg hz_cyc) a =
      (op (a : A) : Aᵐᵒᵖ) • z := by
  unfold closedHomFromShiftFree
  rw [CurvedDGRightModuleCat.closedHom_closedHomOf]
  rfl

/-- Closed morphism `A ⟶ M` induced by a degree-`0` cycle `z` of `M`, acting by `a ↦ op a • z`. -/
noncomputable def closedHomFromFree
    (M : CurvedDGRightModuleCat.{u, u, u} hA.isCurvedDGAlgebra_zero)
    (z : M.toDG.isDGRightModule.cyclesDeg 0) :
    ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (freeObj hA) ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) M :=
  CurvedDGRightModuleCat.closedHomOf
    { toFun := fun (a : A) ↦ op a • ((z : M.toDG.isDGRightModule.cycles) : M)
      map_add' := fun (a b : A) ↦ by rw [MulOpposite.op_add, add_smul]
      map_smul' := fun (c : Aᵐᵒᵖ) (a : A) ↦ by
        simp only [RingHom.id_apply]
        change op (op c.unop • a) • ((z : M.toDG.isDGRightModule.cycles) : M) =
          c • (op a • ((z : M.toDG.isDGRightModule.cycles) : M))
        rw [op_smul_eq_mul, op_mul, mul_smul, op_unop] }
    (fun p (a : A) ha ↦ by
      have hz_deg : ((z : M.toDG.isDGRightModule.cycles) : M) ∈ M.grading 0 :=
        M.toDG.isDGRightModule.mem_cyclesDeg.mp z.property
      have hmem := SetLike.GradedSMul.smul_mem
        (((InternalGrading.ofDecomposition 𝒜).mem_opposite_piece_iff p (op a)).mpr
          (by simpa only [InternalGrading.ofDecomposition_piece, unop_op] using ha)) hz_deg
      change op a • ((z : M.toDG.isDGRightModule.cycles) : M) ∈ M.grading p
      simpa only [vadd_eq_add, add_zero] using hmem)
    (fun (a : A) ↦ by
      have hz_deg : ((z : M.toDG.isDGRightModule.cycles) : M) ∈ M.grading 0 :=
        M.toDG.isDGRightModule.mem_cyclesDeg.mp z.property
      have hz_cyc : M.differential ((z : M.toDG.isDGRightModule.cycles) : M) = 0 :=
        M.toDG.isDGRightModule.mem_cycles.mp z.val.property
      have h := M.toDG.isDGRightModule.leibniz hz_deg a
      rw [hz_cyc, smul_zero, zero_add, Int.negOnePow_zero, one_smul] at h
      exact h)

@[simp]
theorem closedHom_closedHomFromFree
    (M : CurvedDGRightModuleCat.{u, u, u} hA.isCurvedDGAlgebra_zero)
    (z : M.toDG.isDGRightModule.cyclesDeg 0) (a : (freeObj hA).carrier) :
    CurvedDGRightModuleCat.closedHom (closedHomFromFree hA M z) a =
      op (a : A) • ((z : M.toDG.isDGRightModule.cycles) : M) := by
  unfold closedHomFromFree
  rw [CurvedDGRightModuleCat.closedHom_closedHomOf]
  rfl

/-- Evaluation at `1` sends a closed morphism `f : A ⟶ M` to a degree-`0` cycle of `M`. -/
noncomputable def evalOneCycle
    (M : CurvedDGRightModuleCat.{u, u, u} hA.isCurvedDGAlgebra_zero)
    (f : ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (freeObj hA) ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) M) :
    M.toDG.isDGRightModule.cyclesDeg 0 :=
  ⟨⟨CurvedDGRightModuleCat.closedHom f 1, by
    rw [IsDGRightModule.mem_cycles, CurvedDGRightModuleCat.differential_closedHom]
    change CurvedDGRightModuleCat.closedHom f (d 1) = 0
    rw [hA.map_one_eq_zero, map_zero]⟩,
    M.toDG.isDGRightModule.mem_cyclesDeg.mpr
      (CurvedDGRightModuleCat.closedHom_mem f (SetLike.one_mem_graded 𝒜))⟩

theorem closedHom_eq_closedHomFromFree_evalOneCycle
    (M : CurvedDGRightModuleCat.{u, u, u} hA.isCurvedDGAlgebra_zero)
    (f : ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (freeObj hA) ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) M) :
    f = closedHomFromFree hA M (evalOneCycle hA M f) := by
  apply CurvedDGRightModuleCat.closedHom_ext
  intro a
  rw [closedHom_closedHomFromFree]
  have h := (CurvedDGRightModuleCat.closedHom f).map_smul (op (a : A)) (1 : A)
  simpa only [op_smul_eq_mul, one_mul, evalOneCycle] using h

theorem closedHomFromFree_nullHomotopic_iff
    (M : CurvedDGRightModuleCat.{u, u, u} hA.isCurvedDGAlgebra_zero)
    (z : M.toDG.isDGRightModule.cyclesDeg 0) :
    (dgClosedToHomotopy R).map (closedHomFromFree hA M z) = 0 ↔
      (z : M.toDG.isDGRightModule.cycles) ∈ M.toDG.isDGRightModule.boundaries := by
  rw [← (dgClosedToHomotopy R).map_zero,
    CurvedDGRightModuleCat.quotient_map_eq_iff_exists_homotopy]
  constructor
  · rintro ⟨k, hk⟩
    have h1 := hk 1
    rw [closedHom_closedHomFromFree, CurvedDGRightModuleCat.closedHom_zero,
      LinearMap.zero_apply, sub_zero] at h1
    change op (1 : A) • ((z : M.toDG.isDGRightModule.cycles) : M) =
      M.differential (k.val 1) + k.val (d 1) at h1
    rw [op_one, one_smul, hA.map_one_eq_zero, map_zero, add_zero] at h1
    exact M.toDG.isDGRightModule.mem_boundaries.mpr ⟨k.val 1, h1.symm⟩
  · intro hz
    obtain ⟨w, hw⟩ := M.toDG.isDGRightModule.mem_boundaries.mp hz
    let w' : M := (DirectSum.decompose M.grading w (-1) : M)
    have hw'_mem : w' ∈ M.grading (-1) := (DirectSum.decompose M.grading w (-1)).property
    have hdw' : M.differential w' = ((z : M.toDG.isDGRightModule.cycles) : M) := by
      have hdec := M.toDG.isDGRightModule.map_decompose (-1) w
      have h0 : (-1 : ℤ) + 1 = 0 := by omega
      rw [h0, hw] at hdec
      have hz0 : ((z : M.toDG.isDGRightModule.cycles) : M) ∈ M.grading 0 :=
        M.toDG.isDGRightModule.mem_cyclesDeg.mp z.property
      rw [DirectSum.decompose_of_mem_same M.grading hz0] at hdec
      exact hdec
    let k_lin : freeObj hA →ₗ[Aᵐᵒᵖ] M :=
      { toFun := fun (a : A) ↦ op a • w'
        map_add' := fun (a b : A) ↦ by rw [MulOpposite.op_add, add_smul]
        map_smul' := fun (c : Aᵐᵒᵖ) (a : A) ↦ by
          simp only [RingHom.id_apply]
          change op (op c.unop • a) • w' = c • (op a • w')
          rw [op_smul_eq_mul, op_mul, mul_smul, op_unop] }
    have hk_hom :
        k_lin ∈ dgRightModuleCochains (R := R) (A := A) (ℳ := 𝒜) (ℳN := M.grading) (-1) := by
      rw [dgRightModuleCochains.mem_iff, LinearMap.isHomogeneous_def]
      intro p (a : A) ha
      have hmem := SetLike.GradedSMul.smul_mem
        (((InternalGrading.ofDecomposition 𝒜).mem_opposite_piece_iff p (op a)).mpr
          (by simpa only [InternalGrading.ofDecomposition_piece, unop_op] using ha)) hw'_mem
      change op a • w' ∈ M.grading (p + -1)
      simpa only [vadd_eq_add, add_comm (-1 : ℤ) p] using hmem
    refine ⟨⟨k_lin, hk_hom⟩, fun a ↦ ?_⟩
    rw [closedHom_closedHomFromFree, CurvedDGRightModuleCat.closedHom_zero,
      LinearMap.zero_apply, sub_zero]
    let a' : A := a
    change op a' • ((z : M.toDG.isDGRightModule.cycles) : M) =
      M.differential (op a' • w') + op (d a') • w'
    rw [M.toDG.isDGRightModule.leibniz hw'_mem a', hdw', Int.negOnePow_neg, Int.negOnePow_one,
      Units.neg_smul, one_smul]
    abel

/-- Linear equivalence between codomains of two surjective linear maps with equal kernels. -/
noncomputable def linearEquivOfSurjectiveEqKer {R₀ M₀ N₁ N₂ : Type*}
    [CommRing R₀] [AddCommGroup M₀] [Module R₀ M₀] [AddCommGroup N₁] [Module R₀ N₁]
    [AddCommGroup N₂] [Module R₀ N₂] (f : M₀ →ₗ[R₀] N₁) (g : M₀ →ₗ[R₀] N₂)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hker : LinearMap.ker f = LinearMap.ker g) : N₁ ≃ₗ[R₀] N₂ :=
  ((LinearMap.quotKerEquivOfSurjective f hf).symm.trans
    (Submodule.quotEquivOfEq _ _ hker)).trans (LinearMap.quotKerEquivOfSurjective g hg)

private theorem linearEquivOfSurjectiveEqKer_apply {R₀ M₀ N₁ N₂ : Type*}
    [CommRing R₀] [AddCommGroup M₀] [Module R₀ M₀] [AddCommGroup N₁] [Module R₀ N₁]
    [AddCommGroup N₂] [Module R₀ N₂] (f : M₀ →ₗ[R₀] N₁) (g : M₀ →ₗ[R₀] N₂)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hker : LinearMap.ker f = LinearMap.ker g) (x : M₀) :
    linearEquivOfSurjectiveEqKer f g hf hg hker (f x) = g x := by
  have h1 : (LinearMap.quotKerEquivOfSurjective f hf).symm (f x) = Submodule.Quotient.mk x :=
    (LinearMap.quotKerEquivOfSurjective f hf).injective
      (by rw [LinearEquiv.apply_symm_apply]; rfl)
  dsimp only [linearEquivOfSurjectiveEqKer, LinearEquiv.trans_apply]; rw [h1]; rfl

/-- **Degree-zero DG Yoneda in `K(A)`**: homotopy classes of morphisms `A ⟶ M` are canonically
`R`-linearly isomorphic to the degree-`0` cohomology `H⁰(M)`. -/
noncomputable def freeHomLinearEquivCohomologyZero
    (M : CurvedDGRightModuleCat.{u, u, u} hA.isCurvedDGAlgebra_zero) :
    (freeHomotopyObj hA ⟶ DGHomotopyCategory.of R M) ≃ₗ[R]
      M.toDG.isDGRightModule.cohomologyGrading 0 :=
  let φ : M.toDG.isDGRightModule.cyclesDeg 0 →ₗ[R]
      (freeHomotopyObj hA ⟶ DGHomotopyCategory.of R M) :=
    { toFun := fun z ↦ (dgClosedToHomotopy R).map (closedHomFromFree hA M z)
      map_add' := fun z₁ z₂ ↦ by
        rw [← (dgClosedToHomotopy R).map_add]; congr 1
        apply CurvedDGRightModuleCat.closedHom_ext; intro a
        rw [CurvedDGRightModuleCat.closedHom_add, LinearMap.add_apply,
          closedHom_closedHomFromFree, closedHom_closedHomFromFree, closedHom_closedHomFromFree]
        change op (a : A) • (((z₁ : M.toDG.isDGRightModule.cycles) : M) +
            ((z₂ : M.toDG.isDGRightModule.cycles) : M)) = _
        rw [smul_add]
      map_smul' := fun r z ↦ by
        rw [← (dgClosedToHomotopy R).map_smul]; congr 1
        apply CurvedDGRightModuleCat.closedHom_ext; intro a
        rw [CurvedDGRightModuleCat.closedHom_smul, LinearMap.smul_apply,
          closedHom_closedHomFromFree, closedHom_closedHomFromFree]
        change op (a : A) • (r • ((z : M.toDG.isDGRightModule.cycles) : M)) =
          r • (op (a : A) • ((z : M.toDG.isDGRightModule.cycles) : M))
        rw [smul_comm] }
  let π : M.toDG.isDGRightModule.cyclesDeg 0 →ₗ[R] M.toDG.isDGRightModule.cohomologyGrading 0 :=
    { toFun := fun z ↦
        ⟨Submodule.Quotient.mk z.val,
          M.toDG.isDGRightModule.mem_cohomologyGrading.mpr
            ⟨z.val, M.toDG.isDGRightModule.mem_cyclesDeg.mp z.property, rfl⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (Submodule.Quotient.mk_add _)
      map_smul' := fun r x ↦ Subtype.ext (Submodule.Quotient.mk_smul _ r x.val) }
  have hπ_surj : Function.Surjective π := by
    rintro ⟨c, hc⟩
    obtain ⟨z, hz, rfl⟩ := M.toDG.isDGRightModule.mem_cohomologyGrading.mp hc
    exact ⟨⟨z, M.toDG.isDGRightModule.mem_cyclesDeg.mpr hz⟩, rfl⟩
  have hφ_surj : Function.Surjective φ := by
    intro f; obtain ⟨f₀, rfl⟩ := (dgClosedToHomotopy R).map_surjective f
    exact ⟨evalOneCycle hA M f₀, congrArg (dgClosedToHomotopy R).map
      (closedHom_eq_closedHomFromFree_evalOneCycle hA M f₀).symm⟩
  have hker : LinearMap.ker φ = LinearMap.ker π := by
    ext z; rw [LinearMap.mem_ker, LinearMap.mem_ker]
    change (dgClosedToHomotopy R).map (closedHomFromFree hA M z) = 0 ↔
      (⟨Submodule.Quotient.mk z.val, M.toDG.isDGRightModule.mem_cohomologyGrading.mpr
          ⟨z.val, M.toDG.isDGRightModule.mem_cyclesDeg.mp z.property, rfl⟩⟩ :
        M.toDG.isDGRightModule.cohomologyGrading 0) = 0
    rw [Subtype.ext_iff, Submodule.coe_zero, M.toDG.isDGRightModule.quotientMk_eq_zero_iff]
    exact closedHomFromFree_nullHomotopic_iff hA M z
  linearEquivOfSurjectiveEqKer φ π hφ_surj hπ_surj hker

/-- Evaluation of `freeHomLinearEquivCohomologyZero` on a closed morphism `f : A ⟶ M` gives the
cohomology class of `f(1)`. -/
@[simp]
theorem freeHomLinearEquivCohomologyZero_apply_map
    (M : CurvedDGRightModuleCat.{u, u, u} hA.isCurvedDGAlgebra_zero)
    (f : ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (freeObj hA) ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) M) :
    ((freeHomLinearEquivCohomologyZero hA M ((dgClosedToHomotopy R).map f) :
        M.toDG.isDGRightModule.cohomologyGrading 0) : M.toDG.isDGRightModule.Cohomology) =
      Submodule.Quotient.mk (evalOneCycle hA M f).val := by
  conv_lhs => rw [closedHom_eq_closedHomFromFree_evalOneCycle hA M f]
  exact congrArg Subtype.val
    (linearEquivOfSurjectiveEqKer_apply _ _ _ _ _ (evalOneCycle hA M f))

/-- Evaluation of the inverse of `freeHomLinearEquivCohomologyZero` on the class of a degree-`0`
cycle `z`. -/
@[simp]
theorem freeHomLinearEquivCohomologyZero_symm_mk
    (M : CurvedDGRightModuleCat.{u, u, u} hA.isCurvedDGAlgebra_zero)
    (z : M.toDG.isDGRightModule.cyclesDeg 0) :
    (freeHomLinearEquivCohomologyZero hA M).symm
      ⟨Submodule.Quotient.mk z.val,
        M.toDG.isDGRightModule.mem_cohomologyGrading.mpr
          ⟨z.val, M.toDG.isDGRightModule.mem_cyclesDeg.mp z.property, rfl⟩⟩ =
      (dgClosedToHomotopy R).map (closedHomFromFree hA M z) := by
  apply (freeHomLinearEquivCohomologyZero hA M).injective
  rw [LinearEquiv.apply_symm_apply]
  apply Subtype.ext
  rw [freeHomLinearEquivCohomologyZero_apply_map]
  change Submodule.Quotient.mk z.val =
    Submodule.Quotient.mk (evalOneCycle hA M (closedHomFromFree hA M z)).val
  congr 1
  apply Subtype.ext
  change ((z : M.toDG.isDGRightModule.cycles) : M) =
    CurvedDGRightModuleCat.closedHom (closedHomFromFree hA M z) 1
  rw [closedHom_closedHomFromFree]
  change ((z : M.toDG.isDGRightModule.cycles) : M) =
    op (1 : A) • ((z : M.toDG.isDGRightModule.cycles) : M)
  rw [op_one, one_smul]

/-- The free rank-one right DG module `A` is K-projective in `K(A)`. -/
theorem isKProjectiveDG_freeHomotopyObj : IsKProjectiveDG hA (freeHomotopyObj hA) := by
  intro N hN
  let N₀ := DGHomotopyCategory.underlying R N
  have hN0 : ∀ x : N₀.carrier, N₀.differential x = 0 → ∃ y : N₀.carrier, N₀.differential y = x := hN
  have : Subsingleton (N₀.toDG.isDGRightModule.cohomologyGrading 0) := by
    refine subsingleton_iff_forall_eq 0 |>.mpr fun c ↦ Subtype.ext ?_
    obtain ⟨z, _, hz⟩ := N₀.toDG.isDGRightModule.mem_cohomologyGrading.mp c.property
    rw [← hz, Submodule.coe_zero, N₀.toDG.isDGRightModule.quotientMk_eq_zero_iff,
      N₀.toDG.isDGRightModule.mem_boundaries]
    exact hN0 z.val (N₀.toDG.isDGRightModule.mem_cycles.mp z.property)
  exact (freeHomLinearEquivCohomologyZero hA N₀).toEquiv.subsingleton

/-- The free rank-one right DG module `A` viewed as an object of `K_p(A)`. -/
noncomputable abbrev freeKProjectiveObj : KProjectiveCat hA :=
  ⟨freeHomotopyObj hA, isKProjectiveDG_freeHomotopyObj hA⟩

/-- If `Hᵖ(A) = ⊥` for all `p ≠ 0`, then `freeKProjectiveObj hA` is pretilting in `K_p(A)`. -/
theorem isPretilting_freeKProjectiveObj
    (hH : ∀ p : ℤ, p ≠ 0 → hA.cohomologyGrading p = ⊥) :
    IsPretilting (freeKProjectiveObj hA) := by
  intro n hn f
  apply ObjectProperty.hom_ext
  let e_shift := ((IsKProjectiveDG hA).ι.commShiftIso n).app (freeKProjectiveObj hA)
  suffices h0 : f.hom ≫ e_shift.hom = 0 from
    (cancel_mono e_shift.hom).mp (by rw [h0]; exact (zero_comp).symm)
  let e : (freeHomotopyObj hA ⟶ (freeHomotopyObj hA)⟦n⟧) ≃ₗ[R]
      ((freeObj hA).shift n).toDG.isDGRightModule.cohomologyGrading 0 :=
    freeHomLinearEquivCohomologyZero hA ((freeObj hA).shift n)
  apply e.injective; rw [map_zero]; apply Subtype.ext
  obtain ⟨z, hz, hz_eq⟩ := ((freeObj hA).shift n).toDG.isDGRightModule.mem_cohomologyGrading.mp
    (e (f.hom ≫ e_shift.hom)).property
  rw [← hz_eq, Submodule.coe_zero, IsDGRightModule.quotientMk_eq_zero_iff,
    IsDGRightModule.mem_boundaries]
  let zA : A := z.val
  have hz_deg : zA ∈ 𝒜 n := by
    simpa only [CurvedDGRightModuleCat.shift_grading, zero_add] using hz
  have hz_cyc : d zA = 0 := by
    have hdz : ((freeObj hA).shift n).differential zA = 0 :=
      ((freeObj hA).shift n).toDG.isDGRightModule.mem_cycles.mp z.property
    rw [CurvedDGRightModuleCat.shift_differential_apply] at hdz
    have h1 := congrArg (fun u ↦ n.negOnePow • u) hdz
    simpa only [smul_smul, Int.units_mul_self, one_smul, smul_zero] using h1
  have hcls : Ideal.Quotient.mk hA.boundaries.asIdeal ⟨zA, hA.mem_cycles.mpr hz_cyc⟩ ∈
      hA.cohomologyGrading n :=
    hA.mem_cohomologyGrading.mpr ⟨⟨zA, hA.mem_cycles.mpr hz_cyc⟩, hz_deg, rfl⟩
  rw [hH n hn, Submodule.mem_bot, hA.quotientMk_eq_zero_iff, hA.mem_boundaries] at hcls
  obtain ⟨w, hw⟩ := hcls
  refine ⟨n.negOnePow • w, ?_⟩
  rw [CurvedDGRightModuleCat.shift_differential_apply, map_zsmul_unit, smul_smul,
    Int.units_mul_self, one_smul]
  exact hw

/-! ### Compactness of the free rank-one module in `K(A)` -/

/-- The canonical `R`-linear map `⨁ j, Hom(A, M j) → Hom(A, ∐ M)` is bijective for every
`J : Type u` and family `M : J → CurvedDGRightModuleCat h₀`. -/
theorem freeHomotopyObj_coproduct_bijective {J : Type u} [DecidableEq J]
    (M : J → CurvedDGRightModuleCat.{u, u, u} hA.isCurvedDGAlgebra_zero) :
    Function.Bijective
      (DirectSum.toModule R J (freeHomotopyObj hA ⟶ DGHomotopyCategory.of R
        (CurvedDGRightModuleCat.directSum M))
        fun j ↦ Linear.rightComp R (freeHomotopyObj hA)
          ((dgClosedToHomotopy R).map (CurvedDGRightModuleCat.closedDirectSumι M j))) := by
  classical
  let D := CurvedDGRightModuleCat.directSum M
  let Φ : (⨁ j : J, (freeHomotopyObj hA ⟶ DGHomotopyCategory.of R (M j))) →ₗ[R]
      (freeHomotopyObj hA ⟶ DGHomotopyCategory.of R D) :=
    DirectSum.toModule R J (freeHomotopyObj hA ⟶ DGHomotopyCategory.of R D)
      fun j ↦ Linear.rightComp R (freeHomotopyObj hA)
        ((dgClosedToHomotopy R).map (CurvedDGRightModuleCat.closedDirectSumι M j))
  let eSum := freeHomLinearEquivCohomologyZero hA D
  have hcomp_eval : ∀ (i : J) (z : (M i).toDG.isDGRightModule.cyclesDeg 0),
      ((eSum (Φ (DirectSum.lof R J _ i
          ((dgClosedToHomotopy R).map (closedHomFromFree hA (M i) z)))) :
          D.toDG.isDGRightModule.cohomologyGrading 0) : D.toDG.isDGRightModule.Cohomology) =
        D.toDG.isDGRightModule.boundaries.mkQ
          ⟨DirectSum.of (fun k ↦ (M k).carrier) i z.val.val, by
            rw [IsDGRightModule.mem_cycles, CurvedDGRightModuleCat.directSum_differential_of,
              (M i).toDG.isDGRightModule.mem_cycles.mp z.val.property, map_zero]⟩ := by
    intro i z
    have hΦ : Φ (DirectSum.lof R J _ i
        ((dgClosedToHomotopy R).map (closedHomFromFree hA (M i) z))) =
        (dgClosedToHomotopy R).map (closedHomFromFree hA (M i) z ≫
          CurvedDGRightModuleCat.closedDirectSumι M i) := by
      rw [DirectSum.toModule_lof, Linear.rightComp_apply, ← CategoryTheory.Functor.map_comp]
    rw [hΦ, freeHomLinearEquivCohomologyZero_apply_map]
    change D.toDG.isDGRightModule.boundaries.mkQ _ = _
    congr 1
    apply Subtype.ext
    change CurvedDGRightModuleCat.closedHom
        (closedHomFromFree hA (M i) z ≫ CurvedDGRightModuleCat.closedDirectSumι M i) 1 =
      DirectSum.of (fun k ↦ (M k).carrier) i z.val.val
    rw [CurvedDGRightModuleCat.closedHom_comp, LinearMap.comp_apply,
      closedHom_closedHomFromFree, CurvedDGRightModuleCat.closedHom_closedDirectSumι,
      DirectSum.lof_eq_of]
    change DirectSum.of (fun k ↦ (M k).carrier) i (op (1 : A) • z.val.val) = _
    rw [op_one, one_smul]
  constructor
  · -- Injectivity via `eSum`.
    refine (injective_iff_map_eq_zero Φ).mpr fun x hx ↦ ?_
    ext j
    have hxj : ∀ i : J, ∃ z : (M i).toDG.isDGRightModule.cyclesDeg 0,
        (dgClosedToHomotopy R).map (closedHomFromFree hA (M i) z) = x i := fun i ↦ by
      obtain ⟨f₀, hf₀⟩ := (dgClosedToHomotopy R).map_surjective (x i)
      exact ⟨evalOneCycle hA (M i) f₀,
        (congrArg (dgClosedToHomotopy R).map
          (closedHom_eq_closedHomFromFree_evalOneCycle hA (M i) f₀).symm).trans hf₀⟩
    choose z hz using hxj
    have hzero : ((eSum (Φ x) : D.toDG.isDGRightModule.cohomologyGrading 0) :
        D.toDG.isDGRightModule.Cohomology) = 0 := by
      rw [hx, map_zero, Submodule.coe_zero]
    have hsum : ((eSum (Φ x) : D.toDG.isDGRightModule.cohomologyGrading 0) :
        D.toDG.isDGRightModule.Cohomology) =
        D.toDG.isDGRightModule.boundaries.mkQ
          (∑ i ∈ x.support,
            (⟨DirectSum.of (fun k ↦ (M k).carrier) i (z i).val.val, by
              rw [IsDGRightModule.mem_cycles, CurvedDGRightModuleCat.directSum_differential_of,
                (M i).toDG.isDGRightModule.mem_cycles.mp (z i).val.property, map_zero]⟩ :
              D.toDG.isDGRightModule.cycles)) := by
      conv_lhs => rw [← DirectSum.sum_support_of x]
      rw [map_sum, map_sum, Submodule.coe_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← DirectSum.lof_eq_of R, ← hz i]
      exact hcomp_eval i (z i)
    rw [hsum] at hzero
    have hbdry : (∑ i ∈ x.support,
        (⟨DirectSum.of (fun k ↦ (M k).carrier) i (z i).val.val, by
          rw [IsDGRightModule.mem_cycles, CurvedDGRightModuleCat.directSum_differential_of,
            (M i).toDG.isDGRightModule.mem_cycles.mp (z i).val.property, map_zero]⟩ :
          D.toDG.isDGRightModule.cycles)) ∈ D.toDG.isDGRightModule.boundaries :=
      (Submodule.Quotient.mk_eq_zero _).mp hzero
    obtain ⟨w, hw⟩ := D.toDG.isDGRightModule.mem_boundaries.mp hbdry
    let w' : ⨁ k : J, (M k).carrier := w
    by_cases hj : j ∈ x.support
    · have hwj : (M j).differential (w' j) = (z j).val.val := by
        have hcoe : D.differential w =
            ∑ i ∈ x.support, DirectSum.of (fun k ↦ (M k).carrier) i (z i).val.val := by
          rw [hw, Submodule.coe_sum]
        have := congrArg (fun u : ⨁ k, (M k).carrier ↦ u j) hcoe
        rw [CurvedDGRightModuleCat.directSum_differential_apply, DFinsupp.finsetSum_apply] at this
        rw [Finset.sum_eq_single j] at this
        · simpa only [DirectSum.of_eq_same] using this
        · intro k _ hkj; exact DirectSum.of_eq_of_ne k j _ (Ne.symm hkj)
        · intro hnot; exact absurd hj hnot
      rw [← hz j, DFinsupp.zero_apply, closedHomFromFree_nullHomotopic_iff,
        IsDGRightModule.mem_boundaries]
      exact ⟨w' j, hwj⟩
    · exact DFinsupp.notMem_support_iff.mp hj
  · -- Surjectivity: decompose the degree-`0` cycle in `directSum M` into its finite support.
    intro f
    obtain ⟨f₀, rfl⟩ := (dgClosedToHomotopy R).map_surjective f
    let z := evalOneCycle hA D f₀
    let zval : ⨁ k : J, (M k).carrier := z.val.val
    have hz_cyc : ∀ j, (M j).differential (zval j) = 0 := fun j ↦ by
      have h0 : D.differential zval = 0 := D.toDG.isDGRightModule.mem_cycles.mp z.val.property
      have := congrArg (fun u : ⨁ k, (M k).carrier ↦ u j) h0
      rw [CurvedDGRightModuleCat.directSum_differential_apply, DFinsupp.zero_apply] at this
      exact this
    have hz_deg : ∀ j, zval j ∈ (M j).grading 0 := fun j ↦
      (CurvedDGRightModuleCat.mem_directSum_grading_iff M 0 zval).mp
        (D.toDG.isDGRightModule.mem_cyclesDeg.mp z.property) j
    let zj : ∀ j, (M j).toDG.isDGRightModule.cyclesDeg 0 := fun j ↦
      ⟨⟨zval j, (M j).toDG.isDGRightModule.mem_cycles.mpr (hz_cyc j)⟩,
        (M j).toDG.isDGRightModule.mem_cyclesDeg.mpr (hz_deg j)⟩
    let x_vec : ⨁ j : J, (freeHomotopyObj hA ⟶ DGHomotopyCategory.of R (M j)) :=
      ∑ j ∈ zval.support, DirectSum.lof R J _ j
        ((dgClosedToHomotopy R).map (closedHomFromFree hA (M j) (zj j)))
    refine ⟨x_vec, eSum.injective (Subtype.ext ?_)⟩
    rw [freeHomLinearEquivCohomologyZero_apply_map]
    dsimp only [x_vec]
    rw [map_sum, map_sum, Submodule.coe_sum]
    have hterm : ∀ j ∈ zval.support,
        ((eSum (Φ (DirectSum.lof R J _ j
            ((dgClosedToHomotopy R).map (closedHomFromFree hA (M j) (zj j))))) :
            D.toDG.isDGRightModule.cohomologyGrading 0) : D.toDG.isDGRightModule.Cohomology) =
          D.toDG.isDGRightModule.boundaries.mkQ
            ⟨DirectSum.of (fun k ↦ (M k).carrier) j (zj j).val.val, by
              rw [IsDGRightModule.mem_cycles, CurvedDGRightModuleCat.directSum_differential_of,
                (M j).toDG.isDGRightModule.mem_cycles.mp (zj j).val.property, map_zero]⟩ :=
      fun j _ ↦ hcomp_eval j (zj j)
    rw [Finset.sum_congr rfl hterm, ← map_sum]
    change D.toDG.isDGRightModule.boundaries.mkQ _ = D.toDG.isDGRightModule.boundaries.mkQ z.val
    congr 1
    apply Subtype.ext
    rw [Submodule.coe_sum]
    exact DirectSum.sum_support_of zval

private theorem closedHom_closedDirectSumDesc_of {J : Type u} [DecidableEq J]
    (M : J → CurvedDGRightModuleCat.{u, u, u} hA.isCurvedDGAlgebra_zero)
    {N : CurvedDGRightModuleCat.{u, u, u} hA.isCurvedDGAlgebra_zero}
    (f : ∀ j, ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (M j) ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) N)
    (j : J) (x : (M j).carrier) :
    CurvedDGRightModuleCat.closedHom (CurvedDGRightModuleCat.closedDirectSumDesc f)
      (DirectSum.of (fun k ↦ (M k).carrier) j x) =
      CurvedDGRightModuleCat.closedHom (f j) x := by
  have h1 : DirectSum.of (fun k ↦ (M k).carrier) j x =
      CurvedDGRightModuleCat.closedHom (CurvedDGRightModuleCat.closedDirectSumι M j) x := by
    rw [CurvedDGRightModuleCat.closedHom_closedDirectSumι, DirectSum.lof_eq_of]
  rw [h1, ← LinearMap.comp_apply, ← CurvedDGRightModuleCat.closedHom_comp,
    CurvedDGRightModuleCat.closedDirectSumι_desc]

/-! ### Keller's Cell Resolution Theorem -/

section CellResolution

variable (M : CurvedDGRightModuleCat.{u, u, u} hA.isCurvedDGAlgebra_zero)

/-- A single stage of the cell resolution of `M`: a right DG module `Q` equipped with a closed
morphism `g : Q ⟶ M` and a witness that `Q` belongs to `P`. -/
private structure CellStage
    (P : ObjectProperty (DGHomotopyCat hA)) where
  obj : CurvedDGRightModuleCat.{u, u, u} hA.isCurvedDGAlgebra_zero
  mor : ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) obj ⟶
    ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) M
  mem : P (DGHomotopyCategory.of R obj)

/-- Index type for step `0`: all homogeneous cycles of `M`. -/
private abbrev ZeroIndex : Type u :=
  Σ d₀ : ℤ, { z : M // z ∈ M.grading d₀ ∧ M.differential z = 0 }

/-- Stage `0` of the cell resolution: direct sum of shifted copies of `A` surjecting onto all
homogeneous cycles of `M`. -/
private noncomputable def cellStageZero
    (P : ObjectProperty (DGHomotopyCat hA))
    [P.IsTriangulated]
    [∀ J : Type u, P.IsClosedUnderColimitsOfShape (Discrete J)]
    (hFree : P (freeHomotopyObj hA)) : CellStage hA M P where
  obj := CurvedDGRightModuleCat.directSum
    (fun j : ZeroIndex hA M ↦ (freeObj hA).shift (-j.1))
  mor := CurvedDGRightModuleCat.closedDirectSumDesc
    (fun j : ZeroIndex hA M ↦ closedHomFromShiftFree hA M j.1 j.2.val j.2.property.1 j.2.property.2)
  mem :=
    P.prop_of_isColimit (CurvedDGRightModuleCat.homotopyDirectSumCofanIsColimit
      (fun j : ZeroIndex hA M ↦ (freeObj hA).shift (-j.1))) fun ⟨j⟩ ↦
      P.le_shift (-j.1) (freeHomotopyObj hA) hFree

/-- Index type for the inductive cone step: homogeneous cycles of `Q` whose image in `M` is a
boundary of a homogeneous element of degree `d - 1`. -/
private abbrev StepIndex
    (Q : CurvedDGRightModuleCat.{u, u, u} hA.isCurvedDGAlgebra_zero)
    (g : ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) Q ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) M) : Type u :=
  Σ d₀ : ℤ, { p : Q × M //
    p.1 ∈ Q.grading d₀ ∧ Q.differential p.1 = 0 ∧
    p.2 ∈ M.grading (d₀ - 1) ∧ CurvedDGRightModuleCat.closedHom g p.1 = M.differential p.2 }

/-- The attaching map `S ⟶ Q` from the direct sum of shifted copies of `A` indexed by
`StepIndex`. -/
private noncomputable def stepAttach
    (Q : CurvedDGRightModuleCat.{u, u, u} hA.isCurvedDGAlgebra_zero)
    (g : ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) Q ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) M) :
    ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ)
        (CurvedDGRightModuleCat.directSum
          (fun j : StepIndex hA M Q g ↦ (freeObj hA).shift (-j.1))) ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) Q :=
  CurvedDGRightModuleCat.closedDirectSumDesc
    (fun j : StepIndex hA M Q g ↦
      closedHomFromShiftFree hA Q j.1 j.2.val.1 j.2.property.1 j.2.property.2.1)

/-- The closed extension `cone (stepAttach) ⟶ M` extending `g` strictly on `Q`. -/
private noncomputable def stepExtend
    (Q : CurvedDGRightModuleCat.{u, u, u} hA.isCurvedDGAlgebra_zero)
    (g : ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) Q ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) M) :
    ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ)
        (CurvedDGRightModuleCat.cone (stepAttach hA M Q g)) ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) M := by
  classical
  let h_j : ∀ j : StepIndex hA M Q g, (freeObj hA).shift (-j.1) →ₗ[Aᵐᵒᵖ] M :=
    fun j ↦
      { toFun := fun (a : A) ↦ op a • j.2.val.2
        map_add' := fun (a b : A) ↦ by rw [MulOpposite.op_add, add_smul]
        map_smul' := fun (c : Aᵐᵒᵖ) (a : A) ↦ by
          simp only [RingHom.id_apply]
          change op (op c.unop • a) • j.2.val.2 = c • (op a • j.2.val.2)
          rw [op_smul_eq_mul, op_mul, mul_smul, op_unop] }
  let H : CurvedDGRightModuleCat.directSum
      (fun j : StepIndex hA M Q g ↦ (freeObj hA).shift (-j.1)) →ₗ[Aᵐᵒᵖ] M :=
    DirectSum.toModule Aᵐᵒᵖ (StepIndex hA M Q g) M h_j
  refine CurvedDGRightModuleCat.closedHomOf
    (H.comp (LinearMap.fst Aᵐᵒᵖ _ _) +
      (CurvedDGRightModuleCat.closedHom g).comp (LinearMap.snd Aᵐᵒᵖ _ _)) ?_ ?_
  · rintro p ⟨(s : ⨁ j : StepIndex hA M Q g, (freeObj hA).shift (-j.1)), q⟩ hsq
    rw [CurvedDGRightModuleCat.cone_grading] at hsq
    refine Submodule.add_mem _ ?_ (CurvedDGRightModuleCat.closedHom_mem g hsq.2)
    have hs : ∀ j, s j ∈ ((freeObj hA).shift (-j.1)).grading (p + 1) :=
      (CurvedDGRightModuleCat.mem_directSum_grading_iff _ (p + 1) s).mp hsq.1
    change H s ∈ M.grading p
    rw [← DirectSum.sum_support_of s, map_sum]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    rw [← DirectSum.lof_eq_of Aᵐᵒᵖ, DirectSum.toModule_lof]
    let a : A := s j
    have ha : a ∈ 𝒜 (p + 1 - j.1) := by
      simpa only [CurvedDGRightModuleCat.shift_grading, sub_eq_add_neg] using hs j
    have hmem := SetLike.GradedSMul.smul_mem
      (((InternalGrading.ofDecomposition 𝒜).mem_opposite_piece_iff _ (op a)).mpr
        (by simpa only [InternalGrading.ofDecomposition_piece, unop_op] using ha))
      j.2.property.2.2.1
    change op a • j.2.val.2 ∈ M.grading p
    simpa only [vadd_eq_add, sub_add_sub_cancel, add_sub_cancel_right] using hmem
  · rintro ⟨(s : ⨁ j : StepIndex hA M Q g, (freeObj hA).shift (-j.1)), q⟩
    rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      CurvedDGRightModuleCat.cone_differential_apply,
      LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply]
    change M.differential (H s + CurvedDGRightModuleCat.closedHom g q) =
      H (-((CurvedDGRightModuleCat.directSum
          (fun j : StepIndex hA M Q g ↦ (freeObj hA).shift (-j.1))).differential s)) +
        CurvedDGRightModuleCat.closedHom g
          (CurvedDGRightModuleCat.closedHom (stepAttach hA M Q g) s + Q.differential q)
    rw [map_add, map_neg, map_add, CurvedDGRightModuleCat.differential_closedHom]
    suffices hS : M.differential (H s) =
        -H ((CurvedDGRightModuleCat.directSum
          (fun j : StepIndex hA M Q g ↦ (freeObj hA).shift (-j.1))).differential s) +
        CurvedDGRightModuleCat.closedHom g
          (CurvedDGRightModuleCat.closedHom (stepAttach hA M Q g) s) by
      rw [hS]; abel
    rw [← DirectSum.sum_support_of s, map_sum, map_sum, map_sum, map_sum, map_sum, map_sum,
      ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    let a : A := s j
    have hstep : CurvedDGRightModuleCat.closedHom (stepAttach hA M Q g)
        (DirectSum.of (fun i : StepIndex hA M Q g ↦ ((freeObj hA).shift (-i.1)).carrier) j (s j)) =
        op a • j.2.val.1 := by
      unfold stepAttach
      rw [closedHom_closedDirectSumDesc_of hA, closedHom_closedHomFromShiftFree]
    rw [CurvedDGRightModuleCat.directSum_differential_of, hstep, map_smul, j.2.property.2.2.2]
    rw [← DirectSum.lof_eq_of Aᵐᵒᵖ, ← DirectSum.lof_eq_of Aᵐᵒᵖ,
      DirectSum.toModule_lof, DirectSum.toModule_lof]
    let da : A := ((freeObj hA).shift (-j.1)).differential (s j)
    change M.differential (op a • j.2.val.2) =
      -(op da • j.2.val.2) + op a • M.differential j.2.val.2
    have hda : da = (-j.1).negOnePow • d a :=
      CurvedDGRightModuleCat.shift_differential_apply (freeObj hA) (-j.1) a
    rw [M.toDG.isDGRightModule.leibniz j.2.property.2.2.1 a, hda]
    have hsign : (j.1 - 1).negOnePow = -((-j.1).negOnePow) := by
      rw [Int.negOnePow_sub, Int.negOnePow_one, Int.negOnePow_neg, mul_neg, mul_one]
    rw [hsign]
    rcases Int.units_eq_one_or (-j.1).negOnePow with hu | hu
    · simp only [hu, Units.smul_def, Units.val_neg, Units.val_one, neg_zsmul, one_zsmul]
      rw [add_comm]
    · simp only [hu, Units.smul_def, Units.val_neg, Units.val_one, neg_neg, one_zsmul,
        MulOpposite.op_neg, neg_smul]
      rw [add_comm]

private theorem coneInclusion_comp_stepExtend
    (Q : CurvedDGRightModuleCat.{u, u, u} hA.isCurvedDGAlgebra_zero)
    (g : ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) Q ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) M) :
    CurvedDGRightModuleCat.coneInclusion (stepAttach hA M Q g) ≫ stepExtend hA M Q g = g := by
  classical
  apply CurvedDGRightModuleCat.closedHom_ext
  intro q
  rw [CurvedDGRightModuleCat.closedHom_comp, LinearMap.comp_apply,
    CurvedDGRightModuleCat.closedHom_coneInclusion, LinearMap.inr_apply]
  unfold stepExtend
  rw [CurvedDGRightModuleCat.closedHom_closedHomOf, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.comp_apply]
  change (DirectSum.toModule Aᵐᵒᵖ (StepIndex hA M Q g) M _) 0 +
      CurvedDGRightModuleCat.closedHom g q = CurvedDGRightModuleCat.closedHom g q
  rw [map_zero, zero_add]

/-- The inductive step from `stage` to `cone (stepAttach)`. -/
private noncomputable def cellStageSucc
    (P : ObjectProperty (DGHomotopyCat hA))
    [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    [∀ J : Type u, P.IsClosedUnderColimitsOfShape (Discrete J)]
    (hFree : P (freeHomotopyObj hA))
    (st : CellStage hA M P) : CellStage hA M P where
  obj := CurvedDGRightModuleCat.cone (stepAttach hA M st.obj st.mor)
  mor := stepExtend hA M st.obj st.mor
  mem :=
    CurvedDGRightModuleCat.prop_cone (stepAttach hA M st.obj st.mor) P
      (P.prop_of_isColimit (CurvedDGRightModuleCat.homotopyDirectSumCofanIsColimit
        (fun j : StepIndex hA M st.obj st.mor ↦ (freeObj hA).shift (-j.1))) fun ⟨j⟩ ↦
        P.le_shift (-j.1) (freeHomotopyObj hA) hFree)
      st.mem

/-- The inductive tower of cell stages `Q₀ → Q₁ → Q₂ → ⋯`. -/
private noncomputable def cellTower
    (P : ObjectProperty (DGHomotopyCat hA))
    [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    [∀ J : Type u, P.IsClosedUnderColimitsOfShape (Discrete J)]
    (hFree : P (freeHomotopyObj hA)) : ℕ → CellStage hA M P
  | 0 => cellStageZero hA M P hFree
  | n + 1 => cellStageSucc hA M P hFree (cellTower P hFree n)

/-- Transition map `Qₙ ⟶ Qₙ₊₁` in the cell tower. -/
private noncomputable def cellTowerIncl
    (P : ObjectProperty (DGHomotopyCat hA))
    [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    [∀ J : Type u, P.IsClosedUnderColimitsOfShape (Discrete J)]
    (hFree : P (freeHomotopyObj hA)) (n : ℕ) :
    ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (cellTower hA M P hFree n).obj ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (cellTower hA M P hFree (n + 1)).obj :=
  CurvedDGRightModuleCat.coneInclusion
    (stepAttach hA M (cellTower hA M P hFree n).obj (cellTower hA M P hFree n).mor)

private theorem cellTowerIncl_comp_mor
    (P : ObjectProperty (DGHomotopyCat hA))
    [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    [∀ J : Type u, P.IsClosedUnderColimitsOfShape (Discrete J)]
    (hFree : P (freeHomotopyObj hA)) (n : ℕ) :
    cellTowerIncl hA M P hFree n ≫ (cellTower hA M P hFree (n + 1)).mor =
      (cellTower hA M P hFree n).mor :=
  coneInclusion_comp_stepExtend hA M _ _

/-- Every cycle `x` of `Qₙ` whose image in `M` is a boundary becomes a boundary in `Qₙ₊₁`. -/
private theorem cellTowerIncl_kills_cycle
    (P : ObjectProperty (DGHomotopyCat hA))
    [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    [∀ J : Type u, P.IsClosedUnderColimitsOfShape (Discrete J)]
    (hFree : P (freeHomotopyObj hA)) (n : ℕ)
    (x : (cellTower hA M P hFree n).obj)
    (hx : (cellTower hA M P hFree n).obj.differential x = 0)
    (y : M)
    (hxy : CurvedDGRightModuleCat.closedHom (cellTower hA M P hFree n).mor x = M.differential y) :
    ∃ r : (cellTower hA M P hFree (n + 1)).obj,
      (cellTower hA M P hFree (n + 1)).obj.differential r =
        CurvedDGRightModuleCat.closedHom (cellTowerIncl hA M P hFree n) x := by
  classical
  let Q := (cellTower hA M P hFree n).obj
  let g := (cellTower hA M P hFree n).mor
  have hM := M.toDG.isDGRightModule
  have hQ := Q.toDG.isDGRightModule
  have hpiece : ∀ d₀ : ℤ, ∃ r : CurvedDGRightModuleCat.cone (stepAttach hA M Q g),
      (CurvedDGRightModuleCat.cone (stepAttach hA M Q g)).differential r =
        CurvedDGRightModuleCat.closedHom
          (CurvedDGRightModuleCat.coneInclusion (stepAttach hA M Q g))
          (DirectSum.decompose Q.grading x d₀ : Q) := by
    intro d₀
    let xd : Q := (DirectSum.decompose Q.grading x d₀ : Q)
    let yd : M := (DirectSum.decompose M.grading y (d₀ - 1) : M)
    have hxd_deg : xd ∈ Q.grading d₀ := (DirectSum.decompose Q.grading x d₀).property
    have hxd_cyc : Q.differential xd = 0 := hQ.map_decompose_eq_zero hx d₀
    have hyd_deg : yd ∈ M.grading (d₀ - 1) := (DirectSum.decompose M.grading y (d₀ - 1)).property
    have hgxd : CurvedDGRightModuleCat.closedHom g xd = M.differential yd := by
      have h1 : (DirectSum.decompose M.grading (CurvedDGRightModuleCat.closedHom g x) d₀ : M) =
          CurvedDGRightModuleCat.closedHom g xd := by
        have hxsum : CurvedDGRightModuleCat.closedHom g x =
            ∑ p ∈ (DirectSum.decompose Q.grading x).support,
              CurvedDGRightModuleCat.closedHom g (DirectSum.decompose Q.grading x p : Q) := by
          conv_lhs => rw [← DirectSum.sum_support_decompose Q.grading x, map_sum]
        rw [hxsum, DirectSum.decompose_sum, DFinsupp.finsetSum_apply, Submodule.coe_sum]
        by_cases hd : d₀ ∈ (DirectSum.decompose Q.grading x).support
        · rw [Finset.sum_eq_single d₀]
          · exact DirectSum.decompose_of_mem_same M.grading
              (CurvedDGRightModuleCat.closedHom_mem g (DirectSum.decompose Q.grading x d₀).property)
          · intro p _ hpd
            exact DirectSum.decompose_of_mem_ne M.grading
              (CurvedDGRightModuleCat.closedHom_mem g
                (DirectSum.decompose Q.grading x p).property)
              hpd
          · intro hnot; exact absurd hd hnot
        · have hxd0 : xd = 0 := by
            have h0 : DirectSum.decompose Q.grading x d₀ = 0 := DFinsupp.notMem_support_iff.mp hd
            exact congrArg Subtype.val h0
          rw [hxd0, map_zero]
          refine Finset.sum_eq_zero fun p hp ↦ ?_
          exact DirectSum.decompose_of_mem_ne M.grading
            (CurvedDGRightModuleCat.closedHom_mem g (DirectSum.decompose Q.grading x p).property)
            (fun h ↦ hd (h ▸ hp))
      have h2 := hM.map_decompose (d₀ - 1) y
      rw [sub_add_cancel, ← hxy] at h2
      rw [← h1, ← h2]
    let j : StepIndex hA M Q g := ⟨d₀, ⟨(xd, yd), hxd_deg, hxd_cyc, hyd_deg, hgxd⟩⟩
    let s : CurvedDGRightModuleCat.directSum
        (fun i : StepIndex hA M Q g ↦ (freeObj hA).shift (-i.1)) :=
      DirectSum.of (fun i : StepIndex hA M Q g ↦ ((freeObj hA).shift (-i.1)).carrier) j (1 : A)
    refine ⟨(s, 0), ?_⟩
    rw [CurvedDGRightModuleCat.cone_differential_apply,
      CurvedDGRightModuleCat.closedHom_coneInclusion, LinearMap.inr_apply]
    refine Prod.ext ?_ ?_
    · rw [CurvedDGRightModuleCat.directSum_differential_of]
      have h1 : ((freeObj hA).shift (-j.1)).differential (1 : A) = 0 := by
        rw [CurvedDGRightModuleCat.shift_differential_apply]
        change (-j.1).negOnePow • d 1 = 0
        rw [hA.map_one_eq_zero, smul_zero]
      rw [h1, map_zero, neg_zero]
    · rw [map_zero, add_zero]
      dsimp only [s, stepAttach]
      rw [closedHom_closedDirectSumDesc_of hA, closedHom_closedHomFromShiftFree]
      change op (1 : A) • xd = xd
      rw [op_one, one_smul]
  choose r hr using hpiece
  refine ⟨∑ d₀ ∈ (DirectSum.decompose Q.grading x).support, r d₀, ?_⟩
  change (CurvedDGRightModuleCat.cone (stepAttach hA M Q g)).differential
      (∑ d₀ ∈ (DirectSum.decompose Q.grading x).support, r d₀) =
    CurvedDGRightModuleCat.closedHom
      (CurvedDGRightModuleCat.coneInclusion (stepAttach hA M Q g)) x
  rw [map_sum]
  conv_rhs => rw [← DirectSum.sum_support_decompose Q.grading x, map_sum]
  exact Finset.sum_congr rfl fun d₀ _ ↦ hr d₀

/-- **Keller's Cell Resolution Theorem**: for any `Type u`-coproduct-closed isomorphism-closed
triangulated subcategory `P` of `K(A)` containing the free rank-one module `A`, every right DG
`A`-module `M` admits a closed quasi-isomorphism `g : C ⟶ M` with `C ∈ P`. -/
theorem exists_quasiIso_cellResolution
    (P : ObjectProperty (DGHomotopyCat hA))
    [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    [∀ J : Type u, P.IsClosedUnderColimitsOfShape (Discrete J)]
    (hFree : P (freeHomotopyObj hA)) :
    ∃ (C : CurvedDGRightModuleCat.{u, u, u} hA.isCurvedDGAlgebra_zero)
      (g : ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) C ⟶
        ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) M),
      IsQuasiIsoClosed hA g ∧ P (DGHomotopyCategory.of R C) := by
  classical
  let T := fun n : ULift.{u} ℕ ↦ (cellTower hA M P hFree n.down).obj
  let D := CurvedDGRightModuleCat.directSum T
  let ι := fun n : ULift.{u} ℕ ↦ CurvedDGRightModuleCat.closedDirectSumι T n
  let σ : ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) D ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) D :=
    CurvedDGRightModuleCat.closedDirectSumDesc fun n : ULift.{u} ℕ ↦
      cellTowerIncl hA M P hFree n.down ≫ ι (ULift.up (n.down + 1))
  let Φ : ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) D ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) D :=
    𝟙 _ - σ
  let G : ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) D ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) M :=
    CurvedDGRightModuleCat.closedDirectSumDesc fun n : ULift.{u} ℕ ↦
      (cellTower hA M P hFree n.down).mor
  have hΦG : Φ ≫ G = 0 := by
    apply CurvedDGRightModuleCat.closedDirectSum_hom_ext T
    intro n
    simp only [Φ, Preadditive.comp_sub, Preadditive.sub_comp, Category.id_comp, comp_zero]
    rw [sub_eq_zero]
    simp only [σ, G, ι, Category.assoc, CurvedDGRightModuleCat.closedDirectSumι_desc_assoc,
      CurvedDGRightModuleCat.closedDirectSumι_desc, cellTowerIncl_comp_mor]
  let C := CurvedDGRightModuleCat.cone Φ
  let g := CurvedDGRightModuleCat.coneDesc Φ G hΦG
  have hDP : P (DGHomotopyCategory.of R D) :=
    P.prop_of_isColimit (CurvedDGRightModuleCat.homotopyDirectSumCofanIsColimit T) fun ⟨n⟩ ↦
      (cellTower hA M P hFree n.down).mem
  have hCP : P (DGHomotopyCategory.of R C) :=
    CurvedDGRightModuleCat.prop_cone Φ P hDP hDP
  refine ⟨C, g, ⟨?_, ?_⟩, hCP⟩
  · -- Surjectivity on cycles (up to boundaries): already achieved by stage `0`.
    intro y hy
    have hM := M.toDG.isDGRightModule
    let x₀ : (CurvedDGRightModuleCat.directSum
        (fun j : ZeroIndex hA M ↦ (freeObj hA).shift (-j.1))).carrier :=
      ∑ d₀ ∈ (DirectSum.decompose M.grading y).support,
        DirectSum.of (fun j : ZeroIndex hA M ↦ ((freeObj hA).shift (-j.1)).carrier)
          ⟨d₀, ⟨(DirectSum.decompose M.grading y d₀ : M),
            (DirectSum.decompose M.grading y d₀).property,
            hM.map_decompose_eq_zero hy d₀⟩⟩ (1 : A)
    have hx₀_cyc : (cellTower hA M P hFree 0).obj.differential x₀ = 0 := by
      change (CurvedDGRightModuleCat.directSum _).differential x₀ = 0
      dsimp only [x₀]
      rw [map_sum]
      refine Finset.sum_eq_zero fun d₀ _ ↦ ?_
      rw [CurvedDGRightModuleCat.directSum_differential_of]
      have h1 : ((freeObj hA).shift (-d₀)).differential (1 : A) = 0 := by
        rw [CurvedDGRightModuleCat.shift_differential_apply]
        change (-d₀).negOnePow • d 1 = 0
        rw [hA.map_one_eq_zero, smul_zero]
      rw [h1, map_zero]
    have hgx₀ : CurvedDGRightModuleCat.closedHom (cellTower hA M P hFree 0).mor x₀ = y := by
      change CurvedDGRightModuleCat.closedHom (CurvedDGRightModuleCat.closedDirectSumDesc _) x₀ = y
      dsimp only [x₀]
      rw [map_sum]
      conv_rhs => rw [← DirectSum.sum_support_decompose M.grading y]
      refine Finset.sum_congr rfl fun d₀ _ ↦ ?_
      rw [closedHom_closedDirectSumDesc_of hA, closedHom_closedHomFromShiftFree]
      change op (1 : A) • (DirectSum.decompose M.grading y d₀ : M) = _
      rw [op_one, one_smul]
    let x₀' : (T (ULift.up 0)).carrier := x₀
    let c : C := (0, DirectSum.of (fun k ↦ (T k).carrier) (ULift.up 0) x₀')
    refine ⟨c, 0, ?_, ?_⟩
    · change (CurvedDGRightModuleCat.cone Φ).differential c = 0
      rw [CurvedDGRightModuleCat.cone_differential_apply]
      refine Prod.ext ?_ ?_
      · change -(D.differential 0) = 0
        rw [map_zero, neg_zero]
      · change CurvedDGRightModuleCat.closedHom Φ 0 +
            D.differential (DirectSum.of (fun k ↦ (T k).carrier) (ULift.up 0) x₀') = 0
        rw [map_zero, zero_add, CurvedDGRightModuleCat.directSum_differential_of]
        change DirectSum.of (fun k ↦ (T k).carrier) (ULift.up 0)
            ((cellTower hA M P hFree 0).obj.differential x₀) = 0
        rw [hx₀_cyc, map_zero]
    · rw [map_zero, add_zero]
      dsimp only [g]
      rw [CurvedDGRightModuleCat.closedHom_coneDesc, LinearMap.comp_apply]
      change CurvedDGRightModuleCat.closedHom G
          (DirectSum.of (fun k ↦ (T k).carrier) (ULift.up 0) x₀') = y
      dsimp only [G]
      rw [closedHom_closedDirectSumDesc_of hA]
      exact hgx₀
  · -- Injectivity on cohomology: elementary finite-support telescoping.
    rintro ⟨(s : ⨁ n : ULift.{u} ℕ, (T n).carrier),
      (q : ⨁ n : ULift.{u} ℕ, (T n).carrier)⟩ y hsq_cyc hgsq
    let toDS : D.carrier ≃ₗ[Aᵐᵒᵖ] ⨁ n : ULift.{u} ℕ, (T n).carrier := LinearEquiv.refl _ _
    have hq_eq : CurvedDGRightModuleCat.closedHom Φ s + D.differential q = 0 := by
      have := congrArg Prod.snd hsq_cyc
      simpa only [C, CurvedDGRightModuleCat.cone_differential_apply, Prod.snd_zero] using this
    have hGq : CurvedDGRightModuleCat.closedHom G q = M.differential y := by
      dsimp only [g] at hgsq
      rw [CurvedDGRightModuleCat.closedHom_coneDesc, LinearMap.comp_apply] at hgsq
      exact hgsq
    -- Component formula for `σ(x)` at index `n`.
    have hσ_comp : ∀ (x : ⨁ n : ULift.{u} ℕ, (T n).carrier) (k : ℕ),
        toDS (CurvedDGRightModuleCat.closedHom σ x) (ULift.up k) =
          match k with
          | 0 => 0
          | m + 1 => CurvedDGRightModuleCat.closedHom (cellTowerIncl hA M P hFree m)
              (x (ULift.up m)) := by
      intro x k
      conv_lhs => rw [← DirectSum.sum_support_of x]
      rw [map_sum, map_sum, DFinsupp.finsetSum_apply]
      have hterm : ∀ j ∈ x.support,
          toDS (CurvedDGRightModuleCat.closedHom σ
              (DirectSum.of (fun n ↦ (T n).carrier) j (x j))) (ULift.up k) =
            if j.down + 1 = k then
              DirectSum.of (fun n ↦ (T n).carrier) (ULift.up (j.down + 1))
                (CurvedDGRightModuleCat.closedHom (cellTowerIncl hA M P hFree j.down) (x j))
                (ULift.up k)
            else 0 := by
        intro j _
        have hstep : CurvedDGRightModuleCat.closedHom σ
              (DirectSum.of (fun n ↦ (T n).carrier) j (x j)) =
            DirectSum.of (fun n ↦ (T n).carrier) (ULift.up (j.down + 1))
              (CurvedDGRightModuleCat.closedHom (cellTowerIncl hA M P hFree j.down) (x j)) := by
          dsimp only [σ]
          rw [closedHom_closedDirectSumDesc_of hA, CurvedDGRightModuleCat.closedHom_comp,
            LinearMap.comp_apply]
          dsimp only [ι]
          rw [CurvedDGRightModuleCat.closedHom_closedDirectSumι, DirectSum.lof_eq_of]
        rw [hstep]
        change DirectSum.of (fun n ↦ (T n).carrier) (ULift.up (j.down + 1)) _ (ULift.up k) = _
        split_ifs with hjk
        · rfl
        · exact DirectSum.of_eq_of_ne _ _ _ (fun h ↦ hjk (congrArg ULift.down h.symm))
      rw [Finset.sum_congr rfl hterm]
      cases k with
      | zero =>
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp
      | succ m =>
        by_cases hm : ULift.up m ∈ x.support
        · rw [Finset.sum_eq_single (ULift.up m)]
          · simp only [↓reduceIte, DirectSum.of_eq_same]
          · intro j _ hjm
            have hne : j.down + 1 ≠ m + 1 := fun h ↦ hjm (ULift.ext (Nat.succ.inj h))
            simp only [hne, ↓reduceIte]
          · intro hnot; exact absurd hm hnot
        · rw [Finset.sum_eq_zero]
          · have hxm : x (ULift.up m) = 0 := DFinsupp.notMem_support_iff.mp hm
            dsimp only
            rw [hxm, map_zero]
          · intro j hj
            have hne : j.down + 1 ≠ m + 1 := fun h ↦ hm (by
              have : j = ULift.up m := ULift.ext (Nat.succ.inj h)
              rwa [← this])
            simp only [hne, ↓reduceIte]
    -- Componentwise equation from `Φ s + d q = 0`:
    -- at `0`: `s 0 + d (q 0) = 0`,
    -- at `m + 1`: `s (m + 1) - incl m (s m) + d (q (m + 1)) = 0`.
    have hΦ_comp : ∀ (x : ⨁ n : ULift.{u} ℕ, (T n).carrier) (k : ℕ),
        toDS (CurvedDGRightModuleCat.closedHom Φ x) (ULift.up k) =
          x (ULift.up k) - toDS (CurvedDGRightModuleCat.closedHom σ x) (ULift.up k) := fun x k ↦ by
      have hsub : CurvedDGRightModuleCat.closedHom Φ x =
          toDS.symm x - CurvedDGRightModuleCat.closedHom σ x := by
        have hadd : Φ + σ = 𝟙 _ := sub_add_cancel _ _
        have := congrArg (fun u ↦ CurvedDGRightModuleCat.closedHom u x) hadd
        rw [CurvedDGRightModuleCat.closedHom_add, LinearMap.add_apply,
          CurvedDGRightModuleCat.closedHom_id, LinearMap.id_apply] at this
        exact eq_sub_of_add_eq this
      rw [hsub, map_sub, LinearEquiv.apply_symm_apply, DFinsupp.sub_apply]
    have hcomp0 : s (ULift.up 0) + (T (ULift.up 0)).differential (q (ULift.up 0)) = 0 := by
      have := congrArg (fun u ↦ toDS u (ULift.up 0)) hq_eq
      rw [map_add, map_zero, DFinsupp.add_apply, DFinsupp.zero_apply, hΦ_comp, hσ_comp,
        sub_zero] at this
      have hdq : toDS (D.differential q) (ULift.up 0) =
          (T (ULift.up 0)).differential (q (ULift.up 0)) :=
        CurvedDGRightModuleCat.directSum_differential_apply T q (ULift.up 0)
      rw [hdq] at this
      exact this
    have hcomps : ∀ m : ℕ,
        s (ULift.up (m + 1)) -
            CurvedDGRightModuleCat.closedHom (cellTowerIncl hA M P hFree m) (s (ULift.up m)) +
          (T (ULift.up (m + 1))).differential (q (ULift.up (m + 1))) = 0 := fun m ↦ by
      have := congrArg (fun u ↦ toDS u (ULift.up (m + 1))) hq_eq
      rw [map_add, map_zero, DFinsupp.add_apply, DFinsupp.zero_apply, hΦ_comp, hσ_comp] at this
      have hdq : toDS (D.differential q) (ULift.up (m + 1)) =
          (T (ULift.up (m + 1))).differential (q (ULift.up (m + 1))) :=
        CurvedDGRightModuleCat.directSum_differential_apply T q (ULift.up (m + 1))
      rw [hdq] at this
      exact this
    -- Define the cumulative partial sums `w n ∈ T (ULift.up n)` recursively.
    let w : ∀ n : ℕ, T (ULift.up n) := fun n ↦
      Nat.rec (q (ULift.up 0))
        (fun m wm ↦ CurvedDGRightModuleCat.closedHom (cellTowerIncl hA M P hFree m) wm +
          q (ULift.up (m + 1))) n
    have hw_zero : w 0 = q (ULift.up 0) := rfl
    have hw_succ : ∀ m : ℕ,
        w (m + 1) = CurvedDGRightModuleCat.closedHom (cellTowerIncl hA M P hFree m) (w m) +
          q (ULift.up (m + 1)) := fun _ ↦ rfl
    have hdw : ∀ n : ℕ, (T (ULift.up n)).differential (w n) = -(s (ULift.up n)) := by
      intro n
      induction n with
      | zero =>
        rw [hw_zero]
        exact eq_neg_of_add_eq_zero_right hcomp0
      | succ m ih =>
        rw [hw_succ, map_add, CurvedDGRightModuleCat.differential_closedHom, ih, map_neg]
        have hm := hcomps m
        exact eq_neg_of_add_eq_zero_right (by
          calc s (ULift.up (m + 1)) +
              (-CurvedDGRightModuleCat.closedHom (cellTowerIncl hA M P hFree m) (s (ULift.up m)) +
                (T (ULift.up (m + 1))).differential (q (ULift.up (m + 1))))
              = s (ULift.up (m + 1)) -
                  CurvedDGRightModuleCat.closedHom (cellTowerIncl hA M P hFree m) (s (ULift.up m)) +
                (T (ULift.up (m + 1))).differential (q (ULift.up (m + 1))) := by abel
            _ = 0 := hm)
    have hgw : ∀ n : ℕ,
        CurvedDGRightModuleCat.closedHom (cellTower hA M P hFree n).mor (w n) =
          ∑ k ∈ Finset.range (n + 1),
            CurvedDGRightModuleCat.closedHom (cellTower hA M P hFree k).mor (q (ULift.up k)) := by
      intro n
      induction n with
      | zero =>
        simp [hw_zero]
      | succ m ih =>
        rw [hw_succ, map_add, ← LinearMap.comp_apply, ← CurvedDGRightModuleCat.closedHom_comp,
          cellTowerIncl_comp_mor, ih, ← Finset.sum_range_succ]
    -- Choose `N` strictly above the supports of `s` and `q`.
    let N : ℕ := (s.support.image ULift.down ∪ q.support.image ULift.down).sup id + 1
    have hs_ge : ∀ k : ℕ, N ≤ k → s (ULift.up k) = 0 := fun k hk ↦ by
      by_contra hne
      have hmem : ULift.up k ∈ s.support := DFinsupp.mem_support_iff.mpr hne
      have hle : k ≤ (s.support.image ULift.down ∪ q.support.image ULift.down).sup id :=
        Finset.le_sup (f := id)
          (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨ULift.up k, hmem, rfl⟩))
      omega
    have hq_ge : ∀ k : ℕ, N ≤ k → q (ULift.up k) = 0 := fun k hk ↦ by
      by_contra hne
      have hmem : ULift.up k ∈ q.support := DFinsupp.mem_support_iff.mpr hne
      have hle : k ≤ (s.support.image ULift.down ∪ q.support.image ULift.down).sup id :=
        Finset.le_sup (f := id)
          (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨ULift.up k, hmem, rfl⟩))
      omega
    have hwN_cyc : (cellTower hA M P hFree N).obj.differential (w N) = 0 := by
      change (T (ULift.up N)).differential (w N) = 0
      rw [hdw N, hs_ge N le_rfl, neg_zero]
    have hgwN : CurvedDGRightModuleCat.closedHom (cellTower hA M P hFree N).mor (w N) =
        M.differential y := by
      rw [hgw N, ← hGq]
      conv_rhs => rw [← DirectSum.sum_support_of q, map_sum]
      have hq_sub : q.support ⊆ (Finset.range (N + 1)).image ULift.up := by
        intro j hj
        refine Finset.mem_image.mpr ⟨j.down, Finset.mem_range.mpr ?_, rfl⟩
        have hle : j.down ≤ (s.support.image ULift.down ∪ q.support.image ULift.down).sup id :=
          Finset.le_sup (f := id)
            (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, hj, rfl⟩))
        omega
      rw [Finset.sum_subset hq_sub]
      · rw [Finset.sum_image (fun a _ b _ h ↦ congrArg ULift.down h)]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [G]
        rw [closedHom_closedDirectSumDesc_of hA]
      · intro j _ hj
        have h0 : q j = 0 := DFinsupp.notMem_support_iff.mp hj
        rw [h0, map_zero, map_zero]
    obtain ⟨r, hr⟩ := cellTowerIncl_kills_cycle hA M P hFree N (w N) hwN_cyc y hgwN
    -- Assemble `(u, v) ∈ C` with `d_C (u, v) = (s, q)`.
    let u : ⨁ n : ULift.{u} ℕ, (T n).carrier :=
      ∑ k ∈ Finset.range (N + 1), DirectSum.of (fun n ↦ (T n).carrier) (ULift.up k) (w k)
    let v : ⨁ n : ULift.{u} ℕ, (T n).carrier :=
      DirectSum.of (fun n ↦ (T n).carrier) (ULift.up (N + 1)) r
    have hu_apply : ∀ k : ℕ, u (ULift.up k) = if k ≤ N then w k else 0 := fun k ↦ by
      dsimp only [u]
      rw [DFinsupp.finsetSum_apply]
      by_cases hk : k ≤ N
      · simp only [hk, ↓reduceIte]
        rw [Finset.sum_eq_single k]
        · exact DirectSum.of_eq_same _ _
        · intro j _ hjk
          exact DirectSum.of_eq_of_ne _ _ _ (fun h ↦ hjk (congrArg ULift.down h.symm))
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · simp only [hk, ↓reduceIte]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hjlt : j < N + 1 := Finset.mem_range.mp hj
        exact DirectSum.of_eq_of_ne _ _ _ (fun h ↦ hk (by
          have : k = j := congrArg ULift.down h
          omega))
    refine ⟨(u, v), ?_⟩
    change (CurvedDGRightModuleCat.cone Φ).differential (u, v) = (s, q)
    rw [CurvedDGRightModuleCat.cone_differential_apply]
    refine Prod.ext ?_ ?_
    · apply toDS.injective
      ext ⟨k⟩
      rw [map_neg, DFinsupp.neg_apply]
      have hdu : toDS (D.differential u) (ULift.up k) =
          (T (ULift.up k)).differential (u (ULift.up k)) :=
        CurvedDGRightModuleCat.directSum_differential_apply T u (ULift.up k)
      rw [hdu, hu_apply]
      change -(T (ULift.up k)).differential (if k ≤ N then w k else 0) = s (ULift.up k)
      by_cases hk : k ≤ N
      · simp only [hk, ↓reduceIte, hdw k, neg_neg]
      · simp only [hk, ↓reduceIte, map_zero, neg_zero, hs_ge k (by omega)]
    · apply toDS.injective
      ext ⟨k⟩
      rw [map_add, DFinsupp.add_apply, hΦ_comp, hσ_comp]
      have hdv : toDS (D.differential v) (ULift.up k) =
          (T (ULift.up k)).differential (v (ULift.up k)) :=
        CurvedDGRightModuleCat.directSum_differential_apply T v (ULift.up k)
      rw [hdv]
      change _ = q (ULift.up k)
      cases k with
      | zero =>
        dsimp only
        rw [hu_apply 0, hw_zero]
        simp only [Nat.zero_le, ↓reduceIte, sub_zero]
        have hv0 : v (ULift.up 0) = 0 :=
          DirectSum.of_eq_of_ne _ _ _ (fun h ↦ Nat.succ_ne_zero N (congrArg ULift.down h.symm))
        rw [hv0, map_zero, add_zero]
      | succ m =>
        dsimp only
        by_cases hm : m < N
        · have hm1 : m + 1 ≤ N := by omega
          have hm0 : m ≤ N := by omega
          have hvm : v (ULift.up (m + 1)) = 0 :=
            DirectSum.of_eq_of_ne _ _ _ (by
              intro h; have h' : m + 1 = N + 1 := congrArg ULift.down h; omega)
          rw [hu_apply (m + 1), hu_apply m, hvm]
          simp only [hm1, hm0, ↓reduceIte, map_zero, add_zero, hw_succ m]
          abel
        · by_cases hmeq : m = N
          · subst hmeq
            have hN1 : ¬ N + 1 ≤ N := by omega
            have hvN : v (ULift.up (N + 1)) = r := DirectSum.of_eq_same _ _
            rw [hu_apply (N + 1), hu_apply N, hvN, hq_ge (N + 1) (by omega)]
            simp only [hN1, le_rfl, ↓reduceIte, zero_sub]
            change -CurvedDGRightModuleCat.closedHom (cellTowerIncl hA M P hFree N) (w N) +
              (cellTower hA M P hFree (N + 1)).obj.differential r = 0
            rw [hr, neg_add_cancel]
          · have hm1 : ¬ m + 1 ≤ N := by omega
            have hm0 : ¬ m ≤ N := by omega
            have hvm : v (ULift.up (m + 1)) = 0 :=
              DirectSum.of_eq_of_ne _ _ _ (by
                intro h; have h' : m + 1 = N + 1 := congrArg ULift.down h; omega)
            rw [hu_apply (m + 1), hu_apply m, hvm, hq_ge (m + 1) (by omega)]
            simp only [hm1, hm0, ↓reduceIte, map_zero, sub_zero, add_zero]

/-- **Localizing Generation of `K_p(A)`**: every `Type u`-coproduct-closed isomorphism-closed
triangulated subcategory of `K(A)` containing the free rank-one module `A` contains all
K-projective right DG `A`-modules. -/
theorem isKProjectiveDG_le_of_localizing
    (P : ObjectProperty (DGHomotopyCat hA))
    [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    [∀ J : Type u, P.IsClosedUnderColimitsOfShape (Discrete J)]
    (hFree : P (freeHomotopyObj hA)) :
    IsKProjectiveDG hA ≤ P := by
  intro M hM
  let M₀ := DGHomotopyCategory.underlying R M
  let P' : ObjectProperty (DGHomotopyCat hA) := P ⊓ IsKProjectiveDG hA
  have hFree' : P' (freeHomotopyObj hA) := ⟨hFree, isKProjectiveDG_freeHomotopyObj hA⟩
  have : P'.IsClosedUnderIsomorphisms :=
    ⟨fun e h ↦ ⟨P.prop_of_iso e h.1, (IsKProjectiveDG hA).prop_of_iso e h.2⟩⟩
  have : P'.ContainsZero :=
    ⟨0, Limits.isZero_zero _, ⟨P.prop_zero, (IsKProjectiveDG hA).prop_zero⟩⟩
  have : P'.IsStableUnderShift ℤ := inferInstanceAs ((P ⊓ IsKProjectiveDG hA).IsStableUnderShift ℤ)
  have : P'.IsTriangulatedClosed₂ :=
    ObjectProperty.IsTriangulatedClosed₂.mk' fun T hT h₁ h₃ ↦
      ⟨P.ext_of_isTriangulatedClosed₂ T hT h₁.1 h₃.1,
        (IsKProjectiveDG hA).ext_of_isTriangulatedClosed₂ T hT h₁.2 h₃.2⟩
  have : P'.IsTriangulated := ⟨⟩
  have : ∀ J : Type u, P'.IsClosedUnderColimitsOfShape (Discrete J) := fun J ↦
    ⟨by
      rintro X ⟨p⟩
      exact ⟨P.prop_of_isColimit p.isColimit fun j ↦ (p.prop_diag_obj j).1,
        (IsKProjectiveDG hA).prop_of_isColimit p.isColimit fun j ↦ (p.prop_diag_obj j).2⟩⟩
  obtain ⟨C, g, hg, hCP'⟩ := exists_quasiIso_cellResolution hA M₀ P' hFree'
  have hM₀ : IsKProjectiveDG hA (DGHomotopyCategory.of R M₀) := hM
  have : IsIso ((dgClosedToHomotopy R).map g) :=
    isIso_dgClosedToHomotopy_of_isQuasiIsoClosed hA g hg hCP'.2 hM₀
  exact P.prop_of_iso (asIso ((dgClosedToHomotopy R).map g)) hCP'.1

/-- Subcategory form of localizing generation inside `K_p(A)`: every `Type u`-coproduct-closed
isomorphism-closed triangulated subcategory of `K_p(A)` containing `freeKProjectiveObj hA` is
all of `K_p(A)`. -/
theorem eq_top_of_localizing_kProjective
    (Q : ObjectProperty (KProjectiveCat hA))
    [Q.IsTriangulated] [Q.IsClosedUnderIsomorphisms]
    [∀ J : Type u, Q.IsClosedUnderColimitsOfShape (Discrete J)]
    (hFree : Q (freeKProjectiveObj hA)) :
    Q = ⊤ := by
  let P : ObjectProperty (DGHomotopyCat hA) :=
    fun X ↦ ∃ hX : IsKProjectiveDG hA X, Q ⟨X, hX⟩
  have : P.IsClosedUnderIsomorphisms :=
    ⟨fun {X Y} e ⟨hX, hQX⟩ ↦ ⟨(IsKProjectiveDG hA).prop_of_iso e hX,
      Q.prop_of_iso (ObjectProperty.isoMk _ e) hQX⟩⟩
  have : P.ContainsZero := ⟨0, Limits.isZero_zero _, ⟨(IsKProjectiveDG hA).prop_zero,
    Q.prop_of_isZero ⟨fun _ ↦ ⟨⟨⟨0⟩, fun _ ↦ ObjectProperty.hom_ext _
        ((Limits.isZero_zero _).eq_of_src _ _)⟩⟩,
      fun _ ↦ ⟨⟨⟨0⟩, fun _ ↦ ObjectProperty.hom_ext _
        ((Limits.isZero_zero _).eq_of_tgt _ _)⟩⟩⟩⟩⟩
  have : P.IsStableUnderShift ℤ := ⟨fun n ↦ ⟨fun X ⟨hX, hQX⟩ ↦
    ⟨(IsKProjectiveDG hA).le_shift n X hX, Q.prop_of_iso
      (ObjectProperty.isoMk _ (((IsKProjectiveDG hA).ι.commShiftIso n).app ⟨X, hX⟩))
      (Q.le_shift n ⟨X, hX⟩ hQX)⟩⟩⟩
  have : P.IsTriangulatedClosed₂ :=
    ObjectProperty.IsTriangulatedClosed₂.mk' fun T hT ⟨h₁, hQ₁⟩ ⟨h₃, hQ₃⟩ ↦ by
      have h₂ : IsKProjectiveDG hA T.obj₂ :=
        (IsKProjectiveDG hA).ext_of_isTriangulatedClosed₂ T hT h₁ h₃
      let e1 := ((IsKProjectiveDG hA).ι.commShiftIso (1 : ℤ)).app ⟨T.obj₁, h₁⟩
      let T' : Triangle (KProjectiveCat hA) :=
        Triangle.mk (X := ⟨T.obj₁, h₁⟩) (Y := ⟨T.obj₂, h₂⟩) (Z := ⟨T.obj₃, h₃⟩)
          (ObjectProperty.homMk T.mor₁) (ObjectProperty.homMk T.mor₂)
          (ObjectProperty.homMk (T.mor₃ ≫ e1.inv))
      have hT' : T' ∈ distTriang (KProjectiveCat hA) :=
        isomorphic_distinguished T hT ((IsKProjectiveDG hA).ι.mapTriangle.obj T')
          (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _)
            (by simp [T']) (by simp [T']) (by simp [T', e1]))
      exact ⟨h₂, Q.ext_of_isTriangulatedClosed₂ T' hT' hQ₁ hQ₃⟩
  have : P.IsTriangulated := ⟨⟩
  have : ∀ J : Type u, P.IsClosedUnderColimitsOfShape (Discrete J) := fun J ↦ ⟨by
    rintro X ⟨p⟩
    have hX := (IsKProjectiveDG hA).prop_of_isColimit p.isColimit fun j ↦ (p.prop_diag_obj j).1
    let c' : Cocone (ObjectProperty.lift (IsKProjectiveDG hA) p.diag
        (fun j ↦ (p.prop_diag_obj j).1)) :=
      { pt := ⟨X, hX⟩
        ι := { app := fun j ↦ ObjectProperty.homMk (p.ι.app j)
               naturality := fun _ _ f ↦ ObjectProperty.hom_ext _ (p.ι.naturality f) } }
    have hc' : IsColimit c' := isColimitOfReflects (IsKProjectiveDG hA).ι p.isColimit
    exact ⟨hX, Q.prop_of_isColimit hc' fun j ↦ (p.prop_diag_obj j).2⟩⟩
  have hle := isKProjectiveDG_le_of_localizing hA P ⟨isKProjectiveDG_freeHomotopyObj hA, hFree⟩
  ext X
  exact (iff_true _).mpr (hle X.obj X.property).2

end CellResolution
end Basic
end TauCeti.DGKProjective
