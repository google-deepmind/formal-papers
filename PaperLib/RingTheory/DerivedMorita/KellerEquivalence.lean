module

public import PaperLib.RingTheory.DerivedMorita.Beilinson
public import PaperLib.RingTheory.DerivedMorita.DerivedCompact
public import PaperLib.RingTheory.DerivedMorita.DGDerivedCompare
public import TauCeti.Algebra.Homology.Curved.Module.Right.ZeroCurvature
public import TauCeti.Algebra.Homology.DG.Bimodule.TensorProduct.Adjunction
public import TauCeti.Algebra.Homology.DG.Bimodule.TensorProduct.Lift
public import TauCeti.Algebra.Homology.DG.Bimodule.TensorProduct.Module
public import TauCeti.CategoryTheory.Triangulated.LocalizingClosure

/-!
# Keller's Derived Tensor Functor and Derived Equivalence Criterion

Given a differential graded `(Γ, B)`-bimodule `X`, tensoring on the right by `X` descends to a
triangulated `R₀`-linear coproduct-preserving functor
`tensorBimoduleHomotopyFunctor X : DGHomotopyCat hΓ ⥤ DGHomotopyCat hB`. When `B = Cᵐᵒᵖ` with the
trivial DG structure, composing with the K-projective inclusion and `toDerivedFunctor R₀ C` yields
`derivedTensorFunctor X : KProjectiveCat hΓ ⥤ DerivedCategory (ModuleCat.{u} C)`.

We prove **Keller's Equivalence Criterion** (`isEquivalence_derivedTensorFunctor`): if
`derivedTensorFunctor X` is shifted-Hom bijective on `(Γ, Γ)`, sends `Γ` to a perfect complex in
`D(Mod-C)`, and the thick closure of its image contains `C[0]`, then it is an equivalence.

## Main declarations
* `TauCeti.DGKeller.tensorBimoduleClosedFunctor`, `TauCeti.DGKeller.tensorBimoduleHomotopyFunctor`
* `TauCeti.DGKeller.freeTensorBimoduleIso`, `TauCeti.DGKeller.derivedTensorFunctor`
* `TauCeti.DGKeller.derivedTensorFunctorFreeIso`,
  `TauCeti.DGKeller.isEquivalence_derivedTensorFunctor`

## References

* Yanbo Li, Zeren Zheng, *Derivations and Hochschild cohomology of zigzag algebras*,
  arXiv:2303.00349 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
  CategoryTheory.Triangulated MulOpposite ZeroObject TauCeti.BalancedTensorProduct
open scoped DirectSum ModuleCat.Algebra

namespace TauCeti.DGKeller

universe u w

section TensorFunctor

attribute [local implicit_reducible] ForgetEnrichment dgClosedToHomotopy
  DGHomotopyCategory.of DGHomotopyCategory.underlying
attribute [local instance 100] BalancedTensorProduct.leftModule
  BalancedTensorProduct.rightModule BalancedTensorProduct.leftIsScalarTower
  BalancedTensorProduct.rightIsScalarTower

variable {R₀ : Type u} [CommRing R₀]
  {Γ : Type u} [Ring Γ] [Algebra R₀ Γ]
  {Γₙ : ℤ → Submodule R₀ Γ} [GradedAlgebra Γₙ] {dΓ : Γ →ₗ[R₀] Γ} {hΓ : IsDGAlgebra Γₙ dΓ}
  {B : Type u} [Ring B] [Algebra R₀ B]
  {Bₙ : ℤ → Submodule R₀ B} [GradedAlgebra Bₙ] {dB : B →ₗ[R₀] B} {hB : IsDGAlgebra Bₙ dB}

/-- Closed degree-zero category of right DG modules over a DG algebra `h`. -/
abbrev DGClosedCat {A : Type u} [Ring A] [Algebra R₀ A]
    {𝒜 : ℤ → Submodule R₀ A} [GradedAlgebra 𝒜] {dA : A →ₗ[R₀] A} (h : IsDGAlgebra 𝒜 dA) :
    Type (u + 1) :=
  ForgetEnrichment (CochainComplex (ModuleCat.{u} R₀) ℤ)
    (CurvedDGRightModuleCat.{u, u, u} h.isCurvedDGAlgebra_zero)

/-- Tensoring on the right by a DG `(Γ, B)`-bimodule `X` on closed degree-zero categories. -/
noncomputable def tensorBimoduleClosedFunctor
    (X : DGBimoduleCat.{u, u, u, u} hΓ hB) :
    DGClosedCat hΓ ⥤ DGClosedCat hB :=
  DGRightModuleCat.closedToDGFunctor (h := hΓ) ⋙
    DGRightModuleCat.tensorBimoduleFunctor.flip.obj X ⋙
    DGRightModuleCat.closedToCurvedFunctor (h := hB)

/-- Action of `tensorBimoduleClosedFunctor X` on pure tensors. -/
theorem closedHom_tensorBimoduleClosedFunctor_map_tmul
    (X : DGBimoduleCat.{u, u, u, u} hΓ hB)
    {M N : CurvedDGRightModuleCat.{u, u, u} hΓ.isCurvedDGAlgebra_zero}
    (f : ForgetEnrichment.of (CochainComplex (ModuleCat.{u} R₀) ℤ) M ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat.{u} R₀) ℤ) N)
    (m : M) (x : X) :
    CurvedDGRightModuleCat.closedHom ((tensorBimoduleClosedFunctor X).map f) (tmul R₀ Γ m x) =
      tmul R₀ Γ (CurvedDGRightModuleCat.closedHom f m) x := by
  have hmap : (tensorBimoduleClosedFunctor X).map f =
      DGRightModuleCat.closedToCurvedFunctor.map
        (DGRightModuleCat.tensorBimoduleMap
          (DGRightModuleCat.ofClosedHom (M := M.toDG) (N := N.toDG) f) (𝟙 X)) := by
    dsimp only [tensorBimoduleClosedFunctor, Functor.comp_map, Functor.flip_obj_map]
    rw [DGRightModuleCat.closedToDGFunctor_map, DGRightModuleCat.tensorBimoduleFunctor_map_app]
    rfl
  have h1 := LinearMap.congr_fun
    (congrArg CurvedDGRightModuleCat.closedHom hmap) (tmul R₀ Γ m x)
  have h2 := LinearMap.congr_fun
    (DGRightModuleCat.closedHom_closedToCurvedFunctor_map
      (DGRightModuleCat.tensorBimoduleMap
        (DGRightModuleCat.ofClosedHom (M := M.toDG) (N := N.toDG) f) (𝟙 X)))
    (tmul R₀ Γ m x)
  have h3 := DGRightModuleCat.tensorBimoduleMap_tmul
    (DGRightModuleCat.ofClosedHom (M := M.toDG) (N := N.toDG) f) (𝟙 X) m x
  exact (h1.trans h2).trans (h3.trans (by
    rw [DGBimoduleCat.id_apply, DGRightModuleCat.ofClosedHom_apply]))

instance (X : DGBimoduleCat.{u, u, u, u} hΓ hB) :
    (tensorBimoduleClosedFunctor X).Additive where
  map_add {M N} f g := by
    let M₀ := ForgetEnrichment.to _ M
    let N₀ := ForgetEnrichment.to _ N
    dsimp only [tensorBimoduleClosedFunctor, Functor.comp_map, Functor.flip_obj_map]
    rw [DGRightModuleCat.closedToDGFunctor_map, DGRightModuleCat.closedToDGFunctor_map,
      DGRightModuleCat.closedToDGFunctor_map,
      DGRightModuleCat.tensorBimoduleFunctor_map_app,
      DGRightModuleCat.tensorBimoduleFunctor_map_app,
      DGRightModuleCat.tensorBimoduleFunctor_map_app]
    have hadd : DGRightModuleCat.ofClosedHom (M := M₀.toDG) (N := N₀.toDG) (f + g) =
      DGRightModuleCat.ofClosedHom (M := M₀.toDG) (N := N₀.toDG) f +
        DGRightModuleCat.ofClosedHom (M := M₀.toDG) (N := N₀.toDG) g :=
      DGRightModuleCat.hom_ext fun x ↦ by
        rw [DGRightModuleCat.ofClosedHom_apply, DGRightModuleCat.add_apply,
          DGRightModuleCat.ofClosedHom_apply, DGRightModuleCat.ofClosedHom_apply,
          CurvedDGRightModuleCat.closedHom_add, LinearMap.add_apply]
    rw [hadd, DGRightModuleCat.tensorBimoduleMap_add_left]
    exact DGRightModuleCat.closedToCurvedFunctor.map_add

instance (X : DGBimoduleCat.{u, u, u, u} hΓ hB) :
    (tensorBimoduleClosedFunctor X).Linear R₀ where
  map_smul {M N} f r := by
    let M₀ := ForgetEnrichment.to _ M
    let N₀ := ForgetEnrichment.to _ N
    dsimp only [tensorBimoduleClosedFunctor, Functor.comp_map, Functor.flip_obj_map]
    rw [DGRightModuleCat.closedToDGFunctor_map, DGRightModuleCat.closedToDGFunctor_map,
      DGRightModuleCat.tensorBimoduleFunctor_map_app,
      DGRightModuleCat.tensorBimoduleFunctor_map_app]
    have hsmul : DGRightModuleCat.ofClosedHom (M := M₀.toDG) (N := N₀.toDG) (r • f) =
      r • DGRightModuleCat.ofClosedHom (M := M₀.toDG) (N := N₀.toDG) f :=
      DGRightModuleCat.hom_ext fun x ↦ by
        rw [DGRightModuleCat.ofClosedHom_apply, DGRightModuleCat.smul_apply,
          DGRightModuleCat.ofClosedHom_apply, CurvedDGRightModuleCat.closedHom_smul,
          LinearMap.smul_apply]
    rw [hsmul, DGRightModuleCat.tensorBimoduleMap_smul_left]
    exact DGRightModuleCat.closedToCurvedFunctor.map_smul _ _

/-- `tensorBimoduleClosedFunctor X` preserves `Type u`-indexed coproducts (via the
tensor–internal-Hom adjunction). -/
noncomputable instance (X : DGBimoduleCat.{u, u, u, u} hΓ hB) (J : Type u) :
    PreservesColimitsOfShape (Discrete J) (tensorBimoduleClosedFunctor X) := by
  have : (DGRightModuleCat.closedToDGFunctor (h := hΓ)).IsEquivalence := by
    rw [← DGRightModuleCat.closedToCurvedEquivalence_inverse]
    exact (DGRightModuleCat.closedToCurvedEquivalence (h := hΓ)).isEquivalence_inverse
  have : (DGRightModuleCat.tensorBimoduleFunctor.flip.obj X).IsLeftAdjoint :=
    (DGBimoduleCat.tensorInternalHomAdjunction (M := X)).isLeftAdjoint
  unfold tensorBimoduleClosedFunctor; infer_instance

/-- Shift commutation isomorphism `(M[n]) ⊗_Γ X ≅ (M ⊗_Γ X)[n]` with identity underlying map. -/
noncomputable def tensorBimoduleShiftIso (X : DGBimoduleCat.{u, u, u, u} hΓ hB) (n : ℤ)
    (M : CurvedDGRightModuleCat.{u, u, u} hΓ.isCurvedDGAlgebra_zero) :
    ForgetEnrichment.of (CochainComplex (ModuleCat.{u} R₀) ℤ)
        (DGRightModuleCat.tensorBimoduleObj (M.shift n).toDG X).toCurved ≅
      ForgetEnrichment.of (CochainComplex (ModuleCat.{u} R₀) ℤ)
        ((DGRightModuleCat.tensorBimoduleObj M.toDG X).toCurved.shift n) := by
  have : SetLike.GradedSMul (InternalGrading.ofDecomposition Γₙ).opposite.piece
      (InternalGrading.ofDecomposition M.grading).piece := by
    rw [InternalGrading.ofDecomposition_piece]; infer_instance
  have : SetLike.GradedSMul (InternalGrading.ofDecomposition Γₙ).opposite.piece
      (InternalGrading.ofDecomposition (M.shift n).grading).piece := by
    rw [InternalGrading.ofDecomposition_piece]; infer_instance
  have : SetLike.GradedSMul Γₙ (InternalGrading.ofDecomposition X.grading).piece := by
    rw [InternalGrading.ofDecomposition_piece]; infer_instance
  refine CurvedDGRightModuleCat.closedIsoOf (LinearEquiv.refl Bᵐᵒᵖ _) (fun p z ↦ ⟨?_, ?_⟩) ?_
  · intro hz
    rw [LinearEquiv.refl_apply, CurvedDGRightModuleCat.shift_grading]
    exact BalancedTensorProduct.map_mem_of_tmul (𝒜 := Γₙ)
      (InternalGrading.ofDecomposition (M.shift n).grading)
      (InternalGrading.ofDecomposition X.grading)
      (DGRightModuleCat.tensorBimoduleObj M.toDG X).grading LinearMap.id n
      (fun {q r m x} hm hx ↦ by
        rw [InternalGrading.ofDecomposition_piece, CurvedDGRightModuleCat.shift_grading] at hm
        rw [InternalGrading.ofDecomposition_piece] at hx
        simpa only [LinearMap.id_apply, add_assoc, add_comm n r] using
          DGRightModuleCat.tmul_mem_tensorBimoduleObj_grading (M := M.toDG) (N := X) hm hx)
      (by simpa only [InternalGrading.ofDecomposition_piece] using hz)
  · intro hz
    rw [LinearEquiv.refl_apply, CurvedDGRightModuleCat.shift_grading] at hz
    have h : LinearMap.id z ∈
        (DGRightModuleCat.tensorBimoduleObj (M.shift n).toDG X).grading (p + n + -n) :=
      BalancedTensorProduct.map_mem_of_tmul (𝒜 := Γₙ)
        (InternalGrading.ofDecomposition M.grading) (InternalGrading.ofDecomposition X.grading)
        (DGRightModuleCat.tensorBimoduleObj (M.shift n).toDG X).grading LinearMap.id (-n)
        (fun {q r m x} hm hx ↦ by
          rw [InternalGrading.ofDecomposition_piece] at hm hx
          have hm' : m ∈ (M.shift n).toDG.grading (q - n) := by
            change m ∈ (M.shift n).grading (q - n)
            rw [CurvedDGRightModuleCat.shift_grading, sub_add_cancel]; exact hm
          simpa only [LinearMap.id_apply, sub_eq_add_neg, add_assoc, add_comm (-n) r] using
            DGRightModuleCat.tmul_mem_tensorBimoduleObj_grading
              (M := (M.shift n).toDG) (N := X) hm' hx)
        (by simpa only [InternalGrading.ofDecomposition_piece] using hz)
    simpa only [add_neg_cancel_right, LinearMap.id_apply] using h
  · intro z
    induction z using BalancedTensorProduct.induction_on with
    | ha x y hx hy =>
      dsimp only [LinearEquiv.refl_apply] at hx hy ⊢
      rw [map_add, map_add, hx, hy]
    | ht m x =>
      induction m using DirectSum.Decomposition.inductionOn M.grading with
      | zero => simp
      | add m₁ m₂ h₁ h₂ =>
        dsimp only [LinearEquiv.refl_apply] at h₁ h₂ ⊢
        rw [BalancedTensorProduct.add_tmul R₀ Γ, map_add, map_add, h₁, h₂]
      | @homogeneous q m =>
        have hm : m.val ∈ (M.shift n).toDG.grading (q - n) := by
          change m.val ∈ (M.shift n).grading (q - n)
          rw [CurvedDGRightModuleCat.shift_grading, sub_add_cancel]
          exact m.property
        change ((DGRightModuleCat.tensorBimoduleObj M.toDG X).toCurved.shift n).differential
            (tmul R₀ Γ m.val x) =
          (DGRightModuleCat.tensorBimoduleObj (M.shift n).toDG X).differential (tmul R₀ Γ m.val x)
        rw [CurvedDGRightModuleCat.shift_differential_apply,
          DGRightModuleCat.tensorBimoduleObj_differential_tmul (M := M.toDG) m.property x,
          DGRightModuleCat.tensorBimoduleObj_differential_tmul (M := (M.shift n).toDG) hm x,
          smul_add, smul_smul]
        congr 1
        · change n.negOnePow • tmul R₀ Γ (M.differential m.val) x =
            tmul R₀ Γ ((M.shift n).differential m.val) x
          rw [CurvedDGRightModuleCat.shift_differential_apply]
          rcases Int.units_eq_one_or n.negOnePow with h | h
          · rw [h, one_smul, one_smul]
          · rw [h, Units.smul_def, Units.smul_def, Units.val_neg, Units.val_one,
              neg_smul, one_smul, neg_smul, one_smul, ← neg_one_smul R₀,
              ← neg_one_smul R₀ (M.differential m.val), BalancedTensorProduct.smul_tmul R₀ Γ]
        · congr 1
          rw [← Int.negOnePow_add, (by omega : n + q = (q - n) + 2 * n), Int.negOnePow_add,
            Int.negOnePow_even (2 * n) ⟨n, two_mul n⟩, mul_one]

/-- The underlying map of `tensorBimoduleShiftIso X n M` is the identity. -/
@[simp]
theorem closedHom_tensorBimoduleShiftIso_hom (X : DGBimoduleCat.{u, u, u, u} hΓ hB) (n : ℤ)
    (M : CurvedDGRightModuleCat.{u, u, u} hΓ.isCurvedDGAlgebra_zero) :
    CurvedDGRightModuleCat.closedHom (tensorBimoduleShiftIso X n M).hom = LinearMap.id := by
  simp only [tensorBimoduleShiftIso, CurvedDGRightModuleCat.closedHom_closedIsoOf_hom,
    LinearEquiv.refl_toLinearMap]

/-- Natural shift commutation isomorphism for `tensorBimoduleClosedFunctor X`. -/
noncomputable def tensorBimoduleClosedCommShiftIso (X : DGBimoduleCat.{u, u, u, u} hΓ hB) (n : ℤ) :
    shiftFunctor (DGClosedCat hΓ) n ⋙ tensorBimoduleClosedFunctor X ≅
      tensorBimoduleClosedFunctor X ⋙ shiftFunctor (DGClosedCat hB) n :=
  NatIso.ofComponents (fun M ↦ tensorBimoduleShiftIso X n (ForgetEnrichment.to _ M))
      fun {M N} f ↦ by
    apply CurvedDGRightModuleCat.closedHom_ext
    intro z
    rw [CurvedDGRightModuleCat.closedHom_comp, CurvedDGRightModuleCat.closedHom_comp]
    simp only [LinearMap.comp_apply, Functor.comp_map]
    let M₀ := ForgetEnrichment.to _ M
    let N₀ := ForgetEnrichment.to _ N
    let u := CurvedDGRightModuleCat.closedHom
      ((tensorBimoduleClosedFunctor X).map ((shiftFunctor (DGClosedCat hΓ) n).map f)) z
    have h1 : CurvedDGRightModuleCat.closedHom (tensorBimoduleShiftIso X n N₀).hom u = u :=
      LinearMap.congr_fun (closedHom_tensorBimoduleShiftIso_hom X n N₀) u
    have h2 : CurvedDGRightModuleCat.closedHom (tensorBimoduleShiftIso X n M₀).hom z = z :=
      LinearMap.congr_fun (closedHom_tensorBimoduleShiftIso_hom X n M₀) z
    refine (h1.trans ?_).trans
      (congrArg (CurvedDGRightModuleCat.closedHom
        ((shiftFunctor (DGClosedCat hB) n).map ((tensorBimoduleClosedFunctor X).map f))) h2).symm
    let L : DGRightModuleCat.tensorBimoduleObj (M₀.shift n).toDG X →ₗ[Bᵐᵒᵖ]
        ((DGRightModuleCat.tensorBimoduleObj N₀.toDG X).toCurved.shift n) :=
      CurvedDGRightModuleCat.closedHom
        ((tensorBimoduleClosedFunctor X).map ((shiftFunctor (DGClosedCat hΓ) n).map f))
    let R : DGRightModuleCat.tensorBimoduleObj (M₀.shift n).toDG X →ₗ[Bᵐᵒᵖ]
        ((DGRightModuleCat.tensorBimoduleObj N₀.toDG X).toCurved.shift n) :=
      CurvedDGRightModuleCat.closedHom
        ((shiftFunctor (DGClosedCat hB) n).map ((tensorBimoduleClosedFunctor X).map f))
    have hLR (w : DGRightModuleCat.tensorBimoduleObj (M₀.shift n).toDG X) : L w = R w := by
      induction w using BalancedTensorProduct.induction_on with
      | ht m x =>
        have htmul := closedHom_tensorBimoduleClosedFunctor_map_tmul X
          ((shiftFunctor (DGClosedCat hΓ) n).map f) m x
        have hL := LinearMap.congr_fun
          (CurvedDGRightModuleCat.closedHom_closedShiftFunctor_map n f) m
        have hR := LinearMap.congr_fun
          (CurvedDGRightModuleCat.closedHom_closedShiftFunctor_map n
            ((tensorBimoduleClosedFunctor X).map f)) (tmul R₀ Γ m x)
        exact (htmul.trans (congrArg (fun v ↦ tmul R₀ Γ v x) hL)).trans
          ((closedHom_tensorBimoduleClosedFunctor_map_tmul X f m x).symm.trans hR.symm)
      | ha z₁ z₂ h₁ h₂ => rw [L.map_add, R.map_add, h₁, h₂]
    exact hLR z

/-- `tensorBimoduleClosedFunctor X` commutes coherently with integer shifts. -/
noncomputable instance (X : DGBimoduleCat.{u, u, u, u} hΓ hB) :
    (tensorBimoduleClosedFunctor X).CommShift ℤ where
  commShiftIso := tensorBimoduleClosedCommShiftIso X
  commShiftIso_zero := by
    apply Iso.ext; apply NatTrans.ext; funext M
    rw [Functor.CommShift.isoZero_hom_app]
    let M₀ := ForgetEnrichment.to _ M
    let MX := (DGRightModuleCat.tensorBimoduleObj M₀.toDG X).toCurved
    have h0 : (shiftFunctorZero (DGClosedCat hΓ) ℤ).hom.app M =
        (CurvedDGRightModuleCat.closedShiftZeroIso M₀).hom :=
      CurvedDGRightModuleCat.closedShiftFunctorZeroIso_hom_app M
    have h0' : (shiftFunctorZero (DGClosedCat hB) ℤ).inv.app
          ((tensorBimoduleClosedFunctor X).obj M) =
        (CurvedDGRightModuleCat.closedShiftZeroIso MX).inv :=
      CurvedDGRightModuleCat.closedShiftFunctorZeroIso_inv_app _
    rw [h0, h0']
    apply CurvedDGRightModuleCat.closedHom_ext; intro z
    let f0 := (tensorBimoduleClosedFunctor X).map (CurvedDGRightModuleCat.closedShiftZeroIso M₀).hom
    have hL : CurvedDGRightModuleCat.closedHom
        ((tensorBimoduleClosedCommShiftIso X 0).hom.app M) z = z :=
      LinearMap.congr_fun (closedHom_tensorBimoduleShiftIso_hom X 0 M₀) z
    have hR1 : CurvedDGRightModuleCat.closedHom
          (f0 ≫ (CurvedDGRightModuleCat.closedShiftZeroIso MX).inv) z =
        CurvedDGRightModuleCat.closedHom f0 z :=
      (LinearMap.congr_fun
        (CurvedDGRightModuleCat.closedHom_comp f0
          (CurvedDGRightModuleCat.closedShiftZeroIso MX).inv) z).trans
        (LinearMap.congr_fun (CurvedDGRightModuleCat.closedHom_closedShiftZeroIso_inv MX) _)
    let F0 : DGRightModuleCat.tensorBimoduleObj (M₀.shift 0).toDG X →ₗ[Bᵐᵒᵖ]
        DGRightModuleCat.tensorBimoduleObj M₀.toDG X := CurvedDGRightModuleCat.closedHom f0
    have hF0 (w : DGRightModuleCat.tensorBimoduleObj (M₀.shift 0).toDG X) : F0 w = w := by
      induction w using BalancedTensorProduct.induction_on with
      | ht m x =>
        exact (closedHom_tensorBimoduleClosedFunctor_map_tmul X _ m x).trans
          (congrArg (fun v ↦ tmul R₀ Γ v x)
            (LinearMap.congr_fun (CurvedDGRightModuleCat.closedHom_closedShiftZeroIso_hom M₀) m))
      | ha z₁ z₂ h₁ h₂ => rw [F0.map_add, h₁, h₂]
    exact (hL.trans (hF0 z).symm).trans hR1.symm
  commShiftIso_add a b := by
    apply Iso.ext; apply NatTrans.ext; funext M
    rw [Functor.CommShift.isoAdd_hom_app]
    let M₀ := ForgetEnrichment.to _ M
    let MX := (DGRightModuleCat.tensorBimoduleObj M₀.toDG X).toCurved
    have ha : (shiftFunctorAdd (DGClosedCat hΓ) a b).hom.app M =
        (CurvedDGRightModuleCat.closedShiftAddIso M₀ a b).hom :=
      CurvedDGRightModuleCat.closedShiftFunctorAddIso_hom_app a b M
    have ha' : (shiftFunctorAdd (DGClosedCat hB) a b).inv.app
          ((tensorBimoduleClosedFunctor X).obj M) =
        (CurvedDGRightModuleCat.closedShiftAddIso MX a b).inv :=
      CurvedDGRightModuleCat.closedShiftFunctorAddIso_inv_app a b _
    rw [ha, ha']
    apply CurvedDGRightModuleCat.closedHom_ext; intro z
    let f := (tensorBimoduleClosedFunctor X).map
      (CurvedDGRightModuleCat.closedShiftAddIso M₀ a b).hom
    let g1 := (tensorBimoduleClosedCommShiftIso X b).hom.app (M⟦a⟧)
    let g2 := ((tensorBimoduleClosedCommShiftIso X a).hom.app M)⟦b⟧'
    let g3 := (CurvedDGRightModuleCat.closedShiftAddIso MX a b).inv
    have hL : CurvedDGRightModuleCat.closedHom
        ((tensorBimoduleClosedCommShiftIso X (a + b)).hom.app M) z = z :=
      LinearMap.congr_fun (closedHom_tensorBimoduleShiftIso_hom X (a + b) M₀) z
    have hshift (v : DGRightModuleCat.tensorBimoduleObj (M₀.shift a).toDG X) :
        CurvedDGRightModuleCat.closedHom g2 v = v :=
      (LinearMap.congr_fun
        (CurvedDGRightModuleCat.closedHom_closedShiftFunctor_map b
          (tensorBimoduleShiftIso X a M₀).hom) v).trans
        (LinearMap.congr_fun (closedHom_tensorBimoduleShiftIso_hom X a M₀) v)
    have hR1 : CurvedDGRightModuleCat.closedHom (f ≫ g1 ≫ g2 ≫ g3) z =
        CurvedDGRightModuleCat.closedHom f z :=
      (((((LinearMap.congr_fun (CurvedDGRightModuleCat.closedHom_comp f (g1 ≫ g2 ≫ g3)) z).trans
        (LinearMap.congr_fun (CurvedDGRightModuleCat.closedHom_comp g1 (g2 ≫ g3)) _)).trans
        (LinearMap.congr_fun (CurvedDGRightModuleCat.closedHom_comp g2 g3) _)).trans
        (LinearMap.congr_fun (CurvedDGRightModuleCat.closedHom_closedShiftAddIso_inv MX a b)
          _)).trans
        (hshift _)).trans
        (LinearMap.congr_fun (closedHom_tensorBimoduleShiftIso_hom X b (M₀.shift a)) _)
    let Fab : DGRightModuleCat.tensorBimoduleObj (M₀.shift (a + b)).toDG X →ₗ[Bᵐᵒᵖ]
        DGRightModuleCat.tensorBimoduleObj ((M₀.shift a).shift b).toDG X :=
      CurvedDGRightModuleCat.closedHom f
    have hFab (w : DGRightModuleCat.tensorBimoduleObj (M₀.shift (a + b)).toDG X) : Fab w = w := by
      induction w using BalancedTensorProduct.induction_on with
      | ht m x =>
        exact (closedHom_tensorBimoduleClosedFunctor_map_tmul X _ m x).trans
          (congrArg (fun v ↦ tmul R₀ Γ v x)
            (LinearMap.congr_fun (CurvedDGRightModuleCat.closedHom_closedShiftAddIso_hom M₀ a b) m))
      | ha z₁ z₂ h₁ h₂ => rw [Fab.map_add, h₁, h₂]
    exact (hL.trans (hFab z).symm).trans hR1.symm

/-- `tensorBimoduleClosedFunctor X` preserves homotopy classes of closed morphisms. -/
theorem tensorBimoduleClosed_homotopy_invariant (X : DGBimoduleCat.{u, u, u, u} hΓ hB)
    ⦃M N : DGClosedCat hΓ⦄ (f g : M ⟶ N)
    (hfg : (dgClosedToHomotopy R₀).map f = (dgClosedToHomotopy R₀).map g) :
    (dgClosedToHomotopy R₀).map ((tensorBimoduleClosedFunctor X).map f) =
      (dgClosedToHomotopy R₀).map ((tensorBimoduleClosedFunctor X).map g) := by
  let M₀ := ForgetEnrichment.to _ M
  let N₀ := ForgetEnrichment.to _ N
  let f' : ForgetEnrichment.of (CochainComplex (ModuleCat.{u} R₀) ℤ) M₀ ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat.{u} R₀) ℤ) N₀ := f
  let g' : ForgetEnrichment.of (CochainComplex (ModuleCat.{u} R₀) ℤ) M₀ ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat.{u} R₀) ℤ) N₀ := g
  obtain ⟨k, hk⟩ := (CurvedDGRightModuleCat.quotient_map_eq_iff_exists_homotopy f' g').mp hfg
  let φ : M₀ →ₗ[R₀] X →ₗ[R₀] (DGRightModuleCat.tensorBimoduleObj N₀.toDG X) :=
    (BalancedTensorProduct.mk R₀ Γ).comp (k.val.restrictScalars R₀)
  have hφ : ∀ (γ : Γ) (m : M₀) (x : X), φ (op γ • m) x = φ m (γ • x) := fun γ m x ↦ by
    dsimp only [φ, LinearMap.comp_apply, LinearMap.restrictScalars_apply]
    rw [BalancedTensorProduct.mk_apply, BalancedTensorProduct.mk_apply, map_smul,
      BalancedTensorProduct.balance]
  let L := BalancedTensorProduct.lift φ hφ
  let Kmap : (DGRightModuleCat.tensorBimoduleObj M₀.toDG X) →ₗ[Bᵐᵒᵖ]
      (DGRightModuleCat.tensorBimoduleObj N₀.toDG X) :=
    { toFun := L
      map_add' := map_add L
      map_smul' := fun b z ↦ by
        dsimp only [RingHom.id_apply]
        exact BalancedTensorProduct.lift_smul_right Bᵐᵒᵖ φ hφ
          (fun b m x ↦ by
            dsimp only [φ, LinearMap.comp_apply, LinearMap.restrictScalars_apply]
            rw [BalancedTensorProduct.mk_apply, BalancedTensorProduct.mk_apply]
            exact (BalancedTensorProduct.smul_tmul_right Bᵐᵒᵖ b (k.val m) x).symm) b z }
  have hKmem : Kmap ∈ dgRightModuleCochains (R := R₀) (A := B)
      (ℳ := (DGRightModuleCat.tensorBimoduleObj M₀.toDG X).grading)
      (ℳN := (DGRightModuleCat.tensorBimoduleObj N₀.toDG X).grading) (-1) := by
    have : SetLike.GradedSMul (InternalGrading.ofDecomposition Γₙ).opposite.piece
        (InternalGrading.ofDecomposition M₀.grading).piece := by
      rw [InternalGrading.ofDecomposition_piece]; infer_instance
    have : SetLike.GradedSMul Γₙ (InternalGrading.ofDecomposition X.grading).piece := by
      rw [InternalGrading.ofDecomposition_piece]; infer_instance
    rw [dgRightModuleCochains.mem_iff, LinearMap.isHomogeneous_def]
    intro p z hz
    exact BalancedTensorProduct.map_mem_of_tmul (𝒜 := Γₙ)
      (InternalGrading.ofDecomposition M₀.grading)
      (InternalGrading.ofDecomposition X.grading)
      (DGRightModuleCat.tensorBimoduleObj N₀.toDG X).grading
      L (-1) (fun {q r m x} hm hx ↦ by
        rw [InternalGrading.ofDecomposition_piece] at hm hx
        rw [BalancedTensorProduct.lift_tmul]
        dsimp only [φ, LinearMap.comp_apply, LinearMap.restrictScalars_apply]
        rw [BalancedTensorProduct.mk_apply]
        have hkm : k.val m ∈ N₀.toDG.grading (q + (-1)) := dgRightModuleCochains.map_mem k hm
        have hmem := DGRightModuleCat.tmul_mem_tensorBimoduleObj_grading
          (M := N₀.toDG) (N := X) hkm hx
        simpa only [add_assoc, add_comm (-1 : ℤ) r] using hmem)
      (by simpa only [InternalGrading.ofDecomposition_piece] using hz)
  let MX := DGRightModuleCat.tensorBimoduleObj M₀.toDG X
  let NX := DGRightModuleCat.tensorBimoduleObj N₀.toDG X
  let fX : MX →ₗ[Bᵐᵒᵖ] NX :=
    CurvedDGRightModuleCat.closedHom ((tensorBimoduleClosedFunctor X).map f')
  let gX : MX →ₗ[Bᵐᵒᵖ] NX :=
    CurvedDGRightModuleCat.closedHom ((tensorBimoduleClosedFunctor X).map g')
  have hpt (z : MX) : fX z - gX z = NX.differential (Kmap z) + Kmap (MX.differential z) := by
    induction z using BalancedTensorProduct.induction_on with
    | ha z₁ z₂ h₁ h₂ =>
      rw [fX.map_add, gX.map_add, add_sub_add_comm, h₁, h₂, Kmap.map_add, NX.differential.map_add,
        MX.differential.map_add, Kmap.map_add]
      abel
    | ht m x =>
      induction m using DirectSum.Decomposition.inductionOn M₀.grading with
      | zero =>
        rw [BalancedTensorProduct.zero_tmul R₀ Γ, fX.map_zero, gX.map_zero, Kmap.map_zero,
          MX.differential.map_zero, NX.differential.map_zero, Kmap.map_zero, sub_self, add_zero]
      | add m₁ m₂ h₁ h₂ =>
        rw [BalancedTensorProduct.add_tmul R₀ Γ, fX.map_add, gX.map_add, add_sub_add_comm, h₁, h₂,
          Kmap.map_add, NX.differential.map_add, MX.differential.map_add, Kmap.map_add]; abel
      | @homogeneous p m =>
        let m₀ := m.val
        have hfX : fX (tmul R₀ Γ m₀ x) = tmul R₀ Γ (CurvedDGRightModuleCat.closedHom f' m₀) x :=
          closedHom_tensorBimoduleClosedFunctor_map_tmul X f' m₀ x
        have hgX : gX (tmul R₀ Γ m₀ x) = tmul R₀ Γ (CurvedDGRightModuleCat.closedHom g' m₀) x :=
          closedHom_tensorBimoduleClosedFunctor_map_tmul X g' m₀ x
        have hK_tmul (u : M₀) (y : X) : Kmap (tmul R₀ Γ u y) = tmul R₀ Γ (k.val u) y := by
          change L (tmul R₀ Γ u y) = tmul R₀ Γ (k.val u) y
          rw [BalancedTensorProduct.lift_tmul]
          dsimp only [φ, LinearMap.comp_apply, LinearMap.restrictScalars_apply]
          rw [BalancedTensorProduct.mk_apply]
        have hK_zsmul (s : ℤˣ) (w) : Kmap (s • w) = s • Kmap w := by
          rw [Units.smul_def, Units.smul_def, map_zsmul]
        have hkm : k.val m₀ ∈ N₀.toDG.grading (p + (-1)) :=
          dgRightModuleCochains.map_mem k m.property
        rw [hfX, hgX, hK_tmul,
          DGRightModuleCat.tensorBimoduleObj_differential_tmul (M := N₀.toDG) hkm x,
          DGRightModuleCat.tensorBimoduleObj_differential_tmul (M := M₀.toDG) m.property x,
          Kmap.map_add, hK_zsmul, hK_tmul, hK_tmul]
        have hsign : (p + (-1)).negOnePow • tmul R₀ Γ (k.val m₀) (X.differential x) +
            p.negOnePow • tmul R₀ Γ (k.val m₀) (X.differential x) = 0 := by
          rw [Int.negOnePow_add, Int.negOnePow_neg, Int.negOnePow_one, Units.smul_def,
            Units.val_mul]; simp [Units.smul_def]
        calc
          tmul R₀ Γ (CurvedDGRightModuleCat.closedHom f' m₀) x -
              tmul R₀ Γ (CurvedDGRightModuleCat.closedHom g' m₀) x
            = tmul R₀ Γ (CurvedDGRightModuleCat.closedHom f' m₀ -
                CurvedDGRightModuleCat.closedHom g' m₀) x := by
              rw [sub_eq_add_neg, sub_eq_add_neg, BalancedTensorProduct.add_tmul R₀ Γ,
                ← neg_one_smul R₀ (tmul R₀ Γ (CurvedDGRightModuleCat.closedHom g' m₀) x),
                ← neg_one_smul R₀ (CurvedDGRightModuleCat.closedHom g' m₀),
                BalancedTensorProduct.smul_tmul R₀ Γ]
          _ = tmul R₀ Γ (N₀.differential (k.val m₀) + k.val (M₀.differential m₀)) x := by rw [hk]
          _ = tmul R₀ Γ (N₀.differential (k.val m₀)) x +
              tmul R₀ Γ (k.val (M₀.differential m₀)) x :=
                BalancedTensorProduct.add_tmul R₀ Γ _ _ _
          _ = (tmul R₀ Γ (N₀.differential (k.val m₀)) x +
                tmul R₀ Γ (k.val (M₀.differential m₀)) x) +
              ((p + (-1)).negOnePow • tmul R₀ Γ (k.val m₀) (X.differential x) +
                p.negOnePow • tmul R₀ Γ (k.val m₀) (X.differential x)) := by rw [hsign, add_zero]
          _ = (tmul R₀ Γ (N₀.differential (k.val m₀)) x +
                (p + (-1)).negOnePow • tmul R₀ Γ (k.val m₀) (X.differential x)) +
              (tmul R₀ Γ (k.val (M₀.differential m₀)) x +
                p.negOnePow • tmul R₀ Γ (k.val m₀) (X.differential x)) := by abel
  exact (CurvedDGRightModuleCat.quotient_map_eq_iff_exists_homotopy
      ((tensorBimoduleClosedFunctor X).map f') ((tensorBimoduleClosedFunctor X).map g')).mpr
    ⟨⟨Kmap, hKmem⟩, hpt⟩

/-- Homotopy-category balanced tensor functor `- ⊗_Γ X : K(Γ) ⥤ K(B)`. -/
noncomputable def tensorBimoduleHomotopyFunctor (X : DGBimoduleCat.{u, u, u, u} hΓ hB) :
    DGKProjective.DGHomotopyCat hΓ ⥤ DGKProjective.DGHomotopyCat hB :=
  DGHomotopyCategory.lift R₀ (tensorBimoduleClosedFunctor X ⋙ dgClosedToHomotopy R₀)
    (tensorBimoduleClosed_homotopy_invariant X)

/-- Natural isomorphism identifying `dgClosedToHomotopy ⋙ tensorBimoduleHomotopyFunctor X` with
`tensorBimoduleClosedFunctor X ⋙ dgClosedToHomotopy`. -/
noncomputable def dgClosedCompTensorHomotopyIso (X : DGBimoduleCat.{u, u, u, u} hΓ hB) :
    dgClosedToHomotopy R₀ ⋙ tensorBimoduleHomotopyFunctor X ≅
      tensorBimoduleClosedFunctor X ⋙ dgClosedToHomotopy R₀ :=
  DGHomotopyCategory.dgClosedToHomotopyCompLiftIso R₀
    (tensorBimoduleClosedFunctor X ⋙ dgClosedToHomotopy R₀)
    (tensorBimoduleClosed_homotopy_invariant X)

instance (X : DGBimoduleCat.{u, u, u, u} hΓ hB) :
    (tensorBimoduleHomotopyFunctor X).Additive :=
  DGDerivedCompare.additiveLift _ _

instance (X : DGBimoduleCat.{u, u, u, u} hΓ hB) :
    (tensorBimoduleHomotopyFunctor X).Linear R₀ :=
  DGDerivedCompare.linearLift _ _

noncomputable instance (X : DGBimoduleCat.{u, u, u, u} hΓ hB) :
    (tensorBimoduleHomotopyFunctor X).CommShift ℤ :=
  DGDerivedCompare.commShiftLift _ _

noncomputable instance (X : DGBimoduleCat.{u, u, u, u} hΓ hB) (J : Type u) :
    PreservesColimitsOfShape (Discrete J) (tensorBimoduleHomotopyFunctor X) :=
  DGDerivedCompare.preservesColimitsOfShapeLift _ _ J

/-- Helper bundling `tensorBimoduleConeIso` with its pure-tensor evaluation law. -/
noncomputable def tensorBimoduleConeIsoAux (X : DGBimoduleCat.{u, u, u, u} hΓ hB)
    {M N : CurvedDGRightModuleCat.{u, u, u} hΓ.isCurvedDGAlgebra_zero}
    (f : ForgetEnrichment.of (CochainComplex (ModuleCat.{u} R₀) ℤ) M ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat.{u} R₀) ℤ) N) :
    { e : (tensorBimoduleClosedFunctor X).obj
          (ForgetEnrichment.of (CochainComplex (ModuleCat.{u} R₀) ℤ)
            (CurvedDGRightModuleCat.cone f)) ≅
        ForgetEnrichment.of (CochainComplex (ModuleCat.{u} R₀) ℤ)
          (CurvedDGRightModuleCat.cone ((tensorBimoduleClosedFunctor X).map f)) //
      ∀ (z : M × N) (x : X),
        CurvedDGRightModuleCat.closedHom e.hom (tmul R₀ Γ z x) =
          (tmul R₀ Γ z.1 x, tmul R₀ Γ z.2 x) } := by
  let MX := DGRightModuleCat.tensorBimoduleObj M.toDG X
  let NX := DGRightModuleCat.tensorBimoduleObj N.toDG X
  let CX := DGRightModuleCat.tensorBimoduleObj (CurvedDGRightModuleCat.cone f).toDG X
  let C' := CurvedDGRightModuleCat.cone ((tensorBimoduleClosedFunctor X).map f)
  let φ : (CurvedDGRightModuleCat.cone f) →ₗ[R₀] X →ₗ[R₀] (MX × NX) :=
    LinearMap.mk₂ R₀ (fun (z : M × N) (x : X) ↦ ((tmul R₀ Γ z.1 x, tmul R₀ Γ z.2 x) : MX × NX))
      (fun a b x ↦ Prod.ext (BalancedTensorProduct.add_tmul R₀ Γ a.1 b.1 x)
        (BalancedTensorProduct.add_tmul R₀ Γ a.2 b.2 x))
      (fun r z x ↦ Prod.ext (BalancedTensorProduct.smul_tmul R₀ Γ r z.1 x)
        (BalancedTensorProduct.smul_tmul R₀ Γ r z.2 x))
      (fun z a b ↦ Prod.ext (BalancedTensorProduct.tmul_add R₀ Γ z.1 a b)
        (BalancedTensorProduct.tmul_add R₀ Γ z.2 a b))
      (fun r z x ↦ Prod.ext (BalancedTensorProduct.tmul_smul R₀ Γ r z.1 x)
        (BalancedTensorProduct.tmul_smul R₀ Γ r z.2 x))
  have hφ : ∀ (γ : Γ) (z : M × N) (x : X), φ (op γ • z) x = φ z (γ • x) := fun γ z x ↦
    Prod.ext (BalancedTensorProduct.balance R₀ Γ γ z.1 x)
      (BalancedTensorProduct.balance R₀ Γ γ z.2 x)
  let fwdL := BalancedTensorProduct.lift φ hφ
  let ψ₁ : M →ₗ[R₀] X →ₗ[R₀] CX :=
    LinearMap.mk₂ R₀ (fun m x ↦ tmul R₀ Γ ((m, (0 : N)) : M × N) x)
      (fun a b x ↦ by
        rw [← BalancedTensorProduct.add_tmul R₀ Γ]; congr 1; exact Prod.ext rfl (add_zero 0).symm)
      (fun r m x ↦ by
        rw [← BalancedTensorProduct.smul_tmul R₀ Γ]; congr 1; exact Prod.ext rfl (smul_zero r).symm)
      (fun m a b ↦ BalancedTensorProduct.tmul_add R₀ Γ _ a b)
      (fun r m x ↦ BalancedTensorProduct.tmul_smul R₀ Γ r _ x)
  have hψ₁ : ∀ (γ : Γ) (m : M) (x : X), ψ₁ (op γ • m) x = ψ₁ m (γ • x) := fun γ m x ↦ by
    change tmul R₀ Γ ((op γ • m, (0 : N)) : M × N) x = tmul R₀ Γ ((m, 0) : M × N) (γ • x)
    rw [← BalancedTensorProduct.balance R₀ Γ γ ((m, 0) : M × N) x]
    congr 1; exact Prod.ext rfl (smul_zero (op γ)).symm
  let ψ₂ : N →ₗ[R₀] X →ₗ[R₀] CX :=
    LinearMap.mk₂ R₀ (fun n x ↦ tmul R₀ Γ (((0 : M), n) : M × N) x)
      (fun a b x ↦ by
        rw [← BalancedTensorProduct.add_tmul R₀ Γ]; congr 1; exact Prod.ext (add_zero 0).symm rfl)
      (fun r n x ↦ by
        rw [← BalancedTensorProduct.smul_tmul R₀ Γ]; congr 1; exact Prod.ext (smul_zero r).symm rfl)
      (fun n a b ↦ BalancedTensorProduct.tmul_add R₀ Γ _ a b)
      (fun r n x ↦ BalancedTensorProduct.tmul_smul R₀ Γ r _ x)
  have hψ₂ : ∀ (γ : Γ) (n : N) (x : X), ψ₂ (op γ • n) x = ψ₂ n (γ • x) := fun γ n x ↦ by
    change tmul R₀ Γ (((0 : M), op γ • n) : M × N) x = tmul R₀ Γ ((0, n) : M × N) (γ • x)
    rw [← BalancedTensorProduct.balance R₀ Γ γ ((0, n) : M × N) x]
    congr 1; exact Prod.ext (smul_zero (op γ)).symm rfl
  let inv₁ := BalancedTensorProduct.lift ψ₁ hψ₁
  let inv₂ := BalancedTensorProduct.lift ψ₂ hψ₂
  let eLinProd : CX ≃ₗ[Bᵐᵒᵖ] (MX × NX) :=
    { toFun := fwdL
      invFun := fun u ↦ inv₁ u.1 + inv₂ u.2
      left_inv := fun w ↦ by
        induction w using BalancedTensorProduct.induction_on with
        | ht z x =>
          have hfwd : fwdL (tmul R₀ Γ z x) = (tmul R₀ Γ z.1 x, tmul R₀ Γ z.2 x) :=
            BalancedTensorProduct.lift_tmul φ hφ z x
          dsimp only; rw [hfwd]
          have h1 : inv₁ (tmul R₀ Γ z.1 x) = tmul R₀ Γ ((z.1, (0 : N)) : M × N) x :=
            BalancedTensorProduct.lift_tmul ψ₁ hψ₁ z.1 x
          have h2 : inv₂ (tmul R₀ Γ z.2 x) = tmul R₀ Γ (((0 : M), z.2) : M × N) x :=
            BalancedTensorProduct.lift_tmul ψ₂ hψ₂ z.2 x
          rw [h1, h2, ← BalancedTensorProduct.add_tmul R₀ Γ]
          congr 1; exact Prod.ext (add_zero z.1) (zero_add z.2)
        | ha w₁ w₂ h₁ h₂ =>
          dsimp only at h₁ h₂ ⊢; rw [fwdL.map_add]
          change inv₁ ((fwdL w₁).1 + (fwdL w₂).1) + inv₂ ((fwdL w₁).2 + (fwdL w₂).2) = w₁ + w₂
          rw [inv₁.map_add, inv₂.map_add, add_add_add_comm, h₁, h₂]
      right_inv := fun ⟨u₁, u₂⟩ ↦ by
        change fwdL (inv₁ u₁ + inv₂ u₂) = (u₁, u₂); rw [fwdL.map_add]
        have h1 : fwdL (inv₁ u₁) = (u₁, (0 : NX)) := by
          induction u₁ using BalancedTensorProduct.induction_on with
          | ht m x =>
            have hi : inv₁ (tmul R₀ Γ m x) = tmul R₀ Γ ((m, (0 : N)) : M × N) x :=
              BalancedTensorProduct.lift_tmul ψ₁ hψ₁ m x
            have hf : fwdL (tmul R₀ Γ ((m, (0 : N)) : M × N) x) =
                ((tmul R₀ Γ m x, tmul R₀ Γ (0 : N) x) : MX × NX) :=
              BalancedTensorProduct.lift_tmul φ hφ (m, 0) x
            rw [hi, hf, BalancedTensorProduct.zero_tmul R₀ Γ]
          | ha a b ha hb => rw [inv₁.map_add, fwdL.map_add, ha, hb]; exact Prod.ext rfl (add_zero 0)
        have h2 : fwdL (inv₂ u₂) = ((0 : MX), u₂) := by
          induction u₂ using BalancedTensorProduct.induction_on with
          | ht n x =>
            have hi : inv₂ (tmul R₀ Γ n x) = tmul R₀ Γ (((0 : M), n) : M × N) x :=
              BalancedTensorProduct.lift_tmul ψ₂ hψ₂ n x
            have hf : fwdL (tmul R₀ Γ (((0 : M), n) : M × N) x) =
                ((tmul R₀ Γ (0 : M) x, tmul R₀ Γ n x) : MX × NX) :=
              BalancedTensorProduct.lift_tmul φ hφ (0, n) x
            rw [hi, hf, BalancedTensorProduct.zero_tmul R₀ Γ]
          | ha a b ha hb => rw [inv₂.map_add, fwdL.map_add, ha, hb]; exact Prod.ext (add_zero 0) rfl
        rw [h1, h2]; exact Prod.ext (add_zero u₁) (zero_add u₂)
      map_add' := fwdL.map_add
      map_smul' := fun b w ↦ by
        dsimp only [RingHom.id_apply]
        exact BalancedTensorProduct.lift_smul_right Bᵐᵒᵖ φ hφ (fun b z x ↦
          Prod.ext (BalancedTensorProduct.smul_tmul_right Bᵐᵒᵖ b z.1 x).symm
            (BalancedTensorProduct.smul_tmul_right Bᵐᵒᵖ b z.2 x).symm) b w }
  let eLin : CX.toCurved ≃ₗ[Bᵐᵒᵖ] C' := eLinProd
  have : SetLike.GradedSMul (InternalGrading.ofDecomposition Γₙ).opposite.piece
      (InternalGrading.ofDecomposition (CurvedDGRightModuleCat.cone f).grading).piece := by
    rw [InternalGrading.ofDecomposition_piece]; infer_instance
  have : SetLike.GradedSMul (InternalGrading.ofDecomposition Γₙ).opposite.piece
      (InternalGrading.ofDecomposition M.grading).piece := by
    rw [InternalGrading.ofDecomposition_piece]; infer_instance
  have : SetLike.GradedSMul (InternalGrading.ofDecomposition Γₙ).opposite.piece
      (InternalGrading.ofDecomposition N.grading).piece := by
    rw [InternalGrading.ofDecomposition_piece]; infer_instance
  have : SetLike.GradedSMul Γₙ (InternalGrading.ofDecomposition X.grading).piece := by
    rw [InternalGrading.ofDecomposition_piece]; infer_instance
  have he : ∀ p w, w ∈ CX.toCurved.grading p ↔ eLin w ∈ C'.grading p := fun p w ↦ by
    refine ⟨?_, ?_⟩
    · intro hw
      have hw' : w ∈ (BalancedTensorProduct.grading (𝒜 := Γₙ)
          (InternalGrading.ofDecomposition (CurvedDGRightModuleCat.cone f).grading)
          (InternalGrading.ofDecomposition X.grading)).piece p := hw
      let G : ℤ → Submodule R₀ (MX × NX) := fun k ↦ (MX.grading (k + 1)).prod (NX.grading k)
      have hmem := BalancedTensorProduct.map_mem_of_tmul (𝒜 := Γₙ)
        (InternalGrading.ofDecomposition (CurvedDGRightModuleCat.cone f).grading)
        (InternalGrading.ofDecomposition X.grading) G fwdL 0 (fun {q r z x} hz hx ↦ by
          rw [InternalGrading.ofDecomposition_piece, CurvedDGRightModuleCat.cone_grading,
            Submodule.mem_prod] at hz
          rw [InternalGrading.ofDecomposition_piece] at hx
          rw [BalancedTensorProduct.lift_tmul, add_zero]
          refine Submodule.mem_prod.mpr ⟨?_, DGRightModuleCat.tmul_mem_tensorBimoduleObj_grading
            (M := N.toDG) (N := X) hz.2 hx⟩
          have h1 := DGRightModuleCat.tmul_mem_tensorBimoduleObj_grading
            (M := M.toDG) (N := X) hz.1 hx
          have hdeg : q + 1 + r = q + r + 1 := by omega
          rwa [hdeg] at h1)
        hw'
      rw [add_zero] at hmem
      change eLin w ∈ C'.grading p
      rw [CurvedDGRightModuleCat.cone_grading, Submodule.mem_prod]
      exact Submodule.mem_prod.mp hmem
    · intro hw
      have hu : eLin w ∈ C'.grading p := hw
      rw [CurvedDGRightModuleCat.cone_grading, Submodule.mem_prod] at hu
      have h1 : inv₁ (eLinProd w).1 ∈ CX.grading p := by
        have hu1 : (eLinProd w).1 ∈ (BalancedTensorProduct.grading (𝒜 := Γₙ)
            (InternalGrading.ofDecomposition M.grading)
            (InternalGrading.ofDecomposition X.grading)).piece (p + 1) := hu.1
        have hm := BalancedTensorProduct.map_mem_of_tmul (𝒜 := Γₙ)
          (InternalGrading.ofDecomposition M.grading)
          (InternalGrading.ofDecomposition X.grading)
          CX.grading inv₁ (-1) (fun {q r m x} hm hx ↦ by
            rw [InternalGrading.ofDecomposition_piece] at hm hx
            rw [BalancedTensorProduct.lift_tmul]
            have hzm : ((m, (0 : N)) : M × N) ∈
                (CurvedDGRightModuleCat.cone f).toDG.grading (q - 1) := by
              change ((m, (0 : N)) : M × N) ∈ (CurvedDGRightModuleCat.cone f).grading (q - 1)
              rw [CurvedDGRightModuleCat.cone_grading, Submodule.mem_prod, sub_add_cancel]
              exact ⟨hm, (N.grading (q - 1)).zero_mem⟩
            have hmem := DGRightModuleCat.tmul_mem_tensorBimoduleObj_grading
              (M := (CurvedDGRightModuleCat.cone f).toDG) (N := X) hzm hx
            have hdeg : q - 1 + r = q + r + -1 := by omega
            rwa [hdeg] at hmem)
          hu1
        simpa only [add_neg_cancel_right] using hm
      have h2 : inv₂ (eLinProd w).2 ∈ CX.grading p := by
        have hu2 : (eLinProd w).2 ∈ (BalancedTensorProduct.grading (𝒜 := Γₙ)
            (InternalGrading.ofDecomposition N.grading)
            (InternalGrading.ofDecomposition X.grading)).piece p := hu.2
        simpa only [add_zero] using BalancedTensorProduct.map_mem_of_tmul (𝒜 := Γₙ)
          (InternalGrading.ofDecomposition N.grading)
          (InternalGrading.ofDecomposition X.grading)
          CX.grading inv₂ 0 (fun {q r n x} hn hx ↦ by
            rw [InternalGrading.ofDecomposition_piece] at hn hx
            rw [BalancedTensorProduct.lift_tmul, add_zero]
            have hzn : (((0 : M), n) : M × N) ∈ (CurvedDGRightModuleCat.cone f).toDG.grading q := by
              change (((0 : M), n) : M × N) ∈ (CurvedDGRightModuleCat.cone f).grading q
              rw [CurvedDGRightModuleCat.cone_grading, Submodule.mem_prod]
              exact ⟨(M.grading (q + 1)).zero_mem, hn⟩
            exact DGRightModuleCat.tmul_mem_tensorBimoduleObj_grading
              (M := (CurvedDGRightModuleCat.cone f).toDG) (N := X) hzn hx)
          hu2
      have hsum : inv₁ (eLinProd w).1 + inv₂ (eLinProd w).2 ∈ CX.grading p :=
        (CX.grading p).add_mem h1 h2
      have hlinv : inv₁ (eLinProd w).1 + inv₂ (eLinProd w).2 = w := eLinProd.left_inv w
      rwa [hlinv] at hsum
  have hd : ∀ w, C'.differential (eLin w) = eLin (CX.toCurved.differential w) := fun w ↦ by
      have he_tmul (z : M × N) (x : X) :
          eLinProd (tmul R₀ Γ z x) = ((tmul R₀ Γ z.1 x, tmul R₀ Γ z.2 x) : MX × NX) :=
        BalancedTensorProduct.lift_tmul φ hφ z x
      induction w using BalancedTensorProduct.induction_on with
      | ha w₁ w₂ h₁ h₂ =>
        change C'.differential (eLin (w₁ + w₂)) = eLin (CX.differential (w₁ + w₂))
        rw [eLin.map_add, C'.differential.map_add, CX.differential.map_add, eLin.map_add, h₁, h₂]
      | ht z x =>
        induction z using DirectSum.Decomposition.inductionOn
            (CurvedDGRightModuleCat.cone f).grading with
        | zero => simp only [BalancedTensorProduct.zero_tmul R₀ Γ, map_zero]
        | add z₁ z₂ h₁ h₂ =>
          change C'.differential (eLin (tmul R₀ Γ (z₁ + z₂) x)) =
            eLin (CX.differential (tmul R₀ Γ (z₁ + z₂) x))
          rw [BalancedTensorProduct.add_tmul R₀ Γ, eLin.map_add, C'.differential.map_add,
            CX.differential.map_add, eLin.map_add, h₁, h₂]
        | @homogeneous p z =>
          let u : M × N := z.val
          have hz_cone : u ∈ (CurvedDGRightModuleCat.cone f).toDG.grading p := z.property
          have hz : u.1 ∈ M.toDG.grading (p + 1) ∧ u.2 ∈ N.toDG.grading p := by
            have hz' : u ∈ (CurvedDGRightModuleCat.cone f).grading p := z.property
            rwa [CurvedDGRightModuleCat.cone_grading, Submodule.mem_prod] at hz'
          have hdC' : C'.differential (eLin (tmul R₀ Γ u x)) =
              ((-MX.differential (tmul R₀ Γ u.1 x),
                tmul R₀ Γ (CurvedDGRightModuleCat.closedHom f u.1) x +
                  NX.differential (tmul R₀ Γ u.2 x)) : MX × NX) := by
            have hstep : eLin (tmul R₀ Γ u x) = ((tmul R₀ Γ u.1 x, tmul R₀ Γ u.2 x) : C') :=
              he_tmul u x
            have hf' : (CurvedDGRightModuleCat.closedHom ((tensorBimoduleClosedFunctor X).map f)
                (tmul R₀ Γ u.1 x) : NX) =
                tmul R₀ Γ (CurvedDGRightModuleCat.closedHom f u.1) x :=
              closedHom_tensorBimoduleClosedFunctor_map_tmul X f u.1 x
            exact ((congrArg C'.differential hstep).trans
              (CurvedDGRightModuleCat.cone_differential_apply
                ((tensorBimoduleClosedFunctor X).map f)
                ((tmul R₀ Γ u.1 x, tmul R₀ Γ u.2 x) : C'))).trans
              (Prod.ext rfl (congrArg (· + NX.differential (tmul R₀ Γ u.2 x)) hf'))
          have he_zsmul (s : ℤˣ) (v) : eLinProd (s • v) = s • eLinProd v := by
            rw [Units.smul_def, Units.smul_def, map_zsmul]
          change C'.differential (eLin (tmul R₀ Γ u x)) =
            (eLinProd (CX.differential (tmul R₀ Γ u x)) : MX × NX)
          rw [hdC',
            DGRightModuleCat.tensorBimoduleObj_differential_tmul
              (M := (CurvedDGRightModuleCat.cone f).toDG) hz_cone x,
            DGRightModuleCat.tensorBimoduleObj_differential_tmul (M := M.toDG) hz.1 x,
            DGRightModuleCat.tensorBimoduleObj_differential_tmul (M := N.toDG) hz.2 x,
            CurvedDGRightModuleCat.cone_differential_apply,
            eLinProd.map_add, he_zsmul, he_tmul, he_tmul]
          apply Prod.ext
          · change -(tmul R₀ Γ (M.differential u.1) x +
                (p + 1).negOnePow • tmul R₀ Γ u.1 (X.differential x)) =
              tmul R₀ Γ (-M.differential u.1) x +
                p.negOnePow • tmul R₀ Γ u.1 (X.differential x)
            rw [neg_add, ← neg_one_smul R₀ (tmul R₀ Γ (M.differential u.1) x),
              ← BalancedTensorProduct.smul_tmul R₀ Γ, neg_one_smul R₀, Int.negOnePow_add,
              Int.negOnePow_one, Units.smul_def, Units.val_mul]
            simp [Units.smul_def]
          · change tmul R₀ Γ (CurvedDGRightModuleCat.closedHom f u.1) x +
                (tmul R₀ Γ (N.differential u.2) x +
                  p.negOnePow • tmul R₀ Γ u.2 (X.differential x)) =
              tmul R₀ Γ (CurvedDGRightModuleCat.closedHom f u.1 + N.differential u.2) x +
                p.negOnePow • tmul R₀ Γ u.2 (X.differential x)
            rw [BalancedTensorProduct.add_tmul R₀ Γ, add_assoc]
  refine ⟨CurvedDGRightModuleCat.closedIsoOf eLin he hd, fun z x ↦ ?_⟩
  exact (LinearMap.congr_fun
    (CurvedDGRightModuleCat.closedHom_closedIsoOf_hom eLin he hd) (tmul R₀ Γ z x)).trans
    (BalancedTensorProduct.lift_tmul φ hφ z x)

/-- Closed isomorphism `(cone f) ⊗_Γ X ≅ cone (f ⊗_Γ X)` with zero sign twist. -/
noncomputable def tensorBimoduleConeIso (X : DGBimoduleCat.{u, u, u, u} hΓ hB)
    {M N : CurvedDGRightModuleCat.{u, u, u} hΓ.isCurvedDGAlgebra_zero}
    (f : ForgetEnrichment.of (CochainComplex (ModuleCat.{u} R₀) ℤ) M ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat.{u} R₀) ℤ) N) :
    (tensorBimoduleClosedFunctor X).obj
        (ForgetEnrichment.of (CochainComplex (ModuleCat.{u} R₀) ℤ)
          (CurvedDGRightModuleCat.cone f)) ≅
      ForgetEnrichment.of (CochainComplex (ModuleCat.{u} R₀) ℤ)
        (CurvedDGRightModuleCat.cone ((tensorBimoduleClosedFunctor X).map f)) :=
  (tensorBimoduleConeIsoAux X f).val

/-- Action of `tensorBimoduleConeIso X f` on pure tensors. -/
theorem closedHom_tensorBimoduleConeIso_hom_tmul (X : DGBimoduleCat.{u, u, u, u} hΓ hB)
    {M N : CurvedDGRightModuleCat.{u, u, u} hΓ.isCurvedDGAlgebra_zero}
    (f : ForgetEnrichment.of (CochainComplex (ModuleCat.{u} R₀) ℤ) M ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat.{u} R₀) ℤ) N)
    (z : M × N) (x : X) :
    CurvedDGRightModuleCat.closedHom (tensorBimoduleConeIso X f).hom (tmul R₀ Γ z x) =
      (tmul R₀ Γ z.1 x, tmul R₀ Γ z.2 x) :=
  (tensorBimoduleConeIsoAux X f).property z x

/-- `tensorBimoduleHomotopyFunctor X` is a triangulated functor. -/
instance (X : DGBimoduleCat.{u, u, u, u} hΓ hB) :
    (tensorBimoduleHomotopyFunctor X).IsTriangulated where
  map_distinguished T hT := by
    obtain ⟨M, N, f, ⟨e⟩⟩ :=
      (CurvedDGRightModuleCat.mem_distTriang_iff_nonempty_iso_coneTriangle T).mp hT
    let eL := dgClosedCompTensorHomotopyIso X
    let eTri : (tensorBimoduleHomotopyFunctor X).mapTriangle.obj
          (CurvedDGRightModuleCat.coneTriangle f) ≅
        CurvedDGRightModuleCat.coneTriangle ((tensorBimoduleClosedFunctor X).map f) := by
      refine Triangle.isoMk _ _ (eL.app (ForgetEnrichment.of _ M))
        (eL.app (ForgetEnrichment.of _ N))
        (eL.app (ForgetEnrichment.of _ (CurvedDGRightModuleCat.cone f)) ≪≫
          (dgClosedToHomotopy R₀).mapIso (tensorBimoduleConeIso X f)) ?_ ?_ ?_
      · exact eL.hom.naturality f
      · dsimp only [Functor.mapTriangle_obj, Triangle.mk_obj₂, Triangle.mk_obj₃,
          Triangle.mk_mor₂, Iso.trans_hom, Functor.mapIso_hom]
        rw [Iso.app_hom, Iso.app_hom, CurvedDGRightModuleCat.coneTriangle_mor₂,
          CurvedDGRightModuleCat.coneTriangle_mor₂, ← Category.assoc]
        have hnat := eL.hom.naturality (CurvedDGRightModuleCat.coneInclusion f)
        dsimp only [Functor.comp_map] at hnat
        rw [hnat, Category.assoc]; congr 1
        rw [← (dgClosedToHomotopy R₀).map_comp]; congr 1
        apply CurvedDGRightModuleCat.closedHom_ext
        let L := CurvedDGRightModuleCat.closedHom
          ((tensorBimoduleClosedFunctor X).map (CurvedDGRightModuleCat.coneInclusion f) ≫
            (tensorBimoduleConeIso X f).hom)
        let R := CurvedDGRightModuleCat.closedHom
          (CurvedDGRightModuleCat.coneInclusion ((tensorBimoduleClosedFunctor X).map f))
        have hLR (z : DGRightModuleCat.tensorBimoduleObj N.toDG X) : L z = R z := by
          induction z using BalancedTensorProduct.induction_on with
          | ht n x =>
            have h1 : L (tmul R₀ Γ n x) =
                CurvedDGRightModuleCat.closedHom (tensorBimoduleConeIso X f).hom
                  (CurvedDGRightModuleCat.closedHom ((tensorBimoduleClosedFunctor X).map
                    (CurvedDGRightModuleCat.coneInclusion f)) (tmul R₀ Γ n x)) :=
              LinearMap.congr_fun (CurvedDGRightModuleCat.closedHom_comp _ _) _
            have h2 : CurvedDGRightModuleCat.closedHom ((tensorBimoduleClosedFunctor X).map
                  (CurvedDGRightModuleCat.coneInclusion f)) (tmul R₀ Γ n x) =
                tmul R₀ Γ ((0, n) : M × N) x :=
              (closedHom_tensorBimoduleClosedFunctor_map_tmul X _ n x).trans
                (congrArg (fun v ↦ tmul R₀ Γ v x)
                  (LinearMap.congr_fun (CurvedDGRightModuleCat.closedHom_coneInclusion f) n))
            have h3 : CurvedDGRightModuleCat.closedHom (tensorBimoduleConeIso X f).hom
                  (tmul R₀ Γ ((0, n) : M × N) x) =
                ((0, tmul R₀ Γ n x) :
                  CurvedDGRightModuleCat.cone ((tensorBimoduleClosedFunctor X).map f)) :=
              (closedHom_tensorBimoduleConeIso_hom_tmul X f (0, n) x).trans
                (Prod.ext (BalancedTensorProduct.zero_tmul R₀ Γ x) rfl)
            have h4 : R (tmul R₀ Γ n x) =
                ((0, tmul R₀ Γ n x) :
                  CurvedDGRightModuleCat.cone ((tensorBimoduleClosedFunctor X).map f)) :=
              LinearMap.congr_fun (CurvedDGRightModuleCat.closedHom_coneInclusion
                ((tensorBimoduleClosedFunctor X).map f)) (tmul R₀ Γ n x)
            exact (h1.trans ((congrArg _ h2).trans h3)).trans h4.symm
          | ha z₁ z₂ h₁ h₂ =>
            exact (L.map_add z₁ z₂).trans ((congrArg₂ (· + ·) h₁ h₂).trans (R.map_add z₁ z₂).symm)
        exact hLR
      · dsimp only [Functor.mapTriangle_obj, Triangle.mk_obj₃, Triangle.mk_obj₁,
          Triangle.mk_mor₃, Iso.trans_hom, Functor.mapIso_hom]
        rw [Iso.app_hom, Iso.app_hom]
        let X_M : DGClosedCat hΓ := ForgetEnrichment.of _ M
        let g₃ : ForgetEnrichment.of _ (CurvedDGRightModuleCat.cone f) ⟶ X_M⟦(1 : ℤ)⟧ :=
          CurvedDGRightModuleCat.coneProjection f
        let f₃ : (CurvedDGRightModuleCat.coneTriangle f).obj₃ ⟶
            (CurvedDGRightModuleCat.coneTriangle f).obj₁⟦(1 : ℤ)⟧ :=
          (dgClosedToHomotopy R₀).map (CurvedDGRightModuleCat.coneProjection f)
        have hmor₃ : (CurvedDGRightModuleCat.coneTriangle f).mor₃ = -f₃ := rfl
        have hf₃ : f₃ = (dgClosedToHomotopy R₀).map g₃ ≫
            ((dgClosedToHomotopy R₀).commShiftIso (1 : ℤ)).hom.app X_M := by
          rw [CurvedDGRightModuleCat.dgClosedToHomotopy_commShiftIso_hom_app]
          change f₃ = f₃ ≫ 𝟙 _; rw [Category.comp_id]
        have hcs :
            (tensorBimoduleHomotopyFunctor X).map
                (((dgClosedToHomotopy R₀).commShiftIso (1 : ℤ)).hom.app X_M) ≫
              ((tensorBimoduleHomotopyFunctor X).commShiftIso (1 : ℤ)).hom.app
                (CurvedDGRightModuleCat.coneTriangle f).obj₁ ≫
              (eL.hom.app X_M)⟦(1 : ℤ)⟧' =
            eL.hom.app (X_M⟦(1 : ℤ)⟧) ≫
              ((tensorBimoduleClosedFunctor X ⋙ dgClosedToHomotopy R₀).commShiftIso
                (1 : ℤ)).hom.app X_M := by
          have h1 := DGDerivedCompare.liftCommShiftIso_hom_app
            (tensorBimoduleClosedFunctor X ⋙ dgClosedToHomotopy R₀)
            (tensorBimoduleClosed_homotopy_invariant X) (1 : ℤ) X_M
          dsimp only [eL, dgClosedCompTensorHomotopyIso, tensorBimoduleHomotopyFunctor]
          change (DGHomotopyCategory.lift R₀ _ _).map _ ≫
              (DGDerivedCompare.liftCommShiftIso _ _ (1 : ℤ)).hom.app _ ≫
              ((DGHomotopyCategory.dgClosedToHomotopyCompLiftIso R₀ _ _).hom.app X_M)⟦(1 : ℤ)⟧' =
            (DGHomotopyCategory.dgClosedToHomotopyCompLiftIso R₀ _ _).hom.app (X_M⟦(1 : ℤ)⟧) ≫ _
          rw [h1, ← Category.assoc, ← Category.assoc, ← CategoryTheory.Functor.map_comp,
            Iso.hom_inv_id_app]
          simp only [Functor.comp_obj, CategoryTheory.Functor.map_id, Category.id_comp,
            Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id_app, Category.comp_id]
        have hnat : (tensorBimoduleHomotopyFunctor X).map ((dgClosedToHomotopy R₀).map g₃) ≫
              eL.hom.app (X_M⟦(1 : ℤ)⟧) =
            eL.hom.app (ForgetEnrichment.of _ (CurvedDGRightModuleCat.cone f)) ≫
              (dgClosedToHomotopy R₀).map ((tensorBimoduleClosedFunctor X).map g₃) :=
          eL.hom.naturality g₃
        rw [hmor₃, hf₃, Functor.map_neg, Functor.map_comp, Preadditive.neg_comp,
          Preadditive.neg_comp, Category.assoc, Category.assoc, hcs,
          ← Category.assoc, hnat, Category.assoc, Category.assoc, ← Preadditive.comp_neg]
        congr 1
        have hclosed : (tensorBimoduleClosedFunctor X).map g₃ ≫
              ((tensorBimoduleClosedFunctor X).commShiftIso (1 : ℤ)).hom.app X_M =
            (tensorBimoduleConeIso X f).hom ≫
              CurvedDGRightModuleCat.coneProjection ((tensorBimoduleClosedFunctor X).map f) := by
          apply CurvedDGRightModuleCat.closedHom_ext
          let L := CurvedDGRightModuleCat.closedHom ((tensorBimoduleClosedFunctor X).map g₃ ≫
            ((tensorBimoduleClosedFunctor X).commShiftIso (1 : ℤ)).hom.app X_M)
          let R := CurvedDGRightModuleCat.closedHom ((tensorBimoduleConeIso X f).hom ≫
            CurvedDGRightModuleCat.coneProjection ((tensorBimoduleClosedFunctor X).map f))
          have hLR (w : DGRightModuleCat.tensorBimoduleObj (CurvedDGRightModuleCat.cone f).toDG X) :
              L w = R w := by
            induction w using BalancedTensorProduct.induction_on with
            | ht z x =>
              have h1 : L (tmul R₀ Γ z x) =
                  CurvedDGRightModuleCat.closedHom
                    (((tensorBimoduleClosedFunctor X).commShiftIso (1 : ℤ)).hom.app X_M)
                    (CurvedDGRightModuleCat.closedHom
                      ((tensorBimoduleClosedFunctor X).map g₃) (tmul R₀ Γ z x)) :=
                LinearMap.congr_fun (CurvedDGRightModuleCat.closedHom_comp _ _) _
              have h2 : CurvedDGRightModuleCat.closedHom
                    ((tensorBimoduleClosedFunctor X).map g₃) (tmul R₀ Γ z x) =
                  tmul R₀ Γ z.1 x :=
                (closedHom_tensorBimoduleClosedFunctor_map_tmul X g₃ z x).trans
                  (congrArg (fun v ↦ tmul R₀ Γ v x)
                    (LinearMap.congr_fun (CurvedDGRightModuleCat.closedHom_coneProjection f) z))
              have h3 : CurvedDGRightModuleCat.closedHom
                    (((tensorBimoduleClosedFunctor X).commShiftIso (1 : ℤ)).hom.app X_M)
                    (tmul R₀ Γ z.1 x) = tmul R₀ Γ z.1 x :=
                LinearMap.congr_fun (closedHom_tensorBimoduleShiftIso_hom X 1 M) (tmul R₀ Γ z.1 x)
              have h4 : R (tmul R₀ Γ z x) =
                  CurvedDGRightModuleCat.closedHom (CurvedDGRightModuleCat.coneProjection
                    ((tensorBimoduleClosedFunctor X).map f))
                    (CurvedDGRightModuleCat.closedHom (tensorBimoduleConeIso X f).hom
                      (tmul R₀ Γ z x)) :=
                LinearMap.congr_fun (CurvedDGRightModuleCat.closedHom_comp _ _) _
              have h5 : CurvedDGRightModuleCat.closedHom (tensorBimoduleConeIso X f).hom
                    (tmul R₀ Γ z x) =
                  ((tmul R₀ Γ z.1 x, tmul R₀ Γ z.2 x) :
                    CurvedDGRightModuleCat.cone ((tensorBimoduleClosedFunctor X).map f)) :=
                closedHom_tensorBimoduleConeIso_hom_tmul X f z x
              have h6 : CurvedDGRightModuleCat.closedHom (CurvedDGRightModuleCat.coneProjection
                    ((tensorBimoduleClosedFunctor X).map f))
                    ((tmul R₀ Γ z.1 x, tmul R₀ Γ z.2 x) :
                      CurvedDGRightModuleCat.cone ((tensorBimoduleClosedFunctor X).map f)) =
                  tmul R₀ Γ z.1 x :=
                LinearMap.congr_fun (CurvedDGRightModuleCat.closedHom_coneProjection
                  ((tensorBimoduleClosedFunctor X).map f)) _
              exact (h1.trans ((congrArg _ h2).trans h3)).trans
                (h4.trans ((congrArg _ h5).trans h6)).symm
            | ha w₁ w₂ h₁ h₂ =>
              exact (L.map_add w₁ w₂).trans ((congrArg₂ (· + ·) h₁ h₂).trans (R.map_add w₁ w₂).symm)
          exact hLR
        rw [CurvedDGRightModuleCat.coneTriangle_mor₃]
        have hcomp :
            ((tensorBimoduleClosedFunctor X ⋙ dgClosedToHomotopy R₀).commShiftIso
              (1 : ℤ)).hom.app X_M =
            (dgClosedToHomotopy R₀).map
                (((tensorBimoduleClosedFunctor X).commShiftIso (1 : ℤ)).hom.app X_M) ≫
              ((dgClosedToHomotopy R₀).commShiftIso (1 : ℤ)).hom.app
                ((tensorBimoduleClosedFunctor X).obj X_M) :=
          Functor.commShiftIso_comp_hom_app (tensorBimoduleClosedFunctor X)
            (dgClosedToHomotopy R₀) (1 : ℤ) X_M
        have h1 : -(dgClosedToHomotopy R₀).map ((tensorBimoduleClosedFunctor X).map g₃) ≫
              ((tensorBimoduleClosedFunctor X ⋙ dgClosedToHomotopy R₀).commShiftIso
                (1 : ℤ)).hom.app X_M =
            -(dgClosedToHomotopy R₀).map ((tensorBimoduleClosedFunctor X).map g₃ ≫
              ((tensorBimoduleClosedFunctor X).commShiftIso (1 : ℤ)).hom.app X_M) := by
          rw [hcomp, CurvedDGRightModuleCat.dgClosedToHomotopy_commShiftIso_hom_app]
          congr 1
          change (dgClosedToHomotopy R₀).map _ ≫ ((dgClosedToHomotopy R₀).map _ ≫ 𝟙 _) = _
          rw [Category.comp_id, ← (dgClosedToHomotopy R₀).map_comp]
        exact (h1.trans (congrArg (fun u ↦ -(dgClosedToHomotopy R₀).map u) hclosed)).trans
          ((congrArg Neg.neg ((dgClosedToHomotopy R₀).map_comp _ _)).trans
            (Preadditive.comp_neg _ _).symm)
    exact isomorphic_distinguished _ (CurvedDGRightModuleCat.coneTriangle_distinguished _) _
      ((tensorBimoduleHomotopyFunctor X).mapTriangle.mapIso e ≪≫ eTri)

/-- Bilinear scalar-action map `Γ →ₗ[R₀] X →ₗ[R₀] X` underlying `Γ ⊗_Γ X ≅ X`. -/
noncomputable def freeTensorBimoduleBil (X : DGBimoduleCat.{u, u, u, u} hΓ hB) :
    (DGKProjective.freeObj hΓ).toDG.toScalarBimodule →ₗ[R₀]
      X →ₗ[R₀] X.toDGRightModuleCat.toScalarBimodule :=
  LinearMap.mk₂ R₀ (fun (γ : Γ) (x : X) ↦ γ • x)
    (fun γ₁ γ₂ x ↦ add_smul γ₁ γ₂ x)
    (fun r γ x ↦ smul_assoc r γ x)
    (fun γ x₁ x₂ ↦ smul_add γ x₁ x₂)
    (fun r γ x ↦ smul_comm γ r x)

/-- Canonical DG right-module isomorphism `Γ ⊗_Γ X ≅ X`, sending `γ ⊗ x ↦ γ • x`. -/
noncomputable def freeTensorBimoduleIso (X : DGBimoduleCat.{u, u, u, u} hΓ hB) :
    DGRightModuleCat.tensorBimoduleObj (DGKProjective.freeObj hΓ).toDG X ≅
      X.toDGRightModuleCat := by
  let Y := DGRightModuleCat.tensorBimoduleObj (DGKProjective.freeObj hΓ).toDG X
  let φ := freeTensorBimoduleBil X
  let fwd : Y ⟶ X.toDGRightModuleCat :=
    (DGBimoduleCat.tensorLift φ
      (fun γ₁ γ₂ x ↦ by
        change (op γ₁ • γ₂) • x = γ₂ • (γ₁ • x)
        rw [op_smul_eq_mul, mul_smul])
      (fun r γ x ↦ smul_assoc r γ x)
      (fun b γ x ↦ by
        dsimp only [φ, freeTensorBimoduleBil, LinearMap.mk₂_apply]
        exact smul_comm γ (op b) x)
      (fun {p q γ x} hγ hx ↦ SetLike.GradedSMul.smul_mem hγ hx)
      (fun {p γ} hγ x ↦ X.isDGLeftModule.leibniz hγ x)).val
  have : SetLike.GradedSMul (InternalGrading.ofDecomposition Bₙ).opposite.piece Y.grading :=
    Y.gradedSMul
  let invMap : X.toDGRightModuleCat →ₗ[Bᵐᵒᵖ] Y :=
    { toFun := fun x ↦ tmul R₀ Γ (1 : Γ) x
      map_add' := fun x₁ x₂ ↦ BalancedTensorProduct.tmul_add R₀ Γ (1 : Γ) x₁ x₂
      map_smul' := fun b x ↦ by
        dsimp only [RingHom.id_apply]
        exact (BalancedTensorProduct.smul_tmul_right Bᵐᵒᵖ b (1 : Γ) x).symm }
  let inv : X.toDGRightModuleCat ⟶ Y :=
    ⟨invMap, fun {p x} hx ↦ by
        have h1 : (1 : Γ) ∈ (DGKProjective.freeObj hΓ).toDG.grading 0 :=
          SetLike.one_mem_graded Γₙ
        change tmul R₀ Γ (1 : Γ) x ∈ Y.grading p
        simpa only [zero_add] using
          DGRightModuleCat.tmul_mem_tensorBimoduleObj_grading
            (M := (DGKProjective.freeObj hΓ).toDG) (N := X) h1 hx,
      fun x ↦ by
        have h1 : (1 : Γ) ∈ (DGKProjective.freeObj hΓ).toDG.grading 0 :=
          SetLike.one_mem_graded Γₙ
        change Y.differential (tmul R₀ Γ (1 : Γ) x) = tmul R₀ Γ (1 : Γ) (X.differential x)
        rw [DGRightModuleCat.tensorBimoduleObj_differential_tmul
          (M := (DGKProjective.freeObj hΓ).toDG) h1 x]
        change tmul R₀ Γ (dΓ 1) x + (0 : ℤ).negOnePow • tmul R₀ Γ (1 : Γ) (X.differential x) =
          tmul R₀ Γ (1 : Γ) (X.differential x)
        rw [hΓ.map_one_eq_zero, BalancedTensorProduct.zero_tmul R₀ Γ, zero_add,
          Int.negOnePow_zero, one_smul]⟩
  refine
    { hom := fwd
      inv := inv
      hom_inv_id := DGRightModuleCat.tensorBimoduleObj_hom_ext fun γ x ↦ by
        rw [DGRightModuleCat.comp_apply, DGRightModuleCat.id_apply]
        have hfwd : fwd (tmul R₀ Γ γ x) = γ • x := DGBimoduleCat.tensorLift_tmul φ _ _ _ _ _ γ x
        rw [hfwd]; change tmul R₀ Γ (1 : Γ) (γ • x) = tmul R₀ Γ γ x
        rw [← BalancedTensorProduct.balance R₀ Γ γ (1 : Γ) x]; congr 1; exact one_mul γ
      inv_hom_id := DGRightModuleCat.hom_ext fun x ↦ by
        rw [DGRightModuleCat.comp_apply, DGRightModuleCat.id_apply]
        have hfwd : fwd (tmul R₀ Γ (1 : Γ) x) = (1 : Γ) • x :=
          DGBimoduleCat.tensorLift_tmul φ _ _ _ _ _ (1 : Γ) x
        change fwd (tmul R₀ Γ (1 : Γ) x) = x; rw [hfwd, one_smul] }

/-- On pure tensors, `(freeTensorBimoduleIso X).hom` acts by left `Γ`-scalar multiplication. -/
@[simp]
theorem freeTensorBimoduleIso_hom_tmul (X : DGBimoduleCat.{u, u, u, u} hΓ hB) (γ : Γ) (x : X) :
    (freeTensorBimoduleIso X).hom (tmul R₀ Γ γ x) = γ • x := by
  dsimp only [freeTensorBimoduleIso]
  apply DGBimoduleCat.tensorLift_tmul
  exact fun hγ hx ↦ SetLike.GradedSMul.smul_mem hγ hx

/-- On elements of `X`, `(freeTensorBimoduleIso X).inv` sends `x` to `1 ⊗ x`. -/
@[simp]
theorem freeTensorBimoduleIso_inv_apply (X : DGBimoduleCat.{u, u, u, u} hΓ hB) (x : X) :
    (freeTensorBimoduleIso X).inv x = tmul R₀ Γ (1 : Γ) x := rfl

/-- Closed isomorphism `tensorBimoduleClosedFunctor X (of Γ) ≅ of X`. -/
noncomputable def freeTensorBimoduleClosedIso (X : DGBimoduleCat.{u, u, u, u} hΓ hB) :
    (tensorBimoduleClosedFunctor X).obj (ForgetEnrichment.of _ (DGKProjective.freeObj hΓ)) ≅
      ForgetEnrichment.of _ X.toDGRightModuleCat.toCurved :=
  DGRightModuleCat.closedToCurvedFunctor.mapIso (freeTensorBimoduleIso X)

/-- Action of `(freeTensorBimoduleClosedIso X).hom` on elements. -/
@[simp]
theorem closedHom_freeTensorBimoduleClosedIso_hom (X : DGBimoduleCat.{u, u, u, u} hΓ hB)
    (z : DGRightModuleCat.tensorBimoduleObj (DGKProjective.freeObj hΓ).toDG X) :
    CurvedDGRightModuleCat.closedHom (freeTensorBimoduleClosedIso X).hom z =
      (freeTensorBimoduleIso X).hom z :=
  LinearMap.congr_fun
    (DGRightModuleCat.closedHom_closedToCurvedFunctor_map (freeTensorBimoduleIso X).hom) z

/-- Action of `(freeTensorBimoduleClosedIso X).inv` on elements. -/
@[simp]
theorem closedHom_freeTensorBimoduleClosedIso_inv (X : DGBimoduleCat.{u, u, u, u} hΓ hB)
    (x : X) :
    CurvedDGRightModuleCat.closedHom (freeTensorBimoduleClosedIso X).inv x =
      (freeTensorBimoduleIso X).inv x :=
  LinearMap.congr_fun
    (DGRightModuleCat.closedHom_closedToCurvedFunctor_map (freeTensorBimoduleIso X).inv) x

/-- Under `freeTensorBimoduleClosedIso X`, the closed endomorphism of `Γ` attached to a degree-`0`
cycle `z` acts on `X` by left multiplication `x ↦ z • x`. -/
theorem closedHom_freeTensorBimoduleClosedIso_conj (X : DGBimoduleCat.{u, u, u, u} hΓ hB)
    (z : (DGKProjective.freeObj hΓ).toDG.isDGRightModule.cyclesDeg 0) (x : X) :
    CurvedDGRightModuleCat.closedHom
        ((freeTensorBimoduleClosedIso X).inv ≫
          (tensorBimoduleClosedFunctor X).map
            (DGKProjective.closedHomFromFree hΓ (DGKProjective.freeObj hΓ) z) ≫
          (freeTensorBimoduleClosedIso X).hom) x = z.val.val • x := by
  rw [CurvedDGRightModuleCat.closedHom_comp, CurvedDGRightModuleCat.closedHom_comp,
    LinearMap.comp_apply, LinearMap.comp_apply]
  have h1 : CurvedDGRightModuleCat.closedHom (freeTensorBimoduleClosedIso X).inv x =
      tmul R₀ Γ (1 : Γ) x :=
    (closedHom_freeTensorBimoduleClosedIso_inv X x).trans (freeTensorBimoduleIso_inv_apply X x)
  have h2 : CurvedDGRightModuleCat.closedHom
        ((tensorBimoduleClosedFunctor X).map
          (DGKProjective.closedHomFromFree hΓ (DGKProjective.freeObj hΓ) z))
        (tmul R₀ Γ (1 : Γ) x) =
      tmul R₀ Γ (op (1 : Γ) • z.val.val) x := by
    rw [closedHom_tensorBimoduleClosedFunctor_map_tmul, DGKProjective.closedHom_closedHomFromFree]
  have h3 : CurvedDGRightModuleCat.closedHom (freeTensorBimoduleClosedIso X).hom
        (tmul R₀ Γ (op (1 : Γ) • z.val.val) x) = z.val.val • x := by
    rw [closedHom_freeTensorBimoduleClosedIso_hom, freeTensorBimoduleIso_hom_tmul]
    change (op (1 : Γ) • z.val.val) • x = z.val.val • x
    rw [op_one, one_smul]
  exact (congrArg (CurvedDGRightModuleCat.closedHom (freeTensorBimoduleClosedIso X).hom)
    ((congrArg (CurvedDGRightModuleCat.closedHom ((tensorBimoduleClosedFunctor X).map
      (DGKProjective.closedHomFromFree hΓ (DGKProjective.freeObj hΓ) z))) h1).trans h2)).trans h3

end TensorFunctor

section KellerCriterion

attribute [local implicit_reducible] ForgetEnrichment dgClosedToHomotopy
  DGHomotopyCategory.of DGHomotopyCategory.underlying

variable {R₀ : Type u} [CommRing R₀]
  {Γ : Type u} [Ring Γ] [Algebra R₀ Γ]
  {Γₙ : ℤ → Submodule R₀ Γ} [GradedAlgebra Γₙ] {dΓ : Γ →ₗ[R₀] Γ} {hΓ : IsDGAlgebra Γₙ dΓ}
  {C : Type u} [Ring C] [Algebra R₀ C] [HasDerivedCategory.{w} (ModuleCat.{u} C)]

/-- Keller's derived tensor functor `K_p(Γ) ⥤ D(Mod-C)` attached to a DG `(Γ, Cᵐᵒᵖ)`-bimodule
`X`. -/
noncomputable def derivedTensorFunctor
    (X : DGBimoduleCat.{u, u, u, u} hΓ (DGDerivedCompare.trivialOpDGAlgebra R₀ C)) :
    DGKProjective.KProjectiveCat hΓ ⥤ DerivedCategory (ModuleCat.{u} C) :=
  (DGKProjective.IsKProjectiveDG hΓ).ι ⋙
    tensorBimoduleHomotopyFunctor X ⋙
    DGDerivedCompare.toDerivedFunctor R₀ C

instance (X : DGBimoduleCat.{u, u, u, u} hΓ (DGDerivedCompare.trivialOpDGAlgebra R₀ C)) :
    (derivedTensorFunctor X).Additive := by
  unfold derivedTensorFunctor; infer_instance

instance (X : DGBimoduleCat.{u, u, u, u} hΓ (DGDerivedCompare.trivialOpDGAlgebra R₀ C)) :
    (derivedTensorFunctor X).Linear R₀ := by
  unfold derivedTensorFunctor; infer_instance

noncomputable instance
    (X : DGBimoduleCat.{u, u, u, u} hΓ (DGDerivedCompare.trivialOpDGAlgebra R₀ C)) :
    (derivedTensorFunctor X).CommShift ℤ := by
  unfold derivedTensorFunctor; infer_instance

instance (X : DGBimoduleCat.{u, u, u, u} hΓ (DGDerivedCompare.trivialOpDGAlgebra R₀ C)) :
    (derivedTensorFunctor X).IsTriangulated := by
  unfold derivedTensorFunctor; infer_instance

noncomputable instance
    (X : DGBimoduleCat.{u, u, u, u} hΓ (DGDerivedCompare.trivialOpDGAlgebra R₀ C)) (J : Type u) :
    PreservesColimitsOfShape (Discrete J) (derivedTensorFunctor X) := by
  unfold derivedTensorFunctor; infer_instance

/-- Evaluation of `derivedTensorFunctor X` on the free generator `freeKProjectiveObj hΓ`. -/
noncomputable def derivedTensorFunctorFreeIso
    (X : DGBimoduleCat.{u, u, u, u} hΓ (DGDerivedCompare.trivialOpDGAlgebra R₀ C)) :
    (derivedTensorFunctor X).obj (DGKProjective.freeKProjectiveObj hΓ) ≅
      (DGDerivedCompare.toDerivedFunctor R₀ C).obj
        (DGHomotopyCategory.of R₀ X.toDGRightModuleCat.toCurved) :=
  (DGDerivedCompare.toDerivedFunctor R₀ C).mapIso
    ((dgClosedCompTensorHomotopyIso X).app
        (ForgetEnrichment.of _ (DGKProjective.freeObj hΓ)) ≪≫
      (dgClosedToHomotopy R₀).mapIso (freeTensorBimoduleClosedIso X))

/-- On the free generator `Γ`, the map `Hom(Γ, ∐ W) ← ⨁ j, Hom(Γ, W j)` in `K_p(Γ)` is
bijective for every `J : Type u` and family `W : J → KProjectiveCat hΓ`. -/
private theorem freeKProjective_coproductHomMap_bijective {J : Type u} [DecidableEq J]
    (W : J → DGKProjective.KProjectiveCat hΓ) :
    Function.Bijective
      (DirectSum.toAddMonoid fun j : J ↦
        (Preadditive.rightComp (DGKProjective.freeKProjectiveObj hΓ) (Sigma.ι W j) :
          (DGKProjective.freeKProjectiveObj hΓ ⟶ W j) →+
            (DGKProjective.freeKProjectiveObj hΓ ⟶ ∐ W))) := by
  let ιK := (DGKProjective.IsKProjectiveDG hΓ).ι
  let M : J → CurvedDGRightModuleCat.{u, u, u} hΓ.isCurvedDGAlgebra_zero :=
    fun j ↦ DGHomotopyCategory.underlying R₀ (W j).obj
  let eW : ∀ j : J, (W j).obj ≅ DGHomotopyCategory.of R₀ (M j) :=
    fun j ↦ eqToIso (DGHomotopyCategory.of_underlying R₀ (W j).obj).symm
  let c₁ : Cocone (Discrete.functor fun j ↦ DGHomotopyCategory.of R₀ (M j)) :=
    CurvedDGRightModuleCat.homotopyDirectSumCofan M
  have hc₁ : IsColimit c₁ := CurvedDGRightModuleCat.homotopyDirectSumCofanIsColimit M
  let α : Discrete.functor W ⋙ ιK ≅
      Discrete.functor (fun j ↦ DGHomotopyCategory.of R₀ (M j)) :=
    Discrete.natIso fun ⟨j⟩ ↦ eW j
  have hc₂ : IsColimit (ιK.mapCocone (colimit.cocone (Discrete.functor W))) :=
    isColimitOfPreserves ιK (colimit.isColimit (Discrete.functor W))
  let c₂ : Cocone (Discrete.functor fun j ↦ DGHomotopyCategory.of R₀ (M j)) :=
    (Cocone.precompose α.inv).obj (ιK.mapCocone (colimit.cocone (Discrete.functor W)))
  have hc₂' : IsColimit c₂ := (IsColimit.precomposeInvEquiv α _).symm hc₂
  let eSum : ιK.obj (∐ W) ≅ DGHomotopyCategory.of R₀ (CurvedDGRightModuleCat.directSum M) :=
    IsColimit.coconePointUniqueUpToIso hc₂' hc₁
  have heSum_ι (j : J) :
      ιK.map (Sigma.ι W j) ≫ eSum.hom =
        (eW j).hom ≫ (dgClosedToHomotopy R₀).map (CurvedDGRightModuleCat.closedDirectSumι M j) := by
    have h := IsColimit.comp_coconePointUniqueUpToIso_hom hc₂' hc₁ ⟨j⟩
    change ((eW j).inv ≫ ιK.map (Sigma.ι W j)) ≫ eSum.hom =
      (dgClosedToHomotopy R₀).map (CurvedDGRightModuleCat.closedDirectSumι M j) at h
    rw [Category.assoc, Iso.inv_comp_eq] at h
    exact h
  let eLeft (j : J) :
      (DGKProjective.freeKProjectiveObj hΓ ⟶ W j) ≃+
        (DGKProjective.freeHomotopyObj hΓ ⟶ DGHomotopyCategory.of R₀ (M j)) :=
    { toFun := fun f ↦ f.hom ≫ (eW j).hom
      invFun := fun g ↦ ObjectProperty.homMk (g ≫ (eW j).inv)
      left_inv := fun f ↦ ObjectProperty.hom_ext _ (by simp)
      right_inv := fun g ↦ by simp
      map_add' := fun f₁ f₂ ↦ Preadditive.add_comp _ _ _ _ _ _ }
  let eRight :
      (DGKProjective.freeKProjectiveObj hΓ ⟶ ∐ W) ≃+
        (DGKProjective.freeHomotopyObj hΓ ⟶
          DGHomotopyCategory.of R₀ (CurvedDGRightModuleCat.directSum M)) :=
    { toFun := fun f ↦ f.hom ≫ eSum.hom
      invFun := fun g ↦ ObjectProperty.homMk (g ≫ eSum.inv)
      left_inv := fun f ↦ ObjectProperty.hom_ext _ (by simp)
      right_inv := fun g ↦ by simp
      map_add' := fun f₁ f₂ ↦ Preadditive.add_comp _ _ _ _ _ _ }
  let eDS : (⨁ j : J, (DGKProjective.freeKProjectiveObj hΓ ⟶ W j)) ≃+
      (⨁ j : J, (DGKProjective.freeHomotopyObj hΓ ⟶ DGHomotopyCategory.of R₀ (M j))) :=
    { toFun := DirectSum.map fun j ↦ (eLeft j).toAddMonoidHom
      invFun := DirectSum.map fun j ↦ (eLeft j).symm.toAddMonoidHom
      left_inv := fun v ↦ by
        induction v using DirectSum.induction_on with
        | zero => simp
        | of j f => simp [DirectSum.map_of]
        | add v₁ v₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
      right_inv := fun v ↦ by
        induction v using DirectSum.induction_on with
        | zero => simp
        | of j g => simp [DirectSum.map_of]
        | add v₁ v₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
      map_add' := map_add _ }
  let Ψ := DirectSum.toModule R₀ J
    (DGKProjective.freeHomotopyObj hΓ ⟶
      DGHomotopyCategory.of R₀ (CurvedDGRightModuleCat.directSum M))
    fun j ↦ Linear.rightComp R₀ (DGKProjective.freeHomotopyObj hΓ)
      ((dgClosedToHomotopy R₀).map (CurvedDGRightModuleCat.closedDirectSumι M j))
  have hΨ : Function.Bijective Ψ := DGKProjective.freeHomotopyObj_coproduct_bijective hΓ M
  have hcomp :
      (DirectSum.toAddMonoid fun j : J ↦
        (Preadditive.rightComp (DGKProjective.freeKProjectiveObj hΓ) (Sigma.ι W j) :
          (DGKProjective.freeKProjectiveObj hΓ ⟶ W j) →+
            (DGKProjective.freeKProjectiveObj hΓ ⟶ ∐ W))) =
      eRight.symm ∘ Ψ ∘ eDS := by
    funext v
    induction v using DirectSum.induction_on with
    | zero => simp
    | of j f =>
      apply eRight.injective
      simp only [Function.comp_apply, AddEquiv.apply_symm_apply, DirectSum.toAddMonoid_of,
        eDS, AddEquiv.coe_mk, Equiv.coe_fn_mk, DirectSum.map_of,
        AddEquiv.coe_toAddMonoidHom]
      change (f ≫ Sigma.ι W j).hom ≫ eSum.hom =
        Ψ (DirectSum.lof R₀ J _ j (eLeft j f))
      rw [DirectSum.toModule_lof, Linear.rightComp_apply]
      change (f.hom ≫ ιK.map (Sigma.ι W j)) ≫ eSum.hom =
        (f.hom ≫ (eW j).hom) ≫
          (dgClosedToHomotopy R₀).map (CurvedDGRightModuleCat.closedDirectSumι M j)
      rw [Category.assoc, heSum_ι, ← Category.assoc]
    | add v₁ v₂ h₁ h₂ =>
      simp only [map_add, Function.comp_apply] at h₁ h₂ ⊢
      rw [h₁, h₂]
  rw [hcomp]
  exact eRight.symm.bijective.comp (hΨ.comp eDS.bijective)

/-- **Keller's Equivalence Criterion**: if `derivedTensorFunctor X` is shifted-Hom bijective on
`(Γ, Γ)`, sends `Γ` to a perfect complex in `D(Mod-C)`, and `C[0]` lies in the thick closure of
`(derivedTensorFunctor X).obj (freeKProjectiveObj hΓ)`, then `derivedTensorFunctor X` is an
equivalence of categories. -/
theorem isEquivalence_derivedTensorFunctor
    (X : DGBimoduleCat.{u, u, u, u} hΓ (DGDerivedCompare.trivialOpDGAlgebra R₀ C))
    (hHom : (derivedTensorFunctor X).IsShiftedHomBijective
      (DGKProjective.freeKProjectiveObj hΓ) (DGKProjective.freeKProjectiveObj hΓ))
    (hPerf : DerivedDeRham.IsPerfect C
      ((derivedTensorFunctor X).obj (DGKProjective.freeKProjectiveObj hΓ)))
    (hGen : (ObjectProperty.singleton
        ((derivedTensorFunctor X).obj (DGKProjective.freeKProjectiveObj hΓ))).triangEnvelope
      ((DerivedCategory.singleFunctor (ModuleCat.{u} C) 0).obj (ModuleCat.of C C))) :
    (derivedTensorFunctor X).IsEquivalence := by
  classical
  let F := derivedTensorFunctor X
  let G := DGKProjective.freeKProjectiveObj hΓ
  have hCompact : DGDerivedCompare.IsCompactDerived C (F.obj G) :=
    DGDerivedCompare.isCompact_of_isPerfect C hPerf
  -- Step 1: `F.rightShiftedHomBijectiveLocus G` is closed under `Type u`-coproducts, hence `⊤`.
  have : ∀ J : Type u,
      (F.rightShiftedHomBijectiveLocus G).IsClosedUnderColimitsOfShape (Discrete J) := fun J ↦ by
    refine ⟨by
      rintro Y ⟨p⟩
      rw [Functor.prop_rightShiftedHomBijectiveLocus_iff,
        F.isShiftedHomBijective_iff_forall_map_bijective]
      intro n
      let W : J → DGKProjective.KProjectiveCat hΓ := fun j ↦ (p.diag.obj ⟨j⟩)⟦n⟧
      have hWj : ∀ j : J, Function.Bijective
          (F.map : (G ⟶ W j) → (F.obj G ⟶ F.obj (W j))) := fun j ↦ by
        have hpj := p.prop_diag_obj ⟨j⟩
        rw [Functor.prop_rightShiftedHomBijectiveLocus_iff,
          F.isShiftedHomBijective_iff_forall_map_bijective] at hpj
        exact hpj n
      let cShift : Cocone (Discrete.functor W) :=
        (Cocone.precompose (Discrete.natIso fun ⟨j⟩ ↦ Iso.refl _).hom).obj
          ((shiftFunctor _ n).mapCocone p.cocone)
      have hcShift : IsColimit cShift :=
        (IsColimit.precomposeHomEquiv _ _).symm
          (isColimitOfPreserves (shiftFunctor _ n) p.isColimit)
      let eY : ∐ W ≅ Y⟦n⟧ := IsColimit.coconePointUniqueUpToIso (coproductIsCoproduct W) hcShift
      suffices hCop : Function.Bijective
          (F.map : (G ⟶ ∐ W) → (F.obj G ⟶ F.obj (∐ W))) by
        let e₁ : (G ⟶ ∐ W) ≃ (G ⟶ Y⟦n⟧) := Iso.homCongr (Iso.refl _) eY
        let e₂ : (F.obj G ⟶ F.obj (∐ W)) ≃ (F.obj G ⟶ F.obj (Y⟦n⟧)) :=
          Iso.homCongr (Iso.refl _) (F.mapIso eY)
        have htr : (F.map : (G ⟶ Y⟦n⟧) → (F.obj G ⟶ F.obj (Y⟦n⟧))) =
            e₂ ∘ F.map ∘ e₁.symm := by
          ext f
          simp [e₁, e₂, Iso.homCongr]
        rw [htr]
        exact e₂.bijective.comp (hCop.comp e₁.symm.bijective)
      let ΦK := DirectSum.toAddMonoid fun j : J ↦
        (Preadditive.rightComp G (Sigma.ι W j) : (G ⟶ W j) →+ (G ⟶ ∐ W))
      have hΦK : Function.Bijective ΦK := freeKProjective_coproductHomMap_bijective W
      let ΦD := DGDerivedCompare.coproductHomMap (F.obj G) (fun j ↦ F.obj (W j))
      have hΦD : Function.Bijective ΦD := hCompact J (fun j ↦ F.obj (W j))
      let eDS : (⨁ j : J, (G ⟶ W j)) ≃+ (⨁ j : J, (F.obj G ⟶ F.obj (W j))) :=
        { toFun := DirectSum.map fun j ↦ (F.mapAddHom : (G ⟶ W j) →+ (F.obj G ⟶ F.obj (W j)))
          invFun := DirectSum.map fun j ↦
            (AddEquiv.ofBijective (F.mapAddHom : (G ⟶ W j) →+ (F.obj G ⟶ F.obj (W j)))
              (hWj j)).symm.toAddMonoidHom
          left_inv := fun v ↦ by
            induction v using DirectSum.induction_on with
            | zero => simp
            | of j f =>
              simp only [DirectSum.map_of, AddEquiv.coe_toAddMonoidHom]
              congr 1
              exact (AddEquiv.ofBijective _ (hWj j)).left_inv f
            | add v₁ v₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
          right_inv := fun v ↦ by
            induction v using DirectSum.induction_on with
            | zero => simp
            | of j g =>
              simp only [DirectSum.map_of, AddEquiv.coe_toAddMonoidHom]
              congr 1
              exact (AddEquiv.ofBijective _ (hWj j)).right_inv g
            | add v₁ v₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
          map_add' := map_add _ }
      let ePres : (F.obj G ⟶ ∐ fun j ↦ F.obj (W j)) ≃ (F.obj G ⟶ F.obj (∐ W)) :=
        Iso.homCongr (Iso.refl _) (PreservesCoproduct.iso F W).symm
      have hsq : (F.map : (G ⟶ ∐ W) → (F.obj G ⟶ F.obj (∐ W))) ∘ ΦK =
          ePres ∘ ΦD ∘ eDS := by
        ext v
        induction v using DirectSum.induction_on with
        | zero => simp [ePres, Iso.homCongr]
        | of j f =>
          simp only [Function.comp_apply, ΦK, DirectSum.toAddMonoid_of, eDS, AddEquiv.coe_mk,
            Equiv.coe_fn_mk, DirectSum.map_of, Functor.mapAddHom_apply, ΦD,
            DGDerivedCompare.coproductHomMap_of, ePres, Iso.homCongr_apply, Iso.refl_inv,
            Category.id_comp, Iso.symm_hom, Category.assoc, PreservesCoproduct.iso_inv,
            sigmaComparison, Sigma.ι_comp_desc]
          exact F.map_comp f (Sigma.ι W j)
        | add v₁ v₂ h₁ h₂ =>
          have hePres : ∀ a b, ePres (a + b) = ePres a + ePres b := fun a b ↦ by
            simp [ePres, Iso.homCongr]
          simp only [Function.comp_apply, map_add, hePres] at h₁ h₂ ⊢; rw [F.map_add, h₁, h₂]
      have hR : Function.Bijective ((F.map : (G ⟶ ∐ W) → (F.obj G ⟶ F.obj (∐ W))) ∘ ΦK) := by
        rw [hsq]; exact ePres.bijective.comp (hΦD.comp eDS.bijective)
      exact (Function.Bijective.of_comp_iff F.map hΦK).mp hR⟩
  have hRightTop : F.rightShiftedHomBijectiveLocus G = ⊤ :=
    DGKProjective.eq_top_of_localizing_kProjective hΓ (F.rightShiftedHomBijectiveLocus G)
      ((Functor.prop_rightShiftedHomBijectiveLocus_iff F G G).mpr hHom)
  -- Step 2: For every `Y`, `F.leftShiftedHomBijectiveLocus Y` is closed under `Type u`-coproducts.
  have hLeftTop (Y : DGKProjective.KProjectiveCat hΓ) :
      F.leftShiftedHomBijectiveLocus Y = ⊤ := by
    have : ∀ J : Type u,
        (F.leftShiftedHomBijectiveLocus Y).IsClosedUnderColimitsOfShape (Discrete J) := fun J ↦
      ⟨by
        rintro Z ⟨p⟩
        rw [Functor.prop_leftShiftedHomBijectiveLocus_iff,
          F.isShiftedHomBijective_iff_forall_map_bijective]
        intro n
        let W : J → DGKProjective.KProjectiveCat hΓ := fun j ↦ p.diag.obj ⟨j⟩
        have hWj : ∀ j : J, Function.Bijective
            (F.map : (W j ⟶ Y⟦n⟧) → (F.obj (W j) ⟶ F.obj (Y⟦n⟧))) := fun j ↦ by
          have hpj := p.prop_diag_obj ⟨j⟩
          rw [Functor.prop_leftShiftedHomBijectiveLocus_iff,
            F.isShiftedHomBijective_iff_forall_map_bijective] at hpj
          exact hpj n
        let cW : Cocone (Discrete.functor W) :=
          (Cocone.precompose (Discrete.natIso fun ⟨j⟩ ↦ Iso.refl _).hom).obj p.cocone
        have hcW : IsColimit cW := (IsColimit.precomposeHomEquiv _ _).symm p.isColimit
        let eZ : ∐ W ≅ Z := IsColimit.coconePointUniqueUpToIso (coproductIsCoproduct W) hcW
        suffices hCop : Function.Bijective
            (F.map : (∐ W ⟶ Y⟦n⟧) → (F.obj (∐ W) ⟶ F.obj (Y⟦n⟧))) by
          let e₁ : (∐ W ⟶ Y⟦n⟧) ≃ (Z ⟶ Y⟦n⟧) := Iso.homCongr eZ (Iso.refl _)
          let e₂ : (F.obj (∐ W) ⟶ F.obj (Y⟦n⟧)) ≃ (F.obj Z ⟶ F.obj (Y⟦n⟧)) :=
            Iso.homCongr (F.mapIso eZ) (Iso.refl _)
          have htr : (F.map : (Z ⟶ Y⟦n⟧) → (F.obj Z ⟶ F.obj (Y⟦n⟧))) =
              e₂ ∘ F.map ∘ e₁.symm := by ext f; simp [e₁, e₂, Iso.homCongr]
          rw [htr]; exact e₂.bijective.comp (hCop.comp e₁.symm.bijective)
        let e₁ : (∐ W ⟶ Y⟦n⟧) ≃ (∀ j : J, W j ⟶ Y⟦n⟧) :=
          { toFun := fun f j ↦ Sigma.ι W j ≫ f, invFun := Sigma.desc
            left_inv := fun f ↦ Sigma.hom_ext _ _ fun j ↦ by simp
            right_inv := fun g ↦ funext fun j ↦ by simp }
        let e₂ : (F.obj (∐ W) ⟶ F.obj (Y⟦n⟧)) ≃ (∀ j : J, F.obj (W j) ⟶ F.obj (Y⟦n⟧)) :=
          { toFun := fun f j ↦ F.map (Sigma.ι W j) ≫ f
            invFun := fun g ↦ (PreservesCoproduct.iso F W).hom ≫ Sigma.desc g
            left_inv := fun f ↦ by
              dsimp only; symm; rw [← Iso.inv_comp_eq]
              exact Sigma.hom_ext _ _ fun j ↦ by
                simp [PreservesCoproduct.iso_inv, sigmaComparison]
            right_inv := fun g ↦ funext fun j ↦ by
              have hinv : Sigma.ι (fun k ↦ F.obj (W k)) j ≫ (PreservesCoproduct.iso F W).inv =
                  F.map (Sigma.ι W j) := by
                rw [PreservesCoproduct.iso_inv, sigmaComparison, Sigma.ι_comp_desc]
              have hι : F.map (Sigma.ι W j) ≫ (PreservesCoproduct.iso F W).hom =
                  Sigma.ι (fun k ↦ F.obj (W k)) j := by
                rw [← hinv, Category.assoc, Iso.inv_hom_id, Category.comp_id]
              dsimp only; rw [← Category.assoc, hι, Sigma.ι_comp_desc] }
        let ePi : (∀ j : J, W j ⟶ Y⟦n⟧) → (∀ j : J, F.obj (W j) ⟶ F.obj (Y⟦n⟧)) :=
          fun g j ↦ F.map (g j)
        have hePi : Function.Bijective ePi := by
          refine ⟨fun g₁ g₂ h ↦ funext fun j ↦ (hWj j).1 (congrFun h j),
            fun h ↦ ⟨fun j ↦ ((Equiv.ofBijective _ (hWj j)).symm (h j)),
              funext fun j ↦ (Equiv.ofBijective _ (hWj j)).right_inv (h j)⟩⟩
        have hcomp : (F.map : (∐ W ⟶ Y⟦n⟧) → (F.obj (∐ W) ⟶ F.obj (Y⟦n⟧))) =
            e₂.symm ∘ ePi ∘ e₁ := by
          ext f; apply e₂.injective; funext j
          simp only [Function.comp_apply, Equiv.apply_symm_apply]
          change F.map (Sigma.ι W j) ≫ F.map f = F.map (Sigma.ι W j ≫ f); rw [F.map_comp]
        rw [hcomp]; exact e₂.symm.bijective.comp (hePi.comp e₁.bijective)⟩
    have hG : F.leftShiftedHomBijectiveLocus Y G := by
      have hGY : F.rightShiftedHomBijectiveLocus G Y := by rw [hRightTop]; trivial
      exact (Functor.prop_leftShiftedHomBijectiveLocus_iff F Y G).mpr
        ((Functor.prop_rightShiftedHomBijectiveLocus_iff F G Y).mp hGY)
    exact DGKProjective.eq_top_of_localizing_kProjective hΓ (F.leftShiftedHomBijectiveLocus Y) hG
  have hMapBij (A₁ A₂ : DGKProjective.KProjectiveCat hΓ) :
      Function.Bijective (F.map : (A₁ ⟶ A₂) → (F.obj A₁ ⟶ F.obj A₂)) := by
    have hA : F.leftShiftedHomBijectiveLocus A₂ A₁ := by rw [hLeftTop A₂]; trivial
    exact ((Functor.prop_leftShiftedHomBijectiveLocus_iff F A₂ A₁).mp hA).map_bijective
  have : F.Full := ⟨fun {A₁ A₂} ↦ (hMapBij A₁ A₂).2⟩
  have : F.Faithful := ⟨fun {A₁ A₂} ↦ (hMapBij A₁ A₂).1⟩
  -- Step 3: `F.essImage` is a localizing subcategory containing `F.obj G`, hence `C[0]`, hence `⊤`.
  have : F.essImage.ContainsZero :=
    ⟨F.obj 0, F.map_isZero (Limits.isZero_zero _), F.obj_mem_essImage 0⟩
  have : F.essImage.IsStableUnderShift ℤ :=
    ⟨fun n ↦ ⟨fun Y ⟨A, ⟨eA⟩⟩ ↦
      ⟨A⟦n⟧, ⟨(F.commShiftIso n).app A ≪≫ (shiftFunctor _ n).mapIso eA⟩⟩⟩⟩
  have : F.essImage.IsTriangulatedClosed₂ :=
    ObjectProperty.IsTriangulatedClosed₂.mk' fun T hT ⟨A₁, ⟨e₁⟩⟩ ⟨A₃, ⟨e₃⟩⟩ ↦ by
      let e₃' : F.obj (A₃⟦(-1 : ℤ)⟧) ≅ T.invRotate.obj₁ :=
        (F.commShiftIso (-1 : ℤ)).app A₃ ≪≫ (shiftFunctor _ (-1 : ℤ)).mapIso e₃
      let e₁' : F.obj A₁ ≅ T.invRotate.obj₂ := e₁
      let h_mor : F.obj (A₃⟦(-1 : ℤ)⟧) ⟶ F.obj A₁ := e₃'.hom ≫ T.invRotate.mor₁ ≫ e₁'.inv
      obtain ⟨g, hg⟩ := F.map_surjective h_mor
      obtain ⟨A₂, u, v, hT'⟩ := distinguished_cocone_triangle g
      let eIso := Pretriangulated.isoTriangleOfIso₁₂ _ _ (F.map_distinguished _ hT')
        (inv_rot_of_distTriang T hT) e₃' e₁' (by
          dsimp only [Functor.mapTriangle_obj, Triangle.mk_mor₁]
          rw [hg]; dsimp only [h_mor]; rw [Category.assoc, Category.assoc, Iso.inv_hom_id,
            Category.comp_id])
      exact ⟨A₂, ⟨⟨eIso.hom.hom₃, eIso.inv.hom₃,
        congrArg TriangleMorphism.hom₃ eIso.hom_inv_id,
        congrArg TriangleMorphism.hom₃ eIso.inv_hom_id⟩⟩⟩
  have : F.essImage.IsTriangulated := ⟨⟩
  have : ∀ J : Type u, F.essImage.IsClosedUnderColimitsOfShape (Discrete J) := fun J ↦
    ⟨by
      rintro Y ⟨p⟩
      choose A eA using fun j : J ↦ p.prop_diag_obj ⟨j⟩
      let eDiag : Discrete.functor A ⋙ F ≅ p.diag := Discrete.natIso fun ⟨j⟩ ↦ (eA j).some
      have hcF : IsColimit ((Cocone.precompose eDiag.inv).obj
          (F.mapCocone (colimit.cocone (Discrete.functor A)))) :=
        (IsColimit.precomposeInvEquiv eDiag _).symm
          (isColimitOfPreserves F (colimit.isColimit (Discrete.functor A)))
      exact ⟨∐ A, ⟨IsColimit.coconePointUniqueUpToIso hcF p.isColimit⟩⟩⟩
  have : F.essImage.IsClosedUnderColimitsOfShape (Discrete ℕ) :=
    .of_equivalence (Discrete.equivalence Equiv.ulift.{u})
  have : F.essImage.IsStableUnderRetracts :=
    F.essImage.isStableUnderRetracts_of_isClosedUnderCoproducts_nat
  have hEnv : (ObjectProperty.singleton (F.obj G)).triangEnvelope ≤ F.essImage :=
    (ObjectProperty.triangEnvelope_le_iff _).mpr fun Y hY ↦ by
      obtain rfl := (ObjectProperty.singleton_iff _ Y).mp hY; exact F.obj_mem_essImage G
  have hReg : F.essImage ((DerivedCategory.singleFunctor (ModuleCat.{u} C) 0).obj
      (ModuleCat.of C C)) := hEnv _ hGen
  have hEssTop : F.essImage = ⊤ :=
    DGDerivedCompare.eq_top_of_localizing_derived C F.essImage hReg
  have : F.EssSurj := ⟨fun Y ↦ hEssTop.symm ▸ (trivial : (⊤ : ObjectProperty _) Y)⟩
  exact {}

end KellerCriterion

end TauCeti.DGKeller
