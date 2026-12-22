module

public import PaperLib.RepresentationTheory.GrothendieckGroup.ProjectiveIdeal.Basic
public import TauCeti.Algebra.Category.ModuleCat.CartanMap.ExtEuler
public import TauCeti.RepresentationTheory.GrothendieckGroup.Cartan.Basic

import PaperLib.RepresentationTheory.GrothendieckGroup.ProjectiveIdeal.Induction
import Mathlib.RepresentationTheory.Maschke
import TauCeti.Algebra.Module.ProjectiveCover.Existence
import TauCeti.Algebra.Module.ProjectiveCover.Simple
import TauCeti.Algebra.MonoidAlgebra.LocalRing
import TauCeti.RepresentationTheory.GrothendieckGroup.Artinian
import TauCeti.RepresentationTheory.GrothendieckGroup.EulerDuality
import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.Artin
import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.PGroup
import TauCeti.RepresentationTheory.Induction.Artin.Modular
import TauCeti.RingTheory.Semisimple.Schur

/-!
# Modular Artin Annihilation, Cartan Injectivity, and Sharp `p`-Group Non-Surjectivity

For a field `k` of arbitrary characteristic and a finite group `G`, this module builds on
`PaperLib.RepresentationTheory.GrothendieckGroup.ProjectiveIdeal.Basic` and
`PaperLib.RepresentationTheory.GrothendieckGroup.ProjectiveIdeal.Induction` to establish:

1. **Maschke bijectivity and characteristic-free Artin `|G|`-annihilation**: when `|G|` is
   invertible in `k`, `cartanMap k[G]` is a `G₀(k[G])`-linear isomorphism (`cartanLinearEquivK0`)
   and `cartanIdealK0 k G = ⊤`. Over every field `k`, modular Artin induction yields
   `Nat.card G • 1 ∈ cartanIdealK0 k G` and `Nat.card G • x ∈ (cartanMap k[G]).range`.
2. **Cartan determinant divisibility, unconditional injectivity, and Hom-Euler nondegeneracy**:
   `det C ∣ |G| ^ |I|`, `det C ≠ 0`, `Function.Injective (cartanMap k[G])`, and nondegeneracy of
   `projectiveExtEuler k k[G]` over every field `k`.
3. **Sharp modular non-surjectivity**: for a finite commutative `p`-group `Q` in characteristic
   `p`, `cartanIdealK0 k Q = Ideal.span {Nat.card Q}`; in particular, on
   `ULift (Multiplicative (ZMod p))`, `1 ∉ cartanIdealK0` and `cartanMap` is not surjective.

## Main declarations

- `TauCeti.cartanMap_groupAlgebra_bijective_of_neZero_natCard`, `TauCeti.cartanLinearEquivK0`,
  `TauCeti.cartanIdealK0_eq_top_of_neZero_natCard`,
  `TauCeti.indK0_mem_cartanIdealK0_of_neZero_natCard`,
  `TauCeti.natCard_nsmul_one_mem_cartanIdealK0`, `TauCeti.natCard_nsmul_mem_range_cartanMap`
- `TauCeti.det_cartanMatrix_dvd_natCard_pow`, `TauCeti.det_cartanMatrix_ne_zero`,
  `TauCeti.cartanMap_groupAlgebra_injective`,
  `TauCeti.projectiveExtEuler_groupAlgebra_nondegenerate`,
  `TauCeti.projectiveExtEuler_groupAlgebra_flip_injective`
- `TauCeti.cartanIdealK0_eq_span_natCard_of_isPGroup`,
  `TauCeti.one_notMem_cartanIdealK0_of_isPGroup`,
  `TauCeti.cartanIdealK0_multiplicative_zmod_eq_span`,
  `TauCeti.one_notMem_cartanIdealK0_multiplicative_zmod`,
  `TauCeti.not_surjective_cartanMap_multiplicative_zmod`
-/
public section

open CategoryTheory
open scoped MonoidAlgebra

namespace TauCeti

universe u v

/-! ### 1. Modular Artin annihilation of `coker(cartanMap)` and unconditional injectivity -/

section ArtinAnnihilationAndInjectivity

variable {k G : Type u} [Field k] [Group G] [Finite G]

omit [Finite G] in
/-- **Maschke bijectivity of the Cartan map**: when `|G|` is invertible in `k`, `k[G]` is
semisimple and `cartanMap k[G]` is bijective. -/
theorem cartanMap_groupAlgebra_bijective_of_neZero_natCard [NeZero (Nat.card G : k)] :
    Function.Bijective (cartanMap k[G]) :=
  cartanMap_bijective_of_isSemisimpleRing k[G]

variable (k G) in
/-- When `|G|` is nonzero in `k`, `cartanLinearMapK0` is an isomorphism of `G₀(k[G])`-modules. -/
noncomputable def cartanLinearEquivK0 [NeZero (Nat.card G : k)] :
    ExactK0.{u} (finiteProjectiveModulesExactStructure k[G]) ≃ₗ[
      ExactK0.{u} (finiteModulesExactStructure k[G])]
      ExactK0.{u} (finiteModulesExactStructure k[G]) :=
  LinearEquiv.ofBijective (cartanLinearMapK0 k G) (by
    rw [coe_cartanLinearMapK0]
    exact cartanMap_groupAlgebra_bijective_of_neZero_natCard)

/-- Forward evaluation of `TauCeti.cartanLinearEquivK0` agrees with `TauCeti.cartanMap k[G]`. -/
@[simp, grind =]
theorem cartanLinearEquivK0_apply [NeZero (Nat.card G : k)]
    (u : ExactK0.{u} (finiteProjectiveModulesExactStructure k[G])) :
    cartanLinearEquivK0 k G u = cartanMap k[G] u :=
  cartanLinearMapK0_def k G u

/-- Applying `TauCeti.cartanMap k[G]` after `(cartanLinearEquivK0 k G).symm` is the identity. -/
@[simp, grind =]
theorem cartanMap_cartanLinearEquivK0_symm [NeZero (Nat.card G : k)]
    (x : ExactK0.{u} (finiteModulesExactStructure k[G])) :
    cartanMap k[G] ((cartanLinearEquivK0 k G).symm x) = x := by
  rw [← cartanLinearEquivK0_apply, (cartanLinearEquivK0 k G).apply_symm_apply]

/-- When `|G|` is nonzero in `k`, the Cartan ideal fills all of `G₀(k[G])`. -/
@[simp, grind =]
theorem cartanIdealK0_eq_top_of_neZero_natCard [NeZero (Nat.card G : k)] :
    cartanIdealK0 k G = ⊤ :=
  (Ideal.eq_top_iff_one _).mpr <| mem_cartanIdealK0_iff.mpr <|
    cartanMap_groupAlgebra_bijective_of_neZero_natCard.surjective 1

/-- **Induction from a subgroup of coprime order lands in the Cartan ideal**: over any field `k`,
if `D ≤ G` satisfies `[NeZero (Nat.card D : k)]`, then `indK0 k D y ∈ cartanIdealK0 k G` for all
`y : G₀(k[D])`. -/
theorem indK0_mem_cartanIdealK0_of_neZero_natCard (D : Subgroup G) [NeZero (Nat.card D : k)]
    (y : ExactK0.{u} (finiteModulesExactStructure k[D])) :
    indK0 k D y ∈ cartanIdealK0 k G := by
  rw [mem_cartanIdealK0_iff]
  obtain ⟨w, rfl⟩ := (cartanMap_groupAlgebra_bijective_of_neZero_natCard (k := k) (G := D)).2 y
  exact ⟨projIndK0 k D w, cartanMap_projIndK0 k D w⟩

/-- **Artin annihilation of the identity in `coker(cartanMap k[G])`**: over every field `k` of
arbitrary characteristic, `Nat.card G • 1` belongs to `cartanIdealK0 k G`. -/
theorem natCard_nsmul_one_mem_cartanIdealK0 :
    Nat.card G • (1 : ExactK0.{u} (finiteModulesExactStructure k[G])) ∈ cartanIdealK0 k G := by
  rcases CharP.exists' k with hchar0 | ⟨p, hp, hcharp⟩
  · have : NeZero (Nat.card G : k) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
    rw [cartanIdealK0_eq_top_of_neZero_natCard]; exact Submodule.mem_top
  · obtain ⟨a, ha⟩ := exists_linearCombination_indK0_resK0_eq_sum_artinCoeff (k := k) (G := G) p
    rw [(natCard_nsmul_eq_sum_artinCoeff_indK0_resK0 k G 1).trans (ha 1).symm,
      Finsupp.linearCombination_apply]
    refine Submodule.sum_mem (cartanIdealK0 k G) fun D _ ↦ ?_
    have : NeZero (Nat.card D.val : k) :=
      ⟨(CharP.cast_eq_zero_iff k p (Nat.card D.val)).not.mpr D.property.2⟩
    exact (cartanIdealK0 k G).toAddSubgroup.zsmul_mem
      (indK0_mem_cartanIdealK0_of_neZero_natCard D.val _) (a D)

/-- **Characteristic-free `|G|`-annihilation of `coker(cartanMap k[G])`**: over every field `k`
and for every virtual class `x : G₀(k[G])`, `Nat.card G • x` lies in `(cartanMap k[G]).range`. -/
theorem natCard_nsmul_mem_range_cartanMap (x : ExactK0.{u} (finiteModulesExactStructure k[G])) :
    Nat.card G • x ∈ (cartanMap k[G]).range := by
  rw [← mem_cartanIdealK0_iff]
  have hx : Nat.card G • x = x * (Nat.card G • 1) := by rw [mul_smul_comm, mul_one]
  rw [hx]
  exact (cartanIdealK0 k G).mul_mem_left x natCard_nsmul_one_mem_cartanIdealK0

/-- **Cartan determinant divisibility for finite group algebras**: over every field `k`, for any
exhaustive pairwise-nonisomorphic families of indecomposable projectives `P` and simples `S` of
`k[G]` indexed by `I`, `det C` divides `|G| ^ |I|` in `ℤ`. -/
theorem det_cartanMatrix_dvd_natCard_pow [IsArtinianRing k[G]] {I : Type v} [Fintype I]
    [DecidableEq I]
    (P : I → (finiteProjectiveModules k[G]).FullSubcategory)
    (S : I → FGModuleCat.{u} k[G]) [∀ i, IsSimpleModule k[G] (S i)]
    (hind : ∀ i, IsIndecomposableModule k[G] (P i).obj)
    (hPnoniso : Pairwise fun i j ↦ IsEmpty (↥(P i).obj ≃ₗ[k[G]] ↥(P j).obj))
    (hPexhaustive : IsExhaustiveIndecomposableProjectiveFamily P)
    (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[k[G]] S j))
    (hSexhaustive : IsExhaustiveSimpleFamily S) :
    (cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive).det ∣
      (Nat.card G : ℤ) ^ Fintype.card I := by
  let bP := indecomposableProjectiveClassBasis P hind hPnoniso hPexhaustive
  let bS := simpleClassBasis S hSnoniso hSexhaustive
  choose u hu using fun j : I ↦ natCard_nsmul_mem_range_cartanMap (k := k) (G := G) (bS j)
  let L := bS.constr ℤ u
  have hCL : (cartanMap k[G]).toIntLinearMap.comp L = (Nat.card G : ℤ) • LinearMap.id :=
    bS.ext fun j ↦ by simp [L, hu j]
  have hmat := congrArg (LinearMap.toMatrix bS bS) hCL
  rw [LinearMap.toMatrix_comp bS bP bS, ← cartanMatrix_eq_toMatrix, map_smul,
    LinearMap.toMatrix_id] at hmat
  have hdet := congrArg Matrix.det hmat
  rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one] at hdet
  exact ⟨(LinearMap.toMatrix bS bP L).det, hdet.symm⟩

/-- **Nonvanishing of the Cartan determinant of a finite group algebra** over every field `k`. -/
theorem det_cartanMatrix_ne_zero [IsArtinianRing k[G]] {I : Type v} [Fintype I] [DecidableEq I]
    (P : I → (finiteProjectiveModules k[G]).FullSubcategory)
    (S : I → FGModuleCat.{u} k[G]) [∀ i, IsSimpleModule k[G] (S i)]
    (hind : ∀ i, IsIndecomposableModule k[G] (P i).obj)
    (hPnoniso : Pairwise fun i j ↦ IsEmpty (↥(P i).obj ≃ₗ[k[G]] ↥(P j).obj))
    (hPexhaustive : IsExhaustiveIndecomposableProjectiveFamily P)
    (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[k[G]] S j))
    (hSexhaustive : IsExhaustiveSimpleFamily S) :
    (cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive).det ≠ 0 := by
  intro hzero
  have hdvd := det_cartanMatrix_dvd_natCard_pow P S hind hPnoniso hPexhaustive hSnoniso
    hSexhaustive
  rw [hzero, zero_dvd_iff] at hdvd
  exact pow_ne_zero _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne') hdvd

private theorem exists_exhaustiveProjectiveCoverSystem (A : Type u) [Ring A] [Algebra k A]
    [Module.Finite k A] :
    let _ : IsArtinianRing A := IsArtinianRing.of_finite k A
    ∃ (n : ℕ) (P : Fin n → (finiteProjectiveModules A).FullSubcategory)
      (S : Fin n → FGModuleCat.{u} A) (_ : ∀ i, IsSimpleModule A (S i))
      (f : ∀ i, (P i).obj →ₗ[A] (S i).obj),
      (∀ i, IsIndecomposableModule A (P i).obj) ∧
      (Pairwise fun i j ↦ IsEmpty (↥(P i).obj ≃ₗ[A] ↥(P j).obj)) ∧
      IsExhaustiveIndecomposableProjectiveFamily P ∧
      (Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[A] S j)) ∧
      IsExhaustiveSimpleFamily S ∧
      (∀ i, IsProjectiveCover (f i)) := by
  let : IsArtinianRing A := IsArtinianRing.of_finite k A
  obtain ⟨n, S, hS, hSnoniso, hSexhaustive⟩ := exists_isExhaustiveSimpleFamily A
  let : ∀ i, IsSimpleModule A (S i) := hS
  choose Psub hcov using fun i : Fin n ↦ exists_isProjectiveCover_of_finite k A (S i).obj
  let P : Fin n → (finiteProjectiveModules A).FullSubcategory := fun i ↦
    have : Module.Finite A (S i).obj := (ModuleCat.isFG_iff (S i).obj).mp (S i).property
    ⟨ModuleCat.of A ↥(Psub i),
      finiteProjectiveModules_iff.mpr ⟨(hcov i).finite, (hcov i).projective⟩⟩
  let π : ∀ i, (P i).obj ⟶ (S i).obj := fun i ↦
    ModuleCat.ofHom (Finsupp.linearCombination A id ∘ₗ (Psub i).subtype)
  have hcov' : ∀ i, IsProjectiveCover (π i).hom := fun i ↦
    ⟨(finiteProjectiveModules_iff.mp (P i).property).2, (hcov i).surjective,
      (hcov i).isSuperfluous_ker⟩
  have hind : ∀ i, IsIndecomposableModule A (P i).obj := fun i ↦ (hcov' i).isIndecomposableModule
  have hPnoniso : Pairwise fun i j ↦ IsEmpty (↥(P i).obj ≃ₗ[A] ↥(P j).obj) := by
    intro i j hij
    refine ⟨fun e ↦ ?_⟩
    let : Module k (S i).obj := Module.restrictScalars k A (S i).obj
    have : IsScalarTower k A (S i).obj := IsScalarTower.restrictScalars k A (S i).obj
    have : Module.Finite A (S i).obj := (ModuleCat.isFG_iff (S i).obj).mp (S i).property
    have : Module.Finite k (S i).obj := Module.Finite.trans A (S i).obj
    have hpos : 0 < Module.finrank k (Module.End A (S i).obj) :=
      finrank_end_pos (k := k) (A := A) (S := (S i).obj)
    have hi : Module.finrank k ((P i).obj →ₗ[A] (S i).obj) =
        Module.finrank k (Module.End A (S i).obj) :=
      (hcov' i).finrank_linearMap_eq_finrank_end (k := k) (LinearEquiv.refl A (S i).obj)
    have hj : Module.finrank k ((P j).obj →ₗ[A] (S i).obj) = 0 :=
      (hcov' j).finrank_linearMap_eq_zero (k := k) (hSnoniso hij)
    have heq : Module.finrank k ((P i).obj →ₗ[A] (S i).obj) =
        Module.finrank k ((P j).obj →ₗ[A] (S i).obj) :=
      (LinearEquiv.congrLeft (S i).obj k e).finrank_eq
    omega
  have hPexhaustive : IsExhaustiveIndecomposableProjectiveFamily P := by
    rw [isExhaustiveIndecomposableProjectiveFamily_iff]
    intro X hX
    have hfin : IsFiniteLength A X.obj :=
      isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩
    have hhead : IsSimpleModule A (X.obj ⧸ Ring.jacobson A • (⊤ : Submodule A X.obj)) :=
      hX.isSimpleModule_quotient_jacobson_smul_top hfin
    obtain ⟨i, ⟨eS⟩⟩ := (isExhaustiveSimpleFamily_iff S).mp hSexhaustive
      (FGModuleCat.of A (X.obj ⧸ Ring.jacobson A • (⊤ : Submodule A X.obj))) hhead
    have hmkQ : IsProjectiveCover (Ring.jacobson A • (⊤ : Submodule A X.obj)).mkQ :=
      isProjectiveCover_mkQ_smul_top_of_isNilpotent IsSemiprimaryRing.isNilpotent
    have heS_ker : IsSuperfluous (LinearMap.ker eS.toLinearMap) := by
      rw [LinearEquiv.ker]; exact isSuperfluous_bot
    obtain ⟨eP, -⟩ := (hmkQ.comp eS.surjective heS_ker).exists_linearEquiv (hcov' i)
    exact ⟨i, ⟨eP⟩⟩
  exact ⟨n, P, S, hS, fun i ↦ (π i).hom, hind, hPnoniso, hPexhaustive, hSnoniso, hSexhaustive,
    hcov'⟩

private theorem matrix_mul_comm_of_mul_eq_smul_one {n : ℕ} {C M : Matrix (Fin n) (Fin n) ℤ} {d : ℤ}
    (hCdet : C.det ≠ 0) (hCM : C * M = d • (1 : Matrix (Fin n) (Fin n) ℤ)) :
    M * C = d • (1 : Matrix (Fin n) (Fin n) ℤ) := by
  have hM : C.det • M = d • C.adjugate := by
    calc C.det • M = (C.adjugate * C) * M := by rw [Matrix.adjugate_mul, Matrix.smul_mul, one_mul]
      _ = d • C.adjugate := by rw [Matrix.mul_assoc, hCM, Matrix.mul_smul, mul_one]
  refine smul_right_injective (Matrix (Fin n) (Fin n) ℤ) hCdet ?_
  calc C.det • (M * C) = (C.det • M) * C := (Matrix.smul_mul _ _ _).symm
    _ = C.det • (d • 1) := by rw [hM, Matrix.smul_mul, Matrix.adjugate_mul, smul_comm]

/-- **Unconditional injectivity of the Cartan map of a finite group algebra**: over every field `k`
(of arbitrary characteristic `0` or `p`), `cartanMap k[G] : K₀(proj k[G]) →+ G₀(k[G])` is
injective. -/
theorem cartanMap_groupAlgebra_injective : Function.Injective (cartanMap k[G]) := by
  let : IsArtinianRing k[G] := IsArtinianRing.of_finite k k[G]
  obtain ⟨n, P, S, hS, _, hind, hPnoniso, hPexhaustive, hSnoniso, hSexhaustive, _⟩ :=
    exists_exhaustiveProjectiveCoverSystem (k := k) k[G]
  let : ∀ i, IsSimpleModule k[G] (S i) := hS
  let bP := indecomposableProjectiveClassBasis P hind hPnoniso hPexhaustive
  let bS := simpleClassBasis S hSnoniso hSexhaustive
  let C := cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive
  have hCdet : C.det ≠ 0 :=
    det_cartanMatrix_ne_zero P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive
  choose u hu using fun j : Fin n ↦ natCard_nsmul_mem_range_cartanMap (k := k) (G := G) (bS j)
  let L := bS.constr ℤ u
  have hCL : (cartanMap k[G]).toIntLinearMap.comp L = (Nat.card G : ℤ) • LinearMap.id :=
    bS.ext fun j ↦ by simp [L, hu j]
  let M := LinearMap.toMatrix bS bP L
  have hCM : C * M = (Nat.card G : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
    have hmat := congrArg (LinearMap.toMatrix bS bS) hCL
    rwa [LinearMap.toMatrix_comp bS bP bS, ← cartanMatrix_eq_toMatrix, map_smul,
      LinearMap.toMatrix_id] at hmat
  have hLC : L.comp (cartanMap k[G]).toIntLinearMap = (Nat.card G : ℤ) • LinearMap.id :=
    (LinearMap.toMatrix bP bP).injective (by
      rw [LinearMap.toMatrix_comp bP bS bP, ← cartanMatrix_eq_toMatrix,
        matrix_mul_comm_of_mul_eq_smul_one hCdet hCM, map_smul, LinearMap.toMatrix_id])
  have hd_ne : (Nat.card G : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [← AddMonoidHom.ker_eq_bot_iff]
  refine (AddSubgroup.eq_bot_iff_forall _).mpr fun v hv ↦ bP.repr.injective (Finsupp.ext fun i ↦ ?_)
  have hv0 : L ((cartanMap k[G]).toIntLinearMap v) = 0 := by
    change L (cartanMap k[G] v) = 0; rw [AddMonoidHom.mem_ker.mp hv, map_zero]
  have hsmul : (Nat.card G : ℤ) • v = 0 := by simpa using (LinearMap.congr_fun hLC v).symm.trans hv0
  have hi := congrArg (fun f : Fin n →₀ ℤ ↦ f i) (bP.repr.map_smul (Nat.card G : ℤ) v)
  rw [hsmul, map_zero, zero_apply, smul_apply, smul_eq_mul] at hi
  simpa [zero_apply] using (mul_eq_zero.mp hi.symm).resolve_left hd_ne

/-- **Nondegeneracy of `projectiveExtEuler` on `k[G]`** over every field `k`: both left and right
radicals of `projectiveExtEuler k k[G] : K₀(proj k[G]) × G₀(k[G]) → ℤ` vanish. -/
theorem projectiveExtEuler_groupAlgebra_nondegenerate :
    (projectiveExtEuler k k[G]).Nondegenerate := by
  let : IsArtinianRing k[G] := IsArtinianRing.of_finite k k[G]
  obtain ⟨_, P, S, hS, _, hind, hPnoniso, hPexhaustive, hSnoniso, hSexhaustive, hcov⟩ :=
    exists_exhaustiveProjectiveCoverSystem (k := k) k[G]
  let : ∀ i, IsSimpleModule k[G] (S i) := hS
  exact projectiveExtEuler_nondegenerate P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive hcov

/-- Right-separating injectivity of the flipped Hom-Euler pairing on `G₀(k[G])`. -/
theorem projectiveExtEuler_groupAlgebra_flip_injective :
    Function.Injective (projectiveExtEuler k k[G]).flip := by
  rw [← LinearMap.ker_eq_bot, ← LinearMap.separatingRight_iff_flip_ker_eq_bot]
  exact projectiveExtEuler_groupAlgebra_nondegenerate.2

end ArtinAnnihilationAndInjectivity

/-! ### 2. Sharp modular non-surjectivity on finite commutative `p`-groups and `ZMod p` -/

section ModularNonSurjectivity

/-- For a finite commutative `p`-group `Q` over a field `k` of characteristic `p`, the Cartan
ideal `cartanIdealK0 k Q` is generated by `(Nat.card Q : G₀(k[Q]))`. -/
theorem cartanIdealK0_eq_span_natCard_of_isPGroup {k Q : Type u} [Field k] [CommGroup Q]
    [Finite Q] (p : ℕ) [Fact p.Prime] [CharP k p] (hQ : IsPGroup p Q) :
    cartanIdealK0 k Q =
      Ideal.span {(Nat.card Q : ExactK0.{u} (finiteModulesExactStructure k[Q]))} := by
  have hp_not_unit : ¬ IsUnit (p : k) := by rw [CharP.cast_eq_zero k p]; exact not_isUnit_zero
  have : IsLocalRing k[Q] := TauCeti.MonoidAlgebra.isLocalRing_of_isPGroup hp_not_unit hQ
  let : IsArtinianRing k[Q] := IsArtinianRing.of_finite k k[Q]
  have hspan := span_range_exactK0_of_eq_top (fun _ : Unit ↦ groupAlgebraRegularProjObj k Q)
    (isExhaustiveIndecomposableProjectiveFamily_of_isLocalRing _
      (eqToIso (groupAlgebraRegularProjObj_obj (k := k) (G := Q))).toLinearEquiv)
  have hreg : cartanMap k[Q] (ExactK0.of.{u} (groupAlgebraRegularProjObj k Q)) =
      (Nat.card Q : ExactK0.{u} (finiteModulesExactStructure k[Q])) := by
    have htriv := eq_finrankK0_smul_trivial_of_isPGroup (k := k) (G := Q) p hQ
      (cartanMap k[Q] (ExactK0.of.{u} (groupAlgebraRegularProjObj k Q)))
    rw [← exactK0_one_eq_of_trivial] at htriv
    let Vreg : FDRep k Q := FDRep.of (_root_.Representation.leftRegular k Q)
    have : Module.Finite k[Q] (_root_.Representation.asModule Vreg.ρ) :=
      Module.Finite.of_restrictScalars_finite k k[Q] _
    have hRegIso : (⟨(groupAlgebraRegularProjObj k Q).obj,
        (ModuleCat.isFG_iff _).mpr
          (finiteProjectiveModules_iff.mp (groupAlgebraRegularProjObj k Q).property).1⟩ :
          FGModuleCat.{u} k[Q]) ≅
        FGModuleCat.of k[Q] (_root_.Representation.asModule Vreg.ρ) :=
      (ModuleCat.isFG k[Q]).isoMk
        (eqToIso (groupAlgebraRegularProjObj_obj (k := k) (G := Q)) ≪≫
          _root_.Representation.ofMulActionSelfAsModuleEquiv.symm.toModuleIso)
    have hfk : finrankK0 k k[Q]
        (cartanMap k[Q] (ExactK0.of.{u} (groupAlgebraRegularProjObj k Q))) = Nat.card Q := by
      rw [cartanMap_of, ExactK0.of_congr hRegIso, ← fdRepK0RingEquiv_of Vreg,
        finrankK0_fdRepK0RingEquiv_of]
      exact congrArg Nat.cast (Module.finrank_eq_nat_card_basis (MonoidAlgebra.basis Q k))
    rw [htriv, hfk, natCast_zsmul, nsmul_one]
  refine le_antisymm (fun x hx ↦ ?_) ?_
  · obtain ⟨u, rfl⟩ := mem_cartanIdealK0_iff.mp hx
    have hu : u ∈ Submodule.span ℤ
        (Set.range fun _ : Unit ↦ ExactK0.of.{u} (groupAlgebraRegularProjObj k Q)) := by
      rw [hspan]; exact Submodule.mem_top
    rw [Set.range_const, Submodule.mem_span_singleton] at hu
    obtain ⟨m, rfl⟩ := hu
    exact Ideal.mem_span_singleton.mpr ⟨m, by rw [map_zsmul, hreg, zsmul_eq_mul, mul_comm]⟩
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, mem_cartanIdealK0_iff]
    exact ⟨ExactK0.of.{u} (groupAlgebraRegularProjObj k Q), hreg⟩

/-- For a nontrivial finite commutative `p`-group `Q` over a field `k` of characteristic `p`,
`(1 : G₀(k[Q])) ∉ cartanIdealK0 k Q`. -/
theorem one_notMem_cartanIdealK0_of_isPGroup {k Q : Type u} [Field k] [CommGroup Q] [Finite Q]
    [Nontrivial Q] (p : ℕ) [Fact p.Prime] [CharP k p] (hQ : IsPGroup p Q) :
    (1 : ExactK0.{u} (finiteModulesExactStructure k[Q])) ∉ cartanIdealK0 k Q := by
  rw [cartanIdealK0_eq_span_natCard_of_isPGroup p hQ, Ideal.mem_span_singleton]
  rintro ⟨y, hy⟩
  have hdim := congrArg (finrankK0 k k[Q]) hy
  rw [finrankK0_one, ← nsmul_one (Nat.card Q), smul_mul_assoc, one_mul, map_nsmul,
    nsmul_eq_mul] at hdim
  have hgt : 1 < Nat.card Q := Finite.one_lt_card
  rcases Int.isUnit_iff.mp (.of_mul_eq_one _ hdim.symm) with h1 | hneg1 <;> omega

/-- For `G = ULift.{u} (Multiplicative (ZMod p))` in characteristic `p`, the Cartan ideal of
`G₀(k[G])` is the principal ideal generated by `p`. -/
theorem cartanIdealK0_multiplicative_zmod_eq_span (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] :
    cartanIdealK0 k (ULift.{u} (Multiplicative (ZMod p))) =
      Ideal.span
        {(p : ExactK0.{u} (finiteModulesExactStructure k[ULift.{u} (Multiplicative (ZMod p))]))} :=
  by
  have hcard : Nat.card (ULift.{u} (Multiplicative (ZMod p))) = p := by
    rw [Nat.card_ulift, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  rw [cartanIdealK0_eq_span_natCard_of_isPGroup (k := k) p
    (IsPGroup.of_card (n := 1) (by rw [hcard, pow_one])), hcard]

/-- **Sharp modular witness (`1 ∉ cartanIdealK0`)**: for `G = ULift.{u} (Multiplicative (ZMod p))`
over a field `k` of characteristic `p`, `(1 : G₀(k[G])) ∉ cartanIdealK0 k G`. -/
theorem one_notMem_cartanIdealK0_multiplicative_zmod (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] :
    (1 : ExactK0.{u} (finiteModulesExactStructure k[ULift.{u} (Multiplicative (ZMod p))])) ∉
      cartanIdealK0 k (ULift.{u} (Multiplicative (ZMod p))) := by
  have hcard : Nat.card (ULift.{u} (Multiplicative (ZMod p))) = p := by
    rw [Nat.card_ulift, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have : Nontrivial (ULift.{u} (Multiplicative (ZMod p))) :=
    Equiv.nontrivial (Equiv.ulift.trans Multiplicative.toAdd)
  exact one_notMem_cartanIdealK0_of_isPGroup p (IsPGroup.of_card (n := 1) (by rw [hcard, pow_one]))

/-- **Sharp modular non-surjectivity of `cartanMap`**: for `G = ULift.{u} (Multiplicative (ZMod p))`
over a field `k` of characteristic `p`, `cartanMap k[G]` is not surjective. -/
theorem not_surjective_cartanMap_multiplicative_zmod (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] :
    ¬ Function.Surjective (cartanMap k[ULift.{u} (Multiplicative (ZMod p))]) := fun hsurj ↦
  one_notMem_cartanIdealK0_multiplicative_zmod k p (mem_cartanIdealK0_iff.mpr (hsurj 1))

end ModularNonSurjectivity

end TauCeti
