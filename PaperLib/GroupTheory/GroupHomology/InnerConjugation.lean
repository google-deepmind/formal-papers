module

public import PaperLib.GroupTheory.GroupCohomology.InnerConjugation
public import TauCeti.RepresentationTheory.Homological.GroupHomology.BarMap
public import TauCeti.RepresentationTheory.Rep.ChangeOfGroup

import TauCeti.RepresentationTheory.Homological.GroupHomology.ChangeOfGroups
import TauCeti.RepresentationTheory.Homological.GroupHomology.Functoriality

/-!
# Conjugation Functoriality and Triviality of Inner Automorphisms in Group Homology

Conjugation functoriality, triviality of inner automorphisms in every degree, and quotient-group
conjugation actions on normal-subgroup homology for `groupHomology` (`Rep k G` over any commutative
ring `k` and group `G`):

1. **Inner conjugation and bar right translation**: `innerConjResHom` and `conjResHom` form
   covariant conjugated compatible pairs. On `Rep.barComplex`, `barRightMul` preserves augmentation
   and is `k[G]`-chain-homotopic to `𝟙` (`barRightMulHomotopyId`), identifying on bar coinvariants
   with `MonoidHom.barCoinvariantsMap` (`barCoinvariantsMap_innerConj`,
   `innerConjBarCoinvariantsHomotopyId`) and giving `map_innerConj_eq_id`, `map_eq_of_conj`, and
   explicit low-degree boundary formulas (`innerConjResHom_sub_eq_d₁₀_single`,
   `innerConjChainHomotopy₁`, `chainsMap₁_innerConj_sub`, `coe_mapCycles₁_innerConj_sub`).
2. **Normal-subgroup conjugation and quotient coinvariants**: for normal `N : Subgroup G`,
   `conjActMap` and `conjActLinearEquiv` act trivially on `N` and descend to `quotientHomologyRep`
   with coinvariants `conjCoinvariants`, projection `conjCoinvariantsMk`, and corestriction
   `coresFromConjCoinvariants`.
3. **Concrete `C₃ ⋊ C₂` witness**: on `groupCohomology.DihedralThree`,
   `groupHomology.DihedralThree` proves `H₁(C₃, ZMod 3) ≃ₗ[ℤ] ZMod 3`,
   `α_{s, 1}(z₀) = -z₀ ≠ z₀`, `α_{r, 1}(z₀) = z₀`, and
   `Subsingleton (conjCoinvariants trivialRep normalSubgroup 1)`.

## Main declarations

* `groupHomology.innerConjResHom`, `groupHomology.conjResHom`, `groupHomology.barRightMulHom`,
  `groupHomology.barRightMul`, `groupHomology.barRightMulHomotopyId`,
  `groupHomology.barCoinvariantsMap_innerConj`, `groupHomology.innerConjBarCoinvariantsHomotopyId`.
* `groupHomology.map_innerConj_eq_id`, `groupHomology.map_eq_of_conj`,
  `groupHomology.innerConjResHom_sub_eq_d₁₀_single`, `groupHomology.innerConjChainHomotopy₁`,
  `groupHomology.chainsMap₁_innerConj_sub`, `groupHomology.coe_mapCycles₁_innerConj_sub`.
* `groupHomology.normalConjHom`, `groupHomology.normalConjResHom`, `groupHomology.conjActMap`,
  `groupHomology.conjActLinearEquiv`, `groupHomology.quotientHomologyRep`,
  `groupHomology.conjCoinvariants`, `groupHomology.conjCoinvariantsMk`,
  `groupHomology.coresFromConjCoinvariants`, `groupHomology.conjCoinvariantsMap`,
  `groupHomology.DihedralThree.dihedralThreeH1LinearEquiv`.
-/

public section

open CategoryTheory Rep Representation Finsupp
open scoped TensorProduct

universe u

namespace groupHomology

section CompatiblePairs

variable {k G H : Type u} [CommRing k] [Group G] [Group H]

/-- Covariant inner-conjugation representation morphism `A ⟶ Res(MulAut.conj g)(A)` acting on
vectors as `a ↦ A.ρ g a`. -/
noncomputable def innerConjResHom (A : Rep.{u} k G) (g : G) :
    A ⟶ Rep.res (MulAut.conj g).toMonoidHom A :=
  Rep.ofHom ⟨A.ρ g, fun x ↦ by
    ext a; simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
      ← Rep.ρ_mul]; congr 2; group⟩

/-- Defining expression for `innerConjResHom`. -/
theorem innerConjResHom_def (A : Rep.{u} k G) (g : G) : innerConjResHom A g =
    Rep.ofHom ⟨A.ρ g, fun x ↦ by
      ext a; simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
        ← Rep.ρ_mul]; congr 2; group⟩ := (rfl)

@[simp] theorem innerConjResHom_hom_toLinearMap (A : Rep.{u} k G) (g : G) :
    (dsimp% only (innerConjResHom A g).hom.toLinearMap) = A.ρ g := (rfl)

/-- `innerConjResHom A g` evaluates at `a : A` to `A.ρ g a`. -/
@[simp, grind =] theorem innerConjResHom_hom_apply (A : Rep.{u} k G) (g : G) (a : A) :
    (dsimp% only ((innerConjResHom A g).hom a)) = A.ρ g a := (rfl)

/-- Conjugated covariant compatible coefficient morphism `A ⟶ Res((MulAut.conj h).comp f)(B)`
acting on vectors as `a ↦ B.ρ h (φ a)` for `f : G →* H` and `φ : A ⟶ Res(f)(B)`. -/
noncomputable def conjResHom {A : Rep.{u} k G} {B : Rep.{u} k H}
    (f : G →* H) (φ : A ⟶ Rep.res f B) (h : H) :
    A ⟶ Rep.res ((MulAut.conj h).toMonoidHom.comp f) B :=
  φ ≫ (Rep.resFunctor f).map (innerConjResHom B h)

/-- Defining factorization of `conjResHom` through `innerConjResHom`. -/
theorem conjResHom_def {A : Rep.{u} k G} {B : Rep.{u} k H}
    (f : G →* H) (φ : A ⟶ Rep.res f B) (h : H) :
    conjResHom f φ h = φ ≫ (Rep.resFunctor f).map (innerConjResHom B h) := (rfl)

@[simp] theorem conjResHom_hom_toLinearMap {A : Rep.{u} k G} {B : Rep.{u} k H}
    (f : G →* H) (φ : A ⟶ Rep.res f B) (h : H) :
    (dsimp% only (conjResHom f φ h).hom.toLinearMap) = B.ρ h ∘ₗ φ.hom.toLinearMap := (rfl)

/-- `conjResHom f φ h` evaluates at `a : A` to `B.ρ h (φ.hom a)`. -/
@[simp, grind =] theorem conjResHom_hom_apply {A : Rep.{u} k G} {B : Rep.{u} k H}
    (f : G →* H) (φ : A ⟶ Rep.res f B) (h : H) (a : A) :
    (dsimp% only ((conjResHom f φ h).hom a)) = B.ρ h (φ.hom a) := (rfl)

/-! ### Bar-resolution conjugated right translation and triviality of inner automorphisms -/

variable (k G) in
/-- Degree-`n` conjugated right translation `1 · x ↦ g⁻¹ · (g x g⁻¹)` on the bar module. -/
noncomputable def barRightMulHom (g : G) (n : ℕ) :
    Rep.free k G (Fin n → G) ⟶ Rep.free k G (Fin n → G) :=
  Rep.freeLift k G (Rep.free k G (Fin n → G)) fun x ↦
    Finsupp.single ((MulAut.conj g).toMonoidHom ∘ x) (MonoidAlgebra.single g⁻¹ 1)

variable (k G) in
/-- Defining expression for `barRightMulHom`. -/
theorem barRightMulHom_def (g : G) (n : ℕ) : barRightMulHom k G g n =
    Rep.freeLift k G (Rep.free k G (Fin n → G)) fun x ↦
      Finsupp.single ((MulAut.conj g).toMonoidHom ∘ x) (MonoidAlgebra.single g⁻¹ 1) := (rfl)

/-- `barRightMulHom k G g n` conjugates the tuple by `g` and right-multiplies `h` by `g⁻¹`. -/
@[simp] theorem barRightMulHom_single (g : G) (n : ℕ) (x : Fin n → G) (h : G) (r : k) :
    (dsimp% only ((barRightMulHom k G g n).hom (Finsupp.single x (MonoidAlgebra.single h r)))) =
      Finsupp.single ((MulAut.conj g).toMonoidHom ∘ x) (MonoidAlgebra.single (h * g⁻¹) r) := by
  simp [barRightMulHom]

/-- Conjugated right translation `barRightMulHom` commutes with the bar differentials. -/
theorem d_comp_barRightMulHom (g : G) (n : ℕ) :
    Rep.barComplex.d k G n ≫ barRightMulHom k G g n =
      barRightMulHom k G g (n + 1) ≫ Rep.barComplex.d k G n := by
  refine Rep.free_ext _ _ _ _ _ fun x ↦ ?_
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply]
  rw [Rep.barComplex.d_single, map_add, map_sum, barRightMulHom_single, barRightMulHom_single,
    one_mul]
  have hd : (Rep.barComplex.d k G n).hom (Finsupp.single ((MulAut.conj g).toMonoidHom ∘ x)
      (MonoidAlgebra.single g⁻¹ 1)) = (Rep.free k G (Fin n → G)).ρ g⁻¹
        ((Rep.barComplex.d k G n).hom
          (Finsupp.single ((MulAut.conj g).toMonoidHom ∘ x) (MonoidAlgebra.single 1 1))) := by
    have heq : Finsupp.single ((MulAut.conj g).toMonoidHom ∘ x) (MonoidAlgebra.single g⁻¹ (1 : k)) =
        (Rep.free k G (Fin (n + 1) → G)).ρ g⁻¹
          (Finsupp.single ((MulAut.conj g).toMonoidHom ∘ x) (MonoidAlgebra.single 1 1)) := by simp
    rw [heq, Rep.hom_comm_apply]
  rw [hd, Rep.barComplex.d_single, map_add, map_sum]
  congr 1
  · simp [Function.comp_def, mul_assoc]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [barRightMulHom_single, one_mul, Fin.comp_contractNth _ _ (map_mul _)]; simp

variable (k G) in
/-- `k[G]`-linear chain endomorphism of `Rep.barComplex k G` via `barRightMulHom k G g`. -/
noncomputable def barRightMul (g : G) : Rep.barComplex k G ⟶ Rep.barComplex k G where
  f n := barRightMulHom k G g n
  comm' i j (hij : j + 1 = i) := by
    subst hij; simpa [Rep.barComplex.d_def] using (d_comp_barRightMulHom (k := k) g j).symm

/-- Degree-`n` component of `barRightMul`. -/
@[simp] theorem barRightMul_f (g : G) (n : ℕ) :
    (barRightMul k G g).f n = barRightMulHom k G g n := (rfl)

@[reassoc (attr := simp)] theorem barRightMulHom_zero_comp_π (g : G) :
    barRightMulHom k G g 0 ≫ (Rep.barResolution k G).π.f 0 = (Rep.barResolution k G).π.f 0 := by
  refine Rep.free_ext _ _ _ _ _ fun x ↦ ?_
  have h1 := barRightMulHom_single (k := k) g 0 x 1 1
  rw [one_mul] at h1
  exact (congrArg ((Rep.barResolution k G).π.f 0).hom h1).trans
    ((TauCeti.Rep.barResolution_π_f_zero_single _ g⁻¹ 1).trans
      (TauCeti.Rep.barResolution_π_f_zero_single x 1 1).symm)

/-- `barRightMul k G g` preserves `(Rep.barResolution k G).π` in degree `0`. -/
@[reassoc] theorem barRightMul_zero_comp_π (g : G) :
    (barRightMul k G g).f 0 ≫ (Rep.barResolution k G).π.f 0 = (Rep.barResolution k G).π.f 0 :=
  barRightMulHom_zero_comp_π g

variable (k G) in
/-- `k[G]`-linear chain homotopy from `barRightMul k G g` to `𝟙 (Rep.barComplex k G)`. -/
noncomputable def barRightMulHomotopyId (g : G) :
    Homotopy (barRightMul k G g) (𝟙 (Rep.barComplex k G)) :=
  (MonoidHom.id G).homotopyOfCompResAugmentationEq (Rep.barResolution k G)
    (barRightMul k G g) (𝟙 (Rep.barComplex k G)) (by
      change (barRightMul k G g).f 0 ≫ (Rep.barResolution k G).π.f 0 =
        𝟙 _ ≫ (Rep.barResolution k G).π.f 0
      rw [barRightMul_zero_comp_π, Category.id_comp])

/-- On bar coinvariants `(A ⊗ B_•(G))_G`, the inner-conjugation chain map induced by
`(MulAut.conj g, innerConjResHom A g)` coincides with `(id_A ⊗ barRightMul k G g)_G`. -/
theorem barCoinvariantsMap_innerConj (A : Rep.{u} k G) (g : G) :
    (MulAut.conj g).toMonoidHom.barCoinvariantsMap (innerConjResHom A g) =
      (((Rep.coinvariantsTensor k G).obj A).mapHomologicalComplex _).map (barRightMul k G g) := by
  rw [MonoidHom.barCoinvariantsMap_eq_coinvariantsTensorChainMap]
  refine HomologicalComplex.hom_ext _ _ fun n ↦
    Rep.coinvariantsTensor_hom_ext (LinearMap.ext₂ fun a c ↦ ?_)
  change (((MulAut.conj g).toMonoidHom.coinvariantsTensorChainMap (innerConjResHom A g)
      (TauCeti.Rep.barComplex.resChainMap (MulAut.conj g).toMonoidHom)).f n).hom
        (Rep.coinvariantsTensorMk A _ a c) =
    ((((Rep.coinvariantsTensor k G).obj A).map (barRightMulHom k G g n)).hom)
      (Rep.coinvariantsTensorMk A _ a c)
  rw [MonoidHom.coinvariantsTensorChainMap_f_mk,
    Rep.coinvariantsTensor_obj_map_coinvariantsTensorMk, TauCeti.Rep.barComplex.resChainMap_f]
  have hlin : Coinvariants.mk (A.ρ.tprod (Representation.free k G (Fin n → G))) ∘ₗ
        TensorProduct.mk k A.V ((Fin n → G) →₀ MonoidAlgebra k G) (A.ρ g a) ∘ₗ
          (TauCeti.Rep.barComplex.resHom (MulAut.conj g).toMonoidHom n).hom.toLinearMap =
      Coinvariants.mk (A.ρ.tprod (Representation.free k G (Fin n → G))) ∘ₗ
        TensorProduct.mk k A.V ((Fin n → G) →₀ MonoidAlgebra k G) a ∘ₗ
          (barRightMulHom k G g n).hom.toLinearMap := by
    refine Finsupp.lhom_ext' fun x ↦ MonoidAlgebra.lhom_ext' fun h ↦ LinearMap.ext fun r ↦ ?_
    change Coinvariants.mk (A.ρ.tprod (Representation.free k G (Fin n → G)))
        (A.ρ g a ⊗ₜ[k] (TauCeti.Rep.barComplex.resHom (MulAut.conj g).toMonoidHom n).hom
          (Finsupp.single x (MonoidAlgebra.single h r))) =
      Coinvariants.mk (A.ρ.tprod (Representation.free k G (Fin n → G)))
        (a ⊗ₜ[k] (barRightMulHom k G g n).hom (Finsupp.single x (MonoidAlgebra.single h r)))
    rw [TauCeti.Rep.barComplex.resHom_single, barRightMulHom_single]
    have hact : (Representation.free k G (Fin n → G)) g⁻¹
        (Finsupp.single ((MulAut.conj g).toMonoidHom ∘ x)
          (MonoidAlgebra.single ((MulAut.conj g).toMonoidHom h) r)) =
        Finsupp.single ((MulAut.conj g).toMonoidHom ∘ x) (MonoidAlgebra.single (h * g⁻¹) r) := by
      simp [mul_assoc]
    rw [← hact, Coinvariants.mk_tmul_inv]
  exact LinearMap.congr_fun hlin c

/-- `k`-linear chain homotopy on `(Rep.barComplex k G).coinvariantsTensorObj A` from the chain map
induced by `(MulAut.conj g, innerConjResHom A g)` to the identity chain map. -/
noncomputable def innerConjBarCoinvariantsHomotopyId (A : Rep.{u} k G) (g : G) :
    Homotopy ((MulAut.conj g).toMonoidHom.barCoinvariantsMap (innerConjResHom A g))
      (𝟙 ((Rep.barComplex k G).coinvariantsTensorObj A)) :=
  (Homotopy.ofEq (barCoinvariantsMap_innerConj A g)).trans <|
    (((Rep.coinvariantsTensor k G).obj A).mapHomotopy (barRightMulHomotopyId k G g)).trans <|
      Homotopy.ofEq (CategoryTheory.Functor.map_id _ _)

/-- Inner automorphisms act trivially on group homology in every degree `n : ℕ`: for any `g : G`
and `A : Rep k G`, `(MulAut.conj g, innerConjResHom A g)` induces `𝟙 (groupHomology A n)`. -/
theorem map_innerConj_eq_id (A : Rep.{u} k G) (g : G) (n : ℕ) :
    groupHomology.map (MulAut.conj g).toMonoidHom (innerConjResHom A g) n =
      𝟙 (groupHomology A n) := by
  classical
  have hnat := (MulAut.conj g).toMonoidHom.inhomogeneousChainsIso_homologyMap_barCoinvariantsMap
    (innerConjResHom A g) n
  have hhom : HomologicalComplex.homologyMap
      ((MulAut.conj g).toMonoidHom.barCoinvariantsMap (innerConjResHom A g)) n =
      𝟙 (((Rep.barComplex k G).coinvariantsTensorObj A).homology n) :=
    ((innerConjBarCoinvariantsHomotopyId A g).homologyMap_eq n).trans
      (HomologicalComplex.homologyMap_id _ n)
  rw [hhom, Category.comp_id] at hnat
  have hiso : IsIso (HomologicalComplex.homologyMap (inhomogeneousChainsIso A).hom n) :=
    ⟨⟨HomologicalComplex.homologyMap (inhomogeneousChainsIso A).inv n,
      by simp [← HomologicalComplex.homologyMap_comp],
      by simp [← HomologicalComplex.homologyMap_comp]⟩⟩
  exact (cancel_mono (HomologicalComplex.homologyMap (inhomogeneousChainsIso A).hom n)).1 <|
    hnat.symm.trans (Category.id_comp _).symm

/-- Conjugating `(f, φ)` by `h : H` via `conjResHom f φ h` preserves `Hₙ(G, A) ⟶ Hₙ(H, B)`. -/
theorem map_conjResHom {A : Rep.{u} k G} {B : Rep.{u} k H}
    (f : G →* H) (φ : A ⟶ Rep.res f B) (h : H) (n : ℕ) :
    groupHomology.map ((MulAut.conj h).toMonoidHom.comp f) (conjResHom f φ h) n =
      groupHomology.map f φ n := by
  rw [conjResHom_def, groupHomology.map_comp]
  exact (congrArg (groupHomology.map f φ n ≫ ·) (map_innerConj_eq_id B h n)).trans
    (Category.comp_id _)

/-- General conjugation invariance of group homology in every degree `n : ℕ`. -/
theorem map_eq_of_conj {A : Rep.{u} k G} {B : Rep.{u} k H}
    {f f' : G →* H} {φ : A ⟶ Rep.res f B} {φ' : A ⟶ Rep.res f' B} (h : H)
    (hf : ∀ x : G, f' x = h * f x * h⁻¹) (hφ : ∀ a : A, φ'.hom a = B.ρ h (φ.hom a)) (n : ℕ) :
    groupHomology.map f' φ' n = groupHomology.map f φ n := by
  have hfeq : f' = (MulAut.conj h).toMonoidHom.comp f := by ext x; simpa using hf x
  exact (groupHomology.map_congr hfeq (by ext a; exact hφ a) n).trans (map_conjResHom f φ h n)

/-! ### Explicit low-degree boundary formulas -/

/-- In degree `0`, inner conjugation differs from `a` by `(d₁₀ A).hom (Finsupp.single g⁻¹ a)`. -/
theorem innerConjResHom_sub_eq_d₁₀_single (A : Rep.{u} k G) (g : G) (a : A) :
    (innerConjResHom A g).hom a - a = (d₁₀ A).hom (Finsupp.single g⁻¹ a) := by
  change A.ρ g a - a = d₁₀ A (Finsupp.single g⁻¹ a); rw [d₁₀_single, inv_inv]

/-- In degree `0`, `(innerConjResHom A g).hom a - a` lies in `Coinvariants.ker A.ρ`. -/
theorem innerConjResHom_sub_mem_coinvariantsKer (A : Rep.{u} k G) (g : G) (a : A) :
    (innerConjResHom A g).hom a - a ∈ Coinvariants.ker A.ρ := by
  rw [innerConjResHom_sub_eq_d₁₀_single, ← range_d₁₀_eq_coinvariantsKer]
  exact ⟨Finsupp.single g⁻¹ a, rfl⟩

/-- Explicit `k`-linear degree-`1` chain homotopy `(G →₀ A) →ₗ[k] (G × G →₀ A)` for `g : G`. -/
noncomputable def innerConjChainHomotopy₁ (A : Rep.{u} k G) (g : G) :
    (G →₀ A) →ₗ[k] (G × G →₀ A) :=
  Finsupp.lsum k fun x ↦
    (Finsupp.lsingle (g, g⁻¹) ∘ₗ A.ρ g - Finsupp.lsingle (x, g⁻¹)) -
      Finsupp.lsingle (g, x * g⁻¹) ∘ₗ A.ρ g + Finsupp.lsingle (1, 1) ∘ₗ A.ρ g

/-- Defining expression for `innerConjChainHomotopy₁`. -/
theorem innerConjChainHomotopy₁_def (A : Rep.{u} k G) (g : G) :
    innerConjChainHomotopy₁ A g = Finsupp.lsum k fun x ↦
      (Finsupp.lsingle (g, g⁻¹) ∘ₗ A.ρ g - Finsupp.lsingle (x, g⁻¹)) -
        Finsupp.lsingle (g, x * g⁻¹) ∘ₗ A.ρ g + Finsupp.lsingle (1, 1) ∘ₗ A.ρ g := (rfl)

/-- Value of `innerConjChainHomotopy₁ A g` on a single generator `Finsupp.single x a`. -/
@[simp, grind =] theorem innerConjChainHomotopy₁_single (A : Rep.{u} k G) (g x : G) (a : A) :
    innerConjChainHomotopy₁ A g (Finsupp.single x a) =
      Finsupp.single (g, g⁻¹) (A.ρ g a) - Finsupp.single (x, g⁻¹) a -
        Finsupp.single (g, x * g⁻¹) (A.ρ g a) + Finsupp.single (1, 1) (A.ρ g a) := by
  simp [innerConjChainHomotopy₁]

/-- On all inhomogeneous `1`-chains `w : G →₀ A`, inner conjugation satisfies
`C₁(γ_g, j_g)(w) - w = ∂₂(h_g(w)) + (∂₁(w)) · [g⁻¹]`. -/
theorem chainsMap₁_innerConj_sub (A : Rep.{u} k G) (g : G) (w : G →₀ A) :
    (chainsMap₁ (MulAut.conj g).toMonoidHom (innerConjResHom A g)).hom w - w =
      (d₂₁ A).hom (innerConjChainHomotopy₁ A g w) + Finsupp.single g⁻¹ ((d₁₀ A).hom w) := by
  have hlin : (chainsMap₁ (MulAut.conj g).toMonoidHom (innerConjResHom A g)).hom -
      (LinearMap.id : (G →₀ A) →ₗ[k] (G →₀ A)) =
      (d₂₁ A).hom ∘ₗ innerConjChainHomotopy₁ A g + Finsupp.lsingle g⁻¹ ∘ₗ (d₁₀ A).hom := by
    refine Finsupp.lhom_ext fun x a ↦ ?_
    simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.add_apply, LinearMap.coe_comp,
      Function.comp_apply]
    change (chainsMap₁ (MulAut.conj g).toMonoidHom (innerConjResHom A g)).hom (Finsupp.single x a) -
        Finsupp.single x a =
      d₂₁ A (innerConjChainHomotopy₁ A g (Finsupp.single x a)) +
        Finsupp.single g⁻¹ (d₁₀ A (Finsupp.single x a))
    have hc : (chainsMap₁ (MulAut.conj g).toMonoidHom (innerConjResHom A g)).hom
        (Finsupp.single x a) = Finsupp.single (g * x * g⁻¹) (A.ρ g a) := by
      rw [ModuleCat.hom_ofHom, LinearMap.comp_apply, lmapDomain_apply, mapDomain_single,
        mapRange.linearMap_apply, mapRange_single]; rfl
    rw [hc, innerConjChainHomotopy₁_single, d₁₀_single, Finsupp.single_sub]
    simp only [map_add, map_sub, d₂₁_single (A := A), inv_self_apply, mul_inv_cancel, inv_one,
      map_one, one_apply_eq_self, mul_one]
    rw [show g * (x * g⁻¹) = g * x * g⁻¹ by group]; abel
  exact LinearMap.congr_fun hlin w

/-- On `1`-cycles `z`, inner conjugation differs by `(d₂₁ A) (innerConjChainHomotopy₁ A g z.1)`. -/
theorem coe_mapCycles₁_innerConj_sub (A : Rep.{u} k G) (g : G) (z : cycles₁ A) :
    (mapCycles₁ (MulAut.conj g).toMonoidHom (innerConjResHom A g) z).val - z.val =
      (d₂₁ A).hom (innerConjChainHomotopy₁ A g z.val) := by
  rw [coe_mapCycles₁, chainsMap₁_innerConj_sub, show (d₁₀ A).hom z.val = 0 from z.property,
    Finsupp.single_zero, add_zero]

/-- On `1`-cycles `z : cycles₁ A`, `(mapCycles₁ ... z).1 - z.1` lies in `boundaries₁ A`. -/
theorem coe_mapCycles₁_innerConj_sub_mem_boundaries₁ (A : Rep.{u} k G) (g : G) (z : cycles₁ A) :
    (mapCycles₁ (MulAut.conj g).toMonoidHom (innerConjResHom A g) z).val -
        z.val ∈ boundaries₁ A := by
  rw [coe_mapCycles₁_innerConj_sub]; exact ⟨innerConjChainHomotopy₁ A g z.val, rfl⟩

end CompatiblePairs

/-! ### Normal-subgroup conjugation action, quotient representation, and coinvariants -/

section NormalConjHom

variable {G : Type u} [Group G]

/-- Conjugation `x ↦ g * x * g⁻¹` on a normal subgroup `N : Subgroup G` as `N →* N`. -/
def normalConjHom (N : Subgroup G) [N.Normal] (g : G) : N →* N :=
  (MulAut.conjNormal g).toMonoidHom

/-- Defining expression for `normalConjHom`. -/
theorem normalConjHom_def (N : Subgroup G) [N.Normal] (g : G) :
    normalConjHom N g = (MulAut.conjNormal g).toMonoidHom := (rfl)

/-- `normalConjHom N g` sends `x : N` to the element of `N` with ambient coercion `g * x * g⁻¹`. -/
@[simp, grind =] theorem coe_normalConjHom_apply (N : Subgroup G) [N.Normal] (g : G) (x : N) :
    (normalConjHom N g x : G) = g * (x : G) * g⁻¹ := by simp [normalConjHom]

@[simp, grind =] theorem normalConjHom_one (N : Subgroup G) [N.Normal] :
    normalConjHom N (1 : G) = MonoidHom.id N := by ext x; simp

@[simp, grind =] theorem normalConjHom_mul (N : Subgroup G) [N.Normal] (g h : G) :
    normalConjHom N (g * h) = (normalConjHom N g).comp (normalConjHom N h) := by
  ext x; simp [mul_assoc]

@[simp] theorem subtype_comp_normalConjHom (N : Subgroup G) [N.Normal] (g : G) :
    N.subtype.comp (normalConjHom N g) = (MulAut.conj g).toMonoidHom.comp N.subtype := by
  ext x; simp

end NormalConjHom

section NormalSubgroup

variable {k G : Type u} [CommRing k] [Group G]

/-- Representation morphism `Res_N A ⟶ Res(normalConjHom N g)(Res_N A)` acting as `A.ρ g`. -/
noncomputable def normalConjResHom (A : Rep.{u} k G) (N : Subgroup G) [N.Normal] (g : G) :
    Rep.res N.subtype A ⟶ Rep.res (normalConjHom N g) (Rep.res N.subtype A) :=
  Rep.ofHom ⟨A.ρ g, fun x ↦ by
    ext a; simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, coe_normalConjHom_apply,
      ← Rep.ρ_mul]; congr 2; group⟩

/-- Defining expression for `normalConjResHom`. -/
theorem normalConjResHom_def (A : Rep.{u} k G) (N : Subgroup G) [N.Normal] (g : G) :
    normalConjResHom A N g = Rep.ofHom ⟨A.ρ g, fun x ↦ by
      ext a; simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, coe_normalConjHom_apply,
        ← Rep.ρ_mul]; congr 2; group⟩ := (rfl)

@[simp] theorem normalConjResHom_hom_toLinearMap (A : Rep.{u} k G) (N : Subgroup G) [N.Normal]
    (g : G) : (dsimp% only (normalConjResHom A N g).hom.toLinearMap) = A.ρ g := (rfl)

/-- `normalConjResHom A N g` evaluates at `a : A` to `A.ρ g a`. -/
@[simp, grind =] theorem normalConjResHom_hom_apply (A : Rep.{u} k G) (N : Subgroup G) [N.Normal]
    (g : G) (a : A) : (dsimp% only ((normalConjResHom A N g).hom a)) = A.ρ g a := (rfl)

/-- Endomorphism of `Hₙ(N, Res_N A)` induced by conjugation by `g : G` on `N` and `A.ρ g` on `A`. -/
noncomputable def conjActMap (A : Rep.{u} k G) (N : Subgroup G) [N.Normal] (g : G) (n : ℕ) :
    groupHomology (Rep.res N.subtype A) n ⟶ groupHomology (Rep.res N.subtype A) n :=
  groupHomology.map (normalConjHom N g) (normalConjResHom A N g) n

/-- Defining expression for `conjActMap`. -/
theorem conjActMap_def (A : Rep.{u} k G) (N : Subgroup G) [N.Normal] (g : G) (n : ℕ) :
    conjActMap A N g n = groupHomology.map (normalConjHom N g) (normalConjResHom A N g) n := (rfl)

/-- Conjugation by `1 : G` acts as the identity on `Hₙ(N, Res_N A)`. -/
@[simp, grind =] theorem conjActMap_one (A : Rep.{u} k G) (N : Subgroup G) [N.Normal] (n : ℕ) :
    conjActMap A N 1 n = 𝟙 (groupHomology (Rep.res N.subtype A) n) := by
  rw [conjActMap_def, ← groupHomology.map_id (G := N) (A := Rep.res N.subtype A) n]
  refine groupHomology.map_congr (normalConjHom_one N) ?_ n
  rw [normalConjResHom_hom_toLinearMap, map_one, Module.End.one_eq_id]; rfl

/-- Left-action composition law for normal-subgroup conjugation on homology. -/
@[reassoc] theorem conjActMap_mul (A : Rep.{u} k G) (N : Subgroup G) [N.Normal] (g h : G) (n : ℕ) :
    conjActMap A N (g * h) n = conjActMap A N h n ≫ conjActMap A N g n := by
  rw [conjActMap_def, conjActMap_def, conjActMap_def, ← groupHomology.map_comp]
  exact groupHomology.map_congr (normalConjHom_mul N g h) (by ext a; simp) n

@[simp, grind =] theorem conjActMap_mul_apply (A : Rep.{u} k G) (N : Subgroup G) [N.Normal]
    (g h : G) (n : ℕ) (x : groupHomology (Rep.res N.subtype A) n) :
    (conjActMap A N (g * h) n).hom x =
      (conjActMap A N g n).hom ((conjActMap A N h n).hom x) := by
  rw [conjActMap_mul, ModuleCat.hom_comp, LinearMap.comp_apply]

/-- Every element `g ∈ N` acts trivially on `Hₙ(N, Res_N A)` under `conjActMap`. -/
theorem conjActMap_eq_id_of_mem (A : Rep.{u} k G) (N : Subgroup G) [N.Normal]
    {g : G} (hg : g ∈ N) (n : ℕ) :
    conjActMap A N g n = 𝟙 (groupHomology (Rep.res N.subtype A) n) := by
  rw [conjActMap_def, ← groupHomology.map_id (G := N) (A := Rep.res N.subtype A) n]
  exact map_eq_of_conj (⟨g, hg⟩ : N) (fun y ↦ by ext; simp) (fun _ ↦ rfl) n

@[simp, grind =] theorem conjActMap_coe (A : Rep.{u} k G) (N : Subgroup G) [N.Normal] (x : N)
    (n : ℕ) : conjActMap A N (x : G) n = 𝟙 (groupHomology (Rep.res N.subtype A) n) :=
  conjActMap_eq_id_of_mem A N x.property n

/-- Conjugation by `g : G` on `Hₙ(N, Res_N A)` as a `k`-linear automorphism. -/
noncomputable def conjActLinearEquiv (A : Rep.{u} k G) (N : Subgroup G) [N.Normal] (g : G) (n : ℕ) :
    groupHomology (Rep.res N.subtype A) n ≃ₗ[k] groupHomology (Rep.res N.subtype A) n :=
  LinearEquiv.ofLinearMap (conjActMap A N g n).hom (conjActMap A N g⁻¹ n).hom
    (by rw [← ModuleCat.hom_comp, ← conjActMap_mul, mul_inv_cancel, conjActMap_one,
      ModuleCat.hom_id])
    (by rw [← ModuleCat.hom_comp, ← conjActMap_mul, inv_mul_cancel, conjActMap_one,
      ModuleCat.hom_id])

/-- Defining expression for `conjActLinearEquiv`. -/
theorem conjActLinearEquiv_def (A : Rep.{u} k G) (N : Subgroup G) [N.Normal] (g : G) (n : ℕ) :
    (conjActLinearEquiv A N g n).toLinearMap = (conjActMap A N g n).hom := (rfl)

@[simp, grind =] theorem conjActLinearEquiv_apply (A : Rep.{u} k G) (N : Subgroup G) [N.Normal]
    (g : G) (n : ℕ) (x : groupHomology (Rep.res N.subtype A) n) :
    conjActLinearEquiv A N g n x = (conjActMap A N g n).hom x := (rfl)

@[simp, grind =] theorem conjActLinearEquiv_symm (A : Rep.{u} k G) (N : Subgroup G) [N.Normal]
    (g : G) (n : ℕ) :
    (conjActLinearEquiv A N g n).symm = conjActLinearEquiv A N g⁻¹ n := LinearEquiv.ext fun _ ↦ rfl

/-- Conjugation by `1 : G` induces the identity `k`-linear equivalence on `Hₙ(N, Res_N A)`. -/
@[simp, grind =] theorem conjActLinearEquiv_one (A : Rep.{u} k G) (N : Subgroup G) [N.Normal]
    (n : ℕ) :
    conjActLinearEquiv A N 1 n = LinearEquiv.refl k (groupHomology (Rep.res N.subtype A) n) := by
  ext x; simp

/-- Group multiplication law for `conjActLinearEquiv`. -/
theorem conjActLinearEquiv_mul (A : Rep.{u} k G) (N : Subgroup G) [N.Normal] (g h : G) (n : ℕ) :
    conjActLinearEquiv A N (g * h) n =
      (conjActLinearEquiv A N h n).trans (conjActLinearEquiv A N g n) := by ext x; simp

/-- Elements of `N` induce the identity `k`-linear automorphism on `Hₙ(N, Res_N A)`. -/
theorem conjActLinearEquiv_of_mem (A : Rep.{u} k G) (N : Subgroup G) [N.Normal]
    {g : G} (hg : g ∈ N) (n : ℕ) :
    conjActLinearEquiv A N g n = LinearEquiv.refl k (groupHomology (Rep.res N.subtype A) n) := by
  ext x; simp [conjActMap_eq_id_of_mem A N hg n]

/-- Group homomorphism `G →* (Hₙ(N, Res_N A) ≃ₗ[k] Hₙ(N, Res_N A))` via `conjActLinearEquiv`. -/
noncomputable def conjActLinearEquivHom (A : Rep.{u} k G) (N : Subgroup G) [N.Normal] (n : ℕ) :
    G →* (groupHomology (Rep.res N.subtype A) n ≃ₗ[k] groupHomology (Rep.res N.subtype A) n) :=
  { toFun g := conjActLinearEquiv A N g n, map_one' := conjActLinearEquiv_one A N n,
    map_mul' g h := conjActLinearEquiv_mul A N g h n }

@[simp, grind =] theorem conjActLinearEquivHom_apply (A : Rep.{u} k G) (N : Subgroup G) [N.Normal]
    (n : ℕ) (g : G) (x : groupHomology (Rep.res N.subtype A) n) :
    conjActLinearEquivHom A N n g x = (conjActMap A N g n).hom x := (rfl)

/-- The `k`-linear representation of `G` on `Hₙ(N, Res_N A)` defined by `conjActMap`. -/
noncomputable def homologyConjRepresentation (A : Rep.{u} k G) (N : Subgroup G) [N.Normal] (n : ℕ) :
    Representation k G (groupHomology (Rep.res N.subtype A) n) where
  toFun g := (conjActMap A N g n).hom
  map_one' := by rw [conjActMap_one, ModuleCat.hom_id, Module.End.one_eq_id]
  map_mul' g h := by rw [conjActMap_mul, ModuleCat.hom_comp, Module.End.mul_eq_comp]

@[simp, grind =] theorem homologyConjRepresentation_apply (A : Rep.{u} k G) (N : Subgroup G)
    [N.Normal] (n : ℕ) (g : G) (x : groupHomology (Rep.res N.subtype A) n) :
    homologyConjRepresentation A N n g x = (conjActMap A N g n).hom x := (rfl)

/-- The restriction of `homologyConjRepresentation A N n` to `N` is trivial. -/
instance instIsTrivialCompHomologyConjRepresentation (A : Rep.{u} k G) (N : Subgroup G)
    [N.Normal] (n : ℕ) :
    Representation.IsTrivial ((homologyConjRepresentation A N n).comp N.subtype) where
  out x := by ext y; simp

/-- Representation of `G ⧸ N` on `Hₙ(N, Res_N A)` descended from `homologyConjRepresentation`. -/
noncomputable abbrev quotientHomologyRep (A : Rep.{u} k G) (N : Subgroup G) [N.Normal] (n : ℕ) :
    Rep.{u} k (G ⧸ N) := Rep.of ((homologyConjRepresentation A N n).ofQuotient N)

/-- On `(g : G ⧸ N)`, `quotientHomologyRep A N n` acts as `(conjActMap A N g n).hom`. -/
@[simp, grind =] theorem quotientHomologyRep_ρ_mk (A : Rep.{u} k G) (N : Subgroup G) [N.Normal]
    (n : ℕ) (g : G) :
    (dsimp% only ((quotientHomologyRep A N n).ρ (g : G ⧸ N))) = (conjActMap A N g n).hom :=
  LinearMap.ext (Representation.ofQuotient_coe_apply (homologyConjRepresentation A N n) N g)

/-- The conjugation coinvariant `k`-module `Hₙ(N, A)_{G/N}` of `Hₙ(N, Res_N A)` under `G ⧸ N`. -/
@[expose] noncomputable def conjCoinvariants (A : Rep.{u} k G) (N : Subgroup G) [N.Normal]
    (n : ℕ) : Type u := (quotientHomologyRep A N n).ρ.Coinvariants

/-- Additive group structure on `conjCoinvariants A N n`. -/
noncomputable instance instAddCommGroupConjCoinvariants (A : Rep.{u} k G) (N : Subgroup G)
    [N.Normal] (n : ℕ) : AddCommGroup (conjCoinvariants A N n) :=
  inferInstanceAs <| AddCommGroup (quotientHomologyRep A N n).ρ.Coinvariants

/-- `k`-module structure on `conjCoinvariants A N n`. -/
noncomputable instance instModuleConjCoinvariants (A : Rep.{u} k G) (N : Subgroup G) [N.Normal]
    (n : ℕ) : Module k (conjCoinvariants A N n) :=
  inferInstanceAs <| Module k (quotientHomologyRep A N n).ρ.Coinvariants

/-- Defining expression for `conjCoinvariants`. -/
theorem conjCoinvariants_def (A : Rep.{u} k G) (N : Subgroup G) [N.Normal] (n : ℕ) :
    conjCoinvariants A N n = (quotientHomologyRep A N n).ρ.Coinvariants := rfl

/-- Equality of the coinvariant kernels on `Hₙ(N, Res_N A)` under `G ⧸ N` and under `G`. -/
theorem conjCoinvariantsKer_eq (A : Rep.{u} k G) (N : Subgroup G) [N.Normal] (n : ℕ) :
    Coinvariants.ker (quotientHomologyRep A N n).ρ =
      Coinvariants.ker (homologyConjRepresentation A N n) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨⟨q, z⟩, rfl⟩; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact Coinvariants.mem_ker_of_eq g z _ (by simp)
  · rintro _ ⟨⟨g, z⟩, rfl⟩; exact Coinvariants.mem_ker_of_eq (g : G ⧸ N) z _ (by simp)

/-- Quotient projection morphism `Hₙ(N, Res_N A) ⟶ Hₙ(N, A)_{G/N}` in `ModuleCat k`. -/
noncomputable def conjCoinvariantsMk (A : Rep.{u} k G) (N : Subgroup G) [N.Normal] (n : ℕ) :
    groupHomology (Rep.res N.subtype A) n ⟶ ModuleCat.of k (conjCoinvariants A N n) :=
  ModuleCat.ofHom (Coinvariants.mk (quotientHomologyRep A N n).ρ)

/-- Defining expression for `conjCoinvariantsMk`. -/
theorem conjCoinvariantsMk_def (A : Rep.{u} k G) (N : Subgroup G) [N.Normal] (n : ℕ) :
    conjCoinvariantsMk A N n =
      ModuleCat.ofHom (Coinvariants.mk (quotientHomologyRep A N n).ρ) := (rfl)

/-- `conjCoinvariantsMk A N n` is an epimorphism in `ModuleCat k`. -/
instance epi_conjCoinvariantsMk (A : Rep.{u} k G) (N : Subgroup G) [N.Normal] (n : ℕ) :
    Epi (conjCoinvariantsMk A N n) :=
  (ModuleCat.epi_iff_surjective _).2 (Coinvariants.mk_surjective (quotientHomologyRep A N n).ρ)

@[simp, reassoc] theorem conjActMap_comp_conjCoinvariantsMk (A : Rep.{u} k G) (N : Subgroup G)
    [N.Normal] (g : G) (n : ℕ) :
    conjActMap A N g n ≫ conjCoinvariantsMk A N n = conjCoinvariantsMk A N n := by
  refine ModuleCat.hom_ext <| LinearMap.ext fun z ↦ ?_
  change Coinvariants.mk (quotientHomologyRep A N n).ρ ((conjActMap A N g n).hom z) =
    Coinvariants.mk (quotientHomologyRep A N n).ρ z
  rw [← quotientHomologyRep_ρ_mk, Coinvariants.mk_self_apply]

/-- Equality of `conjCoinvariantsMk` images via `Coinvariants.ker` under `G`. -/
theorem conjCoinvariantsMk_eq_iff (A : Rep.{u} k G) (N : Subgroup G) [N.Normal] (n : ℕ)
    {x y : groupHomology (Rep.res N.subtype A) n} :
    (conjCoinvariantsMk A N n).hom x = (conjCoinvariantsMk A N n).hom y ↔
      x - y ∈ Coinvariants.ker (homologyConjRepresentation A N n) :=
  (Coinvariants.mk_eq_iff (quotientHomologyRep A N n).ρ).trans (by rw [conjCoinvariantsKer_eq A N])

/-- Vanishing of `conjCoinvariantsMk` via `Coinvariants.ker (homologyConjRepresentation A N n)`. -/
@[simp, grind =] theorem conjCoinvariantsMk_eq_zero_iff (A : Rep.{u} k G) (N : Subgroup G)
    [N.Normal] (n : ℕ) {x : groupHomology (Rep.res N.subtype A) n} :
    (conjCoinvariantsMk A N n).hom x = 0 ↔
      x ∈ Coinvariants.ker (homologyConjRepresentation A N n) :=
  (Coinvariants.mk_eq_zero (quotientHomologyRep A N n).ρ).trans (by rw [conjCoinvariantsKer_eq A N])

/-- Corestriction `Hₙ(N, Res_N A) ⟶ Hₙ(G, A)` is invariant under `conjActMap`. -/
@[reassoc (attr := simp)] theorem conjActMap_comp_map_subtype (A : Rep.{u} k G) (N : Subgroup G)
    [N.Normal] (g : G) (n : ℕ) :
    conjActMap A N g n ≫ groupHomology.map N.subtype (𝟙 (Rep.res N.subtype A)) n =
      groupHomology.map N.subtype (𝟙 (Rep.res N.subtype A)) n := by
  rw [conjActMap_def, ← groupHomology.map_comp]
  exact map_eq_of_conj g (fun y ↦ by simp) (fun _ ↦ rfl) n

/-- Coinvariant corestriction `Hₙ(N, A)_{G/N} ⟶ Hₙ(G, A)` descended from corestriction. -/
noncomputable def coresFromConjCoinvariants (A : Rep.{u} k G) (N : Subgroup G) [N.Normal] (n : ℕ) :
    ModuleCat.of k (conjCoinvariants A N n) ⟶ groupHomology A n :=
  ModuleCat.ofHom <| Coinvariants.lift (quotientHomologyRep A N n).ρ
    (groupHomology.map N.subtype (𝟙 (Rep.res N.subtype A)) n).hom fun q ↦ by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      ext z; exact congr(($(conjActMap_comp_map_subtype A N g n)).hom z)

/-- Defining expression for `coresFromConjCoinvariants`. -/
theorem coresFromConjCoinvariants_def (A : Rep.{u} k G) (N : Subgroup G) [N.Normal] (n : ℕ) :
    (coresFromConjCoinvariants A N n).hom = Coinvariants.lift (quotientHomologyRep A N n).ρ
      (groupHomology.map N.subtype (𝟙 (Rep.res N.subtype A)) n).hom (fun q ↦ by
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
        ext z; exact congr(($(conjActMap_comp_map_subtype A N g n)).hom z)) := (rfl)

/-- Composing `conjCoinvariantsMk A N n` with `coresFromConjCoinvariants A N n` is corestriction. -/
@[reassoc (attr := simp)] theorem conjCoinvariantsMk_comp_coresFromConjCoinvariants
    (A : Rep.{u} k G) (N : Subgroup G) [N.Normal] (n : ℕ) :
    conjCoinvariantsMk A N n ≫ coresFromConjCoinvariants A N n =
      groupHomology.map N.subtype (𝟙 (Rep.res N.subtype A)) n :=
  ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl

@[simp, grind =] theorem coresFromConjCoinvariants_mk (A : Rep.{u} k G) (N : Subgroup G) [N.Normal]
    (n : ℕ) (z : groupHomology (Rep.res N.subtype A) n) :
    (coresFromConjCoinvariants A N n).hom ((conjCoinvariantsMk A N n).hom z) =
      (groupHomology.map N.subtype (𝟙 (Rep.res N.subtype A)) n).hom z := (rfl)

/-- Uniqueness of the descended coinvariant corestriction `coresFromConjCoinvariants A N n`. -/
theorem coresFromConjCoinvariants_unique (A : Rep.{u} k G) (N : Subgroup G) [N.Normal] (n : ℕ)
    {f : ModuleCat.of k (conjCoinvariants A N n) ⟶ groupHomology A n}
    (hf : conjCoinvariantsMk A N n ≫ f =
      groupHomology.map N.subtype (𝟙 (Rep.res N.subtype A)) n) :
    f = coresFromConjCoinvariants A N n :=
  (cancel_epi (conjCoinvariantsMk A N n)).1
    (hf.trans (conjCoinvariantsMk_comp_coresFromConjCoinvariants A N n).symm)

/-! ### Naturality in `G`-equivariant coefficient morphisms and trivial-action `H₁` formula -/

/-- Naturality of `normalConjResHom` with respect to a `G`-equivariant morphism `ψ : A ⟶ B`. -/
@[reassoc] theorem normalConjResHom_naturality {A B : Rep.{u} k G} (ψ : A ⟶ B) (N : Subgroup G)
    [N.Normal] (g : G) :
    (Rep.resFunctor N.subtype).map ψ ≫ normalConjResHom B N g =
      normalConjResHom A N g ≫
        (Rep.resFunctor (normalConjHom N g)).map ((Rep.resFunctor N.subtype).map ψ) := by
  ext a; exact (Rep.hom_comm_apply ψ g a).symm

/-- Naturality of `conjActMap` with respect to a `G`-equivariant morphism `ψ : A ⟶ B`. -/
@[reassoc] theorem conjActMap_naturality {A B : Rep.{u} k G} (ψ : A ⟶ B) (N : Subgroup G)
    [N.Normal] (g : G) (n : ℕ) :
    groupHomology.map (MonoidHom.id N) ((Rep.resFunctor N.subtype).map ψ) n ≫
        conjActMap B N g n =
      conjActMap A N g n ≫
        groupHomology.map (MonoidHom.id N) ((Rep.resFunctor N.subtype).map ψ) n := by
  rw [conjActMap_def, conjActMap_def, ← groupHomology.map_comp, ← groupHomology.map_comp]
  refine groupHomology.map_congr (by ext x; rfl) ?_ n
  simpa using congrArg (fun f ↦ f.hom.toLinearMap) (normalConjResHom_naturality ψ N g)

/-- `(G ⧸ N)`-equivariant map `quotientHomologyRep A N n ⟶ quotientHomologyRep B N n` from `ψ`. -/
noncomputable def quotientHomologyRepMap {A B : Rep.{u} k G} (ψ : A ⟶ B) (N : Subgroup G)
    [N.Normal] (n : ℕ) : quotientHomologyRep A N n ⟶ quotientHomologyRep B N n :=
  Rep.ofHom
    { toLinearMap := (groupHomology.map (MonoidHom.id N) ((Rep.resFunctor N.subtype).map ψ) n).hom
      isIntertwining' q := by
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
        ext x; simpa using congr(($(conjActMap_naturality ψ N g n)).hom x).symm }

/-- Underlying linear map of `groupHomology.quotientHomologyRepMap`. -/
theorem quotientHomologyRepMap_def {A B : Rep.{u} k G} (ψ : A ⟶ B) (N : Subgroup G) [N.Normal]
    (n : ℕ) : (quotientHomologyRepMap ψ N n).hom.toLinearMap =
      (groupHomology.map (MonoidHom.id N) ((Rep.resFunctor N.subtype).map ψ) n).hom := (rfl)

@[simp, grind =] theorem quotientHomologyRepMap_hom_apply {A B : Rep.{u} k G} (ψ : A ⟶ B)
    (N : Subgroup G) [N.Normal] (n : ℕ) (x : groupHomology (Rep.res N.subtype A) n) :
    (quotientHomologyRepMap ψ N n).hom x =
      (groupHomology.map (MonoidHom.id N) ((Rep.resFunctor N.subtype).map ψ) n).hom x := (rfl)

/-- Induced `k`-linear morphism `Hₙ(N, A)_{G/N} ⟶ Hₙ(N, B)_{G/N}` from `ψ : A ⟶ B`. -/
noncomputable def conjCoinvariantsMap {A B : Rep.{u} k G} (ψ : A ⟶ B) (N : Subgroup G)
    [N.Normal] (n : ℕ) :
    ModuleCat.of k (conjCoinvariants A N n) ⟶ ModuleCat.of k (conjCoinvariants B N n) :=
  (Rep.coinvariantsFunctor k (G ⧸ N)).map (quotientHomologyRepMap ψ N n)

/-- Defining expression for `conjCoinvariantsMap`. -/
theorem conjCoinvariantsMap_def {A B : Rep.{u} k G} (ψ : A ⟶ B) (N : Subgroup G) [N.Normal]
    (n : ℕ) : conjCoinvariantsMap ψ N n =
      (Rep.coinvariantsFunctor k (G ⧸ N)).map (quotientHomologyRepMap ψ N n) := (rfl)

/-- Naturality of `conjCoinvariantsMk` with respect to `ψ : A ⟶ B`. -/
@[reassoc] theorem conjCoinvariantsMk_naturality {A B : Rep.{u} k G} (ψ : A ⟶ B) (N : Subgroup G)
    [N.Normal] (n : ℕ) :
    groupHomology.map (MonoidHom.id N) ((Rep.resFunctor N.subtype).map ψ) n ≫
        conjCoinvariantsMk B N n =
      conjCoinvariantsMk A N n ≫ conjCoinvariantsMap ψ N n :=
  ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl

@[simp, grind =] theorem conjCoinvariantsMap_mk {A B : Rep.{u} k G} (ψ : A ⟶ B) (N : Subgroup G)
    [N.Normal] (n : ℕ) (x : groupHomology (Rep.res N.subtype A) n) :
    (conjCoinvariantsMap ψ N n).hom ((conjCoinvariantsMk A N n).hom x) =
      (conjCoinvariantsMk B N n).hom
        ((groupHomology.map (MonoidHom.id N) ((Rep.resFunctor N.subtype).map ψ) n).hom x) := (rfl)

/-- Naturality of `coresFromConjCoinvariants` with respect to `ψ : A ⟶ B`. -/
@[reassoc] theorem coresFromConjCoinvariants_naturality {A B : Rep.{u} k G} (ψ : A ⟶ B)
    (N : Subgroup G) [N.Normal] (n : ℕ) :
    conjCoinvariantsMap ψ N n ≫ coresFromConjCoinvariants B N n =
      coresFromConjCoinvariants A N n ≫ groupHomology.map (MonoidHom.id G) ψ n := by
  refine (cancel_epi (conjCoinvariantsMk A N n)).1 ?_
  rw [← Category.assoc, ← conjCoinvariantsMk_naturality, Category.assoc,
    conjCoinvariantsMk_comp_coresFromConjCoinvariants, ← Category.assoc,
    conjCoinvariantsMk_comp_coresFromConjCoinvariants, ← groupHomology.map_comp,
    ← groupHomology.map_comp]
  exact groupHomology.map_congr rfl (by ext a; rfl) n

/-- For `N`-trivial `A`, `conjActMap` maps `mkH1OfIsTrivial ... x a` to `[g x g⁻¹] ⊗ A.ρ g a`. -/
@[simp] theorem conjActMap_mkH1OfIsTrivial (A : Rep.{u} k G) (N : Subgroup G) [N.Normal]
    [(Rep.res N.subtype A).IsTrivial] (g : G) (x : Additive (Group.Abelianization N)) (a : A) :
    (conjActMap A N g 1).hom (mkH1OfIsTrivial (Rep.res N.subtype A) x a) =
      mkH1OfIsTrivial (Rep.res N.subtype A)
        ((Group.Abelianization.map (normalConjHom N g)).toAdditive x) (A.ρ g a) := by
  rw [conjActMap_def]
  exact TauCeti.groupHomology.map_mkH1OfIsTrivial (normalConjHom N g) (normalConjResHom A N g) x a

/-- For `N`-trivial `A`, `H1AddEquivOfIsTrivial` carries `conjActMap` to `c_g^{ab} ⊗ A.ρ g`. -/
theorem H1AddEquivOfIsTrivial_conjActMap (A : Rep.{u} k G) (N : Subgroup G) [N.Normal]
    [(Rep.res N.subtype A).IsTrivial] (g : G) (y : groupHomology (Rep.res N.subtype A) 1) :
    H1AddEquivOfIsTrivial (Rep.res N.subtype A) ((conjActMap A N g 1).hom y) =
      TensorProduct.map
        (AddMonoidHom.toIntLinearMap (Group.Abelianization.map (normalConjHom N g)).toAdditive)
        ((A.ρ g).restrictScalars ℤ) (H1AddEquivOfIsTrivial (Rep.res N.subtype A) y) := by
  rw [conjActMap_def]
  exact TauCeti.groupHomology.H1AddEquivOfIsTrivial_map (normalConjHom N g)
    (normalConjResHom A N g) y

end NormalSubgroup

/-! ### Concrete `C₃ ⋊ C₂` conjugation calculation and non-vacuity witnesses -/

section Witnesses

namespace DihedralThree

open groupCohomology.DihedralThree
  (normalSubgroup trivialRep reflElem rotGen rotElem rotElem_mem_normalSubgroup)

private lemma rotGen_left_toAdd_ne_zero : rotGen.val.left.toAdd ≠ 0 := fun h ↦
  groupCohomology.DihedralThree.rotElem_ne_one <| by
    have hr : rotElem.right = 1 := rotElem_mem_normalSubgroup
    have hl : rotElem.left = 1 := Multiplicative.toAdd.injective h
    ext <;> simp [hl, hr]

private lemma rotGen_left_toAdd_mul_self :
    rotGen.val.left.toAdd * rotGen.val.left.toAdd = 1 := by
  have hne := rotGen_left_toAdd_ne_zero
  generalize rotGen.val.left.toAdd = c at hne ⊢
  revert c hne; decide

/-- Canonical multiplicative isomorphism `normalSubgroup ≃* Multiplicative (ZMod 3)` sending
`rotGen` to `Multiplicative.ofAdd 1`. -/
def normalMulEquiv : normalSubgroup ≃* Multiplicative (ZMod 3) where
  toFun n := Multiplicative.ofAdd (rotGen.val.left.toAdd * n.val.left.toAdd)
  invFun z := ⟨SemidirectProduct.inl (Multiplicative.ofAdd (rotGen.val.left.toAdd * z.toAdd)), rfl⟩
  left_inv n := Subtype.ext <| by
    have hr : n.val.right = 1 := n.property
    ext
    · change Multiplicative.ofAdd (rotGen.val.left.toAdd *
        (rotGen.val.left.toAdd * n.val.left.toAdd)) =
        n.val.left
      rw [← mul_assoc, rotGen_left_toAdd_mul_self, one_mul, ofAdd_toAdd]
    · simp [hr]
  right_inv z := by
    change Multiplicative.ofAdd (rotGen.val.left.toAdd * (rotGen.val.left.toAdd * z.toAdd)) = z
    rw [← mul_assoc, rotGen_left_toAdd_mul_self, one_mul, ofAdd_toAdd]
  map_mul' x y := by
    have hx : x.val.right = 1 := x.property
    apply Multiplicative.toAdd.injective
    simp only [toAdd_ofAdd, toAdd_mul, Subgroup.coe_mul, SemidirectProduct.mul_left, hx, map_one,
      MulAut.one_apply, mul_add]

/-- `normalMulEquiv` maps `rotGen` to `Multiplicative.ofAdd 1`. -/
@[simp] theorem normalMulEquiv_rotGen : normalMulEquiv rotGen = Multiplicative.ofAdd 1 := by
  change Multiplicative.ofAdd (rotGen.val.left.toAdd * rotGen.val.left.toAdd) = _
  rw [rotGen_left_toAdd_mul_self]

/-- Canonical additive isomorphism `Additive (Abelianization normalSubgroup) ≃+ ZMod 3`. -/
def normalAbelianizationAddEquiv : Additive (Group.Abelianization normalSubgroup) ≃+ ZMod 3 where
  toFun x := (Group.Abelianization.lift normalMulEquiv.toMonoidHom x.toMul).toAdd
  invFun z :=
    Additive.ofMul (Group.Abelianization.of (normalMulEquiv.symm (Multiplicative.ofAdd z)))
  left_inv x := by
    obtain ⟨n, rfl⟩ : ∃ n : normalSubgroup, Additive.ofMul (Group.Abelianization.of n) = x :=
      QuotientGroup.mk'_surjective _ x.toMul
    simp
  right_inv z := by simp
  map_add' x y := by
    change (Group.Abelianization.lift normalMulEquiv.toMonoidHom (x.toMul * y.toMul)).toAdd = _
    rw [map_mul]; rfl

private def zmodThreeTensorLinearEquiv : (ZMod 3 ⊗[ℤ] ZMod 3) ≃ₗ[ℤ] ZMod 3 :=
  LinearEquiv.ofLinearMap (TensorProduct.lift (LinearMap.mul ℤ (ZMod 3)))
    (TensorProduct.mk ℤ (ZMod 3) (ZMod 3) 1) (LinearMap.ext fun z ↦ one_mul z)
    (TensorProduct.ext <| LinearMap.ext fun a ↦ LinearMap.ext fun b ↦ by
      change (1 : ZMod 3) ⊗ₜ[ℤ] (a * b) = a ⊗ₜ[ℤ] b
      have ha : a = (a.val : ℤ) • (1 : ZMod 3) := by
        rw [zsmul_eq_mul, mul_one, Int.cast_natCast, ZMod.natCast_zmod_val]
      have hab : a * b = (a.val : ℤ) • b := by
        rw [zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
      rw [hab, TensorProduct.tmul_smul, TensorProduct.smul_tmul', ← ha])

/-- Explicit `ℤ`-linear isomorphism `H₁(C₃, Res_{C₃} (ZMod 3)) ≃ₗ[ℤ] ZMod 3`. -/
noncomputable def dihedralThreeH1LinearEquiv :
    groupHomology (Rep.res normalSubgroup.subtype trivialRep) 1 ≃ₗ[ℤ] ZMod 3 :=
  ((AddEquiv.toIntLinearEquiv
    (H1AddEquivOfIsTrivial (Rep.res normalSubgroup.subtype trivialRep))).trans
    (TensorProduct.congr (AddEquiv.toIntLinearEquiv normalAbelianizationAddEquiv)
      (LinearEquiv.refl ℤ (ZMod 3)))).trans zmodThreeTensorLinearEquiv

@[simp] theorem dihedralThreeH1LinearEquiv_mkH1 (n : normalSubgroup) (z : ZMod 3) :
    dihedralThreeH1LinearEquiv
      (mkH1OfIsTrivial (Rep.res normalSubgroup.subtype trivialRep)
        (Additive.ofMul (Group.Abelianization.of n)) z) = (normalMulEquiv n).toAdd * z := by
  change zmodThreeTensorLinearEquiv
      ((TensorProduct.congr (AddEquiv.toIntLinearEquiv normalAbelianizationAddEquiv)
        (LinearEquiv.refl ℤ (ZMod 3)))
        (H1AddEquivOfIsTrivial (Rep.res normalSubgroup.subtype trivialRep)
          (H1π _ ((cycles₁IsoOfIsTrivial _).inv (Finsupp.single n z))))) = _
  rw [H1AddEquivOfIsTrivial_single]; rfl

/-- Canonical generator `z₀ ∈ H₁(C₃, Res_{C₃} (ZMod 3))` mapped to `1 : ZMod 3`. -/
noncomputable def h1Gen : groupHomology (Rep.res normalSubgroup.subtype trivialRep) 1 :=
  dihedralThreeH1LinearEquiv.symm 1

@[simp] theorem dihedralThreeH1LinearEquiv_h1Gen : dihedralThreeH1LinearEquiv h1Gen = 1 :=
  dihedralThreeH1LinearEquiv.apply_symm_apply 1

/-- Explicit cycle formula `h1Gen = mkH1OfIsTrivial ... [rotGen] 1`. -/
theorem h1Gen_eq_mkH1 : h1Gen =
    mkH1OfIsTrivial (Rep.res normalSubgroup.subtype trivialRep)
      (Additive.ofMul (Group.Abelianization.of rotGen)) 1 := by
  apply dihedralThreeH1LinearEquiv.injective
  rw [dihedralThreeH1LinearEquiv_h1Gen, dihedralThreeH1LinearEquiv_mkH1, normalMulEquiv_rotGen,
    toAdd_ofAdd, mul_one]

/-- The generator `h1Gen` of `H₁(C₃, Res_{C₃} (ZMod 3))` is nonzero. -/
theorem h1Gen_ne_zero : h1Gen ≠ 0 := fun h ↦ by
  have h1 := congrArg dihedralThreeH1LinearEquiv h; simp at h1

/-- `H₁(C₃, Res_{C₃} (ZMod 3))` is a nontrivial module. -/
instance instNontrivialH1 :
    Nontrivial (groupHomology (Rep.res normalSubgroup.subtype trivialRep) 1) :=
  ⟨h1Gen, 0, h1Gen_ne_zero⟩

/-- Conjugation by the reflection `reflElem` acts as negation on `H₁(C₃, Res_{C₃} (ZMod 3))`. -/
@[simp] theorem conjActMap_reflElem_apply
    (z : groupHomology (Rep.res normalSubgroup.subtype trivialRep) 1) :
    (conjActMap trivialRep normalSubgroup reflElem 1).hom z = -z := by
  have hz : z = (dihedralThreeH1LinearEquiv z).val • h1Gen := by
    apply dihedralThreeH1LinearEquiv.injective
    rw [map_nsmul, dihedralThreeH1LinearEquiv_h1Gen, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  rw [hz, map_nsmul, ← smul_neg]; congr 1
  apply dihedralThreeH1LinearEquiv.injective
  rw [h1Gen_eq_mkH1, conjActMap_mkH1OfIsTrivial, map_neg,
    show (Group.Abelianization.map (normalConjHom normalSubgroup reflElem)).toAdditive
      (Additive.ofMul (Group.Abelianization.of rotGen)) =
      Additive.ofMul (Group.Abelianization.of (normalConjHom normalSubgroup reflElem rotGen))
        from rfl,
    dihedralThreeH1LinearEquiv_mkH1, dihedralThreeH1LinearEquiv_mkH1]
  have hconj : normalConjHom normalSubgroup reflElem rotGen = rotGen⁻¹ := by
    apply Subtype.ext; rw [coe_normalConjHom_apply, Subgroup.coe_inv]
    have h := congrArg (fun x ↦ (reflElem * x * reflElem⁻¹)⁻¹)
      groupCohomology.DihedralThree.reflElem_conj_rotElem
    simpa [mul_assoc] using h.symm
  rw [hconj, Rep.trivial_ρ_apply, map_inv, toAdd_inv, neg_mul]

/-- Conjugation by `reflElem` sends `h1Gen` to `-h1Gen`. -/
theorem conjActMap_reflElem_h1Gen :
    (conjActMap trivialRep normalSubgroup reflElem 1).hom h1Gen = -h1Gen :=
  conjActMap_reflElem_apply h1Gen

/-- Conjugation by `reflElem` moves `h1Gen` (`α_{s, 1}(z₀) ≠ z₀`). -/
theorem conjActMap_reflElem_h1Gen_ne :
    (conjActMap trivialRep normalSubgroup reflElem 1).hom h1Gen ≠ h1Gen := by
  rw [conjActMap_reflElem_h1Gen]; intro h
  have h1 := congrArg dihedralThreeH1LinearEquiv h
  rw [map_neg, dihedralThreeH1LinearEquiv_h1Gen] at h1; revert h1; decide

/-- Conjugation by the non-identity normal generator `rotElem ∈ normalSubgroup` fixes `h1Gen`. -/
theorem conjActMap_rotElem_h1Gen :
    (conjActMap trivialRep normalSubgroup rotElem 1).hom h1Gen = h1Gen := by
  rw [conjActMap_eq_id_of_mem _ _ rotElem_mem_normalSubgroup 1, ModuleCat.id_apply]

/-- On `C₃ ⋊ C₂` with trivial `ZMod 3` coefficients, `Coinvariants.ker = ⊤`. -/
@[simp] theorem conjCoinvariantsKer_eq_top :
    Coinvariants.ker (homologyConjRepresentation trivialRep normalSubgroup 1) = ⊤ := by
  rw [eq_top_iff]; intro z _
  have hmem := Coinvariants.sub_mem_ker
    (ρ := homologyConjRepresentation trivialRep normalSubgroup 1) reflElem z
  rw [homologyConjRepresentation_apply, conjActMap_reflElem_apply] at hmem
  have h3 : (3 : ℕ) • z = 0 := by
    apply dihedralThreeH1LinearEquiv.injective
    rw [map_nsmul, map_zero, nsmul_eq_mul, show ((3 : ℕ) : ZMod 3) = 0 by decide, zero_mul]
  have hz : z = (3 : ℕ) • z + (-z - z) := by
    change z = ((2 + 1 : ℕ) • z) + (-z - z); rw [succ_nsmul, two_nsmul]; abel
  rw [hz, h3, zero_add]; exact hmem

/-- `conjCoinvariants trivialRep normalSubgroup 1` is a subsingleton (`H₁(C₃, ZMod 3)_{C₂} = 0`). -/
instance instSubsingletonConjCoinvariants :
    Subsingleton (conjCoinvariants trivialRep normalSubgroup 1) :=
  subsingleton_iff_forall_eq 0 |>.2 fun q ↦ by
    obtain ⟨z, rfl⟩ := Coinvariants.mk_surjective _ q
    exact (conjCoinvariantsMk_eq_zero_iff trivialRep normalSubgroup 1).2
      (conjCoinvariantsKer_eq_top ▸ Submodule.mem_top)

end DihedralThree

/-- Non-tautology witness: on `C₃ ⋊ C₂`, the reflection acts nontrivially on `H₁(C₃, ZMod 3)`. -/
theorem exists_conjActMap_ne_self :
    ∃ (G : Type) (_ : Group G) (_ : Nontrivial G) (N : Subgroup G) (_ : N.Normal)
      (A : Rep ℤ G) (g : G) (x : groupHomology (Rep.res N.subtype A) 1),
      (conjActMap A N g 1).hom x ≠ x :=
  ⟨groupCohomology.DihedralThree, inferInstance, inferInstance,
    groupCohomology.DihedralThree.normalSubgroup, inferInstance,
    groupCohomology.DihedralThree.trivialRep, groupCohomology.DihedralThree.reflElem,
    DihedralThree.h1Gen, DihedralThree.conjActMap_reflElem_h1Gen_ne⟩

/-- Witness: `H₁(N, Res_N A)` nontrivial while `conjCoinvariants A N 1` is a subsingleton. -/
theorem exists_nontrivial_H1_and_subsingleton_conjCoinvariants :
    ∃ (G : Type) (_ : Group G) (_ : Nontrivial G) (N : Subgroup G) (_ : N.Normal) (A : Rep ℤ G),
      Nontrivial (groupHomology (Rep.res N.subtype A) 1) ∧
        Subsingleton (conjCoinvariants A N 1) :=
  ⟨groupCohomology.DihedralThree, inferInstance, inferInstance,
    groupCohomology.DihedralThree.normalSubgroup, inferInstance,
    groupCohomology.DihedralThree.trivialRep, inferInstance, inferInstance⟩

/-- Non-vacuity witness for inner-automorphism triviality on `C₃ ⋊ C₂`. -/
theorem exists_nontrivial_innerConj_eq_id :
    ∃ (G : Type) (_ : Group G) (_ : Nontrivial G) (N : Subgroup G) (_ : N.Normal)
      (A : Rep ℤ G) (g : G) (_ : g ∈ N) (_ : g ≠ 1)
      (x : groupHomology (Rep.res N.subtype A) 1),
      x ≠ 0 ∧ (conjActMap A N g 1).hom x = x :=
  ⟨groupCohomology.DihedralThree, inferInstance, inferInstance,
    groupCohomology.DihedralThree.normalSubgroup, inferInstance,
    groupCohomology.DihedralThree.trivialRep, groupCohomology.DihedralThree.rotElem,
    groupCohomology.DihedralThree.rotElem_mem_normalSubgroup,
    groupCohomology.DihedralThree.rotElem_ne_one, DihedralThree.h1Gen, DihedralThree.h1Gen_ne_zero,
    DihedralThree.conjActMap_rotElem_h1Gen⟩

end Witnesses

end groupHomology

end
