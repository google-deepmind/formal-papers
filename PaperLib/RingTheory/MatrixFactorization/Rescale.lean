module

public import PaperLib.RingTheory.MatrixFactorization.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import TauCeti.CommutativeAlgebra.MatrixFactorization.Shift

/-!
# Unit Rescaling Equivalences and Factored-Potential Matrix Factorizations

Two reusable Layer 3 additions to `TauCeti.MatrixFactorization` over a commutative ring `S`:

* **Potential transport and unit-rescaling equivalences**: `castEquiv` along `w = w'`, and for any
  unit `u : Sˣ`, the additive `S`-linear `rescaleFunctor u : MF(S, w) ⥤ MF(S, u • w)` sending
  `(X₀, X₁, d₀, d₁)` to `(X₀, X₁, u • d₀, d₁)`, with null-homotopy preservation/reflection,
  `parityShift` commutation (`rescaleFunctorCompParityShiftIso`), equivalence `rescaleEquiv u`
  satisfying `rescaleEquiv_one` and `rescaleEquiv_mul`, homotopy-category descent
  `HomotopyCategory.rescaleEquiv u` commuting with `[1]`, and `homotopyAnnihilator` invariance.
* **Factored-potential and nodal rank-one factorizations**: for `a b : S`, `rankOneSwap`,
  `rankOneSwapIsoParityShift`, `HomotopyCategory.rankOneSwapIsoShiftOne`, and the shift-invariant
  direct sum `rankOneSum a b = rankOne a b rfl ⊞ rankOneSwap a b` with annihilator `(a, b)`. Over
  `MvPolynomial (Fin 2) k` for any nontrivial commutative ring `k` (in particular any field), both
  `rankOne (X 0) (X 1) rfl` and `rankOne (X 0) (X 1) rfl ⊞ rankOneSwap (X 0) (X 1)` are
  non-contractible and nonzero in `HMF(k[X₀, X₁], X₀ X₁)`, while `rankOne (X 0) 1 rfl` vanishes.

## Main declarations

* `castFunctor`, `castEquiv`, `rescaleFunctor`, `rescaleFunctor_additive`,
  `rescaleFunctor_linear`, `rescaleFunctor_map_mem_nullHomotopic_iff`,
  `comap_rescaleFunctor_nullHomotopic`, `rescaleFunctorCompParityShiftIso`, `rescaleEquiv`,
  `rescaleEquiv_one`, `rescaleEquiv_mul`, `HomotopyCategory.rescaleFunctor`,
  `HomotopyCategory.rescaleEquiv`, `HomotopyCategory.rescaleFunctorCompShiftOneIso`,
  `homotopyAnnihilator_rescaleFunctor_obj`, `id_rescaleFunctor_obj_mem_nullHomotopic_iff`,
  `HomotopyCategory.isZero_rescaleFunctor_obj_iff`.
* `biprodIso`, `homotopyAnnihilator_limits_biprod`, `rankOneSwap`, `rankOneSwapIsoParityShift`,
  `HomotopyCategory.rankOneSwapIsoShiftOne`, `rankOneSum`, `parityShiftRankOneSumIso`,
  `homotopyAnnihilator_rankOneSum`, `id_rankOneSum_mem_nullHomotopic_iff_isCoprime`.
* `homotopyAnnihilator_rankOne_mvPolynomial_X_zero_X_one`,
  `not_id_rankOne_mvPolynomial_X_zero_X_one_mem_nullHomotopic`,
  `HomotopyCategory.not_isZero_rankOne_mvPolynomial_X_zero_X_one`,
  `not_id_rankOneSum_mvPolynomial_X_zero_X_one_mem_nullHomotopic`,
  `HomotopyCategory.not_isZero_rankOneSum_mvPolynomial_X_zero_X_one`,
  `id_rankOne_mvPolynomial_X_zero_one_mem_nullHomotopic`,
  `HomotopyCategory.isZero_rankOne_mvPolynomial_X_zero_one`.
-/

public section

universe u

namespace TauCeti.MatrixFactorization

open CategoryTheory CategoryTheory.Limits

/-! ### 1. Potential Transport Along Equal Potentials -/

section PotentialCast

variable {S : Type u} [CommRing S]

private theorem eqToHom_hom_f₀ {v : S} {X Y : MatrixFactorization S v} (h : X = Y) :
    (eqToHom h).hom.f₀ = eqToHom (congrArg (fun Z ↦ Z.obj.X₀) h) := by subst h; rfl

private theorem eqToHom_hom_f₁ {v : S} {X Y : MatrixFactorization S v} (h : X = Y) :
    (eqToHom h).hom.f₁ = eqToHom (congrArg (fun Z ↦ Z.obj.X₁) h) := by subst h; rfl

private theorem eq_eqToHom_comp_comp_eqToHom {C : Type*} [Category C]
    {A B A' B' : C} {f : A ⟶ B} {g : A' ⟶ B'} (hA : A = A') (hB : B = B') (h : HEq f g) :
    f = eqToHom hA ≫ g ≫ eqToHom hB.symm := by subst hA; subst hB; cases h; simp

private theorem mf_obj_ext {v : S} {X Y : MatrixFactorization S v}
    (hX₀ : X.obj.X₀ = Y.obj.X₀) (hX₁ : X.obj.X₁ = Y.obj.X₁)
    (hd₀ : HEq X.obj.d₀ Y.obj.d₀) (hd₁ : HEq X.obj.d₁ Y.obj.d₁) : X = Y := by
  cases X with | mk X hX => cases Y with | mk Y hY =>
  cases X; cases Y; simp only at hX₀ hX₁ hd₀ hd₁
  subst hX₀; subst hX₁; subst hd₀; subst hd₁; rfl

private theorem mf_functor_ext {v w : S} {F G : MatrixFactorization S v ⥤ MatrixFactorization S w}
    (hX₀ : ∀ X, (F.obj X).obj.X₀ = (G.obj X).obj.X₀)
    (hX₁ : ∀ X, (F.obj X).obj.X₁ = (G.obj X).obj.X₁)
    (hd₀ : ∀ X, HEq (F.obj X).obj.d₀ (G.obj X).obj.d₀)
    (hd₁ : ∀ X, HEq (F.obj X).obj.d₁ (G.obj X).obj.d₁)
    (hf₀ : ∀ {X Y} (f : X ⟶ Y), HEq (F.map f).hom.f₀ (G.map f).hom.f₀)
    (hf₁ : ∀ {X Y} (f : X ⟶ Y), HEq (F.map f).hom.f₁ (G.map f).hom.f₁) : F = G := by
  refine CategoryTheory.Functor.ext (fun X ↦ mf_obj_ext (hX₀ X) (hX₁ X) (hd₀ X) (hd₁ X)) ?_
  intro X Y f
  apply ObjectProperty.hom_ext; apply CurvedDuplex.hom_ext
  · rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
      CurvedDuplex.comp_f₀, CurvedDuplex.comp_f₀, eqToHom_hom_f₀, eqToHom_hom_f₀]
    exact eq_eqToHom_comp_comp_eqToHom (hX₀ X) (hX₀ Y) (hf₀ f)
  · rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
      CurvedDuplex.comp_f₁, CurvedDuplex.comp_f₁, eqToHom_hom_f₁, eqToHom_hom_f₁]
    exact eq_eqToHom_comp_comp_eqToHom (hX₁ X) (hX₁ Y) (hf₁ f)

/-- Componentwise transport functor `MF(S, w) ⥤ MF(S, w')` along `h : w = w'`, keeping modules,
differentials, and morphism components definitionally unchanged. -/
@[expose] def castFunctor {w w' : S} (h : w = w') :
    MatrixFactorization S w ⥤ MatrixFactorization S w' where
  obj X := ofCurvedDuplex
    { X₀ := X.obj.X₀, X₁ := X.obj.X₁, d₀ := X.obj.d₀, d₁ := X.obj.d₁
      d₀_comp_d₁ := h ▸ X.obj.d₀_comp_d₁, d₁_comp_d₀ := h ▸ X.obj.d₁_comp_d₀ }
    X.property.1 X.property.2
  map f := ⟨{ f₀ := f.hom.f₀, f₁ := f.hom.f₁, comm₀ := f.hom.comm₀, comm₁ := f.hom.comm₁ }⟩
  map_id _ := by apply ObjectProperty.hom_ext; apply CurvedDuplex.hom_ext <;> rfl
  map_comp _ _ := by apply ObjectProperty.hom_ext; apply CurvedDuplex.hom_ext <;> rfl

@[simp] theorem castFunctor_obj_X₀ {w w' : S} (h : w = w') (X : MatrixFactorization S w) :
    ((castFunctor h).obj X).obj.X₀ = X.obj.X₀ := rfl

@[simp] theorem castFunctor_obj_X₁ {w w' : S} (h : w = w') (X : MatrixFactorization S w) :
    ((castFunctor h).obj X).obj.X₁ = X.obj.X₁ := rfl

@[simp] theorem castFunctor_obj_d₀ {w w' : S} (h : w = w') (X : MatrixFactorization S w) :
    ((castFunctor h).obj X).obj.d₀ = X.obj.d₀ := rfl

@[simp] theorem castFunctor_obj_d₁ {w w' : S} (h : w = w') (X : MatrixFactorization S w) :
    ((castFunctor h).obj X).obj.d₁ = X.obj.d₁ := rfl

@[simp] theorem castFunctor_map_f₀ {w w' : S} (h : w = w') {X Y : MatrixFactorization S w}
    (f : X ⟶ Y) : ((castFunctor h).map f).hom.f₀ = f.hom.f₀ := rfl

@[simp] theorem castFunctor_map_f₁ {w w' : S} (h : w = w') {X Y : MatrixFactorization S w}
    (f : X ⟶ Y) : ((castFunctor h).map f).hom.f₁ = f.hom.f₁ := rfl

/-- Potential transport along `w = w'` is an additive functor. -/
instance castFunctor_additive {w w' : S} (h : w = w') : (castFunctor h).Additive where
  map_add := by intro _ _ _ _; apply ObjectProperty.hom_ext; apply CurvedDuplex.hom_ext <;> rfl

/-- Potential transport along `w = w'` is `S`-linear. -/
instance castFunctor_linear {w w' : S} (h : w = w') : (castFunctor h).Linear S where
  map_smul := by intro _ _ _ _; apply ObjectProperty.hom_ext; apply CurvedDuplex.hom_ext <;> rfl

/-- Transport along reflexivity `rfl : w = w` is the identity functor. -/
@[simp] theorem castFunctor_rfl (w : S) :
    castFunctor (S := S) (rfl : w = w) = 𝟭 (MatrixFactorization S w) :=
  mf_functor_ext (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)
    (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)

/-- Potential transport composes strictly along transitivity of equalities. -/
@[simp] theorem castFunctor_comp {w₁ w₂ w₃ : S} (h₁ : w₁ = w₂) (h₂ : w₂ = w₃) :
    castFunctor h₁ ⋙ castFunctor h₂ = castFunctor (h₁.trans h₂) := by
  subst h₁; subst h₂
  exact mf_functor_ext (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)
    (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)

/-- Potential transport along `w = w'` is an equivalence of categories. -/
@[expose, simps] def castEquiv {w w' : S} (h : w = w') :
    MatrixFactorization S w ≌ MatrixFactorization S w' where
  functor := castFunctor h
  inverse := castFunctor h.symm
  unitIso := NatIso.ofComponents
    (fun X ↦ ObjectProperty.isoMk (P := isProjective S w)
      (CurvedDuplex.isoMk (Iso.refl X.obj.X₀) (Iso.refl X.obj.X₁) (by simp) (by simp)))
    (fun _ ↦ by
      apply ObjectProperty.hom_ext; apply CurvedDuplex.hom_ext <;>
        exact (Category.comp_id _).trans (Category.id_comp _).symm)
  counitIso := NatIso.ofComponents
    (fun Y ↦ ObjectProperty.isoMk (P := isProjective S w')
      (CurvedDuplex.isoMk (Iso.refl Y.obj.X₀) (Iso.refl Y.obj.X₁) (by simp) (by simp)))
    (fun _ ↦ by
      apply ObjectProperty.hom_ext; apply CurvedDuplex.hom_ext <;>
        exact (Category.comp_id _).trans (Category.id_comp _).symm)
  functor_unitIso_comp _ := by
    apply ObjectProperty.hom_ext; apply CurvedDuplex.hom_ext <;> exact Category.id_comp _

instance castEquiv_functor_additive {w w' : S} (h : w = w') :
    (castEquiv h).functor.Additive :=
  inferInstanceAs (castFunctor h).Additive

end PotentialCast

/-! ### 2. Unit-Rescaling Equivalence `MF(S, w) ≌ MF(S, u • w)` and `HMF(S, w) ≌ HMF(S, u • w)` -/

section UnitRescaling

variable {S : Type u} [CommRing S] {w : S}

/-- For a unit `u : Sˣ`, the **unit-rescaling functor** `MF(S, w) ⥤ MF(S, u • w)` sends
`(X₀, X₁, d₀, d₁)` to `(X₀, X₁, u • d₀, d₁)` and acts identically on morphisms `(f₀, f₁)`. -/
@[expose] def rescaleFunctor (u : Sˣ) :
    MatrixFactorization S w ⥤ MatrixFactorization S (u • w) where
  obj X := ofCurvedDuplex
    { X₀ := X.obj.X₀
      X₁ := X.obj.X₁
      d₀ := u • X.obj.d₀
      d₁ := X.obj.d₁
      d₀_comp_d₁ := by
        rw [Units.smul_def, Linear.smul_comp, X.obj.d₀_comp_d₁, ← mul_smul, Units.smul_def,
          smul_eq_mul]
      d₁_comp_d₀ := by
        rw [Units.smul_def, Linear.comp_smul, X.obj.d₁_comp_d₀, ← mul_smul, Units.smul_def,
          smul_eq_mul] }
    X.property.1 X.property.2
  map {X Y} f :=
    ⟨{ f₀ := f.hom.f₀
       f₁ := f.hom.f₁
       comm₀ := by
         change f.hom.f₀ ≫ (u • Y.obj.d₀) = (u • X.obj.d₀) ≫ f.hom.f₁
         rw [Units.smul_def, Units.smul_def, Linear.comp_smul, Linear.smul_comp, f.hom.comm₀]
       comm₁ := f.hom.comm₁ }⟩
  map_id _ := by apply ObjectProperty.hom_ext; apply CurvedDuplex.hom_ext <;> rfl
  map_comp _ _ := by apply ObjectProperty.hom_ext; apply CurvedDuplex.hom_ext <;> rfl

@[simp] theorem rescaleFunctor_obj_X₀ (u : Sˣ) (X : MatrixFactorization S w) :
    ((rescaleFunctor (S := S) (w := w) u).obj X).obj.X₀ = X.obj.X₀ := rfl

@[simp] theorem rescaleFunctor_obj_X₁ (u : Sˣ) (X : MatrixFactorization S w) :
    ((rescaleFunctor (S := S) (w := w) u).obj X).obj.X₁ = X.obj.X₁ := rfl

@[simp] theorem rescaleFunctor_obj_d₀ (u : Sˣ) (X : MatrixFactorization S w) :
    ((rescaleFunctor (S := S) (w := w) u).obj X).obj.d₀ = u • X.obj.d₀ := rfl

@[simp] theorem rescaleFunctor_obj_d₁ (u : Sˣ) (X : MatrixFactorization S w) :
    ((rescaleFunctor (S := S) (w := w) u).obj X).obj.d₁ = X.obj.d₁ := rfl

@[simp] theorem rescaleFunctor_map_f₀ (u : Sˣ) {X Y : MatrixFactorization S w} (f : X ⟶ Y) :
    ((rescaleFunctor (S := S) (w := w) u).map f).hom.f₀ = f.hom.f₀ := rfl

@[simp] theorem rescaleFunctor_map_f₁ (u : Sˣ) {X Y : MatrixFactorization S w} (f : X ⟶ Y) :
    ((rescaleFunctor (S := S) (w := w) u).map f).hom.f₁ = f.hom.f₁ := rfl

/-- Unit rescaling `rescaleFunctor u` is an additive functor. -/
instance rescaleFunctor_additive (u : Sˣ) :
    (rescaleFunctor (S := S) (w := w) u).Additive where
  map_add := by intro _ _ _ _; apply ObjectProperty.hom_ext; apply CurvedDuplex.hom_ext <;> rfl

/-- Unit rescaling `rescaleFunctor u` is an `S`-linear functor. -/
instance rescaleFunctor_linear (u : Sˣ) :
    (rescaleFunctor (S := S) (w := w) u).Linear S where
  map_smul := by intro _ _ _ _; apply ObjectProperty.hom_ext; apply CurvedDuplex.hom_ext <;> rfl

/-- `rescaleFunctor u` preserves and reflects null-homotopic morphisms: an odd homotopy `(h₀, h₁)`
in `MF(S, w)` corresponds to `(h₀, u⁻¹ • h₁)` in `MF(S, u • w)`. -/
theorem rescaleFunctor_map_mem_nullHomotopic_iff (u : Sˣ)
    {X Y : MatrixFactorization S w} (f : X ⟶ Y) :
    (rescaleFunctor (S := S) (w := w) u).map f ∈ (nullHomotopic (S := S) (w := u • w)).hom _ _ ↔
      f ∈ (nullHomotopic (S := S) (w := w)).hom X Y := by
  simp only [mem_nullHomotopic_iff]
  constructor
  · rintro ⟨k₀, k₁, hk⟩
    let k₀' : X.obj.X₀ ⟶ Y.obj.X₁ := k₀
    let k₁' : X.obj.X₁ ⟶ Y.obj.X₀ := k₁
    refine ⟨k₀', u • k₁', CurvedDuplex.hom_ext ?_ ?_⟩
    · have h0 := congrArg CurvedDuplex.Hom.f₀ hk
      rw [CurvedDuplex.nullHomotopicMap_f₀] at h0
      change (u • X.obj.d₀) ≫ k₁' + k₀' ≫ Y.obj.d₁ = f.hom.f₀ at h0
      rw [CurvedDuplex.nullHomotopicMap_f₀]
      change X.obj.d₀ ≫ (u • k₁') + k₀' ≫ Y.obj.d₁ = f.hom.f₀
      rw [Units.smul_def, Linear.comp_smul]; rw [Units.smul_def, Linear.smul_comp] at h0; exact h0
    · have h1 := congrArg CurvedDuplex.Hom.f₁ hk
      rw [CurvedDuplex.nullHomotopicMap_f₁] at h1
      change X.obj.d₁ ≫ k₀' + k₁' ≫ (u • Y.obj.d₀) = f.hom.f₁ at h1
      rw [CurvedDuplex.nullHomotopicMap_f₁]
      change X.obj.d₁ ≫ k₀' + (u • k₁') ≫ Y.obj.d₀ = f.hom.f₁
      rw [Units.smul_def, Linear.smul_comp]; rw [Units.smul_def, Linear.comp_smul] at h1; exact h1
  · rintro ⟨h₀, h₁, hh⟩
    let h₀' : ((rescaleFunctor (S := S) (w := w) u).obj X).obj.X₀ ⟶
        ((rescaleFunctor (S := S) (w := w) u).obj Y).obj.X₁ := h₀
    let h₁' : ((rescaleFunctor (S := S) (w := w) u).obj X).obj.X₁ ⟶
        ((rescaleFunctor (S := S) (w := w) u).obj Y).obj.X₀ := u⁻¹ • h₁
    refine ⟨h₀', h₁', CurvedDuplex.hom_ext ?_ ?_⟩
    · have h0 := congrArg CurvedDuplex.Hom.f₀ hh
      rw [CurvedDuplex.nullHomotopicMap_f₀] at h0
      rw [CurvedDuplex.nullHomotopicMap_f₀]
      change (u • X.obj.d₀) ≫ (u⁻¹ • h₁) + h₀ ≫ Y.obj.d₁ = f.hom.f₀
      rw [Units.smul_def, Units.smul_def, Linear.smul_comp, Linear.comp_smul, ← mul_smul,
        Units.mul_inv, one_smul]; exact h0
    · have h1 := congrArg CurvedDuplex.Hom.f₁ hh
      rw [CurvedDuplex.nullHomotopicMap_f₁] at h1
      rw [CurvedDuplex.nullHomotopicMap_f₁]
      change X.obj.d₁ ≫ h₀ + (u⁻¹ • h₁) ≫ (u • Y.obj.d₀) = f.hom.f₁
      rw [Units.smul_def, Units.smul_def, Linear.smul_comp, Linear.comp_smul, ← mul_smul,
        Units.inv_mul, one_smul]; exact h1

/-- Pulling back `nullHomotopic` along `rescaleFunctor u` recovers `nullHomotopic`. -/
@[simp] theorem comap_rescaleFunctor_nullHomotopic (u : Sˣ) :
    (nullHomotopic (S := S) (w := u • w)).comap (rescaleFunctor (S := S) (w := w) u) =
      nullHomotopic (S := S) (w := w) := by
  ext X Y f; rw [MorphismIdeal.mem_comap_hom]; exact rescaleFunctor_map_mem_nullHomotopic_iff u f

private def fgModuleUnitIso (u : Sˣ) (P : FGModuleCat.{u} S) : P ≅ P where
  hom := (u : S) • 𝟙 P
  inv := ((u⁻¹ : Sˣ) : S) • 𝟙 P
  hom_inv_id := by rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, ← mul_smul,
    Units.mul_inv, one_smul]
  inv_hom_id := by rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, ← mul_smul,
    Units.inv_mul, one_smul]

/-- `rescaleFunctor u` commutes naturally with `parityShift` via the componentwise isomorphism
`(𝟙 X₁, u • 𝟙 X₀)`. -/
def rescaleFunctorCompParityShiftIso (u : Sˣ) :
    rescaleFunctor (S := S) (w := w) u ⋙ parityShift (S := S) (w := u • w) ≅
      parityShift (S := S) (w := w) ⋙ rescaleFunctor (S := S) (w := w) u :=
  NatIso.ofComponents
    (fun X ↦ ObjectProperty.isoMk (P := isProjective S (u • w))
      (CurvedDuplex.isoMk (Iso.refl X.obj.X₁) (fgModuleUnitIso u X.obj.X₀)
        (by
          change 𝟙 X.obj.X₁ ≫ (u • (-X.obj.d₁)) = (-X.obj.d₁) ≫ ((u : S) • 𝟙 X.obj.X₀)
          rw [Category.id_comp, Units.smul_def, Linear.comp_smul, Category.comp_id])
        (by
          change ((u : S) • 𝟙 X.obj.X₀) ≫ (-X.obj.d₀) = (-(u • X.obj.d₀)) ≫ 𝟙 X.obj.X₁
          rw [Category.comp_id, Units.smul_def, Linear.smul_comp, Category.id_comp, smul_neg])))
    (fun f ↦ by
      apply ObjectProperty.hom_ext; apply CurvedDuplex.hom_ext
      · change f.hom.f₁ ≫ 𝟙 _ = 𝟙 _ ≫ f.hom.f₁; simp
      · change f.hom.f₀ ≫ ((u : S) • 𝟙 _) = ((u : S) • 𝟙 _) ≫ f.hom.f₀
        rw [Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp])

@[simp] theorem rescaleFunctorCompParityShiftIso_hom_app_f₀ (u : Sˣ)
    (X : MatrixFactorization S w) :
    ((rescaleFunctorCompParityShiftIso (S := S) (w := w) u).hom.app X).hom.f₀ = 𝟙 X.obj.X₁ := by
  unfold rescaleFunctorCompParityShiftIso; rfl

@[simp] theorem rescaleFunctorCompParityShiftIso_hom_app_f₁ (u : Sˣ)
    (X : MatrixFactorization S w) :
    ((rescaleFunctorCompParityShiftIso (S := S) (w := w) u).hom.app X).hom.f₁ =
      u • 𝟙 X.obj.X₀ := by unfold rescaleFunctorCompParityShiftIso fgModuleUnitIso; rfl

@[simp] theorem rescaleFunctorCompParityShiftIso_inv_app_f₀ (u : Sˣ)
    (X : MatrixFactorization S w) :
    ((rescaleFunctorCompParityShiftIso (S := S) (w := w) u).inv.app X).hom.f₀ = 𝟙 X.obj.X₁ := by
  unfold rescaleFunctorCompParityShiftIso; rfl

@[simp] theorem rescaleFunctorCompParityShiftIso_inv_app_f₁ (u : Sˣ)
    (X : MatrixFactorization S w) :
    ((rescaleFunctorCompParityShiftIso (S := S) (w := w) u).inv.app X).hom.f₁ =
      u⁻¹ • 𝟙 X.obj.X₀ := by unfold rescaleFunctorCompParityShiftIso fgModuleUnitIso; rfl

/-- Rescaling by `1 : Sˣ` followed by potential transport `1 • w = w` is the identity functor. -/
theorem rescaleFunctor_one :
    rescaleFunctor (S := S) (w := w) 1 ⋙ castFunctor (one_smul Sˣ w) =
      𝟭 (MatrixFactorization S w) :=
  mf_functor_ext (fun _ ↦ rfl) (fun _ ↦ rfl) (fun X ↦ heq_of_eq (one_smul Sˣ X.obj.d₀))
    (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)

/-- Rescaling by `v` then by `u` (followed by `u • (v • w) = (u * v) • w`) equals rescaling by
`u * v`. -/
theorem rescaleFunctor_mul (u v : Sˣ) :
    rescaleFunctor (S := S) (w := w) v ⋙ rescaleFunctor (S := S) (w := v • w) u ⋙
        castFunctor (mul_smul u v w).symm =
      rescaleFunctor (S := S) (w := w) (u * v) :=
  mf_functor_ext (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun X ↦ heq_of_eq (mul_smul u v X.obj.d₀).symm)
    (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)

/-- **Unit-rescaling equivalence on `MF`**: for any commutative ring `S`, potential `w : S`, and
unit `u : Sˣ`, rescaling the even differential by `u` yields `MF(S, w) ≌ MF(S, u • w)` with
inverse given by rescaling by `u⁻¹` and transporting along `u⁻¹ • (u • w) = w`. -/
@[expose, simps] def rescaleEquiv (u : Sˣ) :
    MatrixFactorization S w ≌ MatrixFactorization S (u • w) where
  functor := rescaleFunctor (S := S) (w := w) u
  inverse := rescaleFunctor (S := S) (w := u • w) u⁻¹ ⋙ castFunctor (inv_smul_smul u w)
  unitIso := NatIso.ofComponents
    (fun X ↦ ObjectProperty.isoMk (P := isProjective S w)
      (CurvedDuplex.isoMk (Iso.refl X.obj.X₀) (Iso.refl X.obj.X₁)
        (by
          change 𝟙 X.obj.X₀ ≫ (u⁻¹ • (u • X.obj.d₀)) = X.obj.d₀ ≫ 𝟙 X.obj.X₁
          rw [inv_smul_smul, Category.id_comp, Category.comp_id])
        (by change 𝟙 X.obj.X₁ ≫ X.obj.d₁ = X.obj.d₁ ≫ 𝟙 X.obj.X₀; simp)))
    (fun _ ↦ by
      apply ObjectProperty.hom_ext; apply CurvedDuplex.hom_ext <;>
        exact (Category.comp_id _).trans (Category.id_comp _).symm)
  counitIso := NatIso.ofComponents
    (fun Y ↦ ObjectProperty.isoMk (P := isProjective S (u • w))
      (CurvedDuplex.isoMk (Iso.refl Y.obj.X₀) (Iso.refl Y.obj.X₁)
        (by
          change 𝟙 Y.obj.X₀ ≫ Y.obj.d₀ = (u • (u⁻¹ • Y.obj.d₀)) ≫ 𝟙 Y.obj.X₁
          rw [smul_inv_smul, Category.id_comp, Category.comp_id])
        (by change 𝟙 Y.obj.X₁ ≫ Y.obj.d₁ = Y.obj.d₁ ≫ 𝟙 Y.obj.X₀; simp)))
    (fun _ ↦ by
      apply ObjectProperty.hom_ext; apply CurvedDuplex.hom_ext <;>
        exact (Category.comp_id _).trans (Category.id_comp _).symm)
  functor_unitIso_comp _ := by
    apply ObjectProperty.hom_ext; apply CurvedDuplex.hom_ext <;> exact Category.id_comp _

instance rescaleEquiv_functor_additive (u : Sˣ) :
    (rescaleEquiv (S := S) (w := w) u).functor.Additive :=
  inferInstanceAs (rescaleFunctor (S := S) (w := w) u).Additive

private theorem mf_equivalence_ext {v₁ v₂ : S}
    {e₁ e₂ : MatrixFactorization S v₁ ≌ MatrixFactorization S v₂}
    (hf : e₁.functor = e₂.functor) (hi : e₁.inverse = e₂.inverse)
    (hu₀ : ∀ X, HEq (e₁.unitIso.hom.app X).hom.f₀ (e₂.unitIso.hom.app X).hom.f₀)
    (hu₁ : ∀ X, HEq (e₁.unitIso.hom.app X).hom.f₁ (e₂.unitIso.hom.app X).hom.f₁)
    (hc₀ : ∀ Y, HEq (e₁.counitIso.hom.app Y).hom.f₀ (e₂.counitIso.hom.app Y).hom.f₀)
    (hc₁ : ∀ Y, HEq (e₁.counitIso.hom.app Y).hom.f₁ (e₂.counitIso.hom.app Y).hom.f₁) :
    e₁ = e₂ := by
  cases e₁ with | mk' F₁ G₁ η₁ ε₁ t₁ =>
  cases e₂ with | mk' F₂ G₂ η₂ ε₂ t₂ =>
  dsimp only at hf hi hu₀ hu₁ hc₀ hc₁; subst hf; subst hi
  have hη : η₁ = η₂ := Iso.ext (NatTrans.ext (funext fun X ↦
    ObjectProperty.hom_ext _ (CurvedDuplex.hom_ext (eq_of_heq (hu₀ X)) (eq_of_heq (hu₁ X)))))
  have hε : ε₁ = ε₂ := Iso.ext (NatTrans.ext (funext fun Y ↦
    ObjectProperty.hom_ext _ (CurvedDuplex.hom_ext (eq_of_heq (hc₀ Y)) (eq_of_heq (hc₁ Y)))))
  subst hη; subst hε; rfl

/-- Strict unit law for `rescaleEquiv`: rescaling by `1 : Sˣ` followed by `castEquiv` equals
`CategoryTheory.Equivalence.refl`. -/
theorem rescaleEquiv_one :
    (rescaleEquiv (S := S) (w := w) 1).trans (castEquiv (one_smul Sˣ w)) =
      CategoryTheory.Equivalence.refl := by
  refine mf_equivalence_ext rescaleFunctor_one
    (mf_functor_ext (fun _ ↦ rfl) (fun _ ↦ rfl)
      (fun X ↦ heq_of_eq (by change (1 : Sˣ)⁻¹ • X.obj.d₀ = X.obj.d₀; simp))
      (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl))
    (fun _ ↦ heq_of_eq (by change (((𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 _; simp))
    (fun _ ↦ heq_of_eq (by change (((𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 _; simp))
    (fun _ ↦ heq_of_eq (by change ((𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 _; simp))
    (fun _ ↦ heq_of_eq (by change ((𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 _; simp))

/-- Strict composition law for `rescaleEquiv`: composing rescaling by `v` with rescaling by `u`
(transported along `u • (v • w) = (u * v) • w`) equals `rescaleEquiv (u * v)`. -/
theorem rescaleEquiv_mul (u v : Sˣ) :
    ((rescaleEquiv (S := S) (w := w) v).trans
        (rescaleEquiv (S := S) (w := v • w) u)).trans (castEquiv (mul_smul u v w).symm) =
      rescaleEquiv (S := S) (w := w) (u * v) := by
  refine mf_equivalence_ext (by simpa [Functor.assoc] using rescaleFunctor_mul (w := w) u v)
    (mf_functor_ext (fun _ ↦ rfl) (fun _ ↦ rfl)
      (fun Y ↦ heq_of_eq (by
        change v⁻¹ • (u⁻¹ • Y.obj.d₀) = (u * v)⁻¹ • Y.obj.d₀; rw [← mul_smul, mul_inv_rev]))
      (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl))
    (fun _ ↦ heq_of_eq (by
      change (((((((𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 _; simp))
    (fun _ ↦ heq_of_eq (by
      change (((((((𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 _; simp))
    (fun _ ↦ heq_of_eq (by
      change (((((((𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _) = 𝟙 _; simp))
    (fun _ ↦ heq_of_eq (by
      change (((((((𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _) = 𝟙 _; simp))

/-- Unit-rescaling functor `HMF(S, w) ⥤ HMF(S, u • w)` induced on homotopy categories. -/
noncomputable def HomotopyCategory.rescaleFunctor (u : Sˣ) :
    HomotopyCategory (S := S) (w := w) ⥤ HomotopyCategory (S := S) (w := u • w) :=
  (nullHomotopic (S := S) (w := w)).map (nullHomotopic (S := S) (w := u • w))
    (MatrixFactorization.rescaleFunctor (S := S) (w := w) u)
    (comap_rescaleFunctor_nullHomotopic u).ge

/-- `HomotopyCategory.rescaleFunctor u` is an additive functor. -/
instance HomotopyCategory.rescaleFunctor_additive (u : Sˣ) :
    (HomotopyCategory.rescaleFunctor (S := S) (w := w) u).Additive :=
  MorphismIdeal.map_additive _ _ _ _

/-- `HomotopyCategory.rescaleFunctor u` intertwines the quotient functors with
`rescaleFunctor u`. -/
theorem HomotopyCategory.quotientFunctor_comp_rescaleFunctor (u : Sˣ) :
    (nullHomotopic (S := S) (w := w)).quotientFunctor ⋙
        HomotopyCategory.rescaleFunctor (S := S) (w := w) u =
      MatrixFactorization.rescaleFunctor (S := S) (w := w) u ⋙
        (nullHomotopic (S := S) (w := u • w)).quotientFunctor :=
  MorphismIdeal.quotientFunctor_comp_map ..

@[simp] theorem HomotopyCategory.rescaleFunctor_obj_quotientFunctor_obj (u : Sˣ)
    (X : MatrixFactorization S w) :
    (HomotopyCategory.rescaleFunctor (S := S) (w := w) u).obj
        ((nullHomotopic (S := S) (w := w)).quotientFunctor.obj X) =
      (nullHomotopic (S := S) (w := u • w)).quotientFunctor.obj
        ((MatrixFactorization.rescaleFunctor (S := S) (w := w) u).obj X) :=
  MorphismIdeal.map_obj_quotientFunctor_obj ..

/-- **Unit-rescaling equivalence on `HMF`**: for any commutative ring `S`, potential `w : S`, and
unit `u : Sˣ`, unit rescaling descends to `HMF(S, w) ≌ HMF(S, u • w)`. -/
noncomputable def HomotopyCategory.rescaleEquiv (u : Sˣ) :
    HomotopyCategory (S := S) (w := w) ≌ HomotopyCategory (S := S) (w := u • w) :=
  MorphismIdeal.mapEquivalence (MatrixFactorization.rescaleEquiv (S := S) (w := w) u)
    (nullHomotopic (S := S) (w := w)) (nullHomotopic (S := S) (w := u • w))
    (comap_rescaleFunctor_nullHomotopic u).symm

@[simp] theorem HomotopyCategory.rescaleEquiv_functor (u : Sˣ) :
    (HomotopyCategory.rescaleEquiv (S := S) (w := w) u).functor =
      HomotopyCategory.rescaleFunctor (S := S) (w := w) u :=
  MorphismIdeal.mapEquivalence_functor (MatrixFactorization.rescaleEquiv (S := S) (w := w) u)
    _ _ _

instance HomotopyCategory.rescaleEquiv_functor_additive (u : Sˣ) :
    (HomotopyCategory.rescaleEquiv (S := S) (w := w) u).functor.Additive :=
  MorphismIdeal.mapEquivalence_functor_additive
    (MatrixFactorization.rescaleEquiv (S := S) (w := w) u) _ _ _

/-- `HomotopyCategory.rescaleFunctor u` commutes naturally with `[1]` on `HMF`. -/
noncomputable def HomotopyCategory.rescaleFunctorCompShiftOneIso (u : Sˣ) :
    HomotopyCategory.rescaleFunctor (S := S) (w := w) u ⋙
        shiftFunctor (HomotopyCategory (S := S) (w := u • w)) (1 : ℤ) ≅
      shiftFunctor (HomotopyCategory (S := S) (w := w)) (1 : ℤ) ⋙
        HomotopyCategory.rescaleFunctor (S := S) (w := w) u := by
  have h1 :
      HomotopyCategory.rescaleFunctor (S := S) (w := w) u ⋙
          (HomotopyCategory.parityShiftEquivalence (S := S) (w := u • w)).functor =
        (nullHomotopic (S := S) (w := w)).map (nullHomotopic (S := S) (w := u • w))
          (MatrixFactorization.rescaleFunctor (S := S) (w := w) u ⋙
            parityShift (S := S) (w := u • w))
          (MorphismIdeal.le_comap_comp _ _ _ _ _ (comap_rescaleFunctor_nullHomotopic u).ge
            (comap_parityShift_nullHomotopic (S := S) (w := u • w)).ge) := by
    apply Quotient.lift_unique' (nullHomotopic (S := S) (w := w)).rel
    rw [← Functor.assoc, HomotopyCategory.quotientFunctor_comp_rescaleFunctor, Functor.assoc,
      HomotopyCategory.quotientFunctor_comp_parityShiftEquivalence_functor, ← Functor.assoc,
      MorphismIdeal.quotientFunctor_comp_map]
  have h2 :
      (nullHomotopic (S := S) (w := w)).map (nullHomotopic (S := S) (w := u • w))
          (parityShift (S := S) (w := w) ⋙
            MatrixFactorization.rescaleFunctor (S := S) (w := w) u)
          (MorphismIdeal.le_comap_comp _ _ _ _ _
            (comap_parityShift_nullHomotopic (S := S) (w := w)).ge
            (comap_rescaleFunctor_nullHomotopic u).ge) =
        (HomotopyCategory.parityShiftEquivalence (S := S) (w := w)).functor ⋙
          HomotopyCategory.rescaleFunctor (S := S) (w := w) u := by
    apply Quotient.lift_unique' (nullHomotopic (S := S) (w := w)).rel
    rw [MorphismIdeal.quotientFunctor_comp_map, Functor.assoc,
      ← HomotopyCategory.quotientFunctor_comp_rescaleFunctor, ← Functor.assoc,
      ← HomotopyCategory.quotientFunctor_comp_parityShiftEquivalence_functor, Functor.assoc]
  exact Functor.isoWhiskerLeft _ (HomotopyCategory.shiftFunctorOneIso S (u • w)) ≪≫ eqToIso h1 ≪≫
    MorphismIdeal.mapNatIso _ _ _ _ (rescaleFunctorCompParityShiftIso (S := S) (w := w) u) ≪≫
    eqToIso h2 ≪≫ Functor.isoWhiskerRight (HomotopyCategory.shiftFunctorOneIso S w).symm _

/-- **Homotopy annihilator invariance under unit rescaling**: rescaling
`X : MatrixFactorization S w` by any unit `u : Sˣ` preserves `homotopyAnnihilator X`. -/
@[simp] theorem homotopyAnnihilator_rescaleFunctor_obj (u : Sˣ)
    (X : MatrixFactorization S w) :
    homotopyAnnihilator ((rescaleFunctor (S := S) (w := w) u).obj X) =
      homotopyAnnihilator X := by
  ext r
  have hsmul :
      (rescaleFunctor (S := S) (w := w) u).map (r • 𝟙 X) =
        r • 𝟙 ((rescaleFunctor (S := S) (w := w) u).obj X) := by
    apply ObjectProperty.hom_ext; apply CurvedDuplex.hom_ext <;> rfl
  rw [mem_homotopyAnnihilator_iff, mem_homotopyAnnihilator_iff, ← hsmul,
    rescaleFunctor_map_mem_nullHomotopic_iff]

/-- Unit rescaling preserves and reflects contractibility (`𝟙 X ∈ nullHomotopic`). -/
theorem id_rescaleFunctor_obj_mem_nullHomotopic_iff (u : Sˣ) (X : MatrixFactorization S w) :
    𝟙 ((rescaleFunctor (S := S) (w := w) u).obj X) ∈
        (nullHomotopic (S := S) (w := u • w)).hom _ _ ↔
      𝟙 X ∈ (nullHomotopic (S := S) (w := w)).hom X X := by
  rw [← homotopyAnnihilator_eq_top_iff_id_mem_nullHomotopic,
    ← homotopyAnnihilator_eq_top_iff_id_mem_nullHomotopic,
    homotopyAnnihilator_rescaleFunctor_obj]

/-- Unit rescaling preserves and reflects zero objects in `HMF`. -/
theorem HomotopyCategory.isZero_rescaleFunctor_obj_iff (u : Sˣ)
    (Z : HomotopyCategory (S := S) (w := w)) :
    IsZero ((HomotopyCategory.rescaleFunctor (S := S) (w := w) u).obj Z) ↔ IsZero Z := by
  change IsZero ((HomotopyCategory.rescaleFunctor (S := S) (w := w) u).obj
    ((nullHomotopic (S := S) (w := w)).quotientFunctor.obj Z.as)) ↔
    IsZero ((nullHomotopic (S := S) (w := w)).quotientFunctor.obj Z.as)
  rw [HomotopyCategory.rescaleFunctor_obj_quotientFunctor_obj,
    MorphismIdeal.isZero_quotientFunctor_obj_iff, MorphismIdeal.isZero_quotientFunctor_obj_iff,
    id_rescaleFunctor_obj_mem_nullHomotopic_iff]

/-- Unit rescaling acts on `rankOne a b h` by rescaling the first factor to `u • a`. -/
theorem rescaleFunctor_obj_rankOne (u : Sˣ) (a b : S) (h : a * b = w) :
    (rescaleFunctor (S := S) (w := w) u).obj (rankOne a b h) =
      rankOne (u • a) b
        (by rw [Units.smul_def, smul_eq_mul, mul_assoc, h, Units.smul_def, smul_eq_mul]) := by
  refine mf_obj_ext rfl rfl ?_ HEq.rfl
  change HEq (u • (a • 𝟙 (FGModuleCat.of S S))) ((u • a) • 𝟙 (FGModuleCat.of S S))
  rw [Units.smul_def, Units.smul_def, smul_eq_mul, mul_smul]

end UnitRescaling

/-! ### 3. Factored-Potential Rank-One Swap, Direct-Sum Factorization, and Nodal Witnesses -/

section FactoredPotential

variable {S : Type u} [CommRing S]

/-- Canonical isomorphism identifying the categorical binary biproduct `X ⊞ Y` in
`MatrixFactorization S w` with the explicit componentwise direct sum
`MatrixFactorization.biprod X Y`. -/
noncomputable def biprodIso {w : S} (X Y : MatrixFactorization S w) :
    (X ⊞ Y) ≅ MatrixFactorization.biprod X Y where
  hom := CategoryTheory.Limits.biprod.desc (biprodInl X Y) (biprodInr X Y)
  inv := biprodDesc CategoryTheory.Limits.biprod.inl CategoryTheory.Limits.biprod.inr
  hom_inv_id := by apply CategoryTheory.Limits.biprod.hom_ext' <;> simp
  inv_hom_id := by
    apply biprod_hom_ext'
    · rw [← Category.assoc, biprodInl_desc, CategoryTheory.Limits.biprod.inl_desc, Category.comp_id]
    · rw [← Category.assoc, biprodInr_desc, CategoryTheory.Limits.biprod.inr_desc, Category.comp_id]

/-- The homotopy annihilator of the categorical binary biproduct `X ⊞ Y` is the intersection of
the homotopy annihilators of `X` and `Y`. -/
@[simp] theorem homotopyAnnihilator_limits_biprod {w : S} (X Y : MatrixFactorization S w) :
    homotopyAnnihilator (X ⊞ Y) = homotopyAnnihilator X ⊓ homotopyAnnihilator Y :=
  (homotopyAnnihilator_eq_of_iso (biprodIso X Y)).trans (homotopyAnnihilator_biprod X Y)

/-- The swapped rank-one matrix factorization `S --b--> S --a--> S` of the factored potential
`a * b`, living in the same category `MatrixFactorization S (a * b)` as `rankOne a b rfl`. -/
@[expose] def rankOneSwap (a b : S) : MatrixFactorization S (a * b) :=
  rankOne b a (mul_comm b a)

/-- Definitional equation for `rankOneSwap`. -/
theorem rankOneSwap_def (a b : S) : rankOneSwap a b = rankOne b a (mul_comm b a) := rfl

@[simp] theorem rankOneSwap_X₀ (a b : S) : (rankOneSwap a b).obj.X₀ = FGModuleCat.of S S := rfl

@[simp] theorem rankOneSwap_X₁ (a b : S) : (rankOneSwap a b).obj.X₁ = FGModuleCat.of S S := rfl

@[simp] theorem rankOneSwap_d₀ (a b : S) :
    (rankOneSwap a b).obj.d₀ = b • 𝟙 (FGModuleCat.of S S) := rfl

@[simp] theorem rankOneSwap_d₁ (a b : S) :
    (rankOneSwap a b).obj.d₁ = a • 𝟙 (FGModuleCat.of S S) := rfl

/-- Transporting `rankOneSwap a b` along `a * b = b * a` recovers `rankOne b a rfl`. -/
theorem castFunctor_obj_rankOneSwap (a b : S) :
    (castFunctor (mul_comm a b)).obj (rankOneSwap a b) = rankOne b a rfl :=
  mf_obj_ext rfl rfl HEq.rfl HEq.rfl

/-- The homotopy annihilator of `rankOneSwap a b` is the two-generator ideal `(a, b)`. -/
@[simp] theorem homotopyAnnihilator_rankOneSwap (a b : S) :
    homotopyAnnihilator (rankOneSwap a b) = Ideal.span {a, b} := by
  rw [rankOneSwap_def, homotopyAnnihilator_rankOne, Set.pair_comm]

/-- Explicit isomorphism `parityShift.obj (rankOne a b rfl) ≅ rankOneSwap a b` in
`MatrixFactorization S (a * b)`, absorbing differential negation via `(𝟙 S, -𝟙 S)`. -/
noncomputable def rankOneSwapIsoParityShift (a b : S) :
    parityShift.obj (rankOne a b rfl) ≅ rankOneSwap a b :=
  parityShiftRankOneIso a b rfl

@[simp] theorem rankOneSwapIsoParityShift_hom_f₀ (a b : S) :
    (rankOneSwapIsoParityShift a b).hom.hom.f₀ = 𝟙 (FGModuleCat.of S S) :=
  parityShiftRankOneIso_hom_f₀ a b rfl

@[simp] theorem rankOneSwapIsoParityShift_hom_f₁ (a b : S) :
    (rankOneSwapIsoParityShift a b).hom.hom.f₁ = -𝟙 (FGModuleCat.of S S) :=
  parityShiftRankOneIso_hom_f₁ a b rfl

@[simp] theorem rankOneSwapIsoParityShift_inv_f₀ (a b : S) :
    (rankOneSwapIsoParityShift a b).inv.hom.f₀ = 𝟙 (FGModuleCat.of S S) :=
  parityShiftRankOneIso_inv_f₀ a b rfl

@[simp] theorem rankOneSwapIsoParityShift_inv_f₁ (a b : S) :
    (rankOneSwapIsoParityShift a b).inv.hom.f₁ = -𝟙 (FGModuleCat.of S S) :=
  parityShiftRankOneIso_inv_f₁ a b rfl

/-- Homotopy-category shift isomorphism identifying `(rankOne a b rfl)⟦1⟧` with `rankOneSwap a b`
in `HMF(S, a * b)`. -/
noncomputable def HomotopyCategory.rankOneSwapIsoShiftOne (a b : S) :
    ((nullHomotopic (S := S) (w := a * b)).quotientFunctor.obj (rankOne a b rfl))⟦(1 : ℤ)⟧ ≅
      (nullHomotopic (S := S) (w := a * b)).quotientFunctor.obj (rankOneSwap a b) :=
  shiftRankOneIso a b rfl

/-- The shift-invariant direct-sum factorization `rankOne a b rfl ⊞ rankOneSwap a b` of the
factored potential `a * b`. -/
noncomputable def rankOneSum (a b : S) : MatrixFactorization S (a * b) :=
  rankOne a b rfl ⊞ rankOneSwap a b

/-- Definitional equation for `rankOneSum`. -/
theorem rankOneSum_def (a b : S) : rankOneSum a b = (rankOne a b rfl ⊞ rankOneSwap a b) := by
  unfold rankOneSum; rfl

private noncomputable def parityShiftBiprodIso {w : S} (X Y : MatrixFactorization S w) :
    parityShift.obj (X ⊞ Y) ≅ parityShift.obj X ⊞ parityShift.obj Y where
  hom := CategoryTheory.Limits.biprod.lift
    (parityShift.map CategoryTheory.Limits.biprod.fst)
    (parityShift.map CategoryTheory.Limits.biprod.snd)
  inv := CategoryTheory.Limits.biprod.desc
    (parityShift.map CategoryTheory.Limits.biprod.inl)
    (parityShift.map CategoryTheory.Limits.biprod.inr)
  hom_inv_id := by
    rw [CategoryTheory.Limits.biprod.lift_desc, ← CategoryTheory.Functor.map_comp,
      ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_add,
      CategoryTheory.Limits.biprod.total, CategoryTheory.Functor.map_id]
  inv_hom_id := by
    apply CategoryTheory.Limits.biprod.hom_ext' <;>
      apply CategoryTheory.Limits.biprod.hom_ext <;>
      simp

/-- The direct-sum factorization `rankOneSum a b` is invariant under parity shift. -/
noncomputable def parityShiftRankOneSumIso (a b : S) :
    parityShift.obj (rankOneSum a b) ≅ rankOneSum a b :=
  (parityShiftBiprodIso (rankOne a b rfl) (rankOneSwap a b)) ≪≫
    CategoryTheory.Limits.biprod.mapIso (rankOneSwapIsoParityShift a b)
      (parityShiftRankOneIso b a (mul_comm b a)) ≪≫
    CategoryTheory.Limits.biprod.braiding (rankOneSwap a b) (rankOne a b rfl)

/-- **Exact homotopy annihilator of the factored direct sum**: `rankOneSum a b` has homotopy
annihilator `(a, b)`. -/
@[simp] theorem homotopyAnnihilator_rankOneSum (a b : S) :
    homotopyAnnihilator (rankOneSum a b) = Ideal.span {a, b} := by
  rw [rankOneSum_def, homotopyAnnihilator_limits_biprod, homotopyAnnihilator_rankOne,
    homotopyAnnihilator_rankOneSwap, inf_idem]

/-- `rankOneSum a b` is contractible if and only if `IsCoprime a b`. -/
theorem id_rankOneSum_mem_nullHomotopic_iff_isCoprime (a b : S) :
    𝟙 (rankOneSum a b) ∈ (nullHomotopic (S := S) (w := a * b)).hom _ _ ↔ IsCoprime a b := by
  rw [← homotopyAnnihilator_eq_top_iff_id_mem_nullHomotopic, homotopyAnnihilator_rankOneSum,
    Ideal.span_insert, Ideal.sup_eq_top_iff_isCoprime]

end FactoredPotential

/-! ### 4. Nodal Potential `X₀ X₁` in `MvPolynomial (Fin 2) k` and Non-Vacuity Witnesses -/

section NodalWitness

variable {k : Type u} [CommRing k]

/-- Over any commutative ring `k`, `rankOne (X 0) (X 1) rfl` of `X 0 * X 1` in
`MvPolynomial (Fin 2) k` has homotopy annihilator `Ideal.span {X 0, X 1}`. -/
theorem homotopyAnnihilator_rankOne_mvPolynomial_X_zero_X_one :
    homotopyAnnihilator
        (rankOne (MvPolynomial.X (R := k) (0 : Fin 2)) (MvPolynomial.X (1 : Fin 2)) rfl) =
      Ideal.span {MvPolynomial.X (R := k) (0 : Fin 2), MvPolynomial.X (1 : Fin 2)} :=
  homotopyAnnihilator_rankOne _ _ rfl

/-- Over any commutative ring `k`, the nodal sum `rankOneSum (X 0) (X 1)` of `X 0 * X 1` in
`MvPolynomial (Fin 2) k` has homotopy annihilator `Ideal.span {X 0, X 1}`. -/
theorem homotopyAnnihilator_rankOneSum_mvPolynomial_X_zero_X_one :
    homotopyAnnihilator
        (rankOneSum (MvPolynomial.X (R := k) (0 : Fin 2)) (MvPolynomial.X (1 : Fin 2))) =
      Ideal.span {MvPolynomial.X (R := k) (0 : Fin 2), MvPolynomial.X (1 : Fin 2)} :=
  homotopyAnnihilator_rankOneSum _ _

private theorem one_notMem_span_mvPolynomial_X_zero_X_one [Nontrivial k] :
    (1 : MvPolynomial (Fin 2) k) ∉
      Ideal.span {MvPolynomial.X (R := k) (0 : Fin 2), MvPolynomial.X (1 : Fin 2)} := by
  intro h1
  rw [Ideal.mem_span_pair] at h1
  obtain ⟨p, q, hpq⟩ := h1
  have hev := congrArg (MvPolynomial.eval (fun _ : Fin 2 ↦ (0 : k))) hpq
  simp only [map_add, map_mul, MvPolynomial.eval_X, mul_zero, add_zero, map_one] at hev
  exact zero_ne_one hev

/-- Over any nontrivial commutative ring `k` (in particular, any field `k`),
`rankOne (X 0) (X 1) rfl` is not contractible in `MF(k[X₀, X₁], X₀ X₁)`. -/
theorem not_id_rankOne_mvPolynomial_X_zero_X_one_mem_nullHomotopic [Nontrivial k] :
    𝟙 (rankOne (MvPolynomial.X (R := k) (0 : Fin 2)) (MvPolynomial.X (1 : Fin 2)) rfl) ∉
      (nullHomotopic (S := MvPolynomial (Fin 2) k)
        (w := MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2))).hom _ _ := by
  rw [id_rankOne_mem_nullHomotopic_iff]; exact one_notMem_span_mvPolynomial_X_zero_X_one

/-- Over any nontrivial commutative ring `k` (in particular, any field `k`),
`rankOne (X 0) (X 1) rfl` is nonzero in `HMF(k[X₀, X₁], X₀ X₁)`. -/
theorem HomotopyCategory.not_isZero_rankOne_mvPolynomial_X_zero_X_one [Nontrivial k] :
    ¬ IsZero ((nullHomotopic (S := MvPolynomial (Fin 2) k)
        (w := MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2))).quotientFunctor.obj
      (rankOne (MvPolynomial.X (R := k) (0 : Fin 2)) (MvPolynomial.X (1 : Fin 2)) rfl)) := by
  rw [MorphismIdeal.isZero_quotientFunctor_obj_iff]
  exact not_id_rankOne_mvPolynomial_X_zero_X_one_mem_nullHomotopic

/-- Over any nontrivial commutative ring `k` (in particular, any field `k`), the skyscraper sum
`rankOne (X 0) (X 1) rfl ⊞ rankOneSwap (X 0) (X 1)` is not contractible in
`MF(k[X₀, X₁], X₀ X₁)`. -/
theorem not_id_rankOneSum_mvPolynomial_X_zero_X_one_mem_nullHomotopic [Nontrivial k] :
    𝟙 (rankOne (MvPolynomial.X (R := k) (0 : Fin 2)) (MvPolynomial.X (1 : Fin 2)) rfl ⊞
        rankOneSwap (MvPolynomial.X (R := k) (0 : Fin 2)) (MvPolynomial.X (1 : Fin 2))) ∉
      (nullHomotopic (S := MvPolynomial (Fin 2) k)
        (w := MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2))).hom _ _ := by
  rw [← one_mem_homotopyAnnihilator_iff, ← rankOneSum_def,
    homotopyAnnihilator_rankOneSum_mvPolynomial_X_zero_X_one]
  exact one_notMem_span_mvPolynomial_X_zero_X_one

/-- Over any nontrivial commutative ring `k` (in particular, any field `k`), the skyscraper sum
`rankOne (X 0) (X 1) rfl ⊞ rankOneSwap (X 0) (X 1)` is nonzero in `HMF(k[X₀, X₁], X₀ X₁)`. -/
theorem HomotopyCategory.not_isZero_rankOneSum_mvPolynomial_X_zero_X_one [Nontrivial k] :
    ¬ IsZero ((nullHomotopic (S := MvPolynomial (Fin 2) k)
        (w := MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2))).quotientFunctor.obj
      (rankOne (MvPolynomial.X (R := k) (0 : Fin 2)) (MvPolynomial.X (1 : Fin 2)) rfl ⊞
        rankOneSwap (MvPolynomial.X (R := k) (0 : Fin 2)) (MvPolynomial.X (1 : Fin 2)))) := by
  rw [MorphismIdeal.isZero_quotientFunctor_obj_iff]
  exact not_id_rankOneSum_mvPolynomial_X_zero_X_one_mem_nullHomotopic

/-- Over any commutative ring `k`, `rankOne (X 0) 1 rfl` is contractible in
`MF(k[X₀, X₁], X₀ · 1)`. -/
theorem id_rankOne_mvPolynomial_X_zero_one_mem_nullHomotopic :
    𝟙 (rankOne (MvPolynomial.X (R := k) (0 : Fin 2)) (1 : MvPolynomial (Fin 2) k) rfl) ∈
      (nullHomotopic (S := MvPolynomial (Fin 2) k)
        (w := MvPolynomial.X (0 : Fin 2) * 1)).hom _ _ :=
  (id_rankOne_mem_nullHomotopic_iff_isCoprime _ _ rfl).mpr isCoprime_one_right

/-- Over any commutative ring `k`, `rankOne (X 0) 1 rfl` is a zero object in
`HMF(k[X₀, X₁], X₀ · 1)`. -/
theorem HomotopyCategory.isZero_rankOne_mvPolynomial_X_zero_one :
    IsZero ((nullHomotopic (S := MvPolynomial (Fin 2) k)
        (w := MvPolynomial.X (0 : Fin 2) * 1)).quotientFunctor.obj
      (rankOne (MvPolynomial.X (R := k) (0 : Fin 2)) (1 : MvPolynomial (Fin 2) k) rfl)) :=
  (MorphismIdeal.isZero_quotientFunctor_obj_iff _ _).mpr
    id_rankOne_mvPolynomial_X_zero_one_mem_nullHomotopic

/-- **Rescaling non-vacuity witness on `ℤ`**: rescaling `rankOne (2 : ℤ) 2 _` of potential `4` by
`-1 : ℤˣ` yields a non-contractible factorization of `-4` with homotopy annihilator `(2)`. -/
theorem homotopyAnnihilator_rescaleFunctor_neg_one_rankOne_two_two_int :
    homotopyAnnihilator ((rescaleFunctor (S := ℤ) (w := 4) (-1 : ℤˣ)).obj
        (rankOne (2 : ℤ) 2 (by norm_num))) = Ideal.span {(2 : ℤ)} ∧
      𝟙 ((rescaleFunctor (S := ℤ) (w := 4) (-1 : ℤˣ)).obj
        (rankOne (2 : ℤ) 2 (by norm_num))) ∉
        (nullHomotopic (S := ℤ) (w := (-1 : ℤˣ) • (4 : ℤ))).hom _ _ := by
  refine ⟨?_, ?_⟩
  · rw [homotopyAnnihilator_rescaleFunctor_obj]
    exact homotopyAnnihilator_rankOne_two_two_int.1
  · rw [id_rescaleFunctor_obj_mem_nullHomotopic_iff]
    exact homotopyAnnihilator_rankOne_two_two_int.2

end NodalWitness

end TauCeti.MatrixFactorization
