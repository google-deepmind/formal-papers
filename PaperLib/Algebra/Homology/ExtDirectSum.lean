module

public import PaperLib.RingTheory.Noetherian.DuallySlender
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import Mathlib.Data.DFinsupp.Small
public import Mathlib.Data.ZMod.Defs
public import TauCeti.Algebra.Homology.Ext.Coproduct
public import TauCeti.Algebra.Module.PseudoCoherent.Basic

import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Data.ZMod.Basic
import TauCeti.Algebra.Category.ModuleCat.Ext.Extension
import TauCeti.Algebra.Homology.Ext.Presentation

/-!
# Direct-Sum Commutation for `LinearMap` and `Ext`

Direct-sum commutation for `LinearMap` and categorical `Ext` in module categories, extending
`PaperLib.Module.IsDuallySlender`, `CategoryTheory.Abelian.Ext.coproductAddEquiv`, and
`TauCeti.Huber.IsPseudoCoherentOver`:

1. **Dually slender `Hom` commutation** (`LinearMap.directSumRightAddEquiv`,
   `LinearMap.directSumAddEquiv`, `LinearMap.eq_zero_of_directSum_eq_zero`).
2. **`Extⁿ` out of arbitrary coproducts** (`CategoryTheory.Abelian.Ext.coproductLinearEquiv`,
   `CategoryTheory.Abelian.Ext.directSumLeftAddEquiv`, plus `LinearEquiv`/`Type`/`Small`/`Finite`,
   building on upstream `CategoryTheory.Abelian.Ext.coproductAddEquiv`).
3. **`Extⁿ` commuting with direct sums in the second argument**
   (`CategoryTheory.Abelian.Ext.directSumRightAddEquivZero`,
   `CategoryTheory.Abelian.Ext.directSumRightAddEquivOne`,
   `CategoryTheory.Abelian.Ext.directSumRightAddEquiv`,
   `CategoryTheory.Abelian.Ext.directSumAddEquiv`,
   `CategoryTheory.Abelian.Ext.subsingleton_ext_directSum`, plus `LinearEquiv`/`Finite` variants).
4. **Positive and sharpness witnesses** (`ext_zmodTwo_directSum_int_witness`,
   `evConstSubring`, `finSuppIdeal`, `finite_not_finitePresentation_ext_one_counterexample`).

## Main declarations

- `DirectSum.instSmall`, `LinearMap.directSumRightAddEquiv`, `LinearMap.directSumRightLinearEquiv`,
  `LinearMap.directSumAddEquiv`, `LinearMap.directSumLinearEquiv`,
  `LinearMap.eq_zero_of_directSum_eq_zero`, `LinearMap.directSumAddEquiv_eq_zero_iff`
- `CategoryTheory.Abelian.Ext.coproductLinearEquiv`,
  `CategoryTheory.Abelian.Ext.directSumLeftAddEquiv`,
  `CategoryTheory.Abelian.Ext.directSumLeftLinearEquiv`,
  `CategoryTheory.Abelian.Ext.directSumLeftAddEquivOfType`,
  `CategoryTheory.Abelian.Ext.directSumLeftAddEquivOfSmall`,
  `CategoryTheory.Abelian.Ext.directSumLeftAddEquivOfFinite`
- `CategoryTheory.Abelian.Ext.directSumRightAddEquivZero`,
  `CategoryTheory.Abelian.Ext.directSumRightAddEquivOne`,
  `CategoryTheory.Abelian.Ext.directSumRightAddEquiv`,
  `CategoryTheory.Abelian.Ext.directSumRightLinearEquiv`,
  `CategoryTheory.Abelian.Ext.directSumRightAddEquivOfType`,
  `CategoryTheory.Abelian.Ext.directSumRightAddEquivOfSmall`,
  `CategoryTheory.Abelian.Ext.directSumRightAddEquivOfFinite`
- `CategoryTheory.Abelian.Ext.directSumAddEquiv`, `CategoryTheory.Abelian.Ext.directSumLinearEquiv`,
  `CategoryTheory.Abelian.Ext.subsingleton_ext_directSum`,
  `CategoryTheory.Abelian.Ext.directSumAddEquivZero`,
  `CategoryTheory.Abelian.Ext.subsingleton_ext_directSum_zero`,
  `CategoryTheory.Abelian.Ext.directSumAddEquivOne`,
  `CategoryTheory.Abelian.Ext.subsingleton_ext_directSum_one`,
  `CategoryTheory.Abelian.Ext.directSumAddEquivOfType`,
  `CategoryTheory.Abelian.Ext.directSumAddEquivOfSmall`,
  `CategoryTheory.Abelian.Ext.ext_zmodTwo_directSum_int_witness`,
  `CategoryTheory.Abelian.Ext.finite_not_finitePresentation_ext_one_counterexample`

## References

* Jesús Efrén Pérez Terrazas, Luis Fernando Tzec Poot, *A second note on homological systems*,
  arXiv:2401.10069 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped DirectSum

namespace DirectSum

universe w_ds

/-- A direct sum of `w_ds`-small modules over a `w_ds`-small index type is `w_ds`-small. -/
scoped instance instSmall {ι : Type*} {M : ι → Type*} [Small.{w_ds} ι]
    [∀ i, AddCommMonoid (M i)] [∀ i, Small.{w_ds} (M i)] :
    Small.{w_ds} (⨁ i, M i) :=
  DFinsupp.small

end DirectSum

private theorem directSum_of_decidableEq_congr {ι : Type*} {M : ι → Type*}
    [∀ i, AddCommMonoid (M i)] (d₁ d₂ : DecidableEq ι) (i : ι) (x : M i) :
    @DirectSum.of ι M _ d₁ i x = @DirectSum.of ι M _ d₂ i x := by
  ext j
  by_cases h : i = j
  · subst h; simp
  · simp [@DirectSum.of_apply ι M _ d₁, @DirectSum.of_apply ι M _ d₂, h]

private theorem directSum_lof_decidableEq_congr {R ι : Type*} {M : ι → Type*}
    [Semiring R] [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    (d₁ d₂ : DecidableEq ι) (i : ι) :
    @DirectSum.lof R _ ι M _ _ d₁ i = @DirectSum.lof R _ ι M _ _ d₂ i :=
  LinearMap.ext fun x ↦ directSum_of_decidableEq_congr d₁ d₂ i x

private theorem bijective_of_comp_eq_comp {α β γ δ : Type*}
    {f₁ : α → β} {f₂ : γ → δ} {g : β → δ} {g' : α → γ}
    (hcomm : ∀ a, g (f₁ a) = f₂ (g' a)) (hf₁ : Function.Bijective f₁)
    (hf₂ : Function.Bijective f₂) (hg' : Function.Bijective g') :
    Function.Bijective g := by
  refine ⟨fun b₁ b₂ hb ↦ ?_, fun d ↦ ?_⟩
  · obtain ⟨a₁, rfl⟩ := hf₁.2 b₁
    obtain ⟨a₂, rfl⟩ := hf₁.2 b₂
    rw [hcomm, hcomm] at hb
    exact congrArg f₁ (hg'.1 (hf₂.1 hb))
  · obtain ⟨c, rfl⟩ := hf₂.2 d
    obtain ⟨a, rfl⟩ := hg'.2 c
    exact ⟨f₁ a, hcomm a⟩

private lemma pi_equiv_transport_left {α β : Type*} (e : α ≃ β) (F : α → Type*)
    (f : ∀ k, F (e.symm k)) (k : β) :
    (e.symm_apply_apply (e.symm k) ▸ f (e (e.symm k)) : F (e.symm k)) = f k := by
  have h : e (e.symm k) = k := e.apply_symm_apply k
  rw [Subsingleton.elim (e.symm_apply_apply (e.symm k)) (congrArg e.symm h)]
  generalize e (e.symm k) = k' at h
  subst h
  rfl

private lemma eqRec_apply {α : Type*} (F : α → Type*) {a b : α} (h : a = b) (g : ∀ i, F i) :
    (h ▸ g a : F b) = g b := by
  subst h; rfl

private lemma eqRec_add {α : Type*} (F : α → Type*) [∀ a, AddCommMonoid (F a)]
    {a b : α} (h : a = b) (x y : F a) :
    (h ▸ (x + y) : F b) = (h ▸ x) + (h ▸ y) := by
  subst h; rfl

/-! ### 1. Dually slender `Hom` commutation with direct sums -/

namespace LinearMap

section Semiring

variable {R A ι : Type*} {B : ι → Type*}
  [Semiring R] [AddCommMonoid A] [Module R A] [PaperLib.Module.IsDuallySlender R A]
  [∀ j, AddCommMonoid (B j)] [∀ j, Module R (B j)]

/-- For a dually slender `R`-module `A`, `(A →ₗ[R] ⨁ j, B j) ≃+ ⨁ j, (A →ₗ[R] B j)`. -/
noncomputable def directSumRightAddEquiv :
    (A →ₗ[R] ⨁ j, B j) ≃+ ⨁ j, (A →ₗ[R] B j) where
  toFun f :=
    ⟨fun j ↦ (DirectSum.component R ι B j).comp f, by
      classical
      let h := PaperLib.Module.IsDuallySlender.exists_finset_of_directSum f
      exact Trunc.mk ⟨h.choose.val, fun j ↦ by
        by_cases hj : j ∈ h.choose
        · exact Or.inl hj
        · exact Or.inr (LinearMap.ext fun x ↦ h.choose_spec x j hj)⟩⟩
  invFun g :=
    { toFun := fun x ↦ DFinsupp.mapRange (fun _ φ ↦ φ x) (fun _ ↦ rfl) g
      map_add' := fun x y ↦ DFinsupp.ext fun j ↦ (g j).map_add x y
      map_smul' := fun r x ↦ DFinsupp.ext fun j ↦ (g j).map_smul r x }
  left_inv _ := LinearMap.ext fun _ ↦ DFinsupp.ext fun _ ↦ rfl
  right_inv _ := DFinsupp.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl
  map_add' _ _ := DFinsupp.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl

/-- The `j`-th coordinate of `directSumRightAddEquiv f`. -/
@[simp]
theorem directSumRightAddEquiv_apply (f : A →ₗ[R] ⨁ j, B j) (j : ι) :
    directSumRightAddEquiv (R := R) (A := A) (B := B) f j =
      (DirectSum.component R ι B j).comp f := by
  rfl

/-- Applying `directSumRightAddEquiv.symm` to `DirectSum.of _ j f`. -/
@[simp]
theorem directSumRightAddEquiv_symm_apply [DecidableEq ι] (j : ι) (f : A →ₗ[R] B j) :
    (directSumRightAddEquiv (R := R) (A := A) (B := B)).symm
        (DirectSum.of (fun j ↦ A →ₗ[R] B j) j f) =
      (DirectSum.lof R ι B j).comp f := by
  refine LinearMap.ext fun x ↦ DFinsupp.ext fun k ↦ ?_
  change (DirectSum.of (fun j ↦ A →ₗ[R] B j) j f) k x = (DirectSum.lof R ι B j (f x)) k
  rw [DirectSum.lof_eq_of, DirectSum.of_apply, DirectSum.of_apply]
  split_ifs with h
  · subst h; rfl
  · rfl

/-- Pointwise evaluation of `(directSumRightAddEquiv).symm g` at `x : A` and coordinate `j : ι`. -/
@[simp]
theorem directSumRightAddEquiv_symm_apply_apply (g : ⨁ j, (A →ₗ[R] B j)) (x : A) (j : ι) :
    ((directSumRightAddEquiv (R := R) (A := A) (B := B)).symm g x) j = g j x := by
  rfl

end Semiring

section CommSemiring

variable {R A ι : Type*} {B : ι → Type*}
  [CommSemiring R] [AddCommMonoid A] [Module R A] [PaperLib.Module.IsDuallySlender R A]
  [∀ j, AddCommMonoid (B j)] [∀ j, Module R (B j)]

/-- Over a commutative semiring `R`, `LinearMap.directSumRightAddEquiv` upgrades to an
`R`-linear equivalence `(A →ₗ[R] ⨁ j, B j) ≃ₗ[R] ⨁ j, (A →ₗ[R] B j)`. -/
noncomputable def directSumRightLinearEquiv :
    (A →ₗ[R] ⨁ j, B j) ≃ₗ[R] ⨁ j, (A →ₗ[R] B j) where
  __ := directSumRightAddEquiv (R := R) (A := A) (B := B)
  map_smul' r f := DFinsupp.ext fun j ↦ LinearMap.ext fun x ↦ by
    change (DirectSum.component R ι B j) ((r • f) x) =
      (r • directSumRightAddEquiv (R := R) (A := A) (B := B) f) j x
    simp [DirectSum.smul_apply, directSumRightAddEquiv_apply, DirectSum.apply_eq_component]

/-- The `j`-th coordinate of `directSumRightLinearEquiv f`. -/
@[simp]
theorem directSumRightLinearEquiv_apply (f : A →ₗ[R] ⨁ j, B j) (j : ι) :
    directSumRightLinearEquiv (R := R) (A := A) (B := B) f j =
      (DirectSum.component R ι B j).comp f := by
  rfl

/-- Applying `directSumRightLinearEquiv.symm` to `DirectSum.lof _ j f`. -/
@[simp]
theorem directSumRightLinearEquiv_symm_apply [DecidableEq ι] (j : ι) (f : A →ₗ[R] B j) :
    (directSumRightLinearEquiv (R := R) (A := A) (B := B)).symm
        (DirectSum.lof R ι (fun j ↦ A →ₗ[R] B j) j f) =
      (DirectSum.lof R ι B j).comp f := by
  rw [DirectSum.lof_eq_of]
  exact directSumRightAddEquiv_symm_apply j f

/-- Applying `directSumRightLinearEquiv.symm` to `DirectSum.of _ j f`. -/
@[simp]
theorem directSumRightLinearEquiv_symm_of [DecidableEq ι] (j : ι) (f : A →ₗ[R] B j) :
    (directSumRightLinearEquiv (R := R) (A := A) (B := B)).symm
        (DirectSum.of (fun j ↦ A →ₗ[R] B j) j f) =
      (DirectSum.lof R ι B j).comp f :=
  directSumRightAddEquiv_symm_apply j f

end CommSemiring

section BothSides

variable {R ι₁ ι₂ : Type*} {A : ι₁ → Type*} {B : ι₂ → Type*}
  [Semiring R] [∀ i, AddCommMonoid (A i)] [∀ i, Module R (A i)]
  [∀ j, AddCommMonoid (B j)] [∀ j, Module R (B j)]

private noncomputable def directSumAddEquivAux [DecidableEq ι₁]
    [∀ i, PaperLib.Module.IsDuallySlender R (A i)] :
    ((⨁ i, A i) →ₗ[R] ⨁ j, B j) ≃+ ∀ i, ⨁ j, (A i →ₗ[R] B j) where
  toFun f i := directSumRightAddEquiv (f.comp (DirectSum.lof R ι₁ A i))
  invFun g := DirectSum.toModule R ι₁ (⨁ j, B j) fun i ↦ directSumRightAddEquiv.symm (g i)
  left_inv f := DirectSum.linearMap_ext _ fun i ↦ LinearMap.ext fun x ↦ by
    simp only [LinearMap.comp_apply, DirectSum.toModule_lof, AddEquiv.symm_apply_apply]
  right_inv g := funext fun i ↦ directSumRightAddEquiv.symm.injective <|
    LinearMap.ext fun x ↦ by
      rw [AddEquiv.symm_apply_apply, LinearMap.comp_apply, DirectSum.toModule_lof]
  map_add' f₁ f₂ := funext fun i ↦ by
    ext j x
    simp [directSumRightAddEquiv_apply, DirectSum.apply_eq_component]

/-- For dually slender source modules `(A i)`, `((⨁ i, A i) →ₗ[R] ⨁ j, B j) ≃+
∀ i, ⨁ j, (A i →ₗ[R] B j)`. -/
noncomputable def directSumAddEquiv [∀ i, PaperLib.Module.IsDuallySlender R (A i)] :
    ((⨁ i, A i) →ₗ[R] ⨁ j, B j) ≃+ ∀ i, ⨁ j, (A i →ₗ[R] B j) := by
  classical
  exact directSumAddEquivAux

/-- Evaluation of `directSumAddEquiv f` at source index `i`. -/
@[simp]
theorem directSumAddEquiv_apply [∀ i, PaperLib.Module.IsDuallySlender R (A i)]
    [d : DecidableEq ι₁] (f : (⨁ i, A i) →ₗ[R] ⨁ j, B j) (i : ι₁) :
    directSumAddEquiv (R := R) (A := A) (B := B) f i =
      directSumRightAddEquiv (f.comp (DirectSum.lof R ι₁ A i)) := by
  ext j x
  change f (@DirectSum.lof R _ ι₁ A _ _ (Classical.decEq ι₁) i x) j =
    f (@DirectSum.lof R _ ι₁ A _ _ d i x) j
  rw [directSum_lof_decidableEq_congr (Classical.decEq ι₁) d i]

/-- Inverse of `directSumAddEquiv` on `g`. -/
@[simp]
theorem directSumAddEquiv_symm_apply [∀ i, PaperLib.Module.IsDuallySlender R (A i)]
    [DecidableEq ι₁] (g : ∀ i, ⨁ j, (A i →ₗ[R] B j)) :
    (directSumAddEquiv (R := R) (A := A) (B := B)).symm g =
      DirectSum.toModule R ι₁ (⨁ j, B j) fun i ↦ directSumRightAddEquiv.symm (g i) := by
  apply (directSumAddEquiv (R := R) (A := A) (B := B)).injective
  ext i j x
  rw [AddEquiv.apply_symm_apply, directSumAddEquiv_apply, directSumRightAddEquiv_apply]
  change _ = ((DirectSum.component R ι₂ B j)
    (DirectSum.toModule R ι₁ (⨁ k, B k) (fun i ↦ directSumRightAddEquiv.symm (g i))
      (DirectSum.lof R ι₁ A i x)))
  rw [DirectSum.toModule_lof]
  rfl

/-- An `R`-linear map `(⨁ i, A i) →ₗ[R] ⨁ j, B j` vanishes if all matrix components vanish. -/
theorem eq_zero_of_directSum_eq_zero [DecidableEq ι₁]
    {f : (⨁ i, A i) →ₗ[R] ⨁ j, B j}
    (h : ∀ i j, (DirectSum.component R ι₂ B j).comp (f.comp (DirectSum.lof R ι₁ A i)) = 0) :
    f = 0 := by
  refine DirectSum.linearMap_ext _ fun i ↦ LinearMap.ext fun x ↦ DFinsupp.ext fun j ↦ ?_
  rw [DirectSum.apply_eq_component R]
  exact LinearMap.congr_fun (h i j) x

/-- A linear map between direct sums of dually slender source modules vanishes iff all of its
components under `directSumAddEquiv` vanish. -/
theorem directSumAddEquiv_eq_zero_iff [∀ i, PaperLib.Module.IsDuallySlender R (A i)]
    (f : (⨁ i, A i) →ₗ[R] ⨁ j, B j) :
    f = 0 ↔ ∀ i j, directSumAddEquiv (R := R) (A := A) (B := B) f i j = 0 := by
  rw [← (directSumAddEquiv (R := R) (A := A) (B := B)).map_eq_zero_iff]
  exact ⟨fun hf i j ↦ by rw [hf]; rfl, fun h ↦ funext fun i ↦ DFinsupp.ext fun j ↦ h i j⟩

end BothSides

section BothSidesCommSemiring

variable {R ι₁ ι₂ : Type*} {A : ι₁ → Type*} {B : ι₂ → Type*}
  [CommSemiring R] [∀ i, AddCommMonoid (A i)] [∀ i, Module R (A i)]
  [∀ i, PaperLib.Module.IsDuallySlender R (A i)]
  [∀ j, AddCommMonoid (B j)] [∀ j, Module R (B j)]

/-- Over a commutative semiring `R`, `LinearMap.directSumAddEquiv` upgrades to an `R`-linear
equivalence `((⨁ i, A i) →ₗ[R] ⨁ j, B j) ≃ₗ[R] ∀ i, ⨁ j, (A i →ₗ[R] B j)`. -/
noncomputable def directSumLinearEquiv :
    ((⨁ i, A i) →ₗ[R] ⨁ j, B j) ≃ₗ[R] ∀ i, ⨁ j, (A i →ₗ[R] B j) where
  __ := directSumAddEquiv (R := R) (A := A) (B := B)
  map_smul' r f := funext fun i ↦ DFinsupp.ext fun j ↦ LinearMap.ext fun x ↦ by
    classical
    simp [directSumAddEquiv_apply, directSumRightAddEquiv_apply, DirectSum.smul_apply,
      DirectSum.apply_eq_component]

/-- Evaluation of `directSumLinearEquiv f` at `i`. -/
@[simp]
theorem directSumLinearEquiv_apply [DecidableEq ι₁]
    (f : (⨁ i, A i) →ₗ[R] ⨁ j, B j) (i : ι₁) :
    directSumLinearEquiv (R := R) (A := A) (B := B) f i =
      directSumRightLinearEquiv (f.comp (DirectSum.lof R ι₁ A i)) := by
  ext j x
  change directSumAddEquiv (R := R) (A := A) (B := B) f i j x = _
  rw [directSumAddEquiv_apply]
  rfl

/-- Inverse of `directSumLinearEquiv` on `g`. -/
@[simp]
theorem directSumLinearEquiv_symm_apply [DecidableEq ι₁]
    (g : ∀ i, ⨁ j, (A i →ₗ[R] B j)) :
    (directSumLinearEquiv (R := R) (A := A) (B := B)).symm g =
      DirectSum.toModule R ι₁ (⨁ j, B j) fun i ↦ directSumRightLinearEquiv.symm (g i) :=
  directSumAddEquiv_symm_apply g

end BothSidesCommSemiring

end LinearMap

/-! ### 2. `Extⁿ` out of arbitrary coproducts in the first argument -/

namespace CategoryTheory.Abelian.Ext

open CategoryTheory CategoryTheory.Limits

section GeneralCoproduct

universe w v u t t'

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] [EnoughInjectives C]
  {J : Type t} {X : J → C} {c : Cofan X}

/-- In an `R`-linear abelian category with enough injectives and `HasExt`,
`CategoryTheory.Abelian.Ext.coproductAddEquiv` upgrades to an `R`-linear equivalence. -/
noncomputable def coproductLinearEquiv (R : Type t') [Ring R] [Linear R C]
    (hc : IsColimit c) (Y : C) (n : ℕ) :
    Ext.{w} c.pt Y n ≃ₗ[R] ∀ i, Ext.{w} (X i) Y n where
  __ := coproductAddEquiv hc Y n
  map_smul' r e := by ext i; simp [coproductAddEquiv_apply]

/-- Evaluation of `coproductLinearEquiv` at summand `i`. -/
@[simp]
theorem coproductLinearEquiv_apply (R : Type t') [Ring R] [Linear R C]
    (hc : IsColimit c) (Y : C) (n : ℕ) (e : Ext.{w} c.pt Y n) (i : J) :
    coproductLinearEquiv R hc Y n e i = (mk₀ (c.inj i)).comp e (zero_add n) :=
  coproductAddEquiv_apply hc Y n e i

/-- Restriction of the inverse of `coproductLinearEquiv` along `c.inj i`. -/
@[simp]
theorem mk₀_comp_coproductLinearEquiv_symm (R : Type t') [Ring R] [Linear R C]
    (hc : IsColimit c) (Y : C) (n : ℕ) (e : ∀ i, Ext.{w} (X i) Y n) (i : J) :
    (mk₀ (c.inj i)).comp ((coproductLinearEquiv R hc Y n).symm e) (zero_add n) = e i :=
  mk₀_comp_coproductAddEquiv_symm hc Y n e i

end GeneralCoproduct

section ModuleCatLeft

universe u v w

variable {R : Type u} [Ring R] [Small.{v} R]

section SameUniverse

variable {ι : Type v} (A : ι → Type v) [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]

/-- In `ModuleCat.{v} R`, `Extⁿ` out of `⨁ i, A i` (`ι : Type v`) identifies with
`∀ i, Extⁿ(A i, Y)`. -/
noncomputable def directSumLeftAddEquiv (Y : ModuleCat.{v} R) (n : ℕ) :
    Ext.{v} (ModuleCat.of R (⨁ i, A i)) Y n ≃+ ∀ i, Ext.{v} (ModuleCat.of R (A i)) Y n := by
  classical
  exact coproductAddEquiv (ModuleCat.coproductCoconeIsColimit fun i ↦ ModuleCat.of R (A i)) Y n

/-- Restriction of a degree-`n` extension out of `⨁ i, A i` to summand `A i`. -/
@[simp]
theorem directSumLeftAddEquiv_apply [d : DecidableEq ι] (Y : ModuleCat.{v} R) (n : ℕ)
    (e : Ext.{v} (ModuleCat.of R (⨁ i, A i)) Y n) (i : ι) :
    directSumLeftAddEquiv A Y n e i =
      (mk₀ (ModuleCat.ofHom (DirectSum.lof R ι A i))).comp e (zero_add n) := by
  unfold directSumLeftAddEquiv
  refine (coproductAddEquiv_apply
    (@ModuleCat.coproductCoconeIsColimit _ _ _ (fun i ↦ ModuleCat.of R (A i))
      (Classical.decEq ι)) Y n e i).trans ?_
  change (mk₀ (ModuleCat.ofHom (@DirectSum.lof R _ ι A _ _ (Classical.decEq ι) i))).comp e
    (zero_add n) = (mk₀ (ModuleCat.ofHom (@DirectSum.lof R _ ι A _ _ d i))).comp e (zero_add n)
  rw [directSum_lof_decidableEq_congr (Classical.decEq ι) d i]

/-- Restricting `(directSumLeftAddEquiv A Y n).symm e` along `DirectSum.lof R ι A i`. -/
@[simp]
theorem mk₀_comp_directSumLeftAddEquiv_symm [DecidableEq ι] (Y : ModuleCat.{v} R) (n : ℕ)
    (e : ∀ i, Ext.{v} (ModuleCat.of R (A i)) Y n) (i : ι) :
    (mk₀ (ModuleCat.ofHom (DirectSum.lof R ι A i))).comp
        ((directSumLeftAddEquiv A Y n).symm e) (zero_add n) = e i := by
  rw [← directSumLeftAddEquiv_apply, AddEquiv.apply_symm_apply]

end SameUniverse

section TypeZeroLeft

variable {ι : Type} (A : ι → Type v) [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]

/-- For a `Type 0` index set `ι` (such as `ℕ`) and `A : ι → Type v`, `Extⁿ` out of `⨁ i, A i`
in `ModuleCat.{v} R` identifies with `∀ i, Extⁿ(A i, Y)`. -/
noncomputable def directSumLeftAddEquivOfType (Y : ModuleCat.{v} R) (n : ℕ) :
    Ext.{v} (ModuleCat.of R (⨁ i, A i)) Y n ≃+ ∀ i, Ext.{v} (ModuleCat.of R (A i)) Y n := by
  classical
  exact coproductAddEquiv (ModuleCat.coproductCoconeIsColimit fun i ↦ ModuleCat.of R (A i)) Y n

/-- Restriction of `directSumLeftAddEquivOfType` to summand `i`. -/
@[simp]
theorem directSumLeftAddEquivOfType_apply [d : DecidableEq ι] (Y : ModuleCat.{v} R) (n : ℕ)
    (e : Ext.{v} (ModuleCat.of R (⨁ i, A i)) Y n) (i : ι) :
    directSumLeftAddEquivOfType A Y n e i =
      (mk₀ (ModuleCat.ofHom (DirectSum.lof R ι A i))).comp e (zero_add n) := by
  unfold directSumLeftAddEquivOfType
  refine (coproductAddEquiv_apply
    (@ModuleCat.coproductCoconeIsColimit _ _ _ (fun i ↦ ModuleCat.of R (A i))
      (Classical.decEq ι)) Y n e i).trans ?_
  change (mk₀ (ModuleCat.ofHom (@DirectSum.lof R _ ι A _ _ (Classical.decEq ι) i))).comp e
    (zero_add n) = (mk₀ (ModuleCat.ofHom (@DirectSum.lof R _ ι A _ _ d i))).comp e (zero_add n)
  rw [directSum_lof_decidableEq_congr (Classical.decEq ι) d i]

/-- Restricting `(directSumLeftAddEquivOfType A Y n).symm e` along `DirectSum.lof R ι A i`. -/
@[simp]
theorem mk₀_comp_directSumLeftAddEquivOfType_symm [DecidableEq ι] (Y : ModuleCat.{v} R) (n : ℕ)
    (e : ∀ i, Ext.{v} (ModuleCat.of R (A i)) Y n) (i : ι) :
    (mk₀ (ModuleCat.ofHom (DirectSum.lof R ι A i))).comp
        ((directSumLeftAddEquivOfType A Y n).symm e) (zero_add n) = e i := by
  rw [← directSumLeftAddEquivOfType_apply, AddEquiv.apply_symm_apply]

end TypeZeroLeft

section SmallAndFiniteLeft

/-- For any `v`-small index type `ι : Type w` and `A : ι → Type v`, `Extⁿ` out of
`Shrink.{v} (⨁ i, A i)` in `ModuleCat.{v} R` identifies with `∀ i, Extⁿ(A i, Y)`. -/
noncomputable def directSumLeftAddEquivOfSmall {ι : Type w} [Small.{v} ι]
    (A : ι → Type v) [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]
    (Y : ModuleCat.{v} R) (n : ℕ) :
    Ext.{v} (ModuleCat.of R (Shrink.{v} (⨁ i, A i))) Y n ≃+
      ∀ i, Ext.{v} (ModuleCat.of R (A i)) Y n :=
  let eι := equivShrink.{v} ι
  let A' : Shrink.{v} ι → Type v := fun k ↦ A (eι.symm k)
  let eMod : Shrink.{v} (⨁ i, A i) ≃ₗ[R] ⨁ k : Shrink.{v} ι, A' k :=
    (Shrink.linearEquiv R (⨁ i, A i)).trans (DirectSum.lequivCongrLeft R eι)
  let eExt₁ := TauCeti.extAddEquivOfIso eMod.toModuleIso (Iso.refl Y) n
  let eExt₂ := directSumLeftAddEquiv A' Y n
  let ePi : (∀ k : Shrink.{v} ι, Ext.{v} (ModuleCat.of R (A' k)) Y n) ≃+
      ∀ i : ι, Ext.{v} (ModuleCat.of R (A i)) Y n :=
    { toFun := fun f i ↦ eι.symm_apply_apply i ▸ f (eι i)
      invFun := fun g k ↦ g (eι.symm k)
      left_inv := fun f ↦ funext fun k ↦ pi_equiv_transport_left eι
        (fun i ↦ Ext.{v} (ModuleCat.of R (A i)) Y n) f k
      right_inv := fun g ↦ funext fun i ↦
        eqRec_apply (fun j ↦ Ext.{v} (ModuleCat.of R (A j)) Y n) (eι.symm_apply_apply i) g
      map_add' := fun f g ↦ funext fun i ↦ eqRec_add
        (fun j ↦ Ext.{v} (ModuleCat.of R (A j)) Y n) (eι.symm_apply_apply i) (f (eι i)) (g (eι i)) }
  eExt₁.trans (eExt₂.trans ePi)

/-- For a finite index type `ι : Type v`, `Extⁿ` out of `⨁ i, A i` identifies additively with
`⨁ i, Extⁿ(A i, Y)`. -/
noncomputable def directSumLeftAddEquivOfFinite {ι : Type v} [Finite ι]
    (A : ι → Type v) [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]
    (Y : ModuleCat.{v} R) (n : ℕ) :
    Ext.{v} (ModuleCat.of R (⨁ i, A i)) Y n ≃+ ⨁ i, Ext.{v} (ModuleCat.of R (A i)) Y n :=
  have := Fintype.ofFinite ι
  (directSumLeftAddEquiv A Y n).trans
    { __ := DFinsupp.equivFunOnFintype.symm
      map_add' := fun _ _ ↦ DFinsupp.ext fun _ ↦ rfl }

end SmallAndFiniteLeft

end ModuleCatLeft

section ModuleCatLeftCommRing

universe u v

/-- Over a commutative ring `R`, `Extⁿ` out of `⨁ i, A i` is `R`-linearly equivalent to
`∀ i, Extⁿ(A i, Y)`. -/
noncomputable def directSumLeftLinearEquiv {R : Type u} [CommRing R] [Small.{v} R]
    {ι : Type v} (A : ι → Type v) [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]
    (Y : ModuleCat.{v} R) (n : ℕ) :
    Ext.{v} (ModuleCat.of R (⨁ i, A i)) Y n ≃ₗ[R] ∀ i, Ext.{v} (ModuleCat.of R (A i)) Y n where
  __ := directSumLeftAddEquiv A Y n
  map_smul' r e := by classical ext i; simp [directSumLeftAddEquiv_apply]

end ModuleCatLeftCommRing

/-! ### 3. `Extⁿ` commuting with direct sums in the second argument -/

section ModuleCatRight

universe u v w

private theorem mk₀_ofHom_sum {R : Type u} [Ring R] {X Y : Type v}
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] [HasExt.{v} (ModuleCat.{v} R)]
    {α : Type*} (s : Finset α) (f : α → X →ₗ[R] Y) :
    mk₀ (ModuleCat.ofHom (∑ a ∈ s, f a)) = ∑ a ∈ s, mk₀ (ModuleCat.ofHom (f a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih, ← mk₀_add, ModuleCat.ofHom_add]

private noncomputable def directSumRightToExtSame (R : Type u) [Ring R] [Small.{v} R]
    {ι : Type v} (A : Type v) [AddCommGroup A] [Module R A]
    (B : ι → Type v) [∀ j, AddCommGroup (B j)] [∀ j, Module R (B j)]
    [DecidableEq ι] (n : ℕ) :
    (⨁ j, Ext.{v} (ModuleCat.of R A) (ModuleCat.of R (B j)) n) →+
      Ext.{v} (ModuleCat.of R A) (ModuleCat.of R (⨁ j, B j)) n :=
  DirectSum.toAddMonoid fun j ↦
    (Ext.mk₀ (ModuleCat.ofHom (DirectSum.lof R ι B j))).postcomp
      (ModuleCat.of R A) (add_zero n)

private theorem directSumRightToExtSame_of (R : Type u) [Ring R] [Small.{v} R]
    {ι : Type v} (A : Type v) [AddCommGroup A] [Module R A]
    (B : ι → Type v) [∀ j, AddCommGroup (B j)] [∀ j, Module R (B j)]
    [DecidableEq ι] (n : ℕ) (j : ι)
    (e : Ext.{v} (ModuleCat.of R A) (ModuleCat.of R (B j)) n) :
    directSumRightToExtSame R A B n
        (DirectSum.of (fun j ↦ Ext.{v} (ModuleCat.of R A) (ModuleCat.of R (B j)) n) j e) =
      e.comp (Ext.mk₀ (ModuleCat.ofHom (DirectSum.lof R ι B j))) (add_zero n) := by
  unfold directSumRightToExtSame
  rw [DirectSum.toAddMonoid_of]
  rfl

private theorem comp_component_directSumRightToExtSame (R : Type u) [Ring R] [Small.{v} R]
    {ι : Type v} (A : Type v) [AddCommGroup A] [Module R A]
    (B : ι → Type v) [∀ j, AddCommGroup (B j)] [∀ j, Module R (B j)]
    [DecidableEq ι] (n : ℕ)
    (y : ⨁ j, Ext.{v} (ModuleCat.of R A) (ModuleCat.of R (B j)) n) (j : ι) :
    (directSumRightToExtSame R A B n y).comp
        (Ext.mk₀ (ModuleCat.ofHom (DirectSum.component R ι B j))) (add_zero n) = y j := by
  induction y using DirectSum.induction_on with
  | zero => simp
  | of k e =>
    rw [directSumRightToExtSame_of, comp_assoc_of_third_deg_zero, mk₀_comp_mk₀]
    have hcomp : (ModuleCat.ofHom (DirectSum.lof R ι B k) ≫
        ModuleCat.ofHom (DirectSum.component R ι B j)) =
        ModuleCat.ofHom (DirectSum.component R ι B j ∘ₗ DirectSum.lof R ι B k) := rfl
    rw [hcomp, DirectSum.component_comp_lof]
    by_cases hkj : k = j
    · subst hkj; simp [DirectSum.of_eq_same]
    · simp [hkj, DirectSum.of_eq_of_ne k j _ (Ne.symm hkj)]
  | add y₁ y₂ hy₁ hy₂ => simp [map_add, add_comp, hy₁, hy₂]

private theorem directSumRightToExtSame_injective (R : Type u) [Ring R] [Small.{v} R]
    {ι : Type v} (A : Type v) [AddCommGroup A] [Module R A]
    (B : ι → Type v) [∀ j, AddCommGroup (B j)] [∀ j, Module R (B j)]
    [DecidableEq ι] (n : ℕ) :
    Function.Injective (directSumRightToExtSame R A B n) := by
  refine (injective_iff_map_eq_zero _).2 fun y hy ↦ DFinsupp.ext fun j ↦ ?_
  have hj := congrArg
    (fun z : Ext.{v} (ModuleCat.of R A) (ModuleCat.of R (⨁ k, B k)) n ↦
      z.comp (Ext.mk₀ (ModuleCat.ofHom (DirectSum.component R ι B j))) (add_zero n)) hy
  simpa [comp_component_directSumRightToExtSame] using hj

private theorem directSumRightToExtSame_bijective_zero (R : Type u) [Ring R] [Small.{v} R]
    {ι : Type v} (A : Type v) [AddCommGroup A] [Module R A] [PaperLib.Module.IsDuallySlender R A]
    (B : ι → Type v) [∀ j, AddCommGroup (B j)] [∀ j, Module R (B j)]
    [DecidableEq ι] :
    Function.Bijective (directSumRightToExtSame R A B 0) := by
  classical
  refine ⟨directSumRightToExtSame_injective R A B 0, fun x ↦ ?_⟩
  let φ : A →ₗ[R] ⨁ j, B j := (Ext.addEquiv₀ x).hom
  let ψ := LinearMap.directSumRightAddEquiv φ
  refine ⟨∑ j ∈ ψ.support, DirectSum.of _ j (Ext.mk₀ (ModuleCat.ofHom (ψ j))), ?_⟩
  rw [map_sum]
  simp only [directSumRightToExtSame_of, mk₀_comp_mk₀]
  have hsum : φ = ∑ j ∈ ψ.support, (DirectSum.lof R ι B j).comp (ψ j) := by
    have hs := congrArg (LinearMap.directSumRightAddEquiv (R := R) (A := A) (B := B)).symm
      (DirectSum.sum_support_of ψ)
    rw [AddEquiv.symm_apply_apply, map_sum] at hs
    simpa [ψ, φ] using hs.symm
  have hcomp (j : ι) : ModuleCat.ofHom (ψ j) ≫ ModuleCat.ofHom (DirectSum.lof R ι B j) =
      ModuleCat.ofHom ((DirectSum.lof R ι B j).comp (ψ j)) := rfl
  simp_rw [hcomp]
  rw [← mk₀_ofHom_sum, ← hsum]
  exact Ext.mk₀_addEquiv₀_apply x

private theorem directSumRightToExtSame_surjective_one_aux (R : Type u) [Ring R] [Small.{v} R]
    {ι : Type v} {A L : Type v} [AddCommGroup A] [Module R A]
    [AddCommGroup L] [Module R L] [Module.Free R L]
    (K : Submodule R L) (hK : K.FG) (e : A ≃ₗ[R] L ⧸ K)
    (B : ι → Type v) [∀ j, AddCommGroup (B j)] [∀ j, Module R (B j)] [DecidableEq ι] :
    Function.Surjective (directSumRightToExtSame R A B 1) := by
  classical
  have : Module.Finite R K := Module.Finite.iff_fg.mpr hK
  let π : L →ₗ[R] A := e.symm.toLinearMap ∘ₗ K.mkQ
  have hπ : Function.Surjective π := e.symm.surjective.comp K.mkQ_surjective
  have hex : Function.Exact K.subtype π := by
    rw [LinearMap.exact_iff, Submodule.range_subtype, LinearMap.ker_comp,
      LinearEquiv.ker, Submodule.comap_bot, Submodule.ker_mkQ]
  let S : ShortComplex (ModuleCat.{v} R) :=
    ShortComplex.moduleCatMk K.subtype π hex.linearMap_comp_eq_zero
  have hS : S.ShortExact := ModuleCat.shortComplex_shortExact S hex K.injective_subtype hπ
  have : Module.Projective R L := Module.Projective.of_free
  have : Projective S.X₂ := ModuleCat.projective_of_categoryTheory_projective (ModuleCat.of R L)
  intro x
  obtain ⟨α, hαx⟩ := Ext.contravariant_sequence_exact₃ hS (ModuleCat.of R (⨁ j, B j)) x
    (Ext.eq_zero_of_projective _) (n₀ := 0) (add_zero 1)
  let extCl : Ext.{v} (ModuleCat.of R A) (ModuleCat.of R K) 1 := hS.extClass
  let α' : Ext.{v} (ModuleCat.of R K) (ModuleCat.of R (⨁ j, B j)) 0 := α
  let φ : K →ₗ[R] ⨁ j, B j := (Ext.addEquiv₀ α').hom
  let ψ := LinearMap.directSumRightAddEquiv φ
  have hsum : φ = ∑ j ∈ ψ.support, (DirectSum.lof R ι B j).comp (ψ j) := by
    have hs := congrArg (LinearMap.directSumRightAddEquiv (R := R) (A := K) (B := B)).symm
      (DirectSum.sum_support_of ψ)
    rw [AddEquiv.symm_apply_apply, map_sum] at hs
    simpa [ψ, φ] using hs.symm
  have hα : α' = ∑ j ∈ ψ.support,
      (Ext.mk₀ (ModuleCat.ofHom (ψ j))).comp
        (Ext.mk₀ (ModuleCat.ofHom (DirectSum.lof R ι B j))) (add_zero 0) := by
    have hα0 : α' = Ext.mk₀ (ModuleCat.ofHom φ) := (Ext.mk₀_addEquiv₀_apply α').symm
    have hcomp (j : ι) : ModuleCat.ofHom (ψ j) ≫ ModuleCat.ofHom (DirectSum.lof R ι B j) =
        ModuleCat.ofHom ((DirectSum.lof R ι B j).comp (ψ j)) := rfl
    rw [hα0]
    simp_rw [mk₀_comp_mk₀, hcomp]
    rw [← mk₀_ofHom_sum, ← hsum]
  refine ⟨∑ j ∈ ψ.support, DirectSum.of _ j
    (extCl.comp (Ext.mk₀ (ModuleCat.ofHom (ψ j))) (add_zero 1)), ?_⟩
  rw [map_sum]
  have hterm : ∀ j ∈ ψ.support,
      directSumRightToExtSame R A B 1
        (DirectSum.of _ j (extCl.comp (Ext.mk₀ (ModuleCat.ofHom (ψ j))) (add_zero 1))) =
      extCl.comp ((Ext.mk₀ (ModuleCat.ofHom (ψ j))).comp
        (Ext.mk₀ (ModuleCat.ofHom (DirectSum.lof R ι B j))) (add_zero 0)) (add_zero 1) := by
    intro j _
    rw [directSumRightToExtSame_of]
    exact comp_assoc extCl (Ext.mk₀ (ModuleCat.ofHom (ψ j)))
      (Ext.mk₀ (ModuleCat.ofHom (DirectSum.lof R ι B j)))
      (add_zero 1) (add_zero 0) rfl
  have hsum_ext : ∀ (s : Finset ι)
      (g : ι → Ext.{v} (ModuleCat.of R K) (ModuleCat.of R (⨁ j, B j)) 0),
      extCl.comp (∑ j ∈ s, g j) (add_zero 1) = ∑ j ∈ s, extCl.comp (g j) (add_zero 1) := by
    intro s g
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Ext.comp_add, ih]
  rw [Finset.sum_congr rfl hterm, ← hsum_ext, ← hα]
  exact hαx

private theorem directSumRightToExtSame_bijective_one (R : Type u) [Ring R] [Small.{v} R]
    {ι : Type v} (A : Type v) [AddCommGroup A] [Module R A] [Module.FinitePresentation R A]
    (B : ι → Type v) [∀ j, AddCommGroup (B j)] [∀ j, Module R (B j)]
    [DecidableEq ι] :
    Function.Bijective (directSumRightToExtSame R A B 1) := by
  refine ⟨directSumRightToExtSame_injective R A B 1, ?_⟩
  obtain ⟨L, _, _, K, e, hfree, hfin, hK⟩ := Module.FinitePresentation.equiv_quotient R A
  exact directSumRightToExtSame_surjective_one_aux R K hK e B

private theorem directSumRightToExtSame_bijective_step (R : Type u) [Ring R] [Small.{v} R]
    {ι : Type v} {A F : Type v} [AddCommGroup A] [Module R A]
    [AddCommGroup F] [Module R F] [Module.Free R F]
    {f : F →ₗ[R] A} (hf : Function.Surjective f)
    (B : ι → Type v) [∀ j, AddCommGroup (B j)] [∀ j, Module R (B j)]
    [DecidableEq ι] {n : ℕ}
    (ih : Function.Bijective (directSumRightToExtSame R (LinearMap.ker f) B (n + 1))) :
    Function.Bijective (directSumRightToExtSame R A B (n + 2)) := by
  let S := f.shortComplexKer
  have hS : S.ShortExact := LinearMap.shortExact_shortComplexKer hf
  have : Module.Projective R F := Module.Projective.of_free
  have : Projective S.X₂ := ModuleCat.projective_of_categoryTheory_projective (ModuleCat.of R F)
  have hbij_top : Function.Bijective
      (hS.extClass.precomp (ModuleCat.of R (⨁ j, B j)) (show 1 + (n + 1) = n + 2 by omega)) :=
    TauCeti.precomp_extClass_bijective hS (ModuleCat.of R (⨁ j, B j)) n
  have hbij_comp (j : ι) : Function.Bijective
      (hS.extClass.precomp (ModuleCat.of R (B j)) (show 1 + (n + 1) = n + 2 by omega)) :=
    TauCeti.precomp_extClass_bijective hS (ModuleCat.of R (B j)) n
  let Φ (j : ι) := AddEquiv.ofBijective
    (hS.extClass.precomp (ModuleCat.of R (B j)) (show 1 + (n + 1) = n + 2 by omega))
    (hbij_comp j)
  let eDS : (⨁ j, Ext.{v} (ModuleCat.of R (LinearMap.ker f)) (ModuleCat.of R (B j)) (n + 1)) ≃+
      ⨁ j, Ext.{v} (ModuleCat.of R A) (ModuleCat.of R (B j)) (n + 2) :=
    DirectSum.congrAddEquiv fun j ↦ Φ j
  have hcomm (y : ⨁ j, Ext.{v} (ModuleCat.of R (LinearMap.ker f)) (ModuleCat.of R (B j)) (n + 1)) :
      directSumRightToExtSame R A B (n + 2) (eDS y) =
        (hS.extClass.precomp (ModuleCat.of R (⨁ j, B j)) (show 1 + (n + 1) = n + 2 by omega))
          (directSumRightToExtSame R (LinearMap.ker f) B (n + 1) y) := by
    induction y using DirectSum.induction_on with
    | zero => simp
    | of j α =>
      have heDS : eDS (DirectSum.of _ j α) = DirectSum.of _ j (Φ j α) := by
        ext k
        simp only [eDS, DirectSum.congrAddEquiv, AddEquiv.toAddMonoidHom_eq_coe]
        by_cases hjk : j = k
        · subst hjk; simp
        · simp [DirectSum.of_eq_of_ne j k _ (Ne.symm hjk)]
      rw [heDS, directSumRightToExtSame_of, directSumRightToExtSame_of]
      exact comp_assoc hS.extClass α
        (Ext.mk₀ (ModuleCat.ofHom (DirectSum.lof R ι B j)))
        (show 1 + (n + 1) = n + 2 by omega) (add_zero (n + 1)) (by omega)
    | add y₁ y₂ hy₁ hy₂ => simp [map_add, hy₁, hy₂]
  exact bijective_of_comp_eq_comp hcomm eDS.bijective hbij_top ih

private theorem directSumRightToExtSame_bijective (R : Type u) [Ring R] [Small.{v} R]
    {ι : Type v} (B : ι → Type v) [∀ j, AddCommGroup (B j)] [∀ j, Module R (B j)]
    [DecidableEq ι] :
    ∀ (n : ℕ) (A : Type v) [AddCommGroup A] [Module R A],
      TauCeti.Huber.IsPseudoCoherentOver R A n →
        Function.Bijective (directSumRightToExtSame R A B n)
  | 0, A, _, _, hA => by
    have := (TauCeti.Huber.IsPseudoCoherentOver.zero_iff).mp hA
    exact directSumRightToExtSame_bijective_zero R A B
  | 1, A, _, _, hA => by
    have := (TauCeti.Huber.IsPseudoCoherentOver.one_iff).mp hA
    exact directSumRightToExtSame_bijective_one R A B
  | n + 2, A, _, _, hA => by
    have hA' : TauCeti.Huber.IsPseudoCoherentOver R A (((n + 1 : ℕ) : ℕ∞) + 1) := by
      simpa [show ((n + 2 : ℕ) : ℕ∞) = ((n + 1 : ℕ) : ℕ∞) + 1 by norm_cast] using hA
    obtain ⟨k, f₀, hf₀, _⟩ := (TauCeti.Huber.IsPseudoCoherentOver.succ_iff).mp hA'
    let eF := Shrink.linearEquiv.{v} R (Fin k → R)
    let f : Shrink.{v} (Fin k → R) →ₗ[R] A := f₀ ∘ₗ eF.toLinearMap
    have hf : Function.Surjective f := hf₀.comp eF.surjective
    have hK : TauCeti.Huber.IsPseudoCoherentOver R (LinearMap.ker f) (n + 1 : ℕ) :=
      (TauCeti.Huber.IsPseudoCoherentOver.succ_iff_ker hf).mp hA'
    exact directSumRightToExtSame_bijective_step R hf B
      (directSumRightToExtSame_bijective R B (n + 1) (LinearMap.ker f) hK)

private noncomputable def directSumRightEquivOfBij (R : Type u) [Ring R] [Small.{v} R]
    {ι : Type v} (A : Type v) [AddCommGroup A] [Module R A]
    (B : ι → Type v) [∀ j, AddCommGroup (B j)] [∀ j, Module R (B j)] (n : ℕ)
    (hbij : @Function.Bijective
      (⨁ j, Ext.{v} (ModuleCat.of R A) (ModuleCat.of R (B j)) n) _
      (@directSumRightToExtSame R _ _ ι A _ _ B _ _ (Classical.decEq ι) n)) :
    Ext.{v} (ModuleCat.of R A) (ModuleCat.of R (⨁ j, B j)) n ≃+
      ⨁ j, Ext.{v} (ModuleCat.of R A) (ModuleCat.of R (B j)) n :=
  (AddEquiv.ofBijective
    (@directSumRightToExtSame R _ _ ι A _ _ B _ _ (Classical.decEq ι) n) hbij).symm

private theorem directSumRightEquivOfBij_apply (R : Type u) [Ring R] [Small.{v} R]
    {ι : Type v} (A : Type v) [AddCommGroup A] [Module R A]
    (B : ι → Type v) [∀ j, AddCommGroup (B j)] [∀ j, Module R (B j)] (n : ℕ)
    (hbij : @Function.Bijective
      (⨁ j, Ext.{v} (ModuleCat.of R A) (ModuleCat.of R (B j)) n) _
      (@directSumRightToExtSame R _ _ ι A _ _ B _ _ (Classical.decEq ι) n))
    (e : Ext.{v} (ModuleCat.of R A) (ModuleCat.of R (⨁ j, B j)) n) (j : ι) :
    directSumRightEquivOfBij R A B n hbij e j =
      e.comp (Ext.mk₀ (ModuleCat.ofHom (DirectSum.component R ι B j))) (add_zero n) := by
  let f := @directSumRightToExtSame R _ _ ι A _ _ B _ _ (Classical.decEq ι) n
  have h : f (directSumRightEquivOfBij R A B n hbij e) = e :=
    (AddEquiv.ofBijective f hbij).apply_symm_apply e
  calc directSumRightEquivOfBij R A B n hbij e j
      = (f (directSumRightEquivOfBij R A B n hbij e)).comp
          (Ext.mk₀ (ModuleCat.ofHom (DirectSum.component R ι B j))) (add_zero n) :=
        (@comp_component_directSumRightToExtSame R _ _ ι A _ _ B _ _
          (Classical.decEq ι) n _ j).symm
    _ = e.comp (Ext.mk₀ (ModuleCat.ofHom (DirectSum.component R ι B j))) (add_zero n) := by
        rw [h]

private theorem directSumRightEquivOfBij_symm_apply (R : Type u) [Ring R] [Small.{v} R]
    {ι : Type v} [d : DecidableEq ι] (A : Type v) [AddCommGroup A] [Module R A]
    (B : ι → Type v) [∀ j, AddCommGroup (B j)] [∀ j, Module R (B j)] (n : ℕ)
    (hbij : @Function.Bijective
      (⨁ j, Ext.{v} (ModuleCat.of R A) (ModuleCat.of R (B j)) n) _
      (@directSumRightToExtSame R _ _ ι A _ _ B _ _ (Classical.decEq ι) n))
    (j : ι) (e : Ext.{v} (ModuleCat.of R A) (ModuleCat.of R (B j)) n) :
    (directSumRightEquivOfBij R A B n hbij).symm (DirectSum.of _ j e) =
      e.comp (Ext.mk₀ (ModuleCat.ofHom (DirectSum.lof R ι B j))) (add_zero n) := by
  let M : ι → Type v := fun k ↦ Ext.{v} (ModuleCat.of R A) (ModuleCat.of R (B k)) n
  have hd := directSum_of_decidableEq_congr (M := M) d (Classical.decEq ι) j e
  change (@directSumRightToExtSame R _ _ ι A _ _ B _ _ (Classical.decEq ι) n)
    (@DirectSum.of ι M _ d j e) = _
  rw [hd, @directSumRightToExtSame_of R _ _ ι A _ _ B _ _ (Classical.decEq ι) n j e,
    directSum_lof_decidableEq_congr (Classical.decEq ι) d j]

section SameUniverseRight

variable (R : Type u) [Ring R] [Small.{v} R]
  {A : Type v} [AddCommGroup A] [Module R A]
  {ι : Type v} (B : ι → Type v) [∀ j, AddCommGroup (B j)] [∀ j, Module R (B j)]

/-- Degree-zero direct-sum commutation in the second argument of `Ext` for any dually slender
`R`-module `A` (in particular any `Module.Finite R A`). -/
noncomputable def directSumRightAddEquivZero [PaperLib.Module.IsDuallySlender R A] :
    Ext.{v} (ModuleCat.of R A) (ModuleCat.of R (⨁ j, B j)) 0 ≃+
      ⨁ j, Ext.{v} (ModuleCat.of R A) (ModuleCat.of R (B j)) 0 :=
  directSumRightEquivOfBij R A B 0
    (@directSumRightToExtSame_bijective_zero R _ _ ι A _ _ _ B _ _ (Classical.decEq ι))

/-- Evaluation of `directSumRightAddEquivZero` at coordinate `j`. -/
@[simp]
theorem directSumRightAddEquivZero_apply [PaperLib.Module.IsDuallySlender R A]
    (e : Ext.{v} (ModuleCat.of R A) (ModuleCat.of R (⨁ j, B j)) 0) (j : ι) :
    directSumRightAddEquivZero R B e j =
      e.comp (Ext.mk₀ (ModuleCat.ofHom (DirectSum.component R ι B j))) (add_zero 0) :=
  directSumRightEquivOfBij_apply R A B 0 _ e j

/-- Inverse of `directSumRightAddEquivZero` on `DirectSum.of _ j e`. -/
@[simp]
theorem directSumRightAddEquivZero_symm_apply [PaperLib.Module.IsDuallySlender R A]
    [DecidableEq ι] (j : ι) (e : Ext.{v} (ModuleCat.of R A) (ModuleCat.of R (B j)) 0) :
    (directSumRightAddEquivZero R B (A := A)).symm (DirectSum.of _ j e) =
      e.comp (Ext.mk₀ (ModuleCat.ofHom (DirectSum.lof R ι B j))) (add_zero 0) :=
  directSumRightEquivOfBij_symm_apply R A B 0 _ j e

/-- For a finitely presented `R`-module `A`, `Ext¹` commutes with arbitrary direct sums in the
second argument. -/
noncomputable def directSumRightAddEquivOne [Module.FinitePresentation R A] :
    Ext.{v} (ModuleCat.of R A) (ModuleCat.of R (⨁ j, B j)) 1 ≃+
      ⨁ j, Ext.{v} (ModuleCat.of R A) (ModuleCat.of R (B j)) 1 :=
  directSumRightEquivOfBij R A B 1
    (@directSumRightToExtSame_bijective_one R _ _ ι A _ _ _ B _ _ (Classical.decEq ι))

/-- Evaluation of `directSumRightAddEquivOne` at coordinate `j`. -/
@[simp]
theorem directSumRightAddEquivOne_apply [Module.FinitePresentation R A]
    (e : Ext.{v} (ModuleCat.of R A) (ModuleCat.of R (⨁ j, B j)) 1) (j : ι) :
    directSumRightAddEquivOne R B e j =
      e.comp (Ext.mk₀ (ModuleCat.ofHom (DirectSum.component R ι B j))) (add_zero 1) :=
  directSumRightEquivOfBij_apply R A B 1 _ e j

/-- Inverse of `directSumRightAddEquivOne` on `DirectSum.of _ j e`. -/
@[simp]
theorem directSumRightAddEquivOne_symm_apply [Module.FinitePresentation R A] [DecidableEq ι]
    (j : ι) (e : Ext.{v} (ModuleCat.of R A) (ModuleCat.of R (B j)) 1) :
    (directSumRightAddEquivOne R B (A := A)).symm (DirectSum.of _ j e) =
      e.comp (Ext.mk₀ (ModuleCat.ofHom (DirectSum.lof R ι B j))) (add_zero 1) :=
  directSumRightEquivOfBij_symm_apply R A B 1 _ j e

/-- For an `n`-pseudocoherent `R`-module `A`, `Extⁿ(A, -)` commutes with arbitrary direct sums in
`ModuleCat.{v} R`. -/
noncomputable def directSumRightAddEquiv
    (n : ℕ) (hA : TauCeti.Huber.IsPseudoCoherentOver R A n) :
    Ext.{v} (ModuleCat.of R A) (ModuleCat.of R (⨁ j, B j)) n ≃+
      ⨁ j, Ext.{v} (ModuleCat.of R A) (ModuleCat.of R (B j)) n :=
  directSumRightEquivOfBij R A B n
    (@directSumRightToExtSame_bijective R _ _ ι B _ _ (Classical.decEq ι) n A _ _ hA)

/-- Evaluation of `directSumRightAddEquiv` at coordinate `j`. -/
@[simp]
theorem directSumRightAddEquiv_apply {n : ℕ} (hA : TauCeti.Huber.IsPseudoCoherentOver R A n)
    (e : Ext.{v} (ModuleCat.of R A) (ModuleCat.of R (⨁ j, B j)) n) (j : ι) :
    directSumRightAddEquiv R B n hA e j =
      e.comp (Ext.mk₀ (ModuleCat.ofHom (DirectSum.component R ι B j))) (add_zero n) :=
  directSumRightEquivOfBij_apply R A B n _ e j

/-- Inverse of `directSumRightAddEquiv` on `DirectSum.of _ j e`. -/
@[simp]
theorem directSumRightAddEquiv_symm_apply [DecidableEq ι]
    {n : ℕ} (hA : TauCeti.Huber.IsPseudoCoherentOver R A n)
    (j : ι) (e : Ext.{v} (ModuleCat.of R A) (ModuleCat.of R (B j)) n) :
    (directSumRightAddEquiv R B n hA).symm (DirectSum.of _ j e) =
      e.comp (Ext.mk₀ (ModuleCat.ofHom (DirectSum.lof R ι B j))) (add_zero n) :=
  directSumRightEquivOfBij_symm_apply R A B n _ j e

private theorem directSumRightToExtSame_bijective_of_finite [Finite ι] [DecidableEq ι] (n : ℕ) :
    Function.Bijective (directSumRightToExtSame R A B n) := by
  have := Fintype.ofFinite ι
  refine ⟨directSumRightToExtSame_injective R A B n, fun x ↦ ?_⟩
  refine ⟨∑ j : ι, DirectSum.of _ j
    (x.comp (Ext.mk₀ (ModuleCat.ofHom (DirectSum.component R ι B j))) (add_zero n)), ?_⟩
  rw [map_sum]
  simp only [directSumRightToExtSame_of, comp_assoc_of_third_deg_zero, mk₀_comp_mk₀]
  have hcomp (j : ι) : ModuleCat.ofHom (DirectSum.component R ι B j) ≫
      ModuleCat.ofHom (DirectSum.lof R ι B j) =
      ModuleCat.ofHom ((DirectSum.lof R ι B j).comp (DirectSum.component R ι B j)) := rfl
  have hid : ∑ j : ι, ((DirectSum.lof R ι B j).comp (DirectSum.component R ι B j)) =
      LinearMap.id := by
    refine LinearMap.ext fun z ↦ ?_
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, DirectSum.lof_eq_of, LinearMap.id_apply]
    exact DirectSum.sum_univ_of z
  simp_rw [hcomp]
  rw [← Ext.comp_sum, ← mk₀_ofHom_sum, hid, ModuleCat.ofHom_id, Ext.comp_mk₀_id]

/-- For a finite index type `ι : Type v`, `Extⁿ(A, -)` commutes with `⨁ j, B j` without any
pseudocoherence or finiteness assumption on `A`. -/
noncomputable def directSumRightAddEquivOfFinite [Finite ι] (n : ℕ) :
    Ext.{v} (ModuleCat.of R A) (ModuleCat.of R (⨁ j, B j)) n ≃+
      ⨁ j, Ext.{v} (ModuleCat.of R A) (ModuleCat.of R (B j)) n :=
  directSumRightEquivOfBij R A B n
    (@directSumRightToExtSame_bijective_of_finite R _ _ A _ _ ι B _ _ _ (Classical.decEq ι) n)

/-- Evaluation of `directSumRightAddEquivOfFinite` at coordinate `j`. -/
@[simp]
theorem directSumRightAddEquivOfFinite_apply [Finite ι] (n : ℕ)
    (e : Ext.{v} (ModuleCat.of R A) (ModuleCat.of R (⨁ j, B j)) n) (j : ι) :
    directSumRightAddEquivOfFinite R B n e j =
      e.comp (Ext.mk₀ (ModuleCat.ofHom (DirectSum.component R ι B j))) (add_zero n) :=
  directSumRightEquivOfBij_apply R A B n _ e j

/-- Inverse of `directSumRightAddEquivOfFinite` on `DirectSum.of _ j e`. -/
@[simp]
theorem directSumRightAddEquivOfFinite_symm_apply [Finite ι] [DecidableEq ι] (n : ℕ)
    (j : ι) (e : Ext.{v} (ModuleCat.of R A) (ModuleCat.of R (B j)) n) :
    (directSumRightAddEquivOfFinite R B n (A := A)).symm (DirectSum.of _ j e) =
      e.comp (Ext.mk₀ (ModuleCat.ofHom (DirectSum.lof R ι B j))) (add_zero n) :=
  directSumRightEquivOfBij_symm_apply R A B n _ j e

end SameUniverseRight

section CommRingRight

variable (R : Type u) [CommRing R] [Small.{v} R]
  {A : Type v} [AddCommGroup A] [Module R A]
  {ι : Type v} (B : ι → Type v) [∀ j, AddCommGroup (B j)] [∀ j, Module R (B j)]

/-- Over a commutative ring `R`, `directSumRightAddEquiv` upgrades to an `R`-linear equivalence. -/
noncomputable def directSumRightLinearEquiv
    (n : ℕ) (hA : TauCeti.Huber.IsPseudoCoherentOver R A n) :
    Ext.{v} (ModuleCat.of R A) (ModuleCat.of R (⨁ j, B j)) n ≃ₗ[R]
      ⨁ j, Ext.{v} (ModuleCat.of R A) (ModuleCat.of R (B j)) n where
  __ := directSumRightAddEquiv R B n hA
  map_smul' r e := DFinsupp.ext fun j ↦ by
    simp [directSumRightAddEquiv_apply, DirectSum.smul_apply]

/-- Evaluation of `directSumRightLinearEquiv` at coordinate `j`. -/
@[simp]
theorem directSumRightLinearEquiv_apply
    {n : ℕ} (hA : TauCeti.Huber.IsPseudoCoherentOver R A n)
    (e : Ext.{v} (ModuleCat.of R A) (ModuleCat.of R (⨁ j, B j)) n) (j : ι) :
    directSumRightLinearEquiv R B n hA e j =
      e.comp (Ext.mk₀ (ModuleCat.ofHom (DirectSum.component R ι B j))) (add_zero n) :=
  directSumRightAddEquiv_apply R B hA e j

/-- Inverse of `directSumRightLinearEquiv` on `DirectSum.lof _ j e`. -/
@[simp]
theorem directSumRightLinearEquiv_symm_apply [DecidableEq ι]
    {n : ℕ} (hA : TauCeti.Huber.IsPseudoCoherentOver R A n)
    (j : ι) (e : Ext.{v} (ModuleCat.of R A) (ModuleCat.of R (B j)) n) :
    (directSumRightLinearEquiv R B n hA).symm (DirectSum.lof R ι _ j e) =
      e.comp (Ext.mk₀ (ModuleCat.ofHom (DirectSum.lof R ι B j))) (add_zero n) := by
  rw [DirectSum.lof_eq_of]
  exact directSumRightAddEquiv_symm_apply R B hA j e

end CommRingRight

section SmallAndTypeZeroRight

/-- For a `v`-small index type `ι : Type w` and an `n`-pseudocoherent module `A`,
`Extⁿ(A, Shrink.{v} (⨁ j, B j))` identifies with `⨁ j, Extⁿ(A, B j)`. -/
noncomputable def directSumRightAddEquivOfSmall (R : Type u) [Ring R] [Small.{v} R]
    {A : Type v} [AddCommGroup A] [Module R A]
    {ι : Type w} [Small.{v} ι] (B : ι → Type v) [∀ j, AddCommGroup (B j)] [∀ j, Module R (B j)]
    (n : ℕ) (hA : TauCeti.Huber.IsPseudoCoherentOver R A n) :
    Ext.{v} (ModuleCat.of R A) (ModuleCat.of R (Shrink.{v} (⨁ j, B j))) n ≃+
      ⨁ j, Ext.{v} (ModuleCat.of R A) (ModuleCat.of R (B j)) n := by
  classical
  let eι := equivShrink.{v} ι
  let B' : Shrink.{v} ι → Type v := fun k ↦ B (eι.symm k)
  let eMod : Shrink.{v} (⨁ j, B j) ≃ₗ[R] ⨁ k : Shrink.{v} ι, B' k :=
    (Shrink.linearEquiv R (⨁ j, B j)).trans (DirectSum.lequivCongrLeft R eι)
  let eExt₁ := TauCeti.extAddEquivOfIso (Iso.refl (ModuleCat.of R A)) eMod.toModuleIso n
  let eExt₂ := directSumRightAddEquiv R B' n hA
  let eDS : (⨁ k : Shrink.{v} ι, Ext.{v} (ModuleCat.of R A) (ModuleCat.of R (B' k)) n) ≃+
      ⨁ j : ι, Ext.{v} (ModuleCat.of R A) (ModuleCat.of R (B j)) n :=
    (DirectSum.equivCongrLeft
      (β := fun j ↦ Ext.{v} (ModuleCat.of R A) (ModuleCat.of R (B j)) n) eι).symm
  exact eExt₁.trans (eExt₂.trans eDS)

/-- For a `Type 0` index set `ι` (such as `ℕ`) and an `n`-pseudocoherent module `A`,
`Extⁿ(A, ⨁ j, B j)` identifies with `⨁ j, Extⁿ(A, B j)`. -/
noncomputable def directSumRightAddEquivOfType (R : Type u) [Ring R] [Small.{v} R]
    {A : Type v} [AddCommGroup A] [Module R A]
    {ι : Type} (B : ι → Type v) [∀ j, AddCommGroup (B j)] [∀ j, Module R (B j)]
    (n : ℕ) (hA : TauCeti.Huber.IsPseudoCoherentOver R A n) :
    Ext.{v} (ModuleCat.of R A) (ModuleCat.of R (⨁ j, B j)) n ≃+
      ⨁ j, Ext.{v} (ModuleCat.of R A) (ModuleCat.of R (B j)) n :=
  (TauCeti.extAddEquivOfIso (Iso.refl (ModuleCat.of R A))
    (Shrink.linearEquiv R (⨁ j, B j)).symm.toModuleIso n).trans
    (directSumRightAddEquivOfSmall R B n hA)

/-- For a `Type 0` index set `ι` and a finitely presented module `A`, `Ext¹(A, ⨁ j, B j)`
identifies with `⨁ j, Ext¹(A, B j)`. -/
noncomputable def directSumRightAddEquivOneOfType (R : Type u) [Ring R] [Small.{v} R]
    {A : Type v} [AddCommGroup A] [Module R A] [Module.FinitePresentation R A]
    {ι : Type} (B : ι → Type v) [∀ j, AddCommGroup (B j)] [∀ j, Module R (B j)] :
    Ext.{v} (ModuleCat.of R A) (ModuleCat.of R (⨁ j, B j)) 1 ≃+
      ⨁ j, Ext.{v} (ModuleCat.of R A) (ModuleCat.of R (B j)) 1 :=
  directSumRightAddEquivOfType R B 1
    (TauCeti.Huber.IsPseudoCoherentOver.one_iff.mpr inferInstance)

end SmallAndTypeZeroRight

end ModuleCatRight

section DoubleDirectSum

universe u v w₁ w₂

section SameUniverseDouble

variable (R : Type u) [Ring R] [Small.{v} R]
  {ι₁ ι₂ : Type v} (A : ι₁ → Type v) (B : ι₂ → Type v)
  [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]
  [∀ j, AddCommGroup (B j)] [∀ j, Module R (B j)]

/-- Double direct-sum decomposition for `Extⁿ`: when every `A i` is `n`-pseudocoherent over `R`,
`Extⁿ(⨁ i, A i, ⨁ j, B j) ≃+ ∀ i, ⨁ j, Extⁿ(A i, B j)`. -/
noncomputable def directSumAddEquiv (n : ℕ)
    (hA : ∀ i, TauCeti.Huber.IsPseudoCoherentOver R (A i) n) :
    Ext.{v} (ModuleCat.of R (⨁ i, A i)) (ModuleCat.of R (⨁ j, B j)) n ≃+
      ∀ i, ⨁ j, Ext.{v} (ModuleCat.of R (A i)) (ModuleCat.of R (B j)) n :=
  (directSumLeftAddEquiv A (ModuleCat.of R (⨁ j, B j)) n).trans
    (AddEquiv.piCongrRight fun i ↦ directSumRightAddEquiv R B n (hA i))

/-- Evaluating `directSumAddEquiv` at `(i, j)`. -/
@[simp]
theorem directSumAddEquiv_apply [DecidableEq ι₁] {n : ℕ}
    (hA : ∀ i, TauCeti.Huber.IsPseudoCoherentOver R (A i) n)
    (e : Ext.{v} (ModuleCat.of R (⨁ i, A i)) (ModuleCat.of R (⨁ j, B j)) n)
    (i : ι₁) (j : ι₂) :
    directSumAddEquiv R A B n hA e i j =
      ((mk₀ (ModuleCat.ofHom (DirectSum.lof R ι₁ A i))).comp e (zero_add n)).comp
        (mk₀ (ModuleCat.ofHom (DirectSum.component R ι₂ B j))) (add_zero n) := by
  simp [directSumAddEquiv]

/-- Componentwise vanishing of `Extⁿ(A i, B j)` implies vanishing of
`Extⁿ(⨁ i, A i, ⨁ j, B j)` whenever each `A i` is `n`-pseudocoherent over `R`. -/
theorem subsingleton_ext_directSum {n : ℕ}
    (hA : ∀ i, TauCeti.Huber.IsPseudoCoherentOver R (A i) n)
    (h : ∀ i j, Subsingleton (Ext.{v} (ModuleCat.of R (A i)) (ModuleCat.of R (B j)) n)) :
    Subsingleton (Ext.{v} (ModuleCat.of R (⨁ i, A i)) (ModuleCat.of R (⨁ j, B j)) n) :=
  (directSumAddEquiv R A B n hA).subsingleton_congr.mpr inferInstance

/-- Degree-zero double direct-sum decomposition for `Ext⁰` when every `A i` is dually slender. -/
noncomputable def directSumAddEquivZero [∀ i, PaperLib.Module.IsDuallySlender R (A i)] :
    Ext.{v} (ModuleCat.of R (⨁ i, A i)) (ModuleCat.of R (⨁ j, B j)) 0 ≃+
      ∀ i, ⨁ j, Ext.{v} (ModuleCat.of R (A i)) (ModuleCat.of R (B j)) 0 :=
  (directSumLeftAddEquiv A (ModuleCat.of R (⨁ j, B j)) 0).trans
    (AddEquiv.piCongrRight fun _ ↦ directSumRightAddEquivZero R B)

/-- Componentwise vanishing of `Ext⁰(A i, B j)` implies vanishing of `Ext⁰(⨁ i, A i, ⨁ j, B j)`
when each `A i` is finitely generated. -/
theorem subsingleton_ext_directSum_zero [∀ i, Module.Finite R (A i)]
    (h : ∀ i j, Subsingleton (Ext.{v} (ModuleCat.of R (A i)) (ModuleCat.of R (B j)) 0)) :
    Subsingleton (Ext.{v} (ModuleCat.of R (⨁ i, A i)) (ModuleCat.of R (⨁ j, B j)) 0) :=
  (directSumAddEquivZero R A B).subsingleton_congr.mpr inferInstance

/-- Degree-one double direct-sum decomposition for `Ext¹` when every `A i` is finitely
presented. -/
noncomputable def directSumAddEquivOne [∀ i, Module.FinitePresentation R (A i)] :
    Ext.{v} (ModuleCat.of R (⨁ i, A i)) (ModuleCat.of R (⨁ j, B j)) 1 ≃+
      ∀ i, ⨁ j, Ext.{v} (ModuleCat.of R (A i)) (ModuleCat.of R (B j)) 1 :=
  (directSumLeftAddEquiv A (ModuleCat.of R (⨁ j, B j)) 1).trans
    (AddEquiv.piCongrRight fun _ ↦ directSumRightAddEquivOne R B)

/-- Componentwise vanishing of `Ext¹(A i, B j)` implies vanishing of `Ext¹(⨁ i, A i, ⨁ j, B j)`
when each `A i` is finitely presented. -/
theorem subsingleton_ext_directSum_one [∀ i, Module.FinitePresentation R (A i)]
    (h : ∀ i j, Subsingleton (Ext.{v} (ModuleCat.of R (A i)) (ModuleCat.of R (B j)) 1)) :
    Subsingleton (Ext.{v} (ModuleCat.of R (⨁ i, A i)) (ModuleCat.of R (⨁ j, B j)) 1) :=
  (directSumAddEquivOne R A B).subsingleton_congr.mpr inferInstance

/-- Double direct-sum decomposition when `ι₂` is finite, requiring no finiteness on `A i`. -/
noncomputable def directSumAddEquivOfFinite [Finite ι₂] (n : ℕ) :
    Ext.{v} (ModuleCat.of R (⨁ i, A i)) (ModuleCat.of R (⨁ j, B j)) n ≃+
      ∀ i, ⨁ j, Ext.{v} (ModuleCat.of R (A i)) (ModuleCat.of R (B j)) n :=
  (directSumLeftAddEquiv A (ModuleCat.of R (⨁ j, B j)) n).trans
    (AddEquiv.piCongrRight fun _ ↦ directSumRightAddEquivOfFinite R B n)

end SameUniverseDouble

section SameUniverseDoubleCommRing

/-- Over a commutative ring `R`, `directSumAddEquiv` upgrades to an `R`-linear equivalence. -/
noncomputable def directSumLinearEquiv (R : Type u) [CommRing R] [Small.{v} R]
    {ι₁ ι₂ : Type v} (A : ι₁ → Type v) (B : ι₂ → Type v)
    [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]
    [∀ j, AddCommGroup (B j)] [∀ j, Module R (B j)] (n : ℕ)
    (hA : ∀ i, TauCeti.Huber.IsPseudoCoherentOver R (A i) n) :
    Ext.{v} (ModuleCat.of R (⨁ i, A i)) (ModuleCat.of R (⨁ j, B j)) n ≃ₗ[R]
      ∀ i, ⨁ j, Ext.{v} (ModuleCat.of R (A i)) (ModuleCat.of R (B j)) n :=
  (directSumLeftLinearEquiv A (ModuleCat.of R (⨁ j, B j)) n).trans
    (LinearEquiv.piCongrRight fun i ↦ directSumRightLinearEquiv R B n (hA i))

end SameUniverseDoubleCommRing

section TypeZeroAndSmallDouble

/-- Double direct-sum decomposition of `Extⁿ` for `Type 0` index sets `ι₁, ι₂` (such as `ℕ`). -/
noncomputable def directSumAddEquivOfType (R : Type u) [Ring R] [Small.{v} R]
    {ι₁ ι₂ : Type} (A : ι₁ → Type v) (B : ι₂ → Type v)
    [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]
    [∀ j, AddCommGroup (B j)] [∀ j, Module R (B j)] (n : ℕ)
    (hA : ∀ i, TauCeti.Huber.IsPseudoCoherentOver R (A i) n) :
    Ext.{v} (ModuleCat.of R (⨁ i, A i)) (ModuleCat.of R (⨁ j, B j)) n ≃+
      ∀ i, ⨁ j, Ext.{v} (ModuleCat.of R (A i)) (ModuleCat.of R (B j)) n :=
  (directSumLeftAddEquivOfType A (ModuleCat.of R (⨁ j, B j)) n).trans
    (AddEquiv.piCongrRight fun i ↦ directSumRightAddEquivOfType R B n (hA i))

/-- Double direct-sum decomposition of `Extⁿ` for `v`-small index types `ι₁ : Type w₁`,
`ι₂ : Type w₂`. -/
noncomputable def directSumAddEquivOfSmall (R : Type u) [Ring R] [Small.{v} R]
    {ι₁ : Type w₁} {ι₂ : Type w₂} [Small.{v} ι₁] [Small.{v} ι₂]
    (A : ι₁ → Type v) (B : ι₂ → Type v)
    [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]
    [∀ j, AddCommGroup (B j)] [∀ j, Module R (B j)] (n : ℕ)
    (hA : ∀ i, TauCeti.Huber.IsPseudoCoherentOver R (A i) n) :
    Ext.{v} (ModuleCat.of R (Shrink.{v} (⨁ i, A i)))
        (ModuleCat.of R (Shrink.{v} (⨁ j, B j))) n ≃+
      ∀ i, ⨁ j, Ext.{v} (ModuleCat.of R (A i)) (ModuleCat.of R (B j)) n :=
  (directSumLeftAddEquivOfSmall A (ModuleCat.of R (Shrink.{v} (⨁ j, B j))) n).trans
    (AddEquiv.piCongrRight fun i ↦ directSumRightAddEquivOfSmall R B n (hA i))

end TypeZeroAndSmallDouble

end DoubleDirectSum

/-! ### 4. Positive witnesses and non-finitely-presented sharpness counterexample -/

section Witnesses

/-- Positive nontriviality witness: `Ext¹_ℤ(ZMod 2, ℤ)` is nontrivial. -/
theorem nontrivial_ext_zmodTwo_int_one :
    Nontrivial (Ext.{0} (ModuleCat.of ℤ (ZMod 2)) (ModuleCat.of ℤ ℤ) 1) := by
  let f : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ := ModuleCat.ofHom (LinearMap.lsmul ℤ ℤ (2 : ℤ))
  let g : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ (ZMod 2) :=
    ModuleCat.ofHom (Int.castAddHom (ZMod 2)).toIntLinearMap
  have hfg : f ≫ g = 0 := ModuleCat.hom_ext <| LinearMap.ext fun (x : ℤ) ↦ by
    change (((2 : ℤ) * x : ℤ) : ZMod 2) = 0
    rw [Int.cast_mul, Int.cast_ofNat, show (2 : ZMod 2) = 0 by decide, zero_mul]
  let S : ShortComplex (ModuleCat.{0} ℤ) := ShortComplex.mk f g hfg
  have hS : S.ShortExact := by
    refine ModuleCat.shortComplex_shortExact S ?_ ?_ ?_
    · intro (x : ℤ)
      refine ⟨fun hx ↦ ?_, fun ⟨(k : ℤ), hk⟩ ↦ ?_⟩
      · change ((x : ℤ) : ZMod 2) = 0 at hx
        obtain ⟨m, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x 2).mp hx
        exact ⟨(m : ℤ), by change (2 : ℤ) * m = ↑(2 : ℕ) * m; simp⟩
      · change (2 : ℤ) * k = x at hk
        rw [← hk]
        change (((2 : ℤ) * k : ℤ) : ZMod 2) = 0
        rw [Int.cast_mul, Int.cast_ofNat, show (2 : ZMod 2) = 0 by decide, zero_mul]
    · intro x y hxy
      change (2 : ℤ) * (x : ℤ) = (2 : ℤ) * (y : ℤ) at hxy
      exact Int.eq_of_mul_eq_mul_left (by decide) hxy
    · intro (y : ZMod 2)
      exact ⟨(ZMod.val y : ℤ), by change ((ZMod.val y : ℤ) : ZMod 2) = y; simp⟩
  refine nontrivial_of_ne hS.extClass 0 fun hzero ↦ ?_
  have hcomp : hS.extClass.comp (mk₀ (𝟙 (ModuleCat.of ℤ ℤ))) (add_zero 1) = 0 := by
    rw [hzero, zero_comp]
  obtain ⟨x₂, hx₂⟩ := Ext.contravariant_sequence_exact₁ hS (ModuleCat.of ℤ ℤ)
    (mk₀ (𝟙 (ModuleCat.of ℤ ℤ))) rfl hcomp
  let φ : ℤ →ₗ[ℤ] ℤ := (addEquiv₀ x₂).hom
  have hx₂' : ((mk₀ f).comp (mk₀ (addEquiv₀ x₂)) (zero_add 0)) = mk₀ (𝟙 (ModuleCat.of ℤ ℤ)) := by
    simpa [Ext.mk₀_addEquiv₀_apply] using hx₂
  rw [mk₀_comp_mk₀] at hx₂'
  have hmor : f ≫ addEquiv₀ x₂ = 𝟙 (ModuleCat.of ℤ ℤ) := Ext.addEquiv₀.symm.injective hx₂'
  have hmap := congrArg (fun (m : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ) ↦ m.hom (1 : ℤ)) hmor
  change φ ((2 : ℤ) * 1) = (1 : ℤ) at hmap
  have heq : φ ((2 : ℤ) * 1) = 2 * φ 1 := by
    simpa [smul_eq_mul] using φ.map_smul (2 : ℤ) 1
  rw [heq] at hmap
  omega

/-- Positive nontriviality witness: `Ext¹_ℤ(ZMod 2, ⨁ _ : ℕ, ℤ)` is nontrivial. -/
theorem nontrivial_ext_zmodTwo_directSum_int_one :
    Nontrivial (Ext.{0} (ModuleCat.of ℤ (ZMod 2)) (ModuleCat.of ℤ (⨁ _ : ℕ, ℤ)) 1) := by
  have : Module.Finite ℤ (ZMod 2) := inferInstance
  have : Module.FinitePresentation ℤ (ZMod 2) := Module.finitePresentation_of_finite ℤ (ZMod 2)
  have : Nontrivial (Ext.{0} (ModuleCat.of ℤ (ZMod 2)) (ModuleCat.of ℤ ℤ) 1) :=
    nontrivial_ext_zmodTwo_int_one
  have : Nontrivial (⨁ _ : ℕ, Ext.{0} (ModuleCat.of ℤ (ZMod 2)) (ModuleCat.of ℤ ℤ) 1) :=
    (DirectSum.of_injective (0 : ℕ)).nontrivial
  exact (directSumRightAddEquivOne ℤ (A := ZMod 2) (fun _ : ℕ ↦ ℤ)).symm.injective.nontrivial

/-- Combined positive witness over `ℤ`: `Ext¹_ℤ(ZMod 2, ⨁ _ : ℕ, ℤ)` is additively equivalent to
`⨁ _ : ℕ, Ext¹_ℤ(ZMod 2, ℤ)` via `directSumRightAddEquivOne`, and both sides are nontrivial. -/
theorem ext_zmodTwo_directSum_int_witness :
    Nonempty (Ext.{0} (ModuleCat.of ℤ (ZMod 2)) (ModuleCat.of ℤ (⨁ _ : ℕ, ℤ)) 1 ≃+
        ⨁ _ : ℕ, Ext.{0} (ModuleCat.of ℤ (ZMod 2)) (ModuleCat.of ℤ ℤ) 1) ∧
      Nontrivial (Ext.{0} (ModuleCat.of ℤ (ZMod 2)) (ModuleCat.of ℤ (⨁ _ : ℕ, ℤ)) 1) ∧
      Nontrivial (⨁ _ : ℕ, Ext.{0} (ModuleCat.of ℤ (ZMod 2)) (ModuleCat.of ℤ ℤ) 1) := by
  have : Module.Finite ℤ (ZMod 2) := inferInstance
  have : Module.FinitePresentation ℤ (ZMod 2) := Module.finitePresentation_of_finite ℤ (ZMod 2)
  have e := directSumRightAddEquivOne ℤ (A := ZMod 2) (fun _ : ℕ ↦ ℤ)
  have h1 : Nontrivial (Ext.{0} (ModuleCat.of ℤ (ZMod 2)) (ModuleCat.of ℤ (⨁ _ : ℕ, ℤ)) 1) :=
    nontrivial_ext_zmodTwo_directSum_int_one
  exact ⟨⟨e⟩, h1, e.injective.nontrivial⟩

/-- The commutative subring of `ℕ → ZMod 2` consisting of eventually constant sequences. -/
def evConstSubring : Subring (ℕ → ZMod 2) where
  carrier := {f : ℕ → ZMod 2 | ∃ N, ∀ n ≥ N, f n = f N}
  one_mem' := ⟨0, fun _ _ ↦ rfl⟩
  mul_mem' := by
    rintro f g ⟨N₁, h₁⟩ ⟨N₂, h₂⟩
    exact ⟨max N₁ N₂, fun n hn ↦ by
      simp [h₁ n (le_trans (le_max_left _ _) hn), h₂ n (le_trans (le_max_right _ _) hn),
        h₁ (max N₁ N₂) (le_max_left _ _), h₂ (max N₁ N₂) (le_max_right _ _)]⟩
  zero_mem' := ⟨0, fun _ _ ↦ rfl⟩
  add_mem' := by
    rintro f g ⟨N₁, h₁⟩ ⟨N₂, h₂⟩
    exact ⟨max N₁ N₂, fun n hn ↦ by
      simp [h₁ n (le_trans (le_max_left _ _) hn), h₂ n (le_trans (le_max_right _ _) hn),
        h₁ (max N₁ N₂) (le_max_left _ _), h₂ (max N₁ N₂) (le_max_right _ _)]⟩
  neg_mem' := fun ⟨N, h⟩ ↦ ⟨N, fun n hn ↦ congrArg Neg.neg (h n hn)⟩

/-- The ideal of `evConstSubring` consisting of finitely supported sequences (eventually zero). -/
def finSuppIdeal : Ideal evConstSubring where
  carrier := {f : evConstSubring | ∃ N, ∀ n ≥ N, f.val n = 0}
  zero_mem' := ⟨0, fun _ _ ↦ rfl⟩
  add_mem' := by
    rintro f g ⟨N₁, h₁⟩ ⟨N₂, h₂⟩
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    change f.val n + g.val n = 0
    rw [h₁ n (le_trans (le_max_left _ _) hn), h₂ n (le_trans (le_max_right _ _) hn), add_zero]
  smul_mem' := by
    rintro r f ⟨N, h⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    change r.val n * f.val n = 0
    rw [h n hn, mul_zero]

private def evConstBasisElt (j : ℕ) : evConstSubring :=
  ⟨fun n ↦ if n = j then 1 else 0, ⟨j + 1, fun n hn ↦ by simp [show n ≠ j by omega]⟩⟩

private theorem evConstBasisElt_mem_ideal (j : ℕ) : evConstBasisElt j ∈ finSuppIdeal :=
  ⟨j + 1, fun n hn ↦ by simp [evConstBasisElt, show n ≠ j by omega]⟩

private theorem evConstBasisElt_apply_self (j : ℕ) : (evConstBasisElt j).val j = 1 := by
  simp [evConstBasisElt]

private theorem evConstBasisElt_apply_ne {j n : ℕ} (h : n ≠ j) : (evConstBasisElt j).val n = 0 := by
  simp [evConstBasisElt, h]

/-- `ZMod 2` viewed as an `evConstSubring`-module via evaluation at `j : ℕ`. -/
@[ext]
structure EvConstEvalMod (j : ℕ) : Type where
  /-- Underlying element of `ZMod 2`. -/
  toZMod : ZMod 2

instance (j : ℕ) : AddCommGroup (EvConstEvalMod j) where
  add x y := ⟨x.toZMod + y.toZMod⟩
  add_assoc _ _ _ := by ext; exact add_assoc _ _ _
  zero := ⟨0⟩
  zero_add _ := by ext; exact zero_add _
  add_zero _ := by ext; exact add_zero _
  nsmul n x := ⟨n • x.toZMod⟩
  nsmul_zero _ := by ext; exact zero_nsmul _
  nsmul_succ _ _ := by ext; exact succ_nsmul _ _
  neg x := ⟨-x.toZMod⟩
  zsmul n x := ⟨n • x.toZMod⟩
  zsmul_zero' _ := by ext; exact zero_zsmul _
  zsmul_succ' n x := by ext; exact SubNegMonoid.zsmul_succ' n x.toZMod
  zsmul_neg' n x := by ext; exact SubNegMonoid.zsmul_neg' n x.toZMod
  neg_add_cancel _ := by ext; exact neg_add_cancel _
  add_comm _ _ := by ext; exact add_comm _ _

instance (j : ℕ) : Module evConstSubring (EvConstEvalMod j) where
  smul r x := ⟨r.val j * x.toZMod⟩
  one_smul _ := by ext; exact one_mul _
  mul_smul _ _ _ := by ext; exact mul_assoc _ _ _
  smul_zero _ := by ext; exact mul_zero _
  smul_add _ _ _ := by ext; exact mul_add _ _ _
  add_smul _ _ _ := by ext; exact add_mul _ _ _
  zero_smul _ := by ext; exact zero_mul _

@[simp]
private theorem evConstEvalMod_smul_toZMod (j : ℕ) (r : evConstSubring) (x : EvConstEvalMod j) :
    (r • x).toZMod = r.val j * x.toZMod := rfl

@[simp]
private theorem evConstEvalMod_zero_toZMod (j : ℕ) : (0 : EvConstEvalMod j).toZMod = 0 := rfl

/-- The cyclic quotient `evConstSubring ⧸ finSuppIdeal` is a finitely generated module over
`evConstSubring`. -/
theorem finite_evConstSubring_quotient :
    Module.Finite evConstSubring (evConstSubring ⧸ finSuppIdeal) :=
  Module.Finite.of_surjective finSuppIdeal.mkQ finSuppIdeal.mkQ_surjective

/-- For every `j : ℕ`, `Ext¹(evConstSubring ⧸ finSuppIdeal, EvConstEvalMod j)` vanishes. -/
theorem subsingleton_ext_evConstQuot_evalMod_one (j : ℕ) :
    Subsingleton (Ext.{0} (ModuleCat.of evConstSubring (evConstSubring ⧸ finSuppIdeal))
      (ModuleCat.of evConstSubring (EvConstEvalMod j)) 1) := by
  let S := finSuppIdeal.mkQ.shortComplexKer
  have hS : S.ShortExact := LinearMap.shortExact_shortComplexKer finSuppIdeal.mkQ_surjective
  have : Projective S.X₂ := ModuleCat.projective_of_categoryTheory_projective S.X₂
  refine subsingleton_of_forall_eq 0 fun e ↦ hS.moduleCat_ext_eq_zero_of_exists_comp_eq ?_ e
  intro φ
  let ej : LinearMap.ker finSuppIdeal.mkQ :=
    ⟨evConstBasisElt j, LinearMap.mem_ker.mpr
      ((Submodule.Quotient.mk_eq_zero finSuppIdeal).mpr (evConstBasisElt_mem_ideal j))⟩
  refine ⟨LinearMap.toSpanSingleton evConstSubring (EvConstEvalMod j) (φ ej), ?_⟩
  ext ⟨x, hx⟩
  simp only [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, S, LinearMap.shortComplexKer,
    ModuleCat.hom_ofHom]
  let y : LinearMap.ker finSuppIdeal.mkQ := ⟨x, hx⟩ - x • ej
  have hy : (1 - evConstBasisElt j) • y = y := by
    apply Subtype.ext
    ext n
    change (1 - (evConstBasisElt j).val n) * (x.val n - x.val n * (evConstBasisElt j).val n) =
      x.val n - x.val n * (evConstBasisElt j).val n
    by_cases hnj : n = j
    · subst hnj; simp [evConstBasisElt_apply_self]
    · simp [evConstBasisElt_apply_ne hnj]
  have hφy : φ y = 0 := by
    have h0 := congrArg φ hy
    rw [map_smul] at h0
    ext
    have hmul : ((1 - evConstBasisElt j) • φ y).toZMod = 0 := by
      rw [evConstEvalMod_smul_toZMod]
      change (1 - (evConstBasisElt j).val j) * (φ y).toZMod = 0
      rw [evConstBasisElt_apply_self, sub_self, zero_mul]
    rw [h0] at hmul
    exact hmul
  have hsplit : (⟨x, hx⟩ : LinearMap.ker finSuppIdeal.mkQ) = x • ej + y := by simp [y]
  change (x • φ ej).toZMod = (φ ⟨x, hx⟩).toZMod
  rw [hsplit, map_add, map_smul, hφy, add_zero]

private noncomputable def evalModIncl :
    finSuppIdeal →ₗ[evConstSubring] ⨁ j : ℕ, EvConstEvalMod j where
  toFun x :=
    ⟨fun j ↦ ⟨x.val.val j⟩, by
      classical
      let N := Classical.choose x.property
      have hN := Classical.choose_spec x.property
      exact Trunc.mk ⟨(Finset.range N).val, fun j ↦ by
        by_cases hj : j < N
        · exact Or.inl (Finset.mem_range.mpr hj)
        · exact Or.inr (by ext; exact hN j (Nat.le_of_not_lt hj))⟩⟩
  map_add' _ _ := DFinsupp.ext fun _ ↦ by ext; rfl
  map_smul' _ _ := DFinsupp.ext fun _ ↦ by ext; rfl

/-- `Ext¹(evConstSubring ⧸ finSuppIdeal, ⨁ j, EvConstEvalMod j)` does NOT vanish. -/
theorem not_subsingleton_ext_evConstQuot_directSum_one :
    ¬ Subsingleton (Ext.{0} (ModuleCat.of evConstSubring (evConstSubring ⧸ finSuppIdeal))
      (ModuleCat.of evConstSubring (⨁ j : ℕ, EvConstEvalMod j)) 1) := by
  classical
  intro hsub
  let S := ShortComplex.moduleCatMk finSuppIdeal.subtype finSuppIdeal.mkQ
    (LinearMap.exact_subtype_mkQ finSuppIdeal).linearMap_comp_eq_zero
  have hS : S.ShortExact := ModuleCat.shortComplex_shortExact S
    (LinearMap.exact_subtype_mkQ finSuppIdeal) finSuppIdeal.injective_subtype
    finSuppIdeal.mkQ_surjective
  obtain ⟨ψ, hψ⟩ := hS.moduleCat_exists_comp_eq_of_ext_eq_zero
    (Y := ModuleCat.of evConstSubring (⨁ j : ℕ, EvConstEvalMod j))
    (fun x ↦ @Subsingleton.elim _ hsub x 0) evalModIncl
  let ψ' : evConstSubring →ₗ[evConstSubring] ⨁ j : ℕ, EvConstEvalMod j := ψ
  let u : ⨁ j : ℕ, EvConstEvalMod j := ψ' 1
  let j : ℕ := u.support.sup id + 1
  have huj : u j = 0 := DFinsupp.notMem_support_iff.mp fun hmem ↦ by
    have hle : j ≤ u.support.sup id := Finset.le_sup (f := id) hmem
    omega
  have h1 := congrArg (fun (f : finSuppIdeal →ₗ[evConstSubring] ⨁ k, EvConstEvalMod k) ↦
    (f ⟨evConstBasisElt j, evConstBasisElt_mem_ideal j⟩ j).toZMod) hψ
  have hsmul : ψ' (evConstBasisElt j) = evConstBasisElt j • u := by
    calc ψ' (evConstBasisElt j) = ψ' (evConstBasisElt j • (1 : evConstSubring)) := by
          rw [smul_eq_mul, mul_one]
      _ = evConstBasisElt j • ψ' 1 := map_smul ψ' _ _
  have hrhs : (evalModIncl ⟨evConstBasisElt j, evConstBasisElt_mem_ideal j⟩ j).toZMod = 1 :=
    evConstBasisElt_apply_self j
  have hlhs : (ψ' (evConstBasisElt j) j).toZMod = 0 := by
    rw [hsmul, DirectSum.smul_apply, evConstEvalMod_smul_toZMod, huj, evConstEvalMod_zero_toZMod,
      mul_zero]
  change (ψ' (evConstBasisElt j) j).toZMod =
    (evalModIncl ⟨evConstBasisElt j, evConstBasisElt_mem_ideal j⟩ j).toZMod at h1
  rw [hlhs, hrhs] at h1
  exact zero_ne_one h1

/-- The cyclic module `evConstSubring ⧸ finSuppIdeal` is not finitely presented. -/
theorem not_finitePresentation_evConstSubring_quotient :
    ¬ Module.FinitePresentation evConstSubring (evConstSubring ⧸ finSuppIdeal) := by
  intro hfp
  have hsub : Subsingleton (⨁ j : ℕ,
      Ext.{0} (ModuleCat.of evConstSubring (evConstSubring ⧸ finSuppIdeal))
        (ModuleCat.of evConstSubring (EvConstEvalMod j)) 1) := by
    have := subsingleton_ext_evConstQuot_evalMod_one
    infer_instance
  exact not_subsingleton_ext_evConstQuot_directSum_one
    ((directSumRightAddEquivOne evConstSubring
      (A := evConstSubring ⧸ finSuppIdeal) EvConstEvalMod).subsingleton_congr.mpr hsub)

/-- Combined sharpness counterexample at `n = 1`: `evConstSubring ⧸ finSuppIdeal` is finitely
generated (`Module.Finite`), fails to be finitely presented, has trivial `Ext¹(-, EvConstEvalMod j)`
for every `j : ℕ`, yet has nontrivial `Ext¹(-, ⨁ j, EvConstEvalMod j)`. -/
theorem finite_not_finitePresentation_ext_one_counterexample :
    Module.Finite evConstSubring (evConstSubring ⧸ finSuppIdeal) ∧
      ¬ Module.FinitePresentation evConstSubring (evConstSubring ⧸ finSuppIdeal) ∧
      (∀ j : ℕ, Subsingleton (Ext.{0} (ModuleCat.of evConstSubring (evConstSubring ⧸ finSuppIdeal))
        (ModuleCat.of evConstSubring (EvConstEvalMod j)) 1)) ∧
      ¬ Subsingleton (Ext.{0} (ModuleCat.of evConstSubring (evConstSubring ⧸ finSuppIdeal))
        (ModuleCat.of evConstSubring (⨁ j : ℕ, EvConstEvalMod j)) 1) :=
  ⟨finite_evConstSubring_quotient, not_finitePresentation_evConstSubring_quotient,
    subsingleton_ext_evConstQuot_evalMod_one, not_subsingleton_ext_evConstQuot_directSum_one⟩

end Witnesses

end CategoryTheory.Abelian.Ext
