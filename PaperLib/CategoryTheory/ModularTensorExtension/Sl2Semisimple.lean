module

public import PaperLib.CategoryTheory.ModularTensorExtension.TemperleyLiebQuotient
public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Abelian.Transfer
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Ribbon.OfSpherical
public import TauCeti.CategoryTheory.Preadditive.Schur
public import TauCeti.CategoryTheory.Semisimple.Basic
public import TauCeti.CategoryTheory.Semisimple.Multiplicity
public import TauCeti.CategoryTheory.Simple.Classes

import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Finite Semisimplicity, Abelianness, and Ribbon Structure of `Sl2TL k`

Establishes that the semisimplified level-$k$ Temperley--Lieb category `Sl2TL k` is a finite
semisimple abelian $\mathbb{C}$-linear spherical ribbon category whose simple isomorphism classes
are canonically indexed by `sl2Alcove k` via the Jones--Wenzl objects `jwObj k hk j`.

## Main declarations

- `CategoryTheory.exists_jw_biproduct`: every object of `Sl2TL k` is isomorphic to a finite
  biproduct of Jones--Wenzl objects `jwObj k hk j`.
- `CategoryTheory.sl2Equiv`: categorical equivalence
  `Sl2TL k ≌ (Discrete (sl2Alcove k) ⥤ FGModuleCat.{0} ℂ)`.
- `CategoryTheory.sl2Abelian`, `CategoryTheory.simple_jwObj`,
  `CategoryTheory.sl2FiniteSemisimple`, `CategoryTheory.sl2SimpleUnit`,
  `CategoryTheory.sl2FinDimEnd`, `CategoryTheory.sl2FinDimUnit`: abelianness, simplicity of
  `jwObj k hk j` and `𝟙_ (Sl2TL k)`, finite semisimplicity, and finite-dimensional simple
  endomorphism algebras.
- `CategoryTheory.jwSimpleEquiv`, `CategoryTheory.jwSimpleEquiv_apply`: canonical bijection
  `sl2Alcove k ≃ TauCeti.SimpleClasses (Sl2TL k)`.
- `CategoryTheory.sl2Balanced`, `CategoryTheory.sl2Ribbon`: balanced and ribbon category
  structures on `Sl2TL k` deduced from sphericity via `TauCeti.ribbonCategory_of_sphericalCategory`.
-/

public section

namespace CategoryTheory

open Category Limits MonoidalCategory BraidedCategory Idempotents
open scoped PaperLib.CategoryTheory.MonoidalIdeal PaperLib.CategoryTheory.MonoidalQuotient

/-! ### Part A: Finite Biproduct Utilities and `jwPower` Matrix Algebra -/

section BiproductHelpers

variable {k : ℕ}

private lemma whiskerRight_sum {ι : Type*} (s : Finset ι) {X₁ X₂ : Sl2TL k}
    (f : ι → (X₁ ⟶ X₂)) (Y : Sl2TL k) :
    (∑ i ∈ s, f i) ▷ Y = ∑ i ∈ s, f i ▷ Y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, MonoidalPreadditive.add_whiskerRight, ih, Finset.sum_insert ha]

private lemma biproduct_map_comp {J : Type} [Finite J] {f g h : J → Sl2TL k}
    (α : ∀ j, f j ⟶ g j) (β : ∀ j, g j ⟶ h j) :
    biproduct.map α ≫ biproduct.map β = biproduct.map (fun j ↦ α j ≫ β j) := by
  apply biproduct.hom_ext'
  intro j
  simp only [biproduct.ι_map_assoc, biproduct.ι_map, Category.assoc]

private noncomputable def biproductTensorRightIso {J : Type} [Fintype J]
    (f : J → Sl2TL k) (Y : Sl2TL k) :
    (⨁ f) ⊗ Y ≅ ⨁ fun j ↦ f j ⊗ Y where
  hom := biproduct.lift fun j ↦ biproduct.π f j ▷ Y
  inv := biproduct.desc fun j ↦ biproduct.ι f j ▷ Y
  hom_inv_id := by
    rw [biproduct.lift_desc]
    have hcomp : ∀ j : J, (biproduct.π f j ▷ Y) ≫ (biproduct.ι f j ▷ Y) =
        (biproduct.π f j ≫ biproduct.ι f j) ▷ Y := fun j ↦ (comp_whiskerRight _ _ Y).symm
    simp_rw [hcomp]
    rw [← whiskerRight_sum, biproduct.total, id_whiskerRight]
  inv_hom_id := by
    apply biproduct.hom_ext'
    intro i
    apply biproduct.hom_ext
    intro j
    simp only [Category.assoc, biproduct.ι_desc_assoc, biproduct.lift_π, Category.id_comp,
      ← comp_whiskerRight]
    by_cases h : i = j
    · subst h
      rw [biproduct.ι_π_self, id_whiskerRight, biproduct.ι_π_self]
    · rw [biproduct.ι_π_ne _ h, MonoidalPreadditive.zero_whiskerRight, biproduct.ι_π_ne _ h]

private noncomputable def biproductSigmaIso {J : Type} [Fintype J] {K : J → Type}
    [∀ j, Fintype (K j)] (g : ∀ j, K j → Sl2TL k) :
    (⨁ fun j ↦ ⨁ fun a ↦ g j a) ≅ ⨁ fun p : Σ j, K j ↦ g p.1 p.2 where
  hom := biproduct.lift fun p ↦ biproduct.π (fun j ↦ ⨁ fun a ↦ g j a) p.1 ≫ biproduct.π (g p.1) p.2
  inv := biproduct.desc fun p ↦ biproduct.ι (g p.1) p.2 ≫ biproduct.ι (fun j ↦ ⨁ fun a ↦ g j a) p.1
  hom_inv_id := by
    rw [biproduct.lift_desc, Fintype.sum_sigma]
    have hinner : ∀ j : J,
        (∑ a : K j, (biproduct.π (fun l ↦ ⨁ fun b ↦ g l b) j ≫ biproduct.π (g j) a) ≫
            biproduct.ι (g j) a ≫ biproduct.ι (fun l ↦ ⨁ fun b ↦ g l b) j) =
          biproduct.π (fun l ↦ ⨁ fun b ↦ g l b) j ≫ biproduct.ι (fun l ↦ ⨁ fun b ↦ g l b) j := by
      intro j
      calc ∑ a : K j, (biproduct.π (fun l ↦ ⨁ fun b ↦ g l b) j ≫ biproduct.π (g j) a) ≫
            biproduct.ι (g j) a ≫ biproduct.ι (fun l ↦ ⨁ fun b ↦ g l b) j
          = ∑ a : K j, biproduct.π (fun l ↦ ⨁ fun b ↦ g l b) j ≫
              (biproduct.π (g j) a ≫ biproduct.ι (g j) a) ≫
                biproduct.ι (fun l ↦ ⨁ fun b ↦ g l b) j := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            simp only [Category.assoc]
        _ = biproduct.π (fun l ↦ ⨁ fun b ↦ g l b) j ≫
              (∑ a : K j, biproduct.π (g j) a ≫ biproduct.ι (g j) a) ≫
                biproduct.ι (fun l ↦ ⨁ fun b ↦ g l b) j := by
            rw [← Preadditive.comp_sum, ← Preadditive.sum_comp]
        _ = biproduct.π (fun l ↦ ⨁ fun b ↦ g l b) j ≫
              biproduct.ι (fun l ↦ ⨁ fun b ↦ g l b) j := by
            rw [biproduct.total, Category.id_comp]
    simp_rw [hinner]
    exact biproduct.total
  inv_hom_id := by
    apply biproduct.hom_ext'
    intro p
    apply biproduct.hom_ext
    intro q
    simp only [Category.assoc, biproduct.ι_desc_assoc, biproduct.lift_π, Category.id_comp]
    by_cases h1 : p.1 = q.1
    · rcases p with ⟨j, a⟩
      rcases q with ⟨j', b⟩
      dsimp only at h1
      subst h1
      rw [biproduct.ι_π_self_assoc]
      by_cases h2 : a = b
      · subst h2
        rw [biproduct.ι_π_self, biproduct.ι_π_self]
      · have hne : (⟨j, a⟩ : Σ j, K j) ≠ ⟨j, b⟩ := fun h ↦ h2 (by cases h; rfl)
        rw [biproduct.ι_π_ne _ h2, biproduct.ι_π_ne _ hne]
    · have hne : p ≠ q := fun h ↦ h1 (congrArg Sigma.fst h)
      rw [biproduct.ι_π_ne_assoc _ h1, zero_comp, comp_zero, biproduct.ι_π_ne _ hne]

private noncomputable def biprodToBiproductIso (X Y : Sl2TL k) :
    X ⊞ Y ≅ ⨁ fun b : Bool ↦ cond b X Y where
  hom := biproduct.lift fun b ↦ match b with | true => biprod.fst | false => biprod.snd
  inv := biproduct.desc fun b ↦ match b with | true => biprod.inl | false => biprod.inr
  hom_inv_id := by
    rw [biproduct.lift_desc, Fintype.sum_bool]
    exact biprod.total
  inv_hom_id := by
    apply biproduct.hom_ext'
    intro a
    apply biproduct.hom_ext
    intro b
    simp only [Category.assoc, biproduct.ι_desc_assoc, biproduct.lift_π, Category.id_comp]
    cases a <;> cases b
    · rw [biproduct.ι_π_self]; exact biprod.inr_snd
    · rw [biproduct.ι_π_ne _ Bool.false_ne_true]; exact biprod.inr_fst
    · rw [biproduct.ι_π_ne _ (Ne.symm Bool.false_ne_true)]; exact biprod.inl_snd
    · rw [biproduct.ι_π_self]; exact biprod.inl_fst

private noncomputable def biproductReindexIso {ι κ : Type} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (f : κ → Sl2TL k) :
    (⨁ fun i ↦ f (e i)) ≅ ⨁ f where
  hom := biproduct.lift fun y ↦ biproduct.π (fun i ↦ f (e i)) (e.symm y) ≫
    eqToHom (congrArg f (e.apply_symm_apply y))
  inv := biproduct.desc fun y ↦ eqToHom (congrArg f (e.apply_symm_apply y).symm) ≫
    biproduct.ι (fun i ↦ f (e i)) (e.symm y)
  hom_inv_id := by
    rw [biproduct.lift_desc]
    apply biproduct.hom_ext'
    intro a
    apply biproduct.hom_ext
    intro b
    simp only [Category.assoc, Category.id_comp, Preadditive.comp_sum, Preadditive.sum_comp]
    rw [Finset.sum_eq_single (e a)]
    · simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      have hea : e.symm (e a) = a := e.symm_apply_apply a
      generalize e.symm (e a) = a' at hea ⊢
      subst hea
      rw [biproduct.ι_π_self_assoc]
    · intro y _ hya
      have hne : a ≠ e.symm y := fun h ↦ hya (by rw [h, e.apply_symm_apply])
      simp only [biproduct.ι_π_ne_assoc _ hne, zero_comp]
    · intro h; exact absurd (Finset.mem_univ _) h
  inv_hom_id := by
    apply biproduct.hom_ext'
    intro x
    apply biproduct.hom_ext
    intro y
    simp only [Category.assoc, biproduct.ι_desc_assoc, biproduct.lift_π, Category.id_comp]
    by_cases h : x = y
    · subst h
      rw [biproduct.ι_π_self_assoc, eqToHom_trans, eqToHom_refl, biproduct.ι_π_self]
    · have hne : e.symm x ≠ e.symm y := fun h' ↦ h (e.symm.injective h')
      rw [biproduct.ι_π_ne_assoc _ hne, zero_comp, comp_zero, biproduct.ι_π_ne _ h]

private noncomputable abbrev jwPower (k : ℕ) (hk : 1 ≤ k) (j : sl2Alcove k) (n : ℕ) : Sl2TL k :=
  ⨁ fun _ : Fin n ↦ jwObj k hk j

private noncomputable def biproductGroupByAlcove {k : ℕ} (hk : 1 ≤ k) {ι : Type} [Fintype ι]
    (idx : ι → sl2Alcove k) :
    (⨁ fun i ↦ jwObj k hk (idx i)) ≅
      ⨁ fun j : sl2Alcove k ↦ jwPower k hk j (Fintype.card {i : ι // idx i = j}) := by
  classical
  let e1 : (Σ j : sl2Alcove k, {i : ι // idx i = j}) ≃ ι := Equiv.sigmaFiberEquiv idx
  let e2 : (Σ j : sl2Alcove k, Fin (Fintype.card {i : ι // idx i = j})) ≃
      Σ j : sl2Alcove k, {i : ι // idx i = j} :=
    Equiv.sigmaCongrRight fun j ↦ (Fintype.equivFin {i : ι // idx i = j}).symm
  let e : (Σ j : sl2Alcove k, Fin (Fintype.card {i : ι // idx i = j})) ≃ ι := e2.trans e1
  have hobj : ∀ p : Σ j : sl2Alcove k, Fin (Fintype.card {i : ι // idx i = j}),
      jwObj k hk (idx (e p)) = jwObj k hk p.1 := fun p ↦ congrArg (jwObj k hk) (e2 p).2.property
  exact (biproductReindexIso e (fun i ↦ jwObj k hk (idx i))).symm ≪≫
    biproduct.mapIso (fun p ↦ eqToIso (hobj p)) ≪≫
    (biproductSigmaIso (fun j (_ : Fin (Fintype.card {i : ι // idx i = j})) ↦ jwObj k hk j)).symm

private noncomputable def jwMatHom {k : ℕ} (hk : 1 ≤ k) (j : sl2Alcove k) {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℂ) : jwPower k hk j m ⟶ jwPower k hk j n :=
  biproduct.matrix fun a b ↦ M a b • 𝟙 (jwObj k hk j)

private lemma jwMatHom_ι_π {k : ℕ} (hk : 1 ≤ k) (j : sl2Alcove k) {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℂ) (a : Fin m) (b : Fin n) :
    biproduct.ι (fun _ : Fin m ↦ jwObj k hk j) a ≫ jwMatHom hk j M ≫
      biproduct.π (fun _ : Fin n ↦ jwObj k hk j) b = M a b • 𝟙 (jwObj k hk j) := by
  rw [jwMatHom, biproduct.matrix_π, biproduct.ι_desc]

private lemma jwMatHom_one {k : ℕ} (hk : 1 ≤ k) (j : sl2Alcove k) (m : ℕ) :
    jwMatHom hk j (1 : Matrix (Fin m) (Fin m) ℂ) = 𝟙 (jwPower k hk j m) := by
  apply biproduct.hom_ext'
  intro a
  apply biproduct.hom_ext
  intro b
  simp only [Category.assoc, Category.id_comp]
  rw [jwMatHom_ι_π, Matrix.one_apply]
  split_ifs with h
  · subst h; rw [one_smul, biproduct.ι_π_self]
  · rw [zero_smul, biproduct.ι_π_ne _ h]

private lemma jwMatHom_mul {k : ℕ} (hk : 1 ≤ k) (j : sl2Alcove k) {m n p : ℕ}
    (M : Matrix (Fin m) (Fin n) ℂ) (N : Matrix (Fin n) (Fin p) ℂ) :
    jwMatHom hk j (M * N) = jwMatHom hk j M ≫ jwMatHom hk j N := by
  apply biproduct.hom_ext'
  intro a
  apply biproduct.hom_ext
  intro c
  simp only [Category.assoc]
  rw [jwMatHom_ι_π, Matrix.mul_apply, Finset.sum_smul]
  calc ∑ b : Fin n, (M a b * N b c) • 𝟙 (jwObj k hk j)
      = ∑ b : Fin n,
          (biproduct.ι (fun _ : Fin m ↦ jwObj k hk j) a ≫ jwMatHom hk j M ≫
              biproduct.π (fun _ : Fin n ↦ jwObj k hk j) b) ≫
            (biproduct.ι (fun _ : Fin n ↦ jwObj k hk j) b ≫ jwMatHom hk j N ≫
              biproduct.π (fun _ : Fin p ↦ jwObj k hk j) c) := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [jwMatHom_ι_π, jwMatHom_ι_π, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
          smul_smul]
    _ = biproduct.ι (fun _ : Fin m ↦ jwObj k hk j) a ≫ jwMatHom hk j M ≫
          (∑ b : Fin n, biproduct.π (fun _ : Fin n ↦ jwObj k hk j) b ≫
            biproduct.ι (fun _ : Fin n ↦ jwObj k hk j) b) ≫
          jwMatHom hk j N ≫ biproduct.π (fun _ : Fin p ↦ jwObj k hk j) c := by
        simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
    _ = biproduct.ι (fun _ : Fin m ↦ jwObj k hk j) a ≫ jwMatHom hk j M ≫
          jwMatHom hk j N ≫ biproduct.π (fun _ : Fin p ↦ jwObj k hk j) c := by
        rw [biproduct.total, Category.id_comp]

private lemma jwMatHom_injective {k : ℕ} (hk : 1 ≤ k) (j : sl2Alcove k) {m n : ℕ} :
    Function.Injective (jwMatHom hk j (m := m) (n := n)) := by
  intro M N hMN
  ext a b
  have h := congrArg (fun f ↦ biproduct.ι (fun _ : Fin m ↦ jwObj k hk j) a ≫ f ≫
    biproduct.π (fun _ : Fin n ↦ jwObj k hk j) b) hMN
  rw [jwMatHom_ι_π, jwMatHom_ι_π] at h
  have hsub : (M a b - N a b) • 𝟙 (jwObj k hk j) = 0 := by rw [sub_smul, h, sub_self]
  exact sub_eq_zero.mp ((smul_id_jwObj_eq_zero_iff hk j _).mp hsub)

private lemma jwMatHom_surjective {k : ℕ} (hk : 1 ≤ k) (j : sl2Alcove k) {m n : ℕ}
    (f : jwPower k hk j m ⟶ jwPower k hk j n) :
    ∃ M : Matrix (Fin m) (Fin n) ℂ, jwMatHom hk j M = f := by
  choose M hM using fun (a : Fin m) (b : Fin n) ↦
    hom_jwObj_eq_smul_id hk j
      (biproduct.ι (fun _ : Fin m ↦ jwObj k hk j) a ≫ f ≫
        biproduct.π (fun _ : Fin n ↦ jwObj k hk j) b)
  refine ⟨Matrix.of M, ?_⟩
  apply biproduct.hom_ext'
  intro a
  apply biproduct.hom_ext
  intro b
  simp only [Category.assoc]
  rw [jwMatHom_ι_π]
  exact (hM a b).symm

private lemma split_matrix_idempotent {m : ℕ} (E : Matrix (Fin m) (Fin m) ℂ) (hE : E * E = E) :
    ∃ (r : ℕ) (S : Matrix (Fin m) (Fin r) ℂ) (R : Matrix (Fin r) (Fin m) ℂ),
      S * R = E ∧ R * S = 1 := by
  let φ : (Fin m → ℂ) →ₗ[ℂ] (Fin m → ℂ) := Matrix.mulVecLin E
  have hφ : φ.comp φ = φ := by
    rw [← Matrix.mulVecLin_mul, hE]
  let r : ℕ := Module.finrank ℂ (LinearMap.range φ)
  let b : Module.Basis (Fin r) ℂ (LinearMap.range φ) := Module.finBasis ℂ (LinearMap.range φ)
  let Slin : (Fin r → ℂ) →ₗ[ℂ] (Fin m → ℂ) :=
    (LinearMap.range φ).subtype.comp b.equivFun.symm.toLinearMap
  let Rlin : (Fin m → ℂ) →ₗ[ℂ] (Fin r → ℂ) :=
    b.equivFun.toLinearMap.comp φ.rangeRestrict
  have hSR_lin : Slin.comp Rlin = φ := by
    apply LinearMap.ext
    intro v
    change (b.equivFun.symm (b.equivFun (φ.rangeRestrict v))).val = φ v
    rw [LinearEquiv.symm_apply_apply]
    rfl
  have hRS_lin : Rlin.comp Slin = LinearMap.id := by
    apply LinearMap.ext
    intro w
    let y : LinearMap.range φ := b.equivFun.symm w
    have hy : φ y.val = y.val := by
      rcases y.property with ⟨u, hu⟩
      rw [← hu]
      exact LinearMap.congr_fun hφ u
    have hy' : φ.rangeRestrict y.val = y := Subtype.ext hy
    change b.equivFun (φ.rangeRestrict y.val) = w
    rw [hy', LinearEquiv.apply_symm_apply]
  refine ⟨r, LinearMap.toMatrix' Slin, LinearMap.toMatrix' Rlin, ?_, ?_⟩
  · apply Matrix.mulVecLin_injective
    rw [Matrix.mulVecLin_mul, LinearMap.mulVecLin_toMatrix', LinearMap.mulVecLin_toMatrix', hSR_lin]
  · apply Matrix.mulVecLin_injective
    rw [Matrix.mulVecLin_mul, LinearMap.mulVecLin_toMatrix', LinearMap.mulVecLin_toMatrix', hRS_lin,
      Matrix.mulVecLin_one]

private lemma hom_jwPower_eq_zero {k : ℕ} (hk : 1 ≤ k) {i j : sl2Alcove k} (hij : i ≠ j)
    {m n : ℕ} (f : jwPower k hk i m ⟶ jwPower k hk j n) : f = 0 := by
  apply biproduct.hom_ext'
  intro a
  apply biproduct.hom_ext
  intro b
  simp only [Category.assoc, comp_zero, zero_comp]
  exact hom_jwObj_eq_zero hk hij _

end BiproductHelpers

/-! ### Part B: Decomposition of Every Object of `Sl2TL k` into `jwObj k hk j` -/

private lemma exists_jw_biproduct_tensor_one {k : ℕ} (hk : 1 ≤ k) (j : sl2Alcove k) :
    ∃ (κ : Type) (_ : Fintype κ) (idx : κ → sl2Alcove k),
      Nonempty (jwObj k hk j ⊗ jwObj k hk ⟨1, by omega⟩ ≅ ⨁ fun a ↦ jwObj k hk (idx a)) := by
  by_cases hj0 : j.val = 0
  · have hj : j = 0 := Fin.ext hj0
    subst hj
    refine ⟨Unit, inferInstance, fun _ ↦ ⟨1, by omega⟩, ⟨?_⟩⟩
    exact tensorIso (jwObjZeroIso k hk) (Iso.refl _) ≪≫ λ_ _ ≪≫
      (biproductUniqueIso (fun _ : Unit ↦ jwObj k hk ⟨1, by omega⟩)).symm
  · by_cases hjk : j.val < k
    · let m := j.val - 1
      have hm1 : m + 1 = j.val := by omega
      have hm2 : m + 2 ≤ k := by omega
      have hj : j = ⟨m + 1, by omega⟩ := Fin.ext hm1.symm
      refine ⟨Bool, inferInstance, fun b ↦ cond b ⟨m, by omega⟩ ⟨m + 2, by omega⟩, ⟨?_⟩⟩
      have e0 : jwObj k hk j ⊗ jwObj k hk ⟨1, by omega⟩ ≅
          jwObj k hk ⟨m + 1, by omega⟩ ⊗ jwObj k hk ⟨1, by omega⟩ :=
        eqToIso (congrArg (fun x ↦ jwObj k hk x ⊗ jwObj k hk ⟨1, by omega⟩) hj)
      refine e0 ≪≫ jwTensorOneIso hk hm2 ≪≫ biprodToBiproductIso _ _ ≪≫
        biproduct.mapIso fun b ↦ ?_
      cases b <;> exact Iso.refl _
    · have hj : j = ⟨k, by omega⟩ := Fin.ext (by have := j.isLt; dsimp only; omega)
      refine ⟨Unit, inferInstance, fun _ ↦ ⟨k - 1, by omega⟩, ⟨?_⟩⟩
      exact eqToIso (congrArg (fun x ↦ jwObj k hk x ⊗ jwObj k hk ⟨1, by omega⟩) hj) ≪≫
        jwTensorOneTopIso hk ≪≫
        (biproductUniqueIso (fun _ : Unit ↦ jwObj k hk ⟨k - 1, by omega⟩)).symm

private lemma exists_jw_biproduct_of {k : ℕ} (hk : 1 ≤ k) :
    ∀ n : ℕ, ∃ (ι : Type) (_ : Fintype ι) (idx : ι → sl2Alcove k),
      Nonempty ((toSl2TL k).obj (SpinTL.of (SpinTL.sl2A k) n) ≅
        ⨁ fun i ↦ jwObj k hk (idx i))
  | 0 => by
    refine ⟨Unit, inferInstance, fun _ ↦ 0, ⟨?_⟩⟩
    exact (Functor.Monoidal.εIso (toSl2TL k)).symm ≪≫ (jwObjZeroIso k hk).symm ≪≫
      (biproductUniqueIso (fun _ : Unit ↦ jwObj k hk 0)).symm
  | n + 1 => by
    obtain ⟨ι, hι, idx, ⟨e⟩⟩ := exists_jw_biproduct_of hk n
    let _ := hι
    choose κ hκ g hg using fun i : ι ↦ exists_jw_biproduct_tensor_one hk (idx i)
    let _ := hκ
    have hsplit : SpinTL.of (SpinTL.sl2A k) (n + 1) =
        SpinTL.of (SpinTL.sl2A k) n ⊗ SpinTL.of (SpinTL.sl2A k) 1 :=
      SpinTL.ext (by simp only [SpinTL.tensorObj_len, SpinTL.len_of])
    refine ⟨Σ i : ι, κ i, inferInstance, fun p ↦ g p.1 p.2, ⟨?_⟩⟩
    exact (toSl2TL k).mapIso (eqToIso hsplit) ≪≫
      (Functor.Monoidal.μIso (toSl2TL k) (SpinTL.of (SpinTL.sl2A k) n)
        (SpinTL.of (SpinTL.sl2A k) 1)).symm ≪≫
      tensorIso e (jwObjOneIso k hk).symm ≪≫
      biproductTensorRightIso (fun i ↦ jwObj k hk (idx i)) (jwObj k hk ⟨1, by omega⟩) ≪≫
      biproduct.mapIso (fun i ↦ (hg i).some) ≪≫
      biproductSigmaIso fun i a ↦ jwObj k hk (g i a)

private lemma exists_jw_biproduct_toKaroubi {k : ℕ} (hk : 1 ≤ k) (M : Sl2Mat k) :
    ∃ (ι : Type) (_ : Fintype ι) (idx : ι → sl2Alcove k),
      Nonempty ((toKaroubi (Sl2Mat k)).obj M ≅ ⨁ fun i ↦ jwObj k hk (idx i)) := by
  choose κ hκ g hg using fun a : M.ι ↦ exists_jw_biproduct_of hk (M.X a).as.len
  let _ := hκ
  have heq : ∀ a : M.ι,
      (toKaroubi (Sl2Mat k)).obj ((Mat_.embedding (Sl2Quot k)).obj (M.X a)) =
        (toSl2TL k).obj (SpinTL.of (SpinTL.sl2A k) (M.X a).as.len) := by
    intro a
    have hX : (M.X a).as = SpinTL.of (SpinTL.sl2A k) (M.X a).as.len := SpinTL.ext rfl
    exact congrArg (toSl2TL k).obj hX
  refine ⟨Σ a : M.ι, κ a, inferInstance, fun p ↦ g p.1 p.2, ⟨?_⟩⟩
  exact (toKaroubi (Sl2Mat k)).mapIso (Mat_.isoBiproductEmbedding M) ≪≫
    (toKaroubi (Sl2Mat k)).mapBiproduct (fun a ↦ (Mat_.embedding (Sl2Quot k)).obj (M.X a)) ≪≫
    biproduct.mapIso (fun a ↦ eqToIso (heq a) ≪≫ (hg a).some) ≪≫
    biproductSigmaIso fun a b ↦ jwObj k hk (g a b)

/-- Every object of `Sl2TL k` is isomorphic to a grouped finite biproduct
`⨁ j : sl2Alcove k, ⨁ (_ : Fin (m j)), jwObj k hk j`. -/
private lemma exists_jwPower_biproduct {k : ℕ} (hk : 1 ≤ k) (P : Sl2TL k) :
    ∃ m : sl2Alcove k → ℕ, Nonempty (P ≅ ⨁ fun j : sl2Alcove k ↦ jwPower k hk j (m j)) := by
  obtain ⟨ι, hι, idx, ⟨e0⟩⟩ := exists_jw_biproduct_toKaroubi hk P.X
  let _ := hι
  let n : sl2Alcove k → ℕ := fun j ↦ Fintype.card {i : ι // idx i = j}
  let e : (toKaroubi (Sl2Mat k)).obj P.X ≅ ⨁ fun j : sl2Alcove k ↦ jwPower k hk j (n j) :=
    e0 ≪≫ biproductGroupByAlcove hk idx
  let q : (⨁ fun j : sl2Alcove k ↦ jwPower k hk j (n j)) ⟶
      (⨁ fun j : sl2Alcove k ↦ jwPower k hk j (n j)) :=
    e.inv ≫ (toKaroubi (Sl2Mat k)).map P.p ≫ e.hom
  have hq_idem : q ≫ q = q := by
    simp only [q, Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp_assoc, P.idem]
  have hq_diag : ∀ i j : sl2Alcove k, i ≠ j →
      biproduct.ι (fun l ↦ jwPower k hk l (n l)) i ≫ q ≫
        biproduct.π (fun l ↦ jwPower k hk l (n l)) j = 0 := fun i j hij ↦
    hom_jwPower_eq_zero hk hij _
  let qj : ∀ j : sl2Alcove k, jwPower k hk j (n j) ⟶ jwPower k hk j (n j) := fun j ↦
    biproduct.ι (fun l ↦ jwPower k hk l (n l)) j ≫ q ≫
      biproduct.π (fun l ↦ jwPower k hk l (n l)) j
  have hq_eq_map : q = biproduct.map qj := by
    apply biproduct.hom_ext'
    intro i
    apply biproduct.hom_ext
    intro j
    simp only [Category.assoc, biproduct.ι_map_assoc]
    by_cases h : i = j
    · subst h; rw [biproduct.ι_π_self, Category.comp_id]
    · rw [biproduct.ι_π_ne _ h, comp_zero, hq_diag i j h]
  have hqj_idem : ∀ j : sl2Alcove k, qj j ≫ qj j = qj j := by
    intro j
    have h := congrArg (fun f ↦ biproduct.ι (fun l ↦ jwPower k hk l (n l)) j ≫ f ≫
      biproduct.π (fun l ↦ jwPower k hk l (n l)) j) hq_idem
    rw [hq_eq_map, biproduct_map_comp] at h
    simpa only [biproduct.ι_map_assoc, biproduct.ι_π_self, Category.comp_id] using h
  choose E hE using fun j : sl2Alcove k ↦ jwMatHom_surjective hk j (qj j)
  have hE_idem : ∀ j : sl2Alcove k, E j * E j = E j := fun j ↦
    jwMatHom_injective hk j (by rw [jwMatHom_mul, hE, hqj_idem])
  choose r S R hSR hRS using fun j : sl2Alcove k ↦ split_matrix_idempotent (E j) (hE_idem j)
  let s_tot : (⨁ fun j : sl2Alcove k ↦ jwPower k hk j (n j)) ⟶
      (⨁ fun j : sl2Alcove k ↦ jwPower k hk j (r j)) :=
    biproduct.map fun j ↦ jwMatHom hk j (S j)
  let r_tot : (⨁ fun j : sl2Alcove k ↦ jwPower k hk j (r j)) ⟶
      (⨁ fun j : sl2Alcove k ↦ jwPower k hk j (n j)) :=
    biproduct.map fun j ↦ jwMatHom hk j (R j)
  have hsr : s_tot ≫ r_tot = q := by
    rw [hq_eq_map, biproduct_map_comp]
    refine congrArg biproduct.map (funext fun j ↦ ?_)
    rw [← jwMatHom_mul, hSR, hE]
  have hrs : r_tot ≫ s_tot = 𝟙 _ := by
    rw [biproduct_map_comp]
    apply biproduct.hom_ext'
    intro j
    rw [biproduct.ι_map, Category.comp_id, ← jwMatHom_mul, hRS, jwMatHom_one, Category.id_comp]
  refine ⟨r, ⟨?_⟩⟩
  exact
    { hom := Karoubi.decompId_i P ≫ e.hom ≫ s_tot
      inv := r_tot ≫ e.inv ≫ Karoubi.decompId_p P
      hom_inv_id := by
        simp only [Category.assoc]
        calc Karoubi.decompId_i P ≫ e.hom ≫ s_tot ≫ r_tot ≫ e.inv ≫ Karoubi.decompId_p P
            = Karoubi.decompId_i P ≫ e.hom ≫ (s_tot ≫ r_tot) ≫ e.inv ≫ Karoubi.decompId_p P := by
                simp only [Category.assoc]
          _ = Karoubi.decompId_i P ≫ (toKaroubi (Sl2Mat k)).map P.p ≫ Karoubi.decompId_p P := by
                rw [hsr]; simp only [q, Category.assoc, Iso.hom_inv_id_assoc]
          _ = (Karoubi.decompId_i P ≫ Karoubi.decompId_p P) ≫
                (Karoubi.decompId_i P ≫ Karoubi.decompId_p P) := by
                rw [Karoubi.decomp_p]; simp only [Category.assoc]
          _ = 𝟙 P := by rw [← Karoubi.decompId, Category.id_comp]
      inv_hom_id := by
        simp only [Category.assoc]
        calc r_tot ≫ e.inv ≫ Karoubi.decompId_p P ≫ Karoubi.decompId_i P ≫ e.hom ≫ s_tot
            = r_tot ≫ (e.inv ≫ (toKaroubi (Sl2Mat k)).map P.p ≫ e.hom) ≫ s_tot := by
                rw [Karoubi.decomp_p]; simp only [Category.assoc]
          _ = (r_tot ≫ s_tot) ≫ (r_tot ≫ s_tot) := by
                change r_tot ≫ q ≫ s_tot = _; rw [← hsr]; simp only [Category.assoc]
          _ = 𝟙 _ := by rw [hrs, Category.id_comp] }

/-- Every object of `Sl2TL k` is isomorphic to a finite biproduct of Jones--Wenzl objects
`jwObj k hk j`. -/
theorem exists_jw_biproduct {k : ℕ} (hk : 1 ≤ k) (P : Sl2TL k) :
    ∃ (ι : Type) (_ : Fintype ι) (idx : ι → sl2Alcove k),
      Nonempty (P ≅ ⨁ fun i ↦ jwObj k hk (idx i)) := by
  obtain ⟨m, ⟨e⟩⟩ := exists_jwPower_biproduct hk P
  refine ⟨Σ j : sl2Alcove k, Fin (m j), inferInstance, fun p ↦ p.1, ⟨?_⟩⟩
  exact e ≪≫ biproductSigmaIso fun j (_ : Fin (m j)) ↦ jwObj k hk j

/-! ### Part C: Equivalence with `Discrete (sl2Alcove k) ⥤ FGModuleCat ℂ` and Abelianness -/

private noncomputable def jwHomPowerEquiv {k : ℕ} (hk : 1 ≤ k) (j : sl2Alcove k)
    (m : sl2Alcove k → ℕ) :
    (Fin (m j) → ℂ) ≃ₗ[ℂ]
      (jwObj k hk j ⟶ ⨁ fun l : sl2Alcove k ↦ jwPower k hk l (m l)) := by
  let toFun : (Fin (m j) → ℂ) →ₗ[ℂ]
      (jwObj k hk j ⟶ ⨁ fun l : sl2Alcove k ↦ jwPower k hk l (m l)) :=
    { toFun := fun v ↦
        ∑ a : Fin (m j), v a •
          (biproduct.ι (fun _ : Fin (m j) ↦ jwObj k hk j) a ≫
            biproduct.ι (fun l ↦ jwPower k hk l (m l)) j)
      map_add' := fun u v ↦ by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
  have hbij : Function.Bijective toFun := by
    constructor
    · intro u v huv
      funext a
      have h := congrArg (fun f ↦ f ≫ biproduct.π (fun l ↦ jwPower k hk l (m l)) j ≫
        biproduct.π (fun _ : Fin (m j) ↦ jwObj k hk j) a) huv
      have heval : ∀ w : Fin (m j) → ℂ,
          toFun w ≫ biproduct.π (fun l ↦ jwPower k hk l (m l)) j ≫
            biproduct.π (fun _ : Fin (m j) ↦ jwObj k hk j) a = w a • 𝟙 (jwObj k hk j) := by
        intro w
        dsimp only [toFun, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Preadditive.sum_comp, Finset.sum_eq_single a]
        · rw [Linear.smul_comp, Category.assoc, biproduct.ι_π_self_assoc, biproduct.ι_π_self]
        · intro b _ hba
          rw [Linear.smul_comp, Category.assoc, biproduct.ι_π_self_assoc,
            biproduct.ι_π_ne _ hba, smul_zero]
        · intro ha; exact absurd (Finset.mem_univ _) ha
      rw [heval u, heval v] at h
      have hsub : (u a - v a) • 𝟙 (jwObj k hk j) = 0 := by rw [sub_smul, h, sub_self]
      exact sub_eq_zero.mp ((smul_id_jwObj_eq_zero_iff hk j _).mp hsub)
    · intro f
      choose c hc using fun a : Fin (m j) ↦
        hom_jwObj_eq_smul_id hk j (f ≫ biproduct.π (fun l ↦ jwPower k hk l (m l)) j ≫
          biproduct.π (fun _ : Fin (m j) ↦ jwObj k hk j) a)
      refine ⟨c, ?_⟩
      apply biproduct.hom_ext
      intro l
      apply biproduct.hom_ext
      intro b
      dsimp only [toFun, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Preadditive.sum_comp, Preadditive.sum_comp]
      by_cases hlj : j = l
      · subst hlj
        rw [Finset.sum_eq_single b]
        · simp only [Linear.smul_comp, Category.assoc, biproduct.ι_π_self, Category.id_comp, ← hc b]
        · intro a _ hab
          simp only [Linear.smul_comp, Category.assoc, biproduct.ι_π_self_assoc,
            biproduct.ι_π_ne _ hab, smul_zero]
        · intro hb; exact absurd (Finset.mem_univ _) hb
      · rw [Finset.sum_eq_zero]
        · symm
          exact hom_jwObj_eq_zero hk hlj _
        · intro a _
          simp only [Linear.smul_comp, Category.assoc, biproduct.ι_π_ne_assoc _ hlj,
            zero_comp, comp_zero, smul_zero]
  exact LinearEquiv.ofBijective toFun hbij

private theorem finiteDimensional_hom_jwObj {k : ℕ} (hk : 1 ≤ k) (j : sl2Alcove k)
    (X : Sl2TL k) : FiniteDimensional ℂ (jwObj k hk j ⟶ X) := by
  obtain ⟨m, ⟨e⟩⟩ := exists_jwPower_biproduct hk X
  let equivHom : (jwObj k hk j ⟶ ⨁ fun l : sl2Alcove k ↦ jwPower k hk l (m l)) ≃ₗ[ℂ]
      (jwObj k hk j ⟶ X) :=
    { toFun := fun f ↦ f ≫ e.inv
      invFun := fun f ↦ f ≫ e.hom
      map_add' := fun _ _ ↦ Preadditive.add_comp _ _ _ _ _ _
      map_smul' := fun _ _ ↦ Linear.smul_comp _ _ _ _ _ _
      left_inv := fun f ↦ by simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      right_inv := fun f ↦ by simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] }
  exact ((jwHomPowerEquiv hk j m).trans equivHom).finiteDimensional

private noncomputable def sl2HomFunctor (k : ℕ) (hk : 1 ≤ k) :
    Sl2TL k ⥤ (Discrete (sl2Alcove k) ⥤ FGModuleCat.{0} ℂ) where
  obj X := Discrete.functor fun j ↦
    let _ : FiniteDimensional ℂ (jwObj k hk j ⟶ X) := finiteDimensional_hom_jwObj hk j X
    FGModuleCat.of ℂ (jwObj k hk j ⟶ X)
  map {X Y} f := Discrete.natTrans fun j ↦
    let _ : FiniteDimensional ℂ (jwObj k hk j.as ⟶ X) := finiteDimensional_hom_jwObj hk j.as X
    let _ : FiniteDimensional ℂ (jwObj k hk j.as ⟶ Y) := finiteDimensional_hom_jwObj hk j.as Y
    FGModuleCat.ofHom
      { toFun := fun g ↦ g ≫ f
        map_add' := fun _ _ ↦ Preadditive.add_comp _ _ _ _ _ _
        map_smul' := fun _ _ ↦ Linear.smul_comp _ _ _ _ _ _ }
  map_id X := by
    ext j g
    exact Category.comp_id g
  map_comp f g := by
    ext j h
    exact (Category.assoc h f g).symm

private lemma sl2HomFunctor_faithful (k : ℕ) (hk : 1 ≤ k) : (sl2HomFunctor k hk).Faithful where
  map_injective {X Y} f₁ f₂ h := by
    obtain ⟨m, ⟨e⟩⟩ := exists_jwPower_biproduct hk X
    rw [← cancel_epi e.inv]
    apply biproduct.hom_ext'
    intro j
    apply biproduct.hom_ext'
    intro a
    let u : jwObj k hk j ⟶ X :=
      biproduct.ι (fun _ : Fin (m j) ↦ jwObj k hk j) a ≫
        biproduct.ι (fun l ↦ jwPower k hk l (m l)) j ≫ e.inv
    have hu := congrArg (fun η : (sl2HomFunctor k hk).obj X ⟶ (sl2HomFunctor k hk).obj Y ↦
      (η.app ⟨j⟩).hom.hom u) h
    change u ≫ f₁ = u ≫ f₂ at hu
    simpa only [u, Category.assoc] using hu

private lemma sl2HomFunctor_full (k : ℕ) (hk : 1 ≤ k) : (sl2HomFunctor k hk).Full where
  map_surjective {X Y} η := by
    obtain ⟨m, ⟨e⟩⟩ := exists_jwPower_biproduct hk X
    let φ (j : sl2Alcove k) : (jwObj k hk j ⟶ X) →ₗ[ℂ] (jwObj k hk j ⟶ Y) := (η.app ⟨j⟩).hom.hom
    let f : X ⟶ Y :=
      e.hom ≫ biproduct.desc fun j ↦ biproduct.desc fun a ↦
        φ j (biproduct.ι (fun _ : Fin (m j) ↦ jwObj k hk j) a ≫
          biproduct.ι (fun l ↦ jwPower k hk l (m l)) j ≫ e.inv)
    refine ⟨f, ?_⟩
    ext j g
    let g' : jwObj k hk j.as ⟶ X := g
    obtain ⟨v, hv⟩ := (jwHomPowerEquiv hk j.as m).surjective (g' ≫ e.hom)
    have hg : g' = ∑ a : Fin (m j.as), v a •
        (biproduct.ι (fun _ : Fin (m j.as) ↦ jwObj k hk j.as) a ≫
          biproduct.ι (fun l ↦ jwPower k hk l (m l)) j.as ≫ e.inv) := by
      have h1 : g' = (jwHomPowerEquiv hk j.as m v) ≫ e.inv := by
        have h0 := congrArg (· ≫ e.inv) hv.symm
        simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using h0
      rw [h1]
      change (∑ a : Fin (m j.as), v a •
          (biproduct.ι (fun _ : Fin (m j.as) ↦ jwObj k hk j.as) a ≫
            biproduct.ι (fun l ↦ jwPower k hk l (m l)) j.as)) ≫ e.inv = _
      simp only [Preadditive.sum_comp, Linear.smul_comp, Category.assoc]
    change g' ≫ f = φ j.as g'
    rw [hg, Preadditive.sum_comp, map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Linear.smul_comp, map_smul]
    congr 1
    simp only [f, Category.assoc, Iso.inv_hom_id_assoc, biproduct.ι_desc]

private lemma sl2HomFunctor_essSurj (k : ℕ) (hk : 1 ≤ k) : (sl2HomFunctor k hk).EssSurj where
  mem_essImage G := by
    let m : sl2Alcove k → ℕ := fun j ↦ Module.finrank ℂ (G.obj ⟨j⟩)
    let X : Sl2TL k := ⨁ fun l : sl2Alcove k ↦ jwPower k hk l (m l)
    refine ⟨X, ⟨Discrete.natIso fun j ↦ ?_⟩⟩
    let _ : FiniteDimensional ℂ (jwObj k hk j.as ⟶ X) := finiteDimensional_hom_jwObj hk j.as X
    let b : Module.Basis (Fin (m j.as)) ℂ (G.obj j) := Module.finBasis ℂ (G.obj j)
    let linEquiv : (jwObj k hk j.as ⟶ X) ≃ₗ[ℂ] G.obj j :=
      (jwHomPowerEquiv hk j.as m).symm.trans b.equivFun.symm
    exact linEquiv.toFGModuleCatIso

/-- Equivalence `Sl2TL k ≌ (Discrete (sl2Alcove k) ⥤ FGModuleCat.{0} ℂ)` for every `k ≥ 1`. -/
noncomputable def sl2Equiv (k : ℕ) (hk : 1 ≤ k) :
    Sl2TL k ≌ (Discrete (sl2Alcove k) ⥤ FGModuleCat.{0} ℂ) := by
  let _ : (sl2HomFunctor k hk).IsEquivalence :=
    ⟨sl2HomFunctor_faithful k hk, sl2HomFunctor_full k hk, sl2HomFunctor_essSurj k hk⟩
  exact (sl2HomFunctor k hk).asEquivalence

/-- `Sl2TL k` is an abelian category for every `k ≥ 1`, preserving its existing `Preadditive`
structure definitionally. -/
@[expose, instance_reducible]
noncomputable def sl2Abelian (k : ℕ) (hk : 1 ≤ k) : Abelian (Sl2TL k) :=
  let _ : (sl2Equiv k hk).functor.IsEquivalence := inferInstance
  abelianOfEquivalence (sl2Equiv k hk).functor

/-! ### Part D: Simplicity, Finite Semisimplicity, Simple Classes, and Ribbon Structure -/

/-- Every Jones--Wenzl object `jwObj k hk j` is simple in `Sl2TL k`. -/
theorem simple_jwObj {k : ℕ} (hk : 1 ≤ k) (j : sl2Alcove k) : Simple (jwObj k hk j) where
  mono_isIso_iff_nonzero {Y} f hf := by
    constructor
    · intro hiso hf0
      have h1 : 𝟙 (jwObj k hk j) = inv f ≫ 0 :=
        (IsIso.inv_hom_id f).symm.trans (congrArg (inv f ≫ ·) hf0)
      rw [comp_zero] at h1
      exact id_jwObj_ne_zero hk j h1
    · intro hne
      obtain ⟨ι, hι, idx, ⟨e⟩⟩ := exists_jw_biproduct hk Y
      let _ := hι
      have hgne : e.inv ≫ f ≠ 0 := by
        intro h0
        apply hne
        have := congrArg (e.hom ≫ ·) h0
        simpa only [Iso.hom_inv_id_assoc, comp_zero] using this
      have hex : ∃ i : ι, biproduct.ι (fun a ↦ jwObj k hk (idx a)) i ≫ e.inv ≫ f ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hgne
        apply biproduct.hom_ext'
        intro i
        rw [comp_zero]
        exact hall i
      obtain ⟨i, hi⟩ := hex
      have hidx : idx i = j := by
        by_contra hij
        exact hi (hom_jwObj_eq_zero hk hij _)
      let g : jwObj k hk j ⟶ jwObj k hk j :=
        eqToHom (congrArg (jwObj k hk) hidx.symm) ≫
          biproduct.ι (fun a ↦ jwObj k hk (idx a)) i ≫ e.inv ≫ f
      obtain ⟨c, hc⟩ := hom_jwObj_eq_smul_id hk j g
      have hc0 : c ≠ 0 := by
        rintro rfl
        rw [zero_smul] at hc
        apply hi
        have := congrArg (eqToHom (congrArg (jwObj k hk) hidx) ≫ ·) hc
        simpa only [g, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, comp_zero] using this
      let s : jwObj k hk j ⟶ Y :=
        c⁻¹ • (eqToHom (congrArg (jwObj k hk) hidx.symm) ≫
          biproduct.ι (fun a ↦ jwObj k hk (idx a)) i ≫ e.inv)
      have hsf : s ≫ f = 𝟙 (jwObj k hk j) := by
        simp only [s, Linear.smul_comp, Category.assoc]
        change c⁻¹ • g = 𝟙 (jwObj k hk j)
        rw [hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
      have hfs : f ≫ s = 𝟙 Y :=
        (cancel_mono f).mp (by rw [Category.assoc, hsf, Category.comp_id, Category.id_comp])
      exact ⟨⟨s, hfs, hsf⟩⟩

/-- The tensor unit `𝟙_ (Sl2TL k)` is simple. -/
theorem sl2SimpleUnit (k : ℕ) (hk : 1 ≤ k) : Simple (𝟙_ (Sl2TL k)) :=
  let _ : Simple (jwObj k hk 0) := simple_jwObj hk 0
  Simple.of_iso (jwObjZeroIso k hk).symm

/-- `Sl2TL k` is a finite semisimple abelian category for every `k ≥ 1`. -/
theorem sl2FiniteSemisimple (k : ℕ) (hk : 1 ≤ k) :
    let _ := sl2Abelian k hk
    TauCeti.IsFiniteSemisimpleCategory (Sl2TL k) := by
  let _ := sl2Abelian k hk
  refine ⟨fun X ↦ ?_⟩
  obtain ⟨ι, hι, idx, ⟨e⟩⟩ := exists_jw_biproduct hk X
  let _ := hι
  exact ⟨ι, inferInstance, fun i ↦ jwObj k hk (idx i), fun i ↦ simple_jwObj hk (idx i),
    inferInstance, ⟨e⟩⟩

/-- Every simple object of `Sl2TL k` is isomorphic to `jwObj k hk j` for some `j : sl2Alcove k`. -/
theorem exists_jw_iso_of_simple {k : ℕ} (hk : 1 ≤ k) (X : Sl2TL k) [Simple X] :
    ∃ j : sl2Alcove k, Nonempty (X ≅ jwObj k hk j) := by
  let _ := sl2Abelian k hk
  obtain ⟨ι, hι, idx, ⟨e⟩⟩ := exists_jw_biproduct hk X
  let _ := hι
  have hene : e.hom ≠ 0 := by
    intro h0
    have h1 : 𝟙 X = e.hom ≫ e.inv := e.hom_inv_id.symm
    rw [h0, zero_comp] at h1
    exact id_ne_zero X h1
  have hex : ∃ i : ι, e.hom ≫ biproduct.π (fun a ↦ jwObj k hk (idx a)) i ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hene
    apply biproduct.hom_ext
    intro i
    rw [zero_comp]
    exact hall i
  obtain ⟨i, hi⟩ := hex
  let _ : Simple (jwObj k hk (idx i)) := simple_jwObj hk (idx i)
  let _ : IsIso (e.hom ≫ biproduct.π (fun a ↦ jwObj k hk (idx a)) i) := isIso_of_hom_simple hi
  exact ⟨idx i, ⟨asIso (e.hom ≫ biproduct.π (fun a ↦ jwObj k hk (idx a)) i)⟩⟩

/-- Every simple object in `Sl2TL k` has a finite-dimensional `ℂ`-endomorphism algebra. -/
theorem sl2FinDimEnd (k : ℕ) (hk : 1 ≤ k) (X : Sl2TL k) [Simple X] :
    FiniteDimensional ℂ (X ⟶ X) := by
  obtain ⟨j, ⟨e⟩⟩ := exists_jw_iso_of_simple hk X
  let _ : FiniteDimensional ℂ (jwObj k hk j ⟶ X) := finiteDimensional_hom_jwObj hk j X
  let equivEnd : (jwObj k hk j ⟶ X) ≃ₗ[ℂ] (X ⟶ X) :=
    { toFun := fun f ↦ e.hom ≫ f
      invFun := fun f ↦ e.inv ≫ f
      map_add' := fun _ _ ↦ Preadditive.comp_add _ _ _ _ _ _
      map_smul' := fun _ _ ↦ Linear.comp_smul _ _ _ _ _ _
      left_inv := fun f ↦ by simp only [Iso.inv_hom_id_assoc]
      right_inv := fun f ↦ by simp only [Iso.hom_inv_id_assoc] }
  exact equivEnd.finiteDimensional

/-- The endomorphism algebra of the tensor unit `𝟙_ (Sl2TL k)` is finite-dimensional over `ℂ`. -/
theorem sl2FinDimUnit (k : ℕ) (hk : 1 ≤ k) :
    FiniteDimensional ℂ (𝟙_ (Sl2TL k) ⟶ 𝟙_ (Sl2TL k)) :=
  let _ := sl2SimpleUnit k hk
  sl2FinDimEnd k hk (𝟙_ (Sl2TL k))

/-- Canonical bijection between the level-$k$ alcove `sl2Alcove k` and the simple isomorphism
classes `TauCeti.SimpleClasses (Sl2TL k)`. -/
@[expose]
noncomputable def jwSimpleEquiv (k : ℕ) (hk : 1 ≤ k) :
    sl2Alcove k ≃ TauCeti.SimpleClasses (Sl2TL k) := by
  refine Equiv.ofBijective
    (fun j ↦ let _ := simple_jwObj hk j; TauCeti.SimpleClasses.classOf (jwObj k hk j)) ⟨?_, ?_⟩
  · intro i j hij
    by_contra hne
    let _ := simple_jwObj hk i
    let _ := simple_jwObj hk j
    obtain ⟨e⟩ := (TauCeti.SimpleClasses.classOf_eq_iff_nonempty_iso _ _).mp hij
    have h0 : e.hom = 0 := hom_jwObj_eq_zero hk hne e.hom
    have h1 : 𝟙 (jwObj k hk i) = e.hom ≫ e.inv := e.hom_inv_id.symm
    rw [h0, zero_comp] at h1
    exact id_jwObj_ne_zero hk i h1
  · intro S
    obtain ⟨j, ⟨e⟩⟩ := exists_jw_iso_of_simple hk S.repr
    let _ := simple_jwObj hk j
    refine ⟨j, ?_⟩
    rw [← TauCeti.SimpleClasses.classOf_repr S]
    exact (TauCeti.SimpleClasses.classOf_eq_iff_nonempty_iso _ _).mpr ⟨e.symm⟩

@[simp]
theorem jwSimpleEquiv_apply (k : ℕ) (hk : 1 ≤ k) (j : sl2Alcove k) :
    jwSimpleEquiv k hk j =
      @TauCeti.SimpleClasses.classOf (Sl2TL k) _ _ (jwObj k hk j) (simple_jwObj hk j) := rfl

/-- The balanced structure on `Sl2TL k` induced by its braided pivotal structure. -/
@[expose, instance_reducible]
noncomputable def sl2Balanced (k : ℕ) : TauCeti.BalancedCategory (Sl2TL k) :=
  TauCeti.balancedOfBraidedPivotal (Sl2TL k)

/-- The spherical structure on `Sl2TL k` makes `sl2Balanced k` a `TauCeti.RibbonCategory`. -/
theorem sl2Ribbon (k : ℕ) (hk : 1 ≤ k) :
    let _ := sl2Balanced k
    TauCeti.RibbonCategory (Sl2TL k) := by
  let _ := sl2Abelian k hk
  let _ := sl2FiniteSemisimple k hk
  let _ := sl2SimpleUnit k hk
  exact TauCeti.ribbonCategory_of_sphericalCategory (R := ℂ)
    (fun S _ ↦ let _ := sl2FinDimEnd k hk S; (TauCeti.bijective_algebraMap_end_of_simple ℂ S).2)

/-- Scalar multiples of `𝟙 (𝟙_ (Sl2TL k))` evaluate to their scalar under `endAlgEquivOfSimple`. -/
theorem endAlgEquivOfSimple_unit_smul (k : ℕ) (hk : 1 ≤ k) (c : ℂ) :
    let _ := sl2Abelian k hk
    let _ := sl2SimpleUnit k hk
    let _ := sl2FinDimUnit k hk
    TauCeti.endAlgEquivOfSimple ℂ (𝟙_ (Sl2TL k)) (End.of (c • 𝟙 (𝟙_ (Sl2TL k)))) = c := by
  let _ := sl2Abelian k hk
  let _ := sl2SimpleUnit k hk
  let _ := sl2FinDimUnit k hk
  dsimp only
  rw [End.of_smul, map_smul]
  change c • TauCeti.endAlgEquivOfSimple ℂ (𝟙_ (Sl2TL k)) 1 = c
  rw [map_one, smul_eq_mul, mul_one]

/-- Simple multiplicities distribute over right tensoring via the Jones--Wenzl basis. -/
theorem simpleMultiplicities_tensor_right {k : ℕ} (hk : 1 ≤ k) (X Y : Sl2TL k) (c : sl2Alcove k) :
    let _ := sl2Abelian k hk
    let _ := sl2FiniteSemisimple k hk
    TauCeti.simpleMultiplicities (X ⊗ Y) (jwSimpleEquiv k hk c) =
      ∑ m : sl2Alcove k,
        TauCeti.simpleMultiplicities X (jwSimpleEquiv k hk m) *
          TauCeti.simpleMultiplicities (jwObj k hk m ⊗ Y) (jwSimpleEquiv k hk c) := by
  classical
  let _ := sl2Abelian k hk
  let _ := sl2FiniteSemisimple k hk
  obtain ⟨ι, hι, idx, ⟨eX⟩⟩ := exists_jw_biproduct hk X
  let _ := hι
  choose κ hκ g hg using fun i : ι ↦ exists_jw_biproduct hk (jwObj k hk (idx i) ⊗ Y)
  let _ := hκ
  let eY : ∀ i : ι, jwObj k hk (idx i) ⊗ Y ≅ ⨁ fun a : κ i ↦ jwObj k hk (g i a) :=
    fun i ↦ (hg i).some
  let eXY : X ⊗ Y ≅ ⨁ fun p : Σ i : ι, κ i ↦ jwObj k hk (g p.1 p.2) :=
    tensorIso eX (Iso.refl Y) ≪≫
      biproductTensorRightIso (fun i ↦ jwObj k hk (idx i)) Y ≪≫
      biproduct.mapIso eY ≪≫
      biproductSigmaIso (fun i a ↦ jwObj k hk (g i a))
  let _ : ∀ p : Σ i : ι, κ i, Simple (jwObj k hk (g p.1 p.2)) := fun p ↦ simple_jwObj hk _
  let _ : ∀ (i : ι) (a : κ i), Simple (jwObj k hk (g i a)) := fun i a ↦ simple_jwObj hk _
  let _ : ∀ i : ι, Simple (jwObj k hk (idx i)) := fun i ↦ simple_jwObj hk _
  have hXY : TauCeti.simpleMultiplicities (X ⊗ Y) (jwSimpleEquiv k hk c) =
      ∑ i : ι, TauCeti.simpleMultiplicities (jwObj k hk (idx i) ⊗ Y) (jwSimpleEquiv k hk c) := by
    rw [TauCeti.simpleMultiplicities_eq_of_iso_biproduct _ eXY, sum_apply,
      Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [TauCeti.simpleMultiplicities_eq_of_iso_biproduct _ (eY i), sum_apply]
  dsimp only
  rw [hXY, ← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset ι))
    (t := (Finset.univ : Finset (sl2Alcove k))) (g := idx) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_congr rfl (fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]), Finset.sum_const,
    smul_eq_mul]
  congr 1
  rw [TauCeti.simpleMultiplicities_apply_eq_card (fun i ↦ jwObj k hk (idx i)) eX,
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ by subst h; rfl, fun h ↦ (jwSimpleEquiv k hk).injective h⟩

end CategoryTheory
