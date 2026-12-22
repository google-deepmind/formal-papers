module

public import PaperLib.Algebra.Lie.FreeMetabelian.Defs
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary

import Mathlib.LinearAlgebra.Matrix.Transvection
import TauCeti.Algebra.DirectSum.Internal

/-!
# Elementary and Tame Automorphisms of Free and Free Metabelian Lie Algebras

This module develops elementary and tame automorphisms of `FreeLieAlgebra R X` and
`LieAlgebra.FreeMetabelianLie R X`:

* `FreeLieAlgebra.elemLieEquiv`, `FreeLieAlgebra.TAut`, `FreeLieAlgebra.linearEquivAut`,
  `FreeLieAlgebra.linearLieEquiv`, `FreeLieAlgebra.shearAut`.
* `FreeLieAlgebra.toMetabelianHom` and `FreeLieAlgebra.toMetabelianAut`.
* `LieAlgebra.FreeMetabelianLie.elemLieEquiv`, `LieAlgebra.FreeMetabelianLie.TAut`,
  `LieAlgebra.FreeMetabelianLie.linearEquivAut`, `LieAlgebra.FreeMetabelianLie.linearLieEquiv`,
  `LieAlgebra.FreeMetabelianLie.shearAut`.
* **Tame lift**: `LieAlgebra.FreeMetabelianLie.TAut_eq_map_toMetabelianAut` and
  `LieAlgebra.FreeMetabelianLie.exists_tame_lift`.
* **Linear generation**: `Matrix.GeneralLinearGroup.diag_sup_elementarySubgroup_eq_top_of_field`,
  `Matrix.GeneralLinearGroup.diag_sup_elementarySubgroup_eq_top_int`, and
  `linearLieEquiv_mem_TAut_of_field`.
* **Generation by linear automorphisms and shears (`n ≥ 1`)** and **rank-`2` linearity**:
  `LieAlgebra.FreeMetabelianLie.TAut_fin_succ_eq_closure`,
  `LieAlgebra.FreeMetabelianLie.TAut_fin_succ_eq_closure_of_field`,
  `LieAlgebra.FreeMetabelianLie.TAut_fin_two_eq_map`,
  `LieAlgebra.FreeMetabelianLie.TAut_fin_two_eq_range_of_field`,
  `FreeLieAlgebra.TAut_fin_two_eq_map`, and `FreeLieAlgebra.TAut_fin_two_eq_range_of_field`.

## References

* Ualbai Umirbaev, *Erroneous proofs of the wildness of some automorphisms of free metabelian
  Lie algebras*, arXiv:2401.07182 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open LieAlgebra
open scoped DirectSum Matrix

noncomputable section

section GenericTame

private lemma mem_lieSpan_fixed {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (s : Set L) (φ : L →ₗ⁅R⁆ L) (hfix : ∀ y ∈ s, φ y = y)
    {f : L} (hf : f ∈ LieSubalgebra.lieSpan R L s) : φ f = f := by
  let K : LieSubalgebra R L :=
    { carrier := {y : L | φ y = y}
      zero_mem' := map_zero φ
      add_mem' := fun {a b} ha hb ↦ by change φ (a + b) = a + b; rw [map_add, ha, hb]
      smul_mem' := fun r {a} ha ↦ by change φ (r • a) = r • a; rw [map_smul, ha]
      lie_mem' := fun {a b} ha hb ↦ by change φ ⁅a, b⁆ = ⁅a, b⁆; rw [LieHom.map_lie, ha, hb] }
  have hle : LieSubalgebra.lieSpan R L s ≤ K := LieSubalgebra.lieSpan_le.2 fun y hy ↦ hfix y hy
  exact hle hf

private lemma dropGen_mem_lieSpan {R X L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (of : X → L) (hgen : LieSubalgebra.lieSpan R L (Set.range of) = ⊤) (i : X)
    (π : L →ₗ⁅R⁆ L) (hπ_same : π (of i) = 0) (hπ_ne : ∀ j ≠ i, π (of j) = of j)
    (y : L) : π y ∈ LieSubalgebra.lieSpan R L (of '' {j | j ≠ i}) := by
  let S := LieSubalgebra.lieSpan R L (of '' {j | j ≠ i})
  let K : LieSubalgebra R L :=
    { carrier := {z : L | π z ∈ S}
      zero_mem' := by simp [S.zero_mem]
      add_mem' := fun {a b} ha hb ↦ by change π (a + b) ∈ S; rw [map_add]; exact S.add_mem ha hb
      smul_mem' := fun r {a} ha ↦ by change π (r • a) ∈ S; rw [map_smul]; exact S.smul_mem r ha
      lie_mem' := fun {a b} ha hb ↦ by
        change π ⁅a, b⁆ ∈ S; rw [LieHom.map_lie]; exact S.lie_mem ha hb }
  have hK : LieSubalgebra.lieSpan R L (Set.range of) ≤ K := by
    rw [LieSubalgebra.lieSpan_le]; rintro _ ⟨j, rfl⟩
    change π (of j) ∈ S
    by_cases hj : j = i
    · subst hj; rw [hπ_same]; exact S.zero_mem
    · rw [hπ_ne j hj]; exact LieSubalgebra.subset_lieSpan ⟨j, hj, rfl⟩
  rw [hgen] at hK; exact hK (LieSubalgebra.mem_top y)

private lemma mem_lieSpan_ne_iff_dropGen {R X L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (of : X → L) (hgen : LieSubalgebra.lieSpan R L (Set.range of) = ⊤)
    (i : X) (π : L →ₗ⁅R⁆ L) (hπ_same : π (of i) = 0) (hπ_ne : ∀ j ≠ i, π (of j) = of j)
    {y : L} : y ∈ LieSubalgebra.lieSpan R L (of '' {j | j ≠ i}) ↔ π y = y :=
  ⟨fun hy ↦ mem_lieSpan_fixed _ π (by rintro _ ⟨j, hj, rfl⟩; exact hπ_ne j hj) hy,
   fun hy ↦ by rw [← hy]; exact dropGen_mem_lieSpan of hgen i π hπ_same hπ_ne y⟩

private lemma elem_comp_eq_id {R X L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [DecidableEq X] (of : X → L) (lift : (X → L) ≃ (L →ₗ⁅R⁆ L))
    (hlift : ∀ (f : X → L) (x : X), lift f (of x) = f x)
    (hext : ∀ F₁ F₂ : L →ₗ⁅R⁆ L, (∀ x, F₁ (of x) = F₂ (of x)) → F₁ = F₂)
    (i : X) (α β : R) (hαβ : α * β = 1)
    {f : L} (hf : f ∈ LieSubalgebra.lieSpan R L (of '' {j | j ≠ i})) :
    ∀ x : L, (lift fun j ↦ if j = i then β • of i + (-(β • f)) else of j)
      (lift (fun j ↦ if j = i then α • of i + f else of j) x) = x := by
  let h₁ := lift fun j ↦ if j = i then α • of i + f else of j
  let h₂ := lift fun j ↦ if j = i then β • of i + (-(β • f)) else of j
  have hfix : h₂ f = f := mem_lieSpan_fixed _ h₂
    (by rintro _ ⟨k, hk, rfl⟩; simp only [Set.mem_ofPred_eq] at hk; simp [h₂, hlift, hk]) hf
  have hcomp : h₂.comp h₁ = LieHom.id := hext _ _ fun j ↦ by
    simp only [LieHom.comp_apply, LieHom.id_apply]
    by_cases hj : j = i
    · subst hj
      rw [hlift, ite_eq_left rfl, map_add, map_smul, hlift, ite_eq_left rfl, hfix]
      simp only [smul_add, smul_neg, smul_smul, hαβ, one_smul]; abel
    · simp [h₁, h₂, hlift, hj]
  exact DFunLike.congr_fun hcomp

private lemma linearEquivAut_compat {R X L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (of : X → L) (lift : (X → L) ≃ (L →ₗ⁅R⁆ L))
    (hlift : ∀ (f : X → L) (x : X), lift f (of x) = f x)
    (e : (X →₀ R) →ₗ[R] (X →₀ R)) (v : X →₀ R) :
    lift (fun i ↦ Finsupp.lsum R (fun j ↦ LinearMap.toSpanSingleton R L (of j))
        (e (Finsupp.single i 1)))
      (Finsupp.lsum R (fun j ↦ LinearMap.toSpanSingleton R L (of j)) v) =
      Finsupp.lsum R (fun j ↦ LinearMap.toSpanSingleton R L (of j)) (e v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | single j r =>
    simp only [Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, map_smul, hlift]
    have hs : Finsupp.single j r = r • Finsupp.single j (1 : R) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    conv_rhs => rw [hs, LinearMap.map_smul, LinearMap.map_smul]

end GenericTame

namespace FreeLieAlgebra

private lemma lieEquiv_ext {R X : Type*} [CommRing R]
    {φ ψ : FreeLieAlgebra R X ≃ₗ⁅R⁆ FreeLieAlgebra R X}
    (h : ∀ x : X, φ (of R x) = ψ (of R x)) : φ = ψ :=
  LieEquiv.ext fun x ↦ DFunLike.congr_fun
    (hom_ext h : (φ : FreeLieAlgebra R X →ₗ⁅R⁆ FreeLieAlgebra R X) =
      (ψ : FreeLieAlgebra R X →ₗ⁅R⁆ FreeLieAlgebra R X)) x

section ElementaryAndTame

/-- An elementary Lie automorphism of `FreeLieAlgebra R X`. -/
def elemLieEquiv {R X : Type*} [CommRing R] [DecidableEq X] (i : X) (α : Rˣ)
    (f : LieSubalgebra.lieSpan R (FreeLieAlgebra R X) (of R '' {j | j ≠ i})) :
    FreeLieAlgebra R X ≃ₗ⁅R⁆ FreeLieAlgebra R X where
  toLieHom := lift R fun j ↦ if j = i then (α : R) • of R i + f else of R j
  invFun := lift R fun j ↦ if j = i then (↑α⁻¹ : R) • of R i + -((↑α⁻¹ : R) • (f :
      FreeLieAlgebra R X)) else of R j
  left_inv x := by
    exact elem_comp_eq_id (of R) (lift R) (lift_of_apply (R := R)) (fun _ _ h ↦ hom_ext h)
      i (α : R) (↑α⁻¹ : R) (Units.mul_inv α) f.property x
  right_inv x := by
    have hf' : -((↑α⁻¹ : R) • (f : FreeLieAlgebra R X)) ∈
        LieSubalgebra.lieSpan R (FreeLieAlgebra R X) (of R '' {j | j ≠ i}) :=
      Submodule.neg_mem _ (Submodule.smul_mem _ _ f.property)
    have hid : (α : R) • (↑α⁻¹ : R) • (f : FreeLieAlgebra R X) = (f : FreeLieAlgebra R X) := by
      rw [smul_smul, Units.mul_inv, one_smul]
    have hfun : (fun j ↦ if j = i then (α : R) • of R i + (f : FreeLieAlgebra R X) else of R j) =
        fun j ↦ if j = i then (α : R) • of R i +
          -((α : R) • -((↑α⁻¹ : R) • (f : FreeLieAlgebra R X))) else of R j := by
      simp [smul_neg, neg_neg, hid]
    change (lift R fun j ↦ if j = i then (α : R) • of R i + (f : FreeLieAlgebra R X) else of R j)
      ((lift R fun j ↦ if j = i then (↑α⁻¹ : R) • of R i +
        -((↑α⁻¹ : R) • (f : FreeLieAlgebra R X)) else of R j) x) = x
    rw [hfun]
    exact elem_comp_eq_id (of R) (lift R) (lift_of_apply (R := R)) (fun _ _ h ↦ hom_ext h)
      i (↑α⁻¹ : R) (α : R) (Units.inv_mul α) hf' x

@[simp] theorem elemLieEquiv_apply_same {R X : Type*} [CommRing R] [DecidableEq X]
    (i : X) (α : Rˣ)
    (f : LieSubalgebra.lieSpan R (FreeLieAlgebra R X) (of R '' {j | j ≠ i})) :
    elemLieEquiv i α f (of R i) = (α : R) • of R i + f := by
  change (lift R _) (of R i) = _; simp

@[simp] theorem elemLieEquiv_apply_ne {R X : Type*} [CommRing R] [DecidableEq X]
    {i j : X} (hji : j ≠ i) (α : Rˣ)
    (f : LieSubalgebra.lieSpan R (FreeLieAlgebra R X) (of R '' {j | j ≠ i})) :
    elemLieEquiv i α f (of R j) = of R j := by
  change (lift R _) (of R j) = _; simp [hji]

theorem elemLieEquiv_inv {R X : Type*} [CommRing R] [DecidableEq X]
    (i : X) (α : Rˣ)
    (f : LieSubalgebra.lieSpan R (FreeLieAlgebra R X) (of R '' {j | j ≠ i})) :
    (elemLieEquiv i α f)⁻¹ =
      elemLieEquiv i α⁻¹ ⟨-((↑α⁻¹ : R) • (f : FreeLieAlgebra R X)),
        Submodule.neg_mem _ (Submodule.smul_mem _ _ f.property)⟩ := by
  rw [inv_eq_iff_mul_eq_one]; apply lieEquiv_ext; intro j
  rw [LieEquiv.aut_mul_apply]
  have hfix : elemLieEquiv i α f (f : FreeLieAlgebra R X) = f := mem_lieSpan_fixed _ _
    (by rintro _ ⟨k, hk, rfl⟩; exact elemLieEquiv_apply_ne hk α f) f.property
  by_cases hj : j = i
  · subst hj; simp [smul_add, smul_smul, hfix]
  · simp [hj]

/-- The tame automorphism subgroup `FreeLieAlgebra.TAut R X`. -/
def TAut (R X : Type*) [CommRing R] [DecidableEq X] :
    Subgroup (FreeLieAlgebra R X ≃ₗ⁅R⁆ FreeLieAlgebra R X) :=
  Subgroup.closure
    {φ | ∃ (i : X) (α : Rˣ)
      (f : LieSubalgebra.lieSpan R (FreeLieAlgebra R X) (of R '' {j | j ≠ i})),
      elemLieEquiv i α f = φ}

theorem TAut_def (R X : Type*) [CommRing R] [DecidableEq X] :
    TAut R X = Subgroup.closure
      {φ | ∃ (i : X) (α : Rˣ)
        (f : LieSubalgebra.lieSpan R (FreeLieAlgebra R X) (of R '' {j | j ≠ i})),
        elemLieEquiv i α f = φ} := rfl

theorem elemLieEquiv_mem_TAut {R X : Type*} [CommRing R] [DecidableEq X] (i : X) (α : Rˣ)
    (f : LieSubalgebra.lieSpan R (FreeLieAlgebra R X) (of R '' {j | j ≠ i})) :
    elemLieEquiv i α f ∈ TAut R X := Subgroup.subset_closure ⟨i, α, f, rfl⟩

/-- Group homomorphism embedding `(X →₀ R) ≃ₗ[R] (X →₀ R)` into `FreeLieAlgebra R X ≃ₗ⁅R⁆ _`. -/
def linearEquivAut (R X : Type*) [CommRing R] :
    ((X →₀ R) ≃ₗ[R] (X →₀ R)) →* (FreeLieAlgebra R X ≃ₗ⁅R⁆ FreeLieAlgebra R X) :=
  let toLie : (X →₀ R) →ₗ[R] FreeLieAlgebra R X :=
    Finsupp.lsum R fun j ↦ LinearMap.toSpanSingleton R (FreeLieAlgebra R X) (of R j)
  let mkHom (e : (X →₀ R) →ₗ[R] (X →₀ R)) := lift R fun i ↦ toLie (e (Finsupp.single i 1))
  { toFun := fun e ↦
      { toLieHom := mkHom e.toLinearMap
        invFun := mkHom e.symm.toLinearMap
        left_inv := fun x ↦ by
          change ((mkHom e.symm.toLinearMap).comp (mkHom e.toLinearMap)) x =
            (LieHom.id : FreeLieAlgebra R X →ₗ⁅R⁆ FreeLieAlgebra R X) x
          refine DFunLike.congr_fun (hom_ext fun i ↦ ?_) x
          simp only [LieHom.comp_apply, LieHom.id_apply, mkHom, lift_of_apply, toLie]
          change lift R (fun j ↦ (Finsupp.lsum R fun k ↦
              LinearMap.toSpanSingleton R (FreeLieAlgebra R X) (of R k))
            (e.symm.toLinearMap (Finsupp.single j 1)))
            ((Finsupp.lsum R fun k ↦
              LinearMap.toSpanSingleton R (FreeLieAlgebra R X) (of R k))
              (e (Finsupp.single i 1))) = of R i
          rw [linearEquivAut_compat (R := R) (L := FreeLieAlgebra R X) (of R) (lift R)
            (lift_of_apply (R := R) (L := FreeLieAlgebra R X)) e.symm.toLinearMap,
            LinearEquiv.coe_toLinearMap, e.symm_apply_apply]
          simp
        right_inv := fun x ↦ by
          change ((mkHom e.toLinearMap).comp (mkHom e.symm.toLinearMap)) x =
            (LieHom.id : FreeLieAlgebra R X →ₗ⁅R⁆ FreeLieAlgebra R X) x
          refine DFunLike.congr_fun (hom_ext fun i ↦ ?_) x
          simp only [LieHom.comp_apply, LieHom.id_apply, mkHom, lift_of_apply, toLie]
          change lift R (fun j ↦ (Finsupp.lsum R fun k ↦
              LinearMap.toSpanSingleton R (FreeLieAlgebra R X) (of R k))
            (e.toLinearMap (Finsupp.single j 1)))
            ((Finsupp.lsum R fun k ↦
              LinearMap.toSpanSingleton R (FreeLieAlgebra R X) (of R k))
              (e.symm (Finsupp.single i 1))) = of R i
          rw [linearEquivAut_compat (R := R) (L := FreeLieAlgebra R X) (of R) (lift R)
            (lift_of_apply (R := R) (L := FreeLieAlgebra R X)) e.toLinearMap,
            LinearEquiv.coe_toLinearMap, e.apply_symm_apply]
          simp }
    map_one' := by
      apply lieEquiv_ext; intro i
      change mkHom (1 : (X →₀ R) ≃ₗ[R] (X →₀ R)).toLinearMap (of R i) = of R i
      simp [mkHom, toLie]
    map_mul' := fun e₁ e₂ ↦ by
      apply lieEquiv_ext; intro i
      change mkHom (e₁ * e₂).toLinearMap (of R i) =
        mkHom e₁.toLinearMap (mkHom e₂.toLinearMap (of R i))
      simp only [mkHom, lift_of_apply, LinearEquiv.coe_toLinearMap, mul_apply_eq_comp]
      exact (linearEquivAut_compat (R := R) (L := FreeLieAlgebra R X) (of R) (lift R)
        (lift_of_apply (R := R) (L := FreeLieAlgebra R X))
        e₁.toLinearMap (e₂ (Finsupp.single i 1))).symm }

/-- Group homomorphism `GL X R →* (FreeLieAlgebra R X ≃ₗ⁅R⁆ FreeLieAlgebra R X)`. -/
def linearLieEquiv (R X : Type*) [CommRing R] [Fintype X] [DecidableEq X] :
    GL X R →* (FreeLieAlgebra R X ≃ₗ⁅R⁆ FreeLieAlgebra R X) :=
  let toFinsuppEquiv : ((X → R) ≃ₗ[R] (X → R)) →* ((X →₀ R) ≃ₗ[R] (X →₀ R)) :=
    let e := Finsupp.linearEquivFunOnFinite R R X
    { toFun := fun α ↦ e.trans (α.trans e.symm)
      map_one' := by ext v i; simp [e]
      map_mul' := fun α β ↦ by ext v i; simp [e] }
  (linearEquivAut R X).comp
    (toFinsuppEquiv.comp
      ((LinearMap.GeneralLinearGroup.generalLinearEquiv R (X → R)).toMonoidHom.comp
        Matrix.GeneralLinearGroup.toLin.toMonoidHom))

@[simp] theorem linearLieEquiv_apply_of {R X : Type*} [CommRing R] [Fintype X] [DecidableEq X]
    (M : GL X R) (i : X) :
    linearLieEquiv R X M (of R i) = ∑ j : X, (M : Matrix X X R) j i • of R j := by
  dsimp only [linearLieEquiv, linearEquivAut, MonoidHom.coe_comp, Function.comp_apply,
    MonoidHom.coe_mk, OneHom.coe_mk]
  change FreeLieAlgebra.lift R _ (of R i) = _
  rw [FreeLieAlgebra.lift_of_apply, Finsupp.lsum_apply]
  simp [Finsupp.sum_fintype, Matrix.mulVec_single]

theorem linearLieEquiv_diagGL_single {R X : Type*} [CommRing R] [Fintype X] [DecidableEq X]
    (i : X) (α : Rˣ) :
    linearLieEquiv R X (Matrix.GeneralLinearGroup.diagonal (Function.update 1 i α)) =
      elemLieEquiv i α 0 := by
  apply lieEquiv_ext; intro j; rw [linearLieEquiv_apply_of]
  by_cases hj : j = i
  · subst hj; simp [Matrix.GeneralLinearGroup.coe_diagonal_apply_apply, Finset.sum_ite_eq']
  · simp [Matrix.GeneralLinearGroup.coe_diagonal_apply_apply, hj, Finset.sum_ite_eq']

theorem linearLieEquiv_transvectionUnit {R X : Type*} [CommRing R] [Fintype X] [DecidableEq X]
    {i j : X} (hij : i ≠ j) (c : R) :
    linearLieEquiv R X (TauCeti.transvectionUnit hij c) =
      elemLieEquiv j 1 ⟨c • of R i, Submodule.smul_mem _ c
        (LieSubalgebra.subset_lieSpan ⟨i, hij, rfl⟩)⟩ := by
  apply lieEquiv_ext; intro k; rw [linearLieEquiv_apply_of]
  by_cases hk : k = j
  · subst hk
    simp only [TauCeti.coe_transvectionUnit_eq_one_add_single, Matrix.add_apply,
      Matrix.one_apply, Matrix.single_apply, add_smul, Finset.sum_add_distrib, ite_smul, one_smul,
      zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, elemLieEquiv_apply_same,
      Units.val_one]
    have hsum : (∑ x : X, (if i = x ∧ True then c • of R x else 0)) = c • of R i := by
      simp [Finset.sum_ite_eq]
    rw [hsum]
  · simp [TauCeti.coe_transvectionUnit_eq_one_add_single, Matrix.add_apply, Matrix.one_apply,
      hk, Ne.symm hk]

theorem linearLieEquiv_mem_TAut_of_mem_sup {R X : Type*} [CommRing R] [Fintype X] [DecidableEq X]
    {M : GL X R}
    (hM : M ∈ (Matrix.GeneralLinearGroup.diagonal (n := X) (R := R)).range ⊔
      TauCeti.elementarySubgroup X R) :
    linearLieEquiv R X M ∈ TAut R X := by
  have hle : (Matrix.GeneralLinearGroup.diagonal (n := X) (R := R)).range ⊔
      TauCeti.elementarySubgroup X R ≤
      (TAut R X).comap (linearLieEquiv R X) := by
    refine sup_le ?_ (TauCeti.elementarySubgroup_le_iff.2 fun i j hij c ↦ ?_)
    · rintro _ ⟨t, rfl⟩
      rw [Subgroup.mem_comap]
      let l : List X := Finset.univ.toList
      have hl_nodup : l.Nodup := Finset.nodup_toList _
      have ht : t = (l.map fun i ↦ Function.update (1 : X → Rˣ) i (t i)).prod := by
        have hsum : (l.map fun i ↦ Function.update (1 : X → Rˣ) i (t i)).prod =
            ∏ i ∈ l.toFinset, Function.update (1 : X → Rˣ) i (t i) :=
          (List.prod_toFinset _ hl_nodup).symm
        have hfin : l.toFinset = Finset.univ := by ext x; simp [l]
        rw [hsum, hfin]; ext k; simp only [Finset.prod_apply]
        rw [Finset.prod_eq_single k (fun b _ hbk ↦ Function.update_of_ne (Ne.symm hbk) _ _)
          (fun hk ↦ absurd (Finset.mem_univ k) hk)]
        simp
      rw [ht, map_list_prod, map_list_prod, List.map_map, List.map_map]
      refine Subgroup.list_prod_mem _ ?_
      rintro φ hφ
      simp only [List.mem_map, Function.comp_apply] at hφ
      obtain ⟨a, _, rfl⟩ := hφ
      rw [linearLieEquiv_diagGL_single]; exact elemLieEquiv_mem_TAut _ _ _
    · rw [Subgroup.mem_comap, linearLieEquiv_transvectionUnit]; exact elemLieEquiv_mem_TAut _ _ _
  exact hle hM

/-- Elementary shear automorphism at coordinate `0 : Fin n` (`n ≥ 1`). -/
def shearAut {R : Type*} [CommRing R] {n : ℕ} [NeZero n]
    (f : ↥((LieAlgebra.derivedSeries R (FreeLieAlgebra R (Fin n)) 1 :
        LieSubalgebra R (FreeLieAlgebra R (Fin n))) ⊓
      LieSubalgebra.lieSpan R (FreeLieAlgebra R (Fin n)) (of R '' {j : Fin n | j ≠ 0}))) :
    FreeLieAlgebra R (Fin n) ≃ₗ⁅R⁆ FreeLieAlgebra R (Fin n) :=
  elemLieEquiv (0 : Fin n) 1 ⟨(f : FreeLieAlgebra R (Fin n)), f.property.2⟩

@[simp] theorem shearAut_apply_zero {R : Type*} [CommRing R] {n : ℕ} [NeZero n]
    (f : ↥((LieAlgebra.derivedSeries R (FreeLieAlgebra R (Fin n)) 1 :
        LieSubalgebra R (FreeLieAlgebra R (Fin n))) ⊓
      LieSubalgebra.lieSpan R (FreeLieAlgebra R (Fin n)) (of R '' {j : Fin n | j ≠ 0}))) :
    shearAut f (of R 0) = of R 0 + (f : FreeLieAlgebra R (Fin n)) := by
  rw [shearAut, elemLieEquiv_apply_same, Units.val_one, one_smul]

@[simp] theorem shearAut_apply_ne {R : Type*} [CommRing R] {n : ℕ} [NeZero n]
    {j : Fin n} (hj : j ≠ 0)
    (f : ↥((LieAlgebra.derivedSeries R (FreeLieAlgebra R (Fin n)) 1 :
        LieSubalgebra R (FreeLieAlgebra R (Fin n))) ⊓
      LieSubalgebra.lieSpan R (FreeLieAlgebra R (Fin n)) (of R '' {j : Fin n | j ≠ 0}))) :
    shearAut f (of R j) = of R j := elemLieEquiv_apply_ne hj _ _

theorem shearAut_mem_TAut {R : Type*} [CommRing R] {n : ℕ} [NeZero n]
    (f : ↥((LieAlgebra.derivedSeries R (FreeLieAlgebra R (Fin n)) 1 :
        LieSubalgebra R (FreeLieAlgebra R (Fin n))) ⊓
      LieSubalgebra.lieSpan R (FreeLieAlgebra R (Fin n)) (of R '' {j : Fin n | j ≠ 0}))) :
    shearAut f ∈ TAut R (Fin n) := elemLieEquiv_mem_TAut _ _ _

end ElementaryAndTame

end FreeLieAlgebra

section TameDescent

variable (R X : Type*) [CommRing R]

/-- Descent of a Lie endomorphism of `FreeLieAlgebra R X` to `FreeMetabelianLie R X`. -/
def FreeLieAlgebra.toMetabelianHom (φ : FreeLieAlgebra R X →ₗ⁅R⁆ FreeLieAlgebra R X) :
    FreeMetabelianLie R X →ₗ⁅R⁆ FreeMetabelianLie R X :=
  (LieAlgebra.derivedSeries R (FreeLieAlgebra R X) 2).liftQ
    ((FreeMetabelianLie.mk R X).comp φ) <| fun x hx ↦ by
      rw [LieHom.mem_ker, LieHom.comp_apply, FreeMetabelianLie.mk_eq_zero_iff]
      exact LieIdeal.derivedSeries_map_le 2 (LieIdeal.mem_map hx)

variable {R X}

@[simp] theorem FreeLieAlgebra.toMetabelianHom_mk
    (φ : FreeLieAlgebra R X →ₗ⁅R⁆ FreeLieAlgebra R X) (x : FreeLieAlgebra R X) :
    FreeLieAlgebra.toMetabelianHom R X φ (FreeMetabelianLie.mk R X x) =
      FreeMetabelianLie.mk R X (φ x) := by
  change ((LieAlgebra.derivedSeries R (FreeLieAlgebra R X) 2).liftQ _ _)
    (LieSubmodule.Quotient.mk x) = _
  rw [LieIdeal.liftQ_apply]; rfl

variable (R X)

/-- Group homomorphism descending `FreeLieAlgebra R X ≃ₗ⁅R⁆ _` to `FreeMetabelianLie`
automorphisms. -/
def FreeLieAlgebra.toMetabelianAut :
    (FreeLieAlgebra R X ≃ₗ⁅R⁆ FreeLieAlgebra R X) →*
      (FreeMetabelianLie R X ≃ₗ⁅R⁆ FreeMetabelianLie R X) where
  toFun φ :=
    { toLieHom := FreeLieAlgebra.toMetabelianHom R X φ.toLieHom
      invFun := FreeLieAlgebra.toMetabelianHom R X φ.symm.toLieHom
      left_inv := fun y ↦ by
        obtain ⟨x, rfl⟩ := FreeMetabelianLie.mk_surjective R X y
        change FreeLieAlgebra.toMetabelianHom R X φ.symm.toLieHom
          (FreeLieAlgebra.toMetabelianHom R X φ.toLieHom (FreeMetabelianLie.mk R X x)) = _
        rw [FreeLieAlgebra.toMetabelianHom_mk, FreeLieAlgebra.toMetabelianHom_mk]; simp
      right_inv := fun y ↦ by
        obtain ⟨x, rfl⟩ := FreeMetabelianLie.mk_surjective R X y
        change FreeLieAlgebra.toMetabelianHom R X φ.toLieHom
          (FreeLieAlgebra.toMetabelianHom R X φ.symm.toLieHom (FreeMetabelianLie.mk R X x)) = _
        rw [FreeLieAlgebra.toMetabelianHom_mk, FreeLieAlgebra.toMetabelianHom_mk]; simp }
  map_one' := by
    ext y; obtain ⟨x, rfl⟩ := FreeMetabelianLie.mk_surjective R X y
    change FreeLieAlgebra.toMetabelianHom R X (LieHom.id : _ →ₗ⁅R⁆ _)
      (FreeMetabelianLie.mk R X x) = _
    rw [FreeLieAlgebra.toMetabelianHom_mk]; rfl
  map_mul' φ ψ := by
    ext y; obtain ⟨x, rfl⟩ := FreeMetabelianLie.mk_surjective R X y
    change FreeLieAlgebra.toMetabelianHom R X (φ * ψ).toLieHom
      (FreeMetabelianLie.mk R X x) = FreeLieAlgebra.toMetabelianHom R X φ.toLieHom
        (FreeLieAlgebra.toMetabelianHom R X ψ.toLieHom (FreeMetabelianLie.mk R X x))
    rw [FreeLieAlgebra.toMetabelianHom_mk, FreeLieAlgebra.toMetabelianHom_mk,
      FreeLieAlgebra.toMetabelianHom_mk]; rfl

variable {R X}

@[simp] theorem FreeLieAlgebra.toMetabelianAut_mk
    (φ : FreeLieAlgebra R X ≃ₗ⁅R⁆ FreeLieAlgebra R X) (x : FreeLieAlgebra R X) :
    FreeLieAlgebra.toMetabelianAut R X φ (FreeMetabelianLie.mk R X x) =
      FreeMetabelianLie.mk R X (φ x) := FreeLieAlgebra.toMetabelianHom_mk _ x

@[simp] theorem FreeLieAlgebra.toMetabelianAut_of
    (φ : FreeLieAlgebra R X ≃ₗ⁅R⁆ FreeLieAlgebra R X) (x : X) :
    FreeLieAlgebra.toMetabelianAut R X φ (FreeMetabelianLie.of R x) =
      FreeMetabelianLie.mk R X (φ (FreeLieAlgebra.of R x)) :=
  FreeLieAlgebra.toMetabelianAut_mk φ (FreeLieAlgebra.of R x)

end TameDescent

namespace LieAlgebra.FreeMetabelianLie

private lemma lieEquiv_ext {R X : Type*} [CommRing R]
    {φ ψ : FreeMetabelianLie R X ≃ₗ⁅R⁆ FreeMetabelianLie R X}
    (h : ∀ x : X, φ (of R x) = ψ (of R x)) : φ = ψ :=
  LieEquiv.ext fun x ↦ DFunLike.congr_fun
    (hom_ext h : (φ : FreeMetabelianLie R X →ₗ⁅R⁆ FreeMetabelianLie R X) =
      (ψ : FreeMetabelianLie R X →ₗ⁅R⁆ FreeMetabelianLie R X)) x

section ElementaryAndTame

/-- An elementary Lie automorphism of `FreeMetabelianLie R X`. -/
def elemLieEquiv {R X : Type*} [CommRing R] [DecidableEq X] (i : X) (α : Rˣ)
    (f : LieSubalgebra.lieSpan R (FreeMetabelianLie R X) (of R '' {j | j ≠ i})) :
    FreeMetabelianLie R X ≃ₗ⁅R⁆ FreeMetabelianLie R X where
  toLieHom := lift R fun j ↦ if j = i then (α : R) • of R i + f else of R j
  invFun := lift R fun j ↦ if j = i then (↑α⁻¹ : R) • of R i + -((↑α⁻¹ : R) • (f :
      FreeMetabelianLie R X)) else of R j
  left_inv x := by
    exact elem_comp_eq_id (of R) (lift R) (lift_of_apply (R := R)) (fun _ _ h ↦ hom_ext h)
      i (α : R) (↑α⁻¹ : R) (Units.mul_inv α) f.property x
  right_inv x := by
    have hf' : -((↑α⁻¹ : R) • (f : FreeMetabelianLie R X)) ∈
        LieSubalgebra.lieSpan R (FreeMetabelianLie R X) (of R '' {j | j ≠ i}) :=
      Submodule.neg_mem _ (Submodule.smul_mem _ _ f.property)
    have hid : (α : R) • (↑α⁻¹ : R) • (f : FreeMetabelianLie R X) =
        (f : FreeMetabelianLie R X) := by
      rw [smul_smul, Units.mul_inv, one_smul]
    have hfun : (fun j ↦ if j = i then (α : R) • of R i + (f : FreeMetabelianLie R X)
        else of R j) =
        fun j ↦ if j = i then (α : R) • of R i +
          -((α : R) • -((↑α⁻¹ : R) • (f : FreeMetabelianLie R X))) else of R j := by
      simp [smul_neg, neg_neg, hid]
    change (lift R fun j ↦ if j = i then (α : R) • of R i + (f : FreeMetabelianLie R X)
        else of R j)
      ((lift R fun j ↦ if j = i then (↑α⁻¹ : R) • of R i +
        -((↑α⁻¹ : R) • (f : FreeMetabelianLie R X)) else of R j) x) = x
    rw [hfun]
    exact elem_comp_eq_id (of R) (lift R) (lift_of_apply (R := R)) (fun _ _ h ↦ hom_ext h)
      i (↑α⁻¹ : R) (α : R) (Units.inv_mul α) hf' x

@[simp] theorem elemLieEquiv_apply_same {R X : Type*} [CommRing R] [DecidableEq X]
    (i : X) (α : Rˣ)
    (f : LieSubalgebra.lieSpan R (FreeMetabelianLie R X) (of R '' {j | j ≠ i})) :
    elemLieEquiv i α f (of R i) = (α : R) • of R i + f := by
  change (lift R _) (of R i) = _; simp

@[simp] theorem elemLieEquiv_apply_ne {R X : Type*} [CommRing R] [DecidableEq X]
    {i j : X} (hji : j ≠ i) (α : Rˣ)
    (f : LieSubalgebra.lieSpan R (FreeMetabelianLie R X) (of R '' {j | j ≠ i})) :
    elemLieEquiv i α f (of R j) = of R j := by
  change (lift R _) (of R j) = _; simp [hji]

theorem elemLieEquiv_inv {R X : Type*} [CommRing R] [DecidableEq X]
    (i : X) (α : Rˣ)
    (f : LieSubalgebra.lieSpan R (FreeMetabelianLie R X) (of R '' {j | j ≠ i})) :
    (elemLieEquiv i α f)⁻¹ =
      elemLieEquiv i α⁻¹ ⟨-((↑α⁻¹ : R) • (f : FreeMetabelianLie R X)),
        Submodule.neg_mem _ (Submodule.smul_mem _ _ f.property)⟩ := by
  rw [inv_eq_iff_mul_eq_one]; apply lieEquiv_ext; intro j
  rw [LieEquiv.aut_mul_apply]
  have hfix : elemLieEquiv i α f (f : FreeMetabelianLie R X) = f := mem_lieSpan_fixed _ _
    (by rintro _ ⟨k, hk, rfl⟩; exact elemLieEquiv_apply_ne hk α f) f.property
  by_cases hj : j = i
  · subst hj; simp [smul_add, smul_smul, hfix]
  · simp [hj]

/-- The tame automorphism subgroup `LieAlgebra.FreeMetabelianLie.TAut R X`. -/
def TAut (R X : Type*) [CommRing R] [DecidableEq X] :
    Subgroup (FreeMetabelianLie R X ≃ₗ⁅R⁆ FreeMetabelianLie R X) :=
  Subgroup.closure
    {φ | ∃ (i : X) (α : Rˣ)
      (f : LieSubalgebra.lieSpan R (FreeMetabelianLie R X) (of R '' {j | j ≠ i})),
      elemLieEquiv i α f = φ}

theorem TAut_def (R X : Type*) [CommRing R] [DecidableEq X] :
    TAut R X = Subgroup.closure
      {φ | ∃ (i : X) (α : Rˣ)
        (f : LieSubalgebra.lieSpan R (FreeMetabelianLie R X) (of R '' {j | j ≠ i})),
        elemLieEquiv i α f = φ} := rfl

theorem elemLieEquiv_mem_TAut {R X : Type*} [CommRing R] [DecidableEq X] (i : X) (α : Rˣ)
    (f : LieSubalgebra.lieSpan R (FreeMetabelianLie R X) (of R '' {j | j ≠ i})) :
    elemLieEquiv i α f ∈ TAut R X := Subgroup.subset_closure ⟨i, α, f, rfl⟩

/-- Group homomorphism embedding `(X →₀ R) ≃ₗ[R] (X →₀ R)` into `FreeMetabelianLie R X`. -/
def linearEquivAut (R X : Type*) [CommRing R] :
    ((X →₀ R) ≃ₗ[R] (X →₀ R)) →* (FreeMetabelianLie R X ≃ₗ⁅R⁆ FreeMetabelianLie R X) :=
  (FreeLieAlgebra.toMetabelianAut R X).comp (FreeLieAlgebra.linearEquivAut R X)

/-- Group homomorphism `GL X R →* (FreeMetabelianLie R X ≃ₗ⁅R⁆ FreeMetabelianLie R X)`. -/
def linearLieEquiv (R X : Type*) [CommRing R] [Fintype X] [DecidableEq X] :
    GL X R →* (FreeMetabelianLie R X ≃ₗ⁅R⁆ FreeMetabelianLie R X) :=
  (FreeLieAlgebra.toMetabelianAut R X).comp (FreeLieAlgebra.linearLieEquiv R X)

@[simp] theorem linearLieEquiv_apply_of {R X : Type*} [CommRing R] [Fintype X] [DecidableEq X]
    (M : GL X R) (i : X) :
    linearLieEquiv R X M (of R i) = ∑ j : X, (M : Matrix X X R) j i • of R j := by
  simp only [linearLieEquiv, MonoidHom.comp_apply, FreeLieAlgebra.toMetabelianAut_of,
    FreeLieAlgebra.linearLieEquiv_apply_of, map_sum, map_smul, mk_of]

@[simp] theorem abelianizationGLHom_linearLieEquiv {R X : Type*} [CommRing R] [Fintype X]
    [DecidableEq X] (M : GL X R) :
    abelianizationGLHom R X (linearLieEquiv R X M) = M := by
  ext i j
  rw [abelianizationGLHom_apply_col, linearLieEquiv_apply_of, map_sum]
  simp [Finsupp.single_apply]

end ElementaryAndTame

end LieAlgebra.FreeMetabelianLie

namespace FreeLieAlgebra

@[simp] theorem toMetabelianAut_elemLieEquiv {R X : Type*} [CommRing R]
    [DecidableEq X] (i : X) (α : Rˣ)
    (f : LieSubalgebra.lieSpan R (FreeLieAlgebra R X) (of R '' {j | j ≠ i})) :
    toMetabelianAut R X (elemLieEquiv i α f) =
      FreeMetabelianLie.elemLieEquiv i α ⟨FreeMetabelianLie.mk R X f, by
        have himg : FreeMetabelianLie.mk R X '' (of R '' {j | j ≠ i}) =
            FreeMetabelianLie.of R '' {j | j ≠ i} := by
          ext y; simp [FreeMetabelianLie.mk_of]
        rw [← himg, ← LieSubalgebra.map_lieSpan (FreeMetabelianLie.mk R X)]
        exact ⟨f, f.property, rfl⟩⟩ := by
  apply LieEquiv.ext fun x ↦ DFunLike.congr_fun
    (FreeMetabelianLie.hom_ext fun j ↦ ?_) x
  by_cases hj : j = i
  · subst hj; simp [FreeMetabelianLie.mk_of]
  · simp [hj]

@[simp] theorem toMetabelianAut_linearLieEquiv {R X : Type*} [CommRing R]
    [Fintype X] [DecidableEq X] (M : GL X R) :
    toMetabelianAut R X (linearLieEquiv R X M) =
      FreeMetabelianLie.linearLieEquiv R X M := rfl

end FreeLieAlgebra

namespace LieAlgebra.FreeMetabelianLie

section ElementaryAndTame

/-- **Tame lift**: `FreeMetabelianLie.TAut R X` is the image of `FreeLieAlgebra.TAut R X`. -/
theorem TAut_eq_map_toMetabelianAut {R X : Type*} [CommRing R] [DecidableEq X] :
    TAut R X = (FreeLieAlgebra.TAut R X).map (FreeLieAlgebra.toMetabelianAut R X) := by
  rw [TAut_def, FreeLieAlgebra.TAut_def, MonoidHom.map_closure]
  congr 1; ext φ_bar; constructor
  · rintro ⟨i, α, f, rfl⟩
    have hmap : (LieSubalgebra.lieSpan R (FreeLieAlgebra R X)
        (FreeLieAlgebra.of R '' {j | j ≠ i})).map (mk R X) =
        LieSubalgebra.lieSpan R (FreeMetabelianLie R X) (of R '' {j | j ≠ i}) := by
      rw [LieSubalgebra.map_lieSpan]; congr 1; ext y; simp [mk_of]
    have hf : (f : FreeMetabelianLie R X) ∈ (LieSubalgebra.lieSpan R (FreeLieAlgebra R X)
        (FreeLieAlgebra.of R '' {j | j ≠ i})).map (mk R X) := by
      rw [hmap]; exact f.property
    obtain ⟨f₀, hf₀, hmk⟩ := (LieSubalgebra.mem_map _ _ _).1 hf
    refine ⟨FreeLieAlgebra.elemLieEquiv i α ⟨f₀, hf₀⟩, ⟨i, α, ⟨f₀, hf₀⟩, rfl⟩, ?_⟩
    rw [FreeLieAlgebra.toMetabelianAut_elemLieEquiv]
    apply lieEquiv_ext; intro j
    by_cases hj : j = i <;> simp [hj, hmk]
  · rintro ⟨_, ⟨i, α, f, rfl⟩, rfl⟩
    exact ⟨i, α, _, (FreeLieAlgebra.toMetabelianAut_elemLieEquiv i α f).symm⟩

theorem exists_tame_lift {R X : Type*} [CommRing R] [DecidableEq X]
    {φ_bar : FreeMetabelianLie R X ≃ₗ⁅R⁆ FreeMetabelianLie R X} (hφ : φ_bar ∈ TAut R X) :
    ∃ φ ∈ FreeLieAlgebra.TAut R X, FreeLieAlgebra.toMetabelianAut R X φ = φ_bar := by
  rw [TAut_eq_map_toMetabelianAut] at hφ; exact hφ

theorem linearLieEquiv_diagGL_single {R X : Type*} [CommRing R] [Fintype X] [DecidableEq X]
    (i : X) (α : Rˣ) :
    linearLieEquiv R X (Matrix.GeneralLinearGroup.diagonal (Function.update 1 i α)) =
      elemLieEquiv i α 0 := by
  change FreeLieAlgebra.toMetabelianAut R X _ = _
  rw [FreeLieAlgebra.linearLieEquiv_diagGL_single, FreeLieAlgebra.toMetabelianAut_elemLieEquiv]
  apply lieEquiv_ext; intro j; by_cases hj : j = i <;> simp [hj]

theorem linearLieEquiv_transvectionUnit {R X : Type*} [CommRing R] [Fintype X] [DecidableEq X]
    {i j : X} (hij : i ≠ j) (c : R) :
    linearLieEquiv R X (TauCeti.transvectionUnit hij c) =
      elemLieEquiv j 1 ⟨c • of R i, Submodule.smul_mem _ c
        (LieSubalgebra.subset_lieSpan ⟨i, hij, rfl⟩)⟩ := by
  change FreeLieAlgebra.toMetabelianAut R X _ = _
  rw [FreeLieAlgebra.linearLieEquiv_transvectionUnit, FreeLieAlgebra.toMetabelianAut_elemLieEquiv]
  apply lieEquiv_ext; intro k; by_cases hk : k = j <;> simp [hk]

theorem linearLieEquiv_mem_TAut_of_mem_sup {R X : Type*} [CommRing R] [Fintype X] [DecidableEq X]
    {M : GL X R}
    (hM : M ∈ (Matrix.GeneralLinearGroup.diagonal (n := X) (R := R)).range ⊔
      TauCeti.elementarySubgroup X R) :
    linearLieEquiv R X M ∈ TAut R X := by
  rw [TAut_eq_map_toMetabelianAut]
  exact Subgroup.mem_map_of_mem _ (FreeLieAlgebra.linearLieEquiv_mem_TAut_of_mem_sup hM)

/-- Elementary shear automorphism at coordinate `0 : Fin n` (`n ≥ 1`). -/
def shearAut {R : Type*} [CommRing R] {n : ℕ} [NeZero n]
    (f : ↥((LieAlgebra.derivedSeries R (FreeMetabelianLie R (Fin n)) 1 :
        LieSubalgebra R (FreeMetabelianLie R (Fin n))) ⊓
      LieSubalgebra.lieSpan R (FreeMetabelianLie R (Fin n)) (of R '' {j : Fin n | j ≠ 0}))) :
    FreeMetabelianLie R (Fin n) ≃ₗ⁅R⁆ FreeMetabelianLie R (Fin n) :=
  elemLieEquiv (0 : Fin n) 1 ⟨(f : FreeMetabelianLie R (Fin n)), f.property.2⟩

@[simp] theorem shearAut_apply_zero {R : Type*} [CommRing R] {n : ℕ} [NeZero n]
    (f : ↥((LieAlgebra.derivedSeries R (FreeMetabelianLie R (Fin n)) 1 :
        LieSubalgebra R (FreeMetabelianLie R (Fin n))) ⊓
      LieSubalgebra.lieSpan R (FreeMetabelianLie R (Fin n)) (of R '' {j : Fin n | j ≠ 0}))) :
    shearAut f (of R 0) = of R 0 + (f : FreeMetabelianLie R (Fin n)) := by
  rw [shearAut, elemLieEquiv_apply_same, Units.val_one, one_smul]

@[simp] theorem shearAut_apply_ne {R : Type*} [CommRing R] {n : ℕ} [NeZero n]
    {j : Fin n} (hj : j ≠ 0)
    (f : ↥((LieAlgebra.derivedSeries R (FreeMetabelianLie R (Fin n)) 1 :
        LieSubalgebra R (FreeMetabelianLie R (Fin n))) ⊓
      LieSubalgebra.lieSpan R (FreeMetabelianLie R (Fin n)) (of R '' {j : Fin n | j ≠ 0}))) :
    shearAut f (of R j) = of R j := elemLieEquiv_apply_ne hj _ _

theorem shearAut_mem_TAut {R : Type*} [CommRing R] {n : ℕ} [NeZero n]
    (f : ↥((LieAlgebra.derivedSeries R (FreeMetabelianLie R (Fin n)) 1 :
        LieSubalgebra R (FreeMetabelianLie R (Fin n))) ⊓
      LieSubalgebra.lieSpan R (FreeMetabelianLie R (Fin n)) (of R '' {j : Fin n | j ≠ 0}))) :
    shearAut f ∈ TAut R (Fin n) := elemLieEquiv_mem_TAut _ _ _

end ElementaryAndTame

end LieAlgebra.FreeMetabelianLie

section GLGeneration

theorem Matrix.GeneralLinearGroup.diagGL_range_eq_diagonalTorus (R : Type*) [Semiring R] (n : ℕ) :
    (Matrix.GeneralLinearGroup.diagonal (n := Fin n) (R := R)).range =
      TauCeti.diagonalTorus R n := by
  ext g; exact TauCeti.mem_diagonalTorus_iff_exists_diagGL.symm

variable {R X : Type*} [CommRing R] [Fintype X] [DecidableEq X]

private lemma diag_sup_elementarySubgroup_eq_top_of_sl
    (htop : Subgroup.closure (Set.range (Matrix.TransvectionStruct.toSpecialLinearGroup :
      Matrix.TransvectionStruct X R → Matrix.SpecialLinearGroup X R)) = ⊤) :
    (Matrix.GeneralLinearGroup.diagonal (n := X) (R := R)).range ⊔
      TauCeti.elementarySubgroup X R = ⊤ := by
  refine eq_top_iff.2 fun M _ ↦ ?_
  obtain ⟨u, hu⟩ := TauCeti.exists_det_mul_diagGL_eq_one M
  let S : Matrix.SpecialLinearGroup X R :=
    ⟨(M * Matrix.GeneralLinearGroup.diagonal u : GL X R), by
      rw [← Matrix.GeneralLinearGroup.val_det_apply, hu, Units.val_one]⟩
  have hS : S ∈ Subgroup.closure (Set.range (Matrix.TransvectionStruct.toSpecialLinearGroup :
      Matrix.TransvectionStruct X R → Matrix.SpecialLinearGroup X R)) := by rw [htop]; trivial
  have hle : (Subgroup.closure (Set.range (Matrix.TransvectionStruct.toSpecialLinearGroup :
      Matrix.TransvectionStruct X R → Matrix.SpecialLinearGroup X R))).map
      Matrix.SpecialLinearGroup.toGL ≤ TauCeti.elementarySubgroup X R := by
    rw [Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
    rintro _ ⟨⟨i, j, hij, c⟩, rfl⟩
    simp only [SetLike.mem_coe, Subgroup.mem_comap,
      Matrix.TransvectionStruct.toSpecialLinearGroup_mk,
      TauCeti.toGL_transvection_eq_transvectionUnit]
    exact TauCeti.transvectionUnit_mem_elementarySubgroup hij c
  have hM : (M * Matrix.GeneralLinearGroup.diagonal u) ∈ TauCeti.elementarySubgroup X R :=
    hle ⟨S, hS, Units.ext rfl⟩
  simpa [mul_assoc] using mul_mem (Subgroup.mem_sup_right hM)
    (Subgroup.mem_sup_left (inv_mem ⟨u, rfl⟩) :
      (Matrix.GeneralLinearGroup.diagonal u)⁻¹ ∈
        (Matrix.GeneralLinearGroup.diagonal (n := X) (R := R)).range ⊔ _)

theorem Matrix.GeneralLinearGroup.diag_sup_elementarySubgroup_eq_top_of_field
    (K : Type*) [Field K] :
    (Matrix.GeneralLinearGroup.diagonal (n := X) (R := K)).range ⊔
      TauCeti.elementarySubgroup X K = ⊤ :=
  diag_sup_elementarySubgroup_eq_top_of_sl
    Matrix.SpecialLinearGroup.closure_range_toSpecialLinearGroup_eq_top_of_field

theorem Matrix.GeneralLinearGroup.diag_sup_elementarySubgroup_eq_top_int :
    (Matrix.GeneralLinearGroup.diagonal (n := X) (R := ℤ)).range ⊔
      TauCeti.elementarySubgroup X ℤ = ⊤ :=
  diag_sup_elementarySubgroup_eq_top_of_sl
    Matrix.SpecialLinearGroup.closure_range_toSpecialLinearGroup_eq_top

theorem FreeLieAlgebra.linearLieEquiv_mem_TAut_of_field (K : Type*) [Field K] (M : GL X K) :
    FreeLieAlgebra.linearLieEquiv K X M ∈ FreeLieAlgebra.TAut K X :=
  FreeLieAlgebra.linearLieEquiv_mem_TAut_of_mem_sup
    (by rw [Matrix.GeneralLinearGroup.diag_sup_elementarySubgroup_eq_top_of_field]; trivial)

theorem LieAlgebra.FreeMetabelianLie.linearLieEquiv_mem_TAut_of_field (K : Type*) [Field K]
    (M : GL X K) :
    FreeMetabelianLie.linearLieEquiv K X M ∈ FreeMetabelianLie.TAut K X :=
  FreeMetabelianLie.linearLieEquiv_mem_TAut_of_mem_sup
    (by rw [Matrix.GeneralLinearGroup.diag_sup_elementarySubgroup_eq_top_of_field]; trivial)

end GLGeneration

section TAutGenerationAndRankTwo

variable {R : Type*} [CommRing R]

private def swapGL {n : ℕ} (a b : Fin n) (hab : a ≠ b) : GL (Fin n) R :=
  Matrix.GeneralLinearGroup.diagonal (Function.update 1 a (-1)) *
    TauCeti.transvectionUnit hab.symm 1 *
    TauCeti.transvectionUnit hab (-1) * TauCeti.transvectionUnit hab.symm 1

private lemma swapGL_mem_sup {n : ℕ} (a b : Fin n) (hab : a ≠ b) :
    swapGL (R := R) a b hab ∈
      TauCeti.diagonalTorus R n ⊔ TauCeti.elementarySubgroup (Fin n) R :=
  mul_mem (mul_mem (mul_mem (Subgroup.mem_sup_left ((TauCeti.mem_diagonalTorus_iff_exists_diagGL).2
    ⟨_, rfl⟩))
    (Subgroup.mem_sup_right (TauCeti.transvectionUnit_mem_elementarySubgroup _ _)))
    (Subgroup.mem_sup_right (TauCeti.transvectionUnit_mem_elementarySubgroup _ _)))
    (Subgroup.mem_sup_right (TauCeti.transvectionUnit_mem_elementarySubgroup _ _))

private lemma swapGL_mulVec_single {n : ℕ} (a b k : Fin n) (hab : a ≠ b) :
    ((swapGL (R := R) a b hab : Matrix (Fin n) (Fin n) R) *ᵥ Pi.single k 1) =
      Pi.single (Equiv.swap a b k) 1 := by
  ext i; simp only [swapGL, Units.val_mul, ← Matrix.mulVec_mulVec]
  have h1 : ∀ c (u v : Fin n) (huv : u ≠ v) (w : Fin n → R),
      (TauCeti.transvectionUnit huv c : Matrix (Fin n) (Fin n) R) *ᵥ w =
        fun x ↦ if x = u then w u + c * w v else w x := by
    intro c u v huv w; ext x
    rw [TauCeti.coe_transvectionUnit_eq_one_add_single, Matrix.add_mulVec, Matrix.one_mulVec,
      Pi.add_apply]
    have hsum : (Matrix.single u v c *ᵥ w) x = if x = u then c * w v else 0 := by
      simp only [Matrix.mulVec, dotProduct, Matrix.single_apply]
      by_cases hx : x = u
      · subst hx; simp
      · simp [hx, Ne.symm hx]
    rw [hsum]; split_ifs with h <;> simp [h]
  have hd : ∀ w : Fin n → R,
      (Matrix.GeneralLinearGroup.diagonal (Function.update (1 : Fin n → Rˣ) a (-1)) :
        Matrix (Fin n) (Fin n) R) *ᵥ w = fun x ↦ if x = a then -w a else w x := by
    intro w; ext x; simp only [Matrix.GeneralLinearGroup.coe_diagonal_apply, Matrix.mulVec_diagonal]
    split_ifs with h <;> simp [h]
  rw [h1, h1, h1, hd]
  by_cases hka : k = a
  · subst hka; simp only [Equiv.swap_apply_left, Pi.single_apply, hab, hab.symm, ↓reduceIte]
    split_ifs <;> simp_all
  · by_cases hkb : k = b
    · subst hkb; simp only [Equiv.swap_apply_right, Pi.single_apply, hab, hab.symm, ↓reduceIte]
      split_ifs <;> simp_all
    · simp only [Equiv.swap_apply_of_ne_of_ne hka hkb, Pi.single_apply]
      split_ifs <;> simp_all

private lemma swapGL_sq {n : ℕ} (a b : Fin n) (hab : a ≠ b) :
    swapGL (R := R) a b hab * swapGL (R := R) a b hab = 1 := by
  apply Units.ext; ext i j
  have hcol : ∀ k : Fin n, (((swapGL (R := R) a b hab * swapGL (R := R) a b hab : GL (Fin n) R) :
      Matrix (Fin n) (Fin n) R) *ᵥ Pi.single k 1) = Pi.single k 1 := fun k ↦ by
    rw [Units.val_mul, ← Matrix.mulVec_mulVec, swapGL_mulVec_single, swapGL_mulVec_single,
      Equiv.swap_apply_self]
  have := congrFun (hcol j) i
  simpa [Matrix.mulVec_single, Pi.single_apply, Matrix.one_apply] using this

private def FreeLieAlgebra.dropGen {n : ℕ} (i : Fin n) :
    FreeLieAlgebra R (Fin n) →ₗ⁅R⁆ FreeLieAlgebra R (Fin n) :=
  FreeLieAlgebra.lift R fun j ↦ if j = i then 0 else FreeLieAlgebra.of R j

private lemma FreeLieAlgebra.dropGen_homogeneous {n : ℕ} (i : Fin n) (d : ℕ)
    {x : FreeLieAlgebra R (Fin n)}
    (hx : x ∈ TauCeti.FreeLieAlgebra.homogeneousSubmodule R (Fin n) d) :
    FreeLieAlgebra.dropGen i x ∈ TauCeti.FreeLieAlgebra.homogeneousSubmodule R (Fin n) d := by
  rw [TauCeti.FreeLieAlgebra.homogeneousSubmodule_def] at hx
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨w, hw, rfl⟩ := h
    have hw_len : ∀ v : FreeMagma (Fin n),
        FreeLieAlgebra.dropGen i (TauCeti.FreeLieAlgebra.word R v) ∈
          TauCeti.FreeLieAlgebra.homogeneousSubmodule R (Fin n) v.length := by
      intro v; induction v with
      | ih1 s =>
        simp only [TauCeti.FreeLieAlgebra.word_of, FreeMagma.length,
          TauCeti.FreeLieAlgebra.homogeneousSubmodule_one, FreeLieAlgebra.dropGen,
          FreeLieAlgebra.lift_of_apply]
        split_ifs
        · exact Submodule.zero_mem _
        · exact Submodule.subset_span ⟨s, rfl⟩
      | ih2 u v hu hv =>
        rw [TauCeti.FreeLieAlgebra.word_mul, LieHom.map_lie]
        exact SetLike.GradedBracket.bracket_mem hu hv
    rw [← (hw : w.length = d)]; exact hw_len w
  | zero => simp
  | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul r _ _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha

private lemma dropGen_homogeneous {n : ℕ} (i : Fin n) (d : ℕ)
    {x : FreeMetabelianLie R (Fin n)}
    (hx : x ∈ FreeMetabelianLie.homogeneousSubmodule R (Fin n) d) :
    FreeMetabelianLie.lift R (fun j ↦ if j = i then 0 else FreeMetabelianLie.of R j) x ∈
      FreeMetabelianLie.homogeneousSubmodule R (Fin n) d := by
  rw [FreeMetabelianLie.homogeneousSubmodule_def] at hx ⊢
  obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hx
  have hcomp : (FreeMetabelianLie.lift R fun j ↦
      if j = i then 0 else FreeMetabelianLie.of R j).comp (FreeMetabelianLie.mk R (Fin n)) =
      (FreeMetabelianLie.mk R (Fin n)).comp (FreeLieAlgebra.dropGen i) := by
    apply FreeLieAlgebra.hom_ext; intro s; simp [FreeLieAlgebra.dropGen]; split_ifs <;> simp
  change ((FreeMetabelianLie.lift R _).comp (FreeMetabelianLie.mk R (Fin n))) y ∈ _
  rw [hcomp]; exact Submodule.mem_map_of_mem (FreeLieAlgebra.dropGen_homogeneous i d hy)

/-- For `n ≥ 1`, `LieAlgebra.FreeMetabelianLie.TAut R (Fin n)` is generated by `linearLieEquiv` on
`TauCeti.diagonalTorus R n ⊔ TauCeti.elementarySubgroup (Fin n) R` together with `shearAut`. -/
theorem LieAlgebra.FreeMetabelianLie.TAut_fin_succ_eq_closure (n : ℕ) [NeZero n] :
    FreeMetabelianLie.TAut R (Fin n) =
      Subgroup.closure
        ((FreeMetabelianLie.linearLieEquiv R (Fin n) ''
            ((TauCeti.diagonalTorus R n ⊔ TauCeti.elementarySubgroup (Fin n) R :
              Subgroup (GL (Fin n) R)) : Set (GL (Fin n) R))) ∪
          Set.range (FreeMetabelianLie.shearAut (R := R) (n := n))) := by
  classical
  set S := Subgroup.closure
    ((FreeMetabelianLie.linearLieEquiv R (Fin n) ''
        ((TauCeti.diagonalTorus R n ⊔ TauCeti.elementarySubgroup (Fin n) R :
          Subgroup (GL (Fin n) R)) : Set (GL (Fin n) R))) ∪
      Set.range (FreeMetabelianLie.shearAut (R := R) (n := n)))
  apply le_antisymm
  · rw [FreeMetabelianLie.TAut_def, Subgroup.closure_le]
    rintro _ ⟨i, α, ⟨f, hf⟩, rfl⟩
    let π : FreeMetabelianLie R (Fin n) →ₗ⁅R⁆ FreeMetabelianLie R (Fin n) :=
      FreeMetabelianLie.lift R fun j ↦ if j = i then 0 else FreeMetabelianLie.of R j
    have hπf : π f = f := (mem_lieSpan_ne_iff_dropGen (FreeMetabelianLie.of R)
      (FreeMetabelianLie.lieSpan_range_of_eq_top (R := R) (X := Fin n)) i π
      (by simp [π]) (fun j hj ↦ by simp [π, hj])).1 hf
    let f₁ : FreeMetabelianLie R (Fin n) :=
      (DirectSum.decompose (FreeMetabelianLie.homogeneousSubmodule R (Fin n)) f 1 : _)
    let f' : FreeMetabelianLie R (Fin n) := f - f₁
    have hf₁_deg : f₁ ∈ FreeMetabelianLie.homogeneousSubmodule R (Fin n) 1 :=
      (DirectSum.decompose _ f 1).property
    have hπf₁ : π f₁ = f₁ := by
      have hcomp := DirectSum.map_decompose_shift
        (FreeMetabelianLie.homogeneousSubmodule R (Fin n))
        (FreeMetabelianLie.homogeneousSubmodule R (Fin n)) π.toAddMonoidHom id
        Function.injective_id
        (fun d _ hy ↦ dropGen_homogeneous i d hy) 1 f
      simpa [f₁, hπf] using hcomp
    have hf₁_span : f₁ ∈ LieSubalgebra.lieSpan R (FreeMetabelianLie R (Fin n))
        (FreeMetabelianLie.of R '' {j | j ≠ i}) :=
      (mem_lieSpan_ne_iff_dropGen (FreeMetabelianLie.of R)
        (FreeMetabelianLie.lieSpan_range_of_eq_top (R := R) (X := Fin n)) i π
        (by simp [π]) (fun j hj ↦ by simp [π, hj])).2 hπf₁
    have hf'_span : f' ∈ LieSubalgebra.lieSpan R (FreeMetabelianLie R (Fin n))
        (FreeMetabelianLie.of R '' {j | j ≠ i}) := Submodule.sub_mem _ hf hf₁_span
    have hf'_der : f' ∈ LieAlgebra.derivedSeries R (FreeMetabelianLie R (Fin n)) 1 := by
      rw [← FreeMetabelianLie.tailSubmodule_one, FreeMetabelianLie.mem_tailSubmodule_iff]
      intro d hd
      rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl
      · have h0 :=
          (DirectSum.decompose (FreeMetabelianLie.homogeneousSubmodule R (Fin n)) f' 0).property
        have hbot : (DirectSum.decompose (FreeMetabelianLie.homogeneousSubmodule R (Fin n))
            f' 0 : FreeMetabelianLie R (Fin n)) ∈ (⊥ : Submodule R _) := by
          simpa [FreeMetabelianLie.homogeneousSubmodule_zero] using h0
        exact hbot
      · change (DirectSum.decompose (FreeMetabelianLie.homogeneousSubmodule R (Fin n))
          (f - f₁) 1 : FreeMetabelianLie R (Fin n)) = 0
        rw [DirectSum.decompose_sub, DirectSum.sub_apply, Submodule.coe_sub,
          DirectSum.decompose_of_mem_same _ hf₁_deg, sub_self]
    rw [FreeMetabelianLie.homogeneousSubmodule_one, Finsupp.mem_span_range_iff_exists_finsupp]
      at hf₁_deg
    obtain ⟨c, hc⟩ := hf₁_deg
    have hci : c i = 0 := by
      let K : LieSubalgebra R (FreeMetabelianLie R (Fin n)) :=
        { carrier := {w | FreeMetabelianLie.abelianizationLinearEquiv R (Fin n)
            (LieAlgebra.Abelianization.mk R (FreeMetabelianLie R (Fin n)) w) i = 0}
          zero_mem' := by simp
          add_mem' := fun {a b} ha hb ↦ by
            change FreeMetabelianLie.abelianizationLinearEquiv R (Fin n)
              (LieAlgebra.Abelianization.mk R _ (a + b)) i = 0
            simp only [map_add, add_apply]; rw [ha, hb, add_zero]
          smul_mem' := fun r {a} ha ↦ by
            change FreeMetabelianLie.abelianizationLinearEquiv R (Fin n)
              (LieAlgebra.Abelianization.mk R _ (r • a)) i = 0
            simp only [map_smul, smul_apply, smul_eq_mul]; rw [ha, mul_zero]
          lie_mem' := fun {a b} _ _ ↦ by
            change FreeMetabelianLie.abelianizationLinearEquiv R (Fin n)
              (LieAlgebra.Abelianization.mk R _ ⁅a, b⁆) i = 0
            rw [LieAlgebra.Abelianization.mk_lie, map_zero, zero_apply] }
      have h1 : FreeMetabelianLie.abelianizationLinearEquiv R (Fin n)
          (LieAlgebra.Abelianization.mk R (FreeMetabelianLie R (Fin n)) f₁) i = 0 :=
        (LieSubalgebra.lieSpan_le (K := K).2 (by
          rintro _ ⟨j, hj, rfl⟩
          change FreeMetabelianLie.abelianizationLinearEquiv R (Fin n)
            (LieAlgebra.Abelianization.mk R _ (FreeMetabelianLie.of R j)) i = 0
          simp [hj.symm])) hf₁_span
      have h1' : FreeMetabelianLie.abelianizationLinearEquiv R (Fin n)
          (LieAlgebra.Abelianization.mk R (FreeMetabelianLie R (Fin n)) f₁) = c := by
        rw [← hc]; simp only [Finsupp.sum, map_sum, map_smul,
          FreeMetabelianLie.abelianizationLinearEquiv_mk_of, Finsupp.smul_single, smul_eq_mul,
          mul_one]
        exact Finsupp.sum_single c
      rwa [h1'] at h1
    let l : List (Fin n) := (List.finRange n).filter (· ≠ i)
    have hl_nodup : l.Nodup := (List.nodup_finRange n).filter _
    have hl_mem : ∀ j : Fin n, j ∈ l ↔ j ≠ i := fun j ↦ by simp [l]
    have hf₁_sum : f₁ = (l.map fun j ↦ c j • FreeMetabelianLie.of R j).sum := by
      have hsum : (l.map fun j ↦ c j • FreeMetabelianLie.of R j).sum =
          ∑ j ∈ l.toFinset, c j • FreeMetabelianLie.of R j :=
        (List.sum_toFinset _ hl_nodup).symm
      have hfin : l.toFinset = Finset.univ.erase i := by
        ext j; simp [l, Finset.mem_erase]
      rw [hsum, hfin, ← hc, Finsupp.sum_fintype c (fun j a ↦ a • FreeMetabelianLie.of R j)
          (fun _ ↦ zero_smul _ _),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hci, zero_smul, zero_add]
    let g : FreeMetabelianLie R (Fin n) := (↑α⁻¹ : R) • f'
    have hg_der : g ∈ LieAlgebra.derivedSeries R (FreeMetabelianLie R (Fin n)) 1 :=
      (LieAlgebra.derivedSeries R _ 1).smul_mem _ hf'_der
    have hg_span : g ∈ LieSubalgebra.lieSpan R (FreeMetabelianLie R (Fin n))
        (FreeMetabelianLie.of R '' {j | j ≠ i}) := Submodule.smul_mem _ _ hf'_span
    let t (j : Fin n) : GL (Fin n) R :=
      if hj : j ≠ i then TauCeti.transvectionUnit hj (c j) else 1
    let Tprod : GL (Fin n) R := (l.map t).prod
    have hD_mem : Matrix.GeneralLinearGroup.diagonal (Function.update (1 : Fin n → Rˣ) i α) ∈
        TauCeti.diagonalTorus R n := (TauCeti.mem_diagonalTorus_iff_exists_diagGL).2 ⟨_, rfl⟩
    have hTprod_mem : Tprod ∈ TauCeti.elementarySubgroup (Fin n) R := by
      refine Subgroup.list_prod_mem _ ?_
      rintro A hA; rw [List.mem_map] at hA; obtain ⟨j, _, rfl⟩ := hA
      dsimp only [t]; split_ifs with hj
      · exact TauCeti.transvectionUnit_mem_elementarySubgroup hj _
      · exact Subgroup.one_mem _
    have hlin_mem : FreeMetabelianLie.linearLieEquiv R (Fin n)
        (Matrix.GeneralLinearGroup.diagonal (Function.update 1 i α) * Tprod) ∈ S :=
      Subgroup.subset_closure (Or.inl ⟨_, mul_mem (Subgroup.mem_sup_left hD_mem)
        (Subgroup.mem_sup_right hTprod_mem), rfl⟩)
    have ht_apply : ∀ (a : Fin n) (ha : a ≠ i),
        FreeMetabelianLie.linearLieEquiv R (Fin n) (t a) =
          FreeMetabelianLie.elemLieEquiv i 1 ⟨c a • FreeMetabelianLie.of R a,
            Submodule.smul_mem _ _ (LieSubalgebra.subset_lieSpan ⟨a, ha, rfl⟩)⟩ := by
      intro a ha; simp [t, ha, FreeMetabelianLie.linearLieEquiv_transvectionUnit]
    have hTprod_apply : ∀ s : List (Fin n), (∀ j ∈ s, j ≠ i) →
        (s.map fun j ↦ FreeMetabelianLie.linearLieEquiv R (Fin n) (t j)).prod
          (FreeMetabelianLie.of R i) =
          FreeMetabelianLie.of R i + (s.map fun j ↦ c j • FreeMetabelianLie.of R j).sum ∧
        ∀ k ≠ i, (s.map fun j ↦ FreeMetabelianLie.linearLieEquiv R (Fin n) (t j)).prod
          (FreeMetabelianLie.of R k) = FreeMetabelianLie.of R k := by
      intro s hs; induction s with
      | nil => simp
      | cons a s ih =>
        obtain ⟨ih1, ih2⟩ := ih fun j hj ↦ hs j (by simp [hj])
        have ha : a ≠ i := hs a (by simp)
        simp only [List.map_cons, List.prod_cons, List.sum_cons, LieEquiv.aut_mul_apply, ih1,
          map_add, ht_apply a ha]
        constructor
        · rw [FreeMetabelianLie.elemLieEquiv_apply_same, Units.val_one, one_smul]
          have hfix : (FreeMetabelianLie.elemLieEquiv i 1
                ⟨c a • FreeMetabelianLie.of R a,
                  Submodule.smul_mem _ _ (LieSubalgebra.subset_lieSpan ⟨a, ha, rfl⟩)⟩)
              ((s.map fun j ↦ c j • FreeMetabelianLie.of R j).sum) =
              (s.map fun j ↦ c j • FreeMetabelianLie.of R j).sum := by
            rw [map_list_sum]; congr 1; rw [List.map_map]
            refine List.map_congr_left fun j hj ↦ ?_
            simp only [Function.comp_apply, map_smul,
              FreeMetabelianLie.elemLieEquiv_apply_ne (hs j (by simp [hj]))]
          rw [hfix]; abel
        · intro k hk
          rw [ih2 k hk, FreeMetabelianLie.elemLieEquiv_apply_ne hk]
    have hsplit : FreeMetabelianLie.elemLieEquiv i α ⟨f, hf⟩ =
        FreeMetabelianLie.elemLieEquiv i 1 ⟨g, hg_span⟩ *
          FreeMetabelianLie.linearLieEquiv R (Fin n)
            (Matrix.GeneralLinearGroup.diagonal (Function.update 1 i α) * Tprod) := by
      apply FreeMetabelianLie.lieEquiv_ext; intro k
      rw [LieEquiv.aut_mul_apply, map_mul, LieEquiv.aut_mul_apply]
      have hT : FreeMetabelianLie.linearLieEquiv R (Fin n) Tprod =
          (l.map fun j ↦ FreeMetabelianLie.linearLieEquiv R (Fin n) (t j)).prod := by
        simp [Tprod, map_list_prod, List.map_map, Function.comp_def]
      have hl_ne : ∀ j ∈ l, j ≠ i := fun j hj ↦ (hl_mem j).1 hj
      by_cases hk : k = i
      · subst hk
        rw [hT, (hTprod_apply l hl_ne).1, ← hf₁_sum, FreeMetabelianLie.linearLieEquiv_diagGL_single]
        simp only [map_add, FreeMetabelianLie.elemLieEquiv_apply_same, ZeroMemClass.coe_zero,
          add_zero, Units.val_one, one_smul, map_smul]
        have hfix₁ : FreeMetabelianLie.elemLieEquiv k α 0 f₁ = f₁ :=
          mem_lieSpan_fixed _ _ (by
            rintro _ ⟨j, hj, rfl⟩; exact FreeMetabelianLie.elemLieEquiv_apply_ne hj α 0)
            hf₁_span
        have hfix₂ : FreeMetabelianLie.elemLieEquiv k 1 ⟨g, hg_span⟩ f₁ = f₁ :=
          mem_lieSpan_fixed _ _ (by
            rintro _ ⟨j, hj, rfl⟩; exact FreeMetabelianLie.elemLieEquiv_apply_ne hj 1 _)
            hf₁_span
        rw [hfix₁, hfix₂, smul_add, smul_smul, Units.mul_inv, one_smul]
        simp only [f']; abel
      · rw [hT, (hTprod_apply l hl_ne).2 k hk, FreeMetabelianLie.linearLieEquiv_diagGL_single,
          FreeMetabelianLie.elemLieEquiv_apply_ne hk, FreeMetabelianLie.elemLieEquiv_apply_ne hk,
          FreeMetabelianLie.elemLieEquiv_apply_ne hk]
    rw [hsplit]; refine mul_mem ?_ hlin_mem
    by_cases hi0 : i = 0
    · subst hi0; exact Subgroup.subset_closure (Or.inr ⟨⟨g, hg_der, hg_span⟩, rfl⟩)
    · let wGL := swapGL (R := R) (0 : Fin n) i (Ne.symm hi0)
      let w := FreeMetabelianLie.linearLieEquiv R (Fin n) wGL
      have hw_mem : w ∈ S := Subgroup.subset_closure (Or.inl ⟨wGL, swapGL_mem_sup _ _ _, rfl⟩)
      have hw_of : ∀ k, w (FreeMetabelianLie.of R k) =
          FreeMetabelianLie.of R (Equiv.swap (0 : Fin n) i k) := fun k ↦ by
        simp only [w, FreeMetabelianLie.linearLieEquiv_apply_of]
        have hcol : ∀ j, (wGL : Matrix (Fin n) (Fin n) R) j k =
            if j = Equiv.swap (0 : Fin n) i k then 1 else 0 := fun j ↦ by
          simpa [Matrix.mulVec_single, Pi.single_apply] using
            congrFun (swapGL_mulVec_single (R := R) 0 i k (Ne.symm hi0)) j
        simp [hcol, Finset.sum_ite_eq']
      have hw_sq : w * w = 1 := by rw [← map_mul, swapGL_sq, map_one]
      have hwg_der : w g ∈ LieAlgebra.derivedSeries R (FreeMetabelianLie R (Fin n)) 1 :=
        LieIdeal.derivedSeries_map_le 1 (LieIdeal.mem_map hg_der)
      have hwg_span : w g ∈ LieSubalgebra.lieSpan R (FreeMetabelianLie R (Fin n))
          (FreeMetabelianLie.of R '' {j | j ≠ 0}) := by
        have hle : (LieSubalgebra.lieSpan R (FreeMetabelianLie R (Fin n))
            (FreeMetabelianLie.of R '' {j | j ≠ i})).map (w : _ →ₗ⁅R⁆ _) ≤
            LieSubalgebra.lieSpan R (FreeMetabelianLie R (Fin n))
              (FreeMetabelianLie.of R '' {j | j ≠ 0}) := by
          rw [LieSubalgebra.map_lieSpan, LieSubalgebra.lieSpan_le]
          rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩; change w (FreeMetabelianLie.of R j) ∈ _; rw [hw_of]
          refine LieSubalgebra.subset_lieSpan ⟨Equiv.swap 0 i j, fun h0 ↦ hj ?_, rfl⟩
          have h0' := congrArg (Equiv.swap 0 i) h0
          rwa [Equiv.swap_apply_self, Equiv.swap_apply_left] at h0'
        exact hle ⟨g, hg_span, rfl⟩
      have hconj : FreeMetabelianLie.elemLieEquiv i 1 ⟨g, hg_span⟩ =
          w * FreeMetabelianLie.shearAut ⟨w g, hwg_der, hwg_span⟩ * w := by
        apply FreeMetabelianLie.lieEquiv_ext; intro k
        simp only [LieEquiv.aut_mul_apply]
        have hww : ∀ z : FreeMetabelianLie R (Fin n), w (w z) = z := fun z ↦ by
          rw [← LieEquiv.aut_mul_apply, hw_sq]; rfl
        by_cases hki : k = i
        · subst hki; rw [hw_of, Equiv.swap_apply_right, FreeMetabelianLie.shearAut_apply_zero,
            map_add, hw_of, Equiv.swap_apply_left, hww]; simp
        · by_cases hk0 : k = 0
          · subst hk0; rw [hw_of, Equiv.swap_apply_left,
              FreeMetabelianLie.shearAut_apply_ne hi0, hw_of, Equiv.swap_apply_right]
            simp [hki]
          · have hswap0 : Equiv.swap (0 : Fin n) i k ≠ 0 := by
              intro h; apply hki
              simpa [Equiv.swap_apply_left] using congrArg (Equiv.swap 0 i) h
            rw [hw_of, FreeMetabelianLie.shearAut_apply_ne hswap0, hw_of, Equiv.swap_apply_self]
            simp [hki]
      rw [hconj]; exact mul_mem (mul_mem hw_mem (Subgroup.subset_closure (Or.inr ⟨_, rfl⟩))) hw_mem
  · rw [Subgroup.closure_le]
    rintro _ (⟨M, hM, rfl⟩ | ⟨f, rfl⟩)
    · rw [← Matrix.GeneralLinearGroup.diagGL_range_eq_diagonalTorus] at hM
      exact FreeMetabelianLie.linearLieEquiv_mem_TAut_of_mem_sup hM
    · exact FreeMetabelianLie.shearAut_mem_TAut f

theorem LieAlgebra.FreeMetabelianLie.TAut_fin_succ_eq_closure_of_field (K : Type*) [Field K]
    (n : ℕ) [NeZero n] :
    FreeMetabelianLie.TAut K (Fin n) =
      Subgroup.closure (Set.range (FreeMetabelianLie.linearLieEquiv K (Fin n)) ∪
        Set.range (FreeMetabelianLie.shearAut (R := K) (n := n))) := by
  rw [FreeMetabelianLie.TAut_fin_succ_eq_closure,
    ← Matrix.GeneralLinearGroup.diagGL_range_eq_diagonalTorus,
    Matrix.GeneralLinearGroup.diag_sup_elementarySubgroup_eq_top_of_field, Subgroup.coe_top,
    Set.image_univ]

theorem LieAlgebra.FreeMetabelianLie.TAut_fin_two_eq_map :
    FreeMetabelianLie.TAut R (Fin 2) =
      (TauCeti.diagonalTorus R 2 ⊔ TauCeti.elementarySubgroup (Fin 2) R).map
        (FreeMetabelianLie.linearLieEquiv R (Fin 2)) := by
  rw [FreeMetabelianLie.TAut_fin_succ_eq_closure]
  have hshear : ∀ f : ↥((LieAlgebra.derivedSeries R (FreeMetabelianLie R (Fin 2)) 1 :
      LieSubalgebra R (FreeMetabelianLie R (Fin 2))) ⊓
      LieSubalgebra.lieSpan R (FreeMetabelianLie R (Fin 2))
        (FreeMetabelianLie.of R '' {j : Fin 2 | j ≠ 0})),
      (f : FreeMetabelianLie R (Fin 2)) = 0 := by
    intro f
    let K : LieSubalgebra R (FreeMetabelianLie R (Fin 2)) :=
      { carrier := (Submodule.span R {FreeMetabelianLie.of R (1 : Fin 2)} :
            Submodule R (FreeMetabelianLie R (Fin 2)))
        zero_mem' := Submodule.zero_mem _
        add_mem' := Submodule.add_mem _
        smul_mem' := fun c {x} hx ↦ Submodule.smul_mem _ c hx
        lie_mem' := fun {a b} ha hb ↦ by
          change a ∈ Submodule.span R {FreeMetabelianLie.of R (1 : Fin 2)} at ha
          change b ∈ Submodule.span R {FreeMetabelianLie.of R (1 : Fin 2)} at hb
          change ⁅a, b⁆ ∈ Submodule.span R {FreeMetabelianLie.of R (1 : Fin 2)}
          rw [Submodule.mem_span_singleton] at ha hb
          obtain ⟨r, rfl⟩ := ha; obtain ⟨s, rfl⟩ := hb
          simp [smul_lie, lie_smul, lie_self] }
    have hab : LieSubalgebra.lieSpan R (FreeMetabelianLie R (Fin 2))
        (FreeMetabelianLie.of R '' {j : Fin 2 | j ≠ 0}) ≤ K :=
      LieSubalgebra.lieSpan_le.2 (by
        rintro _ ⟨j, hj, rfl⟩
        have hj1 : j = 1 := by fin_cases j <;> simp_all
        subst hj1; exact Submodule.subset_span rfl)
    have hf1 : (f : FreeMetabelianLie R (Fin 2)) ∈
        FreeMetabelianLie.homogeneousSubmodule R (Fin 2) 1 := by
      rw [FreeMetabelianLie.homogeneousSubmodule_one]
      exact Submodule.span_mono (by rintro _ rfl; exact ⟨1, rfl⟩) (hab f.property.2)
    have hf_tail : (f : FreeMetabelianLie R (Fin 2)) ∈
        FreeMetabelianLie.tailSubmodule R (Fin 2) 1 := by
      rw [FreeMetabelianLie.tailSubmodule_one]; exact f.property.1
    rw [FreeMetabelianLie.mem_tailSubmodule_iff] at hf_tail
    have h0 := hf_tail 1 le_rfl
    rwa [DirectSum.decompose_of_mem_same _ hf1] at h0
  have hrange : Set.range (FreeMetabelianLie.shearAut (R := R) (n := 2)) = {1} := by
    ext φ; simp only [Set.mem_range, Set.mem_singleton_iff]; constructor
    · rintro ⟨f, rfl⟩; apply FreeMetabelianLie.lieEquiv_ext; intro j
      have hf0 : (f : FreeMetabelianLie R (Fin 2)) = 0 := hshear f
      by_cases hj : j = 0 <;> simp [hj, hf0]
    · rintro rfl; refine ⟨0, ?_⟩
      apply FreeMetabelianLie.lieEquiv_ext; intro j
      by_cases hj : j = 0 <;> simp [hj]
  rw [hrange, Set.union_singleton, Subgroup.closure_insert_one]
  refine le_antisymm ?_ ?_
  · rw [Subgroup.closure_le]; rintro _ ⟨M, hM, rfl⟩; exact ⟨M, hM, rfl⟩
  · rw [Subgroup.map_le_iff_le_comap]; intro M hM; exact Subgroup.subset_closure ⟨M, hM, rfl⟩

theorem LieAlgebra.FreeMetabelianLie.TAut_fin_two_eq_range_of_field (K : Type*) [Field K] :
    FreeMetabelianLie.TAut K (Fin 2) = (FreeMetabelianLie.linearLieEquiv K (Fin 2)).range := by
  rw [FreeMetabelianLie.TAut_fin_two_eq_map,
    ← Matrix.GeneralLinearGroup.diagGL_range_eq_diagonalTorus,
    Matrix.GeneralLinearGroup.diag_sup_elementarySubgroup_eq_top_of_field, Subgroup.map_top]

theorem FreeLieAlgebra.TAut_fin_two_eq_map :
    FreeLieAlgebra.TAut R (Fin 2) =
      (TauCeti.diagonalTorus R 2 ⊔ TauCeti.elementarySubgroup (Fin 2) R).map
        (FreeLieAlgebra.linearLieEquiv R (Fin 2)) := by
  apply le_antisymm
  · rw [FreeLieAlgebra.TAut_def, Subgroup.closure_le]
    rintro _ ⟨i, α, ⟨f, hf⟩, rfl⟩
    let j₀ : Fin 2 := if i = 0 then 1 else 0
    have hj₀ : j₀ ≠ i := by fin_cases i <;> decide
    let K : LieSubalgebra R (FreeLieAlgebra R (Fin 2)) :=
      { carrier := (Submodule.span R {FreeLieAlgebra.of R j₀} :
            Submodule R (FreeLieAlgebra R (Fin 2)))
        zero_mem' := Submodule.zero_mem _
        add_mem' := Submodule.add_mem _
        smul_mem' := fun c {x} hx ↦ Submodule.smul_mem _ c hx
        lie_mem' := fun {a b} ha hb ↦ by
          change a ∈ Submodule.span R {FreeLieAlgebra.of R j₀} at ha
          change b ∈ Submodule.span R {FreeLieAlgebra.of R j₀} at hb
          change ⁅a, b⁆ ∈ Submodule.span R {FreeLieAlgebra.of R j₀}
          rw [Submodule.mem_span_singleton] at ha hb
          obtain ⟨r, rfl⟩ := ha; obtain ⟨s, rfl⟩ := hb
          simp [smul_lie, lie_smul, lie_self] }
    have hspan : LieSubalgebra.lieSpan R (FreeLieAlgebra R (Fin 2))
        (FreeLieAlgebra.of R '' {j | j ≠ i}) ≤ K :=
      LieSubalgebra.lieSpan_le.2 (by
        rintro _ ⟨j, hj, rfl⟩
        have hjj₀ : j = j₀ := by fin_cases i <;> fin_cases j <;> simp_all [j₀]
        subst hjj₀; exact Submodule.subset_span rfl)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hspan hf)
    have hD : Matrix.GeneralLinearGroup.diagonal (Function.update (1 : Fin 2 → Rˣ) i α) ∈
        TauCeti.diagonalTorus R 2 := (TauCeti.mem_diagonalTorus_iff_exists_diagGL).2 ⟨_, rfl⟩
    have hE : TauCeti.transvectionUnit hj₀ c ∈ TauCeti.elementarySubgroup (Fin 2) R :=
      TauCeti.transvectionUnit_mem_elementarySubgroup _ _
    refine ⟨Matrix.GeneralLinearGroup.diagonal (Function.update 1 i α) *
        TauCeti.transvectionUnit hj₀ c,
      mul_mem (Subgroup.mem_sup_left hD) (Subgroup.mem_sup_right hE), ?_⟩
    rw [map_mul, FreeLieAlgebra.linearLieEquiv_diagGL_single,
      FreeLieAlgebra.linearLieEquiv_transvectionUnit]
    apply FreeLieAlgebra.lieEquiv_ext; intro k
    rw [LieEquiv.aut_mul_apply]
    by_cases hk : k = i
    · subst hk
      simp only [FreeLieAlgebra.elemLieEquiv_apply_same, Units.val_one, one_smul, map_add,
        map_smul]
      rw [← hc, FreeLieAlgebra.elemLieEquiv_apply_ne hj₀]; simp
    · have hkj₀ : k = j₀ := by fin_cases i <;> fin_cases k <;> simp_all [j₀]
      subst hkj₀; simp [hj₀]
  · rw [Subgroup.map_le_iff_le_comap]
    intro M hM
    rw [← Matrix.GeneralLinearGroup.diagGL_range_eq_diagonalTorus] at hM
    exact FreeLieAlgebra.linearLieEquiv_mem_TAut_of_mem_sup hM

theorem FreeLieAlgebra.TAut_fin_two_eq_range_of_field (K : Type*) [Field K] :
    FreeLieAlgebra.TAut K (Fin 2) = (FreeLieAlgebra.linearLieEquiv K (Fin 2)).range := by
  rw [FreeLieAlgebra.TAut_fin_two_eq_map,
    ← Matrix.GeneralLinearGroup.diagGL_range_eq_diagonalTorus,
    Matrix.GeneralLinearGroup.diag_sup_elementarySubgroup_eq_top_of_field, Subgroup.map_top]

end TAutGenerationAndRankTwo

end
