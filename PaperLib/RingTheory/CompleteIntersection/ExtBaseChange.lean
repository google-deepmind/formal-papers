module

public import Mathlib.Algebra.Category.ModuleCat.Ext.Basic
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.RingTheory.Flat.Basic

import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Abelian.Projective.Ext
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Flat.CategoryTheory

/-!
# Flat Base Change for `Ext`

Over a Noetherian commutative ring `R`, for any flat `R`-algebra `A`, finitely generated
`R`-module `M`, and arbitrary `R`-module `N`, the canonical `A`-linear comparison map
`A ⊗[R] Ext^i_R(M, N) →ₗ[A] Ext^i_A(A ⊗[R] M, A ⊗[R] N)`
is surjective in every degree `i : ℕ`. In particular, vanishing of `Ext^i_R(M, N)` implies
vanishing of `Ext^i_A(A ⊗[R] M, A ⊗[R] N)`.

## Main declarations

* `PaperLib.baseChangeExtMap`: the canonical `A`-linear comparison map
  `A ⊗[R] Ext^i_R(M, N) →ₗ[A] Ext^i_A(A ⊗[R] M, A ⊗[R] N)`.
* `PaperLib.surjective_baseChangeExtMap`: surjectivity of `baseChangeExtMap` for finitely
  generated `M` over a Noetherian ring `R` and flat `R`-algebra `A`.
* `PaperLib.subsingleton_ext_baseChange_of_subsingleton`: flat base change preserves vanishing
  of `Ext^i(M, N)` for finitely generated `M` over a Noetherian ring `R`.

## References

* H. Matsumura, *Commutative Ring Theory*, Cambridge Studies in Advanced Mathematics 8,
  Cambridge Univ. Press, 1986, Theorem 7.11 and §18.
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced
  Mathematics 38, Cambridge Univ. Press, 1994, Proposition 3.3.10.
* W. Bruns and J. Herzog, *Cohen–Macaulay Rings*, revised ed., Cambridge Studies in Advanced
  Mathematics 39, Cambridge Univ. Press, 1998, Proposition 3.3.3.
-/

public section

universe u u' v w₁ w₂

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits TensorProduct

namespace PaperLib

section FlatBaseChange

variable {R : Type u} [CommRing R]

/-- The base-change functor `M ↦ A ⊗[R] M` on module categories. -/
private noncomputable abbrev baseChangeFunctor (A : Type u') [CommRing A] [Algebra R A] :
    ModuleCat.{v} R ⥤ ModuleCat.{max u' v} A where
  obj M := ModuleCat.of A (A ⊗[R] M)
  map f := ModuleCat.ofHom (f.hom.baseChange A)
  map_id _ := ModuleCat.hom_ext <| TensorProduct.AlgebraTensorModule.ext fun _ _ ↦ rfl
  map_comp _ _ := ModuleCat.hom_ext <| TensorProduct.AlgebraTensorModule.ext fun _ _ ↦ rfl

private instance baseChangeFunctor_additive (A : Type u') [CommRing A] [Algebra R A] :
    (baseChangeFunctor.{u, u', v} (R := R) A).Additive where
  map_add {X Y} f g := ModuleCat.hom_ext <|
    TensorProduct.AlgebraTensorModule.ext fun a m ↦ by
      change a ⊗ₜ[R] (f m + g m) = a ⊗ₜ[R] f m + a ⊗ₜ[R] g m
      rw [TensorProduct.tmul_add]

private lemma baseChangeFunctor_exact (A : Type u') [CommRing A] [Algebra R A] [Module.Flat R A]
    (S : ShortComplex (ModuleCat.{v} R)) (hS : S.Exact) :
    (S.map (baseChangeFunctor.{u, u', v} (R := R) A)).Exact := by
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hS ⊢
  exact Module.Flat.lTensor_exact A hS

private lemma baseChangeFunctor_preservesFiniteLimits_and_colimits (A : Type u') [CommRing A]
    [Algebra R A] [Module.Flat R A] :
    PreservesFiniteLimits (baseChangeFunctor.{u, u', v} (R := R) A) ∧
      PreservesFiniteColimits (baseChangeFunctor.{u, u', v} (R := R) A) :=
  ((Functor.exact_tfae (baseChangeFunctor.{u, u', v} (R := R) A)).out 2 4).mp
    (baseChangeFunctor_exact (R := R) A)

private instance preservesFiniteLimits_baseChangeFunctor (A : Type u') [CommRing A] [Algebra R A]
    [Module.Flat R A] :
    PreservesFiniteLimits (baseChangeFunctor.{u, u', v} (R := R) A) :=
  (baseChangeFunctor_preservesFiniteLimits_and_colimits (R := R) A).1

private instance preservesFiniteColimits_baseChangeFunctor (A : Type u') [CommRing A] [Algebra R A]
    [Module.Flat R A] :
    PreservesFiniteColimits (baseChangeFunctor.{u, u', v} (R := R) A) :=
  (baseChangeFunctor_preservesFiniteLimits_and_colimits (R := R) A).2

private lemma projective_baseChangeFunctor_obj_of_free (A : Type u') [CommRing A] [Algebra R A]
    (P : ModuleCat.{v} R) [Module.Free R P] :
    Projective ((baseChangeFunctor.{u, u', v} (R := R) A).obj P) := by
  have : Module.Free A (A ⊗[R] P) := inferInstance
  have : Module.Projective A (A ⊗[R] P) := inferInstance
  exact (IsProjective.iff_projective (R := A) (A ⊗[R] P)).mp this

private lemma baseChangeFunctor_map_smul_id (A : Type u') [CommRing A] [Algebra R A]
    (M : ModuleCat.{v} R) (r : R) :
    (baseChangeFunctor.{u, u', v} (R := R) A).map (r • 𝟙 M) =
      algebraMap R A r • 𝟙 ((baseChangeFunctor.{u, u', v} (R := R) A).obj M) := by
  apply ModuleCat.hom_ext
  exact TensorProduct.AlgebraTensorModule.ext fun a m ↦ by
    change a ⊗ₜ[R] (r • m) = algebraMap R A r • (a ⊗ₜ[R] m)
    rw [TensorProduct.tmul_smul, ← algebraMap_smul A r]

private lemma mapExactFunctor_baseChange_smul (A : Type u') [CommRing A] [Algebra R A]
    [Small.{v} R] [Module.Flat R A]
    {M N : ModuleCat.{v} R} {i : ℕ} (r : R) (x : Ext.{v} M N i) :
    (r • x).mapExactFunctor (baseChangeFunctor.{u, u', v} (R := R) A) =
      algebraMap R A r • x.mapExactFunctor (baseChangeFunctor.{u, u', v} (R := R) A) := by
  rw [Ext.smul_eq_comp_mk₀ x r, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    baseChangeFunctor_map_smul_id, ← Ext.smul_eq_comp_mk₀]

private noncomputable def baseChangeExtMapR (A : Type u') [CommRing A] [Algebra R A]
    [Module.Flat R A] [Small.{v} R] (M N : ModuleCat.{v} R) (i : ℕ) :
    A ⊗[R] Ext.{v} M N i →ₗ[R]
      RestrictScalars R A
        (Ext.{max u' v} (ModuleCat.of A (A ⊗[R] M)) (ModuleCat.of A (A ⊗[R] N)) i) :=
  let F := baseChangeFunctor.{u, u', v} (R := R) A
  let e := (RestrictScalars.addEquiv R A
    (Ext.{max u' v} (ModuleCat.of A (A ⊗[R] M)) (ModuleCat.of A (A ⊗[R] N)) i)).symm
  TensorProduct.lift
    { toFun := fun a ↦
        { toFun := fun (x : Ext.{v} M N i) ↦ e (a • x.mapExactFunctor F)
          map_add' := fun x y ↦ by rw [Ext.mapExactFunctor_add, smul_add, map_add]
          map_smul' := fun r x ↦ by
            change e (a • (r • x).mapExactFunctor F) =
              e (algebraMap R A r • (a • x.mapExactFunctor F))
            rw [mapExactFunctor_baseChange_smul, smul_comm] }
      map_add' := fun a b ↦ LinearMap.ext fun x ↦ by
        change e ((a + b) • x.mapExactFunctor F) =
          e (a • x.mapExactFunctor F) + e (b • x.mapExactFunctor F)
        rw [add_smul, map_add]
      map_smul' := fun r a ↦ LinearMap.ext fun x ↦ by
        change e ((r • a) • x.mapExactFunctor F) =
          e (algebraMap R A r • (a • x.mapExactFunctor F))
        rw [Algebra.smul_def, mul_smul] }

/-- The canonical `A`-linear comparison map
`A ⊗[R] Ext^i_R(M, N) →ₗ[A] Ext^i_A(A ⊗[R] M, A ⊗[R] N)` for a flat `R`-algebra `A`. -/
noncomputable def baseChangeExtMap (A : Type u') [CommRing A] [Algebra R A] [Module.Flat R A]
    [Small.{v} R] (M N : ModuleCat.{v} R) (i : ℕ) :
    A ⊗[R] Ext.{v} M N i →ₗ[A]
      Ext.{max u' v} (ModuleCat.of A (A ⊗[R] M)) (ModuleCat.of A (A ⊗[R] N)) i :=
  let e := RestrictScalars.addEquiv R A
    (Ext.{max u' v} (ModuleCat.of A (A ⊗[R] M)) (ModuleCat.of A (A ⊗[R] N)) i)
  { toFun := fun t ↦ e (baseChangeExtMapR A M N i t)
    map_add' := fun t₁ t₂ ↦ by rw [map_add, map_add]
    map_smul' := fun c t ↦ by
      dsimp only [RingHom.id_apply]
      induction t using TensorProduct.inductionOn with
      | tmul a x =>
        rw [TensorProduct.smul_tmul', smul_eq_mul]
        change (c * a) • x.mapExactFunctor (baseChangeFunctor.{u, u', v} (R := R) A) =
          c • (a • x.mapExactFunctor (baseChangeFunctor.{u, u', v} (R := R) A))
        rw [mul_smul]
      | add t₁ t₂ ih₁ ih₂ =>
        rw [smul_add, map_add, map_add, map_add, map_add, smul_add, ih₁, ih₂] }

private lemma baseChangeExtMap_tmul (A : Type u') [CommRing A] [Algebra R A] [Module.Flat R A]
    [Small.{v} R] (M N : ModuleCat.{v} R) (i : ℕ) (a : A) (x : Ext.{v} M N i) :
    baseChangeExtMap A M N i (a ⊗ₜ[R] x) =
      a • x.mapExactFunctor (baseChangeFunctor.{u, u', v} (R := R) A) := by
  simp [baseChangeExtMap, baseChangeExtMapR, TensorProduct.lift.tmul]

/-- The canonical comparison map `A ⊗[R] (M →ₗ[R] N) →ₗ[A] (A ⊗[R] M →ₗ[A] A ⊗[R] N)`. -/
private noncomputable def homBaseChangeMap (A : Type u') [CommRing A] [Algebra R A]
    (M : Type w₁) [AddCommGroup M] [Module R M]
    (N : Type w₂) [AddCommGroup N] [Module R N] :
    A ⊗[R] (M →ₗ[R] N) →ₗ[A] (A ⊗[R] M →ₗ[A] A ⊗[R] N) :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun a ↦
        { toFun := fun (f : M →ₗ[R] N) ↦ a • f.baseChange A
          map_add' := fun f g ↦ TensorProduct.AlgebraTensorModule.ext fun b m ↦ by
            change a • (b ⊗ₜ[R] (f m + g m)) = a • (b ⊗ₜ[R] f m) + a • (b ⊗ₜ[R] g m)
            rw [TensorProduct.tmul_add, smul_add]
          map_smul' := fun r f ↦ TensorProduct.AlgebraTensorModule.ext fun b m ↦ by
            change a • (b ⊗ₜ[R] (r • f m)) = r • (a • (b ⊗ₜ[R] f m))
            rw [TensorProduct.tmul_smul, smul_comm] }
      map_add' := fun a b ↦ LinearMap.ext fun f ↦
        TensorProduct.AlgebraTensorModule.ext fun c m ↦ add_smul a b (c ⊗ₜ[R] f m)
      map_smul' := fun c a ↦ LinearMap.ext fun f ↦
        TensorProduct.AlgebraTensorModule.ext fun b m ↦ mul_smul c a (b ⊗ₜ[R] f m) }

private lemma homBaseChangeMap_tmul {A : Type u'} [CommRing A] [Algebra R A]
    {M : Type w₁} [AddCommGroup M] [Module R M]
    {N : Type w₂} [AddCommGroup N] [Module R N] (a : A) (f : M →ₗ[R] N) :
    homBaseChangeMap (R := R) A M N (a ⊗ₜ[R] f) = a • f.baseChange A := rfl

private lemma bijective_homBaseChangeMap_fin {A : Type u'} [CommRing A] [Algebra R A]
    (m : ℕ) (N : Type v) [AddCommGroup N] [Module R N] :
    Function.Bijective (homBaseChangeMap (R := R) A (Fin m → R) N) := by
  let M := Fin m → R
  let e : Fin m → M := fun i ↦ Pi.single i 1
  let sr : Fin m → (N →ₗ[R] (M →ₗ[R] N)) := fun i ↦
    { toFun := fun n ↦
        { toFun := fun x ↦ x i • n
          map_add' := fun x y ↦ add_smul (x i) (y i) n
          map_smul' := fun r x ↦ mul_smul r (x i) n }
      map_add' := fun n₁ n₂ ↦ LinearMap.ext fun x ↦ smul_add (x i) n₁ n₂
      map_smul' := fun r n ↦ LinearMap.ext fun x ↦ smul_comm (x i) r n }
  let inv : (A ⊗[R] M →ₗ[A] A ⊗[R] N) →ₗ[A] A ⊗[R] (M →ₗ[R] N) :=
    { toFun := fun g ↦ ∑ i : Fin m,
        (TensorProduct.AlgebraTensorModule.lTensor A A (sr i)) (g (1 ⊗ₜ[R] e i))
      map_add' := fun g₁ g₂ ↦ by
        simp_rw [LinearMap.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun a g ↦ by
        simp_rw [LinearMap.smul_apply, map_smul, ← Finset.smul_sum]; rfl }
  have hexpand (x : M) : x = ∑ i : Fin m, x i • e i := by
    funext j
    change x j = (∑ i : Fin m, x i • Pi.single i (1 : R)) j
    rw [Finset.sum_apply]
    simp [Pi.single_apply]
  refine Function.bijective_iff_has_inverse.mpr ⟨inv, ?_, ?_⟩
  · intro t
    induction t using TensorProduct.inductionOn with
    | tmul a f =>
      change ∑ i : Fin m,
        (TensorProduct.AlgebraTensorModule.lTensor A A (sr i))
          (a • ((1 : A) ⊗ₜ[R] f (e i))) = a ⊗ₜ[R] f
      have hf : ∑ i : Fin m, sr i (f (e i)) = f := LinearMap.ext fun x ↦ by
        rw [LinearMap.sum_apply]
        change ∑ i : Fin m, x i • f (e i) = f x
        conv_rhs => rw [hexpand x, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul]
      simp_rw [map_smul, TensorProduct.AlgebraTensorModule.lTensor_tmul]
      rw [← Finset.smul_sum, ← TensorProduct.tmul_sum, hf, TensorProduct.smul_tmul',
        smul_eq_mul, mul_one]
    | add x y ihx ihy => rw [map_add, map_add, ihx, ihy]
  · intro g
    apply TensorProduct.AlgebraTensorModule.ext
    intro b x
    have hlin (u : A ⊗[R] (M →ₗ[R] N)) :
        homBaseChangeMap (R := R) A M N u (b ⊗ₜ[R] x) =
          b • homBaseChangeMap (R := R) A M N u (1 ⊗ₜ[R] x) := by
      rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hlin, show b ⊗ₜ[R] x = b • ((1 : A) ⊗ₜ[R] x) by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul]
    congr 1
    change homBaseChangeMap (R := R) A M N
      (∑ i : Fin m, (TensorProduct.AlgebraTensorModule.lTensor A A (sr i)) (g (1 ⊗ₜ[R] e i)))
      (1 ⊗ₜ[R] x) = g (1 ⊗ₜ[R] x)
    rw [map_sum, LinearMap.sum_apply]
    conv_rhs => rw [hexpand x, TensorProduct.tmul_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hterm (u : A ⊗[R] N) :
        homBaseChangeMap (R := R) A M N
          (TensorProduct.AlgebraTensorModule.lTensor A A (sr i) u) (1 ⊗ₜ[R] x) = x i • u := by
      induction u using TensorProduct.inductionOn with
      | tmul a n =>
        rw [TensorProduct.AlgebraTensorModule.lTensor_tmul, homBaseChangeMap_tmul]
        change a • ((1 : A) ⊗ₜ[R] (x i • n)) = x i • (a ⊗ₜ[R] n)
        rw [TensorProduct.tmul_smul, smul_comm a (x i), TensorProduct.smul_tmul',
          smul_eq_mul, mul_one]
      | add u₁ u₂ ih₁ ih₂ =>
        rw [map_add, map_add, LinearMap.add_apply, ih₁, ih₂, smul_add]
    rw [hterm]
    conv_rhs => rw [TensorProduct.tmul_smul, ← algebraMap_smul A (x i), map_smul, algebraMap_smul]

private lemma bijective_homBaseChangeMap {A : Type u'} [CommRing A] [Algebra R A]
    [Module.Flat R A] [IsNoetherianRing R]
    (M N : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M]
    [AddCommGroup N] [Module R N] :
    Function.Bijective (homBaseChangeMap (R := R) A M N) := by
  obtain ⟨m, f₀, hf₀⟩ := Module.Finite.exists_fin (R := R) (M := M)
  let P₀ := Fin m → R
  let p : P₀ →ₗ[R] M := Fintype.linearCombination R f₀
  have hp : Function.Surjective p := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, hf₀]
  have : IsNoetherian R P₀ := isNoetherian_of_isNoetherianRing_of_finite R P₀
  have : Module.Finite R (LinearMap.ker p) :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
  obtain ⟨k, g₀, hg₀⟩ := Module.Finite.exists_fin (R := R) (M := LinearMap.ker p)
  let P₁ := Fin k → R
  let q : P₁ →ₗ[R] P₀ := (LinearMap.ker p).subtype.comp (Fintype.linearCombination R g₀)
  have hqp : Function.Exact q p := fun x ↦ by
    constructor
    · intro hx
      have hsurj : Function.Surjective (Fintype.linearCombination R g₀) := by
        rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, hg₀]
      obtain ⟨y, hy⟩ := hsurj ⟨x, hx⟩
      exact ⟨y, congrArg Subtype.val hy⟩
    · rintro ⟨y, rfl⟩
      exact (Fintype.linearCombination R g₀ y).property
  let ΦM := homBaseChangeMap (R := R) A M N
  let Φ₀ := homBaseChangeMap (R := R) A P₀ N
  let Φ₁ := homBaseChangeMap (R := R) A P₁ N
  have hΦ₀ : Function.Bijective Φ₀ := bijective_homBaseChangeMap_fin m N
  have hΦ₁ : Function.Bijective Φ₁ := bijective_homBaseChangeMap_fin k N
  let pre_p : (M →ₗ[R] N) →ₗ[R] (P₀ →ₗ[R] N) := p.lcomp R N
  let pre_q : (P₀ →ₗ[R] N) →ₗ[R] (P₁ →ₗ[R] N) := q.lcomp R N
  have hpre_p_inj : Function.Injective pre_p := fun f₁ f₂ h ↦ LinearMap.ext fun y ↦ by
    obtain ⟨x, rfl⟩ := hp y
    exact LinearMap.congr_fun h x
  have hpre_ex : Function.Exact pre_p pre_q := fun f ↦ by
    constructor
    · intro hf
      have hker : LinearMap.ker p ≤ LinearMap.ker f := fun x hx ↦ by
        obtain ⟨y, rfl⟩ := (hqp x).mp hx
        exact LinearMap.congr_fun hf y
      let f' : M →ₗ[R] N := (Submodule.liftQ (LinearMap.ker p) f hker).comp
        (p.quotKerEquivOfSurjective hp).symm.toLinearMap
      refine ⟨f', LinearMap.ext fun x ↦ ?_⟩
      change Submodule.liftQ (LinearMap.ker p) f hker
        ((p.quotKerEquivOfSurjective hp).symm (p x)) = f x
      have hmk : (p.quotKerEquivOfSurjective hp).symm (p x) = Submodule.Quotient.mk x := by
        apply (p.quotKerEquivOfSurjective hp).injective
        simp
      rw [hmk, Submodule.liftQ_apply]
    · rintro ⟨f', rfl⟩
      exact LinearMap.ext fun x ↦ by
        change f' (p (q x)) = 0
        rw [hqp.apply_apply_eq_zero, map_zero]
  let lpre_p := TensorProduct.AlgebraTensorModule.lTensor A A pre_p
  let lpre_q := TensorProduct.AlgebraTensorModule.lTensor A A pre_q
  have hlpre_p_inj : Function.Injective lpre_p :=
    Module.Flat.lTensor_preserves_injective_linearMap pre_p hpre_p_inj
  have hlpre_ex : Function.Exact lpre_p lpre_q := Module.Flat.lTensor_exact A hpre_ex
  let bpre_p : (A ⊗[R] M →ₗ[A] A ⊗[R] N) →ₗ[A] (A ⊗[R] P₀ →ₗ[A] A ⊗[R] N) :=
    (p.baseChange A).lcomp A (A ⊗[R] N)
  let bpre_q : (A ⊗[R] P₀ →ₗ[A] A ⊗[R] N) →ₗ[A] (A ⊗[R] P₁ →ₗ[A] A ⊗[R] N) :=
    (q.baseChange A).lcomp A (A ⊗[R] N)
  have hcomm_p : bpre_p.comp ΦM = Φ₀.comp lpre_p :=
    TensorProduct.AlgebraTensorModule.ext fun a f ↦
      TensorProduct.AlgebraTensorModule.ext fun b x ↦ by
        simp [ΦM, Φ₀, bpre_p, lpre_p, pre_p, homBaseChangeMap_tmul, LinearMap.baseChange_tmul]
  have hcomm_q : bpre_q.comp Φ₀ = Φ₁.comp lpre_q :=
    TensorProduct.AlgebraTensorModule.ext fun a f ↦
      TensorProduct.AlgebraTensorModule.ext fun b x ↦ by
        simp [Φ₀, Φ₁, bpre_q, lpre_q, pre_q, homBaseChangeMap_tmul, LinearMap.baseChange_tmul]
  have hb_surj : Function.Surjective (p.baseChange A) := LinearMap.lTensor_surjective A hp
  have hb_ex : Function.Exact (q.baseChange A) (p.baseChange A) :=
    Module.Flat.lTensor_exact A hqp
  refine ⟨fun x₁ x₂ h ↦ hlpre_p_inj <| hΦ₀.1 ?_, fun g ↦ ?_⟩
  · have h1 := LinearMap.congr_fun hcomm_p x₁
    have h2 := LinearMap.congr_fun hcomm_p x₂
    simp only [LinearMap.comp_apply] at h1 h2
    rw [← h1, ← h2, h]
  · obtain ⟨t₀, ht₀⟩ := hΦ₀.2 (bpre_p g)
    have hq0 : lpre_q t₀ = 0 := by
      apply hΦ₁.1
      rw [map_zero]
      have hcomm := LinearMap.congr_fun hcomm_q t₀
      simp only [LinearMap.comp_apply] at hcomm
      rw [← hcomm, ht₀]
      exact TensorProduct.AlgebraTensorModule.ext fun b x ↦ by
        change g (p.baseChange A (q.baseChange A (b ⊗ₜ[R] x))) = 0
        rw [hb_ex.apply_apply_eq_zero, map_zero]
    obtain ⟨t, rfl⟩ := (hlpre_ex t₀).mp hq0
    refine ⟨t, LinearMap.ext fun x ↦ ?_⟩
    obtain ⟨y, rfl⟩ := hb_surj x
    have hcomm := LinearMap.congr_fun hcomm_p t
    simp only [LinearMap.comp_apply] at hcomm
    exact LinearMap.congr_fun (hcomm.trans ht₀) y

/-- Over a Noetherian ring `R`, for any flat `R`-algebra `A`, finitely generated `R`-module `M`,
and arbitrary `R`-module `N`, `baseChangeExtMap A M N i` is surjective in every degree `i`. -/
theorem surjective_baseChangeExtMap {A : Type u'} [CommRing A] [Algebra R A]
    [IsNoetherianRing R] [Module.Flat R A] [Small.{v} R]
    (M N : ModuleCat.{v} R) [Module.Finite R M] (i : ℕ) :
    Function.Surjective (baseChangeExtMap A M N i) := by
  let F := baseChangeFunctor.{u, u', v} (R := R) A
  induction i generalizing M with
  | zero =>
    let e₀ : Ext.{v} M N 0 ≃ₗ[R] (M →ₗ[R] N) := Ext.linearEquiv₀.trans ModuleCat.homLinearEquiv
    let eA : Ext.{max u' v} (F.obj M) (F.obj N) 0 ≃ₗ[A] (A ⊗[R] M →ₗ[A] A ⊗[R] N) :=
      Ext.linearEquiv₀.trans ModuleCat.homLinearEquiv
    have hcomp : eA.toLinearMap.comp (baseChangeExtMap A M N 0) =
        (homBaseChangeMap (R := R) A M N).comp
          (TensorProduct.AlgebraTensorModule.lTensor A A e₀.toLinearMap) := by
      apply TensorProduct.AlgebraTensorModule.ext
      intro a x
      obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective M N).2 x
      rw [LinearMap.comp_apply, LinearMap.comp_apply,
        TensorProduct.AlgebraTensorModule.lTensor_tmul, baseChangeExtMap_tmul,
        homBaseChangeMap_tmul, map_smul, Ext.mapExactFunctor_mk₀]
      congr 1
      have hfR : Ext.linearEquiv₀ (R := R) (Ext.mk₀ f) = f :=
        (Ext.mk₀_bijective M N).1 (Ext.mk₀_linearEquiv₀_apply (R := R) (Ext.mk₀ f))
      have hfA : Ext.linearEquiv₀ (R := A) (Ext.mk₀ (F.map f)) = F.map f :=
        (Ext.mk₀_bijective (F.obj M) (F.obj N)).1
          (Ext.mk₀_linearEquiv₀_apply (R := A) (Ext.mk₀ (F.map f)))
      simp only [eA, e₀, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply]
      rw [hfR, hfA]
      rfl
    have hsurj_comp : Function.Surjective (eA ∘ baseChangeExtMap A M N 0) := by
      have h : Function.Surjective (eA.toLinearMap.comp (baseChangeExtMap A M N 0)) := by
        rw [hcomp]
        exact (bijective_homBaseChangeMap (R := R) (A := A) M N).2.comp
          (LinearMap.lTensor_surjective A e₀.surjective)
      exact h
    exact (Function.Surjective.of_comp_iff' eA.bijective _).mp hsurj_comp
  | succ i ih =>
    obtain ⟨P, _, _, _, _, g, surjg⟩ := Module.exists_finite_presentation R M
    let T := g.shortComplexKer
    have hT : T.ShortExact := LinearMap.shortExact_shortComplexKer surjg
    have hprojP : Projective T.X₂ := ModuleCat.projective_of_categoryTheory_projective T.X₂
    have : IsNoetherian R P := isNoetherian_of_isNoetherianRing_of_finite R P
    have : Module.Finite R T.X₁ := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
    let TA := T.map F
    have hTA : TA.ShortExact := hT.map_of_exact F
    have hprojPA : Projective TA.X₂ := projective_baseChangeFunctor_obj_of_free A T.X₂
    intro y
    have hsubPA : Subsingleton (Ext.{max u' v} TA.X₂ (F.obj N) (i + 1)) :=
      Ext.subsingleton_of_projective TA.X₂ (F.obj N) i
    obtain ⟨xA, hxA⟩ := Ext.contravariant_sequence_exact₃ hTA (F.obj N) y
      (Subsingleton.elim _ _) (add_comm 1 i)
    obtain ⟨t, ht⟩ := ih T.X₁ xA
    let β : Ext.{v} T.X₁ N i →ₗ[R] Ext.{v} M N (i + 1) :=
      Ext.precompOfLinear hT.extClass R N (add_comm 1 i)
    refine ⟨TensorProduct.AlgebraTensorModule.lTensor A A β t, ?_⟩
    rw [← hxA, ← ht]
    clear hxA ht y xA
    induction t using TensorProduct.inductionOn with
    | tmul a x =>
      simp only [TensorProduct.AlgebraTensorModule.lTensor_tmul, baseChangeExtMap_tmul, β]
      change a • (hT.extClass.comp x (add_comm 1 i)).mapExactFunctor F =
        hTA.extClass.comp (a • x.mapExactFunctor F) (add_comm 1 i)
      rw [Ext.comp_smul (R := A), Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass]
    | add t₁ t₂ ih₁ ih₂ =>
      rw [map_add, map_add, map_add, Ext.comp_add, ih₁, ih₂]

/-- Flat base change preserves vanishing of `Ext` for a finitely generated source module over a
Noetherian ring. -/
theorem subsingleton_ext_baseChange_of_subsingleton {A : Type u'} [CommRing A] [Algebra R A]
    [IsNoetherianRing R] [Module.Flat R A] [Small.{v} R]
    (M N : ModuleCat.{v} R) [Module.Finite R M] (i : ℕ)
    (hExt : Subsingleton (Ext.{v} M N i)) :
    Subsingleton (Ext.{max u' v} (ModuleCat.of A (A ⊗[R] M)) (ModuleCat.of A (A ⊗[R] N)) i) := by
  have : Subsingleton (A ⊗[R] Ext.{v} M N i) := inferInstance
  exact (surjective_baseChangeExtMap (A := A) M N i).subsingleton

end FlatBaseChange

end PaperLib
