module

public import TauCeti.AlgebraicTopology.Homotopy.SingularSet
public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.WeakHomotopyEquivalence
public import TauCeti.AlgebraicTopology.SimplicialSet.Factorization
public import TauCeti.AlgebraicTopology.SimplicialSet.Fiber
public import TauCeti.AlgebraicTopology.SimplicialSet.KanComplex.HomotopyGroup
public import TauCeti.AlgebraicTopology.SimplicialSet.PrismRealization
public import TauCeti.AlgebraicTopology.SimplicialSet.Realization.PiZero
public import TauCeti.AlgebraicTopology.SimplicialSet.TrivialFibration
public import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence

import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
import TauCeti.AlgebraicTopology.SimplicialSet.StdSimplex

/-!
# Combinatorial Whitehead Theorem for Kan Complexes and Singular Realization Bridges

This module establishes the combinatorial Whitehead theorem for Kan complexes and the two basic
bridges between `SSet.IsWeakHomotopyEquivalence` and `ContinuousMap.IsWeakHomotopyEquivalence`:

1. `SSet.isWeakHomotopyEquivalence_of_bijective_π`: a morphism `f : K ⟶ L` between Kan complexes
   that induces bijections on `π₀` and on every positive homotopy group `KanComplex.π (n + 1)` at
   every base vertex is an `SSet.IsWeakHomotopyEquivalence`.
2. `SSet.isWeakHomotopyEquivalence_toSSet_map`: `TopCat.toSSet` maps weak homotopy equivalences of
   topological spaces to weak homotopy equivalences of simplicial sets.
3. `SSet.isWeakHomotopyEquivalence_toTop_map_of_kanComplex`: for Kan complexes `K` and `L`, every
   `SSet.IsWeakHomotopyEquivalence f : K ⟶ L` realizes to a weak homotopy equivalence
   `(SSet.toTop.map f).hom`.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MorphismProperty
  HomotopicalAlgebra
open scoped Simplicial

namespace SSet

open modelCategoryQuillen

/-! ### 1. Cylinder and box lifting helpers for Kan fibrations -/

section CylinderLifting

private lemma hom_app_eq {X Y : SSet.{u}} {f g : X ⟶ Y} (h : f = g) {m} (x : X.obj m) :
    f.app m x = g.app m x := by
  subst h; rfl

private lemma ite_true_of {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by
  split_ifs; rfl

private lemma ite_false_of {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by
  split_ifs; rfl

private lemma bijective_π_map_congr {X Y : SSet.{u}} {n : ℕ} (f : X ⟶ Y) {x : X _⦋0⦌}
    {y₁ y₂ : Y _⦋0⦌} (h₁ : f.app _ x = y₁) (h₂ : f.app _ x = y₂)
    (h : Function.Bijective (KanComplex.π.map (n := n) f h₁)) :
    Function.Bijective (KanComplex.π.map (n := n) f h₂) := by
  subst h₁; subst h₂; exact h

private lemma stdSimplex_ext_asOrderHom {k : ℕ} {m : SimplexCategoryᵒᵖ}
    {s t : (Δ[k] : SSet.{u}).obj m}
    (h : ∀ j : Fin (m.unop.len + 1), stdSimplex.asOrderHom s j = stdSimplex.asOrderHom t j) :
    s = t :=
  stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext h)))

private lemma stdSimplex_δ_one_eq_const_zero :
    (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
      const (stdSimplex.obj₀Equiv.{u}.symm 0) := by
  apply yonedaEquiv.injective
  refine stdSimplex.ext _ _ fun j ↦ ?_
  fin_cases j; rfl

private lemma stdSimplex_δ_zero_eq_const_one :
    (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
      const (stdSimplex.obj₀Equiv.{u}.symm 1) := by
  apply yonedaEquiv.injective
  refine stdSimplex.ext _ _ fun j ↦ ?_
  fin_cases j; rfl

private lemma mem_boundary_const_one {X : SSet.{u}} {m : SimplexCategoryᵒᵖ} (e : Fin 2)
    (x : X.obj m) :
    (const (stdSimplex.obj₀Equiv.{u}.symm e)).app m x ∈
      (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj m := by
  change ¬ Function.Surjective
    (stdSimplex.asOrderHom ((const (stdSimplex.obj₀Equiv.{u}.symm e)).app m x))
  intro hsurj
  fin_cases e
  · obtain ⟨t, ht⟩ := hsurj 1
    exact Fin.zero_ne_one ht
  · obtain ⟨t, ht⟩ := hsurj 0
    exact Fin.zero_ne_one ht.symm

private def emptyTensorTo {X Y E : SSet.{u}} :
    ((⊥ : X.Subcomplex) : SSet.{u}) ⊗ Y ⟶ E where
  app _ := TypeCat.ofHom fun p ↦ False.elim p.1.property
  naturality _ _ _ := by ext p; exact False.elim p.1.property

private lemma emptyTensor_hom_ext {X Y E : SSet.{u}}
    (f g : ((⊥ : X.Subcomplex) : SSet.{u}) ⊗ Y ⟶ E) : f = g := by
  ext _ p; exact False.elim p.1.property

private lemma mem_horn_one_vertex (k : Fin 2) :
    stdSimplex.obj₀Equiv.{u}.symm k ∈
      (Λ[1, k] : (Δ[1] : SSet.{u}).Subcomplex).obj (Opposite.op ⦋0⦌) := by
  have h := SSet.horn_one_ι_eq_const.{u} k
  have hx : ∃ x : (Λ[1, k] : SSet.{u}) _⦋0⦌, Λ[1, k].ι.app (Opposite.op ⦋0⦌) x =
      stdSimplex.obj₀Equiv.{u}.symm k := by
    let j : Fin 2 := if k = 0 then 1 else 0
    have hj : j ≠ k := by fin_cases k <;> simp [j]
    refine ⟨(horn.ι k j hj).app _ (stdSimplex.obj₀Equiv.symm 0), ?_⟩
    simpa [const_app] using hom_app_eq h ((horn.ι k j hj).app _ (stdSimplex.obj₀Equiv.symm 0))
  rcases hx with ⟨⟨v, hv⟩, hveq⟩
  exact hveq ▸ hv

private lemma whiskerLeft_horn_one_zero (X : SSet.{u}) :
    X ◁ Λ[1, 0].ι = fst X (Λ[1, 0] : SSet.{u}) ≫ ι₀ := by
  refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
  simp [horn_one_ι_eq_const, comp_const]

private lemma whiskerLeft_horn_one_one (X : SSet.{u}) :
    X ◁ Λ[1, 1].ι = fst X (Λ[1, 1] : SSet.{u}) ≫ ι₁ := by
  refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
  simp [horn_one_ι_eq_const, comp_const]

private lemma lift_unionProd_horn_one_zero {X E B : SSet.{u}} {p : E ⟶ B} [Fibration p]
    (S : X.Subcomplex) (f : X ⟶ E) (g : (S : SSet.{u}) ⊗ Δ[1] ⟶ E) (b : X ⊗ Δ[1] ⟶ B)
    (hfg : S.ι ≫ f = ι₀ ≫ g) (hf : f ≫ p = ι₀ ≫ b) (hg : g ≫ p = S.ι ▷ Δ[1] ≫ b) :
    ∃ H : X ⊗ Δ[1] ⟶ E, ι₀ ≫ H = f ∧ S.ι ▷ Δ[1] ≫ H = g ∧ H ≫ p = b := by
  have hpush := Subcomplex.unionProd.isPushout S (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex)
  have hcompat : (S.ι ▷ (Λ[1, 0] : SSet.{u})) ≫ (fst X _ ≫ f) =
      ((S : SSet.{u}) ◁ Λ[1, 0].ι) ≫ g := by
    rw [whiskerRight_fst_assoc, whiskerLeft_horn_one_zero, Category.assoc, hfg]
  let φ : (S.unionProd Λ[1, 0] : SSet.{u}) ⟶ E := hpush.desc (fst X _ ≫ f) g hcompat
  have hsq : CommSq φ (S.unionProd Λ[1, 0]).ι p b := ⟨hpush.hom_ext
    (by
      rw [hpush.inl_desc_assoc, Category.assoc, hf, ← Category.assoc, ← whiskerLeft_horn_one_zero]
      simp)
    (by rw [hpush.inr_desc_assoc, hg]; simp)⟩
  have han : anodyneExtensions (S.unionProd Λ[1, 0]).ι :=
    anodyneExtensions_unionProd_ι S Λ[1, 0] (.horn_ι 0)
  have := han p (mem_fibrations p)
  refine ⟨hsq.lift, ?_, ?_, hsq.fac_right⟩
  · let j₀ : X ⟶ X ⊗ (Λ[1, 0] : SSet.{u}) :=
      lift (𝟙 X) (const ⟨stdSimplex.obj₀Equiv.symm 0, mem_horn_one_vertex 0⟩)
    have hj₀ : j₀ ≫ X ◁ Λ[1, 0].ι = ι₀ := by
      refine CartesianMonoidalCategory.hom_ext _ _ (by simp [j₀]) ?_
      simp [j₀, horn_one_ι_eq_const, comp_const]
    calc ι₀ ≫ hsq.lift
        = j₀ ≫ (X ◁ Λ[1, 0].ι) ≫ hsq.lift := by rw [← Category.assoc, hj₀]
      _ = j₀ ≫ Subcomplex.unionProd.ι₁ S Λ[1, 0] ≫ (S.unionProd Λ[1, 0]).ι ≫ hsq.lift := by
          rw [Subcomplex.unionProd.ι₁_ι_assoc]
      _ = j₀ ≫ Subcomplex.unionProd.ι₁ S Λ[1, 0] ≫ φ := by rw [hsq.fac_left]
      _ = j₀ ≫ fst X _ ≫ f := by rw [hpush.inl_desc]
      _ = f := by simp [j₀]
  · calc S.ι ▷ Δ[1] ≫ hsq.lift
        = Subcomplex.unionProd.ι₂ S Λ[1, 0] ≫ (S.unionProd Λ[1, 0]).ι ≫ hsq.lift := by
          rw [Subcomplex.unionProd.ι₂_ι_assoc]
      _ = Subcomplex.unionProd.ι₂ S Λ[1, 0] ≫ φ := by rw [hsq.fac_left]
      _ = g := hpush.inr_desc _ _ _

private lemma lift_unionProd_horn_one_one {X E B : SSet.{u}} {p : E ⟶ B} [Fibration p]
    (S : X.Subcomplex) (f : X ⟶ E) (g : (S : SSet.{u}) ⊗ Δ[1] ⟶ E) (b : X ⊗ Δ[1] ⟶ B)
    (hfg : S.ι ≫ f = ι₁ ≫ g) (hf : f ≫ p = ι₁ ≫ b) (hg : g ≫ p = S.ι ▷ Δ[1] ≫ b) :
    ∃ H : X ⊗ Δ[1] ⟶ E, ι₁ ≫ H = f ∧ S.ι ▷ Δ[1] ≫ H = g ∧ H ≫ p = b := by
  have hpush := Subcomplex.unionProd.isPushout S (Λ[1, 1] : (Δ[1] : SSet.{u}).Subcomplex)
  have hcompat : (S.ι ▷ (Λ[1, 1] : SSet.{u})) ≫ (fst X _ ≫ f) =
      ((S : SSet.{u}) ◁ Λ[1, 1].ι) ≫ g := by
    rw [whiskerRight_fst_assoc, whiskerLeft_horn_one_one, Category.assoc, hfg]
  let φ : (S.unionProd Λ[1, 1] : SSet.{u}) ⟶ E := hpush.desc (fst X _ ≫ f) g hcompat
  have hsq : CommSq φ (S.unionProd Λ[1, 1]).ι p b := ⟨hpush.hom_ext
    (by
      rw [hpush.inl_desc_assoc, Category.assoc, hf, ← Category.assoc, ← whiskerLeft_horn_one_one]
      simp)
    (by rw [hpush.inr_desc_assoc, hg]; simp)⟩
  have han : anodyneExtensions (S.unionProd Λ[1, 1]).ι :=
    anodyneExtensions_unionProd_ι S Λ[1, 1] (.horn_ι 1)
  have := han p (mem_fibrations p)
  refine ⟨hsq.lift, ?_, ?_, hsq.fac_right⟩
  · let j₁ : X ⟶ X ⊗ (Λ[1, 1] : SSet.{u}) :=
      lift (𝟙 X) (const ⟨stdSimplex.obj₀Equiv.symm 1, mem_horn_one_vertex 1⟩)
    have hj₁ : j₁ ≫ X ◁ Λ[1, 1].ι = ι₁ := by
      refine CartesianMonoidalCategory.hom_ext _ _ (by simp [j₁]) ?_
      simp [j₁, horn_one_ι_eq_const, comp_const]
    calc ι₁ ≫ hsq.lift
        = j₁ ≫ (X ◁ Λ[1, 1].ι) ≫ hsq.lift := by rw [← Category.assoc, hj₁]
      _ = j₁ ≫ Subcomplex.unionProd.ι₁ S Λ[1, 1] ≫ (S.unionProd Λ[1, 1]).ι ≫ hsq.lift := by
          rw [Subcomplex.unionProd.ι₁_ι_assoc]
      _ = j₁ ≫ Subcomplex.unionProd.ι₁ S Λ[1, 1] ≫ φ := by rw [hsq.fac_left]
      _ = j₁ ≫ fst X _ ≫ f := by rw [hpush.inl_desc]
      _ = f := by simp [j₁]
  · calc S.ι ▷ Δ[1] ≫ hsq.lift
        = Subcomplex.unionProd.ι₂ S Λ[1, 1] ≫ (S.unionProd Λ[1, 1]).ι ≫ hsq.lift := by
          rw [Subcomplex.unionProd.ι₂_ι_assoc]
      _ = Subcomplex.unionProd.ι₂ S Λ[1, 1] ≫ φ := by rw [hsq.fac_left]
      _ = g := hpush.inr_desc _ _ _

private lemma boundary_one_simplex_const {m : SimplexCategoryᵒᵖ}
    (s : (∂Δ[1] : SSet.{u}).obj m) (t : Fin (m.unop.len + 1)) :
    stdSimplex.asOrderHom s.val t = stdSimplex.asOrderHom s.val 0 := by
  have hns : ¬ Function.Surjective (stdSimplex.asOrderHom s.val) := s.property
  have hex : ∃ j : Fin 2, ∀ k : Fin (m.unop.len + 1), stdSimplex.asOrderHom s.val k ≠ j := by
    by_contra! h
    exact hns h
  rcases hex with ⟨j, hj⟩
  have hst := hj t
  have hs0 := hj 0
  fin_cases j <;>
    (have := stdSimplex.asOrderHom s.val t; have := stdSimplex.asOrderHom s.val 0; omega)

/-- Glue two morphisms `f₀, f₁ : X ⟶ Y` along the two endpoints of `∂Δ[1]` into a morphism
`X ⊗ ∂Δ[1] ⟶ Y`. -/
private def tensorBoundaryOneDesc {X Y : SSet.{u}} (f₀ f₁ : X ⟶ Y) :
    X ⊗ (∂Δ[1] : SSet.{u}) ⟶ Y where
  app m := TypeCat.ofHom fun p ↦
    if stdSimplex.asOrderHom p.2.val 0 = 0 then f₀.app m p.1 else f₁.app m p.1
  naturality m n φ := by
    ext ⟨x, s⟩
    change (if stdSimplex.asOrderHom s.val (φ.unop.toOrderHom 0) = 0 then f₀.app n (X.map φ x)
      else f₁.app n (X.map φ x)) =
      Y.map φ (if stdSimplex.asOrderHom s.val 0 = 0 then f₀.app m x else f₁.app m x)
    have hconst : stdSimplex.asOrderHom s.val (φ.unop.toOrderHom 0) =
        stdSimplex.asOrderHom s.val 0 :=
      boundary_one_simplex_const s _
    rw [hconst]
    split_ifs
    · exact NatTrans.naturality_apply f₀ φ x
    · exact NatTrans.naturality_apply f₁ φ x

private lemma comp_tensorBoundaryOneDesc {W X Y : SSet.{u}} (u : W ⟶ X) (f₀ f₁ : X ⟶ Y) :
    (u ▷ (∂Δ[1] : SSet.{u})) ≫ tensorBoundaryOneDesc f₀ f₁ =
      tensorBoundaryOneDesc (u ≫ f₀) (u ≫ f₁) := by
  ext m ⟨w, s⟩
  change (if stdSimplex.asOrderHom s.val 0 =
      0 then f₀.app m (u.app m w) else f₁.app m (u.app m w)) =
    if stdSimplex.asOrderHom s.val 0 = 0 then f₀.app m (u.app m w) else f₁.app m (u.app m w)
  rfl

private lemma tensorBoundaryOneDesc_const {X Y : SSet.{u}} (f : X ⟶ Y) :
    tensorBoundaryOneDesc f f = fst X _ ≫ f := by
  ext m ⟨x, s⟩
  change (if stdSimplex.asOrderHom s.val 0 = 0 then f.app m x else f.app m x) = f.app m x
  split_ifs <;> rfl

/-- Strong deformation retraction of an anodyne extension `i : K ⟶ E` between Kan complexes. -/
private lemma anodyne_strongDeformationRetract {K E : SSet.{u}} [KanComplex K] [KanComplex E]
    (i : K ⟶ E) (hi : anodyneExtensions i) :
    ∃ (r : E ⟶ K) (H : E ⊗ Δ[1] ⟶ E),
      i ≫ r = 𝟙 K ∧ ι₀ ≫ H = r ≫ i ∧ ι₁ ≫ H = 𝟙 E ∧ i ▷ Δ[1] ≫ H = fst K Δ[1] ≫ i := by
  have := hi (terminal.from K) (mem_fibrations _)
  have sqr : CommSq (𝟙 K) i (terminal.from K) (terminal.from E) := ⟨terminal.hom_ext _ _⟩
  let r : E ⟶ K := sqr.lift
  have hir : i ≫ r = 𝟙 K := sqr.fac_left
  let P := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i ∂Δ[1].ι
  have hP : anodyneExtensions P.ι := anodyneExtensions_pushoutObjObjι' P hi
  have hcompat : (i ▷ (∂Δ[1] : SSet.{u})) ≫ tensorBoundaryOneDesc (r ≫ i) (𝟙 E) =
      (K ◁ ∂Δ[1].ι) ≫ fst K Δ[1] ≫ i := by
    rw [comp_tensorBoundaryOneDesc, reassoc_of% hir, Category.comp_id,
      tensorBoundaryOneDesc_const, whiskerLeft_fst_assoc]
  let φ : P.pt ⟶ E := P.isPushout.desc (tensorBoundaryOneDesc (r ≫ i) (𝟙 E))
    (fst K Δ[1] ≫ i) hcompat
  have sqH : CommSq φ P.ι (terminal.from E) (terminal.from (E ⊗ Δ[1])) := ⟨terminal.hom_ext _ _⟩
  have := hP (terminal.from E) (mem_fibrations _)
  have hPinl : P.inl ≫ P.ι = E ◁ ∂Δ[1].ι := P.inl_ι
  have hPinr : P.inr ≫ P.ι = i ▷ Δ[1] := P.inr_ι
  let pt0 : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  refine ⟨r, sqH.lift, hir, ?_, ?_, ?_⟩
  · let v₀ : (∂Δ[1] : SSet.{u}) _⦋0⦌ :=
      ⟨stdSimplex.obj₀Equiv.symm 0, mem_boundary_const_one 0 pt0⟩
    let k₀ : E ⟶ E ⊗ (∂Δ[1] : SSet.{u}) := lift (𝟙 E) (const v₀)
    have hk₀ : k₀ ≫ E ◁ ∂Δ[1].ι = ι₀ := by
      refine CartesianMonoidalCategory.hom_ext _ _ (by simp [k₀]) ?_
      ext m e
      exact stdSimplex_ext_asOrderHom fun _ ↦ rfl
    have hk₀_fac : k₀ ≫ tensorBoundaryOneDesc (r ≫ i) (𝟙 E) = r ≫ i := by
      ext m e
      change (if (0 : Fin 2) = 0 then (r ≫ i).app m e else e) = (r ≫ i).app m e
      rfl
    calc ι₀ ≫ sqH.lift
        = k₀ ≫ (E ◁ ∂Δ[1].ι) ≫ sqH.lift := by rw [← Category.assoc, hk₀]
      _ = k₀ ≫ P.inl ≫ P.ι ≫ sqH.lift := by rw [← reassoc_of% hPinl]
      _ = k₀ ≫ P.inl ≫ φ := by rw [sqH.fac_left]
      _ = k₀ ≫ tensorBoundaryOneDesc (r ≫ i) (𝟙 E) := by rw [P.isPushout.inl_desc]
      _ = r ≫ i := hk₀_fac
  · let v₁ : (∂Δ[1] : SSet.{u}) _⦋0⦌ :=
      ⟨stdSimplex.obj₀Equiv.symm 1, mem_boundary_const_one 1 pt0⟩
    let k₁ : E ⟶ E ⊗ (∂Δ[1] : SSet.{u}) := lift (𝟙 E) (const v₁)
    have hk₁ : k₁ ≫ E ◁ ∂Δ[1].ι = ι₁ := by
      refine CartesianMonoidalCategory.hom_ext _ _ (by simp [k₁]) ?_
      ext m e
      exact stdSimplex_ext_asOrderHom fun _ ↦ rfl
    have hk₁_fac : k₁ ≫ tensorBoundaryOneDesc (r ≫ i) (𝟙 E) = 𝟙 E := by
      ext m e
      change (if (1 : Fin 2) = 0 then (r ≫ i).app m e else e) = e
      rfl
    calc ι₁ ≫ sqH.lift
        = k₁ ≫ (E ◁ ∂Δ[1].ι) ≫ sqH.lift := by rw [← Category.assoc, hk₁]
      _ = k₁ ≫ P.inl ≫ P.ι ≫ sqH.lift := by rw [← reassoc_of% hPinl]
      _ = k₁ ≫ P.inl ≫ φ := by rw [sqH.fac_left]
      _ = k₁ ≫ tensorBoundaryOneDesc (r ≫ i) (𝟙 E) := by rw [P.isPushout.inl_desc]
      _ = 𝟙 E := hk₁_fac
  · calc i ▷ Δ[1] ≫ sqH.lift
        = P.inr ≫ P.ι ≫ sqH.lift := by rw [← reassoc_of% hPinr]
      _ = P.inr ≫ φ := by rw [sqH.fac_left]
      _ = fst K Δ[1] ≫ i := P.isPushout.inr_desc _ _ _

end CylinderLifting

/-! ### 2. Basepoint transport along an edge in a Kan complex -/

section BasepointTransport

/-- A cylinder connecting two pointed `(n + 1)`-simplices `a` at `x₀` and `b` at `x₁` along an edge
`γ : Δ[1] ⟶ X` from `x₀` to `x₁`. -/
private structure EdgeCyl {X : SSet.{u}} {n : ℕ} {x₀ x₁ : X _⦋0⦌}
    (γ : Δ[1] ⟶ X) (a : X.PtSimplex (n + 1) x₀) (b : X.PtSimplex (n + 1) x₁) where
  h : Δ[n + 1] ⊗ Δ[1] ⟶ X
  h₀ : ι₀ ≫ h = a.map
  h₁ : ι₁ ≫ h = b.map
  rel : ∂Δ[n + 1].ι ▷ Δ[1] ≫ h = snd _ _ ≫ γ

private def edgeCyl_postcomp {X Y : SSet.{u}} {n : ℕ} {x₀ x₁ : X _⦋0⦌}
    {γ : Δ[1] ⟶ X} {a : X.PtSimplex (n + 1) x₀} {b : X.PtSimplex (n + 1) x₁}
    (c : EdgeCyl γ a b) (f : X ⟶ Y) :
    EdgeCyl (γ ≫ f)
      (a.comp (.ofSimplex₀ f x₀ (f.app _ x₀) rfl) (by simp))
      (b.comp (.ofSimplex₀ f x₁ (f.app _ x₁) rfl) (by simp)) where
  h := c.h ≫ f
  h₀ := by rw [← Category.assoc, c.h₀]; rfl
  h₁ := by rw [← Category.assoc, c.h₁]; rfl
  rel := by rw [← Category.assoc, c.rel, Category.assoc]

private lemma exists_edgeCyl_of_left {X : SSet.{u}} [KanComplex X] {n : ℕ} {x₀ x₁ : X _⦋0⦌}
    (γ : Δ[1] ⟶ X) (hγ₀ : stdSimplex.δ 1 ≫ γ = const x₀) (hγ₁ : stdSimplex.δ 0 ≫ γ = const x₁)
    (a : X.PtSimplex (n + 1) x₀) :
    ∃ b : X.PtSimplex (n + 1) x₁, Nonempty (EdgeCyl γ a b) := by
  have hcompat : ∂Δ[n + 1].ι ≫ a.map = ι₀ ≫ snd (∂Δ[n + 1] : SSet.{u}) Δ[1] ≫ γ := by
    have hι₀ : ι₀ ≫ snd (∂Δ[n + 1] : SSet.{u}) Δ[1] =
        stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ 1 := by
      ext m s; exact stdSimplex_ext_asOrderHom fun _ ↦ rfl
    rw [a.comm, Subcomplex.ofSimplex_ι, comp_const, ← Category.assoc, hι₀, Category.assoc, hγ₀,
      comp_const]
  obtain ⟨H, h₀, hrel, _⟩ := lift_unionProd_horn_one_zero (p := terminal.from X) ∂Δ[n + 1]
    a.map (snd _ _ ≫ γ) (terminal.from _) hcompat (terminal.hom_ext _ _) (terminal.hom_ext _ _)
  let b : X.PtSimplex (n + 1) x₁ :=
    { map := ι₁ ≫ H
      comm := by
        rw [← Category.assoc, ← ι₁_comp, Category.assoc, hrel, Subcomplex.ofSimplex_ι, comp_const]
        have hι₁ : ι₁ ≫ snd (∂Δ[n + 1] : SSet.{u}) Δ[1] =
            stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ 0 := by
          ext m s; exact stdSimplex_ext_asOrderHom fun _ ↦ rfl
        rw [← Category.assoc, hι₁, Category.assoc, hγ₁, comp_const] }
  exact ⟨b, ⟨⟨H, h₀, rfl, hrel⟩⟩⟩

private lemma exists_edgeCyl_of_right {X : SSet.{u}} [KanComplex X] {n : ℕ} {x₀ x₁ : X _⦋0⦌}
    (γ : Δ[1] ⟶ X) (hγ₀ : stdSimplex.δ 1 ≫ γ = const x₀) (hγ₁ : stdSimplex.δ 0 ≫ γ = const x₁)
    (b : X.PtSimplex (n + 1) x₁) :
    ∃ a : X.PtSimplex (n + 1) x₀, Nonempty (EdgeCyl γ a b) := by
  have hcompat : ∂Δ[n + 1].ι ≫ b.map = ι₁ ≫ snd (∂Δ[n + 1] : SSet.{u}) Δ[1] ≫ γ := by
    have hι₁ : ι₁ ≫ snd (∂Δ[n + 1] : SSet.{u}) Δ[1] =
        stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ 0 := by
      ext m s; exact stdSimplex_ext_asOrderHom fun _ ↦ rfl
    rw [b.comm, Subcomplex.ofSimplex_ι, comp_const, ← Category.assoc, hι₁, Category.assoc, hγ₁,
      comp_const]
  obtain ⟨H, h₁, hrel, _⟩ := lift_unionProd_horn_one_one (p := terminal.from X) ∂Δ[n + 1]
    b.map (snd _ _ ≫ γ) (terminal.from _) hcompat (terminal.hom_ext _ _) (terminal.hom_ext _ _)
  let a : X.PtSimplex (n + 1) x₀ :=
    { map := ι₀ ≫ H
      comm := by
        rw [← Category.assoc, ← ι₀_comp, Category.assoc, hrel, Subcomplex.ofSimplex_ι, comp_const]
        have hι₀ : ι₀ ≫ snd (∂Δ[n + 1] : SSet.{u}) Δ[1] =
            stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ 1 := by
          ext m s; exact stdSimplex_ext_asOrderHom fun _ ↦ rfl
        rw [← Category.assoc, hι₀, Category.assoc, hγ₀, comp_const] }
  exact ⟨a, ⟨⟨H, rfl, h₁, hrel⟩⟩⟩

private lemma horn_one_asOrderHom_eq {m : SimplexCategoryᵒᵖ} {k : Fin 2}
    {t : (Δ[1] : SSet.{u}).obj m} (ht : t ∈ (Λ[1, k] : (Δ[1] : SSet.{u}).Subcomplex).obj m)
    (j : Fin (m.unop.len + 1)) :
    stdSimplex.asOrderHom t j = k := by
  have h0 : t = (const (X := (Λ[1, k] : SSet.{u})) (stdSimplex.obj₀Equiv.{u}.symm k)).app m
      ⟨t, ht⟩ :=
    hom_app_eq (horn_one_ι_eq_const.{u} k) ⟨t, ht⟩
  rw [h0]
  rfl

private lemma edgeCyl_homotopy_right {X : SSet.{u}} [KanComplex X] {n : ℕ} {x₀ x₁ : X _⦋0⦌}
    {γ : Δ[1] ⟶ X} {a a' : X.PtSimplex (n + 1) x₀} {b b' : X.PtSimplex (n + 1) x₁}
    (c : EdgeCyl γ a b) (c' : EdgeCyl γ a' b') (K : a.Homotopy a') :
    Nonempty (b.Homotopy b') := by
  let T : (Δ[1] ⊗ Δ[1] : SSet.{u}).Subcomplex :=
    Subcomplex.unionProd ∂Δ[1] Λ[1, 0]
  have hT : anodyneExtensions T.ι := anodyneExtensions_unionProd_ι ∂Δ[1] Λ[1, 0] (.horn_ι 0)
  let S : (Δ[n + 1] ⊗ (Δ[1] ⊗ Δ[1]) : SSet.{u}).Subcomplex :=
    Subcomplex.unionProd ∂Δ[n + 1] T
  have hS : anodyneExtensions S.ι := anodyneExtensions_unionProd_ι ∂Δ[n + 1] T hT
  have hpushS := Subcomplex.unionProd.isPushout (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex) T
  let ψ : Δ[n + 1] ⊗ (T : SSet.{u}) ⟶ X :=
    { app m := TypeCat.ofHom fun p ↦
        if ∀ j, stdSimplex.asOrderHom p.2.val.2 j = 0 then
          K.h.app m (p.1, p.2.val.1)
        else if stdSimplex.asOrderHom p.2.val.1 0 = 0 then
          c.h.app m (p.1, p.2.val.2)
        else
          c'.h.app m (p.1, p.2.val.2)
      naturality m k φ := by
        ext ⟨u, ⟨⟨s, t⟩, hst⟩⟩
        have hmem := (Subcomplex.mem_unionProd_iff ∂Δ[1] Λ[1, 0] (s, t)).1 hst
        let us : (Δ[n + 1] ⊗ Δ[1] : SSet.{u}).obj m := (u, s)
        let ut : (Δ[n + 1] ⊗ Δ[1] : SSet.{u}).obj m := (u, t)
        let u' : (Δ[n + 1] : SSet.{u}).obj k := (Δ[n + 1] : SSet.{u}).map φ u
        let s' : (Δ[1] : SSet.{u}).obj k := (Δ[1] : SSet.{u}).map φ s
        let t' : (Δ[1] : SSet.{u}).obj k := (Δ[1] : SSet.{u}).map φ t
        change (if ∀ j, stdSimplex.asOrderHom t' j = 0 then K.h.app k (u', s')
          else if stdSimplex.asOrderHom s' 0 = 0 then c.h.app k (u', t')
          else c'.h.app k (u', t')) =
          X.map φ (if ∀ j, stdSimplex.asOrderHom t j = 0 then K.h.app m us
            else if stdSimplex.asOrderHom s 0 = 0 then c.h.app m ut else c'.h.app m ut)
        rcases hmem with ht | hs
        · have ht0 : ∀ j, stdSimplex.asOrderHom t j = 0 := horn_one_asOrderHom_eq ht
          have ht0' : ∀ j, stdSimplex.asOrderHom t' j = 0 := fun j ↦ ht0 _
          rw [ite_true_of ht0', ite_true_of ht0]
          exact NatTrans.naturality_apply K.h φ us
        · have hsconst : ∀ j, stdSimplex.asOrderHom s j = stdSimplex.asOrderHom s 0 :=
            fun j ↦ boundary_one_simplex_const ⟨s, hs⟩ j
          by_cases ht0 : ∀ j, stdSimplex.asOrderHom t j = 0
          · have hst0 : ∀ j, stdSimplex.asOrderHom t' j = 0 := fun j ↦ ht0 _
            rw [ite_true_of hst0, ite_true_of ht0]
            exact NatTrans.naturality_apply K.h φ us
          · by_cases ht0' : ∀ j, stdSimplex.asOrderHom t' j = 0
            · rw [ite_true_of ht0', ite_false_of ht0]
              have hKeq : ∀ (e : Fin 2),
                  (∀ j, stdSimplex.asOrderHom s' j = e) →
                  K.h.app k (u', s') =
                    (if e = 0 then c.h.app k (u', t') else c'.h.app k (u', t')) := by
                intro e hs'
                have ht0'' : t' = (const (stdSimplex.obj₀Equiv.symm 0)).app k u' :=
                  stdSimplex_ext_asOrderHom ht0'
                fin_cases e
                · have hs0 : s' = (const (stdSimplex.obj₀Equiv.symm 0)).app k u' :=
                    stdSimplex_ext_asOrderHom hs'
                  have hK0 : K.h.app k (u', (const (stdSimplex.obj₀Equiv.symm 0)).app k u') =
                      a.map.app k u' := hom_app_eq K.h₀ u'
                  have hc0 : c.h.app k (u', (const (stdSimplex.obj₀Equiv.symm 0)).app k u') =
                      a.map.app k u' := hom_app_eq c.h₀ u'
                  rw [hs0, ht0'']
                  exact hK0.trans hc0.symm
                · have hs1 : s' = (const (stdSimplex.obj₀Equiv.symm 1)).app k u' :=
                    stdSimplex_ext_asOrderHom hs'
                  have hK1 : K.h.app k (u', (const (stdSimplex.obj₀Equiv.symm 1)).app k u') =
                      a'.map.app k u' := hom_app_eq K.h₁ u'
                  have hc'0 : c'.h.app k (u', (const (stdSimplex.obj₀Equiv.symm 0)).app k u') =
                      a'.map.app k u' := hom_app_eq c'.h₀ u'
                  rw [hs1, ht0'', ite_false_of (by decide)]
                  exact hK1.trans hc'0.symm
              rw [hKeq (stdSimplex.asOrderHom s 0) (fun j ↦ hsconst _)]
              split_ifs
              · exact NatTrans.naturality_apply c.h φ ut
              · exact NatTrans.naturality_apply c'.h φ ut
            · rw [ite_false_of ht0', ite_false_of ht0]
              have hs'0 : stdSimplex.asOrderHom s' 0 = stdSimplex.asOrderHom s 0 := hsconst _
              rw [hs'0]
              split_ifs
              · exact NatTrans.naturality_apply c.h φ ut
              · exact NatTrans.naturality_apply c'.h φ ut }
  let χ : (∂Δ[n + 1] : SSet.{u}) ⊗ (Δ[1] ⊗ Δ[1]) ⟶ X :=
    snd _ _ ≫ snd Δ[1] Δ[1] ≫ γ
  have hcompat : (∂Δ[n + 1].ι ▷ (T : SSet.{u})) ≫ ψ = ((∂Δ[n + 1] : SSet.{u}) ◁ T.ι) ≫ χ := by
    ext m ⟨⟨u, hu⟩, ⟨⟨s, t⟩, hst⟩⟩
    change (if ∀ j, stdSimplex.asOrderHom t j = 0 then K.h.app m (u, s)
      else if stdSimplex.asOrderHom s 0 = 0 then c.h.app m (u, t) else c'.h.app m (u, t)) =
      γ.app m t
    by_cases ht0 : ∀ j, stdSimplex.asOrderHom t j = 0
    · rw [ite_true_of ht0]
      let ubd : (∂Δ[n + 1] : SSet.{u}).obj m := ⟨u, hu⟩
      let x₀s : (Subcomplex.ofSimplex x₀ : SSet.{u}) _⦋0⦌ :=
        ⟨x₀, Subcomplex.mem_ofSimplex_obj x₀⟩
      have hKrel : K.h.app m (u, s) =
          (fst (∂Δ[n + 1] : SSet.{u}) Δ[1] ≫ const x₀s ≫ (Subcomplex.ofSimplex x₀).ι).app m
            (ubd, s) :=
        hom_app_eq K.rel (ubd, s)
      have hcrel : c.h.app m (u, t) = γ.app m t := hom_app_eq c.rel (ubd, t)
      have hc0 : c.h.app m (u, (const (stdSimplex.obj₀Equiv.symm 0)).app m u) = a.map.app m u :=
        hom_app_eq c.h₀ u
      have ht_const : t = (const (stdSimplex.obj₀Equiv.symm 0)).app m u :=
        stdSimplex_ext_asOrderHom ht0
      have ha_comm : a.map.app m u =
          (const x₀s ≫ (Subcomplex.ofSimplex x₀).ι).app m ubd :=
        hom_app_eq a.comm ubd
      rw [hKrel]
      have h1 : (fst (∂Δ[n + 1] : SSet.{u}) Δ[1] ≫ const x₀s ≫
          (Subcomplex.ofSimplex x₀).ι).app m (ubd, s) = a.map.app m u := ha_comm.symm
      rw [h1, ← hc0, ← ht_const]
      exact hcrel
    · rw [ite_false_of ht0]
      split_ifs
      · exact hom_app_eq c.rel (⟨u, hu⟩, t)
      · exact hom_app_eq c'.rel (⟨u, hu⟩, t)
  let φ : (S : SSet.{u}) ⟶ X := hpushS.desc ψ χ hcompat
  have sq : CommSq φ S.ι (terminal.from X) (terminal.from _) := ⟨terminal.hom_ext _ _⟩
  have := hS (terminal.from X) (mem_fibrations _)
  let M : Δ[n + 1] ⊗ (Δ[1] ⊗ Δ[1]) ⟶ X := sq.lift
  let topIncl : Δ[n + 1] ⊗ Δ[1] ⟶ Δ[n + 1] ⊗ (Δ[1] ⊗ Δ[1]) := Δ[n + 1] ◁ ι₁
  refine ⟨{ h := topIncl ≫ M
            h₀ := ?_
            h₁ := ?_
            rel := ?_ }⟩
  · ext m u
    let p₀ : (Δ[1] ⊗ Δ[1] : SSet.{u}).obj m :=
      ((const (stdSimplex.obj₀Equiv.symm 0)).app m u,
        (const (stdSimplex.obj₀Equiv.symm 1)).app m u)
    have hmem : p₀ ∈ T.obj m :=
      (Subcomplex.mem_unionProd_iff ∂Δ[1] Λ[1, 0] p₀).2 (Or.inr (mem_boundary_const_one 0 u))
    have hSmem : (u, p₀) ∈ S.obj m :=
      (Subcomplex.mem_unionProd_iff ∂Δ[n + 1] T (u, p₀)).2 (Or.inl hmem)
    have hfac : M.app m (u, p₀) = φ.app m ⟨(u, p₀), hSmem⟩ :=
      hom_app_eq sq.fac_left (⟨(u, p₀), hSmem⟩ : (S : SSet.{u}).obj m)
    have hψ : φ.app m ⟨(u, p₀), hSmem⟩ = ψ.app m (u, ⟨p₀, hmem⟩) :=
      hom_app_eq (hpushS.inl_desc ψ χ hcompat) (u, (⟨p₀, hmem⟩ : (T : SSet.{u}).obj m))
    have h1 := hom_app_eq c.h₁ u
    change M.app m (u, p₀) = b.map.app m u
    rw [hfac, hψ]
    change (if ∀ _ : Fin (m.unop.len + 1), (1 : Fin 2) = 0 then _
      else if (0 : Fin 2) = 0 then c.h.app m _ else _) = _
    have hne : ¬ (∀ _ : Fin (m.unop.len + 1), (1 : Fin 2) = 0) :=
      fun h ↦ Fin.zero_ne_one (h 0).symm
    rw [ite_false_of hne, ite_true_of rfl]
    exact h1
  · ext m u
    let p₁ : (Δ[1] ⊗ Δ[1] : SSet.{u}).obj m :=
      ((const (stdSimplex.obj₀Equiv.symm 1)).app m u,
        (const (stdSimplex.obj₀Equiv.symm 1)).app m u)
    have hmem : p₁ ∈ T.obj m :=
      (Subcomplex.mem_unionProd_iff ∂Δ[1] Λ[1, 0] p₁).2 (Or.inr (mem_boundary_const_one 1 u))
    have hSmem : (u, p₁) ∈ S.obj m :=
      (Subcomplex.mem_unionProd_iff ∂Δ[n + 1] T (u, p₁)).2 (Or.inl hmem)
    have hfac : M.app m (u, p₁) = φ.app m ⟨(u, p₁), hSmem⟩ :=
      hom_app_eq sq.fac_left (⟨(u, p₁), hSmem⟩ : (S : SSet.{u}).obj m)
    have hψ : φ.app m ⟨(u, p₁), hSmem⟩ = ψ.app m (u, ⟨p₁, hmem⟩) :=
      hom_app_eq (hpushS.inl_desc ψ χ hcompat) (u, (⟨p₁, hmem⟩ : (T : SSet.{u}).obj m))
    have h1 := hom_app_eq c'.h₁ u
    change M.app m (u, p₁) = b'.map.app m u
    rw [hfac, hψ]
    change (if ∀ _ : Fin (m.unop.len + 1), (1 : Fin 2) = 0 then _
      else if (1 : Fin 2) = 0 then _ else c'.h.app m _) = _
    have hne : ¬ (∀ _ : Fin (m.unop.len + 1), (1 : Fin 2) = 0) :=
      fun h ↦ Fin.zero_ne_one (h 0).symm
    rw [ite_false_of hne, ite_false_of (by decide)]
    exact h1
  · ext m ⟨⟨u, hu⟩, s⟩
    let p : (Δ[1] ⊗ Δ[1] : SSet.{u}).obj m :=
      (s, (const (stdSimplex.obj₀Equiv.symm 1)).app m s)
    have hSmem : (u, p) ∈ S.obj m :=
      (Subcomplex.mem_unionProd_iff ∂Δ[n + 1] T (u, p)).2 (Or.inr hu)
    have hfac : M.app m (u, p) = φ.app m ⟨(u, p), hSmem⟩ :=
      hom_app_eq sq.fac_left (⟨(u, p), hSmem⟩ : (S : SSet.{u}).obj m)
    have hχ : φ.app m ⟨(u, p), hSmem⟩ = χ.app m (⟨u, hu⟩, p) :=
      hom_app_eq (hpushS.inr_desc ψ χ hcompat) (⟨u, hu⟩, p)
    have hcrel : c.h.app m (u, (const (stdSimplex.obj₀Equiv.symm 1)).app m u) =
        γ.app m ((const (stdSimplex.obj₀Equiv.symm 1)).app m u) :=
      hom_app_eq c.rel (⟨u, hu⟩, (const (stdSimplex.obj₀Equiv.symm 1)).app m u)
    have hc1 : c.h.app m (u, (const (stdSimplex.obj₀Equiv.symm 1)).app m u) = b.map.app m u :=
      hom_app_eq c.h₁ u
    have hb_comm := hom_app_eq b.comm ⟨u, hu⟩
    change M.app m (u, p) = _
    rw [hfac, hχ]
    change γ.app m ((const (stdSimplex.obj₀Equiv.symm 1)).app m s) = _
    have hconst_eq : (const (stdSimplex.obj₀Equiv.symm (1 : Fin 2) : Δ[1] _⦋0⦌)).app m s =
        (const (stdSimplex.obj₀Equiv.symm (1 : Fin 2) : Δ[1] _⦋0⦌)).app m u :=
      stdSimplex_ext_asOrderHom fun _ ↦ rfl
    rw [hconst_eq]
    exact hcrel.symm.trans (hc1.trans hb_comm)

private lemma edgeCyl_homotopy_left {X : SSet.{u}} [KanComplex X] {n : ℕ} {x₀ x₁ : X _⦋0⦌}
    {γ : Δ[1] ⟶ X} {a a' : X.PtSimplex (n + 1) x₀} {b b' : X.PtSimplex (n + 1) x₁}
    (c : EdgeCyl γ a b) (c' : EdgeCyl γ a' b') (K : b.Homotopy b') :
    Nonempty (a.Homotopy a') := by
  let T : (Δ[1] ⊗ Δ[1] : SSet.{u}).Subcomplex :=
    Subcomplex.unionProd ∂Δ[1] Λ[1, 1]
  have hT : anodyneExtensions T.ι := anodyneExtensions_unionProd_ι ∂Δ[1] Λ[1, 1] (.horn_ι 1)
  let S : (Δ[n + 1] ⊗ (Δ[1] ⊗ Δ[1]) : SSet.{u}).Subcomplex :=
    Subcomplex.unionProd ∂Δ[n + 1] T
  have hS : anodyneExtensions S.ι := anodyneExtensions_unionProd_ι ∂Δ[n + 1] T hT
  have hpushS := Subcomplex.unionProd.isPushout (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex) T
  let ψ : Δ[n + 1] ⊗ (T : SSet.{u}) ⟶ X :=
    { app m := TypeCat.ofHom fun p ↦
        if ∀ j, stdSimplex.asOrderHom p.2.val.2 j = 1 then
          K.h.app m (p.1, p.2.val.1)
        else if stdSimplex.asOrderHom p.2.val.1 0 = 0 then
          c.h.app m (p.1, p.2.val.2)
        else
          c'.h.app m (p.1, p.2.val.2)
      naturality m k φ := by
        ext ⟨u, ⟨⟨s, t⟩, hst⟩⟩
        have hmem := (Subcomplex.mem_unionProd_iff ∂Δ[1] Λ[1, 1] (s, t)).1 hst
        let us : (Δ[n + 1] ⊗ Δ[1] : SSet.{u}).obj m := (u, s)
        let ut : (Δ[n + 1] ⊗ Δ[1] : SSet.{u}).obj m := (u, t)
        let u' : (Δ[n + 1] : SSet.{u}).obj k := (Δ[n + 1] : SSet.{u}).map φ u
        let s' : (Δ[1] : SSet.{u}).obj k := (Δ[1] : SSet.{u}).map φ s
        let t' : (Δ[1] : SSet.{u}).obj k := (Δ[1] : SSet.{u}).map φ t
        change (if ∀ j, stdSimplex.asOrderHom t' j = 1 then K.h.app k (u', s')
          else if stdSimplex.asOrderHom s' 0 = 0 then c.h.app k (u', t')
          else c'.h.app k (u', t')) =
          X.map φ (if ∀ j, stdSimplex.asOrderHom t j = 1 then K.h.app m us
            else if stdSimplex.asOrderHom s 0 = 0 then c.h.app m ut else c'.h.app m ut)
        rcases hmem with ht | hs
        · have ht1 : ∀ j, stdSimplex.asOrderHom t j = 1 := horn_one_asOrderHom_eq ht
          have ht1' : ∀ j, stdSimplex.asOrderHom t' j = 1 := fun j ↦ ht1 _
          rw [ite_true_of ht1', ite_true_of ht1]
          exact NatTrans.naturality_apply K.h φ us
        · have hsconst : ∀ j, stdSimplex.asOrderHom s j = stdSimplex.asOrderHom s 0 :=
            fun j ↦ boundary_one_simplex_const ⟨s, hs⟩ j
          by_cases ht1 : ∀ j, stdSimplex.asOrderHom t j = 1
          · have hst1 : ∀ j, stdSimplex.asOrderHom t' j = 1 := fun j ↦ ht1 _
            rw [ite_true_of hst1, ite_true_of ht1]
            exact NatTrans.naturality_apply K.h φ us
          · by_cases ht1' : ∀ j, stdSimplex.asOrderHom t' j = 1
            · rw [ite_true_of ht1', ite_false_of ht1]
              have hKeq : ∀ (e : Fin 2),
                  (∀ j, stdSimplex.asOrderHom s' j = e) →
                  K.h.app k (u', s') =
                    (if e = 0 then c.h.app k (u', t') else c'.h.app k (u', t')) := by
                intro e hs'
                have ht1'' : t' = (const (stdSimplex.obj₀Equiv.symm 1)).app k u' :=
                  stdSimplex_ext_asOrderHom ht1'
                fin_cases e
                · have hs0 : s' = (const (stdSimplex.obj₀Equiv.symm 0)).app k u' :=
                    stdSimplex_ext_asOrderHom hs'
                  have hK0 : K.h.app k (u', (const (stdSimplex.obj₀Equiv.symm 0)).app k u') =
                      b.map.app k u' := hom_app_eq K.h₀ u'
                  have hc1 : c.h.app k (u', (const (stdSimplex.obj₀Equiv.symm 1)).app k u') =
                      b.map.app k u' := hom_app_eq c.h₁ u'
                  rw [hs0, ht1'']
                  exact hK0.trans hc1.symm
                · have hs1 : s' = (const (stdSimplex.obj₀Equiv.symm 1)).app k u' :=
                    stdSimplex_ext_asOrderHom hs'
                  have hK1 : K.h.app k (u', (const (stdSimplex.obj₀Equiv.symm 1)).app k u') =
                      b'.map.app k u' := hom_app_eq K.h₁ u'
                  have hc'1 : c'.h.app k (u', (const (stdSimplex.obj₀Equiv.symm 1)).app k u') =
                      b'.map.app k u' := hom_app_eq c'.h₁ u'
                  rw [hs1, ht1'', ite_false_of (by decide)]
                  exact hK1.trans hc'1.symm
              rw [hKeq (stdSimplex.asOrderHom s 0) (fun j ↦ hsconst _)]
              split_ifs
              · exact NatTrans.naturality_apply c.h φ ut
              · exact NatTrans.naturality_apply c'.h φ ut
            · rw [ite_false_of ht1', ite_false_of ht1]
              have hs'0 : stdSimplex.asOrderHom s' 0 = stdSimplex.asOrderHom s 0 := hsconst _
              rw [hs'0]
              split_ifs
              · exact NatTrans.naturality_apply c.h φ ut
              · exact NatTrans.naturality_apply c'.h φ ut }
  let χ : (∂Δ[n + 1] : SSet.{u}) ⊗ (Δ[1] ⊗ Δ[1]) ⟶ X :=
    snd _ _ ≫ snd Δ[1] Δ[1] ≫ γ
  have hcompat : (∂Δ[n + 1].ι ▷ (T : SSet.{u})) ≫ ψ = ((∂Δ[n + 1] : SSet.{u}) ◁ T.ι) ≫ χ := by
    ext m ⟨⟨u, hu⟩, ⟨⟨s, t⟩, hst⟩⟩
    change (if ∀ j, stdSimplex.asOrderHom t j = 1 then K.h.app m (u, s)
      else if stdSimplex.asOrderHom s 0 = 0 then c.h.app m (u, t) else c'.h.app m (u, t)) =
      γ.app m t
    by_cases ht1 : ∀ j, stdSimplex.asOrderHom t j = 1
    · rw [ite_true_of ht1]
      let ubd : (∂Δ[n + 1] : SSet.{u}).obj m := ⟨u, hu⟩
      let x₁s : (Subcomplex.ofSimplex x₁ : SSet.{u}) _⦋0⦌ :=
        ⟨x₁, Subcomplex.mem_ofSimplex_obj x₁⟩
      have hKrel : K.h.app m (u, s) =
          (fst (∂Δ[n + 1] : SSet.{u}) Δ[1] ≫ const x₁s ≫ (Subcomplex.ofSimplex x₁).ι).app m
            (ubd, s) :=
        hom_app_eq K.rel (ubd, s)
      have hcrel : c.h.app m (u, t) = γ.app m t := hom_app_eq c.rel (ubd, t)
      have hc1 : c.h.app m (u, (const (stdSimplex.obj₀Equiv.symm 1)).app m u) = b.map.app m u :=
        hom_app_eq c.h₁ u
      have ht_const : t = (const (stdSimplex.obj₀Equiv.symm 1)).app m u :=
        stdSimplex_ext_asOrderHom ht1
      have hb_comm : b.map.app m u =
          (const x₁s ≫ (Subcomplex.ofSimplex x₁).ι).app m ubd :=
        hom_app_eq b.comm ubd
      rw [hKrel]
      have h1 : (fst (∂Δ[n + 1] : SSet.{u}) Δ[1] ≫ const x₁s ≫
          (Subcomplex.ofSimplex x₁).ι).app m (ubd, s) = b.map.app m u := hb_comm.symm
      rw [h1, ← hc1, ← ht_const]
      exact hcrel
    · rw [ite_false_of ht1]
      split_ifs
      · exact hom_app_eq c.rel (⟨u, hu⟩, t)
      · exact hom_app_eq c'.rel (⟨u, hu⟩, t)
  let φ : (S : SSet.{u}) ⟶ X := hpushS.desc ψ χ hcompat
  have sq : CommSq φ S.ι (terminal.from X) (terminal.from _) := ⟨terminal.hom_ext _ _⟩
  have := hS (terminal.from X) (mem_fibrations _)
  let M : Δ[n + 1] ⊗ (Δ[1] ⊗ Δ[1]) ⟶ X := sq.lift
  let botIncl : Δ[n + 1] ⊗ Δ[1] ⟶ Δ[n + 1] ⊗ (Δ[1] ⊗ Δ[1]) := Δ[n + 1] ◁ ι₀
  refine ⟨{ h := botIncl ≫ M
            h₀ := ?_
            h₁ := ?_
            rel := ?_ }⟩
  · ext m u
    let p₀ : (Δ[1] ⊗ Δ[1] : SSet.{u}).obj m :=
      ((const (stdSimplex.obj₀Equiv.symm 0)).app m u,
        (const (stdSimplex.obj₀Equiv.symm 0)).app m u)
    have hmem : p₀ ∈ T.obj m :=
      (Subcomplex.mem_unionProd_iff ∂Δ[1] Λ[1, 1] p₀).2 (Or.inr (mem_boundary_const_one 0 u))
    have hSmem : (u, p₀) ∈ S.obj m :=
      (Subcomplex.mem_unionProd_iff ∂Δ[n + 1] T (u, p₀)).2 (Or.inl hmem)
    have hfac : M.app m (u, p₀) = φ.app m ⟨(u, p₀), hSmem⟩ :=
      hom_app_eq sq.fac_left (⟨(u, p₀), hSmem⟩ : (S : SSet.{u}).obj m)
    have hψ : φ.app m ⟨(u, p₀), hSmem⟩ = ψ.app m (u, ⟨p₀, hmem⟩) :=
      hom_app_eq (hpushS.inl_desc ψ χ hcompat) (u, (⟨p₀, hmem⟩ : (T : SSet.{u}).obj m))
    have h0 := hom_app_eq c.h₀ u
    change M.app m (u, p₀) = a.map.app m u
    rw [hfac, hψ]
    change (if ∀ _ : Fin (m.unop.len + 1), (0 : Fin 2) = 1 then _
      else if (0 : Fin 2) = 0 then c.h.app m _ else _) = _
    have hne : ¬ (∀ _ : Fin (m.unop.len + 1), (0 : Fin 2) = 1) :=
      fun h ↦ Fin.zero_ne_one (h 0)
    rw [ite_false_of hne, ite_true_of rfl]
    exact h0
  · ext m u
    let p₁ : (Δ[1] ⊗ Δ[1] : SSet.{u}).obj m :=
      ((const (stdSimplex.obj₀Equiv.symm 1)).app m u,
        (const (stdSimplex.obj₀Equiv.symm 0)).app m u)
    have hmem : p₁ ∈ T.obj m :=
      (Subcomplex.mem_unionProd_iff ∂Δ[1] Λ[1, 1] p₁).2 (Or.inr (mem_boundary_const_one 1 u))
    have hSmem : (u, p₁) ∈ S.obj m :=
      (Subcomplex.mem_unionProd_iff ∂Δ[n + 1] T (u, p₁)).2 (Or.inl hmem)
    have hfac : M.app m (u, p₁) = φ.app m ⟨(u, p₁), hSmem⟩ :=
      hom_app_eq sq.fac_left (⟨(u, p₁), hSmem⟩ : (S : SSet.{u}).obj m)
    have hψ : φ.app m ⟨(u, p₁), hSmem⟩ = ψ.app m (u, ⟨p₁, hmem⟩) :=
      hom_app_eq (hpushS.inl_desc ψ χ hcompat) (u, (⟨p₁, hmem⟩ : (T : SSet.{u}).obj m))
    have h0 := hom_app_eq c'.h₀ u
    change M.app m (u, p₁) = a'.map.app m u
    rw [hfac, hψ]
    change (if ∀ _ : Fin (m.unop.len + 1), (0 : Fin 2) = 1 then _
      else if (1 : Fin 2) = 0 then _ else c'.h.app m _) = _
    have hne : ¬ (∀ _ : Fin (m.unop.len + 1), (0 : Fin 2) = 1) :=
      fun h ↦ Fin.zero_ne_one (h 0)
    rw [ite_false_of hne, ite_false_of (by decide)]
    exact h0
  · ext m ⟨⟨u, hu⟩, s⟩
    let p : (Δ[1] ⊗ Δ[1] : SSet.{u}).obj m :=
      (s, (const (stdSimplex.obj₀Equiv.symm 0)).app m s)
    have hSmem : (u, p) ∈ S.obj m :=
      (Subcomplex.mem_unionProd_iff ∂Δ[n + 1] T (u, p)).2 (Or.inr hu)
    have hfac : M.app m (u, p) = φ.app m ⟨(u, p), hSmem⟩ :=
      hom_app_eq sq.fac_left (⟨(u, p), hSmem⟩ : (S : SSet.{u}).obj m)
    have hχ : φ.app m ⟨(u, p), hSmem⟩ = χ.app m (⟨u, hu⟩, p) :=
      hom_app_eq (hpushS.inr_desc ψ χ hcompat) (⟨u, hu⟩, p)
    have hcrel : c.h.app m (u, (const (stdSimplex.obj₀Equiv.symm 0)).app m u) =
        γ.app m ((const (stdSimplex.obj₀Equiv.symm 0)).app m u) :=
      hom_app_eq c.rel (⟨u, hu⟩, (const (stdSimplex.obj₀Equiv.symm 0)).app m u)
    have hc0 : c.h.app m (u, (const (stdSimplex.obj₀Equiv.symm 0)).app m u) = a.map.app m u :=
      hom_app_eq c.h₀ u
    have ha_comm := hom_app_eq a.comm ⟨u, hu⟩
    change M.app m (u, p) = _
    rw [hfac, hχ]
    change γ.app m ((const (stdSimplex.obj₀Equiv.symm 0)).app m s) = _
    have hconst_eq : (const (stdSimplex.obj₀Equiv.symm (0 : Fin 2) : Δ[1] _⦋0⦌)).app m s =
        (const (stdSimplex.obj₀Equiv.symm (0 : Fin 2) : Δ[1] _⦋0⦌)).app m u :=
      stdSimplex_ext_asOrderHom fun _ ↦ rfl
    rw [hconst_eq]
    exact hcrel.symm.trans (hc0.trans ha_comm)

/-- Transport of positive homotopy groups along an edge `γ` in a Kan complex `X` is a bijection,
natural with respect to morphisms of Kan complexes. -/
private lemma bijective_π_map_of_edge {X Y : SSet.{u}} [KanComplex X] [KanComplex Y]
    (f : X ⟶ Y) {n : ℕ} {x₀ x₁ : X _⦋0⦌} (γ : Δ[1] ⟶ X)
    (hγ₀ : stdSimplex.δ 1 ≫ γ = const x₀) (hγ₁ : stdSimplex.δ 0 ≫ γ = const x₁)
    (hbij : Function.Bijective (KanComplex.π.map (n := n + 1) f (y := f.app _ x₀) rfl)) :
    Function.Bijective (KanComplex.π.map (n := n + 1) f (y := f.app _ x₁) rfl) := by
  have hγ₀' : stdSimplex.δ 1 ≫ (γ ≫ f) = const (f.app _ x₀) := by
    rw [← Category.assoc, hγ₀, const_comp]
  have hγ₁' : stdSimplex.δ 0 ≫ (γ ≫ f) = const (f.app _ x₁) := by
    rw [← Category.assoc, hγ₁, const_comp]
  constructor
  · intro α β hαβ
    induction α with | mk b =>
    induction β with | mk b' =>
    obtain ⟨a, ⟨c⟩⟩ := exists_edgeCyl_of_right γ hγ₀ hγ₁ b
    obtain ⟨a', ⟨c'⟩⟩ := exists_edgeCyl_of_right γ hγ₀ hγ₁ b'
    rw [KanComplex.π.map_mk, KanComplex.π.map_mk,
      KanComplex.π.mk_eq_mk_iff_nonempty_homotopy] at hαβ
    obtain ⟨K⟩ := hαβ
    obtain ⟨Ka⟩ := edgeCyl_homotopy_left (edgeCyl_postcomp c f) (edgeCyl_postcomp c' f) K
    have haeq : KanComplex.π.map (n := n + 1) f (y := f.app _ x₀) rfl (KanComplex.π.mk a) =
        KanComplex.π.map (n := n + 1) f (y := f.app _ x₀) rfl (KanComplex.π.mk a') := by
      rw [KanComplex.π.map_mk, KanComplex.π.map_mk, KanComplex.π.mk_eq_mk_iff_nonempty_homotopy]
      exact ⟨Ka⟩
    have ha := (KanComplex.π.mk_eq_mk_iff_nonempty_homotopy).1 (hbij.1 haeq)
    obtain ⟨Ka'⟩ := ha
    exact (KanComplex.π.mk_eq_mk_iff_nonempty_homotopy).2 (edgeCyl_homotopy_right c c' Ka')
  · intro β
    induction β with | mk q =>
    obtain ⟨p, ⟨cq⟩⟩ := exists_edgeCyl_of_right (γ ≫ f) hγ₀' hγ₁' q
    obtain ⟨α, hα⟩ := hbij.2 (KanComplex.π.mk p)
    induction α with | mk a =>
    obtain ⟨b, ⟨cb⟩⟩ := exists_edgeCyl_of_left γ hγ₀ hγ₁ a
    refine ⟨KanComplex.π.mk b, ?_⟩
    rw [KanComplex.π.map_mk] at hα ⊢
    obtain ⟨Kp⟩ := (KanComplex.π.mk_eq_mk_iff_nonempty_homotopy).1 hα
    exact (KanComplex.π.mk_eq_mk_iff_nonempty_homotopy).2
      (edgeCyl_homotopy_right (edgeCyl_postcomp cb f) cq Kp)

end BasepointTransport

/-! ### 3. Fiber triviality and boundary lifting for Kan fibrations -/

section FiberAndBoundaryLift

/-- The simplicial contraction `Δ[m] ⊗ Δ[1] ⟶ Δ[m]` sending `(k, 0) ↦ 0` and `(k, 1) ↦ k`. -/
private def stdSimplexContrOrderHom (m : ℕ) : Fin (m + 1) × Fin 2 →o Fin (m + 1) where
  toFun z := if z.2 = 0 then 0 else z.1
  monotone' := by
    rintro ⟨a, e⟩ ⟨a', e'⟩ ⟨ha, he⟩
    dsimp only
    split_ifs with h h' h' <;>
      simp only [Fin.le_def, Fin.ext_iff, Fin.val_zero] at * <;> omega

private noncomputable def stdSimplexContr (m : ℕ) : (Δ[m] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[m] where
  app _ := TypeCat.ofHom fun z ↦ stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ((stdSimplexContrOrderHom m).comp
      ((stdSimplex.objEquiv z.1).toOrderHom.prod (stdSimplex.objEquiv z.2).toOrderHom)))

private lemma ι₀_stdSimplexContr (m : ℕ) :
    ι₀ ≫ stdSimplexContr.{u} m = const (stdSimplex.obj₀Equiv.symm 0) := by
  ext d x
  refine stdSimplex_ext_asOrderHom fun t ↦ ?_
  change (if (0 : Fin 2) = 0 then (0 : Fin (m + 1)) else stdSimplex.asOrderHom x t) = 0
  rfl

private lemma ι₁_stdSimplexContr (m : ℕ) :
    ι₁ ≫ stdSimplexContr.{u} m = 𝟙 (Δ[m] : SSet.{u}) := by
  ext d x
  refine stdSimplex_ext_asOrderHom fun t ↦ ?_
  change (if (1 : Fin 2) = 0 then (0 : Fin (m + 1)) else stdSimplex.asOrderHom x t) =
    stdSimplex.asOrderHom x t
  rfl

private lemma horn_le_boundary_kw (m : ℕ) (i : Fin (m + 1)) :
    (Λ[m, i] : (Δ[m] : SSet.{u}).Subcomplex) ≤ ∂Δ[m] := by
  rw [horn_eq_iSup]
  exact iSup_le fun j ↦ face_singleton_compl_le_boundary j.val

private lemma horn_ι_homOfLE_boundary_kw {m : ℕ} (i j : Fin (m + 2)) (hj : j ≠ i) :
    horn.ι i j hj ≫ Subcomplex.homOfLE (horn_le_boundary_kw (m + 1) i) = boundary.ι j := by
  rw [← cancel_mono ∂Δ[m + 1].ι, Category.assoc, Subcomplex.homOfLE_ι, horn.ι_ι, boundary.ι_ι]

private lemma stdSimplexContr_maps_horn_zero (m : ℕ) :
    Subcomplex.range (Λ[m + 1, 0].ι ▷ Δ[1] ≫ stdSimplexContr.{u} (m + 1)) ≤ Λ[m + 1, 0] := by
  rintro d _ ⟨⟨⟨x, hx⟩, e⟩, rfl⟩
  rw [mem_horn_iff] at hx ⊢
  intro huniv
  apply hx
  ext j
  simp only [Set.mem_univ, iff_true, Set.mem_union, Set.mem_singleton_iff, Set.mem_range]
  by_cases hj0 : j = 0
  · exact Or.inr hj0
  · have hmem : j ∈ Set.range (stdSimplex.asOrderHom
        ((Λ[m + 1, 0].ι ▷ Δ[1] ≫ stdSimplexContr.{u} (m + 1)).app d (⟨x, hx⟩, e))) ∪
        {(0 : Fin (m + 2))} := huniv.symm ▸ Set.mem_univ j
    rcases hmem with ⟨t, ht⟩ | h0
    · change (if stdSimplex.asOrderHom e t = 0 then (0 : Fin (m + 2))
        else stdSimplex.asOrderHom x t) = j at ht
      split_ifs at ht with he
      · exact absurd ht.symm hj0
      · exact Or.inl ⟨t, ht⟩
    · exact absurd h0 hj0

private lemma fiber_pi_trivial {E L : SSet.{u}} [KanComplex L] (p : E ⟶ L) [Fibration p]
    (hπ : ∀ (k : ℕ) (e : E _⦋0⦌),
      Function.Bijective (KanComplex.π.map (n := k + 1) p (y := p.app _ e) rfl))
    (y : L _⦋0⦌) (x₀ : (fiber p y) _⦋0⦌) (n : ℕ)
    (q : (fiber p y : SSet.{u}).PtSimplex (n + 1) x₀) :
    KanComplex.π.mk q = 1 := by
  have : KanComplex E := isFibrant_of_fibration p
  have hx₀p : p.app _ x₀.val = y := by
    have hm := (mem_fiber_iff p y x₀.val).1 x₀.property
    simp
  let qE : E.PtSimplex (n + 1) x₀.val :=
    q.comp (.ofSimplex₀ (fiber p y).ι x₀ x₀.val rfl) (by simp)
  have hqp : qE.map ≫ p = const y := by
    change q.map ≫ (fiber p y).ι ≫ p = const y
    exact (range_le_fiber_iff (q.map ≫ (fiber p y).ι) p y).1 (by
      rw [Subcomplex.range_comp]
      exact (Subcomplex.image_le_iff _ _ _).2 (by rw [Subcomplex.preimage_ι]; exact le_top))
  have hqE_one : KanComplex.π.mk qE = 1 := by
    apply (hπ n x₀.val).1
    rw [KanComplex.π.map_one, KanComplex.π.map_mk, KanComplex.π.one_def]
    congr 1
    ext1
    change qE.map ≫ p = const (p.app _ x₀.val)
    rw [hqp, hx₀p]
  obtain ⟨h⟩ := (KanComplex.π.mk_eq_one_iff qE).1 hqE_one
  have hh0 : stdSimplex.δ (0 : Fin (n + 3)) ≫ h.map = qE.map := by
    simpa using h.δ_castSucc_map
  have hh1 : stdSimplex.δ (1 : Fin (n + 3)) ≫ h.map = const x₀.val := by
    simpa using h.δ_succ_map
  let r : L.PtSimplex (n + 2) (p.app _ x₀.val) :=
    { map := h.map ≫ p
      comm := by
        apply boundary.hom_ext
        intro j
        rw [boundary.ι_ι_assoc, Subcomplex.ofSimplex_ι, comp_const, comp_const]
        cases j using Fin.cases with
        | zero =>
          rw [← Category.assoc, hh0, hqp, hx₀p]
        | succ k =>
          cases k using Fin.cases with
          | zero => rw [← Category.assoc, Fin.succ_zero_eq_one, hh1, const_comp]
          | succ l =>
            rw [← Category.assoc, h.δ_map_of_gt l.succ.succ (by simp [Fin.lt_def]), const_comp] }
  obtain ⟨α, hα⟩ := (hπ (n + 1) x₀.val).2 (KanComplex.π.mk r)
  induction α with | mk s =>
  rw [KanComplex.π.map_mk, KanComplex.π.mk_eq_mk_iff] at hα
  obtain ⟨relL0⟩ := hα
  have relL : PtSimplex.RelStruct r (s.comp (.ofSimplex₀ p x₀.val (p.app _ x₀.val) rfl) (by simp))
      (1 : Fin (n + 3)) :=
    relL0.symm.relStruct (1 : Fin (n + 3))
  have hrelL1 : stdSimplex.δ (1 : Fin (n + 4)) ≫ relL.map = r.map := by
    simpa using relL.δ_castSucc_map
  have hrelL2 : stdSimplex.δ (2 : Fin (n + 4)) ≫ relL.map = s.map ≫ p := by
    simpa [RelativeMorphism.comp] using relL.δ_succ_map
  have h1val4 : (1 : Fin (n + 4)).val = 1 := by
    change 1 % (n + 4) = 1; exact Nat.mod_eq_of_lt (by omega)
  have h2val4 : (2 : Fin (n + 4)).val = 2 := by
    change 2 % (n + 4) = 2; exact Nat.mod_eq_of_lt (by omega)
  have h1val3 : (1 : Fin (n + 3)).val = 1 := by
    change 1 % (n + 3) = 1; exact Nat.mod_eq_of_lt (by omega)
  let faceFun : ∀ (j : Fin (n + 4)) (_ : j ≠ 0), (Δ[n + 2] : SSet.{u}) ⟶ E :=
    fun j _ ↦ if j = 1 then h.map else if j = 2 then s.map else const x₀.val
  have hface_all_const : ∀ (j : Fin (n + 4)) (hj : j ≠ 0) (k : Fin (n + 3)),
      (j ≠ 1 ∨ k ≠ 0) → stdSimplex.δ k ≫ faceFun j hj = const x₀.val := by
    intro j hj k hjk
    dsimp only [faceFun]
    split_ifs with h1 h2
    · have hk : k ≠ 0 := hjk.resolve_left (not_not.2 h1)
      obtain ⟨l, rfl⟩ := k.eq_succ_of_ne_zero hk
      cases l using Fin.cases with
      | zero => exact hh1
      | succ t => exact h.δ_map_of_gt t.succ.succ (by simp [Fin.lt_def])
    · exact s.δ_map k
    · exact comp_const _ _
  have hcomp : horn.IsCompatible faceFun := by
    rw [horn.isCompatible_iff]
    intro j k hj hk hjk
    have hj1 : j ≠ 1 ∨ k.pred (Fin.ne_zero_of_lt hjk) ≠ 0 := by
      by_cases h1 : j = 1
      · right; subst h1
        intro h0
        have hval0 : (k.pred (Fin.ne_zero_of_lt hjk)).val = 0 := congrArg Fin.val h0
        simp only [Fin.val_pred] at hval0
        have hlt : (1 : Fin (n + 4)).val < k.val := hjk
        omega
      · exact Or.inl h1
    have hk1 : k ≠ 1 ∨ j.castPred (Fin.ne_last_of_lt hjk) ≠ 0 := by
      left; intro h1; subst h1
      have hlt : j.val < (1 : Fin (n + 4)).val := hjk
      exact hj (Fin.ext (by change j.val = 0; omega))
    rw [hface_all_const j hj _ hj1, hface_all_const k hk _ hk1]
  have hsq : CommSq hcomp.desc Λ[n + 3, 0].ι p relL.map := ⟨by
    apply horn.hom_ext'
    intro j hj
    rw [horn.IsCompatible.ι_desc_assoc, horn.ι_ι_assoc]
    dsimp only [faceFun]
    split_ifs with h1 h2
    · subst h1; exact hrelL1.symm
    · subst h2; exact hrelL2.symm
    · have hgt : (1 : Fin (n + 3)).succ < j := by
        rw [Fin.lt_def]
        have hj0 : j.val ≠ 0 := fun h0 ↦ hj (Fin.ext h0)
        have hj1' : j.val ≠ 1 := fun h1' ↦ h1 (Fin.ext (h1'.trans h1val4.symm))
        have hj2' : j.val ≠ 2 := fun h2' ↦ h2 (Fin.ext (h2'.trans h2val4.symm))
        have h1succ : ((1 : Fin (n + 3)).succ : Fin (n + 4)).val = 2 := by
          change (1 : Fin (n + 3)).val + 1 = 2; omega
        omega
      exact (const_comp _ _).trans (relL.δ_map_of_gt j hgt).symm⟩
  have hlift := (anodyneExtensions.horn_ι (n := n + 3) 0) p (mem_fibrations p)
  let σtilde : Δ[n + 3] ⟶ E := hsq.lift
  let wE : Δ[n + 2] ⟶ E := stdSimplex.δ 0 ≫ σtilde
  have hwEp : wE ≫ p = const y := by
    rw [Category.assoc, hsq.fac_right]
    have h0 := relL.δ_map_of_lt 0 (by simp)
    exact h0.trans (by rw [hx₀p])
  let w : Δ[n + 2] ⟶ (fiber p y : SSet.{u}) :=
    Subcomplex.lift wE ((range_le_fiber_iff wE p y).2 hwEp)
  refine (KanComplex.π.mk_eq_one_iff q).2 ⟨{
    map := w
    δ_map_of_lt j hj := absurd hj (Fin.not_lt_zero _)
    δ_map_of_gt j hj := by
      rw [← cancel_mono (fiber p y).ι, Category.assoc, Subcomplex.lift_ι, const_comp]
      change stdSimplex.δ j ≫ stdSimplex.δ 0 ≫ σtilde = const x₀.val
      have hδ : stdSimplex.δ j ≫ stdSimplex.δ (0 : Fin (n + 4)) =
          stdSimplex.δ (0 : Fin (n + 3)) ≫ stdSimplex.δ j.succ := by
        simpa using (stdSimplex.δ_comp_δ (Fin.zero_le j)).symm
      rw [← Category.assoc, hδ, Category.assoc]
      have hne : j.succ ≠ 0 := Fin.succ_ne_zero j
      have hface : stdSimplex.δ j.succ ≫ σtilde = faceFun j.succ hne := by
        rw [← horn.ι_ι_assoc 0 j.succ hne, hsq.fac_left, horn.IsCompatible.ι_desc]
      rw [hface]
      have hnot1 : j.succ ≠ 1 := by
        intro h1
        have hlt : ((0 : Fin (n + 2)).succ : Fin (n + 3)).val < j.val := hj
        have h0s : ((0 : Fin (n + 2)).succ : Fin (n + 3)).val = 1 := rfl
        have hval : j.val + 1 = (1 : Fin (n + 4)).val := congrArg Fin.val h1
        omega
      exact hface_all_const j.succ hne 0 (Or.inl hnot1)
    δ_castSucc_map := by
      rw [← cancel_mono (fiber p y).ι, Category.assoc, Subcomplex.lift_ι]
      change stdSimplex.δ (0 : Fin (n + 3)) ≫ stdSimplex.δ 0 ≫ σtilde = qE.map
      have hδ : stdSimplex.δ (0 : Fin (n + 3)) ≫ stdSimplex.δ (0 : Fin (n + 4)) =
          stdSimplex.δ (0 : Fin (n + 3)) ≫ stdSimplex.δ (1 : Fin (n + 4)) := by
        simpa using (stdSimplex.δ_comp_δ (Fin.zero_le (0 : Fin (n + 3)))).symm
      rw [← Category.assoc, hδ, Category.assoc]
      have hface : stdSimplex.δ (1 : Fin (n + 4)) ≫ σtilde = h.map := by
        have hne : (1 : Fin (n + 4)) ≠ 0 := by
          intro h0; have := congrArg Fin.val h0; change (1 : Fin (n + 4)).val = 0 at this; omega
        rw [← horn.ι_ι_assoc 0 1 hne, hsq.fac_left, horn.IsCompatible.ι_desc]
        simp [faceFun]
      rw [hface, hh0]
    δ_succ_map := by
      rw [← cancel_mono (fiber p y).ι, Category.assoc, Subcomplex.lift_ι]
      change stdSimplex.δ (1 : Fin (n + 3)) ≫ stdSimplex.δ 0 ≫ σtilde =
        (RelativeMorphism.const : (fiber p y : SSet.{u}).PtSimplex (n + 1) x₀).map ≫
          (fiber p y).ι
      have h1succ : (1 : Fin (n + 3)).succ = (2 : Fin (n + 4)) :=
        Fin.ext (by change (1 : Fin (n + 3)).val + 1 = (2 : Fin (n + 4)).val; omega)
      have hδ : stdSimplex.δ (1 : Fin (n + 3)) ≫ stdSimplex.δ (0 : Fin (n + 4)) =
          stdSimplex.δ (0 : Fin (n + 3)) ≫ stdSimplex.δ (2 : Fin (n + 4)) := by
        rw [← h1succ]; simpa using (stdSimplex.δ_comp_δ (Fin.zero_le (1 : Fin (n + 3)))).symm
      rw [← Category.assoc, hδ, Category.assoc]
      have hface : stdSimplex.δ (2 : Fin (n + 4)) ≫ σtilde = s.map := by
        have hne : (2 : Fin (n + 4)) ≠ 0 := fun h0 ↦ by
          have := congrArg Fin.val h0; change (2 : Fin (n + 4)).val = 0 at this; omega
        have h21 : (2 : Fin (n + 4)) ≠ 1 := fun h1 ↦ by
          have := congrArg Fin.val h1; omega
        rw [← horn.ι_ι_assoc 0 2 hne, hsq.fac_left, horn.IsCompatible.ι_desc]
        simp [faceFun, h21]
      rw [hface, s.δ_map 0]
      change const x₀.val = const x₀ ≫ (fiber p y).ι
      rw [const_comp]; rfl }⟩

private lemma fiber_connected {E L : SSet.{u}} [KanComplex L] (p : E ⟶ L) [Fibration p]
    (hπ₀ : Function.Bijective (mapπ₀ p))
    (hπ : ∀ (k : ℕ) (e : E _⦋0⦌),
      Function.Bijective (KanComplex.π.map (n := k + 1) p (y := p.app _ e) rfl))
    (y : L _⦋0⦌) (x₀ x₁ : (fiber p y) _⦋0⦌) :
    ∃ e : Δ[1] ⟶ (fiber p y : SSet.{u}),
      stdSimplex.δ 1 ≫ e = const x₀ ∧ stdSimplex.δ 0 ≫ e = const x₁ := by
  have : KanComplex E := isFibrant_of_fibration p
  have hx₀p : p.app _ x₀.val = y := by simp
  have hx₁p : p.app _ x₁.val = y := by simp
  have hmk : π₀.mk x₀.val = π₀.mk x₁.val := by
    apply hπ₀.1
    rw [mapπ₀_mk, mapπ₀_mk, hx₀p, hx₁p]
  obtain ⟨edge⟩ := (π₀.mk_eq_mk_iff_nonempty_edge x₀.val x₁.val).1 hmk
  let γ : Δ[1] ⟶ E := yonedaEquiv.symm edge.edge
  have hγ₀ : stdSimplex.δ 1 ≫ γ = const x₀.val := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, edge.src_eq]; exact yonedaEquiv_symm_zero _
  have hγ₁ : stdSimplex.δ 0 ≫ γ = const x₁.val := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, edge.tgt_eq]; exact yonedaEquiv_symm_zero _
  let loopL : L.PtSimplex 1 (p.app _ x₁.val) :=
    { map := γ ≫ p
      comm := by
        apply boundary.hom_ext; intro j
        rw [boundary.ι_ι_assoc, Subcomplex.ofSimplex_ι, comp_const, comp_const]
        fin_cases j
        · dsimp; rw [← Category.assoc, hγ₁, const_comp]
        · dsimp; rw [← Category.assoc, hγ₀, const_comp, hx₀p, hx₁p] }
  obtain ⟨α, hα⟩ := (hπ 0 x₁.val).2 (KanComplex.π.mk loopL)
  induction α with | mk a =>
  rw [KanComplex.π.map_mk, KanComplex.π.mk_eq_mk_iff] at hα
  obtain ⟨relL⟩ := hα
  have hrelL0 : stdSimplex.δ (0 : Fin 3) ≫ relL.map = a.map ≫ p := by
    simpa [RelativeMorphism.comp] using relL.δ_castSucc_map
  have hrelL1 : stdSimplex.δ (1 : Fin 3) ≫ relL.map = γ ≫ p := by
    simpa using relL.δ_succ_map
  let faceFun : ∀ (j : Fin 3) (_ : j ≠ 2), (Δ[1] : SSet.{u}) ⟶ E :=
    fun j _ ↦ if j = 0 then a.map else γ
  have hcomp : horn.IsCompatible faceFun := by
    rw [horn.isCompatible_iff]
    intro j k hj hk hjk
    have hj0 : j = 0 := by fin_cases j <;> fin_cases k <;> simp_all
    have hk1 : k = 1 := by fin_cases j <;> fin_cases k <;> simp_all
    subst hj0; subst hk1
    change stdSimplex.δ 0 ≫ a.map = stdSimplex.δ 0 ≫ γ
    rw [hγ₁, a.δ_map 0]
  have hsq : CommSq hcomp.desc Λ[2, 2].ι p relL.map := ⟨by
    apply horn.hom_ext'; intro j hj
    rw [horn.IsCompatible.ι_desc_assoc, horn.ι_ι_assoc]
    fin_cases j
    · exact hrelL0.symm
    · exact hrelL1.symm
    · exact absurd rfl hj⟩
  have hlift := (anodyneExtensions.horn_ι (n := 2) 2) p (mem_fibrations p)
  let σ : Δ[2] ⟶ E := hsq.lift
  let eE : Δ[1] ⟶ E := stdSimplex.δ 2 ≫ σ
  have heEp : eE ≫ p = const y := by
    rw [Category.assoc, hsq.fac_right]
    have h2 := relL.δ_map_of_gt 2 (by decide)
    exact h2.trans (by rw [hx₁p])
  refine ⟨Subcomplex.lift eE ((range_le_fiber_iff eE p y).2 heEp), ?_, ?_⟩
  · rw [← cancel_mono (fiber p y).ι, Category.assoc, Subcomplex.lift_ι, const_comp]
    change stdSimplex.δ 1 ≫ stdSimplex.δ 2 ≫ σ = const x₀.val
    have hδ : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
        stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) := by
      simpa using stdSimplex.δ_comp_δ (show (1 : Fin 2) ≤ 1 from le_rfl)
    rw [← Category.assoc, hδ, Category.assoc]
    have h1 : stdSimplex.δ (1 : Fin 3) ≫ σ = γ := by
      have hne : (1 : Fin 3) ≠ 2 := by decide
      rw [← horn.ι_ι_assoc 2 1 hne, hsq.fac_left, horn.IsCompatible.ι_desc]; rfl
    rw [h1, hγ₀]
  · rw [← cancel_mono (fiber p y).ι, Category.assoc, Subcomplex.lift_ι, const_comp]
    change stdSimplex.δ 0 ≫ stdSimplex.δ 2 ≫ σ = const x₁.val
    have hδ : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
        stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
      simpa using stdSimplex.δ_comp_δ (show (0 : Fin 2) ≤ 1 from Fin.zero_le _)
    rw [← Category.assoc, hδ, Category.assoc]
    have h0 : stdSimplex.δ (0 : Fin 3) ≫ σ = a.map := by
      have hne : (0 : Fin 3) ≠ 2 := by decide
      rw [← horn.ι_ι_assoc 2 0 hne, hsq.fac_left, horn.IsCompatible.ι_desc]; rfl
    rw [h0, a.δ_map 1]

private lemma fiber_extend_boundary {E L : SSet.{u}} [KanComplex L] (p : E ⟶ L) [Fibration p]
    (hπ₀ : Function.Bijective (mapπ₀ p))
    (hπ : ∀ (k : ℕ) (e : E _⦋0⦌),
      Function.Bijective (KanComplex.π.map (n := k + 1) p (y := p.app _ e) rfl))
    (y : L _⦋0⦌) (m : ℕ) (a : (∂Δ[m + 1] : SSet.{u}) ⟶ (fiber p y : SSet.{u})) :
    ∃ ℓ : Δ[m + 1] ⟶ (fiber p y : SSet.{u}), ∂Δ[m + 1].ι ≫ ℓ = a := by
  let F : SSet.{u} := fiber p y
  cases m with
  | zero =>
    let x₀ : F _⦋0⦌ := yonedaEquiv (boundary.ι (1 : Fin 2) ≫ a)
    let x₁ : F _⦋0⦌ := yonedaEquiv (boundary.ι (0 : Fin 2) ≫ a)
    obtain ⟨e, he₀, he₁⟩ := fiber_connected p hπ₀ hπ y x₀ x₁
    refine ⟨e, boundary.hom_ext fun j ↦ ?_⟩
    rw [boundary.ι_ι_assoc]
    fin_cases j
    · dsimp; exact he₁.trans ((yonedaEquiv_symm_zero x₁).symm.trans (Equiv.symm_apply_apply _ _))
    · dsimp; exact he₀.trans ((yonedaEquiv_symm_zero x₀).symm.trans (Equiv.symm_apply_apply _ _))
  | succ n =>
    let ιΛ : (Λ[n + 2, 0] : SSet.{u}) ⟶ (∂Δ[n + 2] : SSet.{u}) :=
      Subcomplex.homOfLE (horn_le_boundary_kw (n + 2) 0)
    let Λsub : (∂Δ[n + 2] : SSet.{u}).Subcomplex := Subcomplex.range ιΛ
    have hΛsub_le : Subcomplex.range (Λsub.ι ≫ ∂Δ[n + 2].ι) ≤ Λ[n + 2, 0] := by
      rintro d _ ⟨⟨x, ⟨z, rfl⟩⟩, rfl⟩
      exact z.property
    let invΛ : (Λsub : SSet.{u}) ⟶ (Λ[n + 2, 0] : SSet.{u}) :=
      Subcomplex.lift (Λsub.ι ≫ ∂Δ[n + 2].ι) hΛsub_le
    let eΛ : (Λ[n + 2, 0] : SSet.{u}) ≅ (Λsub : SSet.{u}) :=
      { hom := Subcomplex.toRange ιΛ
        inv := invΛ
        hom_inv_id := by
          rw [← cancel_mono Λ[n + 2, 0].ι, Category.assoc, Subcomplex.lift_ι,
            Subcomplex.toRange_ι_assoc, Subcomplex.homOfLE_ι, Category.id_comp]
        inv_hom_id := by
          rw [← cancel_mono Λsub.ι, Category.assoc, Subcomplex.toRange_ι,
            ← cancel_mono ∂Δ[n + 2].ι, Category.assoc, Category.assoc, Subcomplex.homOfLE_ι,
            Subcomplex.lift_ι, Category.id_comp] }
    have heι : eΛ.hom ≫ Λsub.ι = ιΛ := Subcomplex.toRange_ι ιΛ
    let contrΛ : (Λ[n + 2, 0] : SSet.{u}) ⊗ Δ[1] ⟶ (Λ[n + 2, 0] : SSet.{u}) :=
      Subcomplex.lift (Λ[n + 2, 0].ι ▷ Δ[1] ≫ stdSimplexContr (n + 2))
        (stdSimplexContr_maps_horn_zero (n + 1))
    let gΛ : (Λsub : SSet.{u}) ⊗ Δ[1] ⟶ F := (eΛ.inv ▷ Δ[1]) ≫ contrΛ ≫ ιΛ ≫ a
    have hcompat : Λsub.ι ≫ a = ι₁ ≫ gΛ := by
      have h1 : ι₁ ≫ contrΛ = 𝟙 (Λ[n + 2, 0] : SSet.{u}) := by
        rw [← cancel_mono Λ[n + 2, 0].ι, Category.assoc, Subcomplex.lift_ι, ι₁_comp_assoc,
          ι₁_stdSimplexContr, Category.comp_id, Category.id_comp]
      rw [← cancel_epi eΛ.hom, reassoc_of% heι]
      dsimp only [gΛ]
      rw [← ι₁_comp_assoc, ← comp_whiskerRight_assoc, eΛ.hom_inv_id, id_whiskerRight,
        Category.id_comp, reassoc_of% h1]
    obtain ⟨H, hH₁, hHΛ, _⟩ := lift_unionProd_horn_one_one (p := terminal.from F) Λsub a gΛ
      (terminal.from _) hcompat (terminal.hom_ext _ _) (terminal.hom_ext _ _)
    let a₂ : (∂Δ[n + 2] : SSet.{u}) ⟶ F := ι₀ ≫ H
    have h0mem : stdSimplex.obj₀Equiv.{u}.symm (0 : Fin (n + 3)) ∈
        (Λ[n + 2, 0] : (Δ[n + 2] : SSet.{u}).Subcomplex).obj (Opposite.op ⦋0⦌) := by
      rw [horn_obj_zero]; trivial
    let v₀ : (Λ[n + 2, 0] : SSet.{u}) _⦋0⦌ := ⟨stdSimplex.obj₀Equiv.symm 0, h0mem⟩
    let x₀ : F _⦋0⦌ := a.app _ (ιΛ.app _ v₀)
    have ha₂_horn : ιΛ ≫ a₂ = const x₀ := by
      have h0 : ι₀ ≫ contrΛ = const v₀ := by
        rw [← cancel_mono Λ[n + 2, 0].ι, Category.assoc, Subcomplex.lift_ι, ι₀_comp_assoc,
          ι₀_stdSimplexContr, const_comp]
        rfl
      calc ιΛ ≫ ι₀ ≫ H
          = eΛ.hom ≫ Λsub.ι ≫ ι₀ ≫ H := by rw [← reassoc_of% heι]
        _ = eΛ.hom ≫ ι₀ ≫ Λsub.ι ▷ Δ[1] ≫ H := by rw [← ι₀_comp_assoc]
        _ = eΛ.hom ≫ ι₀ ≫ gΛ := by rw [hHΛ]
        _ = ι₀ ≫ contrΛ ≫ ιΛ ≫ a := by
            dsimp only [gΛ]
            rw [← ι₀_comp_assoc, ← comp_whiskerRight_assoc, eΛ.hom_inv_id, id_whiskerRight,
              Category.id_comp]
        _ = const x₀ := by rw [reassoc_of% h0, const_comp]; rfl
    have ha₂_face : ∀ (j : Fin (n + 3)), j ≠ 0 → boundary.ι j ≫ a₂ = const x₀ := fun j hj ↦ by
      rw [← horn_ι_homOfLE_boundary_kw 0 j hj, Category.assoc, ha₂_horn, comp_const]
    let q : F.PtSimplex (n + 1) x₀ :=
      { map := boundary.ι 0 ≫ a₂
        comm := by
          apply boundary.hom_ext; intro k
          rw [boundary.ι_ι_assoc, Subcomplex.ofSimplex_ι, comp_const, comp_const]
          have hbd : stdSimplex.δ k ≫ boundary.ι (0 : Fin (n + 3)) =
              stdSimplex.δ 0 ≫ boundary.ι k.succ := by
            rw [← cancel_mono ∂Δ[n + 2].ι, Category.assoc, Category.assoc, boundary.ι_ι,
              boundary.ι_ι, stdSimplex.δ_comp_δ (Fin.zero_le k), Fin.castSucc_zero]
          rw [← Category.assoc, hbd, Category.assoc, ha₂_face k.succ (Fin.succ_ne_zero k),
            comp_const] }
    obtain ⟨rel⟩ := (KanComplex.π.mk_eq_one_iff q).1 (fiber_pi_trivial p hπ y x₀ n q)
    have hrel_bd : ∂Δ[n + 2].ι ≫ rel.map = a₂ := by
      apply boundary.hom_ext; intro j
      rw [boundary.ι_ι_assoc]
      cases j using Fin.cases with
      | zero => simpa using rel.δ_castSucc_map
      | succ k =>
        rw [ha₂_face k.succ (Fin.succ_ne_zero k)]
        cases k using Fin.cases with
        | zero => simpa using rel.δ_succ_map
        | succ l => exact rel.δ_map_of_gt l.succ.succ (by simp [Fin.lt_def])
    obtain ⟨HΔ, _, hHΔ_bd, _⟩ := lift_unionProd_horn_one_zero (p := terminal.from F) ∂Δ[n + 2]
      rel.map H (terminal.from _) hrel_bd (terminal.hom_ext _ _) (terminal.hom_ext _ _)
    refine ⟨ι₁ ≫ HΔ, ?_⟩
    rw [← Category.assoc, ← ι₁_comp, Category.assoc, hHΔ_bd, hH₁]

private lemma rlp_monomorphisms_of_bijective_π {E L : SSet.{u}} [KanComplex L] (p : E ⟶ L)
    [Fibration p] (hπ₀ : Function.Bijective (mapπ₀ p))
    (hπ : ∀ (k : ℕ) (e : E _⦋0⦌),
      Function.Bijective (KanComplex.π.map (n := k + 1) p (y := p.app _ e) rfl)) :
    (monomorphisms SSet.{u}).rlp p := by
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨m⟩
  refine ⟨fun {a b} sq ↦ ?_⟩
  cases m with
  | zero =>
    let y : L _⦋0⦌ := yonedaEquiv b
    obtain ⟨c, hc⟩ := hπ₀.2 (π₀.mk y)
    induction c using π₀.rec with | mk e₀ =>
    rw [mapπ₀_mk] at hc
    obtain ⟨edge⟩ := (π₀.mk_eq_mk_iff_nonempty_edge (p.app _ e₀) y).1 hc
    let γL : Δ[1] ⟶ L := yonedaEquiv.symm edge.edge
    have hγ₀ : stdSimplex.δ 1 ≫ γL = const (p.app _ e₀) := by
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, edge.src_eq]; exact yonedaEquiv_symm_zero _
    have hγ₁ : stdSimplex.δ 0 ≫ γL = const y := by
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, edge.tgt_eq]; exact yonedaEquiv_symm_zero _
    have hsq1 : CommSq (const e₀) Λ[1, 0].ι p γL := ⟨by
      rw [const_comp, horn_one_ι_eq_const]
      have h0 : (const (stdSimplex.obj₀Equiv.{u}.symm 0) : (Λ[1, 0] : SSet.{u}) ⟶ Δ[1]) =
          stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ 1 := by
        rw [stdSimplex_δ_one_eq_const_zero, comp_const]
      rw [h0, Category.assoc, hγ₀, comp_const]⟩
    have := (anodyneExtensions.horn_ι (n := 1) 0) p (mem_fibrations p)
    refine ⟨⟨{ l := stdSimplex.δ 0 ≫ hsq1.lift
               fac_left := boundary.hom_ext₀
               fac_right := by
                 rw [Category.assoc, hsq1.fac_right, hγ₁]
                 exact (yonedaEquiv_symm_zero y).symm.trans (Equiv.symm_apply_apply _ _) }⟩⟩
  | succ m =>
    let H_L : Δ[m + 1] ⊗ Δ[1] ⟶ L := stdSimplexContr (m + 1) ≫ b
    have hH_L1 : ι₁ ≫ H_L = b := by
      rw [← Category.assoc, ι₁_stdSimplexContr, Category.id_comp]
    let y : L _⦋0⦌ := b.app (Opposite.op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
    have hH_L0 : ι₀ ≫ H_L = const y := by
      rw [← Category.assoc, ι₀_stdSimplexContr, const_comp]
    obtain ⟨Hbd, hHbd1, _, hHbdp⟩ := lift_unionProd_horn_one_one (p := p)
      (⊥ : (∂Δ[m + 1] : SSet.{u}).Subcomplex) a emptyTensorTo
      (∂Δ[m + 1].ι ▷ Δ[1] ≫ H_L)
      (by ext _ x; exact False.elim x.property)
      (by rw [sq.w, ← hH_L1, ← Category.assoc, ← ι₁_comp, Category.assoc])
      (emptyTensor_hom_ext _ _)
    let a₁E : (∂Δ[m + 1] : SSet.{u}) ⟶ E := ι₀ ≫ Hbd
    have ha₁p : a₁E ≫ p = const y := by
      rw [Category.assoc, hHbdp, ← Category.assoc, ι₀_comp, Category.assoc, hH_L0, comp_const]
    let a₁ : (∂Δ[m + 1] : SSet.{u}) ⟶ (fiber p y : SSet.{u}) :=
      Subcomplex.lift a₁E ((range_le_fiber_iff a₁E p y).2 ha₁p)
    obtain ⟨ℓ₁, hℓ₁⟩ := fiber_extend_boundary p hπ₀ hπ y m a₁
    have hℓ₁_bd : ∂Δ[m + 1].ι ≫ (ℓ₁ ≫ (fiber p y).ι) = ι₀ ≫ Hbd := by
      rw [reassoc_of% hℓ₁, Subcomplex.lift_ι]
    have hℓ₁_p : (ℓ₁ ≫ (fiber p y).ι) ≫ p = ι₀ ≫ H_L := by
      rw [hH_L0]
      exact (range_le_fiber_iff (ℓ₁ ≫ (fiber p y).ι) p y).1 (by
        rw [Subcomplex.range_comp]
        exact (Subcomplex.image_le_iff _ _ _).2 (by rw [Subcomplex.preimage_ι]; exact le_top))
    obtain ⟨HΔ, _, hHΔbd, hHΔp⟩ := lift_unionProd_horn_one_zero (p := p) ∂Δ[m + 1]
      (ℓ₁ ≫ (fiber p y).ι) Hbd H_L hℓ₁_bd hℓ₁_p hHbdp
    refine ⟨⟨{ l := ι₁ ≫ HΔ
               fac_left := by rw [← Category.assoc, ← ι₁_comp, Category.assoc, hHΔbd, hHbd1]
               fac_right := by rw [Category.assoc, hHΔp, hH_L1] }⟩⟩

end FiberAndBoundaryLift

/-! ### 4. Public Whitehead theorem and `|-| ⊣ Sing` bridges -/

/-- A trivial Kan fibration (a map lifting against all monomorphisms) is a weak homotopy
equivalence of simplicial sets. -/
theorem
  _root_.PaperLib.CategoryTheory.HigherToposAlgebra.isWeakHomotopyEquivalence_of_rlp_monomorphisms
  {X Y : SSet.{u}} (p : X ⟶ Y)
    (hp : (monomorphisms SSet.{u}).rlp p) : IsWeakHomotopyEquivalence p := by
  have := isSplitEpi_of_rlp_monomorphisms hp
  let h := Shrinking.ofRLP hp (section_ p) (IsSplitEpi.id p)
  exact IsWeakHomotopyEquivalence.of_homotopy p h.homotopy
    (RelativeMorphism.Homotopy.ofEq (congrArg _ h.section_comp))

/-- **Combinatorial Whitehead Theorem for Kan Complexes**: a morphism `f : K ⟶ L` between Kan
complexes that induces bijections on `π₀` and on every positive homotopy group
`KanComplex.π (n + 1)` at every vertex of `K` is an `SSet.IsWeakHomotopyEquivalence`. -/
theorem isWeakHomotopyEquivalence_of_bijective_π {K L : SSet.{u}} [KanComplex K] [KanComplex L]
    (f : K ⟶ L) (hπ₀ : Function.Bijective (mapπ₀ f))
    (hπ : ∀ (n : ℕ) (x : K _⦋0⦌),
      Function.Bijective (KanComplex.π.map (n := n + 1) f (y := f.app _ x) rfl)) :
    IsWeakHomotopyEquivalence f := by
  let F := MorphismProperty.factorizationData anodyneExtensions (fibrations SSet.{u}) f
  let i : K ⟶ F.Z := F.i
  let p : F.Z ⟶ L := F.p
  have hi : anodyneExtensions i := F.hi
  have : Fibration p := (HomotopicalAlgebra.fibration_iff p).2 F.hp
  have : KanComplex F.Z := isFibrant_of_fibration p
  have : IsWeakHomotopyEquivalence i := anodyneExtensions.isWeakHomotopyEquivalence hi
  obtain ⟨r, H, hir, hH₀, hH₁, hHrel⟩ := anodyne_strongDeformationRetract i hi
  have hiπ₀ : Function.Bijective (mapπ₀ i) := by
    refine Function.bijective_iff_has_inverse.2 ⟨mapπ₀ r, fun c ↦ ?_, fun c ↦ ?_⟩
    · rw [← mapπ₀_comp_apply, hir, mapπ₀_id_apply]
    · rw [← mapπ₀_comp_apply]
      have hH : Homotopy (r ≫ i) (𝟙 F.Z) := ⟨H, hH₀, hH₁, by ext _ ⟨⟨_, hx⟩, _⟩; simp at hx⟩
      rw [hH.mapπ₀_eq, mapπ₀_id_apply]
  have hpπ₀ : Function.Bijective (mapπ₀ p) := by
    have hcomp : mapπ₀ p ∘ mapπ₀ i = mapπ₀ f := by
      ext c; rw [Function.comp_apply, ← mapπ₀_comp_apply, F.fac]
    exact (Function.Bijective.of_comp_iff (mapπ₀ p) hiπ₀).1 (hcomp ▸ hπ₀)
  have hiπ : ∀ (n : ℕ) (x : K _⦋0⦌),
      Function.Bijective (KanComplex.π.map (n := n + 1) i (y := i.app _ x) rfl) := by
    intro n x
    have hrx : r.app _ (i.app _ x) = x := hom_app_eq hir x
    refine Function.bijective_iff_has_inverse.2
      ⟨KanComplex.π.map (n := n + 1) r hrx, fun a ↦ ?_, fun b ↦ ?_⟩
    · rw [KanComplex.π.map_map]
      have : KanComplex.π.map (i ≫ r) (by simp [hrx]) a = KanComplex.π.map (𝟙 K) rfl a := by
        induction a with | mk q =>
        rw [KanComplex.π.map_mk, KanComplex.π.map_mk]
        congr 1; ext1; simp [hir]
      rw [this, KanComplex.π.map_id]
    · induction b with | mk q =>
      rw [KanComplex.π.map_map, KanComplex.π.map_mk]
      refine KanComplex.π.mk_eq_mk_of_homotopy
        { h := q.map ▷ Δ[1] ≫ H
          h₀ := by rw [ι₀_comp_assoc, hH₀]; rfl
          h₁ := by rw [ι₁_comp_assoc, hH₁, Category.comp_id]
          rel := by
            have hqc : ∂Δ[n + 1].ι ≫ q.map = const x ≫ i := by
              rw [q.comm, const_comp, const_comp]; rfl
            rw [← Category.assoc, ← comp_whiskerRight, hqc, comp_whiskerRight, Category.assoc,
              hHrel, whiskerRight_fst_assoc, const_comp, const_comp]; rfl }
  have hpπ_img : ∀ (n : ℕ) (x : K _⦋0⦌),
      Function.Bijective (KanComplex.π.map (n := n + 1) p (y := p.app _ (i.app _ x)) rfl) := by
    intro n x
    have hfx : p.app _ (i.app _ x) = f.app _ x := hom_app_eq F.fac x
    have hcomp : KanComplex.π.map (n := n + 1) p (y := f.app _ x) hfx ∘
        KanComplex.π.map (n := n + 1) i (y := i.app _ x) rfl =
        KanComplex.π.map (n := n + 1) f (y := f.app _ x) rfl := by
      ext a
      rw [Function.comp_apply, KanComplex.π.map_map]
      induction a with | mk q =>
      rw [KanComplex.π.map_mk, KanComplex.π.map_mk]
      congr 1; ext1
      change q.map ≫ i ≫ p = q.map ≫ f
      rw [F.fac]
    have hbij_f : Function.Bijective (KanComplex.π.map (n := n + 1) p (y := f.app _ x) hfx) :=
      (Function.Bijective.of_comp_iff _ (hiπ n x)).1 (hcomp ▸ hπ n x)
    exact bijective_π_map_congr p hfx rfl hbij_f
  have hpπ : ∀ (n : ℕ) (e : F.Z _⦋0⦌),
      Function.Bijective (KanComplex.π.map (n := n + 1) p (y := p.app _ e) rfl) := by
    intro n e
    let γ : Δ[1] ⟶ F.Z := lift (const e) (𝟙 Δ[1]) ≫ H
    have hγ₀ : stdSimplex.δ 1 ≫ γ = const (i.app _ (r.app _ e)) := by
      have h1 : stdSimplex.δ 1 ≫ lift (const e) (𝟙 Δ[1]) = const e ≫ ι₀ := by
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
        · rw [Category.assoc, lift_fst, comp_const, Category.assoc, ι₀_fst, Category.comp_id]
        · rw [Category.assoc, lift_snd, Category.comp_id, Category.assoc, ι₀_snd, comp_const,
            stdSimplex_δ_one_eq_const_zero]
      rw [← Category.assoc, h1, Category.assoc, hH₀, const_comp]; rfl
    have hγ₁ : stdSimplex.δ 0 ≫ γ = const e := by
      have h0 : stdSimplex.δ 0 ≫ lift (const e) (𝟙 Δ[1]) = const e ≫ ι₁ := by
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
        · rw [Category.assoc, lift_fst, comp_const, Category.assoc, ι₁_fst, Category.comp_id]
        · rw [Category.assoc, lift_snd, Category.comp_id, Category.assoc, ι₁_snd, comp_const,
            stdSimplex_δ_zero_eq_const_one]
      rw [← Category.assoc, h0, Category.assoc, hH₁, Category.comp_id]
    exact bijective_π_map_of_edge p γ hγ₀ hγ₁ (hpπ_img n (r.app _ e))
  have hp_rlp : (monomorphisms SSet.{u}).rlp p :=
    rlp_monomorphisms_of_bijective_π p hpπ₀ hpπ
  have
    : IsWeakHomotopyEquivalence
    p :=
    PaperLib.CategoryTheory.HigherToposAlgebra.isWeakHomotopyEquivalence_of_rlp_monomorphisms p
    hp_rlp
  rw [← F.fac]
  exact IsWeakHomotopyEquivalence.comp i p

/-- `TopCat.toSSet` preserves weak homotopy equivalences. -/
theorem isWeakHomotopyEquivalence_toSSet_map {X Y : TopCat.{u}} (f : X ⟶ Y)
    (hf : f.hom.IsWeakHomotopyEquivalence) :
    IsWeakHomotopyEquivalence (TopCat.toSSet.map f) := by
  refine isWeakHomotopyEquivalence_of_bijective_π (TopCat.toSSet.map f)
    (bijective_mapπ₀_toSSet_map f hf) fun n x₀ ↦ ?_
  obtain ⟨x, rfl⟩ := TopCat.toSSetObj₀Equiv.symm.surjective x₀
  have hfx : (TopCat.toSSet.map f).app _ (TopCat.toSSetObj₀Equiv.symm x) =
      TopCat.toSSetObj₀Equiv.symm (f x) :=
    TauCeti.TopCat.toSSet_map_app_toSSetObj₀Equiv_symm f x
  have hsq : TopCat.toSSetPiEquivHomotopyGroup Y (f x) n ∘
      KanComplex.π.map (n := n + 1) (TopCat.toSSet.map f) hfx =
      HomotopyGroup.map f.hom rfl ∘ TopCat.toSSetPiEquivHomotopyGroup X x n := by
    ext a; exact TopCat.toSSetPiEquivHomotopyGroup_map f a
  have hmap_bij : Function.Bijective (HomotopyGroup.map (N := Fin (n + 1)) f.hom (x := x) rfl) :=
    hf.bijective (n + 1) x
  have hcomp_bij : Function.Bijective (TopCat.toSSetPiEquivHomotopyGroup Y (f x) n ∘
      KanComplex.π.map (n := n + 1) (TopCat.toSSet.map f) hfx) := by
    rw [hsq]
    exact hmap_bij.comp (TopCat.toSSetPiEquivHomotopyGroup X x n).bijective
  have hbij' := (Function.Bijective.of_comp_iff'
    (TopCat.toSSetPiEquivHomotopyGroup Y (f x) n).bijective _).1 hcomp_bij
  exact bijective_π_map_congr (TopCat.toSSet.map f) hfx rfl hbij'

/-- Between Kan complexes, every `SSet.IsWeakHomotopyEquivalence` realizes to a topological weak
homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_toTop_map_of_kanComplex {K L : SSet.{u}}
    [KanComplex K] [KanComplex L] (f : K ⟶ L) [IsWeakHomotopyEquivalence f] :
    (toTop.map f).hom.IsWeakHomotopyEquivalence := by
  obtain ⟨g, ⟨H₁⟩, ⟨H₂⟩⟩ := (isWeakHomotopyEquivalence_iff_exists_homotopy_inverse f).1 ‹_›
  exact (modelCategoryQuillen.weakEquivalence_iff f).1 (weakEquivalence_of_homotopyEquiv f g H₁ H₂)

end SSet
