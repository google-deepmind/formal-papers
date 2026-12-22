module

public import PaperLib.AlgebraicTopology.SimplicialSet.MinimalKan
public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.WeakHomotopyEquivalence
public import TauCeti.AlgebraicTopology.SimplicialSet.Fiber

import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
import TauCeti.AlgebraicTopology.SimplicialSet.StdSimplex

/-!
# Cube and Homotopy Helpers for Minimal Kan Fibrations

This module provides fiberwise homotopy lifting, cube joining, homotopy concatenation, and
degeneracy uniqueness lemmas used to construct and trivialize minimal Kan fibrations.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MorphismProperty
  HomotopicalAlgebra Opposite
open scoped Simplicial

namespace SSet

open modelCategoryQuillen

/-! ### 1. Basic simplicial helpers and anodyne pushout-products -/

section Helpers

lemma minimal_hom_app_eq {X Y : SSet.{u}} {f g : X ⟶ Y} (h : f = g) {m} (x : X.obj m) :
    f.app m x = g.app m x := by
  subst h; rfl

lemma minimal_ite_true_of {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by
  split_ifs; rfl

lemma minimal_ite_false_of {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by
  split_ifs; rfl

lemma minimal_stdSimplex_ext_asOrderHom {k : ℕ} {m : SimplexCategoryᵒᵖ}
    {s t : (Δ[k] : SSet.{u}).obj m}
    (h : ∀ j : Fin (m.unop.len + 1), stdSimplex.asOrderHom s j = stdSimplex.asOrderHom t j) :
    s = t :=
  stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext h)))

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

private lemma mem_horn_one_vertex (k : Fin 2) :
    stdSimplex.obj₀Equiv.{u}.symm k ∈
      (Λ[1, k] : (Δ[1] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := by
  have h := SSet.horn_one_ι_eq_const.{u} k
  let j : Fin 2 := if k = 0 then 1 else 0
  have hj : j ≠ k := by fin_cases k <;> simp [j]
  have hx : Λ[1, k].ι.app (op ⦋0⦌)
      ((horn.ι k j hj).app _ (stdSimplex.obj₀Equiv.symm 0)) =
      stdSimplex.obj₀Equiv.symm k := by
    simpa [const_app] using
      minimal_hom_app_eq h ((horn.ι k j hj).app _ (stdSimplex.obj₀Equiv.symm 0))
  exact hx ▸ ((horn.ι k j hj).app _ (stdSimplex.obj₀Equiv.symm 0)).property

private lemma mem_horn_one_iff {m : SimplexCategoryᵒᵖ} (k : Fin 2) (s : (Δ[1] : SSet.{u}).obj m) :
    s ∈ (Λ[1, k] : (Δ[1] : SSet.{u}).Subcomplex).obj m ↔
      ∀ j : Fin (m.unop.len + 1), stdSimplex.asOrderHom s j = k := by
  constructor
  · intro hs j
    have h := minimal_hom_app_eq (SSet.horn_one_ι_eq_const.{u} k)
      (⟨s, hs⟩ : (Λ[1, k] : SSet.{u}).obj m)
    change s = (const (stdSimplex.obj₀Equiv.symm k)).app m _ at h
    rw [h]; rfl
  · intro hs
    have hconst : s = (const (stdSimplex.obj₀Equiv.symm k)).app m s :=
      minimal_stdSimplex_ext_asOrderHom hs
    rw [hconst]
    have hmem0 := mem_horn_one_vertex.{u} k
    exact (Λ[1, k] : (Δ[1] : SSet.{u}).Subcomplex).map (SimplexCategory.const m.unop ⦋0⦌ 0).op hmem0

/-- Helper for lifting on `(A ⊗ Δ[1]) ∪ (X ⊗ {e})` inside `X ⊗ Δ[1]` along a Kan fibration. -/
lemma exists_lift_unionProd_hornOne {X E B : SSet.{u}} (p : E ⟶ B) [Fibration p]
    (A : X.Subcomplex) (e : Fin 2)
    (f : X ⟶ E) (g : (A : SSet.{u}) ⊗ Δ[1] ⟶ E)
    (hcompat : (if e = 0 then ι₀ else ι₁) ≫ g = A.ι ≫ f)
    (base : X ⊗ Δ[1] ⟶ B)
    (hfbase : f ≫ p = (if e = 0 then ι₀ else ι₁) ≫ base)
    (hgbase : g ≫ p = A.ι ▷ Δ[1] ≫ base) :
    ∃ H : X ⊗ Δ[1] ⟶ E,
      (if e = 0 then ι₀ else ι₁) ≫ H = f ∧
      A.ι ▷ Δ[1] ≫ H = g ∧
      H ≫ p = base := by
  let S : (X ⊗ Δ[1]).Subcomplex := A.unionProd Λ[1, e]
  have hS : anodyneExtensions S.ι := anodyneExtensions_unionProd_ι A Λ[1, e] (.horn_ι e)
  have hpush := Subcomplex.unionProd.isPushout A (Λ[1, e] : (Δ[1] : SSet.{u}).Subcomplex)
  let ψ : X ⊗ (Λ[1, e] : SSet.{u}) ⟶ E := fst _ _ ≫ f
  have hcomm : (A.ι ▷ (Λ[1, e] : SSet.{u})) ≫ ψ = ((A : SSet.{u}) ◁ Λ[1, e].ι) ≫ g := by
    ext m ⟨a, ⟨s, hs⟩⟩
    have hs_eq : s = (const (stdSimplex.obj₀Equiv.{u}.symm e)).app m a :=
      minimal_stdSimplex_ext_asOrderHom ((mem_horn_one_iff e s).1 hs)
    change f.app m a.val = g.app m (a, s)
    rw [hs_eq]
    fin_cases e
    · exact (minimal_hom_app_eq hcompat a).symm
    · exact (minimal_hom_app_eq hcompat a).symm
  let φ : (S : SSet.{u}) ⟶ E := hpush.desc ψ g hcomm
  have sq : CommSq φ S.ι p base := by
    refine ⟨hpush.hom_ext ?_ ?_⟩
    · rw [hpush.inl_desc_assoc, Subcomplex.unionProd.ι₁_ι_assoc]
      ext m ⟨x, ⟨s, hs⟩⟩
      have hs_eq : s = (const (stdSimplex.obj₀Equiv.{u}.symm e)).app m x :=
        minimal_stdSimplex_ext_asOrderHom ((mem_horn_one_iff e s).1 hs)
      change (f ≫ p).app m x = base.app m (x, s)
      rw [hs_eq]
      fin_cases e
      · exact minimal_hom_app_eq hfbase x
      · exact minimal_hom_app_eq hfbase x
    · rw [hpush.inr_desc_assoc, Subcomplex.unionProd.ι₂_ι_assoc]
      exact hgbase
  have := hS p (mem_fibrations p)
  refine ⟨sq.lift, ?_, ?_, sq.fac_right⟩
  · ext m x
    let s : (Δ[1] : SSet.{u}).obj m := (const (stdSimplex.obj₀Equiv.{u}.symm e)).app m x
    have hsmem : s ∈ (Λ[1, e] : (Δ[1] : SSet.{u}).Subcomplex).obj m :=
      (mem_horn_one_iff e s).2 fun _ ↦ rfl
    have hSmem : (x, s) ∈ S.obj m :=
      (Subcomplex.mem_unionProd_iff A Λ[1, e] (x, s)).2 (Or.inl hsmem)
    have h1 := minimal_hom_app_eq sq.fac_left (⟨(x, s), hSmem⟩ : (S : SSet.{u}).obj m)
    have h2 := minimal_hom_app_eq (hpush.inl_desc ψ g hcomm)
      (x, (⟨s, hsmem⟩ : (Λ[1, e] : SSet.{u}).obj m))
    fin_cases e
    · exact h1.trans h2
    · exact h1.trans h2
  · rw [← Subcomplex.unionProd.ι₂_ι A Λ[1, e], Category.assoc, sq.fac_left,
      hpush.inr_desc]

/-- Two homotopies `H₀, H₁ : X ⊗ Δ[1] ⟶ E` over `base : X ⊗ Δ[1] ⟶ B` that agree at `e : Fin 2`
and agree on `A ⊗ Δ[1]` can be joined at the opposite end `e'` (`1 - e`) by a fiberwise homotopy
stationary on `A`. -/
lemma exists_cube_join {X E B : SSet.{u}} (p : E ⟶ B) [Fibration p]
    (A : X.Subcomplex) (e : Fin 2)
    (H₀ H₁ : X ⊗ Δ[1] ⟶ E) (base : X ⊗ Δ[1] ⟶ B)
    (hH₀_base : H₀ ≫ p = base) (hH₁_base : H₁ ≫ p = base)
    (hagree_e : (if e = 0 then ι₀ else ι₁) ≫ H₀ = (if e = 0 then ι₀ else ι₁) ≫ H₁)
    (hagree_A : A.ι ▷ Δ[1] ≫ H₀ = A.ι ▷ Δ[1] ≫ H₁) :
    ∃ K : X ⊗ Δ[1] ⟶ E,
      ι₀ ≫ K = (if e = 0 then ι₁ else ι₀) ≫ H₀ ∧
      ι₁ ≫ K = (if e = 0 then ι₁ else ι₀) ≫ H₁ ∧
      A.ι ▷ Δ[1] ≫ K = fst (A : SSet.{u}) Δ[1] ≫ (if e = 0 then ι₁ else ι₀) ≫ A.ι ▷ Δ[1] ≫ H₀ ∧
      K ≫ p = fst X Δ[1] ≫ (if e = 0 then ι₁ else ι₀) ≫ base := by
  let T : (Δ[1] ⊗ Δ[1] : SSet.{u}).Subcomplex := Subcomplex.unionProd ∂Δ[1] Λ[1, e]
  have hT : anodyneExtensions T.ι := anodyneExtensions_unionProd_ι ∂Δ[1] Λ[1, e] (.horn_ι e)
  let S : (X ⊗ (Δ[1] ⊗ Δ[1]) : SSet.{u}).Subcomplex := Subcomplex.unionProd A T
  have hS : anodyneExtensions S.ι := anodyneExtensions_unionProd_ι A T hT
  have hpushS := Subcomplex.unionProd.isPushout A T
  let f₀ : X ⟶ E := (if e = 0 then ι₀ else ι₁) ≫ H₀
  have hψ_nat : ∀ {m k : SimplexCategoryᵒᵖ} (φ : m ⟶ k)
      (ut : (X ⊗ (T : SSet.{u})).obj m),
      (let u := ut.1; let s := ut.2.val.1; let t := ut.2.val.2
       let u' := X.map φ u; let s' := (Δ[1] : SSet.{u}).map φ s;
       let t' := (Δ[1] : SSet.{u}).map φ t
       (if ∀ j, stdSimplex.asOrderHom t' j = e then f₀.app k u'
        else if stdSimplex.asOrderHom s' 0 = 0 then H₀.app k (u', t')
        else H₁.app k (u', t'))) =
      E.map φ (let u := ut.1; let s := ut.2.val.1; let t := ut.2.val.2
        if ∀ j, stdSimplex.asOrderHom t j = e then f₀.app m u
        else if stdSimplex.asOrderHom s 0 = 0 then H₀.app m (u, t)
        else H₁.app m (u, t)) := by
    intro m k φ ⟨u, ⟨⟨s, t⟩, hst⟩⟩
    dsimp only
    let u' := X.map φ u
    let s' := (Δ[1] : SSet.{u}).map φ s
    let t' := (Δ[1] : SSet.{u}).map φ t
    by_cases hte : ∀ j, stdSimplex.asOrderHom t j = e
    · have hste : ∀ j, stdSimplex.asOrderHom t' j = e := fun j ↦ hte _
      rw [minimal_ite_true_of hste, minimal_ite_true_of hte]
      exact NatTrans.naturality_apply f₀ φ u
    · have hsbd : s ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj m := by
        rcases (Subcomplex.mem_unionProd_iff ∂Δ[1] Λ[1, e] (s, t)).1 hst with ht | hs
        · exact False.elim (hte ((mem_horn_one_iff e t).1 ht))
        · exact hs
      have hsconst : ∀ j : Fin (m.unop.len + 1),
          stdSimplex.asOrderHom s j = stdSimplex.asOrderHom s 0 := by
        intro j
        have hns : ¬ Function.Surjective (stdSimplex.asOrderHom s) := hsbd
        by_contra hne
        apply hns
        intro b
        generalize h0 : stdSimplex.asOrderHom s 0 = a at hne
        generalize hj : stdSimplex.asOrderHom s j = c at hne
        fin_cases a <;> fin_cases c <;> fin_cases b <;>
          first | exact ⟨0, h0⟩ | exact ⟨j, hj⟩ | exact False.elim (hne rfl)
      by_cases hte' : ∀ j, stdSimplex.asOrderHom t' j = e
      · rw [minimal_ite_true_of hte', minimal_ite_false_of hte]
        have ht'_eq : t' = (const (stdSimplex.obj₀Equiv.{u}.symm e)).app k u' :=
          minimal_stdSimplex_ext_asOrderHom hte'
        have hfH₀ : f₀.app k u' = H₀.app k (u', t') := by
          rw [ht'_eq]
          fin_cases e
          · exact (minimal_hom_app_eq rfl u')
          · exact (minimal_hom_app_eq rfl u')
        have hfH₁ : f₀.app k u' = H₁.app k (u', t') := by
          rw [ht'_eq]
          fin_cases e
          · exact minimal_hom_app_eq hagree_e u'
          · exact minimal_hom_app_eq hagree_e u'
        split_ifs
        · exact hfH₀.trans (NatTrans.naturality_apply H₀ φ ((u, t) : (X ⊗ Δ[1]).obj m))
        · exact hfH₁.trans (NatTrans.naturality_apply H₁ φ ((u, t) : (X ⊗ Δ[1]).obj m))
      · rw [minimal_ite_false_of hte', minimal_ite_false_of hte]
        have hs'0 : stdSimplex.asOrderHom s' 0 = stdSimplex.asOrderHom s 0 := hsconst _
        rw [hs'0]
        split_ifs
        · exact NatTrans.naturality_apply H₀ φ ((u, t) : (X ⊗ Δ[1]).obj m)
        · exact NatTrans.naturality_apply H₁ φ ((u, t) : (X ⊗ Δ[1]).obj m)
  let ψ : X ⊗ (T : SSet.{u}) ⟶ E :=
    { app := fun m ↦ TypeCat.ofHom fun ⟨u, ⟨⟨s, t⟩, _⟩⟩ ↦
        if ∀ j, stdSimplex.asOrderHom t j = e then f₀.app m u
        else if stdSimplex.asOrderHom s 0 = 0 then H₀.app m (u, t)
        else H₁.app m (u, t)
      naturality := fun _ _ φ ↦ by
        ext ut
        exact hψ_nat φ ut }
  let χ : (A : SSet.{u}) ⊗ (Δ[1] ⊗ Δ[1]) ⟶ E :=
    (α_ (A : SSet.{u}) Δ[1] Δ[1]).inv ≫ ((fst (A : SSet.{u}) Δ[1] ≫ A.ι) ▷ Δ[1]) ≫ H₀
  have hcompat : (A.ι ▷ (T : SSet.{u})) ≫ ψ = ((A : SSet.{u}) ◁ T.ι) ≫ χ := by
    ext m ⟨a, ⟨⟨s, t⟩, _⟩⟩
    change (if ∀ j, stdSimplex.asOrderHom t j = e then f₀.app m a.val
      else if stdSimplex.asOrderHom s 0 = 0 then H₀.app m (a.val, t)
      else H₁.app m (a.val, t)) = H₀.app m (a.val, t)
    by_cases hte : ∀ j, stdSimplex.asOrderHom t j = e
    · rw [minimal_ite_true_of hte]
      have ht_eq : t = (const (stdSimplex.obj₀Equiv.{u}.symm e)).app m a.val :=
        minimal_stdSimplex_ext_asOrderHom hte
      rw [ht_eq]
      fin_cases e <;> rfl
    · rw [minimal_ite_false_of hte]
      split_ifs
      · rfl
      · exact (minimal_hom_app_eq hagree_A (a, t)).symm
  let φ : (S : SSet.{u}) ⟶ E := hpushS.desc ψ χ hcompat
  let baseCube : X ⊗ (Δ[1] ⊗ Δ[1]) ⟶ B :=
    (X ◁ snd Δ[1] Δ[1]) ≫ base
  have hf₀p : f₀ ≫ p = (if e = 0 then ι₀ else ι₁) ≫ base := by
    dsimp only [f₀]
    rw [Category.assoc, hH₀_base]
  have sq : CommSq φ S.ι p baseCube := by
    refine ⟨hpushS.hom_ext ?_ ?_⟩
    · rw [hpushS.inl_desc_assoc, Subcomplex.unionProd.ι₁_ι_assoc]
      ext m ⟨u, ⟨⟨s, t⟩, _⟩⟩
      change p.app m (if ∀ j, stdSimplex.asOrderHom t j = e then f₀.app m u
        else if stdSimplex.asOrderHom s 0 = 0 then H₀.app m (u, t)
        else H₁.app m (u, t)) = base.app m (u, t)
      by_cases hte : ∀ j, stdSimplex.asOrderHom t j = e
      · rw [minimal_ite_true_of hte]
        have ht_eq : t = (const (stdSimplex.obj₀Equiv.{u}.symm e)).app m u :=
          minimal_stdSimplex_ext_asOrderHom hte
        rw [ht_eq]
        fin_cases e
        · exact minimal_hom_app_eq hf₀p u
        · exact minimal_hom_app_eq hf₀p u
      · rw [minimal_ite_false_of hte]
        split_ifs
        · exact minimal_hom_app_eq hH₀_base (u, t)
        · exact minimal_hom_app_eq hH₁_base (u, t)
    · rw [hpushS.inr_desc_assoc, Subcomplex.unionProd.ι₂_ι_assoc]
      ext m ⟨a, ⟨s, t⟩⟩
      exact minimal_hom_app_eq hH₀_base (a.val, t)
  have := hS p (mem_fibrations p)
  let M : X ⊗ (Δ[1] ⊗ Δ[1]) ⟶ E := sq.lift
  let e' : Fin 2 := if e = 0 then 1 else 0
  have he'_ne : e' ≠ e := by fin_cases e <;> decide
  let endIncl : X ⊗ Δ[1] ⟶ X ⊗ (Δ[1] ⊗ Δ[1]) :=
    X ◁ (if e = 0 then ι₁ else ι₀)
  refine ⟨endIncl ≫ M, ?_, ?_, ?_, ?_⟩
  · ext m u
    let p₀ : (Δ[1] ⊗ Δ[1] : SSet.{u}).obj m :=
      ((const (stdSimplex.obj₀Equiv.{u}.symm (0 : Fin 2))).app m u,
        (const (stdSimplex.obj₀Equiv.{u}.symm e')).app m u)
    have hmemT : p₀ ∈ T.obj m :=
      (Subcomplex.mem_unionProd_iff ∂Δ[1] Λ[1, e] p₀).2 (Or.inr (mem_boundary_const_one 0 u))
    have hmemS : (u, p₀) ∈ S.obj m :=
      (Subcomplex.mem_unionProd_iff A T (u, p₀)).2 (Or.inl hmemT)
    have h1 : M.app m (u, p₀) = φ.app m ⟨(u, p₀), hmemS⟩ :=
      (minimal_hom_app_eq sq.fac_left (⟨(u, p₀), hmemS⟩ : (S : SSet.{u}).obj m))
    have h2 : φ.app m ⟨(u, p₀), hmemS⟩ = ψ.app m (u, ⟨p₀, hmemT⟩) :=
      minimal_hom_app_eq (hpushS.inl_desc ψ χ hcompat)
        (u, (⟨p₀, hmemT⟩ : (T : SSet.{u}).obj m))
    have hne : ¬ (∀ _ : Fin (m.unop.len + 1), e' = e) := fun h ↦ he'_ne (h 0)
    have hval : M.app m (u, p₀) =
        H₀.app m (u, (const (stdSimplex.obj₀Equiv.{u}.symm e')).app m u) := by
      rw [h1, h2]
      change (if ∀ _ : Fin (m.unop.len + 1), e' = e then _
        else if (0 : Fin 2) = 0 then H₀.app m _ else _) = _
      rw [minimal_ite_false_of hne, minimal_ite_true_of rfl]
    fin_cases e
    · exact hval
    · exact hval
  · ext m u
    let p₁ : (Δ[1] ⊗ Δ[1] : SSet.{u}).obj m :=
      ((const (stdSimplex.obj₀Equiv.{u}.symm (1 : Fin 2))).app m u,
        (const (stdSimplex.obj₀Equiv.{u}.symm e')).app m u)
    have hmemT : p₁ ∈ T.obj m :=
      (Subcomplex.mem_unionProd_iff ∂Δ[1] Λ[1, e] p₁).2 (Or.inr (mem_boundary_const_one 1 u))
    have hmemS : (u, p₁) ∈ S.obj m :=
      (Subcomplex.mem_unionProd_iff A T (u, p₁)).2 (Or.inl hmemT)
    have h1 : M.app m (u, p₁) = φ.app m ⟨(u, p₁), hmemS⟩ :=
      minimal_hom_app_eq sq.fac_left (⟨(u, p₁), hmemS⟩ : (S : SSet.{u}).obj m)
    have h2 : φ.app m ⟨(u, p₁), hmemS⟩ = ψ.app m (u, ⟨p₁, hmemT⟩) :=
      minimal_hom_app_eq (hpushS.inl_desc ψ χ hcompat)
        (u, (⟨p₁, hmemT⟩ : (T : SSet.{u}).obj m))
    have hne : ¬ (∀ _ : Fin (m.unop.len + 1), e' = e) := fun h ↦ he'_ne (h 0)
    have hval : M.app m (u, p₁) =
        H₁.app m (u, (const (stdSimplex.obj₀Equiv.{u}.symm e')).app m u) := by
      rw [h1, h2]
      change (if ∀ _ : Fin (m.unop.len + 1), e' = e then _
        else if (1 : Fin 2) = 0 then _ else H₁.app m _) = _
      rw [minimal_ite_false_of hne, minimal_ite_false_of (by decide)]
    fin_cases e
    · exact hval
    · exact hval
  · ext m ⟨a, s⟩
    let p : (Δ[1] ⊗ Δ[1] : SSet.{u}).obj m :=
      (s, (const (stdSimplex.obj₀Equiv.{u}.symm e')).app m s)
    have hmemS : (a.val, p) ∈ S.obj m :=
      (Subcomplex.mem_unionProd_iff A T (a.val, p)).2 (Or.inr a.property)
    have h1 : M.app m (a.val, p) = φ.app m ⟨(a.val, p), hmemS⟩ :=
      minimal_hom_app_eq sq.fac_left (⟨(a.val, p), hmemS⟩ : (S : SSet.{u}).obj m)
    have h2 : φ.app m ⟨(a.val, p), hmemS⟩ = χ.app m (a, p) :=
      minimal_hom_app_eq (hpushS.inr_desc ψ χ hcompat) (a, p)
    have hconst : (const (stdSimplex.obj₀Equiv.{u}.symm e')).app m s =
        (const (stdSimplex.obj₀Equiv.{u}.symm e')).app m a :=
      minimal_stdSimplex_ext_asOrderHom fun _ ↦ rfl
    have hval : M.app m (a.val, p) =
        H₀.app m (a.val, (const (stdSimplex.obj₀Equiv.{u}.symm e')).app m a) := by
      rw [h1, h2]
      change H₀.app m (a.val, (const (stdSimplex.obj₀Equiv.{u}.symm e')).app m s) = _
      rw [hconst]
    fin_cases e
    · exact hval
    · exact hval
  · ext m ⟨u, s⟩
    have hfac := minimal_hom_app_eq sq.fac_right
      (u, (s, (const (stdSimplex.obj₀Equiv.{u}.symm e')).app m s))
    have hconst : (const (stdSimplex.obj₀Equiv.{u}.symm e')).app m s =
        (const (stdSimplex.obj₀Equiv.{u}.symm e')).app m u :=
      minimal_stdSimplex_ext_asOrderHom fun _ ↦ rfl
    fin_cases e
    · change p.app m (M.app m (u,
          (s, (const (stdSimplex.obj₀Equiv.{u}.symm (1 : Fin 2))).app m s))) =
          base.app m (u, (const (stdSimplex.obj₀Equiv.{u}.symm (1 : Fin 2))).app m u)
      exact hfac.trans (congrArg (fun t ↦ base.app m (u, t)) hconst)
    · change p.app m (M.app m (u,
          (s, (const (stdSimplex.obj₀Equiv.{u}.symm (0 : Fin 2))).app m s))) =
          base.app m (u, (const (stdSimplex.obj₀Equiv.{u}.symm (0 : Fin 2))).app m u)
      exact hfac.trans (congrArg (fun t ↦ base.app m (u, t)) hconst)

/-- For a Kan fibration `p : E ⟶ B`, fiberwise homotopy relative to `∂Δ[n]` satisfies the
Euclidean property (`σ ~ τ` and `σ ~ ρ` imply `τ ~ ρ`), hence is symmetric and transitive. -/
theorem FiberwiseRelBoundaryHomotopic.symm_trans {E B : SSet.{u}} {p : E ⟶ B} [Fibration p]
    {n : ℕ} {σ τ ρ : Δ[n] ⟶ E}
    (h₁ : FiberwiseRelBoundaryHomotopic p σ τ) (h₂ : FiberwiseRelBoundaryHomotopic p σ ρ) :
    FiberwiseRelBoundaryHomotopic p τ ρ := by
  rw [fiberwiseRelBoundaryHomotopic_iff] at h₁ h₂ ⊢
  obtain ⟨hbd₁, hp₁, H₁, hH₁0, hH₁1, hH₁rel, hH₁p⟩ := h₁
  obtain ⟨hbd₂, hp₂, H₂, hH₂0, hH₂1, hH₂rel, hH₂p⟩ := h₂
  obtain ⟨K, hK0, hK1, hKrel, hKp⟩ := exists_cube_join p ∂Δ[n] 0 H₁ H₂ (fst Δ[n] Δ[1] ≫ σ ≫ p)
    hH₁p hH₂p (by simpa using hH₁0.trans hH₂0.symm) (by simpa using hH₁rel.trans hH₂rel.symm)
  refine ⟨hbd₁.symm.trans hbd₂, hp₁.symm.trans hp₂, K, ?_, ?_, ?_, ?_⟩
  · simpa [hH₁1] using hK0
  · simpa [hH₂1] using hK1
  · simp only [↓reduceIte] at hKrel
    rw [hKrel, hH₁rel, ι₁_fst_assoc, hbd₁]
  · simp only [↓reduceIte] at hKp
    rw [hKp, ι₁_fst_assoc, hp₁]

theorem FiberwiseRelBoundaryHomotopic.symm {E B : SSet.{u}} {p : E ⟶ B} [Fibration p]
    {n : ℕ} {σ τ : Δ[n] ⟶ E} (h : FiberwiseRelBoundaryHomotopic p σ τ) :
    FiberwiseRelBoundaryHomotopic p τ σ :=
  h.symm_trans (FiberwiseRelBoundaryHomotopic.refl p σ)

theorem FiberwiseRelBoundaryHomotopic.trans {E B : SSet.{u}} {p : E ⟶ B} [Fibration p]
    {n : ℕ} {σ τ ρ : Δ[n] ⟶ E}
    (h₁ : FiberwiseRelBoundaryHomotopic p σ τ) (h₂ : FiberwiseRelBoundaryHomotopic p τ ρ) :
    FiberwiseRelBoundaryHomotopic p σ ρ :=
  h₁.symm.symm_trans h₂

/-- Two degenerate `n`-simplices in any simplicial set with identical boundary are equal. -/
lemma eq_of_degenerate_of_boundary_eq {X : SSet.{u}} {n : ℕ} {x y : X _⦋n⦌}
    (hx : x ∈ X.degenerate n) (hy : y ∈ X.degenerate n)
    (hbd : ∂Δ[n].ι ≫ yonedaEquiv.symm x = ∂Δ[n].ι ≫ yonedaEquiv.symm y) :
    x = y := by
  obtain _ | k := n
  · simp [degenerate_zero] at hx
  · rw [degenerate_eq_iUnion_range_σ] at hx hy
    rcases Set.mem_iUnion.1 hx with ⟨i, u, hu⟩
    rcases Set.mem_iUnion.1 hy with ⟨j, v, hv⟩
    have hδ : ∀ l : Fin (k + 2), X.δ l x = X.δ l y := fun l ↦ by
      have h1 := congrArg yonedaEquiv (boundary.ι l ≫= hbd)
      simpa only [boundary.ι_ι_assoc, stdSimplex.yonedaEquiv_δ_comp,
        Equiv.apply_symm_apply] using h1
    have hlt : ∀ {a b : Fin (k + 1)} {x₁ y₁ : X _⦋k + 1⦌} {u₁ v₁ : X _⦋k⦌},
        a < b → X.σ a u₁ = x₁ → X.σ b v₁ = y₁ →
        (∀ l : Fin (k + 2), X.δ l x₁ = X.δ l y₁) → x₁ = y₁ := by
      intro a b x₁ y₁ u₁ v₁ hab ha hb hδ₁
      let s : ⦋k + 1⦌ ⟶ ⦋k⦌ := SimplexCategory.σ a
      let t : ⦋k + 1⦌ ⟶ ⦋k⦌ := SimplexCategory.σ b
      let d₁ : ⦋k⦌ ⟶ ⦋k + 1⦌ := SimplexCategory.δ a.castSucc
      let d₂ : ⦋k⦌ ⟶ ⦋k + 1⦌ := SimplexCategory.δ b.succ
      let p₁ : ⦋k + 1⦌ ⟶ ⦋k + 1⦌ := s ≫ d₁
      let p₂ : ⦋k + 1⦌ ⟶ ⦋k + 1⦌ := t ≫ d₂
      have hd₁s : d₁ ≫ s = 𝟙 ⦋k⦌ := SimplexCategory.δ_comp_σ_self
      have hd₂t : d₂ ≫ t = 𝟙 ⦋k⦌ := SimplexCategory.δ_comp_σ_succ
      have hp₁x : X.map p₁.op x₁ = x₁ := by
        rw [← ha]
        change X.map p₁.op (X.map s.op u₁) = X.map s.op u₁
        rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
        have : p₁ ≫ s = s := by simp [p₁, Category.assoc, hd₁s]
        rw [this]
      have hp₂y : X.map p₂.op y₁ = y₁ := by
        rw [← hb]
        change X.map p₂.op (X.map t.op v₁) = X.map t.op v₁
        rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
        have : p₂ ≫ t = t := by simp [p₂, Category.assoc, hd₂t]
        rw [this]
      have hp₁y : X.map p₁.op y₁ = x₁ := by
        have h1 : X.map d₁.op y₁ = X.map d₁.op x₁ := (hδ₁ a.castSucc).symm
        change X.map (s ≫ d₁).op y₁ = x₁
        rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply, h1,
          ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
        exact hp₁x
      have hp₂x : X.map p₂.op x₁ = y₁ := by
        have h1 : X.map d₂.op x₁ = X.map d₂.op y₁ := hδ₁ b.succ
        change X.map (t ≫ d₂).op x₁ = y₁
        rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply, h1,
          ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
        exact hp₂y
      have hp₁_val : ∀ z : Fin (k + 2),
          (p₁.toOrderHom z : ℕ) = if (z : ℕ) = a then (a : ℕ) + 1 else z := by
        intro z
        change ((Fin.succAbove a.castSucc (Fin.predAbove a z) : Fin (k + 2)) : ℕ) = _
        by_cases hza : z ≤ a.castSucc
        · have hzne : z ≠ Fin.last (k + 1) := fun hz ↦ by
            rw [hz] at hza; exact Nat.not_lt_of_le hza a.isLt
          have hpred : Fin.predAbove a z = z.castPred hzne :=
            Fin.predAbove_of_le_castSucc _ _ hza
          rw [hpred]
          by_cases hzeq : z = a.castSucc
          · subst hzeq
            have h1 : a.castSucc.castPred hzne = a := by ext; simp
            rw [h1, Fin.succAbove_of_le_castSucc _ _ le_rfl]
            simp
          · have hzlt : z < a.castSucc := lt_of_le_of_ne hza hzeq
            have hlt' : (z.castPred hzne).castSucc < a.castSucc := by
              rw [Fin.lt_def]; exact hzlt
            rw [Fin.succAbove_of_castSucc_lt _ _ hlt']
            have hne : (z : ℕ) ≠ a := fun h ↦ hzeq (Fin.ext h)
            simp [hne]
        · have hzgt : a.castSucc < z := lt_of_not_ge hza
          have hzne : z ≠ 0 := fun hz ↦ by rw [hz] at hzgt; exact Nat.not_lt_zero _ hzgt
          have hpred : Fin.predAbove a z = z.pred hzne :=
            Fin.predAbove_of_castSucc_lt _ _ hzgt
          rw [hpred]
          have hle : a.castSucc ≤ (z.pred hzne).castSucc := by
            rw [Fin.le_def]; simp only [Fin.val_castSucc, Fin.val_pred]
            exact Nat.le_sub_one_of_lt hzgt
          rw [Fin.succAbove_of_le_castSucc _ _ hle]
          have hne : (z : ℕ) ≠ a := ne_of_gt hzgt
          simp only [Fin.val_succ, Fin.val_pred, hne, ↓reduceIte]
          have : 0 < (z : ℕ) := Nat.lt_of_le_of_lt (Nat.zero_le _) hzgt
          omega
      have hp₂_val : ∀ z : Fin (k + 2),
          (p₂.toOrderHom z : ℕ) = if (z : ℕ) = (b : ℕ) + 1 then (b : ℕ) else z := by
        intro z
        change ((Fin.succAbove b.succ (Fin.predAbove b z) : Fin (k + 2)) : ℕ) = _
        by_cases hzb : z ≤ b.castSucc
        · have hzne : z ≠ Fin.last (k + 1) := fun hz ↦ by
            rw [hz] at hzb; exact Nat.not_lt_of_le hzb b.isLt
          have hpred : Fin.predAbove b z = z.castPred hzne :=
            Fin.predAbove_of_le_castSucc _ _ hzb
          rw [hpred]
          have hlt' : (z.castPred hzne).castSucc < b.succ := by
            rw [Fin.lt_def]
            change (z : ℕ) < (b : ℕ) + 1
            exact Nat.lt_succ_of_le hzb
          rw [Fin.succAbove_of_castSucc_lt _ _ hlt']
          have hne : (z : ℕ) ≠ (b : ℕ) + 1 := by
            have : (z : ℕ) ≤ b := hzb; omega
          simp [hne]
        · have hzgt : b.castSucc < z := lt_of_not_ge hzb
          have hzne : z ≠ 0 := fun hz ↦ by rw [hz] at hzgt; exact Nat.not_lt_zero _ hzgt
          have hpred : Fin.predAbove b z = z.pred hzne :=
            Fin.predAbove_of_castSucc_lt _ _ hzgt
          rw [hpred]
          by_cases hzeq : z = b.succ
          · subst hzeq
            have hlt' : (b.succ.pred hzne).castSucc < b.succ := by
              rw [Fin.lt_def]; simp
            rw [Fin.succAbove_of_castSucc_lt _ _ hlt']
            simp
          · have hge : b.succ ≤ (z.pred hzne).castSucc := by
              rw [Fin.le_def]; simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_pred]
              have h1 : (b : ℕ) < z := hzgt
              have h2 : (z : ℕ) ≠ (b : ℕ) + 1 := fun h ↦ hzeq (Fin.ext h)
              omega
            rw [Fin.succAbove_of_le_castSucc _ _ hge]
            have hne : (z : ℕ) ≠ (b : ℕ) + 1 := fun h ↦ hzeq (Fin.ext h)
            simp only [Fin.val_succ, Fin.val_pred, hne, ↓reduceIte]
            have : 0 < (z : ℕ) := Nat.lt_of_le_of_lt (Nat.zero_le _) hzgt
            omega
      have hcomm : p₁ ≫ p₂ = p₂ ≫ p₁ := by
        apply SimplexCategory.Hom.ext
        apply OrderHom.ext
        funext z
        apply Fin.ext
        change (p₂.toOrderHom (p₁.toOrderHom z) : ℕ) = (p₁.toOrderHom (p₂.toOrderHom z) : ℕ)
        rw [hp₂_val, hp₁_val, hp₁_val, hp₂_val]
        have hab' : (a : ℕ) < (b : ℕ) := hab
        split_ifs <;> omega
      calc x₁ = X.map p₁.op y₁ := hp₁y.symm
        _ = X.map p₁.op (X.map p₂.op x₁) := by rw [hp₂x]
        _ = X.map (p₁ ≫ p₂).op x₁ := by
            rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
        _ = X.map (p₂ ≫ p₁).op x₁ := by rw [hcomm]
        _ = X.map p₂.op (X.map p₁.op x₁) := by
            rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
        _ = X.map p₂.op x₁ := by rw [hp₁x]
        _ = y₁ := hp₂x
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact hlt hij hu hv hδ
    · have huv : u = v := by
        have h1 := hδ i.castSucc
        rw [← hu, ← hv, SimplicialObject.δ, SimplicialObject.σ,
          ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
          ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
          SimplexCategory.δ_comp_σ_self] at h1
        simpa using h1
      rw [← hu, ← hv, huv]
    · exact (hlt hji hv hu fun l ↦ (hδ l).symm).symm

/-- Right-hand currying `X ⊗ Δ[1] ⟶ Y` into `X ⟶ Fun(Δ[1], Y)` via braiding. -/
noncomputable def minimalCurryR {X Y : SSet.{u}} (H : X ⊗ Δ[1] ⟶ Y) :
    X ⟶ (ihom Δ[1]).obj Y :=
  MonoidalClosed.curry ((β_ Δ[1] X).hom ≫ H)

/-- Right-hand uncurrying `X ⟶ Fun(Δ[1], Y)` into `X ⊗ Δ[1] ⟶ Y` via braiding. -/
noncomputable def minimalUncurryR {X Y : SSet.{u}}
    (h : X ⟶ (ihom Δ[1]).obj Y) : X ⊗ Δ[1] ⟶ Y :=
  (β_ X Δ[1]).hom ≫ MonoidalClosed.uncurry h

lemma minimalUncurryR_curryR {X Y : SSet.{u}} (H : X ⊗ Δ[1] ⟶ Y) :
    minimalUncurryR (minimalCurryR H) = H := by
  simp [minimalUncurryR, minimalCurryR]

lemma minimalCurryR_uncurryR {X Y : SSet.{u}} (h : X ⟶ (ihom Δ[1]).obj Y) :
    minimalCurryR (minimalUncurryR h) = h := by
  simp [minimalCurryR, minimalUncurryR]

lemma minimalCurryR_injective {X Y : SSet.{u}} :
    Function.Injective (minimalCurryR : (X ⊗ Δ[1] ⟶ Y) → (X ⟶ (ihom Δ[1]).obj Y)) :=
  fun _ _ h ↦ by simpa [minimalUncurryR_curryR] using congrArg minimalUncurryR h

lemma minimalUncurryR_injective {X Y : SSet.{u}} :
    Function.Injective (minimalUncurryR : (X ⟶ (ihom Δ[1]).obj Y) → (X ⊗ Δ[1] ⟶ Y)) :=
  fun _ _ h ↦ by simpa [minimalCurryR_uncurryR] using congrArg minimalCurryR h

lemma minimalCurryR_natural_left {X X' Y : SSet.{u}} (f : X ⟶ X') (H : X' ⊗ Δ[1] ⟶ Y) :
    minimalCurryR (f ▷ Δ[1] ≫ H) = f ≫ minimalCurryR H := by
  simp only [minimalCurryR]
  rw [← MonoidalClosed.curry_natural_left, ← Category.assoc,
    ← BraidedCategory.braiding_naturality_right, Category.assoc]

lemma minimalUncurryR_natural_left {X X' Y : SSet.{u}} (f : X ⟶ X')
    (h : X' ⟶ (ihom Δ[1]).obj Y) :
    minimalUncurryR (f ≫ h) = f ▷ Δ[1] ≫ minimalUncurryR h := by
  apply minimalCurryR_injective
  rw [minimalCurryR_uncurryR, minimalCurryR_natural_left, minimalCurryR_uncurryR]

lemma minimalUncurryR_natural_right {X Y Y' : SSet.{u}} (h : X ⟶ (ihom Δ[1]).obj Y)
    (g : Y ⟶ Y') :
    minimalUncurryR (h ≫ (ihom Δ[1]).map g) = minimalUncurryR h ≫ g := by
  simp [minimalUncurryR, MonoidalClosed.uncurry_natural_right]

lemma minimal_comp_ι₀_uncurryR {X X' Y : SSet.{u}} (f : X ⟶ X')
    (h : X' ⟶ (ihom Δ[1]).obj Y) :
    f ≫ ι₀ ≫ minimalUncurryR h = ι₀ ≫ minimalUncurryR (f ≫ h) := by
  rw [minimalUncurryR_natural_left, ← Category.assoc, ← ι₀_comp, Category.assoc]

lemma minimal_comp_ι₁_uncurryR {X X' Y : SSet.{u}} (f : X ⟶ X')
    (h : X' ⟶ (ihom Δ[1]).obj Y) :
    f ≫ ι₁ ≫ minimalUncurryR h = ι₁ ≫ minimalUncurryR (f ≫ h) := by
  rw [minimalUncurryR_natural_left, ← Category.assoc, ← ι₁_comp, Category.assoc]

end Helpers

/-! ### 2. Existence of a minimal subfibration strong deformation retract -/

section Existence

/-- Concatenation of a homotopy `G : Δ[n] ⊗ Δ[1] ⟶ E` (from `σ` to `τ`) with a relative boundary
homotopy `K : Δ[n] ⊗ Δ[1] ⟶ E` (from `τ` to `τ'`, stationary on `∂Δ[n]`) over the same base
`fst ≫ σ ≫ p`, producing a single fiberwise homotopy from `σ` to `τ'` agreeing with `G` on
`∂Δ[n] ⊗ Δ[1]`. -/
lemma concat_homotopy_rel {E B : SSet.{u}} (p : E ⟶ B) [Fibration p] {n : ℕ}
    {σ τ τ' : Δ[n] ⟶ E} (G K : Δ[n] ⊗ Δ[1] ⟶ E)
    (hG0 : ι₀ ≫ G = σ) (hG1 : ι₁ ≫ G = τ) (hGp : G ≫ p = fst _ _ ≫ σ ≫ p)
    (hK0 : ι₀ ≫ K = τ) (hK1 : ι₁ ≫ K = τ')
    (hKrel : ∂Δ[n].ι ▷ Δ[1] ≫ K = fst _ _ ≫ ∂Δ[n].ι ≫ τ)
    (hKp : K ≫ p = fst _ _ ≫ τ ≫ p) :
    ∃ H : Δ[n] ⊗ Δ[1] ⟶ E,
      ι₀ ≫ H = σ ∧
      ι₁ ≫ H = τ' ∧
      ∂Δ[n].ι ▷ Δ[1] ≫ H = ∂Δ[n].ι ▷ Δ[1] ≫ G ∧
      H ≫ p = fst _ _ ≫ σ ≫ p := by
  have hστp : τ ≫ p = σ ≫ p := by
    rw [← hG1, Category.assoc, hGp, ι₁_fst_assoc]
  let S : (Δ[n] ⊗ Δ[2] : SSet.{u}).Subcomplex := Subcomplex.unionProd ∂Δ[n] Λ[2, 1]
  have hS : anodyneExtensions S.ι := anodyneExtensions_unionProd_ι ∂Δ[n] Λ[2, 1] (.horn_ι 1)
  have hpushS := Subcomplex.unionProd.isPushout
    (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex) (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex)
  let s₁ : (Δ[2] : SSet.{u}) ⟶ Δ[1] := stdSimplex.σ 1
  have hhorn21 : ∀ {m : SimplexCategoryᵒᵖ} (t : (Δ[2] : SSet.{u}).obj m),
      t ∈ (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex).obj m →
        (∀ j, stdSimplex.asOrderHom t j ≤ 1) ∨ (∀ j, 1 ≤ stdSimplex.asOrderHom t j) := by
    intro m t ht
    rw [mem_horn_iff] at ht
    by_contra hnot
    push Not at hnot
    obtain ⟨⟨j₁, hj₁⟩, ⟨j₂, hj₂⟩⟩ := hnot
    apply ht
    ext b
    simp only [Set.mem_union, Set.mem_range, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    fin_cases b
    · left; refine ⟨j₂, ?_⟩
      have hlt : (stdSimplex.asOrderHom t j₂ : ℕ) < 1 := hj₂
      exact Fin.ext (show (stdSimplex.asOrderHom t j₂ : ℕ) = 0 by omega)
    · right; rfl
    · left; refine ⟨j₁, ?_⟩
      have hgt : 1 < (stdSimplex.asOrderHom t j₁ : ℕ) := hj₁
      have hlt := (stdSimplex.asOrderHom t j₁).isLt
      exact Fin.ext (show (stdSimplex.asOrderHom t j₁ : ℕ) = 2 by omega)
  let to₀₁ : ∀ {m : SimplexCategoryᵒᵖ} (t : (Δ[2] : SSet.{u}).obj m),
      (Δ[1] : SSet.{u}).obj m := fun t ↦
    stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk ⟨fun j ↦
      if stdSimplex.asOrderHom t j = 0 then 0 else 1, fun a b hab ↦ by
        have hle := (stdSimplex.asOrderHom t).monotone hab
        dsimp only
        split_ifs with h1 h2 h2
        · exact le_rfl
        · exact Fin.zero_le _
        · exfalso; apply h1
          have h0 : (stdSimplex.asOrderHom t b : ℕ) = 0 := congrArg Fin.val h2
          have : (stdSimplex.asOrderHom t a : ℕ) ≤ 0 := le_trans hle (le_of_eq h0)
          exact Fin.ext (Nat.eq_zero_of_le_zero this)
        · exact le_rfl⟩)
  let to₁₂ : ∀ {m : SimplexCategoryᵒᵖ} (t : (Δ[2] : SSet.{u}).obj m),
      (Δ[1] : SSet.{u}).obj m := fun t ↦
    stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk ⟨fun j ↦
      if stdSimplex.asOrderHom t j = 2 then 1 else 0, fun a b hab ↦ by
        have hle := (stdSimplex.asOrderHom t).monotone hab
        dsimp only
        split_ifs with h1 h2 h2
        · exact le_rfl
        · exfalso; apply h2
          have h2' : (stdSimplex.asOrderHom t a : ℕ) = 2 := congrArg Fin.val h1
          have hge : 2 ≤ (stdSimplex.asOrderHom t b : ℕ) := le_trans (le_of_eq h2'.symm) hle
          have hlt := (stdSimplex.asOrderHom t b).isLt
          exact Fin.ext (by omega)
        · exact Fin.zero_le _
        · exact le_rfl⟩)
  have hto₀₁_nat : ∀ {m k : SimplexCategoryᵒᵖ} (φ : m ⟶ k) (t : (Δ[2] : SSet.{u}).obj m),
      (Δ[1] : SSet.{u}).map φ (to₀₁ t) = to₀₁ ((Δ[2] : SSet.{u}).map φ t) := by
    intro m k φ t
    exact minimal_stdSimplex_ext_asOrderHom fun j ↦ rfl
  have hto₁₂_nat : ∀ {m k : SimplexCategoryᵒᵖ} (φ : m ⟶ k) (t : (Δ[2] : SSet.{u}).obj m),
      (Δ[1] : SSet.{u}).map φ (to₁₂ t) = to₁₂ ((Δ[2] : SSet.{u}).map φ t) := by
    intro m k φ t
    exact minimal_stdSimplex_ext_asOrderHom fun j ↦ rfl
  have hto₀₁_eq_s₁ : ∀ {m : SimplexCategoryᵒᵖ} (t : (Δ[2] : SSet.{u}).obj m),
      to₀₁ t = s₁.app m t := by
    intro m t
    refine minimal_stdSimplex_ext_asOrderHom fun j ↦ ?_
    change (if stdSimplex.asOrderHom t j = 0 then (0 : Fin 2) else 1) =
      Fin.predAbove 1 (stdSimplex.asOrderHom t j)
    generalize stdSimplex.asOrderHom t j = x
    fin_cases x <;> decide
  have hψ_agree : ∀ {m : SimplexCategoryᵒᵖ} (u : (Δ[n] : SSet.{u}).obj m)
      (t : (Δ[2] : SSet.{u}).obj m),
      (∀ j, stdSimplex.asOrderHom t j ≤ 1) → (∀ j, 1 ≤ stdSimplex.asOrderHom t j) →
      G.app m (u, to₀₁ t) = K.app m (u, to₁₂ t) := by
    intro m u t hle hge
    have ht1 : ∀ j, stdSimplex.asOrderHom t j = 1 := fun j ↦ le_antisymm (hle j) (hge j)
    have h1 : to₀₁ t = (const (stdSimplex.obj₀Equiv.{u}.symm (1 : Fin 2))).app m u :=
      minimal_stdSimplex_ext_asOrderHom fun j ↦ by
        change (if stdSimplex.asOrderHom t j = 0 then (0 : Fin 2) else 1) = 1
        rw [ht1 j]; decide
    have h0 : to₁₂ t = (const (stdSimplex.obj₀Equiv.{u}.symm (0 : Fin 2))).app m u :=
      minimal_stdSimplex_ext_asOrderHom fun j ↦ by
        change (if stdSimplex.asOrderHom t j = 2 then (1 : Fin 2) else 0) = 0
        rw [ht1 j]; decide
    rw [h1, h0]
    exact (minimal_hom_app_eq hG1 u).trans (minimal_hom_app_eq hK0 u).symm
  let ψ : Δ[n] ⊗ (Λ[2, 1] : SSet.{u}) ⟶ E :=
    { app := fun m ↦ TypeCat.ofHom fun ⟨u, ⟨t, _⟩⟩ ↦
        if ∀ j, stdSimplex.asOrderHom t j ≤ 1 then G.app m (u, to₀₁ t)
        else K.app m (u, to₁₂ t)
      naturality := fun m k φ ↦ by
        ext ⟨u, ⟨t, ht⟩⟩
        change (if ∀ j, stdSimplex.asOrderHom ((Δ[2] : SSet.{u}).map φ t) j ≤ 1 then
            G.app k ((Δ[n] : SSet.{u}).map φ u, to₀₁ ((Δ[2] : SSet.{u}).map φ t))
          else K.app k ((Δ[n] : SSet.{u}).map φ u, to₁₂ ((Δ[2] : SSet.{u}).map φ t))) =
          E.map φ (if ∀ j, stdSimplex.asOrderHom t j ≤ 1 then G.app m (u, to₀₁ t)
            else K.app m (u, to₁₂ t))
        by_cases h1 : ∀ j, stdSimplex.asOrderHom t j ≤ 1
        · have h1' : ∀ j, stdSimplex.asOrderHom ((Δ[2] : SSet.{u}).map φ t) j ≤ 1 := fun j ↦ h1 _
          rw [minimal_ite_true_of h1, minimal_ite_true_of h1', ← hto₀₁_nat]
          exact NatTrans.naturality_apply G φ ((u, to₀₁ t) : (Δ[n] ⊗ Δ[1]).obj m)
        · have hge : ∀ j, 1 ≤ stdSimplex.asOrderHom t j :=
            (hhorn21 t ht).resolve_left h1
          have hge' : ∀ j, 1 ≤ stdSimplex.asOrderHom ((Δ[2] : SSet.{u}).map φ t) j := fun j ↦ hge _
          rw [minimal_ite_false_of h1]
          by_cases h1' : ∀ j, stdSimplex.asOrderHom ((Δ[2] : SSet.{u}).map φ t) j ≤ 1
          · rw [minimal_ite_true_of h1']
            exact (hψ_agree _ _ h1' hge').trans
              (by rw [← hto₁₂_nat]
                  exact NatTrans.naturality_apply K φ ((u, to₁₂ t) : (Δ[n] ⊗ Δ[1]).obj m))
          · rw [minimal_ite_false_of h1', ← hto₁₂_nat]
            exact NatTrans.naturality_apply K φ ((u, to₁₂ t) : (Δ[n] ⊗ Δ[1]).obj m) }
  let χ : (∂Δ[n] : SSet.{u}) ⊗ Δ[2] ⟶ E :=
    ((∂Δ[n] : SSet.{u}) ◁ s₁) ≫ (∂Δ[n].ι ▷ Δ[1]) ≫ G
  have hcompat : (∂Δ[n].ι ▷ (Λ[2, 1] : SSet.{u})) ≫ ψ = ((∂Δ[n] : SSet.{u}) ◁ Λ[2, 1].ι) ≫ χ := by
    ext m ⟨⟨u, hu⟩, ⟨t, ht⟩⟩
    change (if ∀ j, stdSimplex.asOrderHom t j ≤ 1 then G.app m (u, to₀₁ t)
      else K.app m (u, to₁₂ t)) = G.app m (u, s₁.app m t)
    by_cases h1 : ∀ j, stdSimplex.asOrderHom t j ≤ 1
    · rw [minimal_ite_true_of h1, hto₀₁_eq_s₁]
    · rw [minimal_ite_false_of h1]
      have hge : ∀ j, 1 ≤ stdSimplex.asOrderHom t j := (hhorn21 t ht).resolve_left h1
      have hs1_const :
          s₁.app m t = (const (stdSimplex.obj₀Equiv.{u}.symm (1 : Fin 2))).app m u := by
        rw [← hto₀₁_eq_s₁]
        refine minimal_stdSimplex_ext_asOrderHom fun j ↦ ?_
        change (if stdSimplex.asOrderHom t j = 0 then (0 : Fin 2) else 1) = 1
        have hne : stdSimplex.asOrderHom t j ≠ 0 := by
          intro hz; have := hge j; rw [hz] at this; exact absurd this (by decide)
        rw [minimal_ite_false_of hne]
      rw [hs1_const]
      have hKrel' := minimal_hom_app_eq hKrel (⟨u, hu⟩, to₁₂ t)
      have hG1' := minimal_hom_app_eq hG1 u
      exact hKrel'.trans hG1'.symm
  let φ : (S : SSet.{u}) ⟶ E := hpushS.desc ψ χ hcompat
  have sq : CommSq φ S.ι p (fst Δ[n] Δ[2] ≫ σ ≫ p) := by
    refine ⟨hpushS.hom_ext ?_ ?_⟩
    · rw [hpushS.inl_desc_assoc, Subcomplex.unionProd.ι₁_ι_assoc]
      ext m ⟨u, ⟨t, _⟩⟩
      change p.app m (if ∀ j, stdSimplex.asOrderHom t j ≤ 1 then G.app m (u, to₀₁ t)
        else K.app m (u, to₁₂ t)) = (σ ≫ p).app m u
      split_ifs
      · exact minimal_hom_app_eq hGp (u, to₀₁ t)
      · exact (minimal_hom_app_eq hKp (u, to₁₂ t)).trans (minimal_hom_app_eq hστp u)
    · rw [hpushS.inr_desc_assoc, Subcomplex.unionProd.ι₂_ι_assoc]
      ext m ⟨⟨u, _⟩, t⟩
      exact minimal_hom_app_eq hGp (u, s₁.app m t)
  have := hS p (mem_fibrations p)
  let M : Δ[n] ⊗ Δ[2] ⟶ E := sq.lift
  refine ⟨(Δ[n] ◁ stdSimplex.δ (1 : Fin 3)) ≫ M, ?_, ?_, ?_, ?_⟩
  · ext m u
    let t₀ : (Δ[2] : SSet.{u}).obj m := (const (stdSimplex.obj₀Equiv.{u}.symm (0 : Fin 3))).app m u
    have hmem : t₀ ∈ (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex).obj m := by
      rw [mem_horn_iff]
      intro huniv
      have h2 : (2 : Fin 3) ∈ Set.range (stdSimplex.asOrderHom t₀) ∪ {(1 : Fin 3)} := by
        rw [huniv]; exact Set.mem_univ _
      rcases h2 with ⟨j, hj⟩ | h21
      · change (0 : Fin 3) = 2 at hj; exact absurd hj (by decide)
      · exact absurd h21 (by decide)
    have hSmem : (u, t₀) ∈ S.obj m :=
      (Subcomplex.mem_unionProd_iff ∂Δ[n] Λ[2, 1] (u, t₀)).2 (Or.inl hmem)
    have hδ0 : (stdSimplex.δ (1 : Fin 3)).app m
        ((const (stdSimplex.obj₀Equiv.{u}.symm (0 : Fin 2))).app m u) = t₀ :=
      minimal_stdSimplex_ext_asOrderHom fun _ ↦ rfl
    have h1 : M.app m (u, t₀) = φ.app m ⟨(u, t₀), hSmem⟩ :=
      minimal_hom_app_eq sq.fac_left (⟨(u, t₀), hSmem⟩ : (S : SSet.{u}).obj m)
    have h2 : φ.app m ⟨(u, t₀), hSmem⟩ = ψ.app m (u, ⟨t₀, hmem⟩) :=
      minimal_hom_app_eq (hpushS.inl_desc ψ χ hcompat)
        (u, (⟨t₀, hmem⟩ : (Λ[2, 1] : SSet.{u}).obj m))
    change M.app m (u, (stdSimplex.δ (1 : Fin 3)).app m
      ((const (stdSimplex.obj₀Equiv.{u}.symm (0 : Fin 2))).app m u)) = σ.app m u
    rw [hδ0, h1, h2]
    change (if ∀ _ : Fin (m.unop.len + 1), (0 : Fin 3) ≤ 1 then G.app m (u, to₀₁ t₀) else _) = _
    rw [minimal_ite_true_of (fun _ ↦ by decide)]
    have hto0 : to₀₁ t₀ = (const (stdSimplex.obj₀Equiv.{u}.symm (0 : Fin 2))).app m u :=
      minimal_stdSimplex_ext_asOrderHom fun _ ↦ rfl
    rw [hto0]
    exact minimal_hom_app_eq hG0 u
  · ext m u
    let t₂ : (Δ[2] : SSet.{u}).obj m := (const (stdSimplex.obj₀Equiv.{u}.symm (2 : Fin 3))).app m u
    have hmem : t₂ ∈ (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex).obj m := by
      rw [mem_horn_iff]
      intro huniv
      have h0 : (0 : Fin 3) ∈ Set.range (stdSimplex.asOrderHom t₂) ∪ {(1 : Fin 3)} := by
        rw [huniv]; exact Set.mem_univ _
      rcases h0 with ⟨j, hj⟩ | h01
      · change (2 : Fin 3) = 0 at hj; exact absurd hj (by decide)
      · exact absurd h01 (by decide)
    have hSmem : (u, t₂) ∈ S.obj m :=
      (Subcomplex.mem_unionProd_iff ∂Δ[n] Λ[2, 1] (u, t₂)).2 (Or.inl hmem)
    have hδ1 : (stdSimplex.δ (1 : Fin 3)).app m
        ((const (stdSimplex.obj₀Equiv.{u}.symm (1 : Fin 2))).app m u) = t₂ :=
      minimal_stdSimplex_ext_asOrderHom fun _ ↦ rfl
    have h1 : M.app m (u, t₂) = φ.app m ⟨(u, t₂), hSmem⟩ :=
      minimal_hom_app_eq sq.fac_left (⟨(u, t₂), hSmem⟩ : (S : SSet.{u}).obj m)
    have h2 : φ.app m ⟨(u, t₂), hSmem⟩ = ψ.app m (u, ⟨t₂, hmem⟩) :=
      minimal_hom_app_eq (hpushS.inl_desc ψ χ hcompat)
        (u, (⟨t₂, hmem⟩ : (Λ[2, 1] : SSet.{u}).obj m))
    change M.app m (u, (stdSimplex.δ (1 : Fin 3)).app m
      ((const (stdSimplex.obj₀Equiv.{u}.symm (1 : Fin 2))).app m u)) = τ'.app m u
    rw [hδ1, h1, h2]
    change (if ∀ _ : Fin (m.unop.len + 1), (2 : Fin 3) ≤ 1 then _ else K.app m (u, to₁₂ t₂)) = _
    rw [minimal_ite_false_of (fun h ↦ absurd (h 0) (by decide))]
    have hto1 : to₁₂ t₂ = (const (stdSimplex.obj₀Equiv.{u}.symm (1 : Fin 2))).app m u :=
      minimal_stdSimplex_ext_asOrderHom fun _ ↦ rfl
    rw [hto1]
    exact minimal_hom_app_eq hK1 u
  · ext m ⟨⟨u, hu⟩, s⟩
    let t := (stdSimplex.δ (1 : Fin 3)).app m s
    have hSmem : (u, t) ∈ S.obj m :=
      (Subcomplex.mem_unionProd_iff ∂Δ[n] Λ[2, 1] (u, t)).2 (Or.inr hu)
    have h1 : M.app m (u, t) = φ.app m ⟨(u, t), hSmem⟩ :=
      minimal_hom_app_eq sq.fac_left (⟨(u, t), hSmem⟩ : (S : SSet.{u}).obj m)
    have h2 : φ.app m ⟨(u, t), hSmem⟩ = χ.app m (⟨u, hu⟩, t) :=
      minimal_hom_app_eq (hpushS.inr_desc ψ χ hcompat) (⟨u, hu⟩, t)
    change M.app m (u, t) = G.app m (u, s)
    rw [h1, h2]
    change G.app m (u, s₁.app m ((stdSimplex.δ (1 : Fin 3)).app m s)) = G.app m (u, s)
    have hs1δ1 : s₁.app m ((stdSimplex.δ (1 : Fin 3)).app m s) = s := by
      refine minimal_stdSimplex_ext_asOrderHom fun j ↦ ?_
      change Fin.predAbove 1 (Fin.succAbove (1 : Fin 3) (stdSimplex.asOrderHom s j)) =
        stdSimplex.asOrderHom s j
      generalize stdSimplex.asOrderHom s j = x
      fin_cases x <;> decide
    rw [hs1δ1]
  · rw [Category.assoc, sq.fac_right, ← Category.assoc, whiskerLeft_fst]

end Existence

end SSet
