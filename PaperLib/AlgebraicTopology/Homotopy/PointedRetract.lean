module

public import PaperLib.AlgebraicTopology.Homotopy.SmashProduct
public import PaperLib.GroupTheory.FiniteAbelian.UlmRetract
public import Mathlib.GroupTheory.Abelianization.Defs
public import TauCeti.Topology.Homotopy.HomotopyGroup.LoopSpace
public import TauCeti.Topology.Homotopy.HomotopyGroup.Product

import TauCeti.AlgebraicTopology.FundamentalGroup.Product

/-!
# Pointed Homotopy Retracts and Homotopy Abelian Groups

Pointed homotopy retracts `TauCeti.PointedHomotopyRetract X x₀ Y y₀`, their functoriality across
reduced suspensions, smash products, smash powers, loop spaces, wedge sums, and products, and
their bridge to additive retracts (`AddCommGroup.HasAddRetract`) on the degree-graded homotopy
abelian groups `TauCeti.homotopyAbGroup`.

## Main declarations

* **Wedge sum and suspension homeomorphisms**: `TauCeti.WedgeSum.equivHomeomorph`,
  `TauCeti.WedgeSum.sigmaHomeomorph`, `TauCeti.IterReducedSuspension.wedgeHomeomorph`,
  `TauCeti.SmashProduct.iterReducedSuspensionLeftHomeomorph`.
* **Pointed homotopy retracts**: `TauCeti.PointedHomotopyRetract` (`_def`, `_iff`, `refl`,
  `trans`, `of_pointedHomotopyEquiv`, `of_homeomorph`, `of_homeomorph_symm`,
  `reducedSuspension`, `iterReducedSuspension`, `smash`, `smashLeft`, `smashRight`, `smashPow`,
  `loop`, `wedgeIncl`, `wedgeMap`, `wedgeSubfamily`, `prodLeft`, `prodRight`, `piEval`).
* **Homotopy abelian groups and additive retracts**: `TauCeti.homotopyAbGroup`,
  `TauCeti.instAddCommGroupHomotopyAbGroup`, `TauCeti.homotopyAbGroupMap` (`_id`, `_comp`,
  `_congr`, `_const`, `_eq_of_homotopicRel`),
  `TauCeti.PointedHomotopyRetract.hasAddRetract_homotopyAbGroup`,
  `TauCeti.homotopyAbGroupLoopAddEquiv`, `TauCeti.homotopyAbGroupProdAddEquiv`,
  `TauCeti.homotopyAbGroupPiAddEquiv`, `AddCommGroup.hasAddRetract_pi_of_orthogonal`,
  `AddCommGroup.hasAddRetract_fin_of_orthogonal`, `TauCeti.hasAddRetract_pi_homotopyAbGroup_wedge`,
  `TauCeti.hasAddRetract_fin_homotopyAbGroup_wedge`,
  `TauCeti.hasAddRetract_pi_homotopyAbGroup_of_pi_loop_retract`,
  `TauCeti.hasAddRetract_pi_homotopyAbGroup_loop_wedge`.
* **`[Nontrivial]` witnesses**: `TauCeti.pointedHomotopyRetract_bool_prod`,
  `TauCeti.not_pointedHomotopyRetract_bool_unitInterval`.
-/

public section

noncomputable section

open Function Set Topology Topology.Homotopy unitInterval

universe u v w

namespace AddCommGroup

/-- **Orthogonal family retraction lemma.** Given a finite family of additive homomorphisms
`i : ∀ j, G j →+ H` and `r : ∀ j, H →+ G j` satisfying `r j (i j x) = x` and `r j (i k x) = 0`
for `j ≠ k`, the finite product `∀ j, G j` is an additive retract of `H`. -/
theorem hasAddRetract_pi_of_orthogonal {ι : Type*} [Finite ι] {G : ι → Type*}
    [∀ j, AddCommGroup (G j)] {H : Type*} [AddCommGroup H]
    (i : ∀ j, G j →+ H) (r : ∀ j, H →+ G j)
    (hdiag : ∀ j (x : G j), r j (i j x) = x)
    (hoff : ∀ {j k : ι}, j ≠ k → ∀ x : G k, r j (i k x) = 0) :
    HasAddRetract (∀ j, G j) H := by
  have := Fintype.ofFinite ι
  rw [hasAddRetract_def]
  refine ⟨⟨⟨fun v ↦ ∑ k : ι, i k (v k), by simp⟩, fun u v ↦ by simp [Finset.sum_add_distrib]⟩,
    ⟨⟨fun h j ↦ r j h, by ext; simp⟩, fun _ _ ↦ by ext; simp⟩,
    AddMonoidHom.ext fun v ↦ funext fun j ↦ ?_⟩
  change r j (∑ k : ι, i k (v k)) = v j
  rw [map_sum, Finset.sum_eq_single j (fun k _ hkj ↦ hoff hkj.symm (v k))
    (fun hj ↦ absurd (Finset.mem_univ j) hj)]
  exact hdiag j (v j)

/-- Specialization of `AddCommGroup.hasAddRetract_pi_of_orthogonal` to a constant `Fin c`-indexed
family of additive commutative groups. -/
theorem hasAddRetract_fin_of_orthogonal {G H : Type*} [AddCommGroup G] [AddCommGroup H] {c : ℕ}
    (i : Fin c → (G →+ H)) (r : Fin c → (H →+ G))
    (hdiag : ∀ j (x : G), r j (i j x) = x)
    (hoff : ∀ {j k : Fin c}, j ≠ k → ∀ x : G, r j (i k x) = 0) :
    HasAddRetract (Fin c → G) H :=
  hasAddRetract_pi_of_orthogonal i r hdiag hoff

end AddCommGroup

namespace TauCeti

private abbrev toCMap {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₜ B) :
    C(A, B) := ⟨e, e.continuous⟩

private def homeoOfMaps {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) (g : C(B, A)) (hl : ∀ a, g (f a) = a) (hr : ∀ b, f (g b) = b) : A ≃ₜ B :=
  ⟨⟨f, g, hl, hr⟩, f.continuous, g.continuous⟩

private theorem homeoOfMaps_apply {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) (g : C(B, A)) (hl : ∀ a, g (f a) = a) (hr : ∀ b, f (g b) = b) (a : A) :
    homeoOfMaps f g hl hr a = f a := rfl

private theorem homeo_refl_apply {A : Type*} [TopologicalSpace A] (a : A) :
    Homeomorph.refl A a = a := rfl

private def eqTransportCMap {α : Type*} {F : α → Type*} [∀ a, TopologicalSpace (F a)]
    {a b : α} (h : a = b) : C(F a, F b) := h ▸ ContinuousMap.id (F a)

private theorem eqTransportCMap_apply {α : Type*} {F : α → Type*} [∀ a, TopologicalSpace (F a)]
    {a b : α} (h : a = b) (x : F a) : eqTransportCMap (F := F) h x = h ▸ x := by subst h; rfl

private theorem eqRec_apply {α : Type*} {F : α → Type*} (x : ∀ a, F a) {a b : α} (h : a = b) :
    h ▸ x a = x b := by subst h; rfl

private theorem wedgeIncl_eqRec {ι₁ ι₂ : Type*} {F : ι₂ → Type*} [∀ j, TopologicalSpace (F j)]
    (x : ∀ j, F j) (f : ι₁ → ι₂) {i i' : ι₁} (hi : i' = i) (h : f i = f i') (a : F (f i)) :
    WedgeSum.incl (fun k ↦ x (f k)) i' (h ▸ a) = WedgeSum.incl (fun k ↦ x (f k)) i a := by
  subst hi; rfl

private def piIncl {ι : Type*} {F : ι → Type*} [∀ j, TopologicalSpace (F j)]
    (x : ∀ j, F j) (i : ι) : C(F i, ∀ j, F j) := by
  classical
  exact ⟨fun a j ↦ if h : j = i then h ▸ a else x j, continuous_pi fun j ↦ by
    by_cases h : j = i
    · subst h; simpa using continuous_id'
    · simpa [h] using (continuous_const : Continuous fun _ : F i ↦ x j)⟩

private theorem piIncl_apply_self {ι : Type*} {F : ι → Type*} [∀ j, TopologicalSpace (F j)]
    (x : ∀ j, F j) (i : ι) : piIncl x i (x i) = x := by
  classical
  funext j; change (if h : j = i then h ▸ x i else x j) = x j
  split_ifs with h
  · subst h; rfl
  · rfl

private theorem eval_comp_piIncl {ι : Type*} {F : ι → Type*} [∀ j, TopologicalSpace (F j)]
    (x : ∀ j, F j) (i : ι) : (ContinuousMap.eval i).comp (piIncl x i) = ContinuousMap.id (F i) :=
  ContinuousMap.ext fun a ↦ by classical change (if h : i = i then h ▸ a else x i) = a; simp

private theorem eval_comp_piIncl_of_ne {ι : Type*} {F : ι → Type*} [∀ j, TopologicalSpace (F j)]
    (x : ∀ j, F j) {j k : ι} (hjk : j ≠ k) :
    (ContinuousMap.eval j).comp (piIncl x k) = ContinuousMap.const (F k) (x j) :=
  ContinuousMap.ext fun a ↦ by
    classical change (if h : j = k then h ▸ a else x j) = x j; simp [hjk]

/-! ### 1. Wedge sum reindexing, flattening, and iterated suspension homeomorphisms -/

namespace WedgeSum

/-- Reindexing homeomorphism `⋁_{i : ι} X (e i) ≃ₜ ⋁_{j : ι'} X j` along `e : ι ≃ ι'`. -/
def equivHomeomorph {ι ι' : Type*} {F : ι' → Type*} [∀ j, TopologicalSpace (F j)]
    (x : ∀ j, F j) (e : ι ≃ ι') : WedgeSum (fun i : ι ↦ x (e i)) ≃ₜ WedgeSum x :=
  homeoOfMaps
    (lift (fun i ↦ incl x (e i)) (base x) (fun i ↦ incl_apply_self (e i)))
    (lift (fun j ↦ (incl (fun i ↦ x (e i)) (e.symm j)).comp
        (eqTransportCMap (F := F) (e.apply_symm_apply j).symm))
      (base (fun i ↦ x (e i))) (fun j ↦ by
        simp only [ContinuousMap.comp_apply, eqTransportCMap_apply, eqRec_apply, incl_apply_self]))
    (fun w ↦ by
      induction w using WedgeSum.ind with
      | base => simp
      | incl i a =>
        simp only [lift_incl, ContinuousMap.comp_apply, eqTransportCMap_apply]
        exact wedgeIncl_eqRec x e (e.symm_apply_apply i) (e.apply_symm_apply (e i)).symm a)
    (fun w ↦ by
      induction w using WedgeSum.ind with
      | base => simp
      | incl j a =>
        simp only [lift_incl, ContinuousMap.comp_apply, eqTransportCMap_apply]
        exact wedgeIncl_eqRec x id (e.apply_symm_apply j) (e.apply_symm_apply j).symm a)

@[simp, grind =]
theorem equivHomeomorph_incl {ι ι' : Type*} {F : ι' → Type*} [∀ j, TopologicalSpace (F j)]
    (x : ∀ j, F j) (e : ι ≃ ι') (i : ι) (a : F (e i)) :
    equivHomeomorph x e (incl (fun k ↦ x (e k)) i a) = incl x (e i) a := by
  rw [equivHomeomorph, homeoOfMaps_apply, lift_incl]

@[simp, grind =]
theorem equivHomeomorph_base {ι ι' : Type*} {F : ι' → Type*} [∀ j, TopologicalSpace (F j)]
    (x : ∀ j, F j) (e : ι ≃ ι') :
    equivHomeomorph x e (base (fun k ↦ x (e k))) = base x := by
  rw [equivHomeomorph, homeoOfMaps_apply, lift_base]

/-- Pointed flattening homeomorphism `⋁_i (⋁_j X i j) ≃ₜ ⋁_{p : Σ i, κ i} X p.1 p.2`. -/
def sigmaHomeomorph {ι : Type*} {κ : ι → Type*} {F : ∀ i, κ i → Type*}
    [∀ i j, TopologicalSpace (F i j)] (x : ∀ i j, F i j) :
    WedgeSum (fun i ↦ base (fun j ↦ x i j)) ≃ₜ WedgeSum (fun p : Σ i, κ i ↦ x p.1 p.2) :=
  homeoOfMaps
    (lift (fun i ↦ lift (fun j ↦ incl (fun p : Σ i, κ i ↦ x p.1 p.2) ⟨i, j⟩)
        (base _) (fun j ↦ incl_apply_self (x := fun p : Σ i, κ i ↦ x p.1 p.2) ⟨i, j⟩))
      (base _) (fun _ ↦ lift_base _ _ _))
    (lift (fun p : Σ i, κ i ↦ (incl (fun i ↦ base (fun j ↦ x i j)) p.1).comp
        (incl (fun j ↦ x p.1 j) p.2)) (base _) (fun _ ↦ by simp))
    (fun w ↦ by
      induction w using WedgeSum.ind with
      | base => simp
      | incl i u => induction u using WedgeSum.ind with | base => simp | incl j a => simp)
    (fun w ↦ by
      induction w using WedgeSum.ind with
      | base => simp
      | incl p a => rcases p with ⟨i, j⟩; simp)

@[simp, grind =]
theorem sigmaHomeomorph_incl {ι : Type*} {κ : ι → Type*} {F : ∀ i, κ i → Type*}
    [∀ i j, TopologicalSpace (F i j)] (x : ∀ i j, F i j) (i : ι) (j : κ i) (a : F i j) :
    sigmaHomeomorph x (incl (fun k ↦ base (fun l ↦ x k l)) i (incl (fun l ↦ x i l) j a)) =
      incl (fun p : Σ k, κ k ↦ x p.1 p.2) ⟨i, j⟩ a := by
  rw [sigmaHomeomorph, homeoOfMaps_apply, lift_incl, lift_incl]

@[simp, grind =]
theorem sigmaHomeomorph_base {ι : Type*} {κ : ι → Type*} {F : ∀ i, κ i → Type*}
    [∀ i j, TopologicalSpace (F i j)] (x : ∀ i j, F i j) :
    sigmaHomeomorph x (base (fun k ↦ base (fun l ↦ x k l))) =
      base (fun p : Σ k, κ k ↦ x p.1 p.2) := by
  rw [sigmaHomeomorph, homeoOfMaps_apply, lift_base]

end WedgeSum

namespace IterReducedSuspension

private def wedgeHomeomorphAux {ι : Type*} {F : ι → Type*} [∀ i, TopologicalSpace (F i)]
    (x : ∀ i, F i) : ∀ n : ℕ,
    { e : IterReducedSuspension (WedgeSum x) (WedgeSum.base x) n ≃ₜ
        WedgeSum (fun i ↦ basepoint (x i) n) //
      e (basepoint (WedgeSum.base x) n) = WedgeSum.base (fun i ↦ basepoint (x i) n) }
  | 0 =>
    ⟨(zeroHomeomorph (WedgeSum.base x)).trans
      (WedgeSum.congrHomeomorph (fun i ↦ (zeroHomeomorph (x i)).symm)
        (fun i ↦ (zeroHomeomorph (x i)).symm_apply_eq.mpr (zeroHomeomorph_basepoint (x i)).symm)),
      by simp⟩
  | n + 1 =>
    let p := wedgeHomeomorphAux x n
    ⟨((succHomeomorph (WedgeSum.base x) n).trans
        (ReducedSuspension.congrHomeomorph p.val p.property)).trans
        ((ReducedSuspension.wedgeHomeomorph (fun i ↦ basepoint (x i) n)).trans
          (WedgeSum.congrHomeomorph (fun i ↦ (succHomeomorph (x i) n).symm)
            (fun i ↦ succHomeomorph_symm_basepoint (x i) n))),
      by simp⟩

/-- Canonical pointed homeomorphism `Σⁿ(⋁ᵢ Xᵢ) ≃ₜ ⋁ᵢ Σⁿ Xᵢ`. -/
def wedgeHomeomorph {ι : Type*} {F : ι → Type*} [∀ i, TopologicalSpace (F i)]
    (x : ∀ i, F i) (n : ℕ) :
    IterReducedSuspension (WedgeSum x) (WedgeSum.base x) n ≃ₜ
      WedgeSum (fun i ↦ basepoint (x i) n) := (wedgeHomeomorphAux x n).val

@[simp, grind =]
theorem wedgeHomeomorph_basepoint {ι : Type*} {F : ι → Type*} [∀ i, TopologicalSpace (F i)]
    (x : ∀ i, F i) (n : ℕ) :
    wedgeHomeomorph x n (basepoint (WedgeSum.base x) n) =
      WedgeSum.base (fun i ↦ basepoint (x i) n) := (wedgeHomeomorphAux x n).property

end IterReducedSuspension

namespace SmashProduct

private def iterReducedSuspensionLeftHomeomorphAux {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [LocallyCompactSpace Y] (x₀ : X) (y₀ : Y) :
    ∀ n : ℕ, { e : SmashProduct (IterReducedSuspension X x₀ n)
        (IterReducedSuspension.basepoint x₀ n) Y y₀ ≃ₜ
        IterReducedSuspension (SmashProduct X x₀ Y y₀) (basepoint x₀ y₀) n //
      e (basepoint (IterReducedSuspension.basepoint x₀ n) y₀) =
        IterReducedSuspension.basepoint (basepoint x₀ y₀) n }
  | 0 =>
    ⟨(congrHomeomorph (IterReducedSuspension.zeroHomeomorph x₀)
        (IterReducedSuspension.zeroHomeomorph_basepoint x₀)
        (Homeomorph.refl Y) (homeo_refl_apply y₀)).trans
      (IterReducedSuspension.zeroHomeomorph (basepoint x₀ y₀)).symm,
      by simp [(IterReducedSuspension.zeroHomeomorph (basepoint x₀ y₀)).symm_apply_eq.mpr
        (IterReducedSuspension.zeroHomeomorph_basepoint (basepoint x₀ y₀)).symm]⟩
  | n + 1 =>
    let p := iterReducedSuspensionLeftHomeomorphAux x₀ y₀ n
    ⟨((congrHomeomorph (IterReducedSuspension.succHomeomorph x₀ n)
          (IterReducedSuspension.succHomeomorph_basepoint x₀ n)
          (Homeomorph.refl Y) (homeo_refl_apply y₀)).trans
        ((reducedSuspensionLeftHomeomorph (IterReducedSuspension.basepoint x₀ n) y₀).trans
          (ReducedSuspension.congrHomeomorph p.val p.property))).trans
        (IterReducedSuspension.succHomeomorph (basepoint x₀ y₀) n).symm,
      by simp⟩

/-- Canonical pointed homeomorphism `(Σⁿ X) ∧ Y ≃ₜ Σⁿ(X ∧ Y)` whenever `Y` is locally compact. -/
def iterReducedSuspensionLeftHomeomorph {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [LocallyCompactSpace Y]
    (x₀ : X) (y₀ : Y) (n : ℕ) :
    SmashProduct (IterReducedSuspension X x₀ n) (IterReducedSuspension.basepoint x₀ n) Y y₀ ≃ₜ
      IterReducedSuspension (SmashProduct X x₀ Y y₀) (basepoint x₀ y₀) n :=
  (iterReducedSuspensionLeftHomeomorphAux x₀ y₀ n).val

@[simp, grind =]
theorem iterReducedSuspensionLeftHomeomorph_basepoint {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [LocallyCompactSpace Y]
    (x₀ : X) (y₀ : Y) (n : ℕ) :
    iterReducedSuspensionLeftHomeomorph x₀ y₀ n
        (basepoint (IterReducedSuspension.basepoint x₀ n) y₀) =
      IterReducedSuspension.basepoint (basepoint x₀ y₀) n :=
  (iterReducedSuspensionLeftHomeomorphAux x₀ y₀ n).property

end SmashProduct

/-! ### 2. Pointed homotopy retracts and functorial combinators -/

/-- A pointed space `(X, x₀)` is a **pointed homotopy retract** of `(Y, y₀)` if there exist
based continuous maps `i : C(X, Y)` and `r : C(Y, X)` with `r ∘ i ≃_* id_X` relative to `{x₀}`. -/
def PointedHomotopyRetract (X : Type u) [TopologicalSpace X] (x₀ : X)
    (Y : Type v) [TopologicalSpace Y] (y₀ : Y) : Prop :=
  ∃ (i : C(X, Y)) (_ : i x₀ = y₀) (r : C(Y, X)) (_ : r y₀ = x₀),
    (r.comp i).HomotopicRel (ContinuousMap.id X) {x₀}

/-- Definitional unfolding of `TauCeti.PointedHomotopyRetract`. -/
theorem pointedHomotopyRetract_def (X : Type u) [TopologicalSpace X] (x₀ : X)
    (Y : Type v) [TopologicalSpace Y] (y₀ : Y) :
    PointedHomotopyRetract X x₀ Y y₀ =
      (∃ (i : C(X, Y)) (_ : i x₀ = y₀) (r : C(Y, X)) (_ : r y₀ = x₀),
        (r.comp i).HomotopicRel (ContinuousMap.id X) {x₀}) := by rfl

/-- Characterization of `TauCeti.PointedHomotopyRetract`. -/
@[grind =]
theorem pointedHomotopyRetract_iff {X : Type u} [TopologicalSpace X] {x₀ : X}
    {Y : Type v} [TopologicalSpace Y] {y₀ : Y} :
    PointedHomotopyRetract X x₀ Y y₀ ↔
      ∃ (i : C(X, Y)) (_ : i x₀ = y₀) (r : C(Y, X)) (_ : r y₀ = x₀),
        (r.comp i).HomotopicRel (ContinuousMap.id X) {x₀} := Iff.rfl

namespace PointedHomotopyRetract

/-- Reflexivity of pointed homotopy retracts. -/
theorem refl (X : Type u) [TopologicalSpace X] (x₀ : X) :
    PointedHomotopyRetract X x₀ X x₀ :=
  ⟨ContinuousMap.id X, rfl, ContinuousMap.id X, rfl, .refl _⟩

section

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}

/-- Transitivity of pointed homotopy retracts. -/
theorem trans {Z : Type w} [TopologicalSpace Z] {z₀ : Z}
    (hXY : PointedHomotopyRetract X x₀ Y y₀) (hYZ : PointedHomotopyRetract Y y₀ Z z₀) :
    PointedHomotopyRetract X x₀ Z z₀ := by
  rcases hXY with ⟨i₁, hi₁, r₁, hr₁, h₁⟩
  rcases hYZ with ⟨i₂, hi₂, r₂, hr₂, h₂⟩
  refine ⟨i₂.comp i₁, by simp [hi₁, hi₂], r₁.comp r₂, by simp [hr₂, hr₁], ?_⟩
  rw [show (r₁.comp r₂).comp (i₂.comp i₁) = r₁.comp ((r₂.comp i₂).comp i₁) from
    ContinuousMap.ext fun _ ↦ rfl]
  exact (((h₂.precomp i₁).mono fun x hx ↦ by
    rw [mem_preimage, mem_singleton_iff, mem_singleton_iff.mp hx]; exact hi₁).comp_continuousMap
      r₁).trans h₁

/-- Every pointed homotopy equivalence exhibits its domain as a pointed homotopy retract. -/
theorem of_pointedHomotopyEquiv (e : PointedHomotopyEquiv X x₀ Y y₀) :
    PointedHomotopyRetract X x₀ Y y₀ :=
  ⟨e.toFun, e.map_basepoint_toFun, e.invFun, e.map_basepoint_invFun, e.left_inv⟩

/-- Every basepoint-preserving homeomorphism `e : X ≃ₜ Y` exhibits a pointed homotopy retract. -/
theorem of_homeomorph (e : X ≃ₜ Y) (he : e x₀ = y₀) :
    PointedHomotopyRetract X x₀ Y y₀ :=
  ⟨toCMap e, he, toCMap e.symm, e.symm_apply_eq.mpr he.symm, by
    rw [show (toCMap e.symm).comp (toCMap e) = ContinuousMap.id X from
      ContinuousMap.ext e.symm_apply_apply]
    exact .refl _⟩

/-- Inverse orientation of `of_homeomorph`: a pointed homeomorphism `e : Y ≃ₜ X` with `e y₀ = x₀`
exhibits `(X, x₀)` as a pointed homotopy retract of `(Y, y₀)`. -/
theorem of_homeomorph_symm (e : Y ≃ₜ X) (he : e y₀ = x₀) :
    PointedHomotopyRetract X x₀ Y y₀ :=
  of_homeomorph e.symm (e.symm_apply_eq.mpr he.symm)

/-- Reduced suspension preserves pointed homotopy retracts. -/
theorem reducedSuspension (h : PointedHomotopyRetract X x₀ Y y₀) :
    PointedHomotopyRetract (ReducedSuspension X x₀) (ReducedSuspension.basepoint x₀)
      (ReducedSuspension Y y₀) (ReducedSuspension.basepoint y₀) := by
  rcases h with ⟨i, hi, r, hr, hri⟩
  refine ⟨ReducedSuspension.map i hi, ReducedSuspension.map_basepoint i hi,
    ReducedSuspension.map r hr, ReducedSuspension.map_basepoint r hr, ?_⟩
  rw [ReducedSuspension.map_comp]
  exact ReducedSuspension.map_id x₀ ▸
    ReducedSuspension.map_homotopicRel (by simp [hi, hr]) (ContinuousMap.id_apply x₀) hri

/-- Iterated reduced suspension `Σⁿ` preserves pointed homotopy retracts. -/
theorem iterReducedSuspension (h : PointedHomotopyRetract X x₀ Y y₀) (n : ℕ) :
    PointedHomotopyRetract (IterReducedSuspension X x₀ n) (IterReducedSuspension.basepoint x₀ n)
      (IterReducedSuspension Y y₀ n) (IterReducedSuspension.basepoint y₀ n) := by
  rcases h with ⟨i, hi, r, hr, hri⟩
  refine ⟨IterReducedSuspension.map i hi n, IterReducedSuspension.map_basepoint i hi n,
    IterReducedSuspension.map r hr n, IterReducedSuspension.map_basepoint r hr n, ?_⟩
  rw [IterReducedSuspension.map_comp]
  have hid := IterReducedSuspension.map_homotopicRel
    (by simp [hi, hr]) (ContinuousMap.id_apply x₀) hri n
  rwa [IterReducedSuspension.map_id] at hid

/-- Bifunctorial preservation of pointed homotopy retracts under smash products. -/
theorem smash {X' Y' : Type*} [TopologicalSpace X'] [TopologicalSpace Y'] {x₀' : X'} {y₀' : Y'}
    (hX : PointedHomotopyRetract X x₀ X' x₀') (hY : PointedHomotopyRetract Y y₀ Y' y₀') :
    PointedHomotopyRetract (SmashProduct X x₀ Y y₀) (SmashProduct.basepoint x₀ y₀)
      (SmashProduct X' x₀' Y' y₀') (SmashProduct.basepoint x₀' y₀') := by
  rcases hX with ⟨iX, hiX, rX, hrX, hriX⟩
  rcases hY with ⟨iY, hiY, rY, hrY, hriY⟩
  refine ⟨SmashProduct.map iX hiX iY hiY, SmashProduct.map_basepoint iX hiX iY hiY,
    SmashProduct.map rX hrX rY hrY, SmashProduct.map_basepoint rX hrX rY hrY, ?_⟩
  rw [SmashProduct.map_comp]
  have hid := SmashProduct.map_homotopicRel
    (by simp [hiX, hrX]) (ContinuousMap.id_apply x₀) hriX
    (by simp [hiY, hrY]) (ContinuousMap.id_apply y₀) hriY
  rwa [SmashProduct.map_id] at hid

/-- Smashing a pointed homotopy retract on the right with a fixed space `Z`. -/
theorem smashLeft (h : PointedHomotopyRetract X x₀ Y y₀) (Z : Type w) [TopologicalSpace Z]
    (z₀ : Z) : PointedHomotopyRetract (SmashProduct X x₀ Z z₀) (SmashProduct.basepoint x₀ z₀)
      (SmashProduct Y y₀ Z z₀) (SmashProduct.basepoint y₀ z₀) := h.smash (refl Z z₀)

/-- Smashing a pointed homotopy retract on the left with a fixed space `Z`. -/
theorem smashRight (Z : Type w) [TopologicalSpace Z] (z₀ : Z)
    (h : PointedHomotopyRetract X x₀ Y y₀) :
    PointedHomotopyRetract (SmashProduct Z z₀ X x₀) (SmashProduct.basepoint z₀ x₀)
      (SmashProduct Z z₀ Y y₀) (SmashProduct.basepoint z₀ y₀) := (refl Z z₀).smash h

/-- Iterated smash powers preserve pointed homotopy retracts. -/
theorem smashPow (h : PointedHomotopyRetract X x₀ Y y₀) (n : ℕ) :
    PointedHomotopyRetract (SmashPow X x₀ n) (SmashPow.basepoint x₀ n)
      (SmashPow Y y₀ n) (SmashPow.basepoint y₀ n) := by
  rcases h with ⟨i, hi, r, hr, hri⟩
  refine ⟨SmashPow.map i hi n, SmashPow.map_basepoint i hi n,
    SmashPow.map r hr n, SmashPow.map_basepoint r hr n, ?_⟩
  rw [SmashPow.map_comp]
  have hid := SmashPow.map_homotopicRel (by simp [hi, hr]) (ContinuousMap.id_apply x₀) hri n
  rwa [SmashPow.map_id] at hid

private theorem loopMap_homotopicRel {f₀ f₁ : C(X, Y)} (hf₀ : f₀ x₀ = y₀) (hf₁ : f₁ x₀ = y₀)
    (h : f₀.HomotopicRel f₁ {x₀}) :
    (f₀.loopMap hf₀).HomotopicRel (f₁.loopMap hf₁) {Path.refl x₀} := by
  obtain ⟨H⟩ := h
  refine ⟨{
    toFun := fun p ↦
      ⟨⟨fun s ↦ H (p.1, p.2 s), H.continuous.comp (continuous_const.prodMk p.2.continuous)⟩,
        by change H (p.1, p.2 0) = y₀
           rw [p.2.source, H.eq_fst p.1 (mem_singleton x₀), hf₀],
        by change H (p.1, p.2 1) = y₀
           rw [p.2.target, H.eq_fst p.1 (mem_singleton x₀), hf₀]⟩
    continuous_toFun := Path.continuous_uncurry_iff.1 <|
      H.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
        (Path.continuous_uncurry_iff.2 continuous_snd))
    map_zero_left := fun γ ↦ Path.ext (funext fun s ↦ by
      rw [ContinuousMap.loopMap_apply]; exact H.apply_zero (γ s))
    map_one_left := fun γ ↦ Path.ext (funext fun s ↦ by
      rw [ContinuousMap.loopMap_apply]; exact H.apply_one (γ s))
    prop' := fun t γ hγ ↦ by
      rw [mem_singleton_iff.mp hγ]
      exact Path.ext (funext fun s ↦ by
        rw [ContinuousMap.loopMap_apply]; exact H.eq_fst t (mem_singleton x₀)) }⟩

/-- Fixed-interval loop spaces preserve pointed homotopy retracts. -/
theorem loop (h : PointedHomotopyRetract X x₀ Y y₀) :
    PointedHomotopyRetract (Ω X x₀) (Path.refl x₀) (Ω Y y₀) (Path.refl y₀) := by
  rcases h with ⟨i, hi, r, hr, hri⟩
  refine ⟨i.loopMap hi, i.loopMap_refl hi, r.loopMap hr, r.loopMap_refl hr, ?_⟩
  rw [← ContinuousMap.loopMap_comp r hr i hi]
  have hloop := loopMap_homotopicRel (by simp [hi, hr]) (ContinuousMap.id_apply x₀) hri
  rwa [ContinuousMap.loopMap_id] at hloop

end

/-- Each summand `(F i, x i)` is a pointed homotopy retract of the wedge sum `WedgeSum x`. -/
theorem wedgeIncl {ι : Type*} {F : ι → Type*} [∀ i, TopologicalSpace (F i)]
    (x : ∀ i, F i) (i : ι) : PointedHomotopyRetract (F i) (x i) (WedgeSum x) (WedgeSum.base x) :=
  ⟨WedgeSum.incl x i, WedgeSum.incl_apply_self i, WedgeSum.proj x i, WedgeSum.proj_base i, by
    rw [WedgeSum.proj_comp_incl]; exact .refl _⟩

/-- Pointwise pointed homotopy retracts `F i ↪ G i` assemble into a pointed homotopy retract of
wedge sums `⋁_i F i ↪ ⋁_i G i`. -/
theorem wedgeMap {ι : Type*} {F G : ι → Type*}
    [∀ i, TopologicalSpace (F i)] [∀ i, TopologicalSpace (G i)]
    {x : ∀ i, F i} {y : ∀ i, G i}
    (h : ∀ i, PointedHomotopyRetract (F i) (x i) (G i) (y i)) :
    PointedHomotopyRetract (WedgeSum x) (WedgeSum.base x) (WedgeSum y) (WedgeSum.base y) := by
  choose i hi r hr hri using h
  let inclMap : C(WedgeSum x, WedgeSum y) :=
    WedgeSum.lift (fun k ↦ (WedgeSum.incl y k).comp (i k)) (WedgeSum.base y) (fun k ↦ by simp [hi])
  let retMap : C(WedgeSum y, WedgeSum x) :=
    WedgeSum.lift (fun k ↦ (WedgeSum.incl x k).comp (r k)) (WedgeSum.base x) (fun k ↦ by simp [hr])
  let H : ∀ k, ContinuousMap.HomotopyRel ((r k).comp (i k)) (ContinuousMap.id (F k)) {x k} :=
    fun k ↦ (hri k).some
  refine ⟨inclMap, WedgeSum.lift_base _ _ _, retMap, WedgeSum.lift_base _ _ _, ⟨{
    toContinuousMap := WedgeSum.liftProd
      (fun k ↦ (WedgeSum.incl x k).comp (H k).toContinuousMap)
      (ContinuousMap.const unitInterval (WedgeSum.base x))
      (fun k t ↦ by
        change WedgeSum.incl x k (H k (t, x k)) = WedgeSum.base x
        rw [(H k).eq_fst t (mem_singleton (x k)), ContinuousMap.comp_apply, hi k, hr k,
          WedgeSum.incl_apply_self])
    map_zero_left := fun w ↦ by
      induction w using WedgeSum.ind with
      | base => simp [inclMap, retMap]
      | incl k a =>
        rw [ContinuousMap.toFun_eq_coe, WedgeSum.liftProd_incl, ContinuousMap.comp_apply]
        change WedgeSum.incl x k (H k (0, a)) = retMap (inclMap (WedgeSum.incl x k a))
        rw [(H k).apply_zero a]; simp [inclMap, retMap]
    map_one_left := fun w ↦ by
      induction w using WedgeSum.ind with
      | base => simp
      | incl k a =>
        rw [ContinuousMap.toFun_eq_coe, WedgeSum.liftProd_incl, ContinuousMap.comp_apply]
        change WedgeSum.incl x k (H k (1, a)) = WedgeSum.incl x k a
        rw [(H k).apply_one a, ContinuousMap.id_apply]
    prop' := fun t w hw ↦ by
      rw [mem_singleton_iff.mp hw]
      change WedgeSum.liftProd _ _ _ (t, WedgeSum.base x) = retMap (inclMap (WedgeSum.base x))
      simp [inclMap, retMap] }⟩⟩

/-- Restricting a wedge sum along an injective reindexing `f : ι₁ ↪ ι₂` yields a pointed homotopy
retract `⋁_{i : ι₁} F (f i) ↪ ⋁_{j : ι₂} F j`. -/
theorem wedgeSubfamily {ι₁ ι₂ : Type*} {F : ι₂ → Type*} [∀ j, TopologicalSpace (F j)]
    (x : ∀ j, F j) (f : ι₁ ↪ ι₂) :
    PointedHomotopyRetract (WedgeSum (fun i : ι₁ ↦ x (f i)))
      (WedgeSum.base (fun i : ι₁ ↦ x (f i))) (WedgeSum x) (WedgeSum.base x) := by
  classical
  let inclMap : C(WedgeSum (fun i : ι₁ ↦ x (f i)), WedgeSum x) :=
    WedgeSum.lift (fun i ↦ WedgeSum.incl x (f i)) (WedgeSum.base x)
      (fun i ↦ WedgeSum.incl_apply_self (f i))
  let retMap : C(WedgeSum x, WedgeSum (fun i : ι₁ ↦ x (f i))) :=
    WedgeSum.lift
      (fun j ↦ if hj : ∃ i, f i = j then
          (WedgeSum.incl (fun i ↦ x (f i)) hj.choose).comp
            (eqTransportCMap (F := F) hj.choose_spec.symm)
        else ContinuousMap.const (F j) (WedgeSum.base (fun i ↦ x (f i))))
      (WedgeSum.base (fun i ↦ x (f i)))
      (fun j ↦ by
        split_ifs with hj
        · simp only [ContinuousMap.comp_apply, eqTransportCMap_apply, eqRec_apply,
            WedgeSum.incl_apply_self]
        · rfl)
  refine ⟨inclMap, WedgeSum.lift_base _ _ _, retMap, WedgeSum.lift_base _ _ _, ?_⟩
  have hcomp : retMap.comp inclMap = ContinuousMap.id _ := by
    apply WedgeSum.hom_ext
    · simp [inclMap, retMap]
    · intro i
      ext a
      have hex : ∃ i', f i' = f i := ⟨i, rfl⟩
      simp only [ContinuousMap.comp_apply, ContinuousMap.id_apply, inclMap, retMap,
        WedgeSum.lift_incl, dite_eq_left hex, eqTransportCMap_apply]
      exact wedgeIncl_eqRec x f (f.injective hex.choose_spec) hex.choose_spec.symm a
  rw [hcomp]; exact .refl _

/-- The left factor `(X, x₀)` is a pointed homotopy retract of `(X × Y, (x₀, y₀))`. -/
theorem prodLeft (X : Type u) [TopologicalSpace X] (x₀ : X)
    (Y : Type v) [TopologicalSpace Y] (y₀ : Y) :
    PointedHomotopyRetract X x₀ (X × Y) (x₀, y₀) :=
  ⟨⟨fun x ↦ (x, y₀), continuous_id.prodMk continuous_const⟩, rfl,
    ContinuousMap.fst, rfl, .refl _⟩

/-- The right factor `(Y, y₀)` is a pointed homotopy retract of `(X × Y, (x₀, y₀))`. -/
theorem prodRight (X : Type u) [TopologicalSpace X] (x₀ : X)
    (Y : Type v) [TopologicalSpace Y] (y₀ : Y) :
    PointedHomotopyRetract Y y₀ (X × Y) (x₀, y₀) :=
  ⟨⟨fun y ↦ (x₀, y), continuous_const.prodMk continuous_id⟩, rfl,
    ContinuousMap.snd, rfl, .refl _⟩

/-- Each coordinate `(F i, x i)` is a pointed homotopy retract of the product `(∀ j, F j, x)`. -/
theorem piEval {ι : Type*} (F : ι → Type*) [∀ i, TopologicalSpace (F i)]
    (x : ∀ i, F i) (i : ι) : PointedHomotopyRetract (F i) (x i) (∀ j, F j) x :=
  ⟨piIncl x i, piIncl_apply_self x i, ContinuousMap.eval i, rfl, by
    rw [eval_comp_piIncl]; exact .refl _⟩

end PointedHomotopyRetract

/-! ### 3. Degree-graded homotopy abelian groups and bridge to `AddCommGroup.HasAddRetract` -/

/-- The degree-graded **homotopy abelian groups** of a pointed space `(X, x₀)`:
* degree `0`: the trivial group `PUnit.{u + 1}`;
* degree `1`: the abelianized fundamental group `Additive (Abelianization (FundamentalGroup X x₀))`;
* degree `m + 2`: the higher homotopy group `Additive (π_ (m + 2) X x₀)`. -/
def homotopyAbGroup (X : Type u) [TopologicalSpace X] (x₀ : X) : ℕ → Type u
  | 0 => PUnit.{u + 1}
  | 1 => Additive (Group.Abelianization (FundamentalGroup X x₀))
  | m + 2 => Additive (π_ (m + 2) X x₀)

/-- Canonical `AddCommGroup` structure on `TauCeti.homotopyAbGroup X x₀ m` for every `m : ℕ`. -/
instance instAddCommGroupHomotopyAbGroup (X : Type u) [TopologicalSpace X] (x₀ : X) :
    ∀ m : ℕ, AddCommGroup (homotopyAbGroup X x₀ m)
  | 0 => inferInstanceAs (AddCommGroup PUnit.{u + 1})
  | 1 => inferInstanceAs (AddCommGroup (Additive (Group.Abelianization (FundamentalGroup X x₀))))
  | m + 2 => inferInstanceAs (AddCommGroup (Additive (π_ (m + 2) X x₀)))

/-- In degree `0`, `homotopyAbGroup X x₀ 0` is a subsingleton. -/
instance instSubsingletonHomotopyAbGroupZero (X : Type u) [TopologicalSpace X] (x₀ : X) :
    Subsingleton (homotopyAbGroup X x₀ 0) :=
  inferInstanceAs (Subsingleton PUnit.{u + 1})

/-- Additive equivalence `homotopyAbGroup X x₀ 1 ≃+ Additive (Abelianization (π₁(X, x₀)))`. -/
def homotopyAbGroupOneAddEquiv (X : Type u) [TopologicalSpace X] (x₀ : X) :
    homotopyAbGroup X x₀ 1 ≃+ Additive (Group.Abelianization (FundamentalGroup X x₀)) :=
  AddEquiv.refl _

/-- Additive equivalence `homotopyAbGroup X x₀ (m + 2) ≃+ Additive (π_ (m + 2) X x₀)`. -/
def homotopyAbGroupSuccSuccAddEquiv (X : Type u) [TopologicalSpace X] (x₀ : X) (m : ℕ) :
    homotopyAbGroup X x₀ (m + 2) ≃+ Additive (π_ (m + 2) X x₀) :=
  AddEquiv.refl _

/-- Functorial additive homomorphism on `homotopyAbGroup` induced by a based continuous map
`f : C(X, Y)` with `f x₀ = y₀`. -/
def homotopyAbGroupMap {X : Type u} [TopologicalSpace X] {x₀ : X}
    {Y : Type v} [TopologicalSpace Y] {y₀ : Y}
    (f : C(X, Y)) (hf : f x₀ = y₀) :
    ∀ m : ℕ, homotopyAbGroup X x₀ m →+ homotopyAbGroup Y y₀ m
  | 0 => 0
  | 1 => (Group.Abelianization.map (FundamentalGroup.mapOfEq f hf)).toAdditive
  | m + 2 => (HomotopyGroup.mapHom (N := Fin (m + 2)) f hf).toAdditive

/-- Identity law for `homotopyAbGroupMap`. -/
@[simp]
theorem homotopyAbGroupMap_id {X : Type u} [TopologicalSpace X] (x₀ : X) :
    ∀ m : ℕ, homotopyAbGroupMap (y₀ := x₀) (ContinuousMap.id X) (ContinuousMap.id_apply x₀) m =
      AddMonoidHom.id (homotopyAbGroup X x₀ m)
  | 0 => AddMonoidHom.ext fun _ ↦ Subsingleton.elim _ _
  | 1 => AddMonoidHom.ext fun a ↦ by
    induction a using Additive.rec with | ofMul a =>
    induction a using QuotientGroup.induction_on with | H g =>
    change Additive.ofMul (Group.Abelianization.map
      (FundamentalGroup.mapOfEq (y := x₀) (ContinuousMap.id X) (ContinuousMap.id_apply x₀))
      (Group.Abelianization.of g)) = Additive.ofMul (Group.Abelianization.of g)
    rw [Group.Abelianization.map_of, FundamentalGroup.mapOfEq_id (ContinuousMap.id_apply x₀)]
  | m + 2 => AddMonoidHom.ext fun a ↦ by
    have h1 := congrArg (fun φ : π_ (m + 2) X x₀ →* π_ (m + 2) X x₀ ↦
        Additive.ofMul (φ (Additive.toMul (a : Additive (π_ (m + 2) X x₀)))))
      (HomotopyGroup.mapHom_id (N := Fin (m + 2)) (x := x₀))
    exact h1

/-- Composition law for `homotopyAbGroupMap`. -/
@[simp]
theorem homotopyAbGroupMap_comp {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {x₀ : X} {y₀ : Y} {z₀ : Z}
    (g : C(Y, Z)) (hg : g y₀ = z₀) (f : C(X, Y)) (hf : f x₀ = y₀) :
    ∀ m : ℕ, (homotopyAbGroupMap g hg m).comp (homotopyAbGroupMap f hf m) =
      homotopyAbGroupMap (g.comp f)
        ((ContinuousMap.comp_apply g f x₀).trans ((congrArg g hf).trans hg)) m
  | 0 => AddMonoidHom.ext fun _ ↦ Subsingleton.elim _ _
  | 1 => AddMonoidHom.ext fun a ↦ by
    induction a using Additive.rec with | ofMul a =>
    induction a using QuotientGroup.induction_on with | H p =>
    change Additive.ofMul (Group.Abelianization.map (FundamentalGroup.mapOfEq g hg)
        (Group.Abelianization.map (FundamentalGroup.mapOfEq f hf) (Group.Abelianization.of p))) =
      Additive.ofMul (Group.Abelianization.map (FundamentalGroup.mapOfEq (g.comp f) _)
        (Group.Abelianization.of p))
    rw [Group.Abelianization.map_of, Group.Abelianization.map_of, Group.Abelianization.map_of,
      ← FundamentalGroup.mapOfEq_comp g f hf hg p]
  | m + 2 => AddMonoidHom.ext fun a ↦ by
    induction a using Additive.rec with | ofMul a =>
    change Additive.ofMul
        ((HomotopyGroup.mapHom (N := Fin (m + 2)) g hg).comp
          (HomotopyGroup.mapHom (N := Fin (m + 2)) f hf) a) =
      Additive.ofMul (HomotopyGroup.mapHom (N := Fin (m + 2)) (g.comp f) _ a)
    rw [HomotopyGroup.mapHom_comp]

/-- Congruence of `homotopyAbGroupMap` under equality of underlying continuous maps. -/
theorem homotopyAbGroupMap_congr {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}
    {f₀ f₁ : C(X, Y)} (h : f₀ = f₁) (hf₀ : f₀ x₀ = y₀) (hf₁ : f₁ x₀ = y₀) (m : ℕ) :
    homotopyAbGroupMap f₀ hf₀ m = homotopyAbGroupMap f₁ hf₁ m := by subst h; rfl

/-- Constant maps induce the zero homomorphism on `homotopyAbGroup` in every degree `m : ℕ`. -/
@[simp]
theorem homotopyAbGroupMap_const {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (x₀ : X) (y₀ : Y) :
    ∀ m : ℕ, homotopyAbGroupMap (x₀ := x₀) (y₀ := y₀) (ContinuousMap.const X y₀) rfl m = 0
  | 0 => rfl
  | 1 => AddMonoidHom.ext fun a ↦ by
    induction a using Additive.rec with | ofMul a =>
    induction a using QuotientGroup.induction_on with | H p =>
    have hp :
        FundamentalGroup.mapOfEq (x := x₀) (y := y₀) (ContinuousMap.const X y₀) rfl p = 1 := by
      have hp0 := FundamentalGroup.fromPath_mk_out p
      rw [← hp0, FundamentalGroup.mapOfEq_fromPath_eq_one_iff (x := x₀) (y := y₀)
        (ContinuousMap.const X y₀) (by simp)]
      exact Path.Homotopic.refl _
    change Additive.ofMul (Group.Abelianization.map
      (FundamentalGroup.mapOfEq (x := x₀) (y := y₀) (ContinuousMap.const X y₀) rfl)
      (Group.Abelianization.of p)) = 0
    rw [Group.Abelianization.map_of, hp, map_one]; rfl
  | m + 2 => AddMonoidHom.ext fun a ↦ by
    induction a using Additive.rec with | ofMul a =>
    change Additive.ofMul
      (HomotopyGroup.mapHom (N := Fin (m + 2)) (x := x₀) (ContinuousMap.const X y₀) rfl a) = 0
    rw [HomotopyGroup.mapHom_continuousMap_const_eq_one (x := x₀) y₀]; rfl

/-- **Pointed homotopy invariance**: maps homotopic relative to `{x₀}` induce identical
homomorphisms on `homotopyAbGroup` in every degree `m : ℕ`. -/
theorem homotopyAbGroupMap_eq_of_homotopicRel {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}
    {f₀ f₁ : C(X, Y)} (hf₀ : f₀ x₀ = y₀) (hf₁ : f₁ x₀ = y₀)
    (h : f₀.HomotopicRel f₁ {x₀}) :
    ∀ m : ℕ, homotopyAbGroupMap f₀ hf₀ m = homotopyAbGroupMap f₁ hf₁ m
  | 0 => rfl
  | 1 => by
    change (Group.Abelianization.map (FundamentalGroup.mapOfEq f₀ hf₀)).toAdditive =
      (Group.Abelianization.map (FundamentalGroup.mapOfEq f₁ hf₁)).toAdditive
    rw [FundamentalGroup.mapOfEq_eq_of_homotopicRel hf₀ hf₁ (mem_singleton x₀) h]
  | m + 2 => by
    change (HomotopyGroup.mapHom (N := Fin (m + 2)) f₀ hf₀).toAdditive =
      (HomotopyGroup.mapHom (N := Fin (m + 2)) f₁ hf₁).toAdditive
    rw [HomotopyGroup.mapHom_eq_of_homotopicRel (N := Fin (m + 2)) hf₀ (mem_singleton x₀) h]

/-- **Topological-to-algebraic retract bridge**: a pointed homotopy retract `(X, x₀) ↪ (Y, y₀)`
induces an additive retract on `homotopyAbGroup` in every degree `m : ℕ`. -/
theorem PointedHomotopyRetract.hasAddRetract_homotopyAbGroup {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}
    (h : PointedHomotopyRetract X x₀ Y y₀) (m : ℕ) :
    AddCommGroup.HasAddRetract (homotopyAbGroup X x₀ m) (homotopyAbGroup Y y₀ m) := by
  rw [AddCommGroup.hasAddRetract_def]
  rcases h with ⟨i, hi, r, hr, hri⟩
  refine ⟨homotopyAbGroupMap i hi m, homotopyAbGroupMap r hr m, ?_⟩
  rw [homotopyAbGroupMap_comp]
  exact (homotopyAbGroupMap_eq_of_homotopicRel (y₀ := x₀) _ (ContinuousMap.id_apply x₀) hri m).trans
    (homotopyAbGroupMap_id x₀ m)

/-- **Uniform loop-space degree shift**: for every `m : ℕ`,
`homotopyAbGroup (Ω X x₀) (.refl x₀) (m + 1) ≃+ homotopyAbGroup X x₀ (m + 2)`. -/
def homotopyAbGroupLoopAddEquiv (X : Type u) [TopologicalSpace X] (x₀ : X) :
    ∀ m : ℕ, homotopyAbGroup (Ω X x₀) (Path.refl x₀) (m + 1) ≃+ homotopyAbGroup X x₀ (m + 2)
  | 0 =>
    ((HomotopyGroup.fundamentalGroupLoopSpaceMulEquiv (X := X) (x := x₀)).abelianizationCongr.trans
      (Group.Abelianization.equivOfComm (H := π_ 2 X x₀)).symm).toAdditive
  | m + 1 =>
    (HomotopyGroup.pathLoopSpaceMulEquiv (X := X) (x := x₀) (m + 1)).toAdditive

/-- Binary product isomorphism on `homotopyAbGroup` in degrees `m + 2`. -/
def homotopyAbGroupProdAddEquiv (X : Type u) [TopologicalSpace X] (x₀ : X)
    (Y : Type u) [TopologicalSpace Y] (y₀ : Y) (m : ℕ) :
    homotopyAbGroup (X × Y) (x₀, y₀) (m + 2) ≃+
      homotopyAbGroup X x₀ (m + 2) × homotopyAbGroup Y y₀ (m + 2) :=
  (HomotopyGroup.prodMulEquiv (N := Fin (m + 2)) x₀ y₀).toAdditive.trans
    ⟨⟨fun p ↦ (Additive.ofMul (Additive.toMul p).1, Additive.ofMul (Additive.toMul p).2),
      fun p ↦ Additive.ofMul (Additive.toMul p.1, Additive.toMul p.2),
      fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

/-- Indexed product isomorphism on `homotopyAbGroup` in degrees `m + 2`. -/
def homotopyAbGroupPiAddEquiv {ι : Type u} (F : ι → Type u) [∀ i, TopologicalSpace (F i)]
    (x : ∀ i, F i) (m : ℕ) :
    homotopyAbGroup (∀ i, F i) x (m + 2) ≃+ ∀ i, homotopyAbGroup (F i) (x i) (m + 2) :=
  (HomotopyGroup.piMulEquiv (N := Fin (m + 2)) x).toAdditive.trans
    ⟨⟨fun f i ↦ Additive.ofMul (Additive.toMul f i),
      fun f ↦ Additive.ofMul (fun i ↦ Additive.toMul (f i)),
      fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

private theorem hasAddRetract_pi_homotopyAbGroup_of_maps {ι : Type*} [Finite ι]
    {A : ι → Type u} [∀ j, TopologicalSpace (A j)] {a₀ : ∀ j, A j}
    {W : Type v} [TopologicalSpace W] {w₀ : W}
    (i : ∀ j, C(A j, W)) (hi : ∀ j, i j (a₀ j) = w₀)
    (r : ∀ j, C(W, A j)) (hr : ∀ j, r j w₀ = a₀ j)
    (hdiag : ∀ j, (r j).comp (i j) = ContinuousMap.id (A j))
    (hoff : ∀ {j k : ι}, j ≠ k → (r j).comp (i k) = ContinuousMap.const (A k) (a₀ j)) (m : ℕ) :
    AddCommGroup.HasAddRetract (∀ j, homotopyAbGroup (A j) (a₀ j) m)
      (homotopyAbGroup W w₀ m) := by
  refine AddCommGroup.hasAddRetract_pi_of_orthogonal
    (fun k ↦ homotopyAbGroupMap (i k) (hi k) m)
    (fun j ↦ homotopyAbGroupMap (r j) (hr j) m) (fun j a ↦ ?_) (fun {j k} hjk a ↦ ?_)
  · change ((homotopyAbGroupMap (r j) (hr j) m).comp (homotopyAbGroupMap (i j) (hi j) m)) a = a
    rw [homotopyAbGroupMap_comp]
    exact DFunLike.congr_fun ((homotopyAbGroupMap_congr (hdiag j) _
      (ContinuousMap.id_apply (a₀ j)) m).trans (homotopyAbGroupMap_id (a₀ j) m)) a
  · change ((homotopyAbGroupMap (r j) (hr j) m).comp (homotopyAbGroupMap (i k) (hi k) m)) a = 0
    rw [homotopyAbGroupMap_comp]
    exact DFunLike.congr_fun ((homotopyAbGroupMap_congr (hoff hjk) _ rfl m).trans
      (homotopyAbGroupMap_const (a₀ k) (a₀ j) m)) a

/-- **Indexed wedge-sum retraction on homotopy abelian groups**: for every finite family of
pointed spaces `(A j, a₀ j)` and every degree `m : ℕ`, the product
`∀ j, homotopyAbGroup (A j) (a₀ j) m` is an additive retract of
`homotopyAbGroup (WedgeSum a₀) (WedgeSum.base a₀) m`. -/
theorem hasAddRetract_pi_homotopyAbGroup_wedge {ι : Type*} [Finite ι] {A : ι → Type u}
    [∀ j, TopologicalSpace (A j)] (a₀ : ∀ j, A j) (m : ℕ) :
    AddCommGroup.HasAddRetract (∀ j, homotopyAbGroup (A j) (a₀ j) m)
      (homotopyAbGroup (WedgeSum a₀) (WedgeSum.base a₀) m) := by
  classical
  exact hasAddRetract_pi_homotopyAbGroup_of_maps
    (fun k ↦ WedgeSum.incl a₀ k) (fun k ↦ WedgeSum.incl_apply_self k)
    (fun j ↦ WedgeSum.proj a₀ j) (fun j ↦ WedgeSum.proj_base j)
    (fun j ↦ WedgeSum.proj_comp_incl (x := a₀) j)
    (fun {j k} hjk ↦ ContinuousMap.ext fun z ↦ WedgeSum.proj_incl_of_ne (x := a₀) hjk.symm z) m

/-- **Wedge-sum multiplicity extraction on homotopy abelian groups**: for every `c : ℕ` and every
degree `m : ℕ`, the `c`-fold direct sum `Fin c → homotopyAbGroup X x₀ m` is an additive retract of
`homotopyAbGroup (WedgeSum (fun _ : Fin c ↦ x₀)) _ m`. -/
theorem hasAddRetract_fin_homotopyAbGroup_wedge {X : Type u} [TopologicalSpace X] (x₀ : X)
    (c m : ℕ) :
    AddCommGroup.HasAddRetract (Fin c → homotopyAbGroup X x₀ m)
      (homotopyAbGroup (WedgeSum (fun _ : Fin c ↦ x₀))
        (WedgeSum.base (fun _ : Fin c ↦ x₀)) m) :=
  hasAddRetract_pi_homotopyAbGroup_wedge (fun _ : Fin c ↦ x₀) m

private theorem hasAddRetract_pi_homotopyAbGroup_of_loop_retract_aux {ι : Type*}
    {A : ι → Type u} [∀ j, TopologicalSpace (A j)] {a₀ : ∀ j, A j}
    {W : Type*} [TopologicalSpace W] {w₀ : W} {Y : Type v} [TopologicalSpace Y] {y₀ : Y} {d : ℕ}
    (hW : AddCommGroup.HasAddRetract
      (∀ j : ι, homotopyAbGroup (Ω (A j) (a₀ j)) (Path.refl (a₀ j)) (d + 1))
      (homotopyAbGroup W w₀ (d + 1)))
    (h : PointedHomotopyRetract W w₀ (Ω Y y₀) (Path.refl y₀)) :
    AddCommGroup.HasAddRetract (∀ j : ι, homotopyAbGroup (A j) (a₀ j) (d + 2))
      (homotopyAbGroup Y y₀ (d + 2)) :=
  ((AddCommGroup.HasAddRetract.of_addEquiv
      (AddEquiv.piCongrRight fun j ↦ (homotopyAbGroupLoopAddEquiv (A j) (a₀ j) d).symm)).trans
    (hW.trans (h.hasAddRetract_homotopyAbGroup (d + 1)))).trans
    (AddCommGroup.HasAddRetract.of_addEquiv (homotopyAbGroupLoopAddEquiv Y y₀ d))

/-- **Loop-product retract extraction on higher homotopy groups**: if a finite product of loop
spaces `∀ j, Ω (A j) (a₀ j)` is a pointed homotopy retract of `Ω Y y₀`, then for every `d : ℕ`,
the product `∀ j, homotopyAbGroup (A j) (a₀ j) (d + 2)` is an additive retract of
`homotopyAbGroup Y y₀ (d + 2)`. -/
theorem hasAddRetract_pi_homotopyAbGroup_of_pi_loop_retract {ι : Type*} [Finite ι]
    {A : ι → Type u} [∀ j, TopologicalSpace (A j)] {a₀ : ∀ j, A j}
    {Y : Type v} [TopologicalSpace Y] {y₀ : Y}
    (h : PointedHomotopyRetract (∀ j : ι, Ω (A j) (a₀ j)) (fun j ↦ Path.refl (a₀ j))
      (Ω Y y₀) (Path.refl y₀)) (d : ℕ) :
    AddCommGroup.HasAddRetract (∀ j : ι, homotopyAbGroup (A j) (a₀ j) (d + 2))
      (homotopyAbGroup Y y₀ (d + 2)) := by
  let r₀ : ∀ j : ι, Ω (A j) (a₀ j) := fun j ↦ Path.refl (a₀ j)
  exact hasAddRetract_pi_homotopyAbGroup_of_loop_retract_aux
    (hasAddRetract_pi_homotopyAbGroup_of_maps (a₀ := r₀)
      (fun k ↦ piIncl r₀ k) (fun k ↦ piIncl_apply_self r₀ k)
      (fun j ↦ ContinuousMap.eval j) (fun _ ↦ rfl)
      (fun j ↦ eval_comp_piIncl r₀ j) (fun hjk ↦ eval_comp_piIncl_of_ne r₀ hjk) (d + 1)) h

/-- **Loop-wedge retract extraction on higher homotopy groups**: if the loop space of a finite
wedge `Ω (WedgeSum a₀)` is a pointed homotopy retract of `Ω Y y₀`, then for every `d : ℕ`, the
product `∀ j, homotopyAbGroup (A j) (a₀ j) (d + 2)` is an additive retract of
`homotopyAbGroup Y y₀ (d + 2)`. -/
theorem hasAddRetract_pi_homotopyAbGroup_loop_wedge {ι : Type*} [Finite ι]
    {A : ι → Type u} [∀ j, TopologicalSpace (A j)] {a₀ : ∀ j, A j}
    {Y : Type v} [TopologicalSpace Y] {y₀ : Y}
    (h : PointedHomotopyRetract (Ω (WedgeSum a₀) (WedgeSum.base a₀))
      (Path.refl (WedgeSum.base a₀)) (Ω Y y₀) (Path.refl y₀)) (d : ℕ) :
    AddCommGroup.HasAddRetract (∀ j : ι, homotopyAbGroup (A j) (a₀ j) (d + 2))
      (homotopyAbGroup Y y₀ (d + 2)) := by
  classical
  exact hasAddRetract_pi_homotopyAbGroup_of_loop_retract_aux
    (hasAddRetract_pi_homotopyAbGroup_of_maps
      (fun k ↦ (WedgeSum.incl a₀ k).loopMap (WedgeSum.incl_apply_self k))
      (fun k ↦ (WedgeSum.incl a₀ k).loopMap_refl (WedgeSum.incl_apply_self k))
      (fun j ↦ (WedgeSum.proj a₀ j).loopMap (WedgeSum.proj_base j))
      (fun j ↦ (WedgeSum.proj a₀ j).loopMap_refl (WedgeSum.proj_base j))
      (fun j ↦ ContinuousMap.ext fun γ ↦ Path.ext (funext fun t ↦ by
        simp [ContinuousMap.loopMap_apply]))
      (fun {j k} hjk ↦ ContinuousMap.ext fun γ ↦ Path.ext (funext fun t ↦ by
        simp [ContinuousMap.loopMap_apply, WedgeSum.proj_incl_of_ne (x := a₀) hjk.symm]))
      (d + 1)) h

/-! ### 4. Concrete `[Nontrivial]` positive and negative witnesses -/

/-- Positive `[Nontrivial]` witness: `(Bool, false)` is a pointed homotopy retract of
`(Bool × Bool, (false, false))`. -/
theorem pointedHomotopyRetract_bool_prod :
    Nontrivial Bool ∧ PointedHomotopyRetract Bool false (Bool × Bool) (false, false) :=
  ⟨inferInstance, PointedHomotopyRetract.prodLeft Bool false Bool false⟩

private theorem eq_of_joined_bool {b₁ b₂ : Bool} (h : Joined b₁ b₂) : b₁ = b₂ := by
  obtain ⟨γ⟩ := h
  exact (isPreconnected_range γ.continuous).subsingleton ⟨0, γ.source⟩ ⟨1, γ.target⟩

/-- Negative `[Nontrivial]` witness: the discrete two-point space `(Bool, false)` is not a
pointed homotopy retract of the connected unit interval `(I, 0)`. -/
theorem not_pointedHomotopyRetract_bool_unitInterval :
    Nontrivial Bool ∧ Nontrivial I ∧ ¬ PointedHomotopyRetract Bool false I (0 : I) := by
  refine ⟨inferInstance, inferInstance, ?_⟩
  rintro ⟨i, hi, r, hr, ⟨H⟩⟩
  have htrue : r (i true) = true := eq_of_joined_bool ⟨H.toHomotopy.evalAt true⟩
  have hfalse : r (i false) = false := by rw [hi, hr]
  have hfeq : r (i false) = r (i true) :=
    (isPreconnected_range r.continuous).subsingleton ⟨i false, rfl⟩ ⟨i true, rfl⟩
  exact Bool.false_ne_true (hfalse.symm.trans (hfeq.trans htrue))

end TauCeti
