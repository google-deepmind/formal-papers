module

public import PaperLib.Combinatorics.RibbonGraph.RotationMap.Interpolation
public import PaperLib.Combinatorics.RibbonGraph.RotationMap.Faces

import TauCeti.GroupTheory.Perm.SwapFactors
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Bridge Gluing Genus Bounds and Quadrilateral Embeddings from Degree-4 Faces

This module develops two surface-embedding building blocks for finite simple-graph rotation systems
(`SimpleGraph.IsGraphRotation`, `SimpleGraph.rotationGenus`, `SimpleGraph.graphGenus`) and closed
2-cell quadrilateral surface embeddings (`SimpleGraph.AdmitsQuadrilateralEmbedding`):

1. **First-bridge genus invariance (`FirstBridgeGluing`)**:
   - `SimpleGraph.graphGenus_sup_edge_eq_of_not_reachable`: adding a single bridge edge `edge x y`
     between unreachable vertices `x` and `y` leaves `graphGenus` unchanged.
   - `SimpleGraph.graphGenus_sum_sup_bridges_le`: adding a nonempty finset `E` of cross-bridges
     to a disjoint sum `G₁ ⊕g G₂` gives genus at most
     `G₁.graphGenus + G₂.graphGenus + E.card - 1`.
2. **Quadrilateral surface embeddings from degree-4 rotation faces (`QuadFromDegreeFour`)**:
   - `SimpleGraph.admitsQuadrilateralEmbedding_of_forall_faceDegree_eq_four`: any connected finite
     graph of minimum degree at least `2` with an all-degree-4 rotation system admits a strong
     orientable quadrilateral surface embedding.

## Main declarations

* `SimpleGraph.graphGenus_sup_edge_eq_of_not_reachable`
* `SimpleGraph.graphGenus_sum_sup_bridges_le`
* `SimpleGraph.admitsQuadrilateralEmbedding_of_forall_faceDegree_eq_four`

## References

* Christian Millichap, Fabian Salinas, *Embedding Grid Graphs on Surfaces*, arXiv:2104.12270
  (2021) (source licensed under CC BY 4.0).
-/

public section

universe u v

namespace SimpleGraph

open Equiv Equiv.Perm MulAction TauCeti

/-! ### 1. First-Bridge Genus Invariance and Multi-Bridge Upper Bound -/

section FirstBridgeGluing

private lemma orbitRel_closure_map_bg {X Y : Type*} {ρ₁ α₁ : Perm X} {ρ₂ α₂ : Perm Y} (f : X → Y)
    (hρ : ∀ x, orbitRel (Subgroup.closure {ρ₂, α₂}) Y (f (ρ₁ x)) (f x))
    (hα : ∀ x, orbitRel (Subgroup.closure {ρ₂, α₂}) Y (f (α₁ x)) (f x)) :
    ∀ g ∈ Subgroup.closure ({ρ₁, α₁} : Set (Perm X)),
      ∀ x, orbitRel (Subgroup.closure {ρ₂, α₂}) Y (f (g x)) (f x) := fun g hg ↦ by
  let H₂ := Subgroup.closure ({ρ₂, α₂} : Set (Perm Y))
  refine Subgroup.closure_induction ?_ (fun _ ↦ ⟨1, rfl⟩)
    (fun a b _ _ ha hb x ↦ (orbitRel H₂ Y).trans (ha (b x)) (hb x))
    (fun a _ ha x ↦ by
      have h := ha (a⁻¹ x); simp only [Perm.coe_inv, Equiv.apply_symm_apply] at h
      exact (orbitRel H₂ Y).symm h) hg
  rintro t (rfl | ht) x
  · exact hρ x
  · rw [Set.mem_singleton_iff.mp ht]; exact hα x

private lemma card_orbitRelQuotient_permCongr_bg {X Y : Type*} (e : X ≃ Y) (ρ α : Perm X) :
    Nat.card (orbitRel.Quotient (Subgroup.closure {e.permCongr ρ, e.permCongr α}) Y) =
      Nat.card (orbitRel.Quotient (Subgroup.closure {ρ, α}) X) := by
  let G₁ := Subgroup.closure ({ρ, α} : Set (Perm X))
  let G₂ := Subgroup.closure ({e.permCongr ρ, e.permCongr α} : Set (Perm Y))
  have h1 := orbitRel_closure_map_bg (ρ₁ := ρ) (α₁ := α) (ρ₂ := e.permCongr ρ)
    (α₂ := e.permCongr α) e
    (fun _ ↦ ⟨⟨e.permCongr ρ, Subgroup.subset_closure (Set.mem_insert _ _)⟩, by simp⟩)
    (fun _ ↦ ⟨⟨e.permCongr α, Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)⟩, by simp⟩)
  have h2 := orbitRel_closure_map_bg (ρ₁ := e.permCongr ρ) (α₁ := e.permCongr α)
    (ρ₂ := ρ) (α₂ := α) e.symm
    (fun _ ↦ ⟨⟨ρ, Subgroup.subset_closure (Set.mem_insert _ _)⟩, by simp⟩)
    (fun _ ↦ ⟨⟨α, Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)⟩, by simp⟩)
  let φ : orbitRel.Quotient G₁ X ≃ orbitRel.Quotient G₂ Y :=
    { toFun := Quotient.lift (fun x ↦ Quotient.mk'' (e x)) fun _ _ ⟨⟨g, hg⟩, h⟩ ↦
        Quotient.sound (h ▸ h1 g hg _)
      invFun := Quotient.lift (fun y ↦ Quotient.mk'' (e.symm y)) fun _ _ ⟨⟨g, hg⟩, h⟩ ↦
        Quotient.sound (h ▸ h2 g hg _)
      left_inv := fun q ↦ Quotient.inductionOn q fun _ ↦ by simp
      right_inv := fun q ↦ Quotient.inductionOn q fun _ ↦ by simp }
  exact Nat.card_congr φ.symm

private lemma reachable_of_mem_closure_rot_symm {V : Type u} {G : SimpleGraph V}
    {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ) :
    ∀ g ∈ Subgroup.closure ({ρ, dartSymmPerm G} : Set (Perm G.Dart)),
      ∀ d : G.Dart, G.Reachable d.fst (g d).fst := fun g hg ↦ by
  refine Subgroup.closure_induction ?_ (fun _ ↦ Reachable.refl _)
    (fun a b _ _ ha hb d ↦ (hb d).trans (ha (b d)))
    (fun a _ ha d ↦ by simpa using (ha (a⁻¹ d)).symm) hg
  rintro t (rfl | ht) d
  · rw [hρ.fst_apply d]
  · rw [Set.mem_singleton_iff.mp ht, dartSymmPerm_apply]; exact d.adj.reachable

private lemma sameCycle_of_step_eq_bg {α β : Type*} {π : Perm α} (f : α → β)
    (hf : ∀ x, f (π x) = f x) {x y : α} (hsc : π.SameCycle x y) : f x = f y := by
  obtain ⟨k, rfl⟩ := hsc
  have hinv : ∀ z, f (π⁻¹ z) = f z := fun z ↦ by simpa using (hf (π⁻¹ z)).symm
  have hpow : ∀ m : ℤ, f ((π ^ m) x) = f x := fun m ↦ Int.induction_on m rfl
    (fun _ ih ↦ by rw [add_comm _ (1 : ℤ), zpow_add, zpow_one, Perm.mul_apply, hf, ih])
    (fun _ ih ↦ by
      rw [sub_eq_add_neg, add_comm _ (-1 : ℤ), zpow_add, zpow_neg_one, Perm.mul_apply, hinv, ih])
  exact (hpow k).symm

private lemma sameCycle_mul_swap_self_of_fixed_bg {α : Type*} [DecidableEq α]
    {τ : Perm α} {a p : α} (hp : τ p = p) :
    (∀ x y : α, τ.SameCycle x y → (τ * Equiv.swap a p).SameCycle x y) ∧
      (τ * Equiv.swap a p).SameCycle a p := by
  refine ⟨fun _ _ hxy ↦ hxy.of_forall_sameCycle_apply fun z ↦ ?_, ⟨1, by simp [hp]⟩⟩
  by_cases hzp : z = p
  · subst hzp; rw [hp]
  · by_cases hza : z = a
    · subst hza; exact ⟨2, by simp [sq, Perm.mul_apply, Equiv.swap_apply_right, hp]⟩
    · exact ⟨1, by simp [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hza hzp]⟩

private noncomputable def attachDartSwap_bg {α : Type*} [DecidableEq α]
    (σ : Perm (α ⊕ Bool)) (p : α → Prop) (b : Bool) : Perm (α ⊕ Bool) := by
  classical exact if h : ∃ a : α, p a then σ * Equiv.swap (Sum.inl h.choose) (Sum.inr b) else σ

private lemma attachDartSwap_pos_bg {α : Type*} [DecidableEq α] (σ : Perm (α ⊕ Bool))
    {p : α → Prop} (b : Bool) (h : ∃ a : α, p a) :
    attachDartSwap_bg σ p b = σ * Equiv.swap (Sum.inl h.choose) (Sum.inr b) := by
  classical exact dite_eq_left h

private lemma attachDartSwap_neg_bg {α : Type*} [DecidableEq α] (σ : Perm (α ⊕ Bool))
    {p : α → Prop} (b : Bool) (h : ¬ ∃ a : α, p a) : attachDartSwap_bg σ p b = σ := by
  classical exact dite_eq_right h

private lemma attachDartSwap_fst_bg {α γ : Type*} [DecidableEq α] {σ : Perm (α ⊕ Bool)}
    {p : α → Prop} {b : Bool} (fst : α ⊕ Bool → γ) (w : γ) (hσ : ∀ x, fst (σ x) = fst x)
    (hp : ∀ a, p a → fst (Sum.inl a) = w) (hb : fst (Sum.inr b) = w) (x : α ⊕ Bool) :
    fst (attachDartSwap_bg σ p b x) = fst x := by
  by_cases h : ∃ a : α, p a
  · rw [attachDartSwap_pos_bg σ b h, Perm.mul_apply, hσ]
    rcases eq_or_ne x (Sum.inl h.choose) with rfl | hx1
    · rw [Equiv.swap_apply_left, hb]; exact (hp _ h.choose_spec).symm
    · rcases eq_or_ne x (Sum.inr b) with rfl | hx2
      · rw [Equiv.swap_apply_right, hb]; exact hp _ h.choose_spec
      · rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2]
  · rw [attachDartSwap_neg_bg σ b h]; exact hσ x

private lemma attachDartSwap_sameCycle_bg {α : Type*} [DecidableEq α] {σ : Perm (α ⊕ Bool)}
    {p : α → Prop} {b : Bool} (hfix : σ (Sum.inr b) = Sum.inr b) :
    ∀ x y, σ.SameCycle x y → (attachDartSwap_bg σ p b).SameCycle x y := by
  by_cases h : ∃ a : α, p a
  · rw [attachDartSwap_pos_bg σ b h]; exact (sameCycle_mul_swap_self_of_fixed_bg hfix).1
  · rw [attachDartSwap_neg_bg σ b h]; exact fun _ _ hxy ↦ hxy

private lemma attachDartSwap_sameCycle_choose_bg {α : Type*} [DecidableEq α] {σ : Perm (α ⊕ Bool)}
    {p : α → Prop} {b : Bool} (hfix : σ (Sum.inr b) = Sum.inr b) (h : ∃ a : α, p a) :
    (attachDartSwap_bg σ p b).SameCycle (Sum.inl h.choose) (Sum.inr b) := by
  rw [attachDartSwap_pos_bg σ b h]; exact (sameCycle_mul_swap_self_of_fixed_bg hfix).2

private lemma attachDartSwap_orbitCount_bg {α : Type*} [DecidableEq α] [Finite α]
    {σ : Perm (α ⊕ Bool)} {p : α → Prop} [Decidable (∃ a : α, p a)] {b : Bool}
    (hfix : σ (Sum.inr b) = Sum.inr b) :
    orbitCount (attachDartSwap_bg σ p b) + (if ∃ a : α, p a then 1 else 0) = orbitCount σ := by
  by_cases h : ∃ a : α, p a
  · rw [attachDartSwap_pos_bg σ b h, ite_eq_left h]
    exact orbitCount_mul_swap_add_one hfix Sum.inl_ne_inr
  · rw [attachDartSwap_neg_bg σ b h, ite_eq_right h, add_zero]

private lemma attachDartSwap_apply_inl_ne_bg {α : Type*} [DecidableEq α] (σ : Perm (α ⊕ Bool))
    {p : α → Prop} (b : Bool) {a : α} (hne : ∀ h : ∃ d : α, p d, a ≠ h.choose) :
    attachDartSwap_bg σ p b (Sum.inl a) = σ (Sum.inl a) := by
  by_cases h : ∃ d : α, p d
  · rw [attachDartSwap_pos_bg σ b h, Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne (fun heq ↦ hne h (Sum.inl.inj heq)) Sum.inl_ne_inr]
  · rw [attachDartSwap_neg_bg σ b h]

private lemma attachDartSwap_apply_inr_ne_bg {α : Type*} [DecidableEq α] (σ : Perm (α ⊕ Bool))
    {p : α → Prop} {b b' : Bool} (hbb : b' ≠ b) :
    attachDartSwap_bg σ p b (Sum.inr b') = σ (Sum.inr b') := by
  by_cases h : ∃ d : α, p d
  · rw [attachDartSwap_pos_bg σ b h, Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (fun heq ↦ hbb (Sum.inr.inj heq))]
  · rw [attachDartSwap_neg_bg σ b h]

/-- **First-bridge genus invariance**: adding a single edge `edge x y` between two unreachable
vertices of a finite simple graph leaves its orientable combinatorial genus unchanged. -/
theorem graphGenus_sup_edge_eq_of_not_reachable {V : Type u} [Finite V] {G : SimpleGraph V}
    {x y : V} (hne : x ≠ y) (hreach : ¬ G.Reachable x y) :
    (G ⊔ SimpleGraph.edge x y).graphGenus = G.graphGenus := by
  refine le_antisymm ?_ (graphGenus_le_of_le le_sup_left)
  have hnadj : ¬ G.Adj x y := fun h ↦ hreach h.reachable
  let G' := G ⊔ edge x y
  have hG'_adj : ∀ a b : V, G'.Adj a b ↔ G.Adj a b ∨ (a = x ∧ b = y ∨ a = y ∧ b = x) :=
    fun a b ↦ by
      simp only [G', sup_adj, edge_adj]
      refine or_congr_right ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hne; exact hne.symm]
  classical
  let e : G.Dart ⊕ Bool ≃ G'.Dart :=
    { toFun := Sum.elim (fun d ↦ ⟨(d.fst, d.snd), Or.inl d.adj⟩)
        (fun b ↦ if b then ⟨(y, x), (hG'_adj y x).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
          else ⟨(x, y), (hG'_adj x y).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩)
      invFun := fun d ↦
        if h1 : d.fst = x ∧ d.snd = y then Sum.inr false
        else if h2 : d.fst = y ∧ d.snd = x then Sum.inr true
        else Sum.inl ⟨(d.fst, d.snd), by
          rcases (hG'_adj d.fst d.snd).mp d.adj with hg | (⟨h1a, h1b⟩ | ⟨h2a, h2b⟩)
          · exact hg
          · exact (h1 ⟨h1a, h1b⟩).elim
          · exact (h2 ⟨h2a, h2b⟩).elim⟩
      left_inv := fun z ↦ by
        rcases z with d | (_ | _)
        · have h1 : ¬ (d.fst = x ∧ d.snd = y) := fun ⟨hf, hs⟩ ↦
            hnadj (by rw [← hf, ← hs]; exact d.adj)
          have h2 : ¬ (d.fst = y ∧ d.snd = x) := fun ⟨hf, hs⟩ ↦
            hnadj (by rw [← hf, ← hs]; exact d.adj.symm)
          simp only [Sum.elim_inl, h1, ↓reduceDIte, h2]
        · simp
        · simp [hne.symm]
      right_inv := fun d ↦ by
        dsimp only; split_ifs with h1 h2
        · exact Dart.ext _ _ (Prod.ext h1.1.symm h1.2.symm)
        · exact Dart.ext _ _ (Prod.ext h2.1.symm h2.2.symm)
        · exact Dart.ext _ _ rfl }
  obtain ⟨ρ, hρ, hgen⟩ := exists_isGraphRotation_rotationGenus_eq_graphGenus G
  let α : Perm G.Dart := dartSymmPerm G
  let α' : Perm (G.Dart ⊕ Bool) := Perm.sumCongr α (Equiv.swap false true)
  have hα'_eq : e.permCongr α' = dartSymmPerm G' := by
    refine Equiv.ext fun z ↦ ?_; obtain ⟨w, rfl⟩ := e.surjective z
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, dartSymmPerm_apply]
    rcases w with d | (_ | _) <;> exact Dart.ext _ _ rfl
  let σ₀ : Perm (G.Dart ⊕ Bool) := Perm.sumCongr ρ 1
  let σ₁ : Perm (G.Dart ⊕ Bool) := attachDartSwap_bg σ₀ (fun d ↦ d.fst = x) false
  let ρ' : Perm (G.Dart ⊕ Bool) := attachDartSwap_bg σ₁ (fun d ↦ d.fst = y) true
  have hσ₀_fix_false : σ₀ (Sum.inr false) = Sum.inr false := rfl
  have hσ₁_fix_true : σ₁ (Sum.inr true) = Sum.inr true :=
    (attachDartSwap_apply_inr_ne_bg σ₀ (by decide : true ≠ false)).trans rfl
  have hfst_σ₀ : ∀ z, (e (σ₀ z)).fst = (e z).fst := fun z ↦ by
    rcases z with d | (_ | _) <;> [exact hρ.fst_apply d; rfl; rfl]
  have hfst_ρ' : ∀ z, (e (ρ' z)).fst = (e z).fst :=
    attachDartSwap_fst_bg (fun z ↦ (e z).fst) y
      (attachDartSwap_fst_bg (fun z ↦ (e z).fst) x hfst_σ₀ (fun _ h ↦ h) rfl) (fun _ h ↦ h) rfl
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have _ : Finite (G.Dart ⊕ Bool) := inferInstance
  have _ : Finite G'.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have hσ₀_same := attachDartSwap_sameCycle_bg (p := fun d : G.Dart ↦ d.fst = x) hσ₀_fix_false
  have hσ₁_same := attachDartSwap_sameCycle_bg (p := fun d : G.Dart ↦ d.fst = y) hσ₁_fix_true
  have hrot' : IsGraphRotation G' (e.permCongr ρ') := fun d₁ d₂ ↦ by
    obtain ⟨x₁, rfl⟩ := e.surjective d₁; obtain ⟨x₂, rfl⟩ := e.surjective d₂
    rw [Equiv.Perm.sameCycle_permCongr_iff, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    refine ⟨fun hsc ↦ sameCycle_of_step_eq_bg (fun z ↦ (e z).fst) hfst_ρ' hsc, fun hfst ↦ ?_⟩
    have hσ₀_inl : ∀ a b : G.Dart, a.fst = b.fst → σ₀.SameCycle (Sum.inl a) (Sum.inl b) :=
      fun a b hab ↦ by
        obtain ⟨k, hk⟩ := (hρ a b).mpr hab
        exact ⟨k, by change (Perm.sumCongr ρ 1 ^ k) (Sum.inl a) = _; rw [sumCongr_zpow]; simp [hk]⟩
    dsimp only [e] at hfst
    rcases x₁ with a₁ | (_ | _) <;> rcases x₂ with a₂ | (_ | _)
    · exact hσ₁_same _ _ (hσ₀_same _ _ (hσ₀_inl a₁ a₂ hfst))
    · have hx : ∃ d : G.Dart, d.fst = x := ⟨a₁, hfst⟩
      exact hσ₁_same _ _
        ((hσ₀_same _ _ (hσ₀_inl a₁ hx.choose (hfst.trans hx.choose_spec.symm))).trans
          (attachDartSwap_sameCycle_choose_bg hσ₀_fix_false hx))
    · have hy : ∃ d : G.Dart, d.fst = y := ⟨a₁, hfst⟩
      exact (hσ₁_same _ _
        (hσ₀_same _ _ (hσ₀_inl a₁ hy.choose (hfst.trans hy.choose_spec.symm)))).trans
          (attachDartSwap_sameCycle_choose_bg hσ₁_fix_true hy)
    · have hx : ∃ d : G.Dart, d.fst = x := ⟨a₂, hfst.symm⟩
      exact hσ₁_same _ _ ((attachDartSwap_sameCycle_choose_bg hσ₀_fix_false hx).symm.trans
        (hσ₀_same _ _ (hσ₀_inl hx.choose a₂ (hx.choose_spec.trans hfst))))
    · rfl
    · exact (hne hfst).elim
    · have hy : ∃ d : G.Dart, d.fst = y := ⟨a₂, hfst.symm⟩
      exact (attachDartSwap_sameCycle_choose_bg hσ₁_fix_true hy).symm.trans
        (hσ₁_same _ _ (hσ₀_same _ _ (hσ₀_inl hy.choose a₂ (hy.choose_spec.trans hfst))))
    · exact (hne.symm hfst).elim
    · rfl
  let _ : Fintype G.Dart := Fintype.ofFinite G.Dart
  let _ : Fintype (G.Dart ⊕ Bool) := Fintype.ofFinite (G.Dart ⊕ Bool)
  let _ : Fintype G'.Dart := Fintype.ofFinite G'.Dart
  have hstep_x : ∀ (hx : ∃ d : G.Dart, d.fst = x),
      ρ' (Sum.inl hx.choose) = Sum.inr false := fun hx ↦
    (attachDartSwap_apply_inl_ne_bg σ₁ true fun hy h ↦ hne (hx.choose_spec.symm.trans
      ((congrArg (fun d ↦ d.fst) h).trans hy.choose_spec))).trans
      (by rw [show σ₁ = attachDartSwap_bg σ₀ (fun d ↦ d.fst = x) false from rfl,
            attachDartSwap_pos_bg σ₀ false hx, Perm.mul_apply, Equiv.swap_apply_left]; rfl)
  have hstep_y : ∀ (hy : ∃ d : G.Dart, d.fst = y),
      ρ' (Sum.inl hy.choose) = Sum.inr true := fun hy ↦ by
    rw [show ρ' = attachDartSwap_bg σ₁ (fun d ↦ d.fst = y) true from rfl,
      attachDartSwap_pos_bg σ₁ true hy, Perm.mul_apply, Equiv.swap_apply_left]
    exact hσ₁_fix_true
  let kx : ℕ := if ∃ d : G.Dart, d.fst = x then 1 else 0
  let ky : ℕ := if ∃ d : G.Dart, d.fst = y then 1 else 0
  have hV0 : orbitCount σ₀ = orbitCount ρ + 2 := by
    rw [show σ₀ = Perm.sumCongr ρ 1 from rfl, orbitCount_sumCongr, orbitCount_one,
      show Nat.card Bool = 2 from by rw [Nat.card_eq_fintype_card, Fintype.card_bool]]
  have hV1 : orbitCount σ₁ + kx = orbitCount σ₀ := attachDartSwap_orbitCount_bg hσ₀_fix_false
  have hV2 : orbitCount ρ' + ky = orbitCount σ₁ := attachDartSwap_orbitCount_bg hσ₁_fix_true
  have hV' : orbitCount ρ' + kx + ky = orbitCount ρ + 2 := by omega
  have hswap_bool : orbitCount (Equiv.swap false true) = 1 := by
    have := orbitCount_swap_add_one (by decide : (false : Bool) ≠ true)
    have hb : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card, Fintype.card_bool]
    omega
  have hmul0 : α' * σ₀ = Perm.sumCongr (α * ρ) (Equiv.swap false true) :=
    Equiv.ext fun z ↦ by cases z <;> rfl
  have hF0 : orbitCount (α' * σ₀) = orbitCount (α * ρ) + 1 := by
    rw [hmul0, orbitCount_sumCongr, hswap_bool]
  have hF1 : orbitCount (α' * σ₁) + kx = orbitCount (α' * σ₀) := by
    by_cases hx : ∃ d : G.Dart, d.fst = x
    · rw [show kx = 1 from ite_eq_left hx, show σ₁ = attachDartSwap_bg σ₀ _ false from rfl,
        attachDartSwap_pos_bg σ₀ false hx, ← mul_assoc]
      refine orbitCount_mul_swap_add_one_of_not_sameCycle fun hsc ↦ ?_
      rw [hmul0] at hsc; exact not_sameCycle_sumCongr_inl_inr _ _ hx.choose false hsc
    · rw [show kx = 0 from ite_eq_right hx, add_zero,
        show σ₁ = attachDartSwap_bg σ₀ _ false from rfl, attachDartSwap_neg_bg σ₀ false hx]
  have hF2 : orbitCount (α' * ρ') + ky = orbitCount (α' * σ₁) := by
    by_cases hy : ∃ d : G.Dart, d.fst = y
    · rw [show ky = 1 from ite_eq_left hy, show ρ' = attachDartSwap_bg σ₁ _ true from rfl,
        attachDartSwap_pos_bg σ₁ true hy, ← mul_assoc]
      refine orbitCount_mul_swap_add_one_of_not_sameCycle fun hsc ↦ ?_
      by_cases hx : ∃ d : G.Dart, d.fst = x
      · rw [show σ₁ = attachDartSwap_bg σ₀ _ false from rfl, attachDartSwap_pos_bg σ₀ false hx,
          ← mul_assoc, Equiv.mul_swap_eq_swap_mul] at hsc
        rcases hsc.sameCycle_or_of_swap_mul with h0 | ⟨hleft, _⟩
        · rw [hmul0] at h0; exact not_sameCycle_sumCongr_inl_inr _ _ hy.choose true h0
        · rcases hleft with hax | hfalse
          · rw [hmul0] at hax
            have hmem : α * ρ ∈ Subgroup.closure ({ρ, α} : Set (Perm G.Dart)) :=
              Subgroup.mul_mem _ (Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl))
                (Subgroup.subset_closure (Set.mem_insert _ _))
            obtain ⟨k, hk⟩ := (sameCycle_sumCongr_inl.mp hax).trans
              (sameCycle_apply_right.mpr (SameCycle.refl (α * ρ) _)).symm
            have hry := reachable_of_mem_closure_rot_symm hρ ((α * ρ) ^ k)
              (Subgroup.zpow_mem _ hmem k) hy.choose
            rw [hk, hy.choose_spec, hx.choose_spec] at hry; exact hreach hry.symm
          · rw [hmul0] at hfalse; exact not_sameCycle_sumCongr_inl_inr _ _ hy.choose true hfalse
      · rw [show σ₁ = attachDartSwap_bg σ₀ _ false from rfl, attachDartSwap_neg_bg σ₀ false hx,
          hmul0] at hsc; exact not_sameCycle_sumCongr_inl_inr _ _ hy.choose true hsc
    · rw [show ky = 0 from ite_eq_right hy, add_zero,
        show ρ' = attachDartSwap_bg σ₁ _ true from rfl, attachDartSwap_neg_bg σ₁ true hy]
  have hF' : orbitCount (α' * ρ') + kx + ky = orbitCount (α * ρ) + 1 := by omega
  have htwo' : 2 * (rotationGenus G' (e.permCongr ρ') : ℤ) =
      2 * (Nat.card (orbitRel.Quotient (Subgroup.closure {ρ', α'}) (G.Dart ⊕ Bool)) : ℤ) -
        dartEulerChar ρ' α' := by
    have h := two_mul_rotationGenus G' (e.permCongr ρ')
    rwa [← hα'_eq, dartEulerChar_permCongr e ρ' α', card_orbitRelQuotient_permCongr_bg e ρ' α'] at h
  have htwo := two_mul_rotationGenus G ρ
  rw [dartEulerChar_eq_sum_sub_card_mul_right, ← orbitCount_mul_comm α' ρ'] at htwo'
  rw [dartEulerChar_eq_sum_sub_card_mul_right, ← orbitCount_mul_comm α ρ] at htwo
  have hcard_sum : (Fintype.card (G.Dart ⊕ Bool) : ℤ) = Fintype.card G.Dart + 2 := by
    have hbool : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card, Fintype.card_bool]
    rw [← Nat.card_eq_fintype_card (α := G.Dart ⊕ Bool), Nat.card_sum,
      Nat.card_eq_fintype_card, hbool]; push_cast; rfl
  rw [hcard_sum] at htwo'
  let H := Subgroup.closure ({ρ, α} : Set (Perm G.Dart))
  let H' := Subgroup.closure ({ρ', α'} : Set (Perm (G.Dart ⊕ Bool)))
  have hC_step_α : ∀ d : G.Dart, orbitRel H' (G.Dart ⊕ Bool) (Sum.inl (α d)) (Sum.inl d) :=
    fun _ ↦ ⟨⟨α', Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)⟩, rfl⟩
  have hC_step_ρ : ∀ d : G.Dart, orbitRel H' (G.Dart ⊕ Bool) (Sum.inl (ρ d)) (Sum.inl d) := by
    have hρ'_mem : ρ' ∈ H' := Subgroup.subset_closure (Set.mem_insert _ _)
    intro d
    by_cases hdx : ∃ hx : ∃ d' : G.Dart, d'.fst = x, d = hx.choose
    · obtain ⟨hx, rfl⟩ := hdx
      have h1 : σ₁ (Sum.inr false) = Sum.inl (ρ hx.choose) := by
        rw [show σ₁ = attachDartSwap_bg σ₀ _ false from rfl,
          attachDartSwap_pos_bg σ₀ false hx, Perm.mul_apply, Equiv.swap_apply_right]; rfl
      exact ⟨⟨ρ' * ρ', H'.mul_mem hρ'_mem hρ'_mem⟩, by
        change ρ' (ρ' (Sum.inl hx.choose)) = _
        rw [hstep_x hx, (attachDartSwap_apply_inr_ne_bg σ₁ (by decide : false ≠ true)).trans h1]⟩
    · have h1 : σ₁ (Sum.inl d) = Sum.inl (ρ d) :=
        (attachDartSwap_apply_inl_ne_bg σ₀ false fun hx h ↦ hdx ⟨hx, h⟩).trans rfl
      by_cases hdy : ∃ hy : ∃ d' : G.Dart, d'.fst = y, d = hy.choose
      · obtain ⟨hy, rfl⟩ := hdy
        have hstep2 : ρ' (Sum.inr true) = Sum.inl (ρ hy.choose) := by
          rw [show ρ' = attachDartSwap_bg σ₁ _ true from rfl,
            attachDartSwap_pos_bg σ₁ true hy, Perm.mul_apply, Equiv.swap_apply_right, h1]
        exact ⟨⟨ρ' * ρ', H'.mul_mem hρ'_mem hρ'_mem⟩, by
          change ρ' (ρ' (Sum.inl hy.choose)) = _; rw [hstep_y hy, hstep2]⟩
      · exact ⟨⟨ρ', hρ'_mem⟩,
          (attachDartSwap_apply_inl_ne_bg σ₁ true fun hy h ↦ hdy ⟨hy, h⟩).trans h1⟩
  have hmap := orbitRel_closure_map_bg Sum.inl hC_step_ρ hC_step_α
  let q : orbitRel.Quotient H G.Dart → orbitRel.Quotient H' (G.Dart ⊕ Bool) :=
    Quotient.lift (fun d ↦ Quotient.mk'' (Sum.inl d))
      fun _ _ ⟨⟨g, hg⟩, h⟩ ↦ Quotient.sound (h ▸ hmap g hg _)
  have hρ'_mem : ρ' ∈ H' := Subgroup.subset_closure (Set.mem_insert _ _)
  have hα'_mem : α' ∈ H' := Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
  have _ : Finite (orbitRel.Quotient H G.Dart) := Finite.of_surjective _ Quotient.mk''_surjective
  have hC_le : Nat.card (orbitRel.Quotient H' (G.Dart ⊕ Bool)) + kx + ky ≤
      Nat.card (orbitRel.Quotient H G.Dart) + 1 := by
    by_cases hnone : (∃ d : G.Dart, d.fst = x) ∨ (∃ d : G.Dart, d.fst = y)
    · have hft : orbitRel H' (G.Dart ⊕ Bool) (Sum.inr true) (Sum.inr false) := ⟨⟨α', hα'_mem⟩, rfl⟩
      have htf : orbitRel H' (G.Dart ⊕ Bool) (Sum.inr false) (Sum.inr true) := ⟨⟨α', hα'_mem⟩, rfl⟩
      have hq_surj : Function.Surjective q := fun c ↦ by
        obtain ⟨z, rfl⟩ := Quotient.exists_rep c
        rcases z with d | (_ | _)
        · exact ⟨Quotient.mk'' d, rfl⟩
        · rcases hnone with hx | hy
          · exact ⟨Quotient.mk'' hx.choose,
              Quotient.sound ((orbitRel H' _).symm ⟨⟨ρ', hρ'_mem⟩, hstep_x hx⟩)⟩
          · exact ⟨Quotient.mk'' hy.choose, Quotient.sound
              ((orbitRel H' _).trans ((orbitRel H' _).symm ⟨⟨ρ', hρ'_mem⟩, hstep_y hy⟩) hft)⟩
        · rcases hnone with hx | hy
          · exact ⟨Quotient.mk'' hx.choose, Quotient.sound
              ((orbitRel H' _).trans ((orbitRel H' _).symm ⟨⟨ρ', hρ'_mem⟩, hstep_x hx⟩) htf)⟩
          · exact ⟨Quotient.mk'' hy.choose,
              Quotient.sound ((orbitRel H' _).symm ⟨⟨ρ', hρ'_mem⟩, hstep_y hy⟩)⟩
      by_cases hboth : (∃ d : G.Dart, d.fst = x) ∧ (∃ d : G.Dart, d.fst = y)
      · obtain ⟨hx, hy⟩ := hboth
        rw [show kx = 1 from ite_eq_left hx, show ky = 1 from ite_eq_left hy]
        have hq_eq : q (Quotient.mk'' hx.choose) = q (Quotient.mk'' hy.choose) :=
          Quotient.sound ((orbitRel H' _).trans ((orbitRel H' _).symm ⟨⟨ρ', hρ'_mem⟩, hstep_x hx⟩)
            ((orbitRel H' _).trans htf ⟨⟨ρ', hρ'_mem⟩, hstep_y hy⟩))
        have hne_q : (Quotient.mk'' hx.choose : orbitRel.Quotient H G.Dart) ≠
            Quotient.mk'' hy.choose := fun heq ↦ by
          obtain ⟨⟨g, hg⟩, hgd⟩ := Quotient.exact heq; change g hy.choose = hx.choose at hgd
          have hry := reachable_of_mem_closure_rot_symm hρ g hg hy.choose
          rw [hgd, hx.choose_spec, hy.choose_spec] at hry; exact hreach hry.symm
        let q' : {c : orbitRel.Quotient H G.Dart // c ≠ Quotient.mk'' hy.choose} →
            orbitRel.Quotient H' (G.Dart ⊕ Bool) := fun c ↦ q c.val
        have hq'_surj : Function.Surjective q' := fun z ↦ by
          obtain ⟨c, rfl⟩ := hq_surj z
          by_cases hc : c = Quotient.mk'' hy.choose
          · subst hc; exact ⟨⟨Quotient.mk'' hx.choose, hne_q⟩, hq_eq⟩
          · exact ⟨⟨c, hc⟩, rfl⟩
        have hcard_le := Nat.card_le_card_of_surjective q' hq'_surj
        have hopt : Nat.card {c : orbitRel.Quotient H G.Dart // c ≠ Quotient.mk'' hy.choose} + 1 =
            Nat.card (orbitRel.Quotient H G.Dart) := by
          rw [← Finite.card_option]; exact Nat.card_congr (Equiv.optionSubtypeNe _)
        omega
      · have hkxky : kx + ky = 1 := by
          rcases hnone with hx | hy
          · have hny : ¬ ∃ d : G.Dart, d.fst = y := fun hy ↦ hboth ⟨hx, hy⟩
            simp [kx, ky, hx, hny]
          · have hnx : ¬ ∃ d : G.Dart, d.fst = x := fun hx ↦ hboth ⟨hx, hy⟩
            simp [kx, ky, hnx, hy]
        have hle_q := Nat.card_le_card_of_surjective q hq_surj; omega
    · push Not at hnone
      have hkx : kx = 0 := ite_eq_right (not_exists.mpr hnone.1)
      have hky : ky = 0 := ite_eq_right (not_exists.mpr hnone.2)
      let q₀ : orbitRel.Quotient H G.Dart ⊕ Unit → orbitRel.Quotient H' (G.Dart ⊕ Bool) :=
        Sum.elim q (fun _ ↦ Quotient.mk'' (Sum.inr false))
      have hq₀_surj : Function.Surjective q₀ := fun c ↦ by
        obtain ⟨z, rfl⟩ := Quotient.exists_rep c
        rcases z with d | (_ | _)
        · exact ⟨.inl (Quotient.mk'' d), rfl⟩
        · exact ⟨.inr (), rfl⟩
        · exact ⟨.inr (), Quotient.sound ⟨⟨α', hα'_mem⟩, rfl⟩⟩
      have hle := Nat.card_le_card_of_surjective q₀ hq₀_surj
      have hunit : Nat.card Unit = 1 := Nat.card_unique
      rw [Nat.card_sum, hunit] at hle; omega
  have hE' : orbitCount α' = orbitCount α + 1 := by
    rw [show α' = Perm.sumCongr α (Equiv.swap false true) from rfl, orbitCount_sumCongr, hswap_bool]
  dsimp only [H, H', α] at hC_le hE' hF' htwo'
  rw [hE'] at htwo'; rw [hgen] at htwo
  have hrg_le : rotationGenus G' (e.permCongr ρ') ≤ G.graphGenus := by omega
  exact (graphGenus_le_rotationGenus hrot').trans hrg_le

private lemma graphGenus_sup_fromEdgeSet_le {W : Type u} [Finite W] (H : SimpleGraph W)
    (S : Finset (Sym2 W)) :
    (H ⊔ SimpleGraph.fromEdgeSet (S : Set (Sym2 W))).graphGenus ≤ H.graphGenus + S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert e s he ih =>
    induction e using Sym2.ind with | _ a b =>
    have hsplit : H ⊔ fromEdgeSet ((insert s(a, b) s : Finset (Sym2 W)) : Set (Sym2 W)) =
        (H ⊔ fromEdgeSet (s : Set (Sym2 W))) ⊔ edge a b := by
      ext u v
      simp only [Finset.coe_insert, sup_adj, fromEdgeSet_adj, Set.mem_insert_iff,
        Finset.mem_coe, edge_adj, Sym2.eq_iff]; tauto
    rw [hsplit, Finset.card_insert_of_notMem he]
    exact (graphGenus_sup_edge_le _ a b).trans (by omega)

/-- **Multi-bridge upper bound**: adding a nonempty finite set `E` of cross-edges between `G₁`
and `G₂` to the disjoint sum `G₁ ⊕g G₂` produces a graph of genus at most
`G₁.graphGenus + G₂.graphGenus + E.card - 1`. -/
theorem graphGenus_sum_sup_bridges_le {V₁ : Type u} {V₂ : Type v} [Finite V₁] [Finite V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (E : Finset (Sym2 (V₁ ⊕ V₂))) (hE : E.Nonempty)
    (hcross : ∀ e ∈ E, ∃ x : V₁, ∃ y : V₂, e = s(Sum.inl x, Sum.inr y)) :
    ((G₁ ⊕g G₂) ⊔ SimpleGraph.fromEdgeSet (E : Set (Sym2 (V₁ ⊕ V₂)))).graphGenus ≤
      G₁.graphGenus + G₂.graphGenus + E.card - 1 := by
  classical
  obtain ⟨e₀, he₀⟩ := hE; obtain ⟨x₀, y₀, rfl⟩ := hcross e₀ he₀
  have hcard : (E.erase s(Sum.inl x₀, Sum.inr y₀)).card + 1 = E.card :=
    Finset.card_erase_add_one he₀
  have hsplit : (G₁ ⊕g G₂) ⊔ fromEdgeSet (E : Set (Sym2 (V₁ ⊕ V₂))) =
      ((G₁ ⊕g G₂) ⊔ edge (Sum.inl x₀) (Sum.inr y₀)) ⊔
        fromEdgeSet ((E.erase s(Sum.inl x₀, Sum.inr y₀) : Finset _) : Set _) := by
    ext a b
    simp only [sup_adj, fromEdgeSet_adj, Finset.mem_coe, Finset.mem_erase, edge_adj]
    refine ⟨?_, ?_⟩
    · rintro (h | ⟨hab, hne⟩)
      · exact Or.inl (Or.inl h)
      · by_cases heq : s(a, b) = s(Sum.inl x₀, Sum.inr y₀)
        · exact Or.inl (Or.inr ⟨Sym2.eq_iff.mp heq, hne⟩)
        · exact Or.inr ⟨⟨heq, hab⟩, hne⟩
    · rintro ((h | ⟨hab, hne⟩) | ⟨⟨_, hab⟩, hne⟩)
      · exact Or.inl h
      · exact Or.inr ⟨(Sym2.eq_iff.mpr hab) ▸ he₀, hne⟩
      · exact Or.inr ⟨hab, hne⟩
  rw [hsplit]
  have hbridge : ((G₁ ⊕g G₂) ⊔ edge (Sum.inl x₀) (Sum.inr y₀)).graphGenus =
      G₁.graphGenus + G₂.graphGenus := by
    rw [graphGenus_sup_edge_eq_of_not_reachable Sum.inl_ne_inr (not_reachable_sum_inl_inr x₀ y₀),
      graphGenus_sum]
  have hbound := graphGenus_sup_fromEdgeSet_le ((G₁ ⊕g G₂) ⊔ edge (Sum.inl x₀) (Sum.inr y₀))
    (E.erase s(Sum.inl x₀, Sum.inr y₀))
  rw [hbridge] at hbound; omega

end FirstBridgeGluing

/-! ### 2. Quadrilateral Embeddings from Degree-4 Rotation Faces -/

section QuadFromDegreeFour

private lemma pow_four_eq_self_of_deg_four_bg {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ρ : Perm G.Dart} {d : G.Dart}
    (hdeg : rotationFaceDegree G ρ (rotationFaceOf G ρ d) = 4) :
    (rotationFacePerm G ρ ^ 4) d = d := by
  have h1 := faceCycleEquiv_add_one G ρ d (Fin.cast hdeg.symm 3)
  have hadd : Fin.cast hdeg.symm (3 : Fin 4) + 1 = Fin.cast hdeg.symm 0 := by
    ext; simp [Fin.val_add, hdeg]
  rw [hadd] at h1; simpa [pow_succ', Perm.mul_apply] using h1.symm

private lemma faceStep_fwd_bg {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ρ : Perm G.Dart} {d : G.Dart}
    (hdeg : rotationFaceDegree G ρ (rotationFaceOf G ρ d) = 4) (k : Fin 4) :
    rotationFacePerm G ρ ((rotationFacePerm G ρ ^ k.val) d) =
      (rotationFacePerm G ρ ^ (k + 1).val) d := by
  have h4 := pow_four_eq_self_of_deg_four_bg hdeg
  fin_cases k
  · simp
  · simp [pow_succ', Perm.mul_apply]
  · simp [pow_succ', Perm.mul_apply]
  · change rotationFacePerm G ρ ((rotationFacePerm G ρ ^ 3) d) = (rotationFacePerm G ρ ^ 0) d
    rw [← Perm.mul_apply, ← pow_succ', pow_zero, Perm.one_apply, h4]

private lemma facePow_inj_of_deg_four_bg {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ρ : Perm G.Dart} {d : G.Dart}
    (hdeg : rotationFaceDegree G ρ (rotationFaceOf G ρ d) = 4) :
    Function.Injective (fun k : Fin 4 ↦ (rotationFacePerm G ρ ^ k.val) d) := fun k₁ k₂ h ↦ by
  have heq : (faceCycleEquiv G ρ d (Fin.cast hdeg.symm k₁)).val =
      (faceCycleEquiv G ρ d (Fin.cast hdeg.symm k₂)).val := by
    simpa [faceCycleEquiv_apply] using h
  exact Fin.ext
    (by simpa using congrArg Fin.val ((faceCycleEquiv G ρ d).injective (Subtype.ext heq)))

private lemma mem_facePow_iff_rotationFaceOf_bg {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ρ : Perm G.Dart} {d x : G.Dart}
    (hdeg : rotationFaceDegree G ρ (rotationFaceOf G ρ d) = 4) :
    rotationFaceOf G ρ x = rotationFaceOf G ρ d ↔
      ∃ k : Fin 4, (rotationFacePerm G ρ ^ k.val) d = x := by
  refine ⟨fun hx ↦ ⟨Fin.cast hdeg ((faceCycleEquiv G ρ d).symm ⟨x, hx⟩), ?_⟩,
    fun ⟨k, hk⟩ ↦ hk ▸ (faceCycleEquiv G ρ d (Fin.cast hdeg.symm k)).property⟩
  have hv := congrArg Subtype.val ((faceCycleEquiv G ρ d).apply_symm_apply ⟨x, hx⟩)
  rw [faceCycleEquiv_apply] at hv; exact hv

/-- Any finite connected simple graph of minimum degree at least `2` admitting a rotation system
whose every face has degree `4` admits a strong orientable quadrilateral surface embedding. -/
theorem admitsQuadrilateralEmbedding_of_forall_faceDegree_eq_four
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hmin : ∀ v : V, 2 ≤ G.degree v)
    {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ)
    (hdeg4 : ∀ f : RotationFace G ρ, rotationFaceDegree G ρ f = 4) :
    G.AdmitsQuadrilateralEmbedding := by
  classical
  let baseDart : RotationFace G ρ → G.Dart := fun f ↦ (rotationFaceOf_surjective G ρ f).choose
  have hbase : ∀ f, rotationFaceOf G ρ (baseDart f) = f :=
    fun f ↦ (rotationFaceOf_surjective G ρ f).choose_spec
  have hbase_deg : ∀ f, rotationFaceDegree G ρ (rotationFaceOf G ρ (baseDart f)) = 4 :=
    fun f ↦ by rw [hbase]; exact hdeg4 f
  have hfinRot4 : ∀ x : Fin 4, finRotate 4 x = x + 1 := by decide
  let C : PolygonalComplex.{u, u, u} :=
    { graph := G.toSerreGraph
      Face := RotationFace G ρ
      sides := fun _ ↦ 4
      sides_pos := fun _ ↦ by decide
      side := fun f i ↦ (rotationFacePerm G ρ ^ i.val) (baseDart f)
      tgt_side := fun f i ↦ by
        change ((rotationFacePerm G ρ ^ i.val) (baseDart f)).snd =
          ((rotationFacePerm G ρ ^ (finRotate 4 i).val) (baseDart f)).fst
        rw [hfinRot4 i, ← faceStep_fwd_bg (hbase_deg f) i, rotationFacePerm_fst hρ] }
  have hout_bij : Function.Bijective C.outgoing := by
    refine ⟨?_, fun d ↦ ?_⟩
    · rintro ⟨f₁, i₁⟩ ⟨f₂, i₂⟩ heq; rw [C.outgoing_def, C.outgoing_def] at heq
      have hf : f₁ = f₂ := by
        have hq : rotationFaceOf G ρ ((rotationFacePerm G ρ ^ i₁.val) (baseDart f₁)) =
            rotationFaceOf G ρ ((rotationFacePerm G ρ ^ i₂.val) (baseDart f₂)) :=
          congrArg (rotationFaceOf G ρ) heq
        have hf1 := (mem_facePow_iff_rotationFaceOf_bg (hbase_deg f₁)).mpr ⟨i₁, rfl⟩
        have hf2 := (mem_facePow_iff_rotationFaceOf_bg (hbase_deg f₂)).mpr ⟨i₂, rfl⟩
        rwa [hf1, hf2, hbase, hbase] at hq
      subst hf
      have heq' : (rotationFacePerm G ρ ^ i₁.val) (baseDart f₁) =
          (rotationFacePerm G ρ ^ i₂.val) (baseDart f₁) := heq
      exact congrArg (Sigma.mk f₁) (facePow_inj_of_deg_four_bg (hbase_deg f₁) heq')
    · let f := rotationFaceOf G ρ d
      obtain ⟨i, hi⟩ := (mem_facePow_iff_rotationFaceOf_bg (hbase_deg f)).mp (hbase f).symm
      exact ⟨⟨f, i⟩, (C.outgoing_def _).trans hi⟩
  have hsc : ∀ d : G.Dart, C.sideCount d = 1 := fun d ↦ by
    rw [C.sideCount_def d]; obtain ⟨c, hc⟩ := hout_bij.2 d
    have _ : Unique {x : C.Corner // C.outgoing x = d} :=
      ⟨⟨⟨c, hc⟩⟩, fun ⟨x, hx⟩ ↦ Subtype.ext (hout_bij.1 (hx.trans hc.symm))⟩
    exact Nat.card_unique
  have hsc_pow : ∀ (m : ℕ) (x : G.Dart), ρ.SameCycle ((ρ ^ m) x) x := fun m x ↦
    ⟨-(m : ℤ), by
      rw [← Perm.mul_apply, ← zpow_natCast, ← zpow_add, neg_add_cancel, zpow_zero, Perm.one_apply]⟩
  have hlink : ∀ v : V, C.HasSurfaceLink v := fun v ↦ by
    have _ : Finite C.Corner := inferInstance; rw [C.hasSurfaceLink_iff v]
    refine ⟨inferInstanceAs (Finite ({c : C.Corner // C.cornerVertex c = v} × Bool)),
      ?_, .inl fun e _ ↦ ?_⟩
    · have hstep : ∀ a : (C.vertexLink v).V,
          Nonempty ((C.vertexLink v).Path a ⟨ρ a.val, (hρ.fst_apply a.val).trans a.property⟩) :=
              fun a ↦ by
        obtain ⟨c, hc⟩ := hout_bij.2 a.val
        have hcv : C.cornerVertex c = v :=
          (C.src_outgoing c).symm.trans ((congrArg (fun x : G.Dart ↦ x.fst) hc).trans a.property)
        have hrot_eq : C.graph.rev (C.incoming c) = ρ a.val := by
          have hstepC : C.outgoing c = rotationFacePerm G ρ (C.incoming c) := by
            rw [C.outgoing_def c, C.incoming_def c]
            let j : Fin 4 := (finRotate 4).symm c.2
            have hc2 : c.2 = j + 1 := ((finRotate 4).apply_symm_apply c.2).symm.trans (hfinRot4 j)
            change (rotationFacePerm G ρ ^ c.2.val) (baseDart c.1) =
              rotationFacePerm G ρ ((rotationFacePerm G ρ ^ j.val) (baseDart c.1))
            rw [hc2, faceStep_fwd_bg (hbase_deg c.1) j]
          rw [hc] at hstepC
          let d_in : G.Dart := C.incoming c
          have hstepC' : (a.val : G.Dart) = rotationFacePerm G ρ d_in := hstepC
          rw [rotationFacePerm_apply] at hstepC'
          have hρ_apply := congrArg ρ hstepC'
          change ρ a.val = ρ (ρ.symm d_in.symm) at hρ_apply
          rw [Equiv.apply_symm_apply] at hρ_apply
          change d_in.symm = ρ a.val; exact hρ_apply.symm
        exact C.nonempty_vertexLink_path ⟨c, hcv⟩ hc.symm hrot_eq.symm
      have hcomp : ∀ {x y z : (C.vertexLink v).V},
          y = z → Nonempty ((C.vertexLink v).Path x y) → Nonempty ((C.vertexLink v).Path x z) := by
        rintro x y _ rfl h; exact h
      have hpow : ∀ (n : ℕ) (a : (C.vertexLink v).V),
          Nonempty ((C.vertexLink v).Path a
            ⟨(ρ ^ n) a.val, ((hρ _ _).mp (hsc_pow n a.val)).trans a.property⟩) := fun n ↦ by
        induction n with
        | zero => intro a; exact ⟨.nil⟩
        | succ k ih =>
          intro a
          let v1 : (C.vertexLink v).V :=
            ⟨(ρ ^ k) a.val, ((hρ _ _).mp (hsc_pow k a.val)).trans a.property⟩
          let v2 : (C.vertexLink v).V := ⟨ρ v1.val, (hρ.fst_apply v1.val).trans v1.property⟩
          let v3 : (C.vertexLink v).V :=
            ⟨(ρ ^ (k + 1)) a.val, ((hρ _ _).mp (hsc_pow (k + 1) a.val)).trans a.property⟩
          have hv23 : v2 = v3 := Subtype.ext (by
            let da : G.Dart := a.val
            change ρ ((ρ ^ k) da) = (ρ ^ (k + 1)) da
            rw [pow_succ', Perm.mul_apply])
          obtain ⟨p₁⟩ := ih a; obtain ⟨p₂⟩ := hstep v1; exact hcomp hv23 ⟨p₁.comp p₂⟩
      have hdeg_pos : 0 < (G.neighborFinset v).card := by
        rw [card_neighborFinset_eq_degree]; have := hmin v; omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hdeg_pos
      let a₀ : (C.vertexLink v).V := ⟨⟨(v, w), (mem_neighborFinset G v w).mp hw⟩, rfl⟩
      refine (C.vertexLink v).connected_iff.mpr
        ⟨⟨a₀⟩, (C.vertexLink v).preconnected_of_forall_nonempty_path a₀ fun b ↦ ?_⟩
      obtain ⟨n, -, -, hn⟩ :=
          Equiv.Perm.SameCycle.exists_pow_eq ρ ((hρ a₀.val b.val).mpr b.property.symm)
      exact hcomp (Subtype.ext hn) (hpow n a₀)
    · rw [C.linkDegree_eq_sideCount_rev_add_sideCount e]
      exact congrArg₂ (· + ·) (hsc (C.graph.rev e)) (hsc e)
  let Φ₀ : G.SurfaceEmbedding.{u, u} :=
    { Face := C.Face, finite_face := inferInstance, sides := C.sides, sides_pos := C.sides_pos,
      side := C.side, tgt_side := C.tgt_side,
      connected := toSerreGraph_connected_of_connected hconn, hasSurfaceLink := hlink,
      isClosed := TauCeti.SurfaceModel.isClosed_iff_forall_sideCount_eq_two.mpr fun d ↦ by
        change C.sideCount d.symm + C.sideCount d = 2; rw [hsc d.symm, hsc d] }
  have ho : Φ₀.IsOrientable := by
    rw [SurfaceEmbedding.isOrientable_iff, PolygonalComplex.isOrientable_iff]
    refine ⟨fun _ ↦ true, fun c₁ c₂ hne hgeom ↦ ?_⟩
    rw [Φ₀.toSurfaceModel.orientedSide_of_eq_true rfl,
      Φ₀.toSurfaceModel.orientedSide_of_eq_true rfl]
    rcases Φ₀.toSurfaceModel.graph.toGeomEdge_eq_toGeomEdge_iff.mp hgeom with heq | heq
    · exact (hne (hout_bij.1 heq).symm).elim
    · exact heq
  have hstr : Φ₀.IsStrong := by
    rw [SurfaceEmbedding.isStrong_iff]; intro f
    refine ⟨show 3 ≤ (4 : ℕ) by decide, fun i j hij ↦ ?_⟩
    obtain ⟨_, _, _, _, _, h01, h02, h03, h12, h13, h23, _⟩ := fourFace_spec hρ hmin (hbase_deg f)
    have hfv : ∀ k : Fin (Φ₀.sides f),
        Φ₀.faceVertex f k = ((rotationFacePerm G ρ ^ k.val) (baseDart f)).fst := fun _ ↦ rfl
    rw [hfv i, hfv j] at hij; rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
    change i < 4 at hi; change j < 4 at hj; dsimp only at hij; suffices i = j from Fin.ext this
    interval_cases i <;> interval_cases j <;>
      simp only [pow_zero, Perm.one_apply, show (2 : ℕ) = 1 + 1 from rfl,
        show (3 : ℕ) = 2 + 1 from rfl, pow_succ', Perm.mul_apply] at hij <;>
      first
      | rfl
      | exact (h01 hij).elim
      | exact (h02 hij).elim
      | exact (h03 hij).elim
      | exact (h01 hij.symm).elim
      | exact (h12 hij).elim
      | exact (h13 hij).elim
      | exact (h02 hij.symm).elim
      | exact (h12 hij.symm).elim
      | exact (h23 hij).elim
      | exact (h03 hij.symm).elim
      | exact (h13 hij.symm).elim
      | exact (h23 hij.symm).elim
  let Φ : G.SurfaceEmbedding.{u, 0} := Φ₀.reindexFace (Fintype.equivFin (RotationFace G ρ)).symm
  exact (admitsQuadrilateralEmbedding_iff G).mpr
    ⟨Φ, (Φ₀.reindexFace_isOrientable_iff _).mpr ho, (Φ₀.reindexFace_isStrong_iff _).mpr hstr,
      fun f ↦ (Φ₀.reindexFace_sides _ f).trans rfl⟩

end QuadFromDegreeFour

end SimpleGraph
