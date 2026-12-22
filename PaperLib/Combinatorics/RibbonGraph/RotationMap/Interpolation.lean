module

public import PaperLib.Combinatorics.RibbonGraph.RotationMap.MaxGenus
public import Mathlib.Combinatorics.SimpleGraph.Operations

import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Edge-Addition Genus Bound and Duke's Orientable Genus Interpolation Theorem

Building on `PaperLib.Combinatorics.RibbonGraph.RotationMap.MaxGenus`, this module establishes
the single-edge genus-increment bound and Duke's (1966) orientable genus interpolation theorem
for finite simple graphs:

1. **Edge-addition bound (`SimpleGraph.graphGenus_sup_edge_le`)**: adding a single edge `edge u v`
   to a finite simple graph `G` increases `graphGenus` by at most `1`.
2. **Orientable genus interpolation**: conjugating one graph rotation system into another by a
   product of same-vertex dart transpositions changes `rotationGenus` by at most `1` per
   transposition, so every integer `g` with `G.graphGenus ≤ g ≤ G.maxGraphGenus` is realized by an
   orientable graph rotation system (`exists_isGraphRotation_rotationGenus_eq_of_le_of_le`) and,
   when `Nontrivial V`, by an orientable closed 2-cell surface embedding `Φ : G.SurfaceEmbedding`
   (`exists_surfaceEmbedding_genus_eq_of_le_of_le`).

## Main declarations

* `SimpleGraph.graphGenus_sup_edge_le`,
  `SimpleGraph.exists_isGraphRotation_rotationGenus_eq_of_le_of_le`,
  `SimpleGraph.exists_surfaceEmbedding_genus_eq_of_le_of_le`.

## References

* Christian Millichap, Fabian Salinas, *Embedding Grid Graphs on Surfaces*, arXiv:2104.12270
  (2021) (source licensed under CC BY 4.0).
-/

public section

universe u

namespace SimpleGraph

open Equiv Equiv.Perm MulAction TauCeti

/-! ### 1. Edge-Addition Bound and Duke's (1966) Interpolation Theorem -/

section DukeInterpolation

private lemma orbitRel_closure_map' {X Y : Type*} {ρ₁ α₁ : Perm X} {ρ₂ α₂ : Perm Y} (f : X → Y)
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

private lemma card_orbitRelQuotient_permCongr' {X Y : Type*} (e : X ≃ Y) (ρ α : Perm X) :
    Nat.card (orbitRel.Quotient (Subgroup.closure {e.permCongr ρ, e.permCongr α}) Y) =
      Nat.card (orbitRel.Quotient (Subgroup.closure {ρ, α}) X) := by
  let G₁ := Subgroup.closure ({ρ, α} : Set (Perm X))
  let G₂ := Subgroup.closure ({e.permCongr ρ, e.permCongr α} : Set (Perm Y))
  have h1 := orbitRel_closure_map' (ρ₁ := ρ) (α₁ := α) (ρ₂ := e.permCongr ρ)
    (α₂ := e.permCongr α) e
    (fun _ ↦ ⟨⟨e.permCongr ρ, Subgroup.subset_closure (Set.mem_insert _ _)⟩, by simp⟩)
    (fun _ ↦ ⟨⟨e.permCongr α, Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)⟩, by simp⟩)
  have h2 := orbitRel_closure_map' (ρ₁ := e.permCongr ρ) (α₁ := e.permCongr α)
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

private lemma sameCycle_mul_swap_self_of_fixed {α : Type*} [DecidableEq α]
    {τ : Perm α} {a p : α} (hp : τ p = p) :
    (∀ x y : α, τ.SameCycle x y → (τ * Equiv.swap a p).SameCycle x y) ∧
      (τ * Equiv.swap a p).SameCycle a p := by
  refine ⟨fun _ _ hxy ↦ hxy.of_forall_sameCycle_apply fun z ↦ ?_, ⟨1, by simp [hp]⟩⟩
  by_cases hzp : z = p
  · subst hzp; rw [hp]
  · by_cases hza : z = a
    · subst hza; exact ⟨2, by simp [sq, Perm.mul_apply, Equiv.swap_apply_right, hp]⟩
    · exact ⟨1, by simp [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hza hzp]⟩

private lemma sameCycle_of_step_eq {α β : Type*} {π : Perm α} (f : α → β)
    (hf : ∀ x, f (π x) = f x) {x y : α} (hsc : π.SameCycle x y) : f x = f y := by
  obtain ⟨k, rfl⟩ := hsc
  have hinv : ∀ z, f (π⁻¹ z) = f z := fun z ↦ by
    have := hf (π⁻¹ z); simpa using this.symm
  have hpow : ∀ m : ℤ, f ((π ^ m) x) = f x := fun m ↦
    Int.induction_on m rfl
      (fun _ ih ↦ by rw [add_comm _ (1 : ℤ), zpow_add, zpow_one, Perm.mul_apply, hf, ih])
      (fun _ ih ↦ by
        rw [sub_eq_add_neg, add_comm _ (-1 : ℤ), zpow_add, zpow_neg_one, Perm.mul_apply, hinv, ih])
  exact (hpow k).symm

private lemma card_orbitRelQuotient_le_of_sumInl_map {X Y : Type*} [Finite X]
    {ρ₁ α₁ : Perm X} {ρ₂ α₂ : Perm (X ⊕ Y)}
    (hρ : ∀ x : X, orbitRel (Subgroup.closure {ρ₂, α₂}) (X ⊕ Y)
      (Sum.inl (ρ₁ x)) (Sum.inl x))
    (hα : ∀ x : X, orbitRel (Subgroup.closure {ρ₂, α₂}) (X ⊕ Y)
      (Sum.inl (α₁ x)) (Sum.inl x))
    (hcover : ∀ z : X ⊕ Y, ∃ x : X,
      orbitRel (Subgroup.closure {ρ₂, α₂}) (X ⊕ Y) (Sum.inl x) z) :
    Nat.card (orbitRel.Quotient (Subgroup.closure {ρ₂, α₂}) (X ⊕ Y)) ≤
      Nat.card (orbitRel.Quotient (Subgroup.closure {ρ₁, α₁}) X) := by
  let H₁ := Subgroup.closure ({ρ₁, α₁} : Set (Perm X))
  let H₂ := Subgroup.closure ({ρ₂, α₂} : Set (Perm (X ⊕ Y)))
  have hmap := orbitRel_closure_map' Sum.inl hρ hα
  let q : orbitRel.Quotient H₁ X → orbitRel.Quotient H₂ (X ⊕ Y) :=
    Quotient.lift (fun x ↦ Quotient.mk'' (Sum.inl x))
      fun _ _ ⟨⟨g, hg⟩, h⟩ ↦ Quotient.sound (h ▸ hmap g hg _)
  have hq_surj : Function.Surjective q := fun c ↦ by
    obtain ⟨z, rfl⟩ := Quotient.exists_rep c
    obtain ⟨x, hx⟩ := hcover z
    exact ⟨Quotient.mk'' x, Quotient.sound hx⟩
  have _ : Finite (orbitRel.Quotient H₁ X) := Finite.of_surjective _ Quotient.mk''_surjective
  exact Nat.card_le_card_of_surjective q hq_surj

private lemma card_orbitRelQuotient_sumCongr' {X Y : Type*} [Finite X] [Finite Y]
    (ρ₁ α₁ : Perm X) (ρ₂ α₂ : Perm Y) :
    Nat.card (orbitRel.Quotient
      (Subgroup.closure {Perm.sumCongr ρ₁ ρ₂, Perm.sumCongr α₁ α₂}) (X ⊕ Y)) =
      Nat.card (orbitRel.Quotient (Subgroup.closure {ρ₁, α₁}) X) +
        Nat.card (orbitRel.Quotient (Subgroup.closure {ρ₂, α₂}) Y) := by
  let H₁ := Subgroup.closure ({ρ₁, α₁} : Set (Perm X))
  let H₂ := Subgroup.closure ({ρ₂, α₂} : Set (Perm Y))
  let G₀ := Subgroup.closure ({Perm.sumCongr ρ₁ ρ₂, Perm.sumCongr α₁ α₂} : Set (Perm (X ⊕ Y)))
  have hdecomp : ∀ g ∈ G₀, ∃ g₁ ∈ H₁, ∃ g₂ ∈ H₂, g = Perm.sumCongr g₁ g₂ := fun g hg ↦ by
    refine Subgroup.closure_induction ?_
      ⟨1, H₁.one_mem, 1, H₂.one_mem, Equiv.ext fun x ↦ by cases x <;> rfl⟩
      (fun _ _ _ _ ⟨a₁, ha₁, a₂, ha₂, h1⟩ ⟨b₁, hb₁, b₂, hb₂, h2⟩ ↦
        ⟨a₁ * b₁, H₁.mul_mem ha₁ hb₁, a₂ * b₂, H₂.mul_mem ha₂ hb₂,
          h1 ▸ h2 ▸ Equiv.ext fun x ↦ by cases x <;> rfl⟩)
      (fun _ _ ⟨a₁, ha₁, a₂, ha₂, h1⟩ ↦
        ⟨a₁⁻¹, H₁.inv_mem ha₁, a₂⁻¹, H₂.inv_mem ha₂,
          h1 ▸ Equiv.ext fun x ↦ by cases x <;> rfl⟩) hg
    rintro x (hx | hx)
    · exact ⟨ρ₁, Subgroup.subset_closure (Set.mem_insert _ _),
        ρ₂, Subgroup.subset_closure (Set.mem_insert _ _), hx⟩
    · exact ⟨α₁, Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl),
        α₂, Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl), Set.mem_singleton_iff.mp hx⟩
  have hliftL := orbitRel_closure_map' Sum.inl (ρ₁ := ρ₁) (α₁ := α₁)
    (ρ₂ := Perm.sumCongr ρ₁ ρ₂) (α₂ := Perm.sumCongr α₁ α₂)
    (fun _ ↦ ⟨⟨Perm.sumCongr ρ₁ ρ₂, Subgroup.subset_closure (Set.mem_insert _ _)⟩, rfl⟩)
    (fun _ ↦ ⟨⟨Perm.sumCongr α₁ α₂, Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)⟩, rfl⟩)
  have hliftR := orbitRel_closure_map' Sum.inr (ρ₁ := ρ₂) (α₁ := α₂)
    (ρ₂ := Perm.sumCongr ρ₁ ρ₂) (α₂ := Perm.sumCongr α₁ α₂)
    (fun _ ↦ ⟨⟨Perm.sumCongr ρ₁ ρ₂, Subgroup.subset_closure (Set.mem_insert _ _)⟩, rfl⟩)
    (fun _ ↦ ⟨⟨Perm.sumCongr α₁ α₂, Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)⟩, rfl⟩)
  let φ : orbitRel.Quotient H₁ X ⊕ orbitRel.Quotient H₂ Y → orbitRel.Quotient G₀ (X ⊕ Y) :=
    Sum.elim
      (Quotient.lift (fun x ↦ Quotient.mk'' (Sum.inl x))
        fun _ _ ⟨⟨g, hg⟩, h⟩ ↦ Quotient.sound (h ▸ hliftL g hg _))
      (Quotient.lift (fun x ↦ Quotient.mk'' (Sum.inr x))
        fun _ _ ⟨⟨g, hg⟩, h⟩ ↦ Quotient.sound (h ▸ hliftR g hg _))
  have hbij : Function.Bijective φ := ⟨?_, fun q ↦ by
    obtain ⟨x | x, rfl⟩ := Quotient.exists_rep q
    · exact ⟨Sum.inl (Quotient.mk'' x), rfl⟩
    · exact ⟨Sum.inr (Quotient.mk'' x), rfl⟩⟩
  · have _ : Finite (orbitRel.Quotient H₁ X) := Finite.of_surjective _ Quotient.mk''_surjective
    have _ : Finite (orbitRel.Quotient H₂ Y) := Finite.of_surjective _ Quotient.mk''_surjective
    rw [← Nat.card_sum]; exact (Nat.card_congr (Equiv.ofBijective φ hbij)).symm
  · rintro (q₁ | q₁) (q₂ | q₂) h
    · induction q₁ using Quotient.inductionOn with | _ a =>
      induction q₂ using Quotient.inductionOn with | _ b =>
      obtain ⟨⟨g, hg⟩, hgy⟩ := Quotient.exact h
      obtain ⟨g₁, hg₁, _, _, rfl⟩ := hdecomp g hg
      exact congrArg Sum.inl (Quotient.sound ⟨⟨g₁, hg₁⟩, Sum.inl.inj hgy⟩)
    · induction q₁ using Quotient.inductionOn with | _ a =>
      induction q₂ using Quotient.inductionOn with | _ b =>
      obtain ⟨⟨g, hg⟩, hgy⟩ := Quotient.exact h
      obtain ⟨_, _, _, _, rfl⟩ := hdecomp g hg
      exact (Sum.inr_ne_inl hgy).elim
    · induction q₁ using Quotient.inductionOn with | _ a =>
      induction q₂ using Quotient.inductionOn with | _ b =>
      obtain ⟨⟨g, hg⟩, hgy⟩ := Quotient.exact h
      obtain ⟨_, _, _, _, rfl⟩ := hdecomp g hg
      exact (Sum.inl_ne_inr hgy).elim
    · induction q₁ using Quotient.inductionOn with | _ a =>
      induction q₂ using Quotient.inductionOn with | _ b =>
      obtain ⟨⟨g, hg⟩, hgy⟩ := Quotient.exact h
      obtain ⟨_, _, g₂, hg₂, rfl⟩ := hdecomp g hg
      exact congrArg Sum.inr (Quotient.sound ⟨⟨g₂, hg₂⟩, Sum.inr.inj hgy⟩)

private noncomputable def attachDartSwap {α : Type*} [DecidableEq α]
    (σ : Perm (α ⊕ Bool)) (p : α → Prop) (b : Bool) : Perm (α ⊕ Bool) := by
  classical
  exact if h : ∃ a : α, p a then σ * Equiv.swap (Sum.inl h.choose) (Sum.inr b) else σ

private lemma attachDartSwap_pos {α : Type*} [DecidableEq α]
    (σ : Perm (α ⊕ Bool)) {p : α → Prop} (b : Bool) (h : ∃ a : α, p a) :
    attachDartSwap σ p b = σ * Equiv.swap (Sum.inl h.choose) (Sum.inr b) := by
  classical
  exact dite_eq_left h

private lemma attachDartSwap_neg {α : Type*} [DecidableEq α]
    (σ : Perm (α ⊕ Bool)) {p : α → Prop} (b : Bool) (h : ¬ ∃ a : α, p a) :
    attachDartSwap σ p b = σ := by
  classical
  exact dite_eq_right h

private lemma attachDartSwap_fst {α γ : Type*} [DecidableEq α] {σ : Perm (α ⊕ Bool)}
    {p : α → Prop} {b : Bool} (fst : α ⊕ Bool → γ) (w : γ)
    (hσ : ∀ x, fst (σ x) = fst x) (hp : ∀ a, p a → fst (Sum.inl a) = w)
    (hb : fst (Sum.inr b) = w) (x : α ⊕ Bool) :
    fst (attachDartSwap σ p b x) = fst x := by
  by_cases h : ∃ a : α, p a
  · rw [attachDartSwap_pos σ b h, Perm.mul_apply, hσ]
    rcases eq_or_ne x (Sum.inl h.choose) with rfl | hx1
    · rw [Equiv.swap_apply_left, hb]; exact (hp _ h.choose_spec).symm
    · rcases eq_or_ne x (Sum.inr b) with rfl | hx2
      · rw [Equiv.swap_apply_right, hb]; exact hp _ h.choose_spec
      · rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2]
  · rw [attachDartSwap_neg σ b h]; exact hσ x

private lemma attachDartSwap_sameCycle {α : Type*} [DecidableEq α] {σ : Perm (α ⊕ Bool)}
    {p : α → Prop} {b : Bool} (hfix : σ (Sum.inr b) = Sum.inr b) :
    ∀ x y, σ.SameCycle x y → (attachDartSwap σ p b).SameCycle x y := by
  by_cases h : ∃ a : α, p a
  · rw [attachDartSwap_pos σ b h]
    exact (sameCycle_mul_swap_self_of_fixed hfix).1
  · rw [attachDartSwap_neg σ b h]; exact fun _ _ hxy ↦ hxy

private lemma attachDartSwap_sameCycle_choose {α : Type*} [DecidableEq α] {σ : Perm (α ⊕ Bool)}
    {p : α → Prop} {b : Bool} (hfix : σ (Sum.inr b) = Sum.inr b)
    (h : ∃ a : α, p a) :
    (attachDartSwap σ p b).SameCycle (Sum.inl h.choose) (Sum.inr b) := by
  rw [attachDartSwap_pos σ b h]
  exact (sameCycle_mul_swap_self_of_fixed hfix).2

private lemma attachDartSwap_orbitCount {α : Type*} [DecidableEq α] [Finite α]
    {σ : Perm (α ⊕ Bool)} {p : α → Prop} [Decidable (∃ a : α, p a)] {b : Bool}
    (hfix : σ (Sum.inr b) = Sum.inr b) :
    orbitCount (attachDartSwap σ p b) + (if ∃ a : α, p a then 1 else 0) = orbitCount σ := by
  by_cases h : ∃ a : α, p a
  · rw [attachDartSwap_pos σ b h, ite_eq_left h]
    exact orbitCount_mul_swap_add_one hfix Sum.inl_ne_inr
  · rw [attachDartSwap_neg σ b h, ite_eq_right h, add_zero]

private lemma attachDartSwap_mul_orbitCount {α : Type*} [DecidableEq α] [Finite α]
    (τ σ : Perm (α ⊕ Bool)) (p : α → Prop) [Decidable (∃ a : α, p a)] (b : Bool) :
    orbitCount (τ * σ) ≤
      orbitCount (τ * attachDartSwap σ p b) + (if ∃ a : α, p a then 1 else 0) := by
  by_cases h : ∃ a : α, p a
  · rw [attachDartSwap_pos σ b h, ite_eq_left h, ← mul_assoc]
    exact (τ * σ).orbitCount_le_orbitCount_mul_swap_add_one _ _
  · rw [attachDartSwap_neg σ b h, ite_eq_right h, add_zero]

/-- **Edge-addition genus bound**: adding a single edge `edge u v` increases the orientable
combinatorial genus of a finite simple graph by at most `1`. -/
theorem graphGenus_sup_edge_le {V : Type u} [Finite V] (G : SimpleGraph V) (u v : V) :
    (G ⊔ edge u v).graphGenus ≤ G.graphGenus + 1 := by
  by_cases huv : u = v ∨ G.Adj u v
  · rcases huv with rfl | hadj
    · rw [edge_self_eq_bot, sup_bot_eq]; omega
    · rw [G.sup_edge_of_adj hadj]; omega
  push Not at huv
  obtain ⟨hne, hnadj⟩ := huv
  let G' := G ⊔ edge u v
  have hG'_adj : ∀ a b : V, G'.Adj a b ↔ G.Adj a b ∨ (a = u ∧ b = v ∨ a = v ∧ b = u) :=
    fun a b ↦ by
      simp only [G', sup_adj, edge_adj]
      refine or_congr_right ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hne; exact hne.symm]
  classical
  let e : G.Dart ⊕ Bool ≃ G'.Dart :=
    { toFun := Sum.elim (fun d ↦ ⟨(d.fst, d.snd), Or.inl d.adj⟩)
        (fun b ↦ if b then ⟨(v, u), (hG'_adj v u).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
          else ⟨(u, v), (hG'_adj u v).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩)
      invFun := fun d ↦
        if h1 : d.fst = u ∧ d.snd = v then Sum.inr false
        else if h2 : d.fst = v ∧ d.snd = u then Sum.inr true
        else Sum.inl ⟨(d.fst, d.snd), by
          rcases (hG'_adj d.fst d.snd).mp d.adj with hg | (⟨h1a, h1b⟩ | ⟨h2a, h2b⟩)
          · exact hg
          · exact (h1 ⟨h1a, h1b⟩).elim
          · exact (h2 ⟨h2a, h2b⟩).elim⟩
      left_inv := fun x ↦ by
        rcases x with d | (_ | _)
        · have h1 : ¬ (d.fst = u ∧ d.snd = v) := fun ⟨hf, hs⟩ ↦
            hnadj (by rw [← hf, ← hs]; exact d.adj)
          have h2 : ¬ (d.fst = v ∧ d.snd = u) := fun ⟨hf, hs⟩ ↦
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
    refine Equiv.ext fun x ↦ ?_
    obtain ⟨z, rfl⟩ := e.surjective x
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, dartSymmPerm_apply]
    rcases z with d | (_ | _) <;> exact Dart.ext _ _ rfl
  let σ₀ : Perm (G.Dart ⊕ Bool) := Perm.sumCongr ρ 1
  let σ₁ : Perm (G.Dart ⊕ Bool) := attachDartSwap σ₀ (fun d ↦ d.fst = u) false
  let ρ' : Perm (G.Dart ⊕ Bool) := attachDartSwap σ₁ (fun d ↦ d.fst = v) true
  have hσ₀_fix_false : σ₀ (Sum.inr false) = Sum.inr false := rfl
  have hσ₁_fix_true : σ₁ (Sum.inr true) = Sum.inr true := by
    by_cases hu : ∃ d : G.Dart, d.fst = u
    · rw [show σ₁ = attachDartSwap σ₀ (fun d ↦ d.fst = u) false from rfl,
        attachDartSwap_pos σ₀ false hu, Perm.mul_apply,
        Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (by simp)]
      rfl
    · rw [show σ₁ = attachDartSwap σ₀ (fun d ↦ d.fst = u) false from rfl,
        attachDartSwap_neg σ₀ false hu]
      rfl
  have hfst_σ₀ : ∀ x, (e (σ₀ x)).fst = (e x).fst := fun x ↦ by
    rcases x with d | (_ | _) <;> [exact hρ.fst_apply d; rfl; rfl]
  have hfst_σ₁ : ∀ x, (e (σ₁ x)).fst = (e x).fst :=
    attachDartSwap_fst (fun x ↦ (e x).fst) u hfst_σ₀ (fun _ h ↦ h) rfl
  have hfst_ρ' : ∀ x, (e (ρ' x)).fst = (e x).fst :=
    attachDartSwap_fst (fun x ↦ (e x).fst) v hfst_σ₁ (fun _ h ↦ h) rfl
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have _ : Finite (G.Dart ⊕ Bool) := inferInstance
  have _ : Finite G'.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have hσ₀_same := attachDartSwap_sameCycle (p := fun d : G.Dart ↦ d.fst = u) hσ₀_fix_false
  have hσ₁_same := attachDartSwap_sameCycle (p := fun d : G.Dart ↦ d.fst = v) hσ₁_fix_true
  have hrot' : IsGraphRotation G' (e.permCongr ρ') := fun d₁ d₂ ↦ by
    obtain ⟨x₁, rfl⟩ := e.surjective d₁
    obtain ⟨x₂, rfl⟩ := e.surjective d₂
    rw [Equiv.Perm.sameCycle_permCongr_iff, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    refine ⟨fun hsc ↦ sameCycle_of_step_eq (fun z ↦ (e z).fst) hfst_ρ' hsc, fun hfst ↦ ?_⟩
    have hσ₀_inl : ∀ a b : G.Dart, a.fst = b.fst → σ₀.SameCycle (Sum.inl a) (Sum.inl b) :=
      fun a b hab ↦ by
        obtain ⟨k, hk⟩ := (hρ a b).mpr hab
        exact ⟨k, by change (Perm.sumCongr ρ 1 ^ k) (Sum.inl a) = _; rw [sumCongr_zpow]; simp [hk]⟩
    dsimp only [e] at hfst
    cases x₁ with
    | inl a₁ =>
      cases x₂ with
      | inl a₂ => exact hσ₁_same _ _ (hσ₀_same _ _ (hσ₀_inl a₁ a₂ hfst))
      | inr b₂ =>
        cases b₂ with
        | false =>
          have hu : ∃ d : G.Dart, d.fst = u := ⟨a₁, hfst⟩
          exact hσ₁_same _ _ ((hσ₀_same _ _ (hσ₀_inl a₁ hu.choose
            (hfst.trans hu.choose_spec.symm))).trans
              (attachDartSwap_sameCycle_choose hσ₀_fix_false hu))
        | true =>
          have hv : ∃ d : G.Dart, d.fst = v := ⟨a₁, hfst⟩
          exact (hσ₁_same _ _ (hσ₀_same _ _ (hσ₀_inl a₁ hv.choose
            (hfst.trans hv.choose_spec.symm)))).trans
              (attachDartSwap_sameCycle_choose hσ₁_fix_true hv)
    | inr b₁ =>
      cases b₁ with
      | false =>
        cases x₂ with
        | inl a₂ =>
          have hu : ∃ d : G.Dart, d.fst = u := ⟨a₂, hfst.symm⟩
          exact hσ₁_same _ _ ((attachDartSwap_sameCycle_choose hσ₀_fix_false hu).symm.trans
            (hσ₀_same _ _ (hσ₀_inl hu.choose a₂ (hu.choose_spec.trans hfst))))
        | inr b₂ =>
          cases b₂ with
          | false => rfl
          | true => exact (hne hfst).elim
      | true =>
        cases x₂ with
        | inl a₂ =>
          have hv : ∃ d : G.Dart, d.fst = v := ⟨a₂, hfst.symm⟩
          exact (attachDartSwap_sameCycle_choose hσ₁_fix_true hv).symm.trans
            (hσ₁_same _ _ (hσ₀_same _ _ (hσ₀_inl hv.choose a₂ (hv.choose_spec.trans hfst))))
        | inr b₂ =>
          cases b₂ with
          | false => exact (hne.symm hfst).elim
          | true => rfl
  let _ : Fintype G.Dart := Fintype.ofFinite G.Dart
  let _ : Fintype (G.Dart ⊕ Bool) := Fintype.ofFinite (G.Dart ⊕ Bool)
  let _ : Fintype G'.Dart := Fintype.ofFinite G'.Dart
  have hstep_u : ∀ (hu : ∃ d : G.Dart, d.fst = u), ρ' (Sum.inl hu.choose) = Sum.inr false := by
    intro hu
    have h1 : σ₁ (Sum.inl hu.choose) = Sum.inr false := by
      rw [show σ₁ = attachDartSwap σ₀ (fun d ↦ d.fst = u) false from rfl,
        attachDartSwap_pos σ₀ false hu, Perm.mul_apply, Equiv.swap_apply_left]
      rfl
    by_cases hv : ∃ d' : G.Dart, d'.fst = v
    · have hne_uv : hu.choose ≠ hv.choose := fun h ↦
        hne (hu.choose_spec.symm.trans ((congrArg (fun d ↦ d.fst) h).trans hv.choose_spec))
      rw [show ρ' = attachDartSwap σ₁ (fun d ↦ d.fst = v) true from rfl,
        attachDartSwap_pos σ₁ true hv, Perm.mul_apply,
        Equiv.swap_apply_of_ne_of_ne (fun h ↦ hne_uv (Sum.inl.inj h)) Sum.inl_ne_inr]
      exact h1
    · rw [show ρ' = attachDartSwap σ₁ (fun d ↦ d.fst = v) true from rfl,
        attachDartSwap_neg σ₁ true hv]
      exact h1
  have hstep_v : ∀ (hv : ∃ d : G.Dart, d.fst = v), ρ' (Sum.inl hv.choose) = Sum.inr true := by
    intro hv
    rw [show ρ' = attachDartSwap σ₁ (fun d ↦ d.fst = v) true from rfl,
      attachDartSwap_pos σ₁ true hv, Perm.mul_apply, Equiv.swap_apply_left]
    exact hσ₁_fix_true
  have hrg_le : rotationGenus G' (e.permCongr ρ') ≤ G.graphGenus + 1 := by
    let ku : ℕ := if ∃ d : G.Dart, d.fst = u then 1 else 0
    let kv : ℕ := if ∃ d : G.Dart, d.fst = v then 1 else 0
    have hku_le : ku ≤ 1 := by dsimp [ku]; split_ifs <;> omega
    have hkv_le : kv ≤ 1 := by dsimp [kv]; split_ifs <;> omega
    have hV0 : orbitCount σ₀ = orbitCount ρ + 2 := by
      rw [show σ₀ = Perm.sumCongr ρ 1 from rfl, orbitCount_sumCongr, orbitCount_one,
        show Nat.card Bool = 2 from by rw [Nat.card_eq_fintype_card, Fintype.card_bool]]
    have hV1 : orbitCount σ₁ + ku = orbitCount σ₀ := attachDartSwap_orbitCount hσ₀_fix_false
    have hV2 : orbitCount ρ' + kv = orbitCount σ₁ := attachDartSwap_orbitCount hσ₁_fix_true
    have hV' : orbitCount ρ' + ku + kv = orbitCount ρ + 2 := by omega
    have hswap_bool : orbitCount (Equiv.swap false true) = 1 := by
      have := orbitCount_swap_add_one (by decide : (false : Bool) ≠ true)
      have hb : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card, Fintype.card_bool]
      omega
    have hα'_orb : orbitCount α' = orbitCount α + 1 := by
      rw [show α' = Perm.sumCongr α (Equiv.swap false true) from rfl, orbitCount_sumCongr,
        hswap_bool]
    have hF0 : orbitCount (α' * σ₀) = orbitCount (α * ρ) + 1 := by
      have hmul : α' * σ₀ = Perm.sumCongr (α * ρ) (Equiv.swap false true) :=
        Equiv.ext fun x ↦ by cases x <;> rfl
      rw [hmul, orbitCount_sumCongr, hswap_bool]
    have hF1 : orbitCount (α' * σ₀) ≤ orbitCount (α' * σ₁) + ku :=
      attachDartSwap_mul_orbitCount α' σ₀ (fun d ↦ d.fst = u) false
    have hF2 : orbitCount (α' * σ₁) ≤ orbitCount (α' * ρ') + kv :=
      attachDartSwap_mul_orbitCount α' σ₁ (fun d ↦ d.fst = v) true
    have hF' : orbitCount (α * ρ) + 1 ≤ orbitCount (α' * ρ') + ku + kv := by omega
    have htwo' : 2 * (rotationGenus G' (e.permCongr ρ') : ℤ) =
        2 * (Nat.card (orbitRel.Quotient (Subgroup.closure {ρ', α'}) (G.Dart ⊕ Bool)) : ℤ) -
          dartEulerChar ρ' α' := by
      have h := two_mul_rotationGenus G' (e.permCongr ρ')
      rw [← hα'_eq, dartEulerChar_permCongr e ρ' α', card_orbitRelQuotient_permCongr' e ρ' α'] at h
      exact h
    have htwo : 2 * (rotationGenus G ρ : ℤ) =
        2 * (Nat.card (orbitRel.Quotient (Subgroup.closure {ρ, α}) G.Dart) : ℤ) -
          dartEulerChar ρ α := two_mul_rotationGenus G ρ
    rw [dartEulerChar_eq_sum_sub_card_mul_right, ← orbitCount_mul_comm α' ρ'] at htwo'
    rw [dartEulerChar_eq_sum_sub_card_mul_right, ← orbitCount_mul_comm α ρ] at htwo
    have hcard_sum : (Fintype.card (G.Dart ⊕ Bool) : ℤ) = Fintype.card G.Dart + 2 := by
      have hbool : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card, Fintype.card_bool]
      rw [← Nat.card_eq_fintype_card (α := G.Dart ⊕ Bool), Nat.card_sum,
        Nat.card_eq_fintype_card, hbool]
      push_cast; rfl
    rw [hcard_sum] at htwo'
    have hC_step_α : ∀ d : G.Dart,
        orbitRel (Subgroup.closure {ρ', α'}) (G.Dart ⊕ Bool) (Sum.inl (α d)) (Sum.inl d) :=
      fun _ ↦ ⟨⟨α', Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)⟩, rfl⟩
    have hC_step_ρ : ∀ d : G.Dart,
        orbitRel (Subgroup.closure {ρ', α'}) (G.Dart ⊕ Bool) (Sum.inl (ρ d)) (Sum.inl d) := by
      let H' := Subgroup.closure ({ρ', α'} : Set (Perm (G.Dart ⊕ Bool)))
      have hρ'_mem : ρ' ∈ H' := Subgroup.subset_closure (Set.mem_insert _ _)
      intro d
      by_cases hdu : ∃ hu : ∃ d' : G.Dart, d'.fst = u, d = hu.choose
      · obtain ⟨hu, rfl⟩ := hdu
        have hstep2 : ρ' (Sum.inr false) = Sum.inl (ρ hu.choose) := by
          have h1 : σ₁ (Sum.inr false) = Sum.inl (ρ hu.choose) := by
            rw [show σ₁ = attachDartSwap σ₀ (fun d ↦ d.fst = u) false from rfl,
              attachDartSwap_pos σ₀ false hu, Perm.mul_apply, Equiv.swap_apply_right]
            rfl
          by_cases hv : ∃ d' : G.Dart, d'.fst = v
          · rw [show ρ' = attachDartSwap σ₁ (fun d ↦ d.fst = v) true from rfl,
              attachDartSwap_pos σ₁ true hv, Perm.mul_apply,
              Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr.symm
                (fun h ↦ Bool.noConfusion (Sum.inr.inj h))]
            exact h1
          · rw [show ρ' = attachDartSwap σ₁ (fun d ↦ d.fst = v) true from rfl,
              attachDartSwap_neg σ₁ true hv]
            exact h1
        exact ⟨⟨ρ' * ρ', H'.mul_mem hρ'_mem hρ'_mem⟩, by
          change ρ' (ρ' (Sum.inl hu.choose)) = Sum.inl (ρ hu.choose)
          rw [hstep_u hu, hstep2]⟩
      · by_cases hdv : ∃ hv : ∃ d' : G.Dart, d'.fst = v, d = hv.choose
        · obtain ⟨hv, rfl⟩ := hdv
          have h1 : σ₁ (Sum.inl hv.choose) = Sum.inl (ρ hv.choose) := by
            by_cases hu : ∃ d' : G.Dart, d'.fst = u
            · have hne_vu : hv.choose ≠ hu.choose := fun h ↦
                hne.symm (hv.choose_spec.symm.trans
                  ((congrArg (fun d ↦ d.fst) h).trans hu.choose_spec))
              rw [show σ₁ = attachDartSwap σ₀ (fun d ↦ d.fst = u) false from rfl,
                attachDartSwap_pos σ₀ false hu, Perm.mul_apply,
                Equiv.swap_apply_of_ne_of_ne (fun h ↦ hne_vu (Sum.inl.inj h)) Sum.inl_ne_inr]
              rfl
            · rw [show σ₁ = attachDartSwap σ₀ (fun d ↦ d.fst = u) false from rfl,
                attachDartSwap_neg σ₀ false hu]
              rfl
          have hstep2 : ρ' (Sum.inr true) = Sum.inl (ρ hv.choose) := by
            rw [show ρ' = attachDartSwap σ₁ (fun d ↦ d.fst = v) true from rfl,
              attachDartSwap_pos σ₁ true hv, Perm.mul_apply, Equiv.swap_apply_right, h1]
          exact ⟨⟨ρ' * ρ', H'.mul_mem hρ'_mem hρ'_mem⟩, by
            change ρ' (ρ' (Sum.inl hv.choose)) = Sum.inl (ρ hv.choose)
            rw [hstep_v hv, hstep2]⟩
        · have h1 : σ₁ (Sum.inl d) = Sum.inl (ρ d) := by
            by_cases hu : ∃ d' : G.Dart, d'.fst = u
            · rw [show σ₁ = attachDartSwap σ₀ (fun d ↦ d.fst = u) false from rfl,
                attachDartSwap_pos σ₀ false hu, Perm.mul_apply,
                Equiv.swap_apply_of_ne_of_ne (fun h ↦ hdu ⟨hu, Sum.inl.inj h⟩) Sum.inl_ne_inr]
              rfl
            · rw [show σ₁ = attachDartSwap σ₀ (fun d ↦ d.fst = u) false from rfl,
                attachDartSwap_neg σ₀ false hu]
              rfl
          have h2 : ρ' (Sum.inl d) = Sum.inl (ρ d) := by
            by_cases hv : ∃ d' : G.Dart, d'.fst = v
            · rw [show ρ' = attachDartSwap σ₁ (fun d ↦ d.fst = v) true from rfl,
                attachDartSwap_pos σ₁ true hv, Perm.mul_apply,
                Equiv.swap_apply_of_ne_of_ne (fun h ↦ hdv ⟨hv, Sum.inl.inj h⟩) Sum.inl_ne_inr]
              exact h1
            · rw [show ρ' = attachDartSwap σ₁ (fun d ↦ d.fst = v) true from rfl,
                attachDartSwap_neg σ₁ true hv]
              exact h1
          exact ⟨⟨ρ', hρ'_mem⟩, h2⟩
    by_cases hnone : (∃ d : G.Dart, d.fst = u) ∨ (∃ d : G.Dart, d.fst = v)
    · have hkuv : 1 ≤ ku + kv := by
        rcases hnone with hu | hv <;> [simp [ku, hu]; simp [kv, hv]]
      have hcover : ∀ z : G.Dart ⊕ Bool, ∃ x : G.Dart,
          orbitRel (Subgroup.closure {ρ', α'}) (G.Dart ⊕ Bool) (Sum.inl x) z := by
        let H' := Subgroup.closure ({ρ', α'} : Set (Perm (G.Dart ⊕ Bool)))
        have hρ'_mem : ρ' ∈ H' := Subgroup.subset_closure (Set.mem_insert _ _)
        have hα'_mem : α' ∈ H' := Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
        have hft : orbitRel H' (G.Dart ⊕ Bool) (Sum.inr true) (Sum.inr false) :=
          ⟨⟨α', hα'_mem⟩, rfl⟩
        have htf : orbitRel H' (G.Dart ⊕ Bool) (Sum.inr false) (Sum.inr true) :=
          ⟨⟨α', hα'_mem⟩, rfl⟩
        rintro (d | (_ | _))
        · exact ⟨d, 1, rfl⟩
        · rcases hnone with hu | hv
          · exact ⟨hu.choose, (orbitRel H' _).symm ⟨⟨ρ', hρ'_mem⟩, hstep_u hu⟩⟩
          · exact ⟨hv.choose,
              (orbitRel H' _).trans ((orbitRel H' _).symm ⟨⟨ρ', hρ'_mem⟩, hstep_v hv⟩) hft⟩
        · rcases hnone with hu | hv
          · exact ⟨hu.choose,
              (orbitRel H' _).trans ((orbitRel H' _).symm ⟨⟨ρ', hρ'_mem⟩, hstep_u hu⟩) htf⟩
          · exact ⟨hv.choose, (orbitRel H' _).symm ⟨⟨ρ', hρ'_mem⟩, hstep_v hv⟩⟩
      have hC_le := card_orbitRelQuotient_le_of_sumInl_map hC_step_ρ hC_step_α hcover
      omega
    · push Not at hnone
      obtain ⟨hno_u, hno_v⟩ := hnone
      have hku : ku = 0 := by simp [ku, hno_u]
      have hkv : kv = 0 := by simp [kv, hno_v]
      have hρ'_eq : ρ' = σ₀ := by
        rw [show ρ' = attachDartSwap σ₁ (fun d ↦ d.fst = v) true from rfl,
          attachDartSwap_neg σ₁ true (not_exists.mpr hno_v),
          show σ₁ = attachDartSwap σ₀ (fun d ↦ d.fst = u) false from rfl,
          attachDartSwap_neg σ₀ false (not_exists.mpr hno_u)]
      have hF_eq : orbitCount (α' * ρ') = orbitCount (α * ρ) + 1 := by rw [hρ'_eq, hF0]
      have hH₂ : Nat.card (orbitRel.Quotient
          (Subgroup.closure ({(1 : Perm Bool), Equiv.swap false true} : Set (Perm Bool))) Bool) =
          1 := by
        have _ : Subsingleton (orbitRel.Quotient
            (Subgroup.closure ({(1 : Perm Bool), Equiv.swap false true} : Set (Perm Bool))) Bool) :=
          ⟨fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun b₁ b₂ ↦ by
            cases b₁ <;> cases b₂
            · rfl
            · exact Quotient.sound ⟨⟨Equiv.swap false true,
                Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)⟩, rfl⟩
            · exact Quotient.sound ⟨⟨Equiv.swap false true,
                Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)⟩, rfl⟩
            · rfl⟩
        exact Nat.card_unique
      have hC_eq : Nat.card (orbitRel.Quotient (Subgroup.closure {ρ', α'}) (G.Dart ⊕ Bool)) =
          Nat.card (orbitRel.Quotient (Subgroup.closure {ρ, α}) G.Dart) + 1 := by
        rw [hρ'_eq, show σ₀ = Perm.sumCongr ρ 1 from rfl,
          show α' = Perm.sumCongr α (Equiv.swap false true) from rfl,
          card_orbitRelQuotient_sumCongr', hH₂]
      omega
  exact (graphGenus_le_rotationGenus hrot').trans hrg_le

private lemma sigma_dart_mk_eq {V : Type u} {G : SimpleGraph V} {v w : V} {d : G.Dart}
    (h1 : d.fst = w) (h2 : d.fst = v) :
    (⟨w, ⟨d, h1⟩⟩ : Σ u : V, {x : G.Dart // x.fst = u}) = ⟨v, ⟨d, h2⟩⟩ := by
  subst h1; subst h2; rfl

private lemma exists_fst_conj_of_isGraphRotation {V : Type u} [Finite V] {G : SimpleGraph V}
    {ρ₁ ρ₂ : Perm G.Dart} (hρ₁ : IsGraphRotation G ρ₁) (hρ₂ : IsGraphRotation G ρ₂) :
    ∃ π : Perm G.Dart, (∀ d : G.Dart, (π d).fst = d.fst) ∧ π * ρ₁ * π⁻¹ = ρ₂ := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  let e : G.Dart ≃ Σ v : V, {d : G.Dart // d.fst = v} :=
    (Equiv.sigmaFiberEquiv (fun d : G.Dart ↦ d.fst)).symm
  let π_v : ∀ v : V, Perm {d : G.Dart // d.fst = v} := fun v ↦
    if hv : ∃ d : G.Dart, d.fst = v then
      (vertexCycleEquiv hρ₁ hv.choose hv.choose_spec).symm.trans
        (vertexCycleEquiv hρ₂ hv.choose hv.choose_spec)
    else 1
  let σ : Perm (Σ v : V, {d : G.Dart // d.fst = v}) := Equiv.Perm.sigmaCongrRight π_v
  let π : Perm G.Dart := e.symm.permCongr σ
  have hπ_at : ∀ {v : V} {d : G.Dart} (hd : d.fst = v), π d = (π_v v ⟨d, hd⟩).val :=
    fun {v} {d} hd ↦ by
      have harg : e d = ⟨v, ⟨d, hd⟩⟩ := sigma_dart_mk_eq rfl hd
      calc π d = e.symm (σ (e d)) := by rw [Equiv.permCongr_apply, Equiv.symm_symm]
        _ = e.symm (σ ⟨v, ⟨d, hd⟩⟩) := by rw [harg]
        _ = (π_v v ⟨d, hd⟩).val := rfl
  have hfst : ∀ d : G.Dart, (π d).fst = d.fst := fun d ↦ by
    rw [hπ_at rfl]
    exact (π_v d.fst ⟨d, rfl⟩).property
  have hconj_apply : ∀ d : G.Dart, π (ρ₁ d) = ρ₂ (π d) := fun d ↦ by
    have hv : ∃ d' : G.Dart, d'.fst = d.fst := ⟨d, rfl⟩
    let d₀ := hv.choose
    have hd₀ : d₀.fst = d.fst := hv.choose_spec
    have hdeg_pos : 0 < G.degree d.fst := by
      rw [← card_neighborSet_eq_degree]
      exact Fintype.card_pos_iff.mpr ⟨⟨d.snd, d.adj⟩⟩
    have _ : NeZero (G.degree d.fst) := ⟨hdeg_pos.ne'⟩
    let eq₁ := vertexCycleEquiv hρ₁ d₀ hd₀
    let eq₂ := vertexCycleEquiv hρ₂ d₀ hd₀
    let i := eq₁.symm ⟨d, rfl⟩
    have hd_eq : (eq₁ i).val = d := congrArg Subtype.val (eq₁.apply_symm_apply ⟨d, rfl⟩)
    have hπ_d : π d = (eq₂ i).val := by
      rw [hπ_at (rfl : d.fst = d.fst)]
      dsimp only [π_v]; rw [dite_eq_left hv]; rfl
    have hρ₁_d : ρ₁ d = (eq₁ (i + 1)).val := by
      calc ρ₁ d = ρ₁ (eq₁ i).val := by rw [hd_eq]
        _ = (eq₁ (i + 1)).val := (vertexCycleEquiv_add_one hρ₁ d₀ hd₀ i).symm
    have hρ₂_d : ρ₂ (π d) = (eq₂ (i + 1)).val := by
      rw [hπ_d]; exact (vertexCycleEquiv_add_one hρ₂ d₀ hd₀ i).symm
    have hfst_ρ₁ : (ρ₁ d).fst = d.fst := hρ₁.fst_apply d
    have heq_sub : (⟨ρ₁ d, hfst_ρ₁⟩ : {x : G.Dart // x.fst = d.fst}) = eq₁ (i + 1) :=
      Subtype.ext hρ₁_d
    have hπ_ρ₁ : π (ρ₁ d) = (eq₂ (i + 1)).val := by
      rw [hπ_at hfst_ρ₁, heq_sub]
      dsimp only [π_v]; rw [dite_eq_left hv]
      change (eq₂ (eq₁.symm (eq₁ (i + 1)))).val = (eq₂ (i + 1)).val
      rw [eq₁.symm_apply_apply]
    exact hπ_ρ₁.trans hρ₂_d.symm
  refine ⟨π, hfst, Equiv.ext fun d ↦ ?_⟩
  simp only [Perm.mul_apply]
  simpa using hconj_apply (π⁻¹ d)

private lemma exists_fiberSwapList_prod_eq {V : Type u} [Finite V] {G : SimpleGraph V}
    [DecidableEq G.Dart] (π : Perm G.Dart) (hfst : ∀ d : G.Dart, (π d).fst = d.fst) :
    ∃ L : List (G.Dart × G.Dart),
      (∀ p ∈ L, p.1.fst = p.2.fst) ∧
      (L.map (fun p ↦ Equiv.swap p.1 p.2)).prod = π := by
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  let _ : Fintype G.Dart := Fintype.ofFinite G.Dart
  have hrec : ∀ n : ℕ, ∀ σ : Perm G.Dart,
      (∀ d : G.Dart, (σ d).fst = d.fst) →
      (Finset.univ.filter fun d : G.Dart ↦ σ d ≠ d).card = n →
      ∃ L : List (G.Dart × G.Dart),
        (∀ p ∈ L, p.1.fst = p.2.fst) ∧
        (L.map (fun p ↦ Equiv.swap p.1 p.2)).prod = σ := by
    intro n
    induction n using Nat.strong_induction_on with | _ n ih =>
    intro σ hσ_fst hcard
    by_cases h0 : n = 0
    · subst h0
      have h1 : σ = 1 := Equiv.ext fun d ↦ by
        by_contra hne
        have hpos : 0 < (Finset.univ.filter fun x : G.Dart ↦ σ x ≠ x).card :=
          Finset.card_pos.mpr ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
        omega
      exact ⟨[], by simp, by simp [h1]⟩
    · have hpos_card : 0 < (Finset.univ.filter fun d : G.Dart ↦ σ d ≠ d).card := by omega
      obtain ⟨d, hd_mem⟩ := Finset.card_pos.mp hpos_card
      have hd_ne : σ d ≠ d := (Finset.mem_filter.mp hd_mem).2
      let τ : Perm G.Dart := Equiv.swap d (σ d)
      let σ' : Perm G.Dart := τ * σ
      have hτ_fst : ∀ x : G.Dart, (τ x).fst = x.fst := fun x ↦ by
        rcases eq_or_ne x d with rfl | hxd
        · dsimp [τ]; rw [Equiv.swap_apply_left]; exact hσ_fst x
        · rcases eq_or_ne x (σ d) with rfl | hxσ
          · dsimp [τ]; rw [Equiv.swap_apply_right]; exact (hσ_fst d).symm
          · dsimp [τ]; rw [Equiv.swap_apply_of_ne_of_ne hxd hxσ]
      have hσ'_fst : ∀ x : G.Dart, (σ' x).fst = x.fst := fun x ↦
        (hτ_fst (σ x)).trans (hσ_fst x)
      have hsub : (Finset.univ.filter fun x : G.Dart ↦ σ' x ≠ x) ⊂
          (Finset.univ.filter fun x : G.Dart ↦ σ x ≠ x) := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd_ne⟩, ?_⟩
          rw [Finset.mem_filter, not_and_or]; right
          simp [σ', τ, Perm.mul_apply]
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          intro hfix
          have hxd : x ≠ d := fun h ↦ hd_ne (h ▸ hfix)
          have hxσ : x ≠ σ d := fun h ↦ hxd (σ.injective (hfix.trans h))
          exact hx (by
            simp only [σ', τ, Perm.mul_apply, hfix, Equiv.swap_apply_of_ne_of_ne hxd hxσ])
      have hlt : (Finset.univ.filter fun x : G.Dart ↦ σ' x ≠ x).card < n := by
        rw [← hcard]; exact Finset.card_lt_card hsub
      obtain ⟨L', hL'_fst, hL'_prod⟩ := ih _ hlt σ' hσ'_fst rfl
      refine ⟨(d, σ d) :: L', fun p hp ↦ ?_, ?_⟩
      · rcases List.mem_cons.mp hp with rfl | hp'
        · exact (hσ_fst d).symm
        · exact hL'_fst p hp'
      · rw [List.map_cons, List.prod_cons, hL'_prod]
        dsimp [σ', τ]
        rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
  exact hrec (Finset.univ.filter fun d : G.Dart ↦ π d ≠ d).card π hfst rfl

private lemma rotationGenus_swap_conj_diff_le_one {V : Type u} [Finite V] {G : SimpleGraph V}
    [DecidableEq G.Dart] (hconn : G.Connected) {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ)
    {a b : G.Dart} (hab : a.fst = b.fst) :
    let τ := Equiv.swap a b
    let ρ' := τ * ρ * τ
    IsGraphRotation G ρ' ∧
      rotationGenus G ρ' ≤ rotationGenus G ρ + 1 ∧
      rotationGenus G ρ ≤ rotationGenus G ρ' + 1 := by
  intro τ ρ'
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  let _ : Fintype G.Dart := Fintype.ofFinite G.Dart
  have hτ_inv : τ⁻¹ = τ := inv_eq_iff_mul_eq_one.mpr (Equiv.swap_mul_self a b)
  have hτ_symm : (τ : G.Dart ≃ G.Dart).symm = τ := Equiv.symm_swap a b
  have hρ'_eq : ρ' = (τ : G.Dart ≃ G.Dart).permCongr ρ := Equiv.ext fun x ↦ by
    change τ (ρ (τ x)) = τ (ρ ((τ : G.Dart ≃ G.Dart).symm x)); rw [hτ_symm]
  have hτ_fst : ∀ d : G.Dart, (τ d).fst = d.fst := fun d ↦ by
    rcases eq_or_ne d a with rfl | hda
    · dsimp [τ]; rw [Equiv.swap_apply_left]; exact hab.symm
    · rcases eq_or_ne d b with rfl | hdb
      · dsimp [τ]; rw [Equiv.swap_apply_right]; exact hab
      · dsimp [τ]; rw [Equiv.swap_apply_of_ne_of_ne hda hdb]
  have hrot' : IsGraphRotation G ρ' := fun d₁ d₂ ↦ by
    rw [hρ'_eq, Equiv.Perm.sameCycle_permCongr_iff, hτ_symm, hρ, hτ_fst, hτ_fst]
  refine ⟨hrot', ?_⟩
  rcases isEmpty_or_nonempty G.Dart with hempty | hd
  · have hsub : Subsingleton (Perm G.Dart) := ⟨fun p q ↦ Equiv.ext fun d ↦ hempty.elim d⟩
    rw [Subsingleton.elim ρ' ρ]; omega
  · have hC1 : Nat.card (orbitRel.Quotient (Subgroup.closure {ρ, dartSymmPerm G}) G.Dart) = 1 :=
      @TauCeti.MulAction.card_orbitRelQuotient_eq_one
        (Subgroup.closure {ρ, dartSymmPerm G}) G.Dart _ _ hd
        (isPretransitive_closure_of_connected hconn hρ)
    have hC2 : Nat.card (orbitRel.Quotient (Subgroup.closure {ρ', dartSymmPerm G}) G.Dart) = 1 :=
      @TauCeti.MulAction.card_orbitRelQuotient_eq_one
        (Subgroup.closure {ρ', dartSymmPerm G}) G.Dart _ _ hd
        (isPretransitive_closure_of_connected hconn hrot')
    have hV : orbitCount ρ' = orbitCount ρ := by
      rw [show ρ' = τ * ρ * τ⁻¹ by rw [hτ_inv], orbitCount_conj]
    let α := dartSymmPerm G
    have hα_swap : α * τ * α = Equiv.swap a.symm b.symm := Equiv.ext fun x ↦ by
      rcases eq_or_ne x a.symm with rfl | hxa
      · simp only [Perm.mul_apply, α, dartSymmPerm_apply, Dart.symm_symm, τ,
          Equiv.swap_apply_left]
      · rcases eq_or_ne x b.symm with rfl | hxb
        · simp only [Perm.mul_apply, α, dartSymmPerm_apply, Dart.symm_symm, τ,
            Equiv.swap_apply_right]
        · have h1 : α x ≠ a := fun h ↦ hxa (by rw [← h]; simp [α])
          have h2 : α x ≠ b := fun h ↦ hxb (by rw [← h]; simp [α])
          simp only [Perm.mul_apply, τ]
          rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne hxa hxb]
          exact Dart.symm_symm x
    have hα_mul : α * ρ' = Equiv.swap a.symm b.symm * (α * ρ) * τ := by
      have hα_sq : α * α = 1 := Equiv.ext fun d ↦ by simp [α]
      calc α * (τ * ρ * τ) = (α * τ * α) * (α * ρ) * τ := by
            rw [show (α * τ * α) * (α * ρ) * τ = α * τ * (α * α) * ρ * τ by
                simp only [mul_assoc],
              hα_sq, mul_one]
            simp only [mul_assoc]
        _ = Equiv.swap a.symm b.symm * (α * ρ) * τ := by rw [hα_swap]
    let σ₀ := α * ρ
    let σ₁ := Equiv.swap a.symm b.symm * σ₀
    let σ₂ := σ₁ * τ
    have hF1a : orbitCount σ₀ ≤ orbitCount σ₁ + 1 :=
      σ₀.orbitCount_le_orbitCount_swap_mul_add_one a.symm b.symm
    have hF1b : orbitCount σ₁ ≤ orbitCount σ₀ + 1 := by
      have h := σ₁.orbitCount_le_orbitCount_swap_mul_add_one a.symm b.symm
      rwa [show Equiv.swap a.symm b.symm * σ₁ = σ₀ by
        simp only [σ₁, ← mul_assoc, Equiv.swap_mul_self, one_mul]] at h
    have hF2a : orbitCount σ₁ ≤ orbitCount σ₂ + 1 :=
      σ₁.orbitCount_le_orbitCount_mul_swap_add_one a b
    have hF2b : orbitCount σ₂ ≤ orbitCount σ₁ + 1 := by
      have h := σ₂.orbitCount_le_orbitCount_mul_swap_add_one a b
      rwa [show σ₂ * Equiv.swap a b = σ₁ by
        simp only [σ₂, τ, mul_assoc, Equiv.swap_mul_self, mul_one]] at h
    have htwo1 := two_mul_rotationGenus G ρ
    have htwo2 := two_mul_rotationGenus G ρ'
    rw [hC1, dartEulerChar_eq_sum_sub_card_mul_right, ← orbitCount_mul_comm α ρ] at htwo1
    rw [hC2, dartEulerChar_eq_sum_sub_card_mul_right, ← orbitCount_mul_comm α ρ'] at htwo2
    change 2 * (rotationGenus G ρ' : ℤ) = 2 * 1 - (↑(orbitCount ρ') +
      ↑(orbitCount (dartSymmPerm G)) + ↑(orbitCount (α * ρ')) - ↑(Fintype.card G.Dart)) at htwo2
    rw [hα_mul, hV] at htwo2
    dsimp only [σ₀, σ₁, σ₂, τ] at hF1a hF1b hF2a hF2b htwo1 htwo2
    omega

private lemma prod_fiberSwaps_fst {V : Type u} {G : SimpleGraph V} [DecidableEq G.Dart]
    (M : List (G.Dart × G.Dart)) (hM : ∀ p ∈ M, p.1.fst = p.2.fst) (d : G.Dart) :
    ((M.map (fun p ↦ Equiv.swap p.1 p.2)).prod d).fst = d.fst := by
  induction M generalizing d with
  | nil => rfl
  | cons q M' ih =>
    have hq : q.1.fst = q.2.fst := hM q List.mem_cons_self
    have hrest : ∀ r ∈ M', r.1.fst = r.2.fst := fun r hr ↦ hM r (List.mem_cons_of_mem _ hr)
    rw [List.map_cons, List.prod_cons, Perm.mul_apply]
    have hq_fst : ∀ x : G.Dart, (Equiv.swap q.1 q.2 x).fst = x.fst := fun x ↦ by
      rcases eq_or_ne x q.1 with rfl | hx1
      · rw [Equiv.swap_apply_left]; exact hq.symm
      · rcases eq_or_ne x q.2 with rfl | hx2
        · rw [Equiv.swap_apply_right]; exact hq
        · rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2]
    exact (hq_fst _).trans (ih hrest d)

/-- **Duke's (1966) Orientable Genus Interpolation Theorem (Rotation Form)**: on any finite
connected simple graph `G`, every integer genus `g` with `G.graphGenus ≤ g ≤ G.maxGraphGenus` is
realized by a graph rotation system `ρ` on `G`. -/
theorem exists_isGraphRotation_rotationGenus_eq_of_le_of_le {V : Type u} [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) {g : ℕ}
    (hle_min : G.graphGenus ≤ g) (hle_max : g ≤ G.maxGraphGenus) :
    ∃ ρ : Perm G.Dart, IsGraphRotation G ρ ∧ rotationGenus G ρ = g := by
  classical
  obtain ⟨ρ₁, hρ₁, hmin⟩ := exists_isGraphRotation_rotationGenus_eq_graphGenus G
  obtain ⟨ρ₂, hρ₂, hmax⟩ := exists_isGraphRotation_rotationGenus_eq_maxGraphGenus G
  obtain ⟨π, hπ_fst, hπ_conj⟩ := exists_fst_conj_of_isGraphRotation hρ₁ hρ₂
  obtain ⟨L, hL_fst, hL_prod⟩ := exists_fiberSwapList_prod_eq π hπ_fst
  have hivt : ∀ (M : List (G.Dart × G.Dart)), (∀ p ∈ M, p.1.fst = p.2.fst) →
      ∀ (ρ₀ : Perm G.Dart), IsGraphRotation G ρ₀ →
      ∀ target : ℕ,
      (rotationGenus G ρ₀ ≤ target ∧
        target ≤ rotationGenus G ((M.map (fun p ↦ Equiv.swap p.1 p.2)).prod * ρ₀ *
          (M.map (fun p ↦ Equiv.swap p.1 p.2)).prod⁻¹)) ∨
      (rotationGenus G ((M.map (fun p ↦ Equiv.swap p.1 p.2)).prod * ρ₀ *
          (M.map (fun p ↦ Equiv.swap p.1 p.2)).prod⁻¹) ≤ target ∧
        target ≤ rotationGenus G ρ₀) →
      ∃ ρ : Perm G.Dart, IsGraphRotation G ρ ∧ rotationGenus G ρ = target := by
    intro M
    induction M with
    | nil =>
      intro _ ρ₀ hρ₀ target hbet
      simp only [List.map_nil, List.prod_nil, one_mul, inv_one, mul_one] at hbet
      exact ⟨ρ₀, hρ₀, by omega⟩
    | @cons p M ih =>
      intro hM_fst ρ₀ hρ₀ target hbet
      have hp_fst : p.1.fst = p.2.fst := hM_fst p List.mem_cons_self
      have hM'_fst : ∀ q ∈ M, q.1.fst = q.2.fst := fun q hq ↦
        hM_fst q (List.mem_cons_of_mem _ hq)
      let πM := (M.map (fun p ↦ Equiv.swap p.1 p.2)).prod
      let ρ_mid := πM * ρ₀ * πM⁻¹
      have hρ_mid : IsGraphRotation G ρ_mid := by
        intro d₁ d₂
        have hinv_fst : ∀ d : G.Dart, (πM⁻¹ d).fst = d.fst := fun d ↦ by
          have h := prod_fiberSwaps_fst M hM'_fst (πM⁻¹ d)
          change (πM (πM.symm d)).fst = (πM⁻¹ d).fst at h
          rw [Equiv.apply_symm_apply] at h
          exact h.symm
        have hconj : ρ_mid = (πM : G.Dart ≃ G.Dart).permCongr ρ₀ := Equiv.ext fun d ↦ by
          change πM (ρ₀ (πM⁻¹ d)) = πM (ρ₀ (πM.symm d)); rfl
        rw [hconj, Equiv.Perm.sameCycle_permCongr_iff, hρ₀]
        change (πM⁻¹ d₁).fst = (πM⁻¹ d₂).fst ↔ d₁.fst = d₂.fst
        rw [hinv_fst, hinv_fst]
      let τ := Equiv.swap p.1 p.2
      have hτ_inv : τ⁻¹ = τ := inv_eq_iff_mul_eq_one.mpr (Equiv.swap_mul_self p.1 p.2)
      have hρ_end_eq : (List.map (fun p ↦ Equiv.swap p.1 p.2) (p :: M)).prod * ρ₀ *
          (List.map (fun p ↦ Equiv.swap p.1 p.2) (p :: M)).prod⁻¹ = τ * ρ_mid * τ := by
        simp only [List.map_cons, List.prod_cons, mul_inv_rev]
        rw [hτ_inv]; simp only [τ, ρ_mid, πM, mul_assoc]
      obtain ⟨hrot_end, hle1, hle2⟩ := rotationGenus_swap_conj_diff_le_one hconn hρ_mid hp_fst
      rw [← hρ_end_eq] at hrot_end hle1 hle2
      by_cases hhit : target = rotationGenus G
          ((List.map (fun p ↦ Equiv.swap p.1 p.2) (p :: M)).prod * ρ₀ *
            (List.map (fun p ↦ Equiv.swap p.1 p.2) (p :: M)).prod⁻¹)
      · exact ⟨_, hrot_end, hhit.symm⟩
      · dsimp only [ρ_mid, πM] at hle1 hle2
        exact ih hM'_fst ρ₀ hρ₀ target (by omega)
  refine hivt L hL_fst ρ₁ hρ₁ g ?_
  rw [hL_prod, hπ_conj, hmin, hmax]
  exact Or.inl ⟨hle_min, hle_max⟩

/-- **Duke's (1966) Orientable Genus Interpolation Theorem (Surface Form)**: on any finite
connected nontrivial simple graph `G`, every integer `g` with `G.graphGenus ≤ g ≤ G.maxGraphGenus`
is realized as the genus of an orientable closed 2-cell surface embedding
`Φ : G.SurfaceEmbedding`. -/
theorem exists_surfaceEmbedding_genus_eq_of_le_of_le {V : Type u} [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) [Nontrivial V] {g : ℕ}
    (hle_min : G.graphGenus ≤ g) (hle_max : g ≤ G.maxGraphGenus) :
    ∃ Φ : G.SurfaceEmbedding.{u, 0}, Φ.IsOrientable ∧ Φ.genus = g := by
  obtain ⟨ρ, hρ, rfl⟩ := exists_isGraphRotation_rotationGenus_eq_of_le_of_le hconn hle_min hle_max
  exact ⟨hρ.toSurfaceEmbedding hconn, hρ.toSurfaceEmbedding_isOrientable hconn,
    hρ.toSurfaceEmbedding_genus hconn⟩

end DukeInterpolation

end SimpleGraph
