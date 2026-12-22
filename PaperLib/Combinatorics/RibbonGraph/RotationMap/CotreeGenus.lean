module

public import PaperLib.Combinatorics.RibbonGraph.RotationMap.MaxGenus
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Operations

import Mathlib.Tactic.Linarith
import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Upper-Embeddability of Trees, Facial Splicing, and Xuong's Cotree Theorem

This module develops facial-splicing criteria for upper-embeddable finite simple graphs
(`SimpleGraph.IsUpperEmbeddable`) culminating in Xuong's connected-cotree theorem:

1. **Trees, path graphs, and one- or two-face criteria**: every tree on a finite nontrivial
   vertex type admits only one-face rotation systems
   (`SimpleGraph.card_rotationFace_eq_one_of_isTree`),
   every finite tree and nonempty path graph is upper-embeddable
   (`SimpleGraph.IsUpperEmbeddable.of_isTree`, `SimpleGraph.IsUpperEmbeddable.pathGraph_add_one`),
   and any rotation system with at most two faces certifies upper-embeddability
   (`SimpleGraph.IsUpperEmbeddable.of_card_rotationFace_le_two`).
2. **Facial splicing surgeries**: adjoining two adjacent non-edges to a one-face rotation system
   preserves the one-face property (`SimpleGraph.exists_oneFace_rotation_sup_pair`), and adjoining
   one non-edge yields a rotation system with at most two faces
   (`SimpleGraph.exists_twoFace_rotation_sup_edge`).
3. **Edge-pairing and Xuong's cotree sufficiency**: every finite connected graph admits an
   adjacent edge pairing leaving at most one leftover edge
   (`SimpleGraph.exists_edge_pairing_of_connected`), yielding Xuong's connected-cotree theorem
   (`SimpleGraph.IsUpperEmbeddable.of_connected_cotree`).

## Main declarations

* `SimpleGraph.card_rotationFace_eq_one_of_isTree`
* `SimpleGraph.IsUpperEmbeddable.of_isTree`, `SimpleGraph.IsUpperEmbeddable.pathGraph_add_one`,
  `SimpleGraph.IsUpperEmbeddable.of_card_rotationFace_le_two`
* `SimpleGraph.exists_oneFace_rotation_sup_pair`, `SimpleGraph.exists_twoFace_rotation_sup_edge`
* `SimpleGraph.exists_edge_pairing_of_connected`,
  `SimpleGraph.IsUpperEmbeddable.of_connected_cotree`

## References

* Christian Millichap, Fabian Salinas, *Embedding Grid Graphs on Surfaces*, arXiv:2104.12270
  (2021) (source licensed under CC BY 4.0).
-/

public section

universe u

namespace SimpleGraph

open Equiv Equiv.Perm MulAction TauCeti

/-! ### 1. Trees, Path Graphs, and One- or Two-Face Criteria -/

section TreeAndFaceCriteria

private lemma exists_adj_of_connected_nontrivial {V : Type u} {G : SimpleGraph V}
    (hconn : G.Connected) [Nontrivial V] (x : V) : ∃ w : V, G.Adj x w := by
  obtain ⟨y, hne⟩ := exists_ne x
  obtain ⟨p⟩ := hconn.preconnected x y
  cases p with
  | nil => exact (hne rfl).elim
  | @cons _ w _ hxw _ => exact ⟨w, hxw⟩

private lemma nonempty_dart_of_connected_nontrivial {V : Type u} {G : SimpleGraph V}
    (hconn : G.Connected) [Nontrivial V] : Nonempty G.Dart := by
  obtain ⟨x⟩ := hconn.nonempty
  obtain ⟨w, hxw⟩ := exists_adj_of_connected_nontrivial hconn x
  exact ⟨⟨(x, w), hxw⟩⟩

private lemma exists_dart_fst_eq {V : Type u} {G : SimpleGraph V}
    (hconn : G.Connected) [Nontrivial V] (x : V) : ∃ d : G.Dart, d.fst = x := by
  obtain ⟨w, hxw⟩ := exists_adj_of_connected_nontrivial hconn x
  exact ⟨⟨(x, w), hxw⟩, rfl⟩

/-- Every graph rotation system on a finite nontrivial tree has exactly one face. -/
theorem card_rotationFace_eq_one_of_isTree {V : Type u} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) [Nontrivial V]
    {ρ : Equiv.Perm T.Dart} (hρ : IsGraphRotation T ρ) :
    Fintype.card (RotationFace T ρ) = 1 := by
  have hd : Nonempty T.Dart := nonempty_dart_of_connected_nontrivial hT.connected
  have heuler := euler_formula_of_isGraphRotation hT.connected hd hρ
  have hcard : T.edgeFinset.card + 1 = Fintype.card V := hT.card_edgeFinset
  have hF_pos : 1 ≤ Fintype.card (RotationFace T ρ) :=
    Fintype.card_pos_iff.mpr ⟨rotationFaceOf T ρ hd.some⟩
  omega

/-- Every finite tree is upper-embeddable. -/
theorem IsUpperEmbeddable.of_isTree {V : Type u} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) : T.IsUpperEmbeddable := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [isUpperEmbeddable_iff]
  have hbetti := two_mul_maxGraphGenus_le_betti hT.connected
  have hcard := hT.card_edgeFinset
  have h0 : T.maxGraphGenus = 0 := by omega
  omega

/-- Every nonempty finite path graph `pathGraph (n + 1)` is upper-embeddable. -/
theorem IsUpperEmbeddable.pathGraph_add_one (n : ℕ) :
    (SimpleGraph.pathGraph (n + 1)).IsUpperEmbeddable :=
  IsUpperEmbeddable.of_isTree (isTree_pathGraph_add_one n)

/-- A finite connected nontrivial simple graph admitting a rotation system with at most `2` faces
is upper-embeddable. -/
theorem IsUpperEmbeddable.of_card_rotationFace_le_two {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) [Nontrivial V]
    {ρ : Equiv.Perm G.Dart} (hρ : IsGraphRotation G ρ)
    (hF : Fintype.card (RotationFace G ρ) ≤ 2) : G.IsUpperEmbeddable := by
  rw [isUpperEmbeddable_iff]
  have hbetti := two_mul_maxGraphGenus_le_betti hconn
  have hle := rotationGenus_le_maxGraphGenus hρ
  have hd : Nonempty G.Dart := nonempty_dart_of_connected_nontrivial hconn
  have heuler := euler_formula_of_isGraphRotation hconn hd hρ
  have hF_pos : 1 ≤ Fintype.card (RotationFace G ρ) :=
    Fintype.card_pos_iff.mpr ⟨rotationFaceOf G ρ hd.some⟩
  omega

end TreeAndFaceCriteria

/-! ### 2. Facial Splicing Surgeries -/

section FacialSplicing

private lemma card_rotationFace_eq_orbitCount {V : Type u} (G : SimpleGraph V)
    [Fintype G.Dart] [DecidableEq G.Dart] (ρ : Perm G.Dart) :
    Fintype.card (RotationFace G ρ) = orbitCount (rotationFacePerm G ρ) := by
  rw [orbitCount_def, ← Nat.card_eq_fintype_card]; rfl

private lemma exists_nat_pow_eq_of_sameCycle' {α : Type*} [Finite α] (π : Perm α)
    {a b : α} (hsc : π.SameCycle a b) : ∃ m : ℕ, (π ^ m) a = b := by
  obtain ⟨k, hk⟩ := hsc
  have hpos : 0 < orderOf π := orderOf_pos_iff.mpr (isOfFinOrder_of_finite _)
  refine ⟨(k % (orderOf π : ℤ)).toNat, ?_⟩
  have hmod : ((k % (orderOf π : ℤ)).toNat : ℤ) = k % (orderOf π : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg k (by omega))
  rw [← zpow_natCast, hmod, zpow_mod_orderOf]
  exact hk

private lemma sameCycle_permCongr_iff' {X Y : Type*} (e : X ≃ Y) (σ : Perm X) (a b : Y) :
    (e.permCongr σ).SameCycle a b ↔ σ.SameCycle (e.symm a) (e.symm b) := by
  have hpow : ∀ k : ℤ, ((e.permCongr σ) ^ k) a = e ((σ ^ k) (e.symm a)) := fun k ↦ by
    have h := map_zpow e.permCongrHom σ k
    change ((e.permCongr σ) ^ k) a = _
    rw [← Equiv.permCongrHom_coe, ← h, Equiv.permCongrHom_coe, Equiv.permCongr_apply]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, e.injective (by simpa [← hpow k] using hk)⟩,
    fun ⟨k, hk⟩ ↦ ⟨k, by rw [hpow k, hk, Equiv.apply_symm_apply]⟩⟩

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

private lemma sameCycle_sumCongr_inl_iff' {X₁ X₂ : Type*} (σ₁ : Perm X₁) (σ₂ : Perm X₂)
    (a b : X₁) : (Perm.sumCongr σ₁ σ₂).SameCycle (Sum.inl a) (Sum.inl b) ↔ σ₁.SameCycle a b := by
  have hpow : ∀ k : ℤ, (Perm.sumCongr σ₁ σ₂ ^ k) (Sum.inl a) = Sum.inl ((σ₁ ^ k) a) := fun k ↦ by
    refine Int.induction_on k rfl ?_ ?_
    · intro n ih
      rw [add_comm _ (1 : ℤ), zpow_add, zpow_one, Perm.mul_apply, ih, zpow_add, zpow_one,
        Perm.mul_apply]; rfl
    · intro n ih
      rw [sub_eq_add_neg, add_comm _ (-1 : ℤ), zpow_add, zpow_neg_one, Perm.mul_apply, ih,
        zpow_add, zpow_neg_one, Perm.mul_apply]; rfl
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, Sum.inl.inj (by rw [← hpow k]; exact hk)⟩,
    fun ⟨k, hk⟩ ↦ ⟨k, by rw [hpow k, hk]⟩⟩

private lemma not_sameCycle_sumCongr_inl_inr' {X₁ X₂ : Type*} (σ₁ : Perm X₁) (σ₂ : Perm X₂)
    (a : X₁) (b : X₂) : ¬ (Perm.sumCongr σ₁ σ₂).SameCycle (Sum.inl a) (Sum.inr b) := by
  rintro ⟨k, hk⟩
  have hleft : ∀ m : ℤ, ((Perm.sumCongr σ₁ σ₂ ^ m) (Sum.inl a)).isLeft := fun m ↦ by
    refine Int.induction_on m rfl ?_ ?_
    · intro n ih
      rw [add_comm _ (1 : ℤ), zpow_add, zpow_one, Perm.mul_apply]
      cases hval : (Perm.sumCongr σ₁ σ₂ ^ (n : ℤ)) (Sum.inl a) with
      | inl _ => rfl
      | inr _ => rw [hval] at ih; simp at ih
    · intro n ih
      rw [sub_eq_add_neg, add_comm _ (-1 : ℤ), zpow_add, zpow_neg_one, Perm.mul_apply]
      cases hval : (Perm.sumCongr σ₁ σ₂ ^ (-(n : ℤ))) (Sum.inl a) with
      | inl _ => rfl
      | inr _ => rw [hval] at ih; simp at ih
  have h1 := hleft k
  rw [hk] at h1
  simp at h1

private lemma orbitCount_swap_bool : orbitCount (Equiv.swap false true) = 1 := by
  have h := TauCeti.orbitCount_swap_add_one (by decide : false ≠ true)
  have hcard : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card, Fintype.card_bool]
  omega

private lemma exists_oneFace_rotation_sup_pair_ordered {V : Type u} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj]
    {ρ : Equiv.Perm H.Dart} (hρ : IsGraphRotation H ρ)
    (hF : Fintype.card (RotationFace H ρ) = 1)
    {v y₁ y₂ : V} (hvy₁ : v ≠ y₁) (hvy₂ : v ≠ y₂) (hy₁₂ : y₁ ≠ y₂)
    (hn₁ : ¬ H.Adj v y₁) (hn₂ : ¬ H.Adj v y₂)
    {a b₁ b₂ : H.Dart} (ha : a.fst = v) (hb₁ : b₁.fst = y₁) (hb₂ : b₂.fst = y₂)
    {k₁ k₂ : ℕ} (hk₁_pos : 0 < k₁) (hk₁₂ : k₁ < k₂)
    (hk₂_lt : k₂ < Function.minimalPeriod (rotationFacePerm H ρ) a)
    (hpow₁ : (rotationFacePerm H ρ ^ k₁) a = b₁)
    (hpow₂ : (rotationFacePerm H ρ ^ k₂) a = b₂) :
    ∃ ρ' : Equiv.Perm (H ⊔ SimpleGraph.fromEdgeSet {s(v, y₁), s(v, y₂)}).Dart,
      IsGraphRotation _ ρ' ∧ Fintype.card (RotationFace _ ρ') = 1 := by
  let G' := H ⊔ SimpleGraph.fromEdgeSet {s(v, y₁), s(v, y₂)}
  have hG'_adj : ∀ x z : V, G'.Adj x z ↔
      H.Adj x z ∨ (x = v ∧ z = y₁ ∨ x = y₁ ∧ z = v) ∨ (x = v ∧ z = y₂ ∨ x = y₂ ∧ z = v) := by
    intro x z
    simp only [G', sup_adj, fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
      Sym2.eq_iff]
    refine or_congr_right ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
    rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rw [h1, h2]; exact hvy₁
    · rw [h1, h2]; exact hvy₁.symm
    · rw [h1, h2]; exact hvy₂
    · rw [h1, h2]; exact hvy₂.symm
  let mk₁ : G'.Dart := ⟨(v, y₁), (hG'_adj v y₁).mpr (Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩)))⟩
  let mk₁' : G'.Dart := ⟨(y₁, v), (hG'_adj y₁ v).mpr (Or.inr (Or.inl (Or.inr ⟨rfl, rfl⟩)))⟩
  let mk₂ : G'.Dart := ⟨(v, y₂), (hG'_adj v y₂).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
  let mk₂' : G'.Dart := ⟨(y₂, v), (hG'_adj y₂ v).mpr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))⟩
  let e : H.Dart ⊕ (Bool ⊕ Bool) ≃ G'.Dart :=
    { toFun := Sum.elim (fun d ↦ ⟨(d.fst, d.snd), Or.inl d.adj⟩)
        (Sum.elim (fun b ↦ if b then mk₁' else mk₁) (fun b ↦ if b then mk₂' else mk₂))
      invFun := fun d ↦
        if h1 : d.fst = v ∧ d.snd = y₁ then Sum.inr (Sum.inl false)
        else if h2 : d.fst = y₁ ∧ d.snd = v then Sum.inr (Sum.inl true)
        else if h3 : d.fst = v ∧ d.snd = y₂ then Sum.inr (Sum.inr false)
        else if h4 : d.fst = y₂ ∧ d.snd = v then Sum.inr (Sum.inr true)
        else Sum.inl ⟨(d.fst, d.snd), by
          rcases (hG'_adj d.fst d.snd).mp d.adj with h | (h | h) | (h | h)
          · exact h
          · exact False.elim (h1 h)
          · exact False.elim (h2 h)
          · exact False.elim (h3 h)
          · exact False.elim (h4 h)⟩
      left_inv := fun x ↦ by
        rcases x with d | ((_ | _) | (_ | _))
        · have h1 : ¬ (d.fst = v ∧ d.snd = y₁) := fun ⟨h1, h2⟩ ↦
            hn₁ (by rw [← h1, ← h2]; exact d.adj)
          have h2 : ¬ (d.fst = y₁ ∧ d.snd = v) := fun ⟨h1, h2⟩ ↦
            hn₁ (by rw [← h1, ← h2]; exact d.adj.symm)
          have h3 : ¬ (d.fst = v ∧ d.snd = y₂) := fun ⟨h1, h2⟩ ↦
            hn₂ (by rw [← h1, ← h2]; exact d.adj)
          have h4 : ¬ (d.fst = y₂ ∧ d.snd = v) := fun ⟨h1, h2⟩ ↦
            hn₂ (by rw [← h1, ← h2]; exact d.adj.symm)
          simp [h1, h2, h3, h4]
        · simp [mk₁]
        · simp [mk₁', hvy₁.symm]
        · simp [mk₂, hy₁₂.symm, hvy₂.symm]
        · simp [mk₂', hvy₂.symm, hy₁₂.symm]
      right_inv := fun d ↦ by
        dsimp only
        split_ifs with h1 h2 h3 h4
        · exact Dart.ext _ _ (Prod.ext h1.1.symm h1.2.symm)
        · exact Dart.ext _ _ (Prod.ext h2.1.symm h2.2.symm)
        · exact Dart.ext _ _ (Prod.ext h3.1.symm h3.2.symm)
        · exact Dart.ext _ _ (Prod.ext h4.1.symm h4.2.symm)
        · exact Dart.ext _ _ rfl }
  let σ₀ : Perm (H.Dart ⊕ (Bool ⊕ Bool)) := Perm.sumCongr ρ 1
  let σ₁ : Perm (H.Dart ⊕ (Bool ⊕ Bool)) :=
    σ₀ * Equiv.swap (Sum.inl a) (Sum.inr (Sum.inl false))
  let σ₂ : Perm (H.Dart ⊕ (Bool ⊕ Bool)) :=
    σ₁ * Equiv.swap (Sum.inl a) (Sum.inr (Sum.inr false))
  let σ₃ : Perm (H.Dart ⊕ (Bool ⊕ Bool)) :=
    σ₂ * Equiv.swap (Sum.inl b₁) (Sum.inr (Sum.inl true))
  let σ₄ : Perm (H.Dart ⊕ (Bool ⊕ Bool)) :=
    σ₃ * Equiv.swap (Sum.inl b₂) (Sum.inr (Sum.inr true))
  have hfix₀₁ : σ₀ (Sum.inr (Sum.inl false)) = Sum.inr (Sum.inl false) := rfl
  have hfix₁₂ : σ₁ (Sum.inr (Sum.inr false)) = Sum.inr (Sum.inr false) := by
    simp [σ₁, σ₀, Equiv.swap_apply_of_ne_of_ne]
  have hfix₂₃ : σ₂ (Sum.inr (Sum.inl true)) = Sum.inr (Sum.inl true) := by
    simp [σ₂, σ₁, σ₀, Equiv.swap_apply_of_ne_of_ne]
  have hfix₃₄ : σ₃ (Sum.inr (Sum.inr true)) = Sum.inr (Sum.inr true) := by
    simp [σ₃, σ₂, σ₁, σ₀, Equiv.swap_apply_of_ne_of_ne]
  have hstep₀₁ := sameCycle_mul_swap_self_of_fixed (a := Sum.inl a) hfix₀₁
  have hstep₁₂ := sameCycle_mul_swap_self_of_fixed (a := Sum.inl a) hfix₁₂
  have hstep₂₃ := sameCycle_mul_swap_self_of_fixed (a := Sum.inl b₁) hfix₂₃
  have hstep₃₄ := sameCycle_mul_swap_self_of_fixed (a := Sum.inl b₂) hfix₃₄
  have hfst_step : ∀ x, (e (σ₄ x)).fst = (e x).fst := by
    have h0 : ∀ x, (e (σ₀ x)).fst = (e x).fst := fun x ↦ by
      rcases x with d | ((_ | _) | (_ | _)) <;> [exact hρ.fst_apply d; rfl; rfl; rfl; rfl]
    have hsw : ∀ (f : Perm (H.Dart ⊕ (Bool ⊕ Bool))) (p q : H.Dart ⊕ (Bool ⊕ Bool)),
        (∀ x, (e (f x)).fst = (e x).fst) → (e p).fst = (e q).fst →
          ∀ x, (e ((f * Equiv.swap p q) x)).fst = (e x).fst := fun f p q hf hpq x ↦ by
      rw [Perm.mul_apply, hf]
      rcases eq_or_ne x p with rfl | hxp
      · rw [Equiv.swap_apply_left]; exact hpq.symm
      · rcases eq_or_ne x q with rfl | hxq
        · rw [Equiv.swap_apply_right]; exact hpq
        · rw [Equiv.swap_apply_of_ne_of_ne hxp hxq]
    have h1 := hsw σ₀ (Sum.inl a) (Sum.inr (Sum.inl false)) h0 ha
    have h2 := hsw σ₁ (Sum.inl a) (Sum.inr (Sum.inr false)) h1 ha
    have h3 := hsw σ₂ (Sum.inl b₁) (Sum.inr (Sum.inl true)) h2 hb₁
    exact hsw σ₃ (Sum.inl b₂) (Sum.inr (Sum.inr true)) h3 hb₂
  let ρ' : Perm G'.Dart := e.permCongr σ₄
  have hrot' : IsGraphRotation G' ρ' := fun d₁ d₂ ↦ by
    obtain ⟨x₁, rfl⟩ := e.surjective d₁
    obtain ⟨x₂, rfl⟩ := e.surjective d₂
    rw [sameCycle_permCongr_iff', Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    refine ⟨fun hsc ↦ sameCycle_of_step_eq (fun x ↦ (e x).fst) hfst_step hsc, fun hfst ↦ ?_⟩
    have hto_inl : ∀ x, ∃ d : H.Dart, (e x).fst = d.fst ∧ σ₄.SameCycle x (Sum.inl d) := by
      intro x
      rcases x with d | ((_ | _) | (_ | _))
      · exact ⟨d, rfl, SameCycle.refl _ _⟩
      · exact ⟨a, ha.symm, (hstep₃₄.1 _ _ (hstep₂₃.1 _ _ (hstep₁₂.1 _ _ hstep₀₁.2))).symm⟩
      · exact ⟨b₁, hb₁.symm, (hstep₃₄.1 _ _ hstep₂₃.2).symm⟩
      · exact ⟨a, ha.symm, (hstep₃₄.1 _ _ (hstep₂₃.1 _ _ hstep₁₂.2)).symm⟩
      · exact ⟨b₂, hb₂.symm, hstep₃₄.2.symm⟩
    obtain ⟨d₁', hd₁', hsc₁⟩ := hto_inl x₁
    obtain ⟨d₂', hd₂', hsc₂⟩ := hto_inl x₂
    have hσ₀_sc : σ₀.SameCycle (Sum.inl d₁') (Sum.inl d₂') :=
      (sameCycle_sumCongr_inl_iff' ρ 1 d₁' d₂').mpr
        ((hρ d₁' d₂').mpr (hd₁'.symm.trans (hfst.trans hd₂')))
    have hσ₄_sc : σ₄.SameCycle (Sum.inl d₁') (Sum.inl d₂') :=
      hstep₃₄.1 _ _ (hstep₂₃.1 _ _ (hstep₁₂.1 _ _ (hstep₀₁.1 _ _ hσ₀_sc)))
    exact (hsc₁.trans hσ₄_sc).trans hsc₂.symm
  refine ⟨ρ', hrot', ?_⟩
  have _ : Finite H.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have _ : Finite (H.Dart ⊕ (Bool ⊕ Bool)) := inferInstance
  have _ : Finite G'.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  rw [card_rotationFace_eq_orbitCount]
  let α' : Perm (H.Dart ⊕ (Bool ⊕ Bool)) :=
    Perm.sumCongr (dartSymmPerm H) (Perm.sumCongr (Equiv.swap false true) (Equiv.swap false true))
  have hα'_eq : e.permCongr α' = dartSymmPerm G' := by
    refine Equiv.ext fun x ↦ ?_
    obtain ⟨z, rfl⟩ := e.surjective x
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, dartSymmPerm_apply]
    rcases z with d | ((_ | _) | (_ | _)) <;> exact Dart.ext _ _ rfl
  let φ₀ := rotationFacePerm H ρ
  let φ₀' : Perm (H.Dart ⊕ (Bool ⊕ Bool)) :=
    Perm.sumCongr φ₀ (Perm.sumCongr (Equiv.swap false true) (Equiv.swap false true))
  let φ₁ : Perm (H.Dart ⊕ (Bool ⊕ Bool)) :=
    Equiv.swap (Sum.inl a) (Sum.inr (Sum.inl false)) * φ₀'
  let φ₂ : Perm (H.Dart ⊕ (Bool ⊕ Bool)) :=
    Equiv.swap (Sum.inl a) (Sum.inr (Sum.inr false)) * φ₁
  let φ₃ : Perm (H.Dart ⊕ (Bool ⊕ Bool)) :=
    Equiv.swap (Sum.inl b₁) (Sum.inr (Sum.inl true)) * φ₂
  let φ₄ : Perm (H.Dart ⊕ (Bool ⊕ Bool)) :=
    Equiv.swap (Sum.inl b₂) (Sum.inr (Sum.inr true)) * φ₃
  have hφ₀'_eq : σ₀⁻¹ * α' = φ₀' := Equiv.ext fun x ↦ by
    rcases x with d | ((_ | _) | (_ | _)) <;> rfl
  have hφ₄_eq : σ₄⁻¹ * α' = φ₄ := by
    have hinv : σ₄⁻¹ =
        Equiv.swap (Sum.inl b₂) (Sum.inr (Sum.inr true)) *
        Equiv.swap (Sum.inl b₁) (Sum.inr (Sum.inl true)) *
        Equiv.swap (Sum.inl a) (Sum.inr (Sum.inr false)) *
        Equiv.swap (Sum.inl a) (Sum.inr (Sum.inl false)) * σ₀⁻¹ := by
      simp only [σ₄, σ₃, σ₂, σ₁, mul_inv_rev, Equiv.swap_inv, mul_assoc]
    rw [hinv, mul_assoc _ σ₀⁻¹ α', hφ₀'_eq]
    simp only [φ₄, φ₃, φ₂, φ₁, mul_assoc]
  have hrot_conj : rotationFacePerm G' ρ' = e.permCongr φ₄ := by
    rw [rotationFacePerm_def, show ρ' = e.permCongr σ₄ from rfl, ← hα'_eq, ← hφ₄_eq]
    change (e.permCongrHom σ₄)⁻¹ * e.permCongrHom α' = e.permCongrHom (σ₄⁻¹ * α')
    rw [← map_inv, ← map_mul]
  rw [hrot_conj, Equiv.orbitCount_permCongr]
  have horb₀ : orbitCount φ₀ = 1 := by
    rw [← card_rotationFace_eq_orbitCount H ρ]; exact hF
  have horb₀' : orbitCount φ₀' = 3 := by
    simp only [φ₀', orbitCount_sumCongr, horb₀, orbitCount_swap_bool]
  have horb₁ : orbitCount φ₁ = 2 := by
    have hnot : ¬ φ₀'.SameCycle (Sum.inl a) (Sum.inr (Sum.inl false)) :=
      not_sameCycle_sumCongr_inl_inr' φ₀ _ a _
    have h := TauCeti.orbitCount_swap_mul_add_one_of_not_sameCycle hnot
    change orbitCount φ₁ + 1 = orbitCount φ₀' at h
    omega
  have horb₂ : orbitCount φ₂ = 1 := by
    have hnot : ¬ φ₁.SameCycle (Sum.inl a) (Sum.inr (Sum.inr false)) := by
      let Q : H.Dart ⊕ (Bool ⊕ Bool) → Prop := fun x ↦ ∃ y : Bool, x = Sum.inr (Sum.inr y)
      have hQ_step : ∀ x, Q x → Q (φ₁ x) := by
        rintro x ⟨y, rfl⟩
        have h0 : φ₀' (Sum.inr (Sum.inr y)) = Sum.inr (Sum.inr (Equiv.swap false true y)) := rfl
        refine ⟨Equiv.swap false true y, ?_⟩
        rw [show φ₁ (Sum.inr (Sum.inr y)) =
          Equiv.swap (Sum.inl a) (Sum.inr (Sum.inl false)) (φ₀' (Sum.inr (Sum.inr y))) from rfl,
          h0, Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]
      have hQm : ∀ m : ℕ, Q ((φ₁ ^ m) (Sum.inr (Sum.inr false))) := fun m ↦ by
        induction m with
        | zero => exact ⟨false, rfl⟩
        | succ m ih => rw [pow_succ', Perm.mul_apply]; exact hQ_step _ ih
      intro hsc
      obtain ⟨m, hm⟩ := exists_nat_pow_eq_of_sameCycle' φ₁ hsc.symm
      have hQ := hQm m
      rw [hm] at hQ
      obtain ⟨y, hy⟩ := hQ
      exact Sum.inl_ne_inr hy
    have h := TauCeti.orbitCount_swap_mul_add_one_of_not_sameCycle hnot
    change orbitCount φ₂ + 1 = orbitCount φ₁ at h
    omega
  have horb₃ : orbitCount φ₃ = 2 := by
    have hsc : φ₂.SameCycle (Sum.inl b₁) (Sum.inr (Sum.inl true)) :=
      TauCeti.orbitCount_le_one_iff.mp (by omega : orbitCount φ₂ ≤ 1) _ _
    have h := TauCeti.orbitCount_swap_mul_of_sameCycle Sum.inl_ne_inr hsc
    change orbitCount φ₃ = orbitCount φ₂ + 1 at h
    omega
  have hne_ab₁ : a ≠ b₁ := fun h ↦
    hvy₁ (ha.symm.trans ((congrArg (fun d : H.Dart ↦ d.fst) h).trans hb₁))
  have hnot₃ : ¬ φ₃.SameCycle (Sum.inl b₂) (Sum.inr (Sum.inr true)) := by
    let P : H.Dart ⊕ (Bool ⊕ Bool) → Prop := fun x ↦
      x = Sum.inr (Sum.inr true) ∨ x = Sum.inr (Sum.inr false) ∨
        x = Sum.inr (Sum.inl true) ∨ ∃ i < k₁, x = Sum.inl ((φ₀ ^ i) a)
    have hφ₂_inl : ∀ i < k₁, φ₂ (Sum.inl ((φ₀ ^ i) a)) = Sum.inl ((φ₀ ^ (i + 1)) a) := by
      intro i hik₁
      have hiN : i + 1 < Function.minimalPeriod φ₀ a := by dsimp only [φ₀]; omega
      have hne_a : (φ₀ ^ (i + 1)) a ≠ a := fun heq ↦
        Function.not_isPeriodicPt_of_pos_of_lt_minimalPeriod (Nat.succ_ne_zero i) hiN
          (by rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow]; exact heq)
      have h0 : φ₀' (Sum.inl ((φ₀ ^ i) a)) = Sum.inl ((φ₀ ^ (i + 1)) a) := by
        change Sum.inl (φ₀ ((φ₀ ^ i) a)) = _
        rw [← Perm.mul_apply, ← pow_succ']
      change Equiv.swap (Sum.inl a) (Sum.inr (Sum.inr false))
        (Equiv.swap (Sum.inl a) (Sum.inr (Sum.inl false)) (φ₀' (Sum.inl ((φ₀ ^ i) a)))) = _
      rw [h0, Equiv.swap_apply_of_ne_of_ne (fun h ↦ hne_a (Sum.inl.inj h)) Sum.inl_ne_inr,
        Equiv.swap_apply_of_ne_of_ne (fun h ↦ hne_a (Sum.inl.inj h)) Sum.inl_ne_inr]
    have hP_step : ∀ x, P x → P (φ₃ x) := by
      rintro x (rfl | rfl | rfl | ⟨i, hik₁, rfl⟩)
      · have hφ₂ : φ₂ (Sum.inr (Sum.inr true)) = Sum.inl a := by
          simp [φ₂, φ₁, φ₀', Perm.mul_apply, Equiv.swap_apply_def]
        have hφ₃ : φ₃ (Sum.inr (Sum.inr true)) = Sum.inl a := by
          change Equiv.swap (Sum.inl b₁) (Sum.inr (Sum.inl true)) (φ₂ (Sum.inr (Sum.inr true))) = _
          rw [hφ₂, Equiv.swap_apply_of_ne_of_ne (fun h ↦ hne_ab₁ (Sum.inl.inj h)) Sum.inl_ne_inr]
        rw [hφ₃]
        exact Or.inr (Or.inr (Or.inr ⟨0, hk₁_pos, rfl⟩))
      · have hφ₃ : φ₃ (Sum.inr (Sum.inr false)) = Sum.inr (Sum.inr true) := by
          simp [φ₃, φ₂, φ₁, φ₀', Perm.mul_apply, Equiv.swap_apply_def]
        rw [hφ₃]
        exact Or.inl rfl
      · have hφ₂ : φ₂ (Sum.inr (Sum.inl true)) = Sum.inr (Sum.inr false) := by
          simp [φ₂, φ₁, φ₀', Perm.mul_apply]
        have hφ₃ : φ₃ (Sum.inr (Sum.inl true)) = Sum.inr (Sum.inr false) := by
          change Equiv.swap (Sum.inl b₁) (Sum.inr (Sum.inl true)) (φ₂ (Sum.inr (Sum.inl true))) = _
          rw [hφ₂, Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (by simp)]
        rw [hφ₃]
        exact Or.inr (Or.inl rfl)
      · have hstep2 := hφ₂_inl i hik₁
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hik₁) with hi1 | hi1
        · have hb₁_eq : (φ₀ ^ (i + 1)) a = b₁ := by rw [← Nat.succ_eq_add_one, hi1]; exact hpow₁
          have hφ₃ : φ₃ (Sum.inl ((φ₀ ^ i) a)) = Sum.inr (Sum.inl true) := by
            change Equiv.swap (Sum.inl b₁) (Sum.inr (Sum.inl true)) (φ₂ (Sum.inl ((φ₀ ^ i) a))) = _
            rw [hstep2, hb₁_eq, Equiv.swap_apply_left]
          rw [hφ₃]
          exact Or.inr (Or.inr (Or.inl rfl))
        · have hne_b₁ : (φ₀ ^ (i + 1)) a ≠ b₁ := fun heq ↦ by
            have hinj := Function.iterate_injOn_Iio_minimalPeriod
              (show i + 1 < Function.minimalPeriod φ₀ a by dsimp only [φ₀]; omega)
              (show k₁ < Function.minimalPeriod φ₀ a by dsimp only [φ₀]; omega)
              (by simpa [Perm.coe_pow] using heq.trans hpow₁.symm)
            omega
          have hφ₃ : φ₃ (Sum.inl ((φ₀ ^ i) a)) = Sum.inl ((φ₀ ^ (i + 1)) a) := by
            change Equiv.swap (Sum.inl b₁) (Sum.inr (Sum.inl true))
              (φ₂ (Sum.inl ((φ₀ ^ i) a))) = _
            rw [hstep2,
              Equiv.swap_apply_of_ne_of_ne (fun h ↦ hne_b₁ (Sum.inl.inj h)) Sum.inl_ne_inr]
          rw [hφ₃]
          exact Or.inr (Or.inr (Or.inr ⟨i + 1, hi1, rfl⟩))
    have hPm : ∀ m : ℕ, P ((φ₃ ^ m) (Sum.inr (Sum.inr true))) := fun m ↦ by
      induction m with
      | zero => exact Or.inl rfl
      | succ m ih => rw [pow_succ', Perm.mul_apply]; exact hP_step _ ih
    intro hsc
    obtain ⟨m, hm⟩ := exists_nat_pow_eq_of_sameCycle' φ₃ hsc.symm
    have hP := hPm m
    rw [hm] at hP
    rcases hP with h | h | h | ⟨i, hik₁, hi_eq⟩
    · exact Sum.inl_ne_inr h
    · exact Sum.inl_ne_inr h
    · exact Sum.inl_ne_inr h
    · have hinj := Function.iterate_injOn_Iio_minimalPeriod
        (show k₂ < Function.minimalPeriod φ₀ a from hk₂_lt)
        (show i < Function.minimalPeriod φ₀ a by dsimp only [φ₀]; omega)
        (by simpa [Perm.coe_pow] using hpow₂.trans (Sum.inl.inj hi_eq))
      omega
  have h := TauCeti.orbitCount_swap_mul_add_one_of_not_sameCycle hnot₃
  change orbitCount φ₄ + 1 = orbitCount φ₃ at h
  omega

/-- Adjoining two non-edges sharing a vertex `v` to a graph admitting a one-face rotation system
preserves the existence of a one-face rotation system. -/
theorem exists_oneFace_rotation_sup_pair {V : Type u} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (hconn : H.Connected) [Nontrivial V]
    {ρ : Equiv.Perm H.Dart} (hρ : IsGraphRotation H ρ)
    (hF : Fintype.card (RotationFace H ρ) = 1)
    {v y₁ y₂ : V} (hvy₁ : v ≠ y₁) (hvy₂ : v ≠ y₂) (hy₁₂ : y₁ ≠ y₂)
    (hn₁ : ¬ H.Adj v y₁) (hn₂ : ¬ H.Adj v y₂) :
    ∃ ρ' : Equiv.Perm (H ⊔ SimpleGraph.fromEdgeSet {s(v, y₁), s(v, y₂)}).Dart,
      IsGraphRotation _ ρ' ∧ Fintype.card (RotationFace _ ρ') = 1 := by
  have _ : Finite H.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  obtain ⟨a, ha⟩ := exists_dart_fst_eq hconn v
  obtain ⟨b₁, hb₁⟩ := exists_dart_fst_eq hconn y₁
  obtain ⟨b₂, hb₂⟩ := exists_dart_fst_eq hconn y₂
  let φ₀ := rotationFacePerm H ρ
  let N := Function.minimalPeriod φ₀ a
  have hN_pos : 0 < N := Function.minimalPeriod_pos_of_mem_periodicPts
    (φ₀.injective.mem_periodicPts a)
  have hsc₁ : φ₀.SameCycle a b₁ :=
    (rotationFaceOf_eq_iff H ρ).mp (@Subsingleton.elim (RotationFace H ρ)
      (Fintype.card_le_one_iff_subsingleton.mp hF.le) _ _)
  have hsc₂ : φ₀.SameCycle a b₂ :=
    (rotationFaceOf_eq_iff H ρ).mp (@Subsingleton.elim (RotationFace H ρ)
      (Fintype.card_le_one_iff_subsingleton.mp hF.le) _ _)
  obtain ⟨m₁, hm₁⟩ := exists_nat_pow_eq_of_sameCycle' φ₀ hsc₁
  obtain ⟨m₂, hm₂⟩ := exists_nat_pow_eq_of_sameCycle' φ₀ hsc₂
  let k₁ := m₁ % N
  let k₂ := m₂ % N
  have hk₁_lt : k₁ < N := Nat.mod_lt m₁ hN_pos
  have hk₂_lt : k₂ < N := Nat.mod_lt m₂ hN_pos
  have hpow₁ : (φ₀ ^ k₁) a = b₁ := by
    rw [Perm.coe_pow, Function.iterate_mod_minimalPeriod_eq, ← Perm.coe_pow]; exact hm₁
  have hpow₂ : (φ₀ ^ k₂) a = b₂ := by
    rw [Perm.coe_pow, Function.iterate_mod_minimalPeriod_eq, ← Perm.coe_pow]; exact hm₂
  have hk₁_pos : 0 < k₁ := Nat.pos_of_ne_zero fun h0 ↦ by
    have heq : a = b₁ := by simpa [h0] using hpow₁
    exact hvy₁ (ha.symm.trans ((congrArg (fun d : H.Dart ↦ d.fst) heq).trans hb₁))
  have hk₂_pos : 0 < k₂ := Nat.pos_of_ne_zero fun h0 ↦ by
    have heq : a = b₂ := by simpa [h0] using hpow₂
    exact hvy₂ (ha.symm.trans ((congrArg (fun d : H.Dart ↦ d.fst) heq).trans hb₂))
  have hk_ne : k₁ ≠ k₂ := fun h ↦ by
    have heq : b₁ = b₂ := by rw [← hpow₁, ← hpow₂, h]
    exact hy₁₂ (hb₁.symm.trans ((congrArg (fun d : H.Dart ↦ d.fst) heq).trans hb₂))
  rcases lt_or_gt_of_ne hk_ne with h12 | h21
  · exact exists_oneFace_rotation_sup_pair_ordered hρ hF hvy₁ hvy₂ hy₁₂ hn₁ hn₂
      ha hb₁ hb₂ hk₁_pos h12 hk₂_lt hpow₁ hpow₂
  · obtain ⟨ρ', hrot', hcard'⟩ := exists_oneFace_rotation_sup_pair_ordered hρ hF hvy₂ hvy₁
      hy₁₂.symm hn₂ hn₁ ha hb₂ hb₁ hk₂_pos h21 hk₁_lt hpow₂ hpow₁
    let G₁ := H ⊔ SimpleGraph.fromEdgeSet {s(v, y₂), s(v, y₁)}
    let G₂ := H ⊔ SimpleGraph.fromEdgeSet {s(v, y₁), s(v, y₂)}
    have hGeq : G₁ = G₂ := by simp only [G₁, G₂, Set.pair_comm]
    let eG : G₁.Dart ≃ G₂.Dart :=
      { toFun := fun d ↦ ⟨d.toProd, by rw [← hGeq]; exact d.adj⟩
        invFun := fun d ↦ ⟨d.toProd, by rw [hGeq]; exact d.adj⟩
        left_inv := fun d ↦ Dart.ext _ _ rfl
        right_inv := fun d ↦ Dart.ext _ _ rfl }
    refine ⟨eG.permCongr ρ', fun d₁ d₂ ↦ ?_, ?_⟩
    · obtain ⟨x₁, rfl⟩ := eG.surjective d₁
      obtain ⟨x₂, rfl⟩ := eG.surjective d₂
      rw [sameCycle_permCongr_iff', Equiv.symm_apply_apply, Equiv.symm_apply_apply, hrot']
      rfl
    · have _ : Finite G₁.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
      have _ : Finite G₂.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
      rw [card_rotationFace_eq_orbitCount] at hcard' ⊢
      have hα_eq : eG.permCongr (dartSymmPerm G₁) = dartSymmPerm G₂ := Equiv.ext fun d ↦ by
        obtain ⟨x, rfl⟩ := eG.surjective d
        rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, dartSymmPerm_apply, dartSymmPerm_apply]
        exact Dart.ext _ _ rfl
      have hconj : rotationFacePerm G₂ (eG.permCongr ρ') =
          eG.permCongr (rotationFacePerm G₁ ρ') := by
        rw [rotationFacePerm_def, rotationFacePerm_def, ← hα_eq]
        change (eG.permCongrHom ρ')⁻¹ * eG.permCongrHom (dartSymmPerm G₁) =
          eG.permCongrHom (ρ'⁻¹ * dartSymmPerm G₁)
        rw [← map_inv, ← map_mul]
      rw [hconj, Equiv.orbitCount_permCongr]
      exact hcard'

/-- Adjoining a single non-edge to a graph admitting a one-face rotation system yields a
rotation system with at most two faces. -/
theorem exists_twoFace_rotation_sup_edge {V : Type u} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (hconn : H.Connected) [Nontrivial V]
    {ρ : Equiv.Perm H.Dart} (hρ : IsGraphRotation H ρ)
    (hF : Fintype.card (RotationFace H ρ) = 1)
    {v y : V} (hvy : v ≠ y) (hn : ¬ H.Adj v y) :
    ∃ ρ' : Equiv.Perm (H ⊔ SimpleGraph.edge v y).Dart,
      IsGraphRotation _ ρ' ∧ Fintype.card (RotationFace _ ρ') ≤ 2 := by
  let G' := H ⊔ SimpleGraph.edge v y
  have hG'_adj : ∀ a b : V, G'.Adj a b ↔ H.Adj a b ∨ (a = v ∧ b = y ∨ a = y ∧ b = v) :=
    fun a b ↦ by
      simp only [G', sup_adj, edge_adj]
      refine or_congr_right ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hvy; exact hvy.symm]
  let e : H.Dart ⊕ Bool ≃ G'.Dart :=
    { toFun := Sum.elim (fun d ↦ ⟨(d.fst, d.snd), Or.inl d.adj⟩)
        (fun b ↦ if b then ⟨(y, v), (hG'_adj y v).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
          else ⟨(v, y), (hG'_adj v y).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩)
      invFun := fun d ↦
        if h1 : d.fst = v ∧ d.snd = y then Sum.inr false
        else if h2 : d.fst = y ∧ d.snd = v then Sum.inr true
        else Sum.inl ⟨(d.fst, d.snd), by
          rcases (hG'_adj d.fst d.snd).mp d.adj with h | (h | h)
          · exact h
          · exact False.elim (h1 h)
          · exact False.elim (h2 h)⟩
      left_inv := fun x ↦ by
        rcases x with d | (_ | _)
        · have h1 : ¬ (d.fst = v ∧ d.snd = y) := fun ⟨h1, h2⟩ ↦
            hn (by rw [← h1, ← h2]; exact d.adj)
          have h2 : ¬ (d.fst = y ∧ d.snd = v) := fun ⟨h1, h2⟩ ↦
            hn (by rw [← h1, ← h2]; exact d.adj.symm)
          simp [h1, h2]
        · simp
        · simp [hvy.symm]
      right_inv := fun d ↦ by
        dsimp only; split_ifs with h1 h2
        · exact Dart.ext _ _ (Prod.ext h1.1.symm h1.2.symm)
        · exact Dart.ext _ _ (Prod.ext h2.1.symm h2.2.symm)
        · exact Dart.ext _ _ rfl }
  obtain ⟨a, ha⟩ := exists_dart_fst_eq hconn v
  obtain ⟨b, hb⟩ := exists_dart_fst_eq hconn y
  let σ₀ : Perm (H.Dart ⊕ Bool) := Perm.sumCongr ρ 1
  let σ₁ : Perm (H.Dart ⊕ Bool) := σ₀ * Equiv.swap (Sum.inl a) (Sum.inr false)
  let σ₂ : Perm (H.Dart ⊕ Bool) := σ₁ * Equiv.swap (Sum.inl b) (Sum.inr true)
  have hfix₀₁ : σ₀ (Sum.inr false) = Sum.inr false := rfl
  have hfix₁₂ : σ₁ (Sum.inr true) = Sum.inr true := by
    simp [σ₁, σ₀, Equiv.swap_apply_of_ne_of_ne]
  have hstep₀₁ := sameCycle_mul_swap_self_of_fixed (a := Sum.inl a) hfix₀₁
  have hstep₁₂ := sameCycle_mul_swap_self_of_fixed (a := Sum.inl b) hfix₁₂
  have hfst_step : ∀ x, (e (σ₂ x)).fst = (e x).fst := by
    have h0 : ∀ x, (e (σ₀ x)).fst = (e x).fst := fun x ↦ by
      rcases x with d | (_ | _) <;> [exact hρ.fst_apply d; rfl; rfl]
    have h1 : ∀ x, (e (σ₁ x)).fst = (e x).fst := fun x ↦ by
      rw [show σ₁ x = σ₀ (Equiv.swap (Sum.inl a) (Sum.inr false) x) from rfl, h0]
      rcases eq_or_ne x (Sum.inl a) with rfl | hxa
      · rw [Equiv.swap_apply_left]; exact ha.symm
      · rcases eq_or_ne x (Sum.inr false) with rfl | hxf
        · rw [Equiv.swap_apply_right]; exact ha
        · rw [Equiv.swap_apply_of_ne_of_ne hxa hxf]
    intro x
    rw [show σ₂ x = σ₁ (Equiv.swap (Sum.inl b) (Sum.inr true) x) from rfl, h1]
    rcases eq_or_ne x (Sum.inl b) with rfl | hxb
    · rw [Equiv.swap_apply_left]; exact hb.symm
    · rcases eq_or_ne x (Sum.inr true) with rfl | hxt
      · rw [Equiv.swap_apply_right]; exact hb
      · rw [Equiv.swap_apply_of_ne_of_ne hxb hxt]
  let ρ' : Perm G'.Dart := e.permCongr σ₂
  have hrot' : IsGraphRotation G' ρ' := fun d₁ d₂ ↦ by
    obtain ⟨x₁, rfl⟩ := e.surjective d₁
    obtain ⟨x₂, rfl⟩ := e.surjective d₂
    rw [sameCycle_permCongr_iff', Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    refine ⟨fun hsc ↦ sameCycle_of_step_eq (fun x ↦ (e x).fst) hfst_step hsc, fun hfst ↦ ?_⟩
    have hto_inl : ∀ x, ∃ d : H.Dart, (e x).fst = d.fst ∧ σ₂.SameCycle x (Sum.inl d) := by
      intro x
      rcases x with d | (_ | _)
      · exact ⟨d, rfl, SameCycle.refl _ _⟩
      · exact ⟨a, ha.symm, (hstep₁₂.1 _ _ hstep₀₁.2).symm⟩
      · exact ⟨b, hb.symm, hstep₁₂.2.symm⟩
    obtain ⟨d₁', hd₁', hsc₁⟩ := hto_inl x₁
    obtain ⟨d₂', hd₂', hsc₂⟩ := hto_inl x₂
    have hσ₀_sc : σ₀.SameCycle (Sum.inl d₁') (Sum.inl d₂') :=
      (sameCycle_sumCongr_inl_iff' ρ 1 d₁' d₂').mpr
        ((hρ d₁' d₂').mpr (hd₁'.symm.trans (hfst.trans hd₂')))
    have hσ₂_sc : σ₂.SameCycle (Sum.inl d₁') (Sum.inl d₂') :=
      hstep₁₂.1 _ _ (hstep₀₁.1 _ _ hσ₀_sc)
    exact (hsc₁.trans hσ₂_sc).trans hsc₂.symm
  refine ⟨ρ', hrot', ?_⟩
  have _ : Finite H.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have _ : Finite (H.Dart ⊕ Bool) := inferInstance
  have _ : Finite G'.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  rw [card_rotationFace_eq_orbitCount]
  let α' : Perm (H.Dart ⊕ Bool) := Perm.sumCongr (dartSymmPerm H) (Equiv.swap false true)
  have hα'_eq : e.permCongr α' = dartSymmPerm G' := by
    refine Equiv.ext fun x ↦ ?_
    obtain ⟨z, rfl⟩ := e.surjective x
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, dartSymmPerm_apply]
    rcases z with d | (_ | _) <;> exact Dart.ext _ _ rfl
  let φ₀ := rotationFacePerm H ρ
  let φ₀' : Perm (H.Dart ⊕ Bool) := Perm.sumCongr φ₀ (Equiv.swap false true)
  let φ₁ : Perm (H.Dart ⊕ Bool) := Equiv.swap (Sum.inl a) (Sum.inr false) * φ₀'
  let φ₂ : Perm (H.Dart ⊕ Bool) := Equiv.swap (Sum.inl b) (Sum.inr true) * φ₁
  have hφ₀'_eq : σ₀⁻¹ * α' = φ₀' := Equiv.ext fun x ↦ by
    rcases x with d | (_ | _) <;> rfl
  have hφ₂_eq : σ₂⁻¹ * α' = φ₂ := by
    have hinv : σ₂⁻¹ =
        Equiv.swap (Sum.inl b) (Sum.inr true) *
        Equiv.swap (Sum.inl a) (Sum.inr false) * σ₀⁻¹ := by
      simp only [σ₂, σ₁, mul_inv_rev, Equiv.swap_inv, mul_assoc]
    rw [hinv, mul_assoc _ σ₀⁻¹ α', hφ₀'_eq]
    simp only [φ₂, φ₁, mul_assoc]
  have hrot_conj : rotationFacePerm G' ρ' = e.permCongr φ₂ := by
    rw [rotationFacePerm_def, show ρ' = e.permCongr σ₂ from rfl, ← hα'_eq, ← hφ₂_eq]
    change (e.permCongrHom σ₂)⁻¹ * e.permCongrHom α' = e.permCongrHom (σ₂⁻¹ * α')
    rw [← map_inv, ← map_mul]
  rw [hrot_conj, Equiv.orbitCount_permCongr]
  have horb₀ : orbitCount φ₀ = 1 := by
    rw [← card_rotationFace_eq_orbitCount H ρ]; exact hF
  have horb₀' : orbitCount φ₀' = 2 := by
    simp only [φ₀', orbitCount_sumCongr, horb₀, orbitCount_swap_bool]
  have horb₁ : orbitCount φ₁ = 1 := by
    have hnot : ¬ φ₀'.SameCycle (Sum.inl a) (Sum.inr false) :=
      not_sameCycle_sumCongr_inl_inr' φ₀ _ a _
    have h := TauCeti.orbitCount_swap_mul_add_one_of_not_sameCycle hnot
    change orbitCount φ₁ + 1 = orbitCount φ₀' at h
    omega
  have hsc : φ₁.SameCycle (Sum.inl b) (Sum.inr true) :=
    TauCeti.orbitCount_le_one_iff.mp (by omega : orbitCount φ₁ ≤ 1) _ _
  have h := TauCeti.orbitCount_swap_mul_of_sameCycle Sum.inl_ne_inr hsc
  change orbitCount φ₂ = orbitCount φ₁ + 1 at h
  omega

end FacialSplicing

/-! ### 3. Edge-Pairing and Xuong's Connected-Cotree Theorem -/

section EdgePairingAndXuong

private def pairUp {α : Type*} : List α → List (α × α) × Option α
  | [] => ([], none)
  | [a] => ([], some a)
  | a :: b :: xs =>
    let res := pairUp xs
    ((a, b) :: res.1, res.2)

private lemma pairUp_flatMap {α : Type*} (xs : List α) :
    (pairUp xs).1.flatMap (fun p ↦ [p.1, p.2]) ++ (pairUp xs).2.toList = xs := by
  match xs with
  | [] => rfl
  | [_] => rfl
  | a :: b :: xs =>
    simp only [pairUp, List.flatMap_cons, List.cons_append]
    congr 2
    exact pairUp_flatMap xs

private lemma pairUp_mem {α : Type*} {xs : List α} {p : α × α} (hp : p ∈ (pairUp xs).1) :
    p.1 ∈ xs ∧ p.2 ∈ xs := by
  have hsub := pairUp_flatMap xs
  have h1 : p.1 ∈ (pairUp xs).1.flatMap (fun q ↦ [q.1, q.2]) ++ (pairUp xs).2.toList :=
    List.mem_append.mpr (Or.inl (List.mem_flatMap.mpr ⟨p, hp, by simp⟩))
  have h2 : p.2 ∈ (pairUp xs).1.flatMap (fun q ↦ [q.1, q.2]) ++ (pairUp xs).2.toList :=
    List.mem_append.mpr (Or.inl (List.mem_flatMap.mpr ⟨p, hp, by simp⟩))
  rw [hsub] at h1 h2
  exact ⟨h1, h2⟩

private lemma pairUp_fst_snd_ne {α : Type*} {xs : List α} (hnd : xs.Nodup) {p : α × α}
    (hp : p ∈ (pairUp xs).1) : p.1 ≠ p.2 := by
  match xs with
  | [] => simp [pairUp] at hp
  | [_] => simp [pairUp] at hp
  | a :: b :: rest =>
    simp only [pairUp, List.mem_cons] at hp
    rcases hp with rfl | hp'
    · exact fun h ↦ (List.nodup_cons.mp hnd).1 ((show a = b from h) ▸ List.mem_cons_self)
    · exact pairUp_fst_snd_ne (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2 hp'

private lemma pairUp_snd_eq_none {α : Type*} {xs : List α} (heven : xs.length % 2 = 0) :
    (pairUp xs).2 = none := by
  match xs with
  | [] => rfl
  | [_] => simp at heven
  | _ :: _ :: rest =>
    simp only [pairUp]
    exact pairUp_snd_eq_none (by simp only [List.length_cons] at heven; omega)

private lemma mem_sym2_eq_or_eq {V : Type*} {a b x : V} {e : Sym2 V}
    (ha : a ∈ e) (hb : b ∈ e) (hab : a ≠ b) (hx : x ∈ e) : x = a ∨ x = b := by
  induction e using Sym2.ind with | _ u v =>
  simp only [Sym2.mem_iff] at ha hb hx
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    first | exact (hab rfl).elim | exact hx | exact hx.symm

private lemma exists_edge_pairing_aux {V : Type u} [Fintype V] [DecidableEq V]
    (C : SimpleGraph V) [DecidableRel C.Adj] {T : SimpleGraph V} (hTC : T ≤ C) (hT : T.IsTree) :
    ∀ (n : ℕ) (U : Finset V), U.card = n + 1 → (T.induce (U : Set V)).IsTree →
      ∀ (extra : V → List (Sym2 V)),
        (∀ u ∈ U, (extra u).Nodup) →
        (∀ u ∈ U, ∀ e ∈ extra u, e ∈ C.edgeFinset ∧ u ∈ e ∧ ∃ z ∉ U, z ∈ e) →
        ∃ (L : List (Sym2 V × Sym2 V)) (r : Option (Sym2 V)),
          (∀ p ∈ L, p.1 ∈ C.edgeFinset ∧ p.2 ∈ C.edgeFinset ∧ p.1 ≠ p.2 ∧
            ∃ v : V, v ∈ p.1 ∧ v ∈ p.2) ∧
          (∀ e, r = some e → e ∈ C.edgeFinset) ∧
          (L.flatMap (fun p ↦ [p.1, p.2]) ++ r.toList).Nodup ∧
          (L.flatMap (fun p ↦ [p.1, p.2]) ++ r.toList).toFinset =
            C.edgeFinset.filter (fun e ↦ ∀ x ∈ e, x ∈ U) ∪
              U.biUnion (fun u ↦ (extra u).toFinset) := by
  intro n
  induction n with
  | zero =>
    intro U hUcard hTU extra hextra_nd hextra_mem
    obtain ⟨r₀, rfl⟩ := Finset.card_eq_one.mp hUcard
    refine ⟨(pairUp (extra r₀)).1, (pairUp (extra r₀)).2, ?_, ?_, ?_, ?_⟩
    · intro p hp
      have hpm := pairUp_mem hp
      have hne := pairUp_fst_snd_ne (hextra_nd r₀ (Finset.mem_singleton_self r₀)) hp
      have h1 := hextra_mem r₀ (Finset.mem_singleton_self r₀) p.1 hpm.1
      have h2 := hextra_mem r₀ (Finset.mem_singleton_self r₀) p.2 hpm.2
      exact ⟨h1.1, h2.1, hne, r₀, h1.2.1, h2.2.1⟩
    · intro e he
      have hm : e ∈ (pairUp (extra r₀)).1.flatMap (fun p ↦ [p.1, p.2]) ++
          (pairUp (extra r₀)).2.toList :=
        List.mem_append.mpr (Or.inr (by simp [he]))
      rw [pairUp_flatMap] at hm
      exact (hextra_mem r₀ (Finset.mem_singleton_self r₀) e hm).1
    · rw [pairUp_flatMap]
      exact hextra_nd r₀ (Finset.mem_singleton_self r₀)
    · rw [pairUp_flatMap]
      ext e
      simp only [List.mem_toFinset, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion,
        Finset.mem_singleton, exists_eq_left]
      refine ⟨fun h ↦ Or.inr h, ?_⟩
      rintro (⟨heC, heU⟩ | h)
      · exfalso
        induction e using Sym2.ind with | _ a b =>
        have hab : a ≠ b := ((mem_edgeFinset.mp heC) : C.Adj a b).ne
        exact hab ((heU a (Sym2.mem_mk_left _ _)).trans (heU b (Sym2.mem_mk_right _ _)).symm)
      · exact h
  | succ n ih =>
    intro U hUcard hTU extra hextra_nd hextra_mem
    let _ : DecidableRel T.Adj := Classical.decRel T.Adj
    have hcard_pos : 1 < Fintype.card ↥U := by rw [Fintype.card_coe]; omega
    have _ : Nontrivial ↥U := Fintype.one_lt_card_iff_nontrivial.mp hcard_pos
    obtain ⟨v₀, hv₀_deg⟩ := hTU.exists_vert_degree_one_of_nontrivial
    obtain ⟨w₀, hadj_vw, -⟩ := (degree_eq_one_iff_existsUnique_adj (G := T.induce (U : Set V))).mp
      hv₀_deg
    let v : V := v₀.val
    let w : V := w₀.val
    have hvU : v ∈ U := v₀.property
    have hwU : w ∈ U := w₀.property
    have hvw : v ≠ w := fun h ↦ hadj_vw.ne (Subtype.ext h)
    have hT_vw : T.Adj v w := hadj_vw
    let e_v : Sym2 V := s(v, w)
    have he_v_mem : e_v ∈ C.edgeFinset := mem_edgeFinset.mpr (hTC hT_vw)
    let U' : Finset V := U.erase v
    have hU'card : U'.card = n + 1 := by
      rw [Finset.card_erase_of_mem hvU, hUcard]; omega
    have hwU' : w ∈ U' := Finset.mem_erase.mpr ⟨hvw.symm, hwU⟩
    have hTU' : (T.induce (U' : Set V)).IsTree := by
      have hconn_compl := hTU.connected.induce_compl_singleton_of_degree_eq_one hv₀_deg
      let φ : (T.induce (U : Set V)).induce {v₀}ᶜ ≃g T.induce (U' : Set V) :=
        { toFun := fun x ↦ ⟨x.val.val, Finset.mem_erase.mpr
            ⟨fun h ↦ x.property (Subtype.ext h), x.val.property⟩⟩
          invFun := fun y ↦ ⟨⟨y.val, Finset.erase_subset v U y.property⟩,
            fun h ↦ (Finset.mem_erase.mp y.property).1 (congrArg Subtype.val h)⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_rel_iff' := Iff.rfl }
      exact ⟨(φ.connected_iff).mp hconn_compl, hT.isAcyclic.induce (U' : Set V)⟩
    let E_rem (S : Finset V) : Finset (Sym2 V) := C.edgeFinset.filter (fun e ↦ ∀ x ∈ e, x ∈ S)
    let E_v_other : Finset (Sym2 V) := ((E_rem U).filter (fun e ↦ v ∈ e)).erase e_v
    let bag_v : List (Sym2 V) := E_v_other.toList ++ extra v
    have he_v_not_extra : ∀ u ∈ U, e_v ∉ extra u := by
      intro u hu hmem
      obtain ⟨_, _, z, hzU, hze⟩ := hextra_mem u hu e_v hmem
      rcases Sym2.mem_iff.mp hze with rfl | rfl
      · exact hzU hvU
      · exact hzU hwU
    have he_v_not_bag : e_v ∉ bag_v := by
      simp only [bag_v, List.mem_append, Finset.mem_toList]
      rintro (h | h)
      · exact Finset.notMem_erase e_v _ h
      · exact he_v_not_extra v hvU h
    have hbag_nd : bag_v.Nodup := by
      refine List.nodup_append.mpr
        ⟨E_v_other.nodup_toList, hextra_nd v hvU, fun e he1 e' he2 heq ↦ ?_⟩
      subst heq
      have heU : ∀ x ∈ e, x ∈ U :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_of_mem_erase
          (Finset.mem_toList.mp he1))).1).2
      obtain ⟨_, _, z, hzU, hze⟩ := hextra_mem v hvU e he2
      exact hzU (heU z hze)
    have hextra_no_v : ∀ u ∈ U', ∀ e ∈ extra u, v ∉ e := by
      intro u hu' e he hve
      have huU : u ∈ U := Finset.erase_subset v U hu'
      have huv : u ≠ v := (Finset.mem_erase.mp hu').1
      obtain ⟨_, hue, z, hzU, hze⟩ := hextra_mem u huU e he
      have hzu : z ≠ u := fun h ↦ hzU (h ▸ huU)
      rcases mem_sym2_eq_or_eq hue hze hzu.symm hve with rfl | rfl
      · exact huv rfl
      · exact hzU hvU
    let xs : List (Sym2 V) := if bag_v.length % 2 = 0 then bag_v else e_v :: bag_v
    let extra' : V → List (Sym2 V) := fun u ↦
      if bag_v.length % 2 = 0 ∧ u = w then e_v :: extra w else extra u
    have hxs_even : xs.length % 2 = 0 := by
      dsimp only [xs]; split_ifs with h
      · exact h
      · simp only [List.length_cons]; omega
    have hxs_nd : xs.Nodup := by
      dsimp only [xs]; split_ifs
      · exact hbag_nd
      · exact List.nodup_cons.mpr ⟨he_v_not_bag, hbag_nd⟩
    have hxs_mem : ∀ e ∈ xs, e ∈ C.edgeFinset ∧ v ∈ e := by
      intro e he
      have he_or : e = e_v ∨ e ∈ bag_v := by
        dsimp only [xs] at he; split_ifs at he
        · exact Or.inr he
        · exact List.mem_cons.mp he
      rcases he_or with rfl | he_bag
      · exact ⟨he_v_mem, Sym2.mem_mk_left _ _⟩
      · simp only [bag_v, List.mem_append, Finset.mem_toList] at he_bag
        rcases he_bag with h | h
        · have h1 := Finset.mem_filter.mp (Finset.mem_of_mem_erase h)
          exact ⟨(Finset.mem_filter.mp h1.1).1, h1.2⟩
        · have h1 := hextra_mem v hvU e h
          exact ⟨h1.1, h1.2.1⟩
    have hextra'_nd : ∀ u ∈ U', (extra' u).Nodup := by
      intro u hu'
      dsimp only [extra']; split_ifs with h
      · exact List.nodup_cons.mpr ⟨he_v_not_extra w hwU, hextra_nd w hwU⟩
      · exact hextra_nd u (Finset.erase_subset v U hu')
    have hextra'_mem : ∀ u ∈ U', ∀ e ∈ extra' u,
        e ∈ C.edgeFinset ∧ u ∈ e ∧ ∃ z ∉ U', z ∈ e := by
      intro u hu' e he
      dsimp only [extra'] at he
      split_ifs at he with h
      · rcases List.mem_cons.mp he with rfl | he'
        · exact ⟨he_v_mem, h.2 ▸ Sym2.mem_mk_right _ _, v, Finset.notMem_erase v U,
            Sym2.mem_mk_left _ _⟩
        · obtain ⟨hC, hu, z, hzU, hze⟩ := hextra_mem w hwU e he'
          exact ⟨hC, h.2 ▸ hu, z, fun hzU' ↦ hzU (Finset.erase_subset v U hzU'), hze⟩
      · obtain ⟨hC, hu, z, hzU, hze⟩ := hextra_mem u (Finset.erase_subset v U hu') e he
        exact ⟨hC, hu, z, fun hzU' ↦ hzU (Finset.erase_subset v U hzU'), hze⟩
    obtain ⟨L_rec, r, hL_rec, hr_rec, hnd_rec, hfin_rec⟩ :=
      ih U' hU'card hTU' extra' hextra'_nd hextra'_mem
    let L_v := (pairUp xs).1
    have hL_v_flat : L_v.flatMap (fun p ↦ [p.1, p.2]) = xs := by
      have h := pairUp_flatMap xs
      rw [pairUp_snd_eq_none hxs_even] at h
      simpa [L_v] using h
    refine ⟨L_v ++ L_rec, r, ?_, hr_rec, ?_, ?_⟩
    · intro p hp
      rcases List.mem_append.mp hp with hpv | hpr
      · have hpm := pairUp_mem hpv
        have hne := pairUp_fst_snd_ne hxs_nd hpv
        exact ⟨(hxs_mem p.1 hpm.1).1, (hxs_mem p.2 hpm.2).1, hne, v,
          (hxs_mem p.1 hpm.1).2, (hxs_mem p.2 hpm.2).2⟩
      · exact hL_rec p hpr
    · rw [List.flatMap_append, List.append_assoc, hL_v_flat]
      refine List.nodup_append.mpr ⟨hxs_nd, hnd_rec, fun e he1 e' he2 heq ↦ ?_⟩
      subst heq
      have he_fin : e ∈ (L_rec.flatMap (fun p ↦ [p.1, p.2]) ++ r.toList).toFinset :=
        List.mem_toFinset.mpr he2
      rw [hfin_rec] at he_fin
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion,
        List.mem_toFinset] at he_fin
      rcases he_fin with ⟨_, heU'⟩ | ⟨u, hu', he_ex⟩
      · exact Finset.notMem_erase v U (heU' v (hxs_mem e he1).2)
      · dsimp only [extra'] at he_ex
        split_ifs at he_ex with hcond
        · rcases hcond with ⟨hcond1, rfl⟩
          rcases List.mem_cons.mp he_ex with rfl | he_w
          · simp only [xs, hcond1, ↓reduceIte] at he1
            exact he_v_not_bag he1
          · exact hextra_no_v w hu' e he_w (hxs_mem e he1).2
        · exact hextra_no_v u hu' e he_ex (hxs_mem e he1).2
    · rw [List.flatMap_append, List.append_assoc, hL_v_flat, List.toFinset_append, hfin_rec]
      ext e
      simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · rintro (he1 | (⟨heC, heU'⟩ | ⟨u, hu', he_ex⟩))
        · have he_or : e = e_v ∨ e ∈ bag_v := by
            dsimp only [xs] at he1; split_ifs at he1
            · exact Or.inr he1
            · exact List.mem_cons.mp he1
          rcases he_or with rfl | he_bag
          · exact Or.inl ⟨he_v_mem, fun x hx ↦ by
              rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption⟩
          · simp only [bag_v, List.mem_append, Finset.mem_toList] at he_bag
            rcases he_bag with h | h
            · exact Or.inl (Finset.mem_filter.mp (Finset.mem_filter.mp
                (Finset.mem_of_mem_erase h)).1)
            · exact Or.inr ⟨v, hvU, h⟩
        · exact Or.inl ⟨heC, fun x hx ↦ Finset.erase_subset v U (heU' x hx)⟩
        · dsimp only [extra'] at he_ex
          split_ifs at he_ex with hcond
          · rcases List.mem_cons.mp he_ex with rfl | he_w
            · exact Or.inl ⟨he_v_mem, fun x hx ↦ by
                rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption⟩
            · exact Or.inr ⟨u, Finset.erase_subset v U hu', hcond.2 ▸ he_w⟩
          · exact Or.inr ⟨u, Finset.erase_subset v U hu', he_ex⟩
      · rintro (⟨heC, heU⟩ | ⟨u, huU, he_ex⟩)
        · by_cases hve : v ∈ e
          · by_cases hev : e = e_v
            · subst hev
              by_cases heven : bag_v.length % 2 = 0
              · refine Or.inr (Or.inr ⟨w, hwU', ?_⟩)
                simp [extra', heven]
              · refine Or.inl ?_
                simp [xs, heven]
            · refine Or.inl ?_
              have hmem_other : e ∈ E_v_other :=
                Finset.mem_erase.mpr
                  ⟨hev, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨heC, heU⟩, hve⟩⟩
              have hmem_bag : e ∈ bag_v :=
                List.mem_append.mpr (Or.inl (Finset.mem_toList.mpr hmem_other))
              dsimp only [xs]; split_ifs
              · exact hmem_bag
              · exact List.mem_cons_of_mem _ hmem_bag
          · refine Or.inr (Or.inl ⟨heC, fun x hx ↦ Finset.mem_erase.mpr ⟨?_, heU x hx⟩⟩)
            rintro rfl; exact hve hx
        · by_cases huv : u = v
          · subst huv
            have hmem_bag : e ∈ bag_v := List.mem_append.mpr (Or.inr he_ex)
            refine Or.inl ?_
            dsimp only [xs]; split_ifs
            · exact hmem_bag
            · exact List.mem_cons_of_mem _ hmem_bag
          · refine Or.inr (Or.inr ⟨u, Finset.mem_erase.mpr ⟨huv, huU⟩, ?_⟩)
            dsimp only [extra']; split_ifs with hcond
            · exact hcond.2 ▸ List.mem_cons_of_mem _ he_ex
            · exact he_ex

/-- **Adjacent edge-pairing of connected graphs**: every finite connected simple graph admits a
partition of its edge set into pairs of distinct adjacent edges together with at most one leftover
edge. -/
theorem exists_edge_pairing_of_connected {V : Type u} [Fintype V] [DecidableEq V]
    (C : SimpleGraph V) [DecidableRel C.Adj] (hC : C.Connected) :
    ∃ (L : List (Sym2 V × Sym2 V)) (r : Option (Sym2 V)),
      (∀ p ∈ L, p.1 ∈ C.edgeFinset ∧ p.2 ∈ C.edgeFinset ∧ p.1 ≠ p.2 ∧
        ∃ v : V, v ∈ p.1 ∧ v ∈ p.2) ∧
      (∀ e, r = some e → e ∈ C.edgeFinset) ∧
      (L.flatMap (fun p ↦ [p.1, p.2]) ++ r.toList).Nodup ∧
      (L.flatMap (fun p ↦ [p.1, p.2]) ++ r.toList).toFinset = C.edgeFinset := by
  obtain ⟨T, hTC, hT⟩ := hC.exists_isTree_le
  have hpos : 0 < (Finset.univ : Finset V).card := Finset.card_pos.mpr ⟨hC.nonempty.some,
    Finset.mem_univ _⟩
  let φ : T.induce ((Finset.univ : Finset V) : Set V) ≃g T :=
    { toFun := Subtype.val
      invFun := fun v ↦ ⟨v, Finset.mem_univ v⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  have hTU : (T.induce ((Finset.univ : Finset V) : Set V)).IsTree := (φ.isTree_iff).mpr hT
  obtain ⟨L, r, hL, hr, hnd, hfin⟩ := exists_edge_pairing_aux C hTC hT
    ((Finset.univ : Finset V).card - 1) Finset.univ (by omega) hTU (fun _ ↦ [])
    (fun _ _ ↦ List.nodup_nil) (fun _ _ _ h ↦ (List.not_mem_nil h).elim)
  refine ⟨L, r, hL, hr, hnd, ?_⟩
  rw [hfin]
  ext e
  simp

private lemma induce_reachable_connected {V : Type u} (G : SimpleGraph V) (r : V) :
    (G.induce {x : V | G.Reachable r x}).Connected := by
  classical
  let S : Set V := {x : V | G.Reachable r x}
  have _ : Nonempty ↥S := ⟨⟨r, Reachable.refl r⟩⟩
  have hreach : ∀ {x : V} (hx : x ∈ S), (G.induce S).Reachable ⟨r, Reachable.refl r⟩ ⟨x, hx⟩ :=
    fun hx ↦ let ⟨p⟩ := hx; ⟨p.induce S fun z hz ↦ (p.takeUntil z hz).reachable⟩
  exact ⟨fun ⟨_, hu⟩ ⟨_, hv⟩ ↦ (hreach hu).symm.trans (hreach hv)⟩

private lemma isUpperEmbeddable_of_edgePairingList {V : Type u} [Finite V] [Nontrivial V]
    {G : SimpleGraph V} (r_opt : Option (Sym2 V))
    (hr_G : ∀ e, r_opt = some e → e ∈ G.edgeSet) :
    ∀ (L' : List (Sym2 V × Sym2 V)) (H : SimpleGraph V),
      H.Connected → H ≤ G →
      (∃ ρ : Equiv.Perm H.Dart, IsGraphRotation H ρ ∧ Nat.card (RotationFace H ρ) = 1) →
      (∀ p ∈ L', p.1 ∈ G.edgeSet ∧ p.2 ∈ G.edgeSet ∧ p.1 ≠ p.2 ∧
        ∃ v : V, v ∈ p.1 ∧ v ∈ p.2) →
      (L'.flatMap (fun p ↦ [p.1, p.2]) ++ r_opt.toList).Nodup →
      (∀ e ∈ L'.flatMap (fun p ↦ [p.1, p.2]) ++ r_opt.toList, e ∉ H.edgeSet) →
      (∀ e, (e ∈ L'.flatMap (fun p ↦ [p.1, p.2]) ++ r_opt.toList ∨ e ∈ H.edgeSet) ↔
        e ∈ G.edgeSet) →
      G.IsUpperEmbeddable := by
  intro L'
  induction L' with
  | nil =>
    intro H hHconn hHG ⟨ρ, hρ, hF⟩ _ _ hr_not_H hcov
    classical
    let _ : Fintype V := Fintype.ofFinite V
    have hF' : Fintype.card (RotationFace H ρ) = 1 := by
      rw [← Nat.card_eq_fintype_card]; exact hF
    cases hr_eq : r_opt with
    | none =>
      have hH_eq_G : H = G := SimpleGraph.edgeSet_inj.mp (Set.ext fun e ↦ by
        simpa [hr_eq] using hcov e)
      exact hH_eq_G ▸ IsUpperEmbeddable.of_card_rotationFace_le_two hHconn hρ (by omega)
    | some e =>
      have heG : e ∈ G.edgeSet := hr_G e hr_eq
      have heH : e ∉ H.edgeSet := hr_not_H e (by simp [hr_eq])
      induction e using Sym2.ind with | _ v y =>
      have hvy : v ≠ y := (heG : G.Adj v y).ne
      obtain ⟨ρ', hrot', hF''⟩ := exists_twoFace_rotation_sup_edge hHconn hρ hF' hvy heH
      let H' := H ⊔ SimpleGraph.edge v y
      have hH'_eq_G : H' = G := SimpleGraph.edgeSet_inj.mp (Set.ext fun e' ↦ by
        induction e' using Sym2.ind with | _ a b =>
        have hcov' := hcov s(a, b)
        simp only [hr_eq, List.flatMap_nil, List.nil_append, Option.toList_some,
          List.mem_singleton, mem_edgeSet, Sym2.eq_iff] at hcov'
        simp only [H', mem_edgeSet, sup_adj, edge_adj]
        rw [← hcov']
        have hne_ab : (a = v ∧ b = y ∨ a = y ∧ b = v) → a ≠ b := fun h ↦ by
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hvy; exact hvy.symm]
        tauto)
      exact hH'_eq_G ▸ IsUpperEmbeddable.of_card_rotationFace_le_two
        (hHconn.mono le_sup_left) hrot' hF''
  | cons p ps ih =>
    intro H hHconn hHG ⟨ρ, hρ, hF⟩ hL_G hnd' hnot_H' hcov'
    classical
    let _ : Fintype V := Fintype.ofFinite V
    have hF_ft : Fintype.card (RotationFace H ρ) = 1 := by
      rw [← Nat.card_eq_fintype_card]; exact hF
    obtain ⟨hp1G, hp2G, hpne, v, hv1, hv2⟩ := hL_G p List.mem_cons_self
    let y₁ := Sym2.Mem.other hv1
    let y₂ := Sym2.Mem.other hv2
    have hp1_eq : p.1 = s(v, y₁) := (Sym2.other_spec hv1).symm
    have hp2_eq : p.2 = s(v, y₂) := (Sym2.other_spec hv2).symm
    have hvy₁ : v ≠ y₁ := (G.mem_edgeSet.mp (hp1_eq ▸ hp1G)).ne
    have hvy₂ : v ≠ y₂ := (G.mem_edgeSet.mp (hp2_eq ▸ hp2G)).ne
    have hy₁₂ : y₁ ≠ y₂ := fun h ↦ hpne (by rw [hp1_eq, hp2_eq, h])
    have hn₁ : ¬ H.Adj v y₁ := fun hadj ↦ hnot_H' p.1 (by simp) (hp1_eq ▸ hadj)
    have hn₂ : ¬ H.Adj v y₂ := fun hadj ↦ hnot_H' p.2 (by simp) (hp2_eq ▸ hadj)
    obtain ⟨ρ', hrot', hF'⟩ :=
      exists_oneFace_rotation_sup_pair hHconn hρ hF_ft hvy₁ hvy₂ hy₁₂ hn₁ hn₂
    have hF'_nat :
        Nat.card (RotationFace (H ⊔ SimpleGraph.fromEdgeSet {s(v, y₁), s(v, y₂)}) ρ') = 1 := by
      rw [Nat.card_eq_fintype_card]; exact hF'
    let H' := H ⊔ SimpleGraph.fromEdgeSet {s(v, y₁), s(v, y₂)}
    have hH'_le_G : H' ≤ G := by
      refine sup_le hHG (fun a b hab ↦ ?_)
      simp only [fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff] at hab
      rcases hab.1 with h | h
      · exact G.mem_edgeSet.mp (h ▸ hp1_eq ▸ hp1G)
      · exact G.mem_edgeSet.mp (h ▸ hp2_eq ▸ hp2G)
    have hH'_edge : ∀ e, e ∈ H'.edgeSet ↔ e = p.1 ∨ e = p.2 ∨ e ∈ H.edgeSet := by
      intro e
      induction e using Sym2.ind with | _ a b =>
      simp only [H', mem_edgeSet, sup_adj, fromEdgeSet_adj, Set.mem_insert_iff,
        Set.mem_singleton_iff, ← hp1_eq, ← hp2_eq]
      refine ⟨?_, ?_⟩
      · rintro (h | ⟨(h | h), _⟩)
        · exact Or.inr (Or.inr h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · rintro (h | h | h)
        · refine Or.inr ⟨Or.inl h, fun hab ↦ ?_⟩
          subst hab; exact (G.mem_edgeSet.mp (h ▸ hp1G)).ne rfl
        · refine Or.inr ⟨Or.inr h, fun hab ↦ ?_⟩
          subst hab; exact (G.mem_edgeSet.mp (h ▸ hp2G)).ne rfl
        · exact Or.inl h
    have hnd_tail : (ps.flatMap (fun q ↦ [q.1, q.2]) ++ r_opt.toList).Nodup :=
      (List.nodup_cons.mp (List.nodup_cons.mp hnd').2).2
    have hp1_not_tail : p.1 ∉ ps.flatMap (fun q ↦ [q.1, q.2]) ++ r_opt.toList :=
      fun h ↦ (List.nodup_cons.mp hnd').1 (List.mem_cons_of_mem _ h)
    have hp2_not_tail : p.2 ∉ ps.flatMap (fun q ↦ [q.1, q.2]) ++ r_opt.toList :=
      (List.nodup_cons.mp (List.nodup_cons.mp hnd').2).1
    refine ih H' (hHconn.mono le_sup_left) hH'_le_G ⟨ρ', hrot', hF'_nat⟩
      (fun q hq ↦ hL_G q (List.mem_cons_of_mem _ hq)) hnd_tail ?_ ?_
    · intro e he heH'
      rcases (hH'_edge e).mp heH' with rfl | rfl | heH
      · exact hp1_not_tail he
      · exact hp2_not_tail he
      · exact hnot_H' e (by simp [he]) heH
    · intro e
      have h1 := hcov' e
      have h2 := hH'_edge e
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.mem_cons] at h1
      exact ⟨fun h ↦ h1.mp (h.elim (fun h ↦ Or.inl (Or.inr (Or.inr h)))
        (fun hH' ↦ (h2.mp hH').elim (fun h ↦ Or.inl (Or.inl h))
          (fun h ↦ h.elim (fun h ↦ Or.inl (Or.inr (Or.inl h))) Or.inr))),
        fun hG ↦ (h1.mpr hG).elim
          (fun h ↦ h.elim (fun h ↦ Or.inr (h2.mpr (Or.inl h)))
            (fun h ↦ h.elim (fun h ↦ Or.inr (h2.mpr (Or.inr (Or.inl h)))) Or.inl))
          (fun hH ↦ Or.inr (h2.mpr (Or.inr (Or.inr hH))))⟩

/-- **Xuong's connected-cotree theorem**: if a finite simple graph `G` has a spanning tree `T ≤ G`
such that all edges of `G \ T` lie in a single connected component of `G \ T`, then `G` is
upper-embeddable. -/
theorem IsUpperEmbeddable.of_connected_cotree {V : Type u} [Finite V]
    {G T : SimpleGraph V} (hTG : T ≤ G) (hT : T.IsTree)
    (hcotree : ∃ r : V, ∀ ⦃x y : V⦄, G.Adj x y → ¬ T.Adj x y → (G \ T).Reachable r x) :
    G.IsUpperEmbeddable := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rcases subsingleton_or_nontrivial V with hsub | hnontriv
  · have hGT : G = T := by
      ext x y; constructor <;> intro hadj
      · exact False.elim (hadj.ne (Subsingleton.elim x y))
      · exact hTG hadj
    subst hGT
    exact IsUpperEmbeddable.of_isTree hT
  obtain ⟨r₀, hr₀⟩ := hcotree
  let D := G \ T
  let S : Set V := {x : V | D.Reachable r₀ x}
  let C := D.induce S
  let _ : Fintype ↥S := Fintype.ofFinite ↥S
  have hCconn : C.Connected := induce_reachable_connected D r₀
  obtain ⟨L₀, r₀_opt, hL₀, hr₀_opt, hnd₀, hfin₀⟩ := exists_edge_pairing_of_connected C hCconn
  let mapE : Sym2 ↥S → Sym2 V := Sym2.map Subtype.val
  have hmapE_inj : Function.Injective mapE := Sym2.map.injective Subtype.val_injective
  let L : List (Sym2 V × Sym2 V) := L₀.map (fun p ↦ (mapE p.1, mapE p.2))
  let r_opt : Option (Sym2 V) := r₀_opt.map mapE
  have hflat_eq : L.flatMap (fun p ↦ [p.1, p.2]) ++ r_opt.toList =
      (L₀.flatMap (fun p ↦ [p.1, p.2]) ++ r₀_opt.toList).map mapE := by
    simp only [L, r_opt, List.map_append, List.map_flatMap, List.flatMap_map]
    congr 1; cases r₀_opt <;> rfl
  have hC_to_D : ∀ e ∈ C.edgeFinset, mapE e ∈ D.edgeSet := fun e he ↦ by
    induction e using Sym2.ind with | _ a b => exact (mem_edgeFinset.mp he : C.Adj a b)
  have hD_to_C : ∀ e ∈ D.edgeSet, ∃ e' ∈ C.edgeFinset, mapE e' = e := fun e he ↦ by
    induction e using Sym2.ind with | _ a b =>
    have hadj : D.Adj a b := he
    exact ⟨s(⟨a, hr₀ hadj.1 hadj.2⟩, ⟨b, hr₀ hadj.symm.1 (fun h ↦ hadj.2 h.symm)⟩),
      mem_edgeFinset.mpr hadj, rfl⟩
  have hnd : (L.flatMap (fun p ↦ [p.1, p.2]) ++ r_opt.toList).Nodup := by
    rw [hflat_eq]; exact hnd₀.map hmapE_inj
  have hmem_D : ∀ e, e ∈ L.flatMap (fun p ↦ [p.1, p.2]) ++ r_opt.toList ↔ e ∈ D.edgeSet := by
    intro e; rw [hflat_eq, List.mem_map]
    constructor
    · rintro ⟨e', he', rfl⟩
      exact hC_to_D e' (by rw [← hfin₀]; exact List.mem_toFinset.mpr he')
    · intro heD
      obtain ⟨e', he', rfl⟩ := hD_to_C e heD
      exact ⟨e', List.mem_toFinset.mp (by rw [hfin₀]; exact he'), rfl⟩
  have hD_le_G : D ≤ G := fun _ _ h ↦ h.1
  obtain ⟨ρ₀, hρ₀⟩ := exists_isGraphRotation T
  have hF₀ : Nat.card (RotationFace T ρ₀) = 1 := by
    rw [Nat.card_eq_fintype_card]; exact card_rotationFace_eq_one_of_isTree hT hρ₀
  refine isUpperEmbeddable_of_edgePairingList r_opt (fun e he ↦ ?_) L T hT.connected hTG
    ⟨ρ₀, hρ₀, hF₀⟩ ?_ hnd ?_ ?_
  · simp only [r_opt, Option.map_eq_some_iff] at he
    obtain ⟨e₀, he₀, rfl⟩ := he
    exact edgeSet_mono hD_le_G (hC_to_D e₀ (hr₀_opt e₀ he₀))
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨hq1, hq2, hqne, v, hv1, hv2⟩ := hL₀ q hq
    exact ⟨edgeSet_mono hD_le_G (hC_to_D q.1 hq1), edgeSet_mono hD_le_G (hC_to_D q.2 hq2),
      fun h ↦ hqne (hmapE_inj h), v.val, Sym2.mem_map.mpr ⟨v, hv1, rfl⟩,
      Sym2.mem_map.mpr ⟨v, hv2, rfl⟩⟩
  · intro e he hT_mem
    have heD := (hmem_D e).mp he
    induction e using Sym2.ind with | _ a b => exact (D.mem_edgeSet.mp heD).2 hT_mem
  · intro e; rw [hmem_D e]
    induction e using Sym2.ind with | _ a b =>
    simp only [mem_edgeSet, D, sdiff_adj]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ hTG h2),
      fun hG ↦ by by_cases hT' : T.Adj a b <;> [exact Or.inr hT'; exact Or.inl ⟨hG, hT'⟩]⟩

end EdgePairingAndXuong

end SimpleGraph
