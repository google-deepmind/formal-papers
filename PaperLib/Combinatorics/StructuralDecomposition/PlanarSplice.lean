module

public import PaperLib.Combinatorics.StructuralDecomposition.GrotzschSurgery

import Mathlib.Combinatorics.SimpleGraph.Finite
import TauCeti.GroupTheory.Perm.Splice
import TauCeti.GroupTheory.Perm.SumCongr
import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Planar Rotation Vertex Splitting and Two-Sum Splicing

Provides the structural planar-map surgeries needed to prove the combinatorial Wagner theorem
(every finite `2`-vertex-connected Wagner-planar graph admits a `SimpleGraph.PlanarRotation`):

* `SimpleGraph.splitVertexGraph`, `SimpleGraph.PlanarRotation.exists_splitVertex`: splitting a
  vertex along a contiguous interval of its cyclic rotation order, with optional chord insertion
  into the two distinct faces created at the split endpoints.
* `SimpleGraph.twoSumGraph`, `SimpleGraph.PlanarRotation.exists_splice`: gluing two `2`-connected
  planar rotations along an edge (`2`-sum), with optional deletion of the shared edge.
-/

public section

open Equiv Equiv.Perm TauCeti

namespace SimpleGraph

/-! ### 1. Permutation Support Helpers -/

section Helpers

private lemma mul_pow_eq_of_forall_fix {α : Type*} (σ τ : Perm α) (x : α)
    (hfix : ∀ n : ℕ, τ ((σ ^ n) x) = (σ ^ n) x) :
    ∀ n : ℕ, ((σ * τ) ^ n) x = (σ ^ n) x := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih, Perm.mul_apply, hfix n]

private lemma sameCycle_mul_iff_of_forall_fix {α : Type*} [Finite α] (σ τ : Perm α) (x y : α)
    (hfix : ∀ n : ℕ, τ ((σ ^ n) x) = (σ ^ n) x) :
    (σ * τ).SameCycle x y ↔ σ.SameCycle x y := by
  have hpow := mul_pow_eq_of_forall_fix σ τ x hfix
  constructor
  · intro h
    obtain ⟨n, hn⟩ := Perm.SameCycle.exists_nat_pow_eq h
    rw [hpow n] at hn
    exact ⟨(n : ℤ), by rw [zpow_natCast]; exact hn⟩
  · intro h
    obtain ⟨n, hn⟩ := Perm.SameCycle.exists_nat_pow_eq h
    exact ⟨(n : ℤ), by rw [zpow_natCast, hpow n]; exact hn⟩

private lemma sameCycle_mul_swap_iff_of_not_sameCycle {α : Type*} [Finite α] [DecidableEq α]
    (σ : Perm α) {a b x y : α} (ha : ¬ σ.SameCycle x a) (hb : ¬ σ.SameCycle x b) :
    (σ * Equiv.swap a b).SameCycle x y ↔ σ.SameCycle x y :=
  sameCycle_mul_iff_of_forall_fix σ (Equiv.swap a b) x y fun n ↦
    Equiv.swap_apply_of_ne_of_ne
      (fun h ↦ ha ⟨(n : ℤ), by rw [zpow_natCast]; exact h⟩)
      (fun h ↦ hb ⟨(n : ℤ), by rw [zpow_natCast]; exact h⟩)

end Helpers

/-! ### 2. Vertex Splitting with Optional Endpoint Chords -/

section VertexSplit

/-- Graph obtained from `G'` by splitting vertex `v₀` into two adjacent vertices `inr false`
(adjacent to `S₀`) and `inr true` (adjacent to `S₁`). -/
@[expose] def splitVertexGraph {V' : Type*} (G' : SimpleGraph V') (v₀ : V') (S₀ S₁ : Set V') :
    SimpleGraph ({v : V' // v ≠ v₀} ⊕ Bool) where
  Adj a b := match a, b with
    | Sum.inl u, Sum.inl v => G'.Adj u.val v.val
    | Sum.inl u, Sum.inr false => u.val ∈ S₀
    | Sum.inl u, Sum.inr true => u.val ∈ S₁
    | Sum.inr false, Sum.inl v => v.val ∈ S₀
    | Sum.inr true, Sum.inl v => v.val ∈ S₁
    | Sum.inr b₁, Sum.inr b₂ => b₁ ≠ b₂
  symm := ⟨fun a b h ↦ by
    rcases a with u | (_ | _) <;> rcases b with v | (_ | _) <;>
      first | exact h.symm | exact h⟩
  loopless := ⟨fun a ↦ by
    rcases a with u | (_ | _)
    · exact G'.loopless.irrefl u.val
    · exact fun h ↦ h rfl
    · exact fun h ↦ h rfl⟩

private lemma exists_splitVertex_base {V' : Type*} [Finite V'] {G' : SimpleGraph V'}
    (P' : PlanarRotation G') (h2 : G'.IsVertexConnected 2) {v₀ : V'} {k : ℕ} (hk : 2 ≤ k)
    (d : Fin k → G'.Dart) (hd_fst : ∀ i, (d i).fst = v₀)
    (hd_inj : Function.Injective d) (hd_surj : ∀ e : G'.Dart, e.fst = v₀ → ∃ i, d i = e)
    (hd_step : ∀ i : Fin k, P'.rot (d i) = d ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩)
    {p : ℕ} (hp1 : 1 ≤ p) (hpk : p < k) :
    let S₀ : Set V' := {u | ∃ i : Fin k, i.val < p ∧ (d i).snd = u}
    let S₁ : Set V' := {u | ∃ i : Fin k, p ≤ i.val ∧ (d i).snd = u}
    let H := splitVertexGraph G' v₀ S₀ S₁
    ∃ (P : PlanarRotation H) (da db dw0 dwp : H.Dart),
      da.fst = Sum.inr false ∧ db.fst = Sum.inr true ∧
      dw0.fst = Sum.inl ⟨(d ⟨0, by omega⟩).snd, by
        have := (d ⟨0, by omega⟩).adj.ne; rw [hd_fst] at this; exact this.symm⟩ ∧
      dwp.fst = Sum.inl ⟨(d ⟨p, hpk⟩).snd, by
        have := (d ⟨p, hpk⟩).adj.ne; rw [hd_fst] at this; exact this.symm⟩ ∧
      P.facePerm.SameCycle db dw0 ∧ P.facePerm.SameCycle da dwp ∧
      ¬ P.facePerm.SameCycle db da := by
  classical
  cases nonempty_fintype V'
  intro S₀ S₁ H
  have hsnd_inj : Function.Injective (fun i : Fin k ↦ (d i).snd) := fun i j hij ↦
    hd_inj (Dart.ext _ _ (Prod.ext ((hd_fst i).trans (hd_fst j).symm) hij))
  have hsnd_ne : ∀ i : Fin k, (d i).snd ≠ v₀ := fun i h ↦
    (d i).adj.ne ((hd_fst i).trans h.symm)
  have hS01_disj : ∀ u : V', u ∈ S₀ → u ∉ S₁ := by
    rintro u ⟨i, hi, rfl⟩ ⟨j, hj, hji⟩
    have := hsnd_inj hji
    omega
  have hS_adj : ∀ u : V', G'.Adj v₀ u ↔ u ∈ S₀ ∨ u ∈ S₁ := by
    intro u
    constructor
    · intro hadj
      obtain ⟨i, hi⟩ := hd_surj ⟨(v₀, u), hadj⟩ rfl
      have hsnd : (d i).snd = u := congrArg (fun z : G'.Dart ↦ z.snd) hi
      by_cases hip : i.val < p
      · exact Or.inl ⟨i, hip, hsnd⟩
      · exact Or.inr ⟨i, by omega, hsnd⟩
    · rintro (⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) <;> [rw [← hd_fst i]; rw [← hd_fst i]] <;>
        exact (d i).adj
  let eDart : G'.Dart ⊕ Bool ≃ H.Dart :=
    { toFun := fun
        | Sum.inl e =>
            if h1 : e.fst = v₀ then
              have h2 : e.snd ≠ v₀ := fun h ↦ e.adj.ne (h1.trans h.symm)
              if hs : e.snd ∈ S₀ then ⟨(Sum.inr false, Sum.inl ⟨e.snd, h2⟩), hs⟩
              else ⟨(Sum.inr true, Sum.inl ⟨e.snd, h2⟩),
                ((hS_adj e.snd).mp (h1 ▸ e.adj)).resolve_left hs⟩
            else if h2 : e.snd = v₀ then
              if hs : e.fst ∈ S₀ then ⟨(Sum.inl ⟨e.fst, h1⟩, Sum.inr false), hs⟩
              else ⟨(Sum.inl ⟨e.fst, h1⟩, Sum.inr true),
                ((hS_adj e.fst).mp (h2 ▸ e.adj.symm)).resolve_left hs⟩
            else ⟨(Sum.inl ⟨e.fst, h1⟩, Sum.inl ⟨e.snd, h2⟩), e.adj⟩
        | Sum.inr false => ⟨(Sum.inr false, Sum.inr true), Bool.false_ne_true⟩
        | Sum.inr true => ⟨(Sum.inr true, Sum.inr false), Bool.false_ne_true.symm⟩
      invFun := fun e ↦
        match h1 : e.fst, h2 : e.snd with
        | Sum.inl u, Sum.inl v =>
            Sum.inl ⟨(u.val, v.val), by have := e.adj; rw [h1, h2] at this; exact this⟩
        | Sum.inl u, Sum.inr false =>
            Sum.inl ⟨(u.val, v₀), ((hS_adj u.val).mpr (Or.inl (by
              have := e.adj; rw [h1, h2] at this; exact this))).symm⟩
        | Sum.inl u, Sum.inr true =>
            Sum.inl ⟨(u.val, v₀), ((hS_adj u.val).mpr (Or.inr (by
              have := e.adj; rw [h1, h2] at this; exact this))).symm⟩
        | Sum.inr false, Sum.inl v =>
            Sum.inl ⟨(v₀, v.val), (hS_adj v.val).mpr (Or.inl (by
              have := e.adj; rw [h1, h2] at this; exact this))⟩
        | Sum.inr true, Sum.inl v =>
            Sum.inl ⟨(v₀, v.val), (hS_adj v.val).mpr (Or.inr (by
              have := e.adj; rw [h1, h2] at this; exact this))⟩
        | Sum.inr false, Sum.inr true => Sum.inr false
        | Sum.inr true, Sum.inr false => Sum.inr true
        | Sum.inr false, Sum.inr false =>
            False.elim (by have := e.adj; rw [h1, h2] at this; exact this rfl)
        | Sum.inr true, Sum.inr true =>
            False.elim (by have := e.adj; rw [h1, h2] at this; exact this rfl)
      left_inv := fun z ↦ by
        rcases z with e | (_ | _)
        · by_cases h1 : e.fst = v₀
          · by_cases hs : e.snd ∈ S₀
            · dsimp only; rw [dite_eq_left h1, dite_eq_left hs]
              exact congrArg Sum.inl (Dart.ext _ _ (Prod.ext h1.symm rfl))
            · dsimp only; rw [dite_eq_left h1, dite_eq_right hs]
              exact congrArg Sum.inl (Dart.ext _ _ (Prod.ext h1.symm rfl))
          · by_cases h2 : e.snd = v₀
            · by_cases hs : e.fst ∈ S₀
              · dsimp only; rw [dite_eq_right h1, dite_eq_left h2, dite_eq_left hs]
                exact congrArg Sum.inl (Dart.ext _ _ (Prod.ext rfl h2.symm))
              · dsimp only; rw [dite_eq_right h1, dite_eq_left h2, dite_eq_right hs]
                exact congrArg Sum.inl (Dart.ext _ _ (Prod.ext rfl h2.symm))
            · dsimp only; rw [dite_eq_right h1, dite_eq_right h2]
        · rfl
        · rfl
      right_inv := fun e ↦ by
        rcases e with ⟨⟨x, y⟩, hxy⟩
        rcases x with u | (_ | _) <;> rcases y with v | (_ | _)
        · simp [u.property, v.property]
        · have hu : u.val ∈ S₀ := hxy
          simp [u.property, hu]
        · have hu : u.val ∈ S₁ := hxy
          have hnot : u.val ∉ S₀ := fun h ↦ hS01_disj u.val h hu
          simp [u.property, hnot]
        · have hv : v.val ∈ S₀ := hxy
          simp [hv]
        · exact (hxy rfl).elim
        · rfl
        · have hv : v.val ∈ S₁ := hxy
          have hnot : v.val ∉ S₀ := fun h ↦ hS01_disj v.val h hv
          simp [hnot]
        · rfl
        · exact (hxy rfl).elim }
  have heDart_symm_inl : ∀ e : G'.Dart,
      (eDart (Sum.inl e)).symm = eDart (Sum.inl e.symm) := fun e ↦ by
    by_cases h1 : e.fst = v₀
    · have h2 : e.snd ≠ v₀ := fun h ↦ e.adj.ne (h1.trans h.symm)
      by_cases hs : e.snd ∈ S₀ <;>
        (apply Dart.ext; apply Prod.ext <;> simp [eDart, h1, h2, hs])
    · by_cases h2 : e.snd = v₀
      · by_cases hs : e.fst ∈ S₀ <;>
          (apply Dart.ext; apply Prod.ext <;> simp [eDart, h1, h2, hs])
      · apply Dart.ext; apply Prod.ext <;> simp [eDart, h1, h2]
  have heDart_di_fst : ∀ i : Fin k,
      (eDart (Sum.inl (d i))).fst = if i.val < p then Sum.inr false else Sum.inr true := fun i ↦ by
    by_cases hip : i.val < p
    · have hs : (d i).snd ∈ S₀ := ⟨i, hip, rfl⟩
      simp [eDart, hd_fst i, hip, hs]
    · have hs : (d i).snd ∉ S₀ := fun ⟨j, hj, hji⟩ ↦ by
        have := hsnd_inj hji; omega
      simp [eDart, hd_fst i, hip, hs]
  let a : G'.Dart := d ⟨p - 1, by omega⟩
  let b : G'.Dart := d ⟨k - 1, by omega⟩
  have hab_ne : a ≠ b := hd_inj.ne (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
  have hrot_a : P'.rot a = d ⟨p, hpk⟩ := by
    have h := hd_step ⟨p - 1, by omega⟩
    have hmod : (p - 1 + 1) % k = p := by rw [Nat.sub_add_cancel hp1, Nat.mod_eq_of_lt hpk]
    simpa [a, hmod] using h
  have hrot_b : P'.rot b = d ⟨0, by omega⟩ := by
    have h := hd_step ⟨k - 1, by omega⟩
    have hmod : (k - 1 + 1) % k = 0 := by rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
    simpa [b, hmod] using h
  let σr : Perm G'.Dart := P'.rot * Equiv.swap a b
  let ρH : Perm H.Dart := eDart.permCongr (insertTwoAfter σr a b)
  have hσr_di : ∀ i : Fin k, σr (d i) =
      if i.val + 1 = p then d ⟨0, by omega⟩
      else if i.val + 1 = k then d ⟨p, hpk⟩
      else d ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ := fun i ↦ by
    by_cases hi1 : i.val + 1 = p
    · have hia : d i = a := congrArg d (Fin.ext (by dsimp; omega))
      simp only [hi1, ↓reduceIte, σr, Perm.mul_apply, hia, Equiv.swap_apply_left, hrot_b]
    · by_cases hi2 : i.val + 1 = k
      · have hib : d i = b := congrArg d (Fin.ext (by dsimp; omega))
        simp only [hi1, ↓reduceIte]
        simp only [hi2, ↓reduceIte, σr, Perm.mul_apply, hib, Equiv.swap_apply_right, hrot_a]
      · have hna : d i ≠ a := fun h ↦ hi1 (by
          have := congrArg Fin.val (hd_inj h); dsimp at this; omega)
        have hnb : d i ≠ b := fun h ↦ hi2 (by
          have := congrArg Fin.val (hd_inj h); dsimp at this; omega)
        simp only [hi1, hi2, ↓reduceIte, σr, Perm.mul_apply,
          Equiv.swap_apply_of_ne_of_ne hna hnb, hd_step i]
  have hfst : ∀ e : H.Dart, (ρH e).fst = e.fst := fun e ↦ by
    obtain ⟨z, rfl⟩ := eDart.surjective e
    rw [show ρH (eDart z) = eDart (insertTwoAfter σr a b z) by simp [ρH, Equiv.permCongr_apply]]
    rcases z with x | (_ | _)
    · by_cases hxa : x = a
      · subst x; rw [insertTwoAfter_inl_left σr hab_ne]
        change Sum.inr false = (eDart (Sum.inl a)).fst
        rw [heDart_di_fst]; simp [show p - 1 < p by omega]
      · by_cases hxb : x = b
        · subst x; rw [insertTwoAfter_inl_right σr]
          change Sum.inr true = (eDart (Sum.inl b)).fst
          rw [heDart_di_fst]; simp [show ¬ k - 1 < p by omega]
        · rw [insertTwoAfter_inl_ne σr hxa hxb]
          have hσx : σr x = P'.rot x := by simp [σr, Equiv.swap_apply_of_ne_of_ne hxa hxb]
          rw [hσx]
          by_cases hx1 : x.fst = v₀
          · obtain ⟨i, rfl⟩ := hd_surj x hx1
            have hi1 : i.val + 1 ≠ p := fun h ↦ hxa (congrArg d (Fin.ext (by dsimp; omega)))
            have hi2 : i.val + 1 ≠ k := fun h ↦ hxb (congrArg d (Fin.ext (by dsimp; omega)))
            rw [hd_step i, heDart_di_fst, heDart_di_fst]
            have hlt_iff : (i.val + 1) % k < p ↔ i.val < p := by
              rw [Nat.mod_eq_of_lt (by omega)]; omega
            simp [hlt_iff]
          · by_cases hx2 : x.snd = v₀ <;> by_cases hr2 : (P'.rot x).snd = v₀ <;>
              by_cases hs : x.fst ∈ S₀ <;>
              simp [eDart, hx1, hx2, hr2, hs, P'.fst_rot x]
    · rw [insertTwoAfter_inr_false]
      have hσa : σr a = d ⟨0, by omega⟩ := by simp [σr, hrot_b]
      rw [hσa, heDart_di_fst]
      simp [show (0 : ℕ) < p by omega, eDart]
    · rw [insertTwoAfter_inr_true σr hab_ne]
      have hσb : σr b = d ⟨p, hpk⟩ := by simp [σr, hrot_a]
      rw [hσb, heDart_di_fst]
      simp [eDart]
  have hσr_sc_low : ∀ i : Fin k, i.val < p → σr.SameCycle (d ⟨0, by omega⟩) (d i) := fun i hi ↦ by
    have hpow : ∀ (n : ℕ) (hn : n ≤ p - 1), (σr ^ n) (d ⟨0, by omega⟩) = d ⟨n, by omega⟩ := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ n ih =>
        intro hn
        rw [pow_succ', Perm.mul_apply, ih (by omega), hσr_di]
        have h1 : n + 1 ≠ p := by omega
        have h2 : n + 1 ≠ k := by omega
        have hmod : (n + 1) % k = n + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [h1, h2, ↓reduceIte, hmod]
    exact ⟨(i.val : ℤ), by rw [zpow_natCast, hpow i.val (by omega)]⟩
  have hσr_sc_high : ∀ i : Fin k, p ≤ i.val → σr.SameCycle (d ⟨p, hpk⟩) (d i) := fun i hi ↦ by
    have hpow : ∀ (n : ℕ) (hn : n ≤ k - 1 - p),
        (σr ^ n) (d ⟨p, hpk⟩) = d ⟨p + n, by omega⟩ := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hn
        rw [pow_succ', Perm.mul_apply, ih (by omega), hσr_di]
        have h1 : p + n + 1 ≠ p := by omega
        have h2 : p + n + 1 ≠ k := by omega
        simp only [h1, h2, ↓reduceIte]
        exact congrArg d (Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega))
    refine ⟨((i.val - p : ℕ) : ℤ), ?_⟩
    rw [zpow_natCast, hpow (i.val - p) (by omega)]
    exact congrArg d (Fin.ext (by dsimp; omega))
  have hsame : ∀ e₁ e₂ : H.Dart, e₁.fst = e₂.fst → ρH.SameCycle e₁ e₂ := fun e₁ e₂ h ↦ by
    obtain ⟨z₁, rfl⟩ := eDart.surjective e₁
    obtain ⟨z₂, rfl⟩ := eDart.surjective e₂
    rw [sameCycle_permCongr]
    have hto : ∀ z : G'.Dart ⊕ Bool, ∃ x : G'.Dart, (eDart (Sum.inl x)).fst = (eDart z).fst ∧
        (insertTwoAfter σr a b).SameCycle z (Sum.inl x) := fun z ↦ by
      rcases z with x | (_ | _)
      · exact ⟨x, rfl, Perm.SameCycle.refl _ _⟩
      · exact ⟨a, by rw [heDart_di_fst]; simp [show p - 1 < p by omega, eDart],
          sameCycle_insertTwoAfter_inr_false σr a b⟩
      · exact ⟨b, by rw [heDart_di_fst]; simp [show ¬ k - 1 < p by omega, eDart],
          sameCycle_insertTwoAfter_inr_true σr a b⟩
    obtain ⟨x₁, hx₁, hsc₁⟩ := hto z₁
    obtain ⟨x₂, hx₂, hsc₂⟩ := hto z₂
    have heq : (eDart (Sum.inl x₁)).fst = (eDart (Sum.inl x₂)).fst := hx₁.trans (h.trans hx₂.symm)
    refine hsc₁.trans (((sameCycle_insertTwoAfter_inl_iff σr a b x₁ x₂).mpr ?_).trans hsc₂.symm)
    by_cases h1 : x₁.fst = v₀
    · obtain ⟨i₁, rfl⟩ := hd_surj x₁ h1
      have h2 : x₂.fst = v₀ := by
        by_contra hne
        rw [heDart_di_fst] at heq
        by_cases h2' : x₂.snd = v₀ <;> by_cases hs : x₂.fst ∈ S₀ <;>
          by_cases hip : i₁.val < p <;> simp [eDart, hne, h2', hs, hip] at heq
      obtain ⟨i₂, rfl⟩ := hd_surj x₂ h2
      rw [heDart_di_fst, heDart_di_fst] at heq
      by_cases hip1 : i₁.val < p <;> by_cases hip2 : i₂.val < p
      · exact (hσr_sc_low i₁ hip1).symm.trans (hσr_sc_low i₂ hip2)
      · simp [hip1, hip2] at heq
      · simp [hip1, hip2] at heq
      · exact (hσr_sc_high i₁ (by omega)).symm.trans (hσr_sc_high i₂ (by omega))
    · have h2 : x₂.fst ≠ v₀ := by
        intro h2
        obtain ⟨i₂, rfl⟩ := hd_surj x₂ h2
        rw [heDart_di_fst] at heq
        by_cases h1' : x₁.snd = v₀ <;> by_cases hs : x₁.fst ∈ S₀ <;>
          by_cases hip : i₂.val < p <;> simp [eDart, h1, h1', hs, hip] at heq
      have hfst_eq : x₁.fst = x₂.fst := by
        by_cases h1' : x₁.snd = v₀ <;> by_cases h2' : x₂.snd = v₀ <;>
          by_cases hs1 : x₁.fst ∈ S₀ <;> by_cases hs2 : x₂.fst ∈ S₀ <;>
          simpa [eDart, h1, h2, h1', h2', hs1, hs2] using heq
      have hnot_a : ¬ P'.rot.SameCycle x₁ a := fun ⟨m, hm⟩ ↦ by
        have := congrArg (fun z : G'.Dart ↦ z.fst) hm
        rw [P'.fst_rot_zpow] at this
        exact h1 (this.trans (hd_fst _))
      have hnot_b : ¬ P'.rot.SameCycle x₁ b := fun ⟨m, hm⟩ ↦ by
        have := congrArg (fun z : G'.Dart ↦ z.fst) hm
        rw [P'.fst_rot_zpow] at this
        exact h1 (this.trans (hd_fst _))
      exact (sameCycle_mul_swap_iff_of_not_sameCycle P'.rot hnot_a hnot_b).mpr
        (P'.sameCycle_of_fst_eq x₁ x₂ hfst_eq)
  let flipBool : G'.Dart ⊕ Bool ≃ G'.Dart ⊕ Bool :=
    Equiv.sumCongr (Equiv.refl G'.Dart) (Equiv.swap false true)
  have hface_eq : dartRev H * ρH =
      (flipBool.trans eDart).permCongr (insertTwoAfter P'.facePerm a b) := by
    apply Equiv.ext
    intro e
    obtain ⟨z, rfl⟩ := eDart.surjective e
    rw [Perm.mul_apply, Equiv.permCongr_apply, Equiv.permCongr_apply, eDart.symm_apply_apply]
    change (eDart (insertTwoAfter σr a b z)).symm =
      eDart (flipBool (insertTwoAfter P'.facePerm a b (flipBool.symm (eDart.symm (eDart z)))))
    rw [eDart.symm_apply_apply]
    rcases z with x | (_ | _)
    · by_cases hxa : x = a
      · subst x
        rw [insertTwoAfter_inl_left σr hab_ne]
        change (eDart (Sum.inr false)).symm =
          eDart (flipBool (insertTwoAfter P'.facePerm a b (Sum.inl a)))
        rw [insertTwoAfter_inl_left P'.facePerm hab_ne]; rfl
      · by_cases hxb : x = b
        · subst x
          rw [insertTwoAfter_inl_right σr]
          change (eDart (Sum.inr true)).symm =
            eDart (flipBool (insertTwoAfter P'.facePerm a b (Sum.inl b)))
          rw [insertTwoAfter_inl_right P'.facePerm]; rfl
        · rw [insertTwoAfter_inl_ne σr hxa hxb]
          change (eDart (Sum.inl (σr x))).symm =
            eDart (flipBool (insertTwoAfter P'.facePerm a b (Sum.inl x)))
          rw [insertTwoAfter_inl_ne P'.facePerm hxa hxb, heDart_symm_inl]
          have hσx : σr x = P'.rot x := by simp [σr, Equiv.swap_apply_of_ne_of_ne hxa hxb]
          rw [hσx]; rfl
    · rw [insertTwoAfter_inr_false]
      change (eDart (Sum.inl (σr a))).symm =
        eDart (flipBool (insertTwoAfter P'.facePerm a b (Sum.inr true)))
      rw [insertTwoAfter_inr_true P'.facePerm hab_ne, heDart_symm_inl]
      have hσa : σr a = P'.rot b := by simp [σr]
      rw [hσa]; rfl
    · rw [insertTwoAfter_inr_true σr hab_ne]
      change (eDart (Sum.inl (σr b))).symm =
        eDart (flipBool (insertTwoAfter P'.facePerm a b (Sum.inr false)))
      rw [insertTwoAfter_inr_false P'.facePerm, heDart_symm_inl]
      have hσb : σr b = P'.rot a := by simp [σr]
      rw [hσb]; rfl
  have heuler : (orbitCount ρH : ℤ) + orbitCount (dartRev H) + orbitCount (dartRev H * ρH) =
      (Nat.card H.Dart : ℤ) + 2 := by
    have horb_rot : orbitCount ρH = orbitCount P'.rot + 1 := by
      rw [Equiv.orbitCount_permCongr, orbitCount_insertTwoAfter]
      rw [show orbitCount σr = orbitCount (Equiv.swap a b * P'.rot) from
        orbitCount_mul_comm P'.rot (Equiv.swap a b)]
      exact TauCeti.orbitCount_swap_mul_of_sameCycle hab_ne
        (P'.sameCycle_of_fst_eq a b ((hd_fst _).trans (hd_fst _).symm))
    have horb_face : orbitCount (dartRev H * ρH) = orbitCount P'.facePerm := by
      rw [hface_eq, Equiv.orbitCount_permCongr, orbitCount_insertTwoAfter]
    have hcard : Nat.card H.Dart = Nat.card G'.Dart + 2 := by
      rw [← Nat.card_congr eDart, Nat.card_sum, Nat.card_eq_fintype_card (α := Bool),
        Fintype.card_bool]
    have hpm1 := (dartRev_isPerfectMatching G').two_mul_orbitCount
    have hpm2 := (dartRev_isPerfectMatching H).two_mul_orbitCount
    have heu := P'.euler_eq_two
    change (orbitCount P'.rot : ℤ) + orbitCount (dartRev G') + orbitCount P'.facePerm =
      (Nat.card G'.Dart : ℤ) + 2 at heu
    omega
  let P : PlanarRotation H := ⟨ρH, hfst, hsame, heuler⟩
  let da : H.Dart := eDart (Sum.inl a)
  let db : H.Dart := eDart (Sum.inl b)
  let dw0 : H.Dart := eDart (Sum.inl (d ⟨0, by omega⟩).symm)
  let dwp : H.Dart := eDart (Sum.inl (d ⟨p, hpk⟩).symm)
  refine ⟨P, da, db, dw0, dwp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [da, a, show p - 1 < p by omega] using heDart_di_fst ⟨p - 1, by omega⟩
  · simpa [db, b, show ¬ k - 1 < p by omega] using heDart_di_fst ⟨k - 1, by omega⟩
  · have h0ne : (d ⟨0, by omega⟩).snd ≠ v₀ := hsnd_ne _
    have h0in : (d ⟨0, by omega⟩).snd ∈ S₀ := ⟨⟨0, by omega⟩, by dsimp; omega, rfl⟩
    simp [dw0, eDart, h0ne, hd_fst, h0in]
  · have hpne : (d ⟨p, hpk⟩).snd ≠ v₀ := hsnd_ne _
    have hpnot : (d ⟨p, hpk⟩).snd ∉ S₀ := fun ⟨j, hj, hji⟩ ↦ by
      have := congrArg Fin.val (hsnd_inj hji); dsimp at this; omega
    simp [dwp, eDart, hpne, hd_fst, hpnot]
  · refine ⟨2, ?_⟩
    rw [show (2 : ℤ) = 1 + 1 from rfl, zpow_add_one, zpow_one, Perm.mul_apply]
    change P.facePerm (P.facePerm (eDart (Sum.inl b))) = eDart (Sum.inl (d ⟨0, by omega⟩).symm)
    have hφ : P.facePerm = (flipBool.trans eDart).permCongr (insertTwoAfter P'.facePerm a b) :=
      hface_eq
    rw [hφ]
    have h1 : ((flipBool.trans eDart).permCongr (insertTwoAfter P'.facePerm a b))
        (eDart (Sum.inl b)) = eDart (Sum.inr false) := by
      change eDart (flipBool (insertTwoAfter P'.facePerm a b (flipBool.symm
        (eDart.symm (eDart (Sum.inl b)))))) = _
      rw [eDart.symm_apply_apply]
      change eDart (flipBool (insertTwoAfter P'.facePerm a b (Sum.inl b))) = _
      rw [insertTwoAfter_inl_right P'.facePerm]; rfl
    rw [h1]
    change eDart (flipBool (insertTwoAfter P'.facePerm a b (flipBool.symm
      (eDart.symm (eDart (Sum.inr false)))))) = _
    rw [eDart.symm_apply_apply]
    change eDart (flipBool (insertTwoAfter P'.facePerm a b (Sum.inr true))) = _
    rw [insertTwoAfter_inr_true P'.facePerm hab_ne]
    change eDart (Sum.inl (P'.rot b).symm) = eDart (Sum.inl (d ⟨0, by omega⟩).symm)
    rw [hrot_b]
  · refine ⟨2, ?_⟩
    rw [show (2 : ℤ) = 1 + 1 from rfl, zpow_add_one, zpow_one, Perm.mul_apply]
    change P.facePerm (P.facePerm (eDart (Sum.inl a))) = eDart (Sum.inl (d ⟨p, hpk⟩).symm)
    have hφ : P.facePerm = (flipBool.trans eDart).permCongr (insertTwoAfter P'.facePerm a b) :=
      hface_eq
    rw [hφ]
    have h1 : ((flipBool.trans eDart).permCongr (insertTwoAfter P'.facePerm a b))
        (eDart (Sum.inl a)) = eDart (Sum.inr true) := by
      change eDart (flipBool (insertTwoAfter P'.facePerm a b (flipBool.symm
        (eDart.symm (eDart (Sum.inl a)))))) = _
      rw [eDart.symm_apply_apply]
      change eDart (flipBool (insertTwoAfter P'.facePerm a b (Sum.inl a))) = _
      rw [insertTwoAfter_inl_left P'.facePerm hab_ne]; rfl
    rw [h1]
    change eDart (flipBool (insertTwoAfter P'.facePerm a b (flipBool.symm
      (eDart.symm (eDart (Sum.inr true)))))) = _
    rw [eDart.symm_apply_apply]
    change eDart (flipBool (insertTwoAfter P'.facePerm a b (Sum.inr false))) = _
    rw [insertTwoAfter_inr_false P'.facePerm]
    change eDart (Sum.inl (P'.rot a).symm) = eDart (Sum.inl (d ⟨p, hpk⟩).symm)
    rw [hrot_a]
  · intro hsc
    have hφ : P.facePerm = (flipBool.trans eDart).permCongr (insertTwoAfter P'.facePerm a b) :=
      hface_eq
    have hdb : db = (flipBool.trans eDart) (Sum.inl b) := rfl
    have hda : da = (flipBool.trans eDart) (Sum.inl a) := rfl
    rw [hφ, hdb, hda, sameCycle_permCongr, sameCycle_insertTwoAfter_inl_iff] at hsc
    exact P'.fst_ne_of_sameCycle_facePerm h2 hab_ne.symm hsc ((hd_fst _).trans (hd_fst _).symm)

/-- Splitting vertex `v₀` of a `2`-connected planar rotation `P'` along a contiguous cyclic
interval `0..p-1` / `p..k-1`, with optional boundary chords `inr true ~ (d 0).snd` (`addY0`)
and `inr false ~ (d p).snd` (`addXp`), admits a `PlanarRotation`. -/
theorem PlanarRotation.exists_splitVertex {V' : Type*} [Finite V'] {G' : SimpleGraph V'}
    (P' : PlanarRotation G') (h2 : G'.IsVertexConnected 2) {v₀ : V'} {k : ℕ} (hk : 2 ≤ k)
    (d : Fin k → G'.Dart) (hd_fst : ∀ i, (d i).fst = v₀)
    (hd_inj : Function.Injective d) (hd_surj : ∀ e : G'.Dart, e.fst = v₀ → ∃ i, d i = e)
    (hd_step : ∀ i : Fin k, P'.rot (d i) = d ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩)
    {p : ℕ} (hp1 : 1 ≤ p) (hpk : p < k) (addY0 addXp : Bool) :
    Nonempty (PlanarRotation (splitVertexGraph G' v₀
      ({u | ∃ i : Fin k, i.val < p ∧ (d i).snd = u} ∪
        if addXp then {(d ⟨p, hpk⟩).snd} else ∅)
      ({u | ∃ i : Fin k, p ≤ i.val ∧ (d i).snd = u} ∪
        if addY0 then {(d ⟨0, by omega⟩).snd} else ∅))) := by
  set S₀ : Set V' := {u | ∃ i : Fin k, i.val < p ∧ (d i).snd = u}
  set S₁ : Set V' := {u | ∃ i : Fin k, p ≤ i.val ∧ (d i).snd = u}
  obtain ⟨P, da, db, dw0, dwp, hda, hdb, hdw0, hdwp, hsc_y0, hsc_xp, hdiff⟩ :=
    exists_splitVertex_base P' h2 hk d hd_fst hd_inj hd_surj hd_step hp1 hpk
  have hsnd_inj : Function.Injective (fun i : Fin k ↦ (d i).snd) := fun i j hij ↦
    hd_inj (Dart.ext _ _ (Prod.ext ((hd_fst i).trans (hd_fst j).symm) hij))
  have hne_y0 : db.fst ≠ dw0.fst := by rw [hdb, hdw0]; exact Sum.inr_ne_inl
  have hne_xp : da.fst ≠ dwp.fst := by rw [hda, hdwp]; exact Sum.inr_ne_inl
  have hnadj_y0 : ¬ (splitVertexGraph G' v₀ S₀ S₁).Adj db.fst dw0.fst := by
    rw [hdb, hdw0]
    rintro ⟨j, hj, hji⟩
    have := congrArg Fin.val (hsnd_inj hji); dsimp at this; omega
  have hnadj_xp : ¬ (splitVertexGraph G' v₀ S₀ S₁).Adj da.fst dwp.fst := by
    rw [hda, hdwp]
    rintro ⟨j, hj, hji⟩
    have := congrArg Fin.val (hsnd_inj hji); dsimp at this; omega
  have heq_y0 : splitVertexGraph G' v₀ S₀ S₁ ⊔ SimpleGraph.fromEdgeSet {s(db.fst, dw0.fst)} =
      splitVertexGraph G' v₀ S₀ (S₁ ∪ {(d ⟨0, by omega⟩).snd}) := by
    ext x y
    simp only [sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff, hdb, hdw0]
    rcases x with u | (_ | _) <;> rcases y with v | (_ | _) <;>
      simp [splitVertexGraph, Subtype.ext_iff, eq_comm, or_comm]
  have heq_xp : ∀ T : Set V',
      splitVertexGraph G' v₀ S₀ T ⊔ SimpleGraph.fromEdgeSet {s(da.fst, dwp.fst)} =
      splitVertexGraph G' v₀ (S₀ ∪ {(d ⟨p, hpk⟩).snd}) T := fun T ↦ by
    ext x y
    simp only [sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff, hda, hdwp]
    rcases x with u | (_ | _) <;> rcases y with v | (_ | _) <;>
      simp [splitVertexGraph, Subtype.ext_iff, eq_comm, or_comm]
  cases addY0 <;> cases addXp
  · simpa [S₀, S₁] using Nonempty.intro P
  · have hP := P.addFaceChord hne_xp hnadj_xp hsc_xp
    rw [heq_xp S₁] at hP
    simpa [S₀, S₁] using Nonempty.intro hP
  · have hP := P.addFaceChord hne_y0 hnadj_y0 hsc_y0
    rw [heq_y0] at hP
    simpa [S₀, S₁] using Nonempty.intro hP
  · let P₁ := P.addFaceChord hne_y0 hnadj_y0 hsc_y0
    have hsc_xp₁ : P₁.facePerm.SameCycle
        ⟨da.toProd, Or.inl da.adj⟩ ⟨dwp.toProd, Or.inl dwp.adj⟩ :=
      P.addFaceChord_sameCycle_of_not_sameCycle hne_y0 hnadj_y0 hsc_y0 hdiff hsc_xp
    have hnadj_xp₁ : ¬ (splitVertexGraph G' v₀ S₀ S₁ ⊔
        SimpleGraph.fromEdgeSet {s(db.fst, dw0.fst)}).Adj da.fst dwp.fst := by
      rw [heq_y0, hda, hdwp]
      rintro ⟨j, hj, hji⟩
      have := congrArg Fin.val (hsnd_inj hji); dsimp at this; omega
    have hP₂ := P₁.addFaceChord hne_xp hnadj_xp₁ hsc_xp₁
    have hGeq : (splitVertexGraph G' v₀ S₀ S₁ ⊔ SimpleGraph.fromEdgeSet {s(db.fst, dw0.fst)}) ⊔
        SimpleGraph.fromEdgeSet {s(da.fst, dwp.fst)} =
        splitVertexGraph G' v₀ (S₀ ∪ {(d ⟨p, hpk⟩).snd}) (S₁ ∪ {(d ⟨0, by omega⟩).snd}) := by
      rw [heq_y0, heq_xp]
    rw [hGeq] at hP₂
    simpa [S₀, S₁] using Nonempty.intro hP₂

end VertexSplit

/-! ### 3. Two-Sum Splicing Along an Edge -/

section TwoSumSplice

/-- The `2`-sum of `G₁` and `G₂` identifying `u₁ ↔ u₂` and `v₁ ↔ v₂`, keeping the shared edge
`u₁ ~ v₁` when `keepEdge = true` and deleting it when `keepEdge = false`. -/
@[expose] def twoSumGraph {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (u₁ v₁ : V₁) (u₂ v₂ : V₂) (keepEdge : Bool) :
    SimpleGraph (V₁ ⊕ {w : V₂ // w ≠ u₂ ∧ w ≠ v₂}) where
  Adj a b := match a, b with
    | Sum.inl x, Sum.inl y => G₁.Adj x y ∧ (keepEdge = true ∨ s(x, y) ≠ s(u₁, v₁))
    | Sum.inl x, Sum.inr w => (x = u₁ ∧ G₂.Adj u₂ w.val) ∨ (x = v₁ ∧ G₂.Adj v₂ w.val)
    | Sum.inr w, Sum.inl y => (y = u₁ ∧ G₂.Adj w.val u₂) ∨ (y = v₁ ∧ G₂.Adj w.val v₂)
    | Sum.inr w₁, Sum.inr w₂ => G₂.Adj w₁.val w₂.val
  symm := ⟨fun a b h ↦ by
    rcases a with x | w₁ <;> rcases b with y | w₂
    · exact ⟨h.1.symm, h.2.imp id (fun hne heq ↦ hne (Sym2.eq_swap.trans heq))⟩
    · exact h.imp (fun ⟨hx, ha⟩ ↦ ⟨hx, ha.symm⟩) (fun ⟨hx, ha⟩ ↦ ⟨hx, ha.symm⟩)
    · exact h.imp (fun ⟨hy, ha⟩ ↦ ⟨hy, ha.symm⟩) (fun ⟨hy, ha⟩ ↦ ⟨hy, ha.symm⟩)
    · exact h.symm⟩
  loopless := ⟨fun a h ↦ by
    rcases a with x | w
    · exact G₁.loopless.irrefl x h.1
    · exact G₂.loopless.irrefl w.val h⟩

private noncomputable def spliceDartEquiv {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {u₁ v₁ : V₁} (hu₁v₁ : G₁.Adj u₁ v₁) {u₂ v₂ : V₂} (hu₂v₂ : G₂.Adj u₂ v₂) :
    (twoSumGraph G₁ G₂ u₁ v₁ u₂ v₂ true).Dart ≃
      {z : G₁.Dart ⊕ G₂.Dart //
        z ∉ ({Sum.inr ⟨(u₂, v₂), hu₂v₂⟩, Sum.inr ⟨(v₂, u₂), hu₂v₂.symm⟩} :
          Set (G₁.Dart ⊕ G₂.Dart))} := by
  classical
  have hne₁ : u₁ ≠ v₁ := hu₁v₁.ne
  have hne₂ : u₂ ≠ v₂ := hu₂v₂.ne
  refine
    { toFun := fun e ↦
        match h1 : e.fst, h2 : e.snd with
        | Sum.inl x, Sum.inl y =>
            ⟨Sum.inl ⟨(x, y), by have := e.adj; rw [h1, h2] at this; exact this.1⟩, by
              rintro (h | h) <;> exact Sum.inl_ne_inr h⟩
        | Sum.inl x, Sum.inr w =>
            if hx : x = u₁ then
              ⟨Sum.inr ⟨(u₂, w.val), by
                have := e.adj; rw [h1, h2] at this
                rcases this with ⟨_, ha⟩ | ⟨hxv, _⟩
                · exact ha
                · exact (hne₁ (hx.symm.trans hxv)).elim⟩, by
                rintro (h | h)
                · exact w.property.2 (congrArg (fun z : G₂.Dart ↦ z.snd) (Sum.inr.inj h))
                · exact hne₂ (congrArg (fun z : G₂.Dart ↦ z.fst) (Sum.inr.inj h))⟩
            else
              ⟨Sum.inr ⟨(v₂, w.val), by
                have := e.adj; rw [h1, h2] at this
                rcases this with ⟨hxu, _⟩ | ⟨_, ha⟩
                · exact (hx hxu).elim
                · exact ha⟩, by
                rintro (h | h)
                · exact hne₂.symm (congrArg (fun z : G₂.Dart ↦ z.fst) (Sum.inr.inj h))
                · exact w.property.1 (congrArg (fun z : G₂.Dart ↦ z.snd) (Sum.inr.inj h))⟩
        | Sum.inr w, Sum.inl y =>
            if hy : y = u₁ then
              ⟨Sum.inr ⟨(w.val, u₂), by
                have := e.adj; rw [h1, h2] at this
                rcases this with ⟨_, ha⟩ | ⟨hyv, _⟩
                · exact ha
                · exact (hne₁ (hy.symm.trans hyv)).elim⟩, by
                rintro (h | h)
                · exact w.property.1 (congrArg (fun z : G₂.Dart ↦ z.fst) (Sum.inr.inj h))
                · exact w.property.2 (congrArg (fun z : G₂.Dart ↦ z.fst) (Sum.inr.inj h))⟩
            else
              ⟨Sum.inr ⟨(w.val, v₂), by
                have := e.adj; rw [h1, h2] at this
                rcases this with ⟨hyu, _⟩ | ⟨_, ha⟩
                · exact (hy hyu).elim
                · exact ha⟩, by
                rintro (h | h)
                · exact w.property.1 (congrArg (fun z : G₂.Dart ↦ z.fst) (Sum.inr.inj h))
                · exact w.property.2 (congrArg (fun z : G₂.Dart ↦ z.fst) (Sum.inr.inj h))⟩
        | Sum.inr w₁, Sum.inr w₂ =>
            ⟨Sum.inr ⟨(w₁.val, w₂.val), by have := e.adj; rw [h1, h2] at this; exact this⟩, by
              rintro (h | h)
              · exact w₁.property.1 (congrArg (fun z : G₂.Dart ↦ z.fst) (Sum.inr.inj h))
              · exact w₁.property.2 (congrArg (fun z : G₂.Dart ↦ z.fst) (Sum.inr.inj h))⟩
      invFun := fun z ↦
        match hz : z.val with
        | Sum.inl d => ⟨(Sum.inl d.fst, Sum.inl d.snd), ⟨d.adj, Or.inl rfl⟩⟩
        | Sum.inr d =>
            if h1 : d.fst = u₂ then
              have hs1 : d.snd ≠ u₂ := fun h ↦ d.adj.ne (h1.trans h.symm)
              have hs2 : d.snd ≠ v₂ := fun h ↦ z.property (hz ▸ Or.inl (congrArg Sum.inr
                (Dart.ext _ _ (Prod.ext h1 h))))
              ⟨(Sum.inl u₁, Sum.inr ⟨d.snd, hs1, hs2⟩), Or.inl ⟨rfl, h1 ▸ d.adj⟩⟩
            else if h2 : d.fst = v₂ then
              have hs1 : d.snd ≠ u₂ := fun h ↦ z.property (hz ▸ Or.inr (congrArg Sum.inr
                (Dart.ext _ _ (Prod.ext h2 h))))
              have hs2 : d.snd ≠ v₂ := fun h ↦ d.adj.ne (h2.trans h.symm)
              ⟨(Sum.inl v₁, Sum.inr ⟨d.snd, hs1, hs2⟩), Or.inr ⟨rfl, h2 ▸ d.adj⟩⟩
            else if h3 : d.snd = u₂ then
              ⟨(Sum.inr ⟨d.fst, h1, h2⟩, Sum.inl u₁), Or.inl ⟨rfl, h3 ▸ d.adj⟩⟩
            else if h4 : d.snd = v₂ then
              ⟨(Sum.inr ⟨d.fst, h1, h2⟩, Sum.inl v₁), Or.inr ⟨rfl, h4 ▸ d.adj⟩⟩
            else ⟨(Sum.inr ⟨d.fst, h1, h2⟩, Sum.inr ⟨d.snd, h3, h4⟩), d.adj⟩
      left_inv := fun e ↦ by
        rcases e with ⟨⟨x, y⟩, hxy⟩
        rcases x with a | w₁ <;> rcases y with b | w₂
        · rfl
        · rcases hxy with ⟨hx, ha⟩ | ⟨hx, ha⟩
          · dsimp only; rw [dite_eq_left hx]; dsimp only; rw [dite_eq_left rfl]
            exact Dart.ext _ _ (Prod.ext (congrArg Sum.inl hx.symm) rfl)
          · have hx' : a ≠ u₁ := hx ▸ hne₁.symm
            dsimp only; rw [dite_eq_right hx']; dsimp only
            rw [dite_eq_right hne₂.symm, dite_eq_left rfl]
            exact Dart.ext _ _ (Prod.ext (congrArg Sum.inl hx.symm) rfl)
        · rcases hxy with ⟨hy, ha⟩ | ⟨hy, ha⟩
          · dsimp only; rw [dite_eq_left hy]; dsimp only
            rw [dite_eq_right w₁.property.1, dite_eq_right w₁.property.2, dite_eq_left rfl]
            exact Dart.ext _ _ (Prod.ext rfl (congrArg Sum.inl hy.symm))
          · have hy' : b ≠ u₁ := hy ▸ hne₁.symm
            dsimp only; rw [dite_eq_right hy']; dsimp only
            rw [dite_eq_right w₁.property.1, dite_eq_right w₁.property.2,
              dite_eq_right hne₂.symm, dite_eq_left rfl]
            exact Dart.ext _ _ (Prod.ext rfl (congrArg Sum.inl hy.symm))
        · dsimp only
          rw [dite_eq_right w₁.property.1, dite_eq_right w₁.property.2,
            dite_eq_right w₂.property.1, dite_eq_right w₂.property.2]
      right_inv := fun z ↦ by
        rcases z with ⟨d | d, hz⟩
        · rfl
        · by_cases h1 : d.fst = u₂
          · dsimp only; rw [dite_eq_left h1]; dsimp only; rw [dite_eq_left rfl]
            exact Subtype.ext (congrArg Sum.inr (Dart.ext _ _ (Prod.ext h1.symm rfl)))
          · by_cases h2 : d.fst = v₂
            · dsimp only; rw [dite_eq_right h1, dite_eq_left h2]; dsimp only
              rw [dite_eq_right hne₁.symm]
              exact Subtype.ext (congrArg Sum.inr (Dart.ext _ _ (Prod.ext h2.symm rfl)))
            · by_cases h3 : d.snd = u₂
              · dsimp only; rw [dite_eq_right h1, dite_eq_right h2, dite_eq_left h3]
                dsimp only; rw [dite_eq_left rfl]
                exact Subtype.ext (congrArg Sum.inr (Dart.ext _ _ (Prod.ext rfl h3.symm)))
              · by_cases h4 : d.snd = v₂
                · dsimp only
                  rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_left h4]
                  dsimp only; rw [dite_eq_right hne₁.symm]
                  exact Subtype.ext (congrArg Sum.inr (Dart.ext _ _ (Prod.ext rfl h4.symm)))
                · dsimp only
                  rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_right h4] }

private lemma spliceDartEquiv_symm {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {u₁ v₁ : V₁} (hu₁v₁ : G₁.Adj u₁ v₁) {u₂ v₂ : V₂} (hu₂v₂ : G₂.Adj u₂ v₂)
    (e : (twoSumGraph G₁ G₂ u₁ v₁ u₂ v₂ true).Dart) :
    (spliceDartEquiv hu₁v₁ hu₂v₂ e.symm).val =
      (Perm.sumCongr (dartRev G₁) (dartRev G₂)) (spliceDartEquiv hu₁v₁ hu₂v₂ e).val := by
  have hne₁ : u₁ ≠ v₁ := hu₁v₁.ne
  rcases e with ⟨⟨x, y⟩, hxy⟩
  rcases x with a | w₁ <;> rcases y with b | w₂
  · rfl
  · rcases hxy with ⟨hx, ha⟩ | ⟨hx, ha⟩
    · dsimp only [spliceDartEquiv, Equiv.coe_fn_mk, Dart.symm, Prod.swap,
        Perm.sumCongr_apply, Sum.map_inr]
      rw [dite_eq_left hx, dite_eq_left hx]; rfl
    · have hx' : a ≠ u₁ := hx ▸ hne₁.symm
      dsimp only [spliceDartEquiv, Equiv.coe_fn_mk, Dart.symm, Prod.swap,
        Perm.sumCongr_apply, Sum.map_inr]
      rw [dite_eq_right hx', dite_eq_right hx']; rfl
  · rcases hxy with ⟨hy, ha⟩ | ⟨hy, ha⟩
    · dsimp only [spliceDartEquiv, Equiv.coe_fn_mk, Dart.symm, Prod.swap,
        Perm.sumCongr_apply, Sum.map_inr]
      rw [dite_eq_left hy, dite_eq_left hy]; rfl
    · have hy' : b ≠ u₁ := hy ▸ hne₁.symm
      dsimp only [spliceDartEquiv, Equiv.coe_fn_mk, Dart.symm, Prod.swap,
        Perm.sumCongr_apply, Sum.map_inr]
      rw [dite_eq_right hy', dite_eq_right hy']; rfl
  · rfl

private noncomputable def spliceTailV {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (u₁ v₁ : V₁) (u₂ v₂ : V₂) : G₁.Dart ⊕ G₂.Dart → V₁ ⊕ {w : V₂ // w ≠ u₂ ∧ w ≠ v₂} := by
  classical
  exact fun
    | Sum.inl d => Sum.inl d.fst
    | Sum.inr d =>
        if h1 : d.fst = u₂ then Sum.inl u₁
        else if h2 : d.fst = v₂ then Sum.inl v₁
        else Sum.inr ⟨d.fst, h1, h2⟩

private lemma spliceTailV_equiv {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {u₁ v₁ : V₁} (hu₁v₁ : G₁.Adj u₁ v₁) {u₂ v₂ : V₂} (hu₂v₂ : G₂.Adj u₂ v₂)
    (e : (twoSumGraph G₁ G₂ u₁ v₁ u₂ v₂ true).Dart) :
    spliceTailV u₁ v₁ u₂ v₂ (spliceDartEquiv hu₁v₁ hu₂v₂ e).val = e.fst := by
  have hne₁ : u₁ ≠ v₁ := hu₁v₁.ne
  have hne₂ : u₂ ≠ v₂ := hu₂v₂.ne
  rcases e with ⟨⟨x, y⟩, hxy⟩
  rcases x with a | w₁ <;> rcases y with b | w₂
  · rfl
  · rcases hxy with ⟨hx, _⟩ | ⟨hx, _⟩
    · dsimp only [spliceDartEquiv, Equiv.coe_fn_mk]
      rw [dite_eq_left hx]; simp [spliceTailV, hx]
    · have hx' : a ≠ u₁ := hx ▸ hne₁.symm
      dsimp only [spliceDartEquiv, Equiv.coe_fn_mk]
      rw [dite_eq_right hx']; simp [spliceTailV, hx, hne₂.symm]
  · rcases hxy with ⟨hy, _⟩ | ⟨hy, _⟩
    · dsimp only [spliceDartEquiv, Equiv.coe_fn_mk]
      rw [dite_eq_left hy]; simp [spliceTailV, w₁.property.1, w₁.property.2]
    · have hy' : b ≠ u₁ := hy ▸ hne₁.symm
      dsimp only [spliceDartEquiv, Equiv.coe_fn_mk]
      rw [dite_eq_right hy']; simp [spliceTailV, w₁.property.1, w₁.property.2]
  · simp [spliceDartEquiv, spliceTailV, w₁.property.1, w₁.property.2]

private lemma splice_sameCycle_tail {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableEq (G₁.Dart ⊕ G₂.Dart)]
    (P₁ : PlanarRotation G₁) (P₂ : PlanarRotation G₂)
    {u₁ v₁ : V₁} (hu₁v₁ : G₁.Adj u₁ v₁) {u₂ v₂ : V₂} (hu₂v₂ : G₂.Adj u₂ v₂) :
    let d₁ : G₁.Dart := ⟨(u₁, v₁), hu₁v₁⟩
    let d₂ : G₂.Dart := ⟨(u₂, v₂), hu₂v₂⟩
    let ρd : Perm (G₁.Dart ⊕ G₂.Dart) :=
      Equiv.swap (Sum.inl d₁.symm) (Sum.inr d₂.symm) *
      Perm.sumCongr P₁.rot P₂.rot *
      Equiv.swap (Sum.inl d₁) (Sum.inr d₂)
    ∀ z₁ z₂, spliceTailV u₁ v₁ u₂ v₂ z₁ = spliceTailV u₁ v₁ u₂ v₂ z₂ → ρd.SameCycle z₁ z₂ := by
  intro d₁ d₂ ρd
  set ρ₀ : Perm (G₁.Dart ⊕ G₂.Dart) := Perm.sumCongr P₁.rot P₂.rot
  set su : Perm (G₁.Dart ⊕ G₂.Dart) := Equiv.swap (Sum.inl d₁) (Sum.inr d₂)
  set sv : Perm (G₁.Dart ⊕ G₂.Dart) := Equiv.swap (Sum.inl d₁.symm) (Sum.inr d₂.symm)
  have hρd_eq : ∀ w, ρd w = sv (ρ₀ (su w)) := fun _ ↦ rfl
  classical
  cases nonempty_fintype V₁
  cases nonempty_fintype V₂
  set tailV : G₁.Dart ⊕ G₂.Dart → V₁ ⊕ {w : V₂ // w ≠ u₂ ∧ w ≠ v₂} := spliceTailV u₁ v₁ u₂ v₂
  have hne₁ : u₁ ≠ v₁ := hu₁v₁.ne
  have hne₂ : u₂ ≠ v₂ := hu₂v₂.ne
  have hρ0_u : ∀ x : G₁.Dart, x.fst = u₁ → (ρ₀ * su).SameCycle (Sum.inl x) (Sum.inl d₁) := by
    intro x hx
    obtain ⟨n, hn⟩ := Perm.SameCycle.exists_nat_pow_eq (P₁.sameCycle_of_fst_eq x d₁ hx)
    induction n using Nat.strong_induction_on generalizing x with
    | ind n ih =>
      by_cases hxd : x = d₁
      · rw [hxd]
      · rcases eq_or_ne n 0 with rfl | hn0
        · exact (hxd (by simpa using hn)).elim
        · have hstep : (ρ₀ * su) (Sum.inl x) = Sum.inl (P₁.rot x) := by
            simp only [Perm.mul_apply, ρ₀, su,
              Equiv.swap_apply_of_ne_of_ne (Sum.inl_injective.ne hxd) Sum.inl_ne_inr,
              Perm.sumCongr_apply, Sum.map_inl]
          have hnext : (P₁.rot ^ (n - 1)) (P₁.rot x) = d₁ := by
            rw [← Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hn0), hn]
          exact Perm.SameCycle.trans ⟨1, by simpa using hstep⟩
            (ih (n - 1) (by omega) (P₁.rot x) ((P₁.fst_rot x).trans hx) hnext)
  have hρ0_u2 : ∀ x : G₂.Dart, x.fst = u₂ → (ρ₀ * su).SameCycle (Sum.inr x) (Sum.inr d₂) := by
    intro x hx
    obtain ⟨n, hn⟩ := Perm.SameCycle.exists_nat_pow_eq (P₂.sameCycle_of_fst_eq x d₂ hx)
    induction n using Nat.strong_induction_on generalizing x with
    | ind n ih =>
      by_cases hxd : x = d₂
      · rw [hxd]
      · rcases eq_or_ne n 0 with rfl | hn0
        · exact (hxd (by simpa using hn)).elim
        · have hstep : (ρ₀ * su) (Sum.inr x) = Sum.inr (P₂.rot x) := by
            simp only [Perm.mul_apply, ρ₀, su,
              Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (Sum.inr_injective.ne hxd),
              Perm.sumCongr_apply, Sum.map_inr]
          have hnext : (P₂.rot ^ (n - 1)) (P₂.rot x) = d₂ := by
            rw [← Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hn0), hn]
          exact Perm.SameCycle.trans ⟨1, by simpa using hstep⟩
            (ih (n - 1) (by omega) (P₂.rot x) ((P₂.fst_rot x).trans hx) hnext)
  have hsu_d12 : (ρ₀ * su).SameCycle (Sum.inl d₁) (Sum.inr d₂) := by
    have hstep : (ρ₀ * su) (Sum.inl d₁) = Sum.inr (P₂.rot d₂) := by simp [ρ₀, su]
    exact Perm.SameCycle.trans ⟨1, by simpa using hstep⟩ (hρ0_u2 (P₂.rot d₂) (P₂.fst_rot d₂))
  have hρd_u : ∀ z, tailV z = Sum.inl u₁ → ρd.SameCycle z (Sum.inl d₁) := by
    intro z hz
    have ht : ∀ n : ℕ, tailV (((ρ₀ * su) ^ n) z) = tailV z := fun n ↦ by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', Perm.mul_apply, ← ih]
        set w := ((ρ₀ * su) ^ n) z
        have htail_ρ0 : ∀ a, tailV (ρ₀ a) = tailV a := fun a ↦ by
          rcases a with x | x <;> simp [ρ₀, tailV, spliceTailV, P₁.fst_rot, P₂.fst_rot]
        have htail_su : ∀ a, tailV (su a) = tailV a := fun a ↦ by
          by_cases h1 : a = Sum.inl d₁
          · subst h1; simp [su, tailV, spliceTailV, d₁, d₂]
          · by_cases h2 : a = Sum.inr d₂
            · subst h2; simp [su, tailV, spliceTailV, d₁, d₂]
            · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
        exact (htail_ρ0 _).trans (htail_su w)
    have hnot1 : ¬ (ρ₀ * su).SameCycle z (Sum.inl d₁.symm) := by
      intro hsc; obtain ⟨n, hn⟩ := Perm.SameCycle.exists_nat_pow_eq hsc
      have := ht n; rw [hn, hz] at this
      exact hne₁.symm (Sum.inl.inj this)
    have hnot2 : ¬ (ρ₀ * su).SameCycle z (Sum.inr d₂.symm) := by
      intro hsc; obtain ⟨n, hn⟩ := Perm.SameCycle.exists_nat_pow_eq hsc
      have := ht n; rw [hn, hz] at this
      have hv : tailV (Sum.inr d₂.symm) = Sum.inl v₁ := by
        simp [tailV, spliceTailV, d₂, hne₂.symm]
      rw [hv] at this
      exact hne₁.symm (Sum.inl.inj this)
    have hstep_sv : ∀ n : ℕ, (ρd ^ n) z = ((ρ₀ * su) ^ n) z := fun n ↦ by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', Perm.mul_apply, ih, hρd_eq]
        change sv ((ρ₀ * su) (((ρ₀ * su) ^ n) z)) = ((ρ₀ * su) ^ (n + 1)) z
        rw [show (ρ₀ * su) (((ρ₀ * su) ^ n) z) = ((ρ₀ * su) ^ (n + 1)) z by
          rw [pow_succ', Perm.mul_apply]; rfl]
        exact Equiv.swap_apply_of_ne_of_ne
          (fun h ↦ hnot1 ⟨((n + 1 : ℕ) : ℤ), by rw [zpow_natCast]; exact h⟩)
          (fun h ↦ hnot2 ⟨((n + 1 : ℕ) : ℤ), by rw [zpow_natCast]; exact h⟩)
    have hsc_ρ0su : (ρ₀ * su).SameCycle z (Sum.inl d₁) := by
      rcases z with x | x
      · exact hρ0_u x (Sum.inl.inj hz)
      · have hx : x.fst = u₂ := by
          by_contra hne
          by_cases hv : x.fst = v₂
          · have : tailV (Sum.inr x) = Sum.inl v₁ := by simp [tailV, spliceTailV, hv, hne₂.symm]
            rw [this] at hz; exact hne₁.symm (Sum.inl.inj hz)
          · simp [tailV, spliceTailV, hne, hv] at hz
        exact (hρ0_u2 x hx).trans hsu_d12.symm
    obtain ⟨n, hn⟩ := Perm.SameCycle.exists_nat_pow_eq hsc_ρ0su
    exact ⟨(n : ℤ), by rw [zpow_natCast, hstep_sv n, hn]⟩
  have hρd_v : ∀ z, tailV z = Sum.inl v₁ → ρd.SameCycle z (Sum.inl d₁.symm) := by
    have hρd_on_v : ∀ w, tailV w = Sum.inl v₁ → ρd w = sv (ρ₀ w) := fun w hw ↦ by
      have h1 : w ≠ Sum.inl d₁ := fun h ↦ hne₁ (Sum.inl.inj (by rw [← hw, h]; rfl))
      have h2 : w ≠ Sum.inr d₂ := fun h ↦ by
        rw [h] at hw
        have hu : tailV (Sum.inr d₂) = Sum.inl u₁ := by simp [tailV, spliceTailV, d₂]
        rw [hu] at hw; exact hne₁ (Sum.inl.inj hw)
      rw [hρd_eq, Equiv.swap_apply_of_ne_of_ne h1 h2]
    have hv1 : ∀ x : G₁.Dart, x.fst = v₁ → ρd.SameCycle (Sum.inl x) (Sum.inl d₁.symm) := by
      intro x hx
      obtain ⟨n, hn⟩ :=
        Perm.SameCycle.exists_nat_pow_eq (P₁.sameCycle_of_fst_eq d₁.symm x hx.symm)
      clear hx
      induction n using Nat.strong_induction_on generalizing x with
      | ind n ih =>
        rcases eq_or_ne n 0 with rfl | hn0
        · have hxd : d₁.symm = x := by simpa using hn
          rw [hxd]
        · set y := (P₁.rot ^ (n - 1)) d₁.symm
          have hy_fst : y.fst = v₁ := by
            have hz := P₁.fst_rot_zpow (n - 1 : ℕ) d₁.symm
            rw [zpow_natCast] at hz; exact hz
          have hrot_y : P₁.rot y = x := by
            rw [← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hn0), hn]
          by_cases hxd : x = d₁.symm
          · rw [hxd]
          · have hstep : ρd (Sum.inl y) = Sum.inl x := by
              rw [hρd_on_v (Sum.inl y) (by simp [tailV, spliceTailV, hy_fst])]
              change sv (Sum.inl (P₁.rot y)) = Sum.inl x
              rw [hrot_y]
              exact Equiv.swap_apply_of_ne_of_ne (Sum.inl_injective.ne hxd) Sum.inl_ne_inr
            exact Perm.SameCycle.trans (Perm.SameCycle.symm ⟨1, by simpa using hstep⟩)
              (ih (n - 1) (by omega) y rfl)
    have hv2 : ∀ x : G₂.Dart, x.fst = v₂ → ρd.SameCycle (Sum.inr x) (Sum.inr d₂.symm) := by
      intro x hx
      obtain ⟨n, hn⟩ :=
        Perm.SameCycle.exists_nat_pow_eq (P₂.sameCycle_of_fst_eq d₂.symm x hx.symm)
      clear hx
      induction n using Nat.strong_induction_on generalizing x with
      | ind n ih =>
        rcases eq_or_ne n 0 with rfl | hn0
        · have hxd : d₂.symm = x := by simpa using hn
          rw [hxd]
        · set y := (P₂.rot ^ (n - 1)) d₂.symm
          have hy_fst : y.fst = v₂ := by
            have hz := P₂.fst_rot_zpow (n - 1 : ℕ) d₂.symm
            rw [zpow_natCast] at hz; exact hz
          have hrot_y : P₂.rot y = x := by
            rw [← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hn0), hn]
          by_cases hxd : x = d₂.symm
          · rw [hxd]
          · have hstep : ρd (Sum.inr y) = Sum.inr x := by
              rw [hρd_on_v (Sum.inr y) (by simp [tailV, spliceTailV, hy_fst, hne₂.symm])]
              change sv (Sum.inr (P₂.rot y)) = Sum.inr x
              rw [hrot_y]
              exact Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (Sum.inr_injective.ne hxd)
            exact Perm.SameCycle.trans (Perm.SameCycle.symm ⟨1, by simpa using hstep⟩)
              (ih (n - 1) (by omega) y rfl)
    have hv12 : ρd.SameCycle (Sum.inl d₁.symm) (Sum.inr d₂.symm) := by
      set e₁ := P₁.rot⁻¹ d₁.symm
      have he1_fst : e₁.fst = v₁ := P₁.fst_rot_inv d₁.symm
      have hstep : ρd (Sum.inl e₁) = Sum.inr d₂.symm := by
        rw [hρd_on_v (Sum.inl e₁) (by simp [tailV, spliceTailV, he1_fst])]
        change sv (Sum.inl (P₁.rot (P₁.rot⁻¹ d₁.symm))) = Sum.inr d₂.symm
        rw [Perm.inv_def, P₁.rot.apply_symm_apply]; simp [sv]
      exact (hv1 e₁ he1_fst).symm.trans ⟨1, by simpa using hstep⟩
    intro z hz
    rcases z with x | x
    · exact hv1 x (Sum.inl.inj hz)
    · have hx : x.fst = v₂ := by
        by_contra hne
        by_cases hu : x.fst = u₂
        · have : tailV (Sum.inr x) = Sum.inl u₁ := by simp [tailV, spliceTailV, hu]
          rw [this] at hz; exact hne₁ (Sum.inl.inj hz)
        · simp [tailV, spliceTailV, hne, hu] at hz
      exact (hv2 x hx).trans hv12.symm
  intro z₁ z₂ ht
  by_cases hu : tailV z₁ = Sum.inl u₁
  · exact (hρd_u z₁ hu).trans (hρd_u z₂ (ht.symm.trans hu)).symm
  · by_cases hv : tailV z₁ = Sum.inl v₁
    · exact (hρd_v z₁ hv).trans (hρd_v z₂ (ht.symm.trans hv)).symm
    · have hfix : ∀ z, tailV z ≠ Sum.inl u₁ → tailV z ≠ Sum.inl v₁ →
          ∀ n : ℕ, (ρd ^ n) z = (ρ₀ ^ n) z := fun z hzu hzv n ↦ by
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [pow_succ', Perm.mul_apply, ih]
          have hzt : tailV ((ρ₀ ^ n) z) = tailV z := by
            clear ih
            induction n with
            | zero => rfl
            | succ m ihm =>
              rw [pow_succ', Perm.mul_apply]
              rcases hm : ((ρ₀ ^ m) z) with x | x
              · rw [hm] at ihm
                simpa [ρ₀, tailV, spliceTailV, P₁.fst_rot] using ihm
              · rw [hm] at ihm
                simpa [ρ₀, tailV, spliceTailV, P₂.fst_rot] using ihm
          have hne_u1 : (ρ₀ ^ n) z ≠ Sum.inl d₁ := fun h ↦ hzu (hzt ▸ h ▸ rfl)
          have hne_u2 : (ρ₀ ^ n) z ≠ Sum.inr d₂ := fun h ↦ hzu (by
            rw [← hzt, h]; simp [tailV, spliceTailV, d₂])
          have hzt1 : tailV (ρ₀ ((ρ₀ ^ n) z)) = tailV z := by
            rw [← hzt]; rcases ((ρ₀ ^ n) z) with x | x <;>
              simp [ρ₀, tailV, spliceTailV, P₁.fst_rot, P₂.fst_rot]
          have hne_v1 : ρ₀ ((ρ₀ ^ n) z) ≠ Sum.inl d₁.symm := fun h ↦ hzv (hzt1 ▸ h ▸ rfl)
          have hne_v2 : ρ₀ ((ρ₀ ^ n) z) ≠ Sum.inr d₂.symm := fun h ↦ hzv (by
            rw [← hzt1, h]; simp [tailV, spliceTailV, d₂, hne₂.symm])
          rw [hρd_eq, Equiv.swap_apply_of_ne_of_ne hne_u1 hne_u2,
            Equiv.swap_apply_of_ne_of_ne hne_v1 hne_v2, pow_succ', Perm.mul_apply]
      have hsc0 : ρ₀.SameCycle z₁ z₂ := by
        rcases z₁ with x₁ | x₁ <;> rcases z₂ with x₂ | x₂
        · exact Perm.sameCycle_sumCongr_inl.mpr (P₁.sameCycle_of_fst_eq x₁ x₂ (Sum.inl.inj ht))
        · by_cases ha : x₂.fst = u₂
          · have : tailV (Sum.inr x₂) = Sum.inl u₁ := by simp [tailV, spliceTailV, ha]
            exact (hu (ht.trans this)).elim
          · by_cases hb : x₂.fst = v₂
            · have : tailV (Sum.inr x₂) = Sum.inl v₁ := by
                simp [tailV, spliceTailV, hb, hne₂.symm]
              exact (hv (ht.trans this)).elim
            · simp [tailV, spliceTailV, ha, hb] at ht
        · by_cases ha : x₁.fst = u₂
          · exact (hu (by simp [tailV, spliceTailV, ha])).elim
          · by_cases hb : x₁.fst = v₂
            · exact (hv (by simp [tailV, spliceTailV, hb, hne₂.symm])).elim
            · simp [tailV, spliceTailV, ha, hb] at ht
        · have ha1 : x₁.fst ≠ u₂ := fun h ↦ hu (by simp [tailV, spliceTailV, h])
          have hb1 : x₁.fst ≠ v₂ := fun h ↦ hv (by simp [tailV, spliceTailV, h, hne₂.symm])
          have ha2 : x₂.fst ≠ u₂ := fun h ↦ hu (ht.trans (by simp [tailV, spliceTailV, h]))
          have hb2 : x₂.fst ≠ v₂ := fun h ↦
            hv (ht.trans (by simp [tailV, spliceTailV, h, hne₂.symm]))
          simp only [tailV, spliceTailV, ha1, hb1, ha2, hb2, ↓reduceDIte, Sum.inr.injEq,
            Subtype.mk.injEq] at ht
          exact Perm.sameCycle_sumCongr_inr.mpr (P₂.sameCycle_of_fst_eq x₁ x₂ ht)
      obtain ⟨n, hn⟩ := Perm.SameCycle.exists_nat_pow_eq hsc0
      exact ⟨(n : ℤ), by rw [zpow_natCast, hfix z₁ hu hv n, hn]⟩

private lemma exists_splice_keep {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (P₁ : PlanarRotation G₁) (P₂ : PlanarRotation G₂)
    (h₁ : G₁.IsVertexConnected 2) (h₂ : G₂.IsVertexConnected 2)
    {u₁ v₁ : V₁} (hu₁v₁ : G₁.Adj u₁ v₁) {u₂ v₂ : V₂} (hu₂v₂ : G₂.Adj u₂ v₂) :
    let H := twoSumGraph G₁ G₂ u₁ v₁ u₂ v₂ true
    ∃ (P : PlanarRotation H) (d₁' : H.Dart),
      d₁'.fst = Sum.inl u₁ ∧ d₁'.snd = Sum.inl v₁ ∧
      ¬ P.facePerm.SameCycle d₁' d₁'.symm ∧ P.rot d₁' ≠ d₁' ∧ P.rot d₁'.symm ≠ d₁'.symm := by
  classical
  cases nonempty_fintype V₁
  cases nonempty_fintype V₂
  intro H
  let d₁ : G₁.Dart := ⟨(u₁, v₁), hu₁v₁⟩
  let d₂ : G₂.Dart := ⟨(u₂, v₂), hu₂v₂⟩
  have hne₁ : u₁ ≠ v₁ := hu₁v₁.ne
  have hne₂ : u₂ ≠ v₂ := hu₂v₂.ne
  have hd₁_rot : P₁.rot d₁ ≠ d₁ := (P₁.not_sameCycle_symm_of_isVertexConnected_two h₁ d₁).2
  have hd₁s_rot : P₁.rot d₁.symm ≠ d₁.symm :=
    (P₁.not_sameCycle_symm_of_isVertexConnected_two h₁ d₁.symm).2
  have hd₂_rot : P₂.rot d₂ ≠ d₂ := (P₂.not_sameCycle_symm_of_isVertexConnected_two h₂ d₂).2
  have hd₂s_rot : P₂.rot d₂.symm ≠ d₂.symm :=
    (P₂.not_sameCycle_symm_of_isVertexConnected_two h₂ d₂.symm).2
  have hd₂_face : ¬ P₂.facePerm.SameCycle d₂ d₂.symm :=
    (P₂.not_sameCycle_symm_of_isVertexConnected_two h₂ d₂).1
  set S : Set (G₁.Dart ⊕ G₂.Dart) := {Sum.inr d₂, Sum.inr d₂.symm}
  let eDart : H.Dart ≃ {z : G₁.Dart ⊕ G₂.Dart // z ∉ S} := spliceDartEquiv hu₁v₁ hu₂v₂
  let rev : Perm (G₁.Dart ⊕ G₂.Dart) := Perm.sumCongr (dartRev G₁) (dartRev G₂)
  have heDart_symm : ∀ e : H.Dart, (eDart e.symm).val = rev (eDart e).val :=
    spliceDartEquiv_symm hu₁v₁ hu₂v₂
  let ρ₀ : Perm (G₁.Dart ⊕ G₂.Dart) := Perm.sumCongr P₁.rot P₂.rot
  let φ₀ : Perm (G₁.Dart ⊕ G₂.Dart) := Perm.sumCongr P₁.facePerm P₂.facePerm
  let su : Perm (G₁.Dart ⊕ G₂.Dart) := Equiv.swap (Sum.inl d₁) (Sum.inr d₂)
  let sv : Perm (G₁.Dart ⊕ G₂.Dart) := Equiv.swap (Sum.inl d₁.symm) (Sum.inr d₂.symm)
  let ρd : Perm (G₁.Dart ⊕ G₂.Dart) := sv * ρ₀ * su
  let φd : Perm (G₁.Dart ⊕ G₂.Dart) := rev * ρd
  have hφd_eq : φd = su.permCongr φ₀ := by
    apply Equiv.ext
    intro z
    have hrev_sv : rev * sv = su * rev := by
      apply Equiv.ext; rintro (x | x)
      · by_cases hx : x = d₁.symm
        · subst hx; simp [rev, sv, su, dartRev_apply]
        · have hx1 : x.symm ≠ d₁ := fun h ↦ hx (by simpa using congrArg Dart.symm h)
          simp only [Perm.mul_apply, rev, sv, su, Perm.sumCongr_apply, Sum.map_inl, dartRev_apply,
            Equiv.swap_apply_of_ne_of_ne (Sum.inl_injective.ne hx) Sum.inl_ne_inr,
            Equiv.swap_apply_of_ne_of_ne (Sum.inl_injective.ne hx1) Sum.inl_ne_inr]
      · by_cases hx : x = d₂.symm
        · subst hx; simp [rev, sv, su, dartRev_apply]
        · have hx2 : x.symm ≠ d₂ := fun h ↦ hx (by simpa using congrArg Dart.symm h)
          simp only [Perm.mul_apply, rev, sv, su, Perm.sumCongr_apply, Sum.map_inr, dartRev_apply,
            Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (Sum.inr_injective.ne hx),
            Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (Sum.inr_injective.ne hx2)]
    have hrev_ρ : rev * ρ₀ = φ₀ := by
      apply Equiv.ext; rintro (x | x) <;> rfl
    have hmul : φd = su * φ₀ * su := by
      calc
        φd = rev * (sv * ρ₀ * su) := rfl
        _ = (rev * sv) * ρ₀ * su := by group
        _ = (su * rev) * ρ₀ * su := by rw [hrev_sv]
        _ = su * (rev * ρ₀) * su := by group
        _ = su * φ₀ * su := by rw [hrev_ρ]
    rw [hmul]
    simp only [Perm.mul_apply, Equiv.permCongr_apply, su, Equiv.symm_swap]
  have hρd_inr_d2 : ρd (Sum.inr d₂) = Sum.inl (P₁.rot d₁) := by
    have hne : P₁.rot d₁ ≠ d₁.symm := fun h ↦ hne₁ ((P₁.fst_rot d₁).symm.trans
      (congrArg (fun z : G₁.Dart ↦ z.fst) h))
    simp only [ρd, Perm.mul_apply, su, sv, ρ₀, Equiv.swap_apply_right, Perm.sumCongr_apply,
      Sum.map_inl, Equiv.swap_apply_of_ne_of_ne (Sum.inl_injective.ne hne) Sum.inl_ne_inr]
  have hρd_inr_d2s : ρd (Sum.inr d₂.symm) = Sum.inr (P₂.rot d₂.symm) := by
    have h1 : d₂.symm ≠ d₂ := d₂.symm_ne
    have h2 : P₂.rot d₂.symm ≠ d₂.symm := hd₂s_rot
    simp only [ρd, Perm.mul_apply, su, sv, ρ₀,
      Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (Sum.inr_injective.ne h1),
      Perm.sumCongr_apply, Sum.map_inr,
      Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (Sum.inr_injective.ne h2)]
  have hρd_inl_d1 : ρd (Sum.inl d₁) = Sum.inr (P₂.rot d₂) := by
    have hne : P₂.rot d₂ ≠ d₂.symm := fun h ↦ hne₂ ((P₂.fst_rot d₂).symm.trans
      (congrArg (fun z : G₂.Dart ↦ z.fst) h))
    simp only [ρd, Perm.mul_apply, su, sv, ρ₀, Equiv.swap_apply_left, Perm.sumCongr_apply,
      Sum.map_inr, Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (Sum.inr_injective.ne hne)]
  have hρd_inl_d1s : ρd (Sum.inl d₁.symm) = Sum.inl (P₁.rot d₁.symm) := by
    have h1 : d₁.symm ≠ d₁ := d₁.symm_ne
    have h2 : P₁.rot d₁.symm ≠ d₁.symm := hd₁s_rot
    simp only [ρd, Perm.mul_apply, su, sv, ρ₀,
      Equiv.swap_apply_of_ne_of_ne (Sum.inl_injective.ne h1) Sum.inl_ne_inr,
      Perm.sumCongr_apply, Sum.map_inl,
      Equiv.swap_apply_of_ne_of_ne (Sum.inl_injective.ne h2) Sum.inl_ne_inr]
  have hρd_S_not : ρd (Sum.inr d₂) ∉ S ∧ ρd (Sum.inr d₂.symm) ∉ S := by
    rw [hρd_inr_d2, hρd_inr_d2s]
    refine ⟨by rintro (h | h) <;> exact Sum.inl_ne_inr h, ?_⟩
    rintro (h | h)
    · exact hne₂.symm ((P₂.fst_rot d₂.symm).symm.trans
        (congrArg (fun z : G₂.Dart ↦ z.fst) (Sum.inr.inj h)))
    · exact hd₂s_rot (Sum.inr.inj h)
  have hS_ρd : ∀ z, ∃ k : ℕ, (ρd ^ k) z ∉ S := fun z ↦ by
    by_cases hz : z ∉ S
    · exact ⟨0, by simpa using hz⟩
    · rw [not_not] at hz
      refine ⟨1, ?_⟩; rw [pow_one]
      rcases hz with hz | hz
      · rw [hz]; exact hρd_S_not.1
      · rw [hz]; exact hρd_S_not.2
  have hφd_S_not : φd (Sum.inr d₂) ∉ S ∧ φd (Sum.inr d₂.symm) ∉ S := by
    refine ⟨?_, ?_⟩
    · change rev (ρd (Sum.inr d₂)) ∉ S
      rw [hρd_inr_d2]
      rintro (h | h) <;> exact Sum.inl_ne_inr h
    · change rev (ρd (Sum.inr d₂.symm)) ∉ S
      rw [hρd_inr_d2s]
      rintro (h | h)
      · have hf : P₂.facePerm d₂.symm = d₂ := Sum.inr.inj h
        exact hd₂_face (Perm.SameCycle.symm ⟨1, by rw [zpow_one]; exact hf⟩)
      · have := congrArg (fun z : G₂.Dart ↦ z.snd) (Sum.inr.inj h)
        change (P₂.facePerm d₂.symm).snd = d₂.symm.snd at this
        rw [P₂.facePerm_snd] at this
        exact hne₂.symm this
  let τ : Perm (G₁.Dart ⊕ G₂.Dart) := φd * Equiv.swap (Sum.inr d₂) (Sum.inr d₂.symm)
  have hS_τ : ∀ z, ∃ k : ℕ, (τ ^ k) z ∉ S := fun z ↦ by
    by_cases hz : z ∉ S
    · exact ⟨0, by simpa using hz⟩
    · rw [not_not] at hz
      refine ⟨1, ?_⟩; rw [pow_one]
      rcases hz with hz | hz
      · rw [hz]; simpa [τ] using hφd_S_not.2
      · rw [hz]; simpa [τ] using hφd_S_not.1
  let ρ_sub : Perm {z : G₁.Dart ⊕ G₂.Dart // z ∉ S} := firstReturn ρd S hS_ρd
  let ρH : Perm H.Dart := eDart.symm.permCongr ρ_sub
  let tailV : G₁.Dart ⊕ G₂.Dart → V₁ ⊕ {w : V₂ // w ≠ u₂ ∧ w ≠ v₂} := spliceTailV u₁ v₁ u₂ v₂
  have htail_eDart : ∀ e : H.Dart, tailV (eDart e).val = e.fst := spliceTailV_equiv hu₁v₁ hu₂v₂
  have htail_ρd : ∀ z, tailV (ρd z) = tailV z := fun z ↦ by
    have htail_ρ0 : ∀ w, tailV (ρ₀ w) = tailV w := fun w ↦ by
      rcases w with d | d <;> simp [ρ₀, tailV, spliceTailV, P₁.fst_rot, P₂.fst_rot]
    have htail_su : ∀ w, tailV (su w) = tailV w := fun w ↦ by
      by_cases h1 : w = Sum.inl d₁
      · subst h1; simp [su, tailV, spliceTailV, d₁, d₂]
      · by_cases h2 : w = Sum.inr d₂
        · subst h2; simp [su, tailV, spliceTailV, d₁, d₂]
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    have htail_sv : ∀ w, tailV (sv w) = tailV w := fun w ↦ by
      by_cases h1 : w = Sum.inl d₁.symm
      · subst h1; simp [sv, tailV, spliceTailV, d₁, d₂, hne₂.symm]
      · by_cases h2 : w = Sum.inr d₂.symm
        · subst h2; simp [sv, tailV, spliceTailV, d₁, d₂, hne₂.symm]
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    exact (htail_sv _).trans ((htail_ρ0 _).trans (htail_su z))
  have htail_ρd_zpow : ∀ (m : ℤ) (z : G₁.Dart ⊕ G₂.Dart), tailV ((ρd ^ m) z) = tailV z := by
    intro m
    induction m using Int.induction_on with
    | zero => intro z; simp
    | succ m ih => intro z; rw [zpow_add_one, Perm.mul_apply, ih, htail_ρd]
    | pred m ih =>
      intro z; rw [zpow_sub_one, Perm.mul_apply, ih]
      have h := htail_ρd (ρd⁻¹ z)
      rw [Perm.inv_def, ρd.apply_symm_apply] at h; exact h.symm
  have hfst : ∀ e : H.Dart, (ρH e).fst = e.fst := fun e ↦ by
    rw [← htail_eDart (ρH e), ← htail_eDart e]
    have hsc : ρd.SameCycle (eDart e).val (eDart (ρH e)).val := by
      have h1 : (eDart (ρH e)) = ρ_sub (eDart e) := by simp [ρH, Equiv.permCongr_apply]
      rw [h1]
      exact (sameCycle_firstReturn_iff ρd S hS_ρd (eDart e) (ρ_sub (eDart e))).mp
        ⟨1, by rw [zpow_one]⟩
    obtain ⟨m, hm⟩ := hsc
    rw [← hm, htail_ρd_zpow]
  have hρd_sc_tail : ∀ z₁ z₂, tailV z₁ = tailV z₂ → ρd.SameCycle z₁ z₂ :=
    splice_sameCycle_tail P₁ P₂ hu₁v₁ hu₂v₂
  have hsame : ∀ e₁ e₂ : H.Dart, e₁.fst = e₂.fst → ρH.SameCycle e₁ e₂ := fun e₁ e₂ h ↦ by
    have h1 : e₁ = eDart.symm (eDart e₁) := (eDart.symm_apply_apply e₁).symm
    have h2 : e₂ = eDart.symm (eDart e₂) := (eDart.symm_apply_apply e₂).symm
    rw [h1, h2, sameCycle_permCongr, sameCycle_firstReturn_iff]
    exact hρd_sc_tail _ _ ((htail_eDart e₁).trans (h.trans (htail_eDart e₂).symm))
  have hface_eq : dartRev H * ρH = eDart.symm.permCongr (firstReturn τ S hS_τ) := by
    apply Equiv.ext
    intro e
    apply eDart.injective
    apply Subtype.ext
    set x := eDart e
    have hLHS : (eDart ((dartRev H * ρH) e)).val = rev (ρ_sub x).val := by
      rw [Perm.mul_apply, dartRev_apply, heDart_symm (ρH e)]
      congr 1
      simp only [ρH, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]; rfl
    have hRHS : (eDart ((eDart.symm.permCongr (firstReturn τ S hS_τ)) e)).val =
        (firstReturn τ S hS_τ x).val := by
      simp only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]; rfl
    rw [hLHS, hRHS]
    by_cases h1 : ρd x.val = Sum.inr d₂
    · have hρx : (ρ_sub x).val = ρd (Sum.inr d₂) := by
        rw [firstReturn_apply_of_mem_notMem ρd S hS_ρd x (h1 ▸ Or.inl rfl) (h1 ▸ hρd_S_not.1), h1]
      have hτx : τ x.val = Sum.inr d₂.symm := by
        change φd (Equiv.swap (Sum.inr d₂) (Sum.inr d₂.symm) x.val) = Sum.inr d₂.symm
        rw [Equiv.swap_apply_of_ne_of_ne (fun h ↦ x.property (Or.inl h)) (fun h ↦ x.property
            (Or.inr h))]
        change rev (ρd x.val) = _; rw [h1]; rfl
      have hτ2 : τ (τ x.val) = φd (Sum.inr d₂) := by rw [hτx]; simp [τ]
      rw [hρx, firstReturn_apply_of_mem_notMem τ S hS_τ x (hτx ▸ Or.inr rfl)
        (hτ2 ▸ hφd_S_not.1), hτ2]; rfl
    · by_cases h2 : ρd x.val = Sum.inr d₂.symm
      · have hρx : (ρ_sub x).val = ρd (Sum.inr d₂.symm) := by
          rw [firstReturn_apply_of_mem_notMem ρd S hS_ρd x (h2 ▸ Or.inr rfl) (h2 ▸ hρd_S_not.2), h2]
        have hτx : τ x.val = Sum.inr d₂ := by
          change φd (Equiv.swap (Sum.inr d₂) (Sum.inr d₂.symm) x.val) = Sum.inr d₂
          rw [Equiv.swap_apply_of_ne_of_ne (fun h ↦ x.property (Or.inl h)) (fun h ↦ x.property
              (Or.inr h))]
          change rev (ρd x.val) = _; rw [h2]; rfl
        have hτ2 : τ (τ x.val) = φd (Sum.inr d₂.symm) := by rw [hτx]; simp [τ]
        rw [hρx, firstReturn_apply_of_mem_notMem τ S hS_τ x (hτx ▸ Or.inl rfl)
          (hτ2 ▸ hφd_S_not.2), hτ2]; rfl
      · have hnotS : ρd x.val ∉ S := fun h ↦ h.elim h1 h2
        have hρx : (ρ_sub x).val = ρd x.val := firstReturn_apply_of_notMem ρd S hS_ρd x hnotS
        have hτx : τ x.val = φd x.val := by
          change φd (Equiv.swap (Sum.inr d₂) (Sum.inr d₂.symm) x.val) = φd x.val
          rw [Equiv.swap_apply_of_ne_of_ne (fun h ↦ x.property (Or.inl h)) (fun h ↦ x.property
              (Or.inr h))]
        have hfnotS : φd x.val ∉ S := by
          rintro (h | h)
          · exact h2 (rev.injective (by change φd x.val = Sum.inr d₂; exact h))
          · exact h1 (rev.injective (by change φd x.val = Sum.inr d₂.symm; exact h))
        rw [hρx, firstReturn_apply_of_notMem τ S hS_τ x (hτx ▸ hfnotS), hτx]; rfl
  have horb_rot : orbitCount ρH + 2 = orbitCount P₁.rot + orbitCount P₂.rot := by
    rw [Equiv.orbitCount_permCongr, orbitCount_firstReturn]
    have h1 : orbitCount (ρ₀ * su) + 1 = orbitCount ρ₀ :=
      TauCeti.orbitCount_mul_swap_add_one_of_not_sameCycle (not_sameCycle_sumCongr_inl_inr _ _ _ _)
    have hnotv : ¬ (ρ₀ * su).SameCycle (Sum.inl d₁.symm) (Sum.inr d₂.symm) := by
      have ha : ¬ ρ₀.SameCycle (Sum.inl d₁.symm) (Sum.inl d₁) := fun h ↦ by
        obtain ⟨m, hm⟩ := Perm.sameCycle_sumCongr_inl.mp h
        have := congrArg (fun z : G₁.Dart ↦ z.fst) hm
        rw [P₁.fst_rot_zpow] at this; exact hne₁.symm this
      have hb : ¬ ρ₀.SameCycle (Sum.inl d₁.symm) (Sum.inr d₂) :=
        not_sameCycle_sumCongr_inl_inr _ _ _ _
      rw [sameCycle_mul_swap_iff_of_not_sameCycle ρ₀ ha hb]
      exact not_sameCycle_sumCongr_inl_inr _ _ _ _
    have h2 : orbitCount ρd + 1 = orbitCount (ρ₀ * su) := by
      rw [show ρd = sv * (ρ₀ * su) from mul_assoc sv ρ₀ su]
      exact TauCeti.orbitCount_swap_mul_add_one_of_not_sameCycle hnotv
    have h0 : orbitCount ρ₀ = orbitCount P₁.rot + orbitCount P₂.rot := Perm.orbitCount_sumCongr _ _
    omega
  have hnot_d2_d2s : ¬ φd.SameCycle (Sum.inr d₂) (Sum.inr d₂.symm) := by
    rw [hφd_eq]
    have h1 : (Sum.inr d₂ : G₁.Dart ⊕ G₂.Dart) = su (Sum.inl d₁) := by simp [su]
    have h2 : (Sum.inr d₂.symm : G₁.Dart ⊕ G₂.Dart) = su (Sum.inr d₂.symm) :=
      (Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (Sum.inr_injective.ne d₂.symm_ne)).symm
    rw [h1, h2, sameCycle_permCongr]
    exact not_sameCycle_sumCongr_inl_inr _ _ _ _
  have horb_face : orbitCount (dartRev H * ρH) + 1 =
      orbitCount P₁.facePerm + orbitCount P₂.facePerm := by
    rw [hface_eq, Equiv.orbitCount_permCongr, orbitCount_firstReturn]
    have hτ : orbitCount τ + 1 = orbitCount φd :=
      TauCeti.orbitCount_mul_swap_add_one_of_not_sameCycle hnot_d2_d2s
    have hφ : orbitCount φd = orbitCount P₁.facePerm + orbitCount P₂.facePerm := by
      rw [hφd_eq, Equiv.orbitCount_permCongr, Perm.orbitCount_sumCongr]
    omega
  have heuler : (orbitCount ρH : ℤ) + orbitCount (dartRev H) + orbitCount (dartRev H * ρH) =
      (Nat.card H.Dart : ℤ) + 2 := by
    have hcard : Nat.card H.Dart + 2 = Nat.card G₁.Dart + Nat.card G₂.Dart := by
      rw [Nat.card_congr eDart, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        Nat.card_eq_fintype_card, ← Fintype.card_sum]
      have hS_fin : Fintype.card {z : G₁.Dart ⊕ G₂.Dart // z ∉ S} +
          Fintype.card {z : G₁.Dart ⊕ G₂.Dart // z ∈ S} = Fintype.card (G₁.Dart ⊕ G₂.Dart) := by
        rw [← Fintype.card_sum]
        exact Fintype.card_congr ((Equiv.sumComm _ _).trans (Equiv.Set.sumCompl S))
      have hS2 : Fintype.card {z : G₁.Dart ⊕ G₂.Dart // z ∈ S} = 2 := by
        have he : Bool ≃ {z : G₁.Dart ⊕ G₂.Dart // z ∈ S} :=
          { toFun := fun b ↦ if b then ⟨Sum.inr d₂, Or.inl rfl⟩ else ⟨Sum.inr d₂.symm, Or.inr rfl⟩
            invFun := fun z ↦ decide (z.val = Sum.inr d₂)
            left_inv := fun b ↦ by cases b <;> simp [d₂.symm_ne]
            right_inv := fun z ↦ by
              rcases z.property with h | h
              · apply Subtype.ext; simp [h]
              · rw [Set.mem_singleton_iff] at h
                apply Subtype.ext; simp [h, d₂.symm_ne] }
        rw [← Fintype.card_congr he, Fintype.card_bool]
      omega
    have hpm1 := (dartRev_isPerfectMatching G₁).two_mul_orbitCount
    have hpm2 := (dartRev_isPerfectMatching G₂).two_mul_orbitCount
    have hpmH := (dartRev_isPerfectMatching H).two_mul_orbitCount
    have heu1 := P₁.euler_eq_two
    have heu2 := P₂.euler_eq_two
    change (orbitCount P₁.rot : ℤ) + orbitCount (dartRev G₁) + orbitCount P₁.facePerm =
      (Nat.card G₁.Dart : ℤ) + 2 at heu1
    change (orbitCount P₂.rot : ℤ) + orbitCount (dartRev G₂) + orbitCount P₂.facePerm =
      (Nat.card G₂.Dart : ℤ) + 2 at heu2
    omega
  let P : PlanarRotation H := ⟨ρH, hfst, hsame, heuler⟩
  let d₁' : H.Dart := ⟨(Sum.inl u₁, Sum.inl v₁), ⟨hu₁v₁, Or.inl rfl⟩⟩
  refine ⟨P, d₁', rfl, rfl, ?_, ?_, ?_⟩
  · intro hsc
    have hd1 : d₁' = eDart.symm ⟨Sum.inl d₁, by rintro (h | h) <;> exact Sum.inl_ne_inr h⟩ := rfl
    have hd1s : d₁'.symm =
        eDart.symm ⟨Sum.inl d₁.symm, by rintro (h | h) <;> exact Sum.inl_ne_inr h⟩ := rfl
    change (dartRev H * ρH).SameCycle d₁' d₁'.symm at hsc
    rw [hface_eq, hd1s, hd1, sameCycle_permCongr, sameCycle_firstReturn_iff] at hsc
    have ha : ¬ φd.SameCycle (Sum.inl d₁) (Sum.inr d₂) := by
      intro h
      rw [hφd_eq] at h
      have h' : (su.permCongr φ₀).SameCycle (su (Sum.inr d₂)) (su (Sum.inl d₁)) := by
        simpa [su] using h
      rw [sameCycle_permCongr] at h'
      exact not_sameCycle_sumCongr_inl_inr _ _ _ _ h'.symm
    have hb : ¬ φd.SameCycle (Sum.inl d₁) (Sum.inr d₂.symm) := by
      rw [hφd_eq]
      have h1 : (Sum.inl d₁ : G₁.Dart ⊕ G₂.Dart) = su (Sum.inr d₂) := by simp [su]
      have h2 : (Sum.inr d₂.symm : G₁.Dart ⊕ G₂.Dart) = su (Sum.inr d₂.symm) :=
        (Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (Sum.inr_injective.ne d₂.symm_ne)).symm
      rw [h1, h2, sameCycle_permCongr, Perm.sameCycle_sumCongr_inr]
      exact hd₂_face
    rw [sameCycle_mul_swap_iff_of_not_sameCycle φd ha hb, hφd_eq] at hsc
    dsimp only at hsc
    have h2 : (Sum.inl d₁.symm : G₁.Dart ⊕ G₂.Dart) = su (Sum.inl d₁.symm) :=
      (Equiv.swap_apply_of_ne_of_ne (Sum.inl_injective.ne d₁.symm_ne) Sum.inl_ne_inr).symm
    have hsc' : (su.permCongr φ₀).SameCycle (su (Sum.inr d₂)) (su (Sum.inl d₁.symm)) := by
      rw [← h2]; simpa [su] using hsc
    rw [sameCycle_permCongr] at hsc'
    exact not_sameCycle_sumCongr_inl_inr _ _ _ _ hsc'.symm
  · intro hfix
    have h1 := congrArg (fun e : H.Dart ↦ (eDart e).val) hfix
    rw [show eDart (P.rot d₁') = ρ_sub (eDart d₁') by
      simp only [P, ρH, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]] at h1
    have hnot : ρd (Sum.inl d₁) ∉ S := by
      rw [hρd_inl_d1]
      rintro (h | h)
      · exact hd₂_rot (Sum.inr.inj h)
      · exact hne₂ ((P₂.fst_rot d₂).symm.trans
          (congrArg (fun z : G₂.Dart ↦ z.fst) (Sum.inr.inj h)))
    rw [firstReturn_apply_of_notMem ρd S hS_ρd (eDart d₁') hnot] at h1
    change ρd (Sum.inl d₁) = Sum.inl d₁ at h1
    rw [hρd_inl_d1] at h1
    exact Sum.inr_ne_inl h1
  · intro hfix
    have h1 := congrArg (fun e : H.Dart ↦ (eDart e).val) hfix
    rw [show eDart (P.rot d₁'.symm) = ρ_sub (eDart d₁'.symm) by
      simp only [P, ρH, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]] at h1
    have hnot : ρd (Sum.inl d₁.symm) ∉ S := by
      rw [hρd_inl_d1s]; rintro (h | h) <;> exact Sum.inl_ne_inr h
    rw [firstReturn_apply_of_notMem ρd S hS_ρd (eDart d₁'.symm) hnot] at h1
    change ρd (Sum.inl d₁.symm) = Sum.inl d₁.symm at h1
    rw [hρd_inl_d1s] at h1
    exact hd₁s_rot (Sum.inl.inj h1)

/-- The `2`-sum of two finite `2`-connected planar rotations along an edge admits a
`PlanarRotation`, both with and without the shared edge. -/
theorem PlanarRotation.exists_splice {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (P₁ : PlanarRotation G₁) (P₂ : PlanarRotation G₂)
    (h₁ : G₁.IsVertexConnected 2) (h₂ : G₂.IsVertexConnected 2)
    {u₁ v₁ : V₁} (hu₁v₁ : G₁.Adj u₁ v₁) {u₂ v₂ : V₂} (hu₂v₂ : G₂.Adj u₂ v₂)
    (keepEdge : Bool) :
    Nonempty (PlanarRotation (twoSumGraph G₁ G₂ u₁ v₁ u₂ v₂ keepEdge)) := by
  obtain ⟨P, d₁', hfst, hsnd, hdiff, hdeg₁, hdeg₂⟩ :=
    exists_splice_keep P₁ P₂ h₁ h₂ hu₁v₁ hu₂v₂
  cases keepEdge
  · have hP := P.deleteEdge d₁' hdiff hdeg₁ hdeg₂
    have heq : (twoSumGraph G₁ G₂ u₁ v₁ u₂ v₂ true).deleteEdges {s(d₁'.fst, d₁'.snd)} =
        twoSumGraph G₁ G₂ u₁ v₁ u₂ v₂ false := by
      ext x y
      simp only [deleteEdges_adj, Set.mem_singleton_iff, hfst, hsnd]
      rcases x with a | w₁ <;> rcases y with b | w₂ <;>
        simp [twoSumGraph, Sum.inr_ne_inl]
    rw [heq] at hP
    exact ⟨hP⟩
  · exact ⟨P⟩

end TwoSumSplice

end SimpleGraph
