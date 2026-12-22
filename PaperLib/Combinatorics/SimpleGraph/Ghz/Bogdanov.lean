module

public import PaperLib.Combinatorics.SimpleGraph.Ghz.Basic
public import Mathlib.Combinatorics.Graph.Basic
public import Mathlib.Combinatorics.Graph.Simple
public import Mathlib.Data.Set.Card
public import TauCeti.Combinatorics.Graph.Matching.Basic

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Find
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.FinCases

/-!
# Bogdanov's Theorem for GHZ Multigraphs and $K_4$ Sharpness

This module proves Bogdanov's (2017) theorem completely under standard Lean axioms: every finite
loopless multigraph on strictly more than `4` actual vertices with three pairwise disjoint
perfect matchings admits a fourth perfect matching contained in their union and not contained in
any single one of them (`Graph.exists_nonmonochromatic_perfectMatching_of_three_disjoint`), and
hence any edge coloring of such a graph with no non-monochromatic perfect matching has GHZ
dimension at most `2` (`Graph.ghzDimension_le_two_of_no_nonmonochromatic_matching`). It also
constructs the sharpness witness $K_4$ attaining matching index at least `3`
(`SimpleGraph.three_le_matchingIndex_top_fin_four`), showing that `4 < |V(G)|` is tight.

## Main declarations

* `Graph.exists_nonmonochromatic_perfectMatching_of_three_disjoint`: Bogdanov's three-matching
  theorem on finite loopless multigraphs with `4 < V(G).ncard`.
* `Graph.ghzDimension_le_two_of_no_nonmonochromatic_matching`: GHZ dimension bound `≤ 2` whenever
  every perfect matching is monochromatic.
* `SimpleGraph.three_le_matchingIndex_top_fin_four`: `K₄` has matching index at least `3`.

## References

* L. Sunil Chandran, Rishikesh Gajjala, *Connectivity Bounds for GHZ Graphs*, arXiv:2610.22190
  (2026) (source licensed under CC BY 4.0).
-/

public section

open Set Finset

universe u v

namespace Graph

/-! ### 1. Bogdanov's Theorem -/

section Bogdanov

variable {V : Type u} {E : Type v}

private noncomputable def pmEdge {G : Graph V E} {M : Set E(G)}
    (hM : G.IsPerfectMatching M) (v : V(G)) : E(G) :=
  Classical.choose (hM.existsUnique_inc v)

private theorem pmEdge_mem {G : Graph V E} {M : Set E(G)} (hM : G.IsPerfectMatching M)
    (v : V(G)) : pmEdge hM v ∈ M := (Classical.choose_spec (hM.existsUnique_inc v)).1.1

private theorem pmEdge_inc {G : Graph V E} {M : Set E(G)} (hM : G.IsPerfectMatching M)
    (v : V(G)) : G.Inc (pmEdge hM v).val v.val :=
  (Classical.choose_spec (hM.existsUnique_inc v)).1.2

private theorem pmEdge_unique {G : Graph V E} {M : Set E(G)} (hM : G.IsPerfectMatching M)
    {e : E(G)} {v : V(G)} (he : e ∈ M) (hev : G.Inc e.val v.val) : e = pmEdge hM v :=
  (hM.existsUnique_inc v).unique ⟨he, hev⟩ (Classical.choose_spec (hM.existsUnique_inc v)).1

private noncomputable def pmPartner {G : Graph V E} {M : Set E(G)}
    (hM : G.IsPerfectMatching M) : Equiv.Perm V(G) :=
  let f : V(G) → V(G) := fun v ↦ ⟨(pmEdge_inc hM v).other, (pmEdge_inc hM v).inc_other.vertex_mem⟩
  have hf : Function.Involutive f := fun v ↦ Subtype.ext <| by
    have hl := (pmEdge_inc hM v).isLink_other
    have hl2 : G.IsLink (pmEdge hM v).val (f v).val (f (f v)).val := by
      rw [pmEdge_unique hM (pmEdge_mem hM v) (v := f v) hl.inc_right]
      exact (pmEdge_inc hM (f v)).isLink_other
    exact hl2.right_unique hl.symm
  Equiv.mk f f hf hf

private theorem pmPartner_isLink {G : Graph V E} {M : Set E(G)} (hM : G.IsPerfectMatching M)
    (v : V(G)) : G.IsLink (pmEdge hM v).val v.val (pmPartner hM v).val :=
  (pmEdge_inc hM v).isLink_other

private theorem pmPartner_ne {G : Graph V E} [G.Loopless] {M : Set E(G)}
    (hM : G.IsPerfectMatching M) (v : V(G)) : pmPartner hM v ≠ v :=
  fun h ↦ G.not_isLoopAt _ _ (h ▸ pmPartner_isLink hM v)

private theorem pmPartner_apply_apply {G : Graph V E} {M : Set E(G)}
    (hM : G.IsPerfectMatching M) (v : V(G)) : pmPartner hM (pmPartner hM v) = v :=
  (pmPartner hM).left_inv v

private theorem pmPartner_eq_of_isLink {G : Graph V E} {M : Set E(G)}
    (hM : G.IsPerfectMatching M) {e : E(G)} {u v : V(G)} (he : e ∈ M)
    (huv : G.IsLink e.val u.val v.val) : pmPartner hM u = v := by
  have hl := pmPartner_isLink hM u
  rw [← pmEdge_unique hM he huv.inc_left] at hl; exact Subtype.ext (hl.right_unique huv)

private theorem isMatching_union_of_disjoint_support {G : Graph V E} {A B : Set E(G)}
    (hA : G.IsMatching A) (hB : G.IsMatching B)
    (hdisj : Disjoint (G.matchingSupport A) (G.matchingSupport B)) : G.IsMatching (A ∪ B) := by
  rw [isMatching_def] at hA hB ⊢
  refine ⟨fun e he x hx ↦ he.elim (fun h ↦ hA.1 e h x hx) (fun h ↦ hB.1 e h x hx),
    fun e he f hf hef x ⟨hex, hfx⟩ ↦ ?_⟩
  rcases he with he | he <;> rcases hf with hf | hf
  exacts [hA.2 e he f hf hef x ⟨hex, hfx⟩,
    hdisj.notMem_of_mem_left (mem_matchingSupport.2 ⟨_, he, hex⟩)
      (mem_matchingSupport.2 ⟨_, hf, hfx⟩),
    hdisj.notMem_of_mem_right (mem_matchingSupport.2 ⟨_, he, hex⟩)
      (mem_matchingSupport.2 ⟨_, hf, hfx⟩),
    hB.2 e he f hf hef x ⟨hex, hfx⟩]

private def nextIdx {L : ℕ} (_ : 0 < L) (i : Fin (2 * L)) : Fin (2 * L) :=
  ⟨(i.val + 1) % (2 * L), Nat.mod_lt _ (by omega)⟩

private theorem nextIdx_val {L : ℕ} (hL : 0 < L) (i : Fin (2 * L)) :
    (nextIdx hL i).val = if i.val + 1 < 2 * L then i.val + 1 else 0 := by
  dsimp only [nextIdx]; split_ifs with h
  exacts [Nat.mod_eq_of_lt h, by rw [show i.val + 1 = 2 * L by omega, Nat.mod_self]]

private theorem nextIdx_inj {L : ℕ} (hL : 0 < L) : Function.Injective (nextIdx hL) :=
  fun _ _ h ↦ Fin.ext <| by
    have hv := congrArg Fin.val h; rw [nextIdx_val, nextIdx_val] at hv; split_ifs at hv <;> omega

private theorem nextIdx_mod2 {L : ℕ} (hL : 0 < L) (i : Fin (2 * L)) :
    (nextIdx hL i).val % 2 ≠ i.val % 2 := by rw [nextIdx_val]; split_ifs <;> omega

private def prevIdx {L : ℕ} (_ : 0 < L) (i : Fin (2 * L)) : Fin (2 * L) :=
  ⟨if i.val = 0 then 2 * L - 1 else i.val - 1, by split_ifs <;> omega⟩

private theorem nextIdx_prevIdx {L : ℕ} (hL : 0 < L) (i : Fin (2 * L)) :
    nextIdx hL (prevIdx hL i) = i :=
  Fin.ext <| by rw [nextIdx_val]; dsimp only [prevIdx]; split_ifs <;> omega

private theorem prevIdx_mod2 {L : ℕ} (hL : 0 < L) (i : Fin (2 * L)) :
    (prevIdx hL i).val % 2 ≠ i.val % 2 := by dsimp only [prevIdx]; split_ifs <;> omega

private theorem two_matchings_cycle_or_split {G : Graph V E} [G.Loopless] [Finite V(G)]
    {M₁ M₂ : Set E(G)} (h1 : G.IsPerfectMatching M₁) (h2 : G.IsPerfectMatching M₂)
    (h12 : Disjoint M₁ M₂) (v₀ : V(G)) :
    (∃ M : Set E(G), G.IsPerfectMatching M ∧ M ⊆ M₁ ∪ M₂ ∧ ¬ (M ⊆ M₁) ∧ ¬ (M ⊆ M₂)) ∨
    (∃ (L : ℕ) (hL : 0 < L) (cyc : Fin (2 * L) ≃ V(G)) (stepEdge : Fin (2 * L) → E(G)),
      (∀ i : Fin (2 * L), stepEdge i ∈ if i.val % 2 = 0 then M₁ else M₂) ∧
      (∀ i : Fin (2 * L), G.IsLink (stepEdge i).val (cyc i).val (cyc (nextIdx hL i)).val)) := by
  let f₁ := pmPartner h1; let f₂ := pmPartner h2; let σ : Equiv.Perm V(G) := f₂ * f₁
  have hf1_sq : f₁ * f₁ = 1 := Equiv.ext (pmPartner_apply_apply h1)
  have hf2_sq : f₂ * f₂ = 1 := Equiv.ext (pmPartner_apply_apply h2)
  have hσ_inv : σ⁻¹ = f₁ * f₂ := inv_eq_of_mul_eq_one_right
    (by simp only [σ, mul_assoc]; rw [← mul_assoc f₁, hf1_sq, one_mul, hf2_sq])
  have hf1_σ (k : ℕ) : f₁ * σ ^ k = σ⁻¹ ^ k * f₁ := by induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc,
        show f₁ * σ = σ⁻¹ * f₁ by dsimp [σ]; rw [hσ_inv, mul_assoc], ← mul_assoc, ← pow_succ]
  have hpos_period : ∃ L : ℕ, 0 < L ∧ (σ ^ L) v₀ = v₀ := by
    have hnot : ¬ Function.Injective (fun k : ℕ ↦ (σ ^ k) v₀) := not_injective_infinite_finite _
    obtain ⟨i, j, hij_eq, hij_ne⟩ := by simpa only [Function.Injective, not_forall] using hnot
    wlog hij : i < j generalizing i j; · exact this j i hij_eq.symm (Ne.symm hij_ne) (by omega)
    exact ⟨j - i, Nat.sub_pos_of_lt hij, (σ ^ i).injective <| by
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hij.le, hij_eq]⟩
  classical
  let L := Nat.find hpos_period; have hL_spec := Nat.find_spec hpos_period
  have hL_pos : 0 < L := hL_spec.1
  have hpow_add_L (k : ℕ) : (σ ^ (k + L)) v₀ = (σ ^ k) v₀ := by
    rw [pow_add, Equiv.Perm.mul_apply, hL_spec.2]
  have hpow_mod (k : ℕ) : (σ ^ k) v₀ = (σ ^ (k % L)) v₀ := by
    have hq (q r : ℕ) : (σ ^ (L * q + r)) v₀ = (σ ^ r) v₀ := by induction q with
      | zero => simp | succ q ih => rw [Nat.mul_succ, add_right_comm, hpow_add_L, ih]
    conv_lhs => rw [← Nat.div_add_mod k L, hq]
  have hpow_inj (i j : ℕ) (hi : i < L) (hj : j < L) (heq : (σ ^ i) v₀ = (σ ^ j) v₀) : i = j := by
    by_contra hne
    wlog hij : i < j generalizing i j; · exact this j i hj hi heq.symm (Ne.symm hne) (by omega)
    exact Nat.find_min hpos_period (by omega) ⟨Nat.sub_pos_of_lt hij, (σ ^ i).injective <| by
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hij.le, heq]⟩
  let orbA : Set V(G) := {x | ∃ k : ℕ, (σ ^ k) v₀ = x}; let orbB : Set V(G) := f₁ '' orbA
  have hσ_inv_mem (k : ℕ) : σ⁻¹ ((σ ^ k) v₀) ∈ orbA := ⟨k + L - 1, σ.injective <| by
    rw [← Equiv.Perm.mul_apply σ σ⁻¹, mul_inv_cancel, Equiv.Perm.one_apply,
      ← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel (by omega), hpow_add_L]⟩
  have hdisjAB : Disjoint orbA orbB := Set.disjoint_left.2 fun _ ⟨j, hj⟩ ⟨_, ⟨i, rfl⟩, hfx⟩ ↦ by
    have hf1_pow (t : ℕ) : f₁ ((σ ^ t) v₀) = (σ⁻¹ ^ t) (f₁ v₀) :=
      Equiv.Perm.congr_fun (hf1_σ t) v₀
    rw [hf1_pow, ← hj] at hfx
    have hpow_r : (σ ^ (i + j)) v₀ = f₁ v₀ := by
      have h1 := congrArg (σ ^ i) hfx
      rw [← Equiv.Perm.mul_apply, inv_pow, mul_inv_cancel, Equiv.Perm.one_apply] at h1
      rw [pow_add, Equiv.Perm.mul_apply, ← h1]
    rcases Nat.even_or_odd (i + j) with ⟨t, ht⟩ | ⟨t, ht⟩
    · refine pmPartner_ne h1 ((σ ^ t) v₀) ((σ ^ t).injective ?_)
      rw [hf1_pow, inv_pow, ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply,
        ← hpow_r, show i + j = t + t by omega, pow_add, Equiv.Perm.mul_apply]
    · refine pmPartner_ne h2 ((σ ^ (t + 1)) v₀) ((σ ^ t).injective ?_)
      have h2s : f₂ * σ = f₁ := by simp only [σ, ← mul_assoc, hf2_sq, one_mul]
      calc (σ ^ t) (f₂ ((σ ^ (t + 1)) v₀))
          = (σ ^ t) (f₁ ((σ ^ t) v₀)) := by
            rw [pow_succ', Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply f₂ σ, h2s]
        _ = f₁ v₀ := by
            rw [hf1_pow, inv_pow, ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
        _ = (σ ^ t) ((σ ^ (t + 1)) v₀) := by
            rw [← hpow_r, show i + j = t + (t + 1) by omega, pow_add, Equiv.Perm.mul_apply]
  by_cases huniv : orbA ∪ orbB = Set.univ
  · right
    let cycFun (i : Fin (2 * L)) : V(G) :=
      if i.val % 2 = 0 then (σ ^ (i.val / 2)) v₀ else f₁ ((σ ^ (i.val / 2)) v₀)
    have hcyc_bij : Function.Bijective cycFun := ⟨fun i j hij ↦ by
      by_cases hi : i.val % 2 = 0 <;> by_cases hj : j.val % 2 = 0 <;>
        simp only [cycFun, hi, hj, ↓reduceIte] at hij
      · have := hpow_inj (i.val / 2) (j.val / 2) (by omega) (by omega) hij; exact Fin.ext (by omega)
      · exact absurd ⟨_, ⟨j.val / 2, rfl⟩, hij.symm⟩ (hdisjAB.notMem_of_mem_left ⟨i.val / 2, rfl⟩)
      · exact absurd ⟨_, ⟨i.val / 2, rfl⟩, hij⟩ (hdisjAB.notMem_of_mem_left ⟨j.val / 2, rfl⟩)
      · have := hpow_inj (i.val / 2) (j.val / 2) (by omega) (by omega) (f₁.injective hij)
        exact Fin.ext (by omega), fun v ↦ by
      rcases huniv ▸ Set.mem_univ v with ⟨k, rfl⟩ | ⟨_, ⟨k, rfl⟩, rfl⟩
      · exact ⟨⟨2 * (k % L), by have := Nat.mod_lt k hL_pos; omega⟩, by simp [cycFun, ← hpow_mod]⟩
      · exact ⟨⟨2 * (k % L) + 1, by have := Nat.mod_lt k hL_pos; omega⟩, by
          simp only [cycFun]; split_ifs with h
          exacts [by omega, by rw [Nat.mul_add_div (by decide : 0 < 2)]; simp [← hpow_mod]]⟩⟩
    let cyc : Fin (2 * L) ≃ V(G) := Equiv.ofBijective cycFun hcyc_bij
    have hcyc_step (i : Fin (2 * L)) :
        (if i.val % 2 = 0 then f₁ else f₂) (cyc i) = cyc (nextIdx hL_pos i) := by
      change (if i.val % 2 = 0 then f₁ else f₂) (cycFun i) = cycFun (nextIdx hL_pos i)
      have hnv := nextIdx_val hL_pos i; have hm2 := nextIdx_mod2 hL_pos i
      by_cases hi : i.val % 2 = 0 <;> simp only [cycFun, hi, ↓reduceIte]
      · simp only [show ¬ (nextIdx hL_pos i).val % 2 = 0 by omega, ↓reduceIte,
          show (nextIdx hL_pos i).val / 2 = i.val / 2 by split_ifs at hnv <;> omega]
      · simp only [show (nextIdx hL_pos i).val % 2 = 0 by omega, ↓reduceIte]
        rw [show f₂ (f₁ ((σ ^ (i.val / 2)) v₀)) = (σ ^ (i.val / 2 + 1)) v₀ from by
          change σ ((σ ^ (i.val / 2)) v₀) = _; rw [← Equiv.Perm.mul_apply, ← pow_succ']]
        split_ifs at hnv
        · rw [show (nextIdx hL_pos i).val / 2 = i.val / 2 + 1 by omega]
        · rw [show (nextIdx hL_pos i).val / 2 = 0 by omega,
            show i.val / 2 + 1 = L by omega, hL_spec.2]; simp
    let stepEdge (i : Fin (2 * L)) : E(G) :=
      if i.val % 2 = 0 then pmEdge h1 (cyc i) else pmEdge h2 (cyc i)
    refine ⟨L, hL_pos, cyc, stepEdge, fun i ↦ by by_cases hi : i.val % 2 = 0 <;>
        simp [stepEdge, hi, pmEdge_mem], fun i ↦ ?_⟩
    rw [← hcyc_step i]; by_cases hi : i.val % 2 = 0 <;> simp only [stepEdge, hi, ↓reduceIte]
    exacts [pmPartner_isLink h1 (cyc i), pmPartner_isLink h2 (cyc i)]
  · left
    obtain ⟨w₀, hw₀⟩ : ∃ w₀ : V(G), w₀ ∉ orbA ∪ orbB := by
      by_contra h; push Not at h; exact huniv (Set.eq_univ_iff_forall.2 h)
    have hsymm (f : Equiv.Perm V(G)) (hff : ∀ x, f (f x) = x)
        (hm : ∀ x ∈ orbA ∪ orbB, f x ∈ orbA ∪ orbB) (v) : v ∈ orbA ∪ orbB ↔ f v ∈ orbA ∪ orbB :=
      ⟨hm v, fun hv ↦ hff v ▸ hm _ hv⟩
    have hclosed1 := hsymm f₁ (pmPartner_apply_apply h1) fun x hx ↦ hx.elim
      (fun h ↦ Or.inr ⟨x, h, rfl⟩)
      fun ⟨u, hu, h⟩ ↦ Or.inl (h ▸ (pmPartner_apply_apply h1 u).symm ▸ hu)
    have hclosed2 := hsymm f₂ (pmPartner_apply_apply h2) <| by
      rintro x (⟨k, rfl⟩ | ⟨_, ⟨k, rfl⟩, rfl⟩)
      · exact Or.inr ⟨σ⁻¹ ((σ ^ k) v₀), hσ_inv_mem k, (Equiv.Perm.congr_fun
          (by rw [hσ_inv, ← mul_assoc, hf1_sq, one_mul] : f₂ = f₁ * σ⁻¹) _).symm⟩
      · exact Or.inl ⟨k + 1, by rw [pow_succ', Equiv.Perm.mul_apply]; rfl⟩
    let A : Set E(G) := {e | ∃ v ∈ orbA ∪ orbB, e = pmEdge h2 v}
    let B : Set E(G) := {e | ∃ v ∉ orbA ∪ orbB, e = pmEdge h1 v}
    have hdisj_AB : Disjoint (G.matchingSupport A) (G.matchingSupport B) := by
      rw [Set.disjoint_left]; intro x hxA hxB
      obtain ⟨_, ⟨u, hu, rfl⟩, hxu⟩ := mem_matchingSupport.1 hxA
      obtain ⟨_, ⟨v, hv, rfl⟩, hxv⟩ := mem_matchingSupport.1 hxB
      let z : V(G) := ⟨x, hxu.vertex_mem⟩
      have hxS : z ∈ orbA ∪ orbB := (hxu.eq_or_eq_of_isLink (pmPartner_isLink h2 u)).elim
        (fun h ↦ (Subtype.ext h : z = u) ▸ hu)
        fun h ↦ (Subtype.ext h.symm : f₂ u = z) ▸ (hclosed2 u).1 hu
      exact (hxv.eq_or_eq_of_isLink (pmPartner_isLink h1 v)).elim
        (fun h ↦ hv ((Subtype.ext h : z = v) ▸ hxS))
        fun h ↦ hv ((hclosed1 v).2 ((Subtype.ext h.symm : f₁ v = z) ▸ hxS))
    refine ⟨A ∪ B, isPerfectMatching_def.2 ⟨isMatching_union_of_disjoint_support
        ((isPerfectMatching_def.1 h2).1.mono fun _ ⟨_, _, hv⟩ ↦ hv ▸ pmEdge_mem h2 _)
        ((isPerfectMatching_def.1 h1).1.mono fun _ ⟨_, _, hv⟩ ↦ hv ▸ pmEdge_mem h1 _) hdisj_AB,
        fun v ↦ by by_cases hv : v ∈ orbA ∪ orbB <;>
          [exact ⟨pmEdge h2 v, Or.inl ⟨v, hv, rfl⟩, pmEdge_inc h2 v⟩;
           exact ⟨pmEdge h1 v, Or.inr ⟨v, hv, rfl⟩, pmEdge_inc h1 v⟩]⟩,
      fun e he ↦ he.elim (fun ⟨_, _, h⟩ ↦ Or.inr (h ▸ pmEdge_mem h2 _))
        (fun ⟨_, _, h⟩ ↦ Or.inl (h ▸ pmEdge_mem h1 _)),
      fun hsub ↦ h12.notMem_of_mem_left (hsub (Or.inl ⟨v₀, Or.inl ⟨0, rfl⟩, rfl⟩))
        (pmEdge_mem h2 v₀),
      fun hsub ↦ h12.notMem_of_mem_left (pmEdge_mem h1 w₀) (hsub (Or.inr ⟨w₀, hw₀, rfl⟩))⟩

private theorem cycle_chord_matching {G : Graph V E} [G.Loopless]
    {M₁ M₂ M₃ : Set E(G)} (h13 : Disjoint M₁ M₃) (h23 : Disjoint M₂ M₃)
    {L : ℕ} (hL : 0 < L) {cyc : Fin (2 * L) ≃ V(G)} {stepEdge : Fin (2 * L) → E(G)}
    (hstep : ∀ i : Fin (2 * L), stepEdge i ∈ if i.val % 2 = 0 then M₁ else M₂)
    (hlink : ∀ i : Fin (2 * L), G.IsLink (stepEdge i).val (cyc i).val (cyc (nextIdx hL i)).val)
    {S₀ : Set E(G)} (hS₀_match : G.IsMatching S₀) (hS₀_sub : S₀ ⊆ M₃) (hS₀_ne : S₀.Nonempty)
    {K : Finset (Fin (2 * L))} (hS₀_supp : G.matchingSupport S₀ = (fun i ↦ (cyc i).val) '' K)
    (hK_lt : K.card < 2 * L) (I : Set (Fin (2 * L)))
    (hI_disj : ∀ i ∈ I, nextIdx hL i ∉ I) (hI_notK : ∀ i ∈ I, i ∉ K ∧ nextIdx hL i ∉ K)
    (hcov : ∀ j : Fin (2 * L), j ∉ K → j ∈ I ∨ ∃ i ∈ I, nextIdx hL i = j) :
    ∃ M : Set E(G), G.IsPerfectMatching M ∧ M ⊆ M₁ ∪ M₂ ∪ M₃ ∧ ¬ (M ⊆ M₁ ∨ M ⊆ M₂ ∨ M ⊆ M₃) := by
  let A : Set E(G) := {e | ∃ i ∈ I, e = stepEdge i}
  have hA_match : G.IsMatching A := isMatching_def.2 ⟨fun e _ x hx ↦ G.not_isLoopAt e.val x hx, by
    rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ hef _ ⟨hex, hfx⟩
    rcases hex.eq_or_eq_of_isLink (hlink i) with h | h <;>
      rcases hfx.eq_or_eq_of_isLink (hlink j) with h' | h'
    exacts [hef (congrArg stepEdge (cyc.injective (Subtype.ext (h.symm.trans h')))),
      absurd (cyc.injective (Subtype.ext (h.symm.trans h')) ▸ hi) (hI_disj j hj),
      absurd ((cyc.injective (Subtype.ext (h.symm.trans h'))).symm ▸ hj) (hI_disj i hi),
      hef (congrArg stepEdge (nextIdx_inj hL (cyc.injective (Subtype.ext (h.symm.trans h')))))]⟩
  have hdisj : Disjoint (G.matchingSupport S₀) (G.matchingSupport A) := by
    rw [Set.disjoint_left]; intro x hxS hxA; rw [hS₀_supp] at hxS; obtain ⟨k, hk, rfl⟩ := hxS
    obtain ⟨_, ⟨i, hiI, rfl⟩, hxi⟩ := mem_matchingSupport.1 hxA
    exact (hxi.eq_or_eq_of_isLink (hlink i)).elim
      (fun h ↦ (hI_notK i hiI).1 (cyc.injective (Subtype.ext h) ▸ hk))
      fun h ↦ (hI_notK i hiI).2 (cyc.injective (Subtype.ext h) ▸ hk)
  have hM_pm : G.IsPerfectMatching (S₀ ∪ A) := isPerfectMatching_def.2
    ⟨isMatching_union_of_disjoint_support hS₀_match hA_match hdisj, fun v ↦ by
      by_cases hjK : cyc.symm v ∈ K
      · obtain ⟨e, he, hev⟩ := mem_matchingSupport.1 (by
          rw [hS₀_supp]; exact ⟨cyc.symm v, hjK, congrArg Subtype.val (cyc.apply_symm_apply v)⟩)
        exact ⟨e, Or.inl he, hev⟩
      · exact (hcov (cyc.symm v) hjK).elim
          (fun hjI ↦ ⟨stepEdge _, Or.inr ⟨_, hjI, rfl⟩,
            congrArg Subtype.val (cyc.apply_symm_apply v) ▸ (hlink _).inc_left⟩)
          fun ⟨i, hiI, hij⟩ ↦ ⟨stepEdge i, Or.inr ⟨i, hiI, rfl⟩, (hij ▸
            (congrArg Subtype.val (cyc.apply_symm_apply v)).symm) ▸ (hlink i).inc_right⟩⟩
  have hstep_mem (i : Fin (2 * L)) : stepEdge i ∈ M₁ ∪ M₂ := by
    have hs := hstep i; split_ifs at hs <;> [exact Or.inl hs; exact Or.inr hs]
  obtain ⟨j₀, hj₀⟩ : ∃ j : Fin (2 * L), j ∉ K := by_contra fun h ↦ by
    push Not at h; have hKu := Finset.eq_univ_iff_forall.2 h
    rw [hKu, Finset.card_univ, Fintype.card_fin] at hK_lt; omega
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin (2 * L), i ∈ I :=
    (hcov j₀ hj₀).elim (fun h ↦ ⟨j₀, h⟩) (fun ⟨i, hi, _⟩ ↦ ⟨i, hi⟩)
  obtain ⟨e₀, he₀⟩ := hS₀_ne
  refine ⟨S₀ ∪ A, hM_pm, fun _ he ↦ he.elim (fun h ↦ Or.inr (hS₀_sub h))
    fun ⟨i, _, hi⟩ ↦ Or.inl (hi ▸ hstep_mem i), ?_⟩
  rintro (hM1 | hM2 | hM3)
  exacts [h13.notMem_of_mem_left (hM1 (Or.inl he₀)) (hS₀_sub he₀),
    h23.notMem_of_mem_left (hM2 (Or.inl he₀)) (hS₀_sub he₀), (hstep_mem i₀).elim
      (fun h1 ↦ h13.notMem_of_mem_left h1 (hM3 (Or.inr ⟨i₀, hi₀, rfl⟩)))
      fun h2 ↦ h23.notMem_of_mem_left h2 (hM3 (Or.inr ⟨i₀, hi₀, rfl⟩))]

private theorem mixed_matching_of_cross_chord {G : Graph V E} [G.Loopless]
    {M₁ M₂ M₃ : Set E(G)} (h13 : Disjoint M₁ M₃) (h23 : Disjoint M₂ M₃)
    {L : ℕ} (hL : 1 < L) {cyc : Fin (2 * L) ≃ V(G)} {stepEdge : Fin (2 * L) → E(G)}
    (hstep : ∀ i : Fin (2 * L), stepEdge i ∈ if i.val % 2 = 0 then M₁ else M₂)
    (hlink : ∀ i : Fin (2 * L),
      G.IsLink (stepEdge i).val (cyc i).val (cyc (nextIdx (by omega) i)).val)
    {e₀ : E(G)} (he₀ : e₀ ∈ M₃) {p q : Fin (2 * L)} (hpq_par : p.val % 2 ≠ q.val % 2)
    (he₀_link : G.IsLink e₀.val (cyc p).val (cyc q).val) :
    ∃ M : Set E(G), G.IsPerfectMatching M ∧ M ⊆ M₁ ∪ M₂ ∪ M₃ ∧ ¬ (M ⊆ M₁ ∨ M ⊆ M₂ ∨ M ⊆ M₃) := by
  wlog hpq : p.val < q.val generalizing p q
  · exact this hpq_par.symm he₀_link.symm
      (lt_of_le_of_ne (le_of_not_gt hpq) fun h ↦ hpq_par (h ▸ rfl))
  have hL0 : 0 < L := by omega
  let K : Finset (Fin (2 * L)) := {p, q}
  let I : Set (Fin (2 * L)) := {i |
    (p.val < i.val ∧ i.val < q.val ∧ (i.val - (p.val + 1)) % 2 = 0) ∨
    (q.val < i.val ∧ (i.val - (q.val + 1)) % 2 = 0) ∨
    (i.val < p.val ∧ (2 * L - (q.val + 1) + i.val) % 2 = 0)}
  refine cycle_chord_matching h13 h23 hL0 hstep hlink (S₀ := {e₀}) (isMatching_def.2
    ⟨fun e _ x hx ↦ G.not_isLoopAt e.val x hx, fun _ he _ hf hef _ _ ↦
      hef ((Set.mem_singleton_iff.1 he).trans (Set.mem_singleton_iff.1 hf).symm)⟩)
    (Set.singleton_subset_iff.2 he₀) (Set.singleton_nonempty e₀) (K := K) ?_
    ((Finset.card_le_two).trans_lt (by omega)) (I := I) ?_ ?_ ?_
  · ext x; simp only [mem_matchingSupport, K, Set.mem_singleton_iff, exists_eq_left,
      Set.mem_image, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun hx ↦ (hx.eq_or_eq_of_isLink he₀_link).elim
        (fun h ↦ ⟨p, Or.inl rfl, h.symm⟩) (fun h ↦ ⟨q, Or.inr rfl, h.symm⟩),
      fun ⟨_, hi, hx⟩ ↦ hx ▸ hi.elim (· ▸ he₀_link.inc_left) (· ▸ he₀_link.inc_right)⟩
  · intro i hi hn; simp only [Set.mem_ofPred_eq, I] at hi hn
    have hnv := nextIdx_val hL0 i; split_ifs at hnv <;> rcases hi with h | h | h <;>
      rcases hn with h' | h' | h' <;> omega
  · intro i hi; simp only [Set.mem_ofPred_eq, I] at hi
    simp only [K, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, nextIdx_val hL0 i]
    split_ifs <;> rcases hi with h | h | h <;> constructor <;> rintro (h1 | h2) <;> omega
  · intro j hjK
    simp only [K, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, not_or] at hjK
    by_cases hj : j ∈ I; · exact Or.inl hj
    exact Or.inr ⟨prevIdx hL0 j,
      (by simp only [Set.mem_ofPred_eq, I, prevIdx] at hj ⊢; split_ifs <;> omega),
      nextIdx_prevIdx hL0 j⟩

private theorem mixed_matching_of_four_intervals {G : Graph V E} [G.Loopless]
    {M₁ M₂ M₃ : Set E(G)} (h13 : Disjoint M₁ M₃) (h23 : Disjoint M₂ M₃)
    {L : ℕ} (hL : 2 < L) {cyc : Fin (2 * L) ≃ V(G)} {stepEdge : Fin (2 * L) → E(G)}
    (hstep : ∀ i : Fin (2 * L), stepEdge i ∈ if i.val % 2 = 0 then M₁ else M₂)
    (hlink : ∀ i : Fin (2 * L),
      G.IsLink (stepEdge i).val (cyc i).val (cyc (nextIdx (by omega) i)).val)
    {e₀ e₁ : E(G)} (he₀ : e₀ ∈ M₃) (he₁ : e₁ ∈ M₃)
    {x₁ b k₃ : ℕ} (hk₁ : x₁ = 2 * (x₁ / 2) + 1) (hx₃ : 2 * k₃ + 1 < 2 * L)
    (hord : 0 < x₁ ∧ x₁ < 2 * b ∧ 2 * b < 2 * k₃ + 1)
    (he₀_link : G.IsLink e₀.val (cyc ⟨0, by omega⟩).val (cyc ⟨2 * b, by omega⟩).val)
    (he₁_link : G.IsLink e₁.val (cyc ⟨x₁, by omega⟩).val (cyc ⟨2 * k₃ + 1, hx₃⟩).val) :
    ∃ M : Set E(G), G.IsPerfectMatching M ∧ M ⊆ M₁ ∪ M₂ ∪ M₃ ∧ ¬ (M ⊆ M₁ ∨ M ⊆ M₂ ∨ M ⊆ M₃) := by
  have hL0 : 0 < L := by omega
  let x₃ := 2 * k₃ + 1
  let p0 : Fin (2 * L) := ⟨0, by omega⟩; let p1 : Fin (2 * L) := ⟨x₁, by omega⟩
  let p2 : Fin (2 * L) := ⟨2 * b, by omega⟩; let p3 : Fin (2 * L) := ⟨x₃, hx₃⟩
  let K : Finset (Fin (2 * L)) := {p0, p1, p2, p3}
  let I : Set (Fin (2 * L)) := {i |
    (0 < i.val ∧ i.val < x₁ ∧ i.val % 2 = 1) ∨ (x₁ < i.val ∧ i.val < 2 * b ∧ i.val % 2 = 0) ∨
    (2 * b < i.val ∧ i.val < x₃ ∧ i.val % 2 = 1) ∨ (x₃ < i.val ∧ i.val % 2 = 0)}
  have hnext (i : Fin (2 * L)) (hi : i ∈ I) : (nextIdx hL0 i).val = i.val + 1 := by
    dsimp only [nextIdx]; exact Nat.mod_eq_of_lt (by rcases hi with h | h | h | h <;> omega)
  refine cycle_chord_matching h13 h23 hL0 hstep hlink (S₀ := {e₀, e₁}) ?_
    (fun _ he ↦ he.elim (· ▸ he₀) (· ▸ he₁)) ⟨e₀, Or.inl rfl⟩ (K := K) ?_
    (by have h4 : K.card ≤ 4 := (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two))); omega)
    (I := I) ?_ ?_ ?_
  · refine isMatching_def.2
      ⟨fun e _ x hx ↦ G.not_isLoopAt e.val x hx, fun e he f hf hef x ⟨hex, hfx⟩ ↦ ?_⟩
    have hdisj_e (h0 : G.Inc e₀.val x) (h1 : G.Inc e₁.val x) : False := by
      rcases h0.eq_or_eq_of_isLink he₀_link with h | h <;>
        rcases h1.eq_or_eq_of_isLink he₁_link with h' | h' <;>
        · have hv := congrArg Fin.val (cyc.injective (Subtype.ext (h.symm.trans h'))); dsimp at hv
          omega
    rcases he with rfl | rfl <;> rcases hf with rfl | rfl
    exacts [hef rfl, False.elim (hdisj_e hex hfx), False.elim (hdisj_e hfx hex), hef rfl]
  · ext v; simp only [mem_matchingSupport, K, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_image, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, fun ⟨_, hi, hv⟩ ↦ hv ▸ hi.elim (· ▸ ⟨e₀, Or.inl rfl, he₀_link.inc_left⟩)
      (fun h ↦ h.elim (· ▸ ⟨e₁, Or.inr rfl, he₁_link.inc_left⟩)
        (fun h ↦ h.elim (· ▸ ⟨e₀, Or.inl rfl, he₀_link.inc_right⟩)
          (· ▸ ⟨e₁, Or.inr rfl, he₁_link.inc_right⟩)))⟩
    rintro ⟨e, rfl | rfl, hev⟩
    exacts [(hev.eq_or_eq_of_isLink he₀_link).elim
        (fun h ↦ ⟨p0, Or.inl rfl, h.symm⟩) (fun h ↦ ⟨p2, Or.inr (Or.inr (Or.inl rfl)), h.symm⟩),
      (hev.eq_or_eq_of_isLink he₁_link).elim (fun h ↦ ⟨p1, Or.inr (Or.inl rfl), h.symm⟩)
        (fun h ↦ ⟨p3, Or.inr (Or.inr (Or.inr rfl)), h.symm⟩)]
  · intro i hi hn; have := hnext i hi
    rcases hi with h | h | h | h <;> rcases hn with h' | h' | h' | h' <;> omega
  · intro i hi; have hn := hnext i hi
    simp only [K, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, p0, p1, p2, p3, hn]
    rcases hi with h | h | h | h <;> constructor <;> rintro (h0 | h1 | h2 | h3) <;> omega
  · intro j hjK; simp only [K, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
      p0, p1, p2, p3, not_or] at hjK
    by_cases hj : j ∈ I; · exact Or.inl hj
    exact Or.inr ⟨prevIdx hL0 j,
      (by simp only [Set.mem_ofPred_eq, I, prevIdx] at hj ⊢; split_ifs <;> omega),
      nextIdx_prevIdx hL0 j⟩

private theorem altCycle_partner_parity {G : Graph V E} {Mₐ M_b : Set E(G)}
    (hₐ : G.IsPerfectMatching Mₐ) (h_b : G.IsPerfectMatching M_b)
    {L : ℕ} (hL : 0 < L) {cyc : Fin (2 * L) ≃ V(G)} {stepEdge : Fin (2 * L) → E(G)}
    (hstep : ∀ i : Fin (2 * L), stepEdge i ∈ if i.val % 2 = 0 then Mₐ else M_b)
    (hlink : ∀ i : Fin (2 * L), G.IsLink (stepEdge i).val (cyc i).val (cyc (nextIdx hL i)).val)
    (v : V(G)) :
    (cyc.symm (pmPartner hₐ v)).val % 2 ≠ (cyc.symm v).val % 2 ∧
    (cyc.symm (pmPartner h_b v)).val % 2 ≠ (cyc.symm v).val % 2 := by
  let idx := cyc.symm v
  have hfi : G.IsLink (stepEdge idx).val v.val (cyc (nextIdx hL idx)).val :=
    cyc.apply_symm_apply v ▸ hlink idx
  have hbi : G.IsLink (stepEdge (prevIdx hL idx)).val (cyc (prevIdx hL idx)).val v.val := by
    have hl := hlink (prevIdx hL idx); rwa [nextIdx_prevIdx hL idx, cyc.apply_symm_apply] at hl
  have hpm := prevIdx_mod2 hL idx
  by_cases he : idx.val % 2 = 0
  · have h1 := hstep idx; have h2 := hstep (prevIdx hL idx)
    simp only [he, ↓reduceIte, show ¬ (prevIdx hL idx).val % 2 = 0 by omega] at h1 h2
    rw [pmPartner_eq_of_isLink hₐ h1 hfi, pmPartner_eq_of_isLink h_b h2 hbi.symm]
    simpa using ⟨nextIdx_mod2 hL idx, hpm⟩
  · have h1 := hstep (prevIdx hL idx); have h2 := hstep idx
    simp only [he, ↓reduceIte, show (prevIdx hL idx).val % 2 = 0 by omega] at h1 h2
    rw [pmPartner_eq_of_isLink hₐ h1 hbi.symm, pmPartner_eq_of_isLink h_b h2 hfi]
    simpa using ⟨hpm, nextIdx_mod2 hL idx⟩

private theorem exists_out_of_fpf_invol {α : Type*}
    (g : α → α) (hg_invol : Function.Involutive g) (hg_nofix : ∀ x, g x ≠ x)
    (S : Finset α) (hodd : S.card % 2 = 1) : ∃ x ∈ S, g x ∉ S := by
  classical
  by_contra hclosed; push Not at hclosed
  have hpar (s : Finset α) : (∀ x ∈ s, g x ∈ s) → Even s.card := by
    induction s using Finset.strongInduction with | H s ih =>
    intro hs; rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩; · simp
    let s' := (s.erase x).erase (g x)
    have h1 := Finset.card_erase_add_one hx
    have h2 := Finset.card_erase_add_one (Finset.mem_erase.2 ⟨hg_nofix x, hs x hx⟩)
    have hss : s' ⊂ s := Finset.ssubset_iff_subset_ne.2 ⟨(Finset.erase_subset _ _).trans
      (Finset.erase_subset _ _),
      fun h ↦ (Finset.mem_erase.1 (Finset.mem_erase.1 (h ▸ hx)).2).1 rfl⟩
    rw [show s.card = s'.card + 2 by dsimp only [s']; omega]
    refine (ih s' hss fun y hy ↦ ?_).add even_two
    have hy1 := Finset.mem_erase.1 hy; have hy2 := Finset.mem_erase.1 hy1.2
    exact Finset.mem_erase.2 ⟨fun h ↦ hy2.1 (by rw [← hg_invol y, h, hg_invol]),
      Finset.mem_erase.2 ⟨fun h ↦ hy1.1 (hg_invol y ▸ h ▸ rfl), hs y hy2.2⟩⟩
  have hev := hpar S hclosed; rw [Nat.even_iff] at hev; omega

/-- **Bogdanov's (2017) three-matching theorem**: in any finite loopless multigraph on strictly
more than `4` actual vertices, any three pairwise disjoint perfect matchings `M₁, M₂, M₃` yield
a fourth perfect matching contained in `M₁ ∪ M₂ ∪ M₃` and not contained in any single `Mᵢ`. -/
theorem exists_nonmonochromatic_perfectMatching_of_three_disjoint {G : Graph V E}
    [G.Loopless] [Finite V(G)] (hV : 4 < V(G).ncard)
    {M₁ M₂ M₃ : Set E(G)} (h1 : G.IsPerfectMatching M₁) (h2 : G.IsPerfectMatching M₂)
    (h3 : G.IsPerfectMatching M₃) (h12 : Disjoint M₁ M₂) (h13 : Disjoint M₁ M₃)
    (h23 : Disjoint M₂ M₃) :
    ∃ M : Set E(G), G.IsPerfectMatching M ∧ M ⊆ M₁ ∪ M₂ ∪ M₃ ∧ ¬ (M ⊆ M₁ ∨ M ⊆ M₂ ∨ M ⊆ M₃) := by
  obtain ⟨v₀_val, hv₀⟩ : V(G).Nonempty := by rw [← Set.ncard_pos (Set.toFinite V(G))]; omega
  let v₀ : V(G) := ⟨v₀_val, hv₀⟩
  have hVcard_eq : Nat.card V(G) = V(G).ncard := by rw [← Set.ncard_coe V(G), Set.ncard_univ]
  rcases two_matchings_cycle_or_split h1 h2 h12 v₀ with
    ⟨M, hM, hM12, hn1, hn2⟩ | ⟨L12, hL12, cyc12, step12, hstep12, hlink12⟩
  · refine ⟨M, hM, hM12.trans Set.subset_union_left, ?_⟩
    rintro (h | h | h); exacts [hn1 h, hn2 h, let ⟨e, heM, _⟩ := (isPerfectMatching_def.1 hM).2 v₀
      (hM12 heM).elim (h13.notMem_of_mem_left · (h heM)) (h23.notMem_of_mem_left · (h heM))]
  · have hL12_4 : 4 < 2 * L12 := by
      have hc := Nat.card_congr cyc12; rw [Nat.card_fin, hVcard_eq] at hc; omega
    rcases two_matchings_cycle_or_split h1 h3 h13 v₀ with
      ⟨M, hM, hM13, hn1, hn3⟩ | ⟨L13, hL13, cyc13, step13, hstep13, hlink13⟩
    · refine ⟨M, hM, fun e he ↦ (hM13 he).elim (fun h ↦ Or.inl (Or.inl h)) Or.inr, ?_⟩
      rintro (h | h | h); exacts [hn1 h,
        let ⟨e, heM, _⟩ := (isPerfectMatching_def.1 hM).2 v₀
        (hM13 heM).elim (h12.notMem_of_mem_left · (h heM)) (h23.notMem_of_mem_right · (h heM)),
        hn3 h]
    · have hL13_4 : 4 < 2 * L13 := by
        have hc := Nat.card_congr cyc13; rw [Nat.card_fin, hVcard_eq] at hc; omega
      by_cases hcross12 : ∃ v : V(G), (cyc12.symm v).val % 2 ≠ (cyc12.symm (pmPartner h3 v)).val % 2
      · obtain ⟨v, hv⟩ := hcross12
        exact mixed_matching_of_cross_chord h13 h23 (by omega) hstep12 hlink12 (pmEdge_mem h3 v)
          hv (by simpa only [Equiv.apply_symm_apply] using pmPartner_isLink h3 v)
      · by_cases hcross13 :
            ∃ v : V(G), (cyc13.symm v).val % 2 ≠ (cyc13.symm (pmPartner h2 v)).val % 2
        · obtain ⟨v, hv⟩ := hcross13
          obtain ⟨M, hM, hMsub, hMnot⟩ := mixed_matching_of_cross_chord h12 h23.symm (by omega)
            hstep13 hlink13 (pmEdge_mem h2 v) hv
            (by simpa only [Equiv.apply_symm_apply] using pmPartner_isLink h2 v)
          refine ⟨M, hM, fun e he ↦ ?_, fun h ↦ hMnot ?_⟩
          · rcases hMsub he with (h | h) | h
            exacts [Or.inl (Or.inl h), Or.inr h, Or.inl (Or.inr h)]
          · rcases h with h | h | h; exacts [Or.inl h, Or.inr (Or.inr h), Or.inr (Or.inl h)]
        · push Not at hcross12 hcross13
          let β : V(G) → Bool := fun v ↦ decide ((cyc13.symm v).val % 2 = 0)
          have hβ_flip_m1 (v) : β (pmPartner h1 v) ≠ β v := by
            have := (altCycle_partner_parity h1 h3 hL13 hstep13 hlink13 v).1
            simp only [β, ne_eq, decide_eq_decide]; omega
          have hβ_flip_m3 (v) : β (pmPartner h3 v) ≠ β v := by
            have := (altCycle_partner_parity h1 h3 hL13 hstep13 hlink13 v).2
            simp only [β, ne_eq, decide_eq_decide]; omega
          have hβ_pres_m2 (v) : β (pmPartner h2 v) = β v := by
            have := hcross13 v; simp only [β, decide_eq_decide]; omega
          have hβ_step2 (k : ℕ) (hk : k < L12) : β (cyc12 ⟨2 * k, by omega⟩) =
              if k % 2 = 0 then β (cyc12 ⟨0, by omega⟩) else !(β (cyc12 ⟨0, by omega⟩)) := by
            induction k with
            | zero => simp
            | succ k ih =>
              let i0 : Fin (2 * L12) := ⟨2 * k, by omega⟩
              let i1 : Fin (2 * L12) := ⟨2 * k + 1, by omega⟩
              have hn0 : nextIdx hL12 i0 = i1 :=
                Fin.ext (by dsimp [nextIdx, i0, i1]; exact Nat.mod_eq_of_lt (by omega))
              have hn1 : nextIdx hL12 i1 = ⟨2 * (k + 1), by omega⟩ :=
                Fin.ext (by dsimp [nextIdx, i1]; exact Nat.mod_eq_of_lt (by omega))
              have hp1 : pmPartner h1 (cyc12 i0) = cyc12 i1 :=
                pmPartner_eq_of_isLink h1 (by simpa [i0] using hstep12 i0) (hn0 ▸ hlink12 i0)
              have hp2 : pmPartner h2 (cyc12 i1) = cyc12 ⟨2 * (k + 1), by omega⟩ :=
                pmPartner_eq_of_isLink h2
                  (by simpa [show ¬ i1.val % 2 = 0 by dsimp [i1]; omega] using hstep12 i1)
                  (hn1 ▸ hlink12 i1)
              have hpres := hβ_pres_m2 (cyc12 i1); rw [hp2, ← hp1] at hpres
              have hbool : ∀ a b : Bool, a ≠ b → a = !b := by decide
              rw [hpres, hbool _ _ (hβ_flip_m1 _), ih (by omega)]
              rcases Nat.mod_two_eq_zero_or_one k with hm | hm <;> simp [hm, Nat.add_mod]
          let q0 := cyc12.symm (pmPartner h3 (cyc12 ⟨0, by omega⟩))
          have hq0_even : q0.val % 2 = 0 := by
            simpa only [Equiv.symm_apply_apply, Nat.zero_mod, q0] using
              (hcross12 (cyc12 ⟨0, by omega⟩)).symm
          have hq0_ne : q0.val ≠ 0 := fun h0 ↦ pmPartner_ne h3 _
            (by rw [← cyc12.apply_symm_apply (pmPartner h3 _)]; exact congrArg cyc12 (Fin.ext h0))
          let b := q0.val / 2
          have hb_eq : 2 * b = q0.val := by omega
          have hb_lt : b < L12 := by omega
          have h2b : cyc12 ⟨2 * b, by omega⟩ = pmPartner h3 (cyc12 ⟨0, by omega⟩) :=
            (congrArg cyc12 (Fin.ext hb_eq)).trans (cyc12.apply_symm_apply _)
          have hb_odd : b % 2 = 1 := by
            have hβ_b := h2b ▸ hβ_flip_m3 (cyc12 ⟨0, by omega⟩)
            rw [hβ_step2 b hb_lt] at hβ_b; by_cases hbe : b % 2 = 0 <;> simp_all
          let S_odd : Finset (Fin L12) :=
            Finset.univ.image fun j : Fin b ↦ ⟨j.val, lt_trans j.isLt hb_lt⟩
          have hS_card : S_odd.card = b :=
            (Finset.card_image_of_injective _ fun _ _ h ↦ Fin.ext (Fin.mk.inj h)).trans
              (Finset.card_fin b)
          let g3 (j : Fin L12) : Fin L12 :=
            ⟨(cyc12.symm (pmPartner h3 (cyc12 ⟨2 * j.val + 1, by omega⟩))).val / 2,
              Nat.div_lt_of_lt_mul (cyc12.symm _).isLt⟩
          have hg3_eq (j : Fin L12) : (cyc12.symm (pmPartner h3
              (cyc12 ⟨2 * j.val + 1, by omega⟩))).val = 2 * (g3 j).val + 1 := by
            have hpar := hcross12 (cyc12 ⟨2 * j.val + 1, by omega⟩)
            rw [Equiv.symm_apply_apply] at hpar
            change (2 * j.val + 1) % 2 = _ at hpar; dsimp [g3]; omega
          have hg3_invol : Function.Involutive g3 := fun j ↦ Fin.ext (by
            have h2 : pmPartner h3 (cyc12 ⟨2 * (g3 j).val + 1, by omega⟩) =
                cyc12 ⟨2 * j.val + 1, by omega⟩ := by
              rw [show (⟨2 * (g3 j).val + 1, by omega⟩ : Fin (2 * L12)) =
                cyc12.symm (pmPartner h3 (cyc12 ⟨2 * j.val + 1, by omega⟩)) from
                Fin.ext (hg3_eq j).symm, cyc12.apply_symm_apply, pmPartner_apply_apply]
            have h3' := congrArg (fun v ↦ (cyc12.symm v).val) h2
            rw [Equiv.symm_apply_apply] at h3'; dsimp only [g3]; rw [h3']
            change (2 * j.val + 1) / 2 = j.val; omega)
          have hg3_nofix (j : Fin L12) : g3 j ≠ j := fun hfix ↦
            pmPartner_ne h3 (cyc12 ⟨2 * j.val + 1, by omega⟩) <| by
              rw [← cyc12.apply_symm_apply (pmPartner h3 _)]
              exact congrArg cyc12 (Fin.ext (by rw [hg3_eq j, hfix]))
          obtain ⟨k₁, hk₁_in, hk₃_out⟩ :=
            exists_out_of_fpf_invol g3 hg3_invol hg3_nofix S_odd (by rw [hS_card, hb_odd])
          let k₃ := g3 k₁; obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.1 hk₁_in
          have hk₃_ge : b ≤ k₃.val := by_contra fun hlt ↦ hk₃_out
            (Finset.mem_image.2 ⟨⟨k₃.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          let v0 := cyc12 ⟨0, by omega⟩; let vx1 := cyc12 ⟨2 * j₁.val + 1, by omega⟩
          have hk3_eq : cyc12 ⟨2 * k₃.val + 1, by omega⟩ = pmPartner h3 vx1 :=
            (congrArg cyc12 (Fin.ext (hg3_eq ⟨j₁.val, lt_trans j₁.isLt hb_lt⟩).symm)).trans
              (cyc12.apply_symm_apply _)
          exact mixed_matching_of_four_intervals h13 h23 (by omega) hstep12 hlink12
            (pmEdge_mem h3 v0) (pmEdge_mem h3 vx1) (x₁ := 2 * j₁.val + 1) (b := b) (k₃ := k₃.val)
            (by omega) (by omega) (by omega) (h2b ▸ pmPartner_isLink h3 v0)
            (hk3_eq ▸ pmPartner_isLink h3 vx1)

/-- **Bogdanov's (2017) theorem**: if every perfect matching of a finite loopless multigraph `G`
on strictly more than `4` actual vertices induces a monochromatic vertex coloring under `c`, then
the GHZ dimension of `(G, c)` is at most `2`. -/
theorem ghzDimension_le_two_of_no_nonmonochromatic_matching {G : Graph V E}
    [G.Loopless] [Finite V(G)] [Finite E(G)] (hV : 4 < V(G).ncard) {c : E → ℕ}
    (hno : ∀ M : Set E(G), (hM : G.IsPerfectMatching M) →
      IsMonochromaticColoring (G.inheritedColoring c hM)) :
    G.ghzDimension c ≤ 2 := by
  classical
  by_contra hgt
  obtain ⟨v₀_val, hv₀⟩ : V(G).Nonempty := by rw [← Set.ncard_pos (Set.toFinite V(G))]; omega
  let v₀ : V(G) := ⟨v₀_val, hv₀⟩
  obtain ⟨vc₁, vc₂, vc₃, hm1, hm2, hm3, h12, h13, h23⟩ :=
    (Set.two_lt_ncard_iff (G.finite_feasibleMonochromaticColorings c)).1
      (by rw [← ghzDimension_def]; omega)
  obtain ⟨hm1_ne, hm1_mono⟩ := (G.mem_feasibleMonochromaticColorings_iff c vc₁).1 hm1
  obtain ⟨hm2_ne, hm2_mono⟩ := (G.mem_feasibleMonochromaticColorings_iff c vc₂).1 hm2
  obtain ⟨hm3_ne, hm3_mono⟩ := (G.mem_feasibleMonochromaticColorings_iff c vc₃).1 hm3
  obtain ⟨M₁, hM1⟩ := hm1_ne; obtain ⟨M₂, hM2⟩ := hm2_ne; obtain ⟨M₃, hM3⟩ := hm3_ne
  have hp1 := (G.mem_matchingsOfColoring_iff_inheritedColoring c vc₁ M₁).1 hM1
  have hp2 := (G.mem_matchingsOfColoring_iff_inheritedColoring c vc₂ M₂).1 hM2
  have hp3 := (G.mem_matchingsOfColoring_iff_inheritedColoring c vc₃ M₃).1 hM3
  have hne_val {a b : V(G) → ℕ} (ha : IsMonochromaticColoring a) (hb : IsMonochromaticColoring b)
      (hne : a ≠ b) : a v₀ ≠ b v₀ :=
    fun hv ↦ hne (funext fun v ↦ by
      rw [(isMonochromaticColoring_def a).1 ha v v₀,
        (isMonochromaticColoring_def b).1 hb v v₀, hv])
  have hk12 := hne_val hm1_mono hm2_mono h12
  have hk13 := hne_val hm1_mono hm3_mono h13
  have hk23 := hne_val hm2_mono hm3_mono h23
  have edge_col {M : Set E(G)} (hM : G.IsPerfectMatching M) {vc : V(G) → ℕ}
      (hvc : G.inheritedColoring c hM = vc) (hm : IsMonochromaticColoring vc) {e : E(G)}
      (he : e ∈ M) : c e.val = vc v₀ := by
    obtain ⟨x, _, hl⟩ := G.exists_isLink_of_mem_edgeSet e.property
    have h1 := (G.inheritedColoring_eq_iff c hM ⟨x, hl.left_mem⟩ (c e.val)).2
      ⟨e, he, hl.inc_left, rfl⟩
    rw [hvc] at h1
    rw [← h1, (isMonochromaticColoring_def vc).1 hm ⟨x, hl.left_mem⟩ v₀]
  have hdisj {A B : Set E(G)} (hA : G.IsPerfectMatching A) (hB : G.IsPerfectMatching B)
      {va vb : V(G) → ℕ} (ha : G.inheritedColoring c hA = va) (hb : G.inheritedColoring c hB = vb)
      (hma : IsMonochromaticColoring va) (hmb : IsMonochromaticColoring vb)
      (hne : va v₀ ≠ vb v₀) : Disjoint A B := Set.disjoint_left.2 fun _ heA heB ↦
    hne ((edge_col hA ha hma heA).symm.trans (edge_col hB hb hmb heB))
  obtain ⟨M, hM, hMsub, hMnot⟩ := exists_nonmonochromatic_perfectMatching_of_three_disjoint hV
    hp1.1 hp2.1 hp3.1 (hdisj hp1.1 hp2.1 hp1.2 hp2.2 hm1_mono hm2_mono hk12)
    (hdisj hp1.1 hp3.1 hp1.2 hp3.2 hm1_mono hm3_mono hk13)
    (hdisj hp2.1 hp3.1 hp2.2 hp3.2 hm2_mono hm3_mono hk23)
  obtain ⟨e₀, he₀M, _⟩ := (isPerfectMatching_def.1 hM).2 v₀
  have hM_col (e : E(G)) (he : e ∈ M) : c e.val = c e₀.val :=
    (edge_col hM rfl (hno M hM) he).trans (edge_col hM rfl (hno M hM) he₀M).symm
  have hsub_of {A B C : Set E(G)} {va vb vc : V(G) → ℕ} (hA : G.IsPerfectMatching A)
      (hB : G.IsPerfectMatching B) (hC : G.IsPerfectMatching C)
      (ha : G.inheritedColoring c hA = va) (hb : G.inheritedColoring c hB = vb)
      (hc : G.inheritedColoring c hC = vc) (hma : IsMonochromaticColoring va)
      (hmb : IsMonochromaticColoring vb) (hmc : IsMonochromaticColoring vc)
      (hab : va v₀ ≠ vb v₀) (hac : va v₀ ≠ vc v₀) (heA : e₀ ∈ A)
      (hM' : ∀ e ∈ M, e ∈ A ∨ e ∈ B ∨ e ∈ C) : M ⊆ A := fun e heM ↦ (hM' e heM).elim id fun h ↦
    h.elim (fun hB' ↦ False.elim (hab ((edge_col hA ha hma heA).symm.trans
      ((hM_col e heM).symm.trans (edge_col hB hb hmb hB'))))) fun hC' ↦
      False.elim (hac ((edge_col hA ha hma heA).symm.trans
        ((hM_col e heM).symm.trans (edge_col hC hc hmc hC'))))
  rcases hMsub he₀M with (he1 | he2) | he3
  · exact hMnot (Or.inl (hsub_of hp1.1 hp2.1 hp3.1 hp1.2 hp2.2 hp3.2 hm1_mono hm2_mono hm3_mono
      hk12 hk13 he1 fun e he ↦ by rcases hMsub he with (h | h) | h <;> simp [h]))
  · exact hMnot (Or.inr (Or.inl (hsub_of hp2.1 hp1.1 hp3.1 hp2.2 hp1.2 hp3.2 hm2_mono hm1_mono
      hm3_mono hk12.symm hk23 he2 fun e he ↦ by rcases hMsub he with (h | h) | h <;> simp [h])))
  · exact hMnot (Or.inr (Or.inr (hsub_of hp3.1 hp1.1 hp2.1 hp3.2 hp1.2 hp2.2 hm3_mono hm1_mono
      hm2_mono hk13.symm hk23.symm he3 fun e he ↦ by
        rcases hMsub he with (h | h) | h <;> simp [h])))

end Bogdanov

end Graph

/-! ### 2. Sharpness Witness on $K_4$ -/

namespace SimpleGraph

/-- The complete graph $K_4$ attains matching index at least `3`, showing that the threshold
`4 < |V(G)|` in the Krenn--Gu conjecture is sharp. -/
theorem three_le_matchingIndex_top_fin_four :
    3 ≤ (⊤ : SimpleGraph (Fin 4)).matchingIndex := by
  let K4 := Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4))
  have hlink {e : Sym2 (Fin 4)} {x y : Fin 4} :
      K4.IsLink e x y ↔ e = s(x, y) ∧ e ∈ (⊤ : SimpleGraph (Fin 4)).edgeSet := by
    rw [Graph.ofSimpleGraph_isLink]
  have : K4.Loopless := ⟨fun _ _ hl ↦ by
    rcases hlink.1 hl with ⟨rfl, he⟩; simp at he⟩
  let c : Sym2 (Fin 4) → ℕ := fun e ↦
    if e = s(0, 1) ∨ e = s(2, 3) then 0 else if e = s(0, 2) ∨ e = s(1, 3) then 1 else 2
  let w : Sym2 (Fin 4) → ℂ := fun _ ↦ 1
  let mkE (a b : Fin 4) (hab : a ≠ b) : ↥K4.edgeSet := ⟨s(a, b), by simp [K4, hab]⟩
  have mkE_inc {a b : Fin 4} {hab : a ≠ b} (v : Fin 4) :
      K4.Inc (mkE a b hab).val v ↔ v = a ∨ v = b :=
    ⟨fun ⟨y, hl⟩ ↦ Sym2.mem_iff.1 ((show s(a, b) = s(v, y) from (hlink.1 hl).1) ▸
      Sym2.mem_mk_left v y), fun h ↦ h.elim
        (fun h ↦ ⟨b, hlink.2 ⟨by rw [h], (mkE a b hab).property⟩⟩)
        (fun h ↦ ⟨a, hlink.2 ⟨by rw [h, Sym2.eq_swap], (mkE a b hab).property⟩⟩)⟩
  let M0 : Set ↥K4.edgeSet := {mkE 0 1 (by decide), mkE 2 3 (by decide)}
  let M1 : Set ↥K4.edgeSet := {mkE 0 2 (by decide), mkE 1 3 (by decide)}
  let M2 : Set ↥K4.edgeSet := {mkE 0 3 (by decide), mkE 1 2 (by decide)}
  have hcov (v : Fin 4) : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by fin_cases v <;> decide
  have hpm_pair {a b c' d : Fin 4} (hab : a ≠ b) (hcd : c' ≠ d)
      (hd : a ≠ c' ∧ a ≠ d ∧ b ≠ c' ∧ b ≠ d)
      (hc : ∀ v : Fin 4, v = a ∨ v = b ∨ v = c' ∨ v = d) :
      K4.IsPerfectMatching {mkE a b hab, mkE c' d hcd} := by
    rw [Graph.isPerfectMatching_def, Graph.isMatching_def]
    refine ⟨⟨fun _ _ _ hx ↦ K4.not_isLoopAt _ _ hx,
        fun _ he _ hf hef _ ⟨hx, hy⟩ ↦ ?_⟩, fun v ↦ ?_⟩
    · rcases he with rfl | rfl <;> rcases hf with rfl | rfl
      · exact hef rfl
      · rw [mkE_inc (hab := hab)] at hx; rw [mkE_inc (hab := hcd)] at hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all
      · rw [mkE_inc (hab := hcd)] at hx; rw [mkE_inc (hab := hab)] at hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all
      · exact hef rfl
    · rcases hc v.val with h | h | h | h <;> [refine ⟨_, Or.inl rfl, ?_⟩;
        refine ⟨_, Or.inl rfl, ?_⟩; refine ⟨_, Or.inr rfl, ?_⟩; refine ⟨_, Or.inr rfl, ?_⟩] <;>
        simp [mkE_inc, h]
  have hpm_iff (M : Set ↥K4.edgeSet) :
      K4.IsPerfectMatching M ↔ M = M0 ∨ M = M1 ∨ M = M2 := ⟨fun hM ↦ by
    let f : Fin 4 → Fin 4 := fun i ↦ (Graph.pmPartner hM ⟨i, trivial⟩).val
    have hf_inv (i : Fin 4) : f (f i) = i :=
      congrArg Subtype.val (Graph.pmPartner_apply_apply hM ⟨i, trivial⟩)
    have hf_ne (i : Fin 4) : f i ≠ i := fun h ↦ Graph.pmPartner_ne hM ⟨i, trivial⟩ (Subtype.ext h)
    have hfi {a b : Fin 4} (h : f a = b) : f b = a := h ▸ hf_inv _
    have hedge (i : Fin 4) : (Graph.pmEdge hM ⟨i, trivial⟩).val = s(i, f i) :=
      (hlink.1 (Graph.pmPartner_isLink hM ⟨i, trivial⟩)).1
    have heq {u v : Fin 4} (huv : u ≠ v) (h : f u = v) :
        mkE u v huv = Graph.pmEdge hM ⟨u, trivial⟩ := Subtype.ext (by simp [mkE, hedge, h])
    have hmk {a b c' d : Fin 4} (hab : a ≠ b) (hcd : c' ≠ d) (ha : f a = b) (hb : f b = a)
        (hc' : f c' = d) (hd : f d = c') (hc4 : ∀ i : Fin 4, i = a ∨ i = b ∨ i = c' ∨ i = d) :
        M = {mkE a b hab, mkE c' d hcd} := by
      ext e; refine ⟨fun he ↦ ?_, fun h ↦ h.elim
        (fun h ↦ by rw [h, heq hab ha]; exact Graph.pmEdge_mem hM _)
        (fun h ↦ by rw [h, heq hcd hc']; exact Graph.pmEdge_mem hM _)⟩
      obtain ⟨x, _, hl⟩ := K4.exists_isLink_of_mem_edgeSet e.property
      have hx := (Graph.pmEdge_unique hM he (v := ⟨x, trivial⟩) hl.inc_left).symm
      rcases hc4 x with rfl | rfl | rfl | rfl <;> [left; left; right; right] <;>
        exact Subtype.ext (hx.symm ▸ (hedge _).trans (by simp [mkE, *, Sym2.eq_swap]))
    rcases hcov (f 0) with h0 | h0 | h0 | h0
    · exact absurd h0 (hf_ne 0)
    · have h2 : f 2 = 3 := by rcases hcov (f 2) with h | h | h | h <;>
        first | exact h | exact absurd (hfi h) (by simp [h0, hfi h0]) | exact absurd h (hf_ne 2)
      exact Or.inl (hmk (by decide) (by decide) h0 (hfi h0) h2 (hfi h2) hcov)
    · have h1 : f 1 = 3 := by rcases hcov (f 1) with h | h | h | h <;>
        first | exact h | exact absurd (hfi h) (by simp [h0, hfi h0]) | exact absurd h (hf_ne 1)
      exact Or.inr (Or.inl (hmk (by decide) (by decide) h0 (hfi h0) h1 (hfi h1)
        fun i ↦ by rcases hcov i with rfl | rfl | rfl | rfl <;> decide))
    · have h1 : f 1 = 2 := by rcases hcov (f 1) with h | h | h | h <;>
        first | exact h | exact absurd (hfi h) (by simp [h0, hfi h0]) | exact absurd h (hf_ne 1)
      exact Or.inr (Or.inr (hmk (by decide) (by decide) h0 (hfi h0) h1 (hfi h1)
        fun i ↦ by rcases hcov i with rfl | rfl | rfl | rfl <;> decide)),
    fun h ↦ by
      rcases h with rfl | rfl | rfl
      · exact hpm_pair (by decide) (by decide) (by decide) hcov
      · exact hpm_pair (by decide) (by decide) (by decide)
          fun v ↦ by rcases hcov v with rfl | rfl | rfl | rfl <;> decide
      · exact hpm_pair (by decide) (by decide) (by decide)
          fun v ↦ by rcases hcov v with rfl | rfl | rfl | rfl <;> decide⟩
  have hmc_sub {vc : ↥K4.vertexSet → ℕ} {M : Set ↥K4.edgeSet}
      (hM : M ∈ K4.matchingsOfColoring c vc) :
      (M = M0 ∧ vc = fun _ ↦ 0) ∨ (M = M1 ∧ vc = fun _ ↦ 1) ∨
        (M = M2 ∧ vc = fun _ ↦ 2) := by
    have eqc {N : Set ↥K4.edgeSet} {k : ℕ} (hN : M = N) (hk : ∀ e ∈ N, c e.val = k) :
        vc = fun _ ↦ k :=
      funext fun v ↦
        let ⟨e, he, _, hec⟩ := ((K4.mem_matchingsOfColoring_iff c vc M).1 hM).2 v
        hec.symm.trans (hk e (hN ▸ he))
    rcases (hpm_iff M).1 ((K4.mem_matchingsOfColoring_iff c vc M).1 hM).1 with rfl | rfl | rfl
    exacts [Or.inl ⟨rfl, eqc rfl (by rintro e (rfl | rfl) <;> decide)⟩,
      Or.inr (Or.inl ⟨rfl, eqc rfl (by rintro e (rfl | rfl) <;> decide)⟩),
      Or.inr (Or.inr ⟨rfl, eqc rfl (by rintro e (rfl | rfl) <;> decide)⟩)]
  have hmc_k {N : Set ↥K4.edgeSet} (k : ℕ) (hN : K4.IsPerfectMatching N)
      (hk : ∀ e ∈ N, c e.val = k) : K4.matchingsOfColoring c (fun _ ↦ k) = {N} := by
    have hN_in : N ∈ K4.matchingsOfColoring c (fun _ ↦ k) :=
      (K4.mem_matchingsOfColoring_iff c (fun _ ↦ k) N).2
        ⟨hN, fun v ↦ let ⟨e, he, hev⟩ := (Graph.isPerfectMatching_def.1 hN).2 v
          ⟨e, he, hev, hk e he⟩⟩
    ext M; refine ⟨fun hM ↦ ?_, fun h ↦ h ▸ hN_in⟩
    rcases hmc_sub hM with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;>
      rcases hmc_sub hN_in with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ <;>
      first | rfl | exact False.elim (by have := congrFun (h1.symm.trans h2) ⟨0, trivial⟩; omega)
  have hmc0 := hmc_k 0 ((hpm_iff M0).2 (Or.inl rfl)) (by rintro e (rfl | rfl) <;> decide)
  have hmc1 := hmc_k 1 ((hpm_iff M1).2 (Or.inr (Or.inl rfl))) (by rintro e (rfl | rfl) <;> decide)
  have hmc2 := hmc_k 2 ((hpm_iff M2).2 (Or.inr (Or.inr rfl))) (by rintro e (rfl | rfl) <;> decide)
  have hghz : K4.IsGhzGraph c w := (K4.isGhzGraph_def c w).2
    ⟨fun _ _ ↦ one_ne_zero, fun vc ⟨M, hM⟩ _ ↦ by
      rcases hmc_sub hM with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
        [rw [K4.coloringWeight_eq_single c w hmc0]; rw [K4.coloringWeight_eq_single c w hmc1];
         rw [K4.coloringWeight_eq_single c w hmc2]] <;> simp [K4.matchingWeight_def, w],
    fun vc hnon ↦ by
      rw [K4.coloringWeight_eq_zero_of_empty]
      refine Set.eq_empty_of_forall_notMem fun M hM ↦ hnon ?_
      rcases hmc_sub hM with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
        exact Graph.isMonochromaticColoring_const _ _⟩
  have hle : 3 ≤ {k : ℕ | (K4.matchingsOfColoring c (fun _ ↦ k)).Nonempty}.ncard := by
    rw [show (3 : ℕ) = ({0, 1, 2} : Set ℕ).ncard by rw [Set.ncard_insert_of_notMem (by simp),
      Set.ncard_insert_of_notMem (by simp), Set.ncard_singleton]]
    refine Set.ncard_le_ncard (fun k hk ↦ by rcases hk with rfl | rfl | rfl <;>
      simp only [Set.mem_ofPred_eq, hmc0, hmc1, hmc2, Set.singleton_nonempty])
      ((K4.finite_feasibleMonochromaticColorings c).image (fun vc ↦ vc ⟨0, trivial⟩) |>.subset
        fun k hk ↦ ⟨fun _ ↦ k, (K4.mem_feasibleMonochromaticColorings_iff c _).2
          ⟨hk, Graph.isMonochromaticColoring_const _ k⟩, rfl⟩)
  rw [← K4.ghzDimension_eq_ncard_colors c ⟨0, trivial⟩] at hle
  rw [SimpleGraph.matchingIndex_def]
  exact hle.trans (K4.ghzDimension_le_matchingIndex hghz)

end SimpleGraph
