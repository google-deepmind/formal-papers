/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.CrossedCube
public import PaperLib.Combinatorics.SimpleGraph.HammingIsoperimetry

import Mathlib.Tactic.Ring

/-!
# Edge Isoperimetry on Crossed Cubes $CQ_n$

This module establishes the small-set edge-isoperimetric lower bounds on the $n$-dimensional
crossed cube `SimpleGraph.crossedCubeGraph n` for vertex subsets of cardinality at least $1$,
$2$, and $3$ under standard Lean axioms.

## Main declarations

* `SimpleGraph.card_cutEdgeFinset_crossedCubeGraph_ge_of_one`: for `1 ≤ n` and
  `1 ≤ U.card ≤ 2 ^ (n - 1)`, at least `n` edges cross the cut boundary of `U`.
* `SimpleGraph.card_cutEdgeFinset_crossedCubeGraph_ge_of_two`: for `2 ≤ n` and
  `2 ≤ U.card ≤ 2 ^ (n - 1)`, at least `2 * n - 2` edges cross the cut boundary of `U`.
* `SimpleGraph.card_cutEdgeFinset_crossedCubeGraph_ge_of_three`: for `4 ≤ n` and
  `3 ≤ U.card ≤ 2 ^ (n - 1)`, at least `3 * n - 4` edges cross the cut boundary of `U`.
* Non-vacuity witness: `SimpleGraph.card_cutEdgeFinset_crossedCubeGraph_three_witness`.

## References

* Lina Ba, Heping Zhang, *The structure connectivity of Data Center Networks*, arXiv:2212.13003
  (2022) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

open Finset

private def snocBool {m : ℕ} (x : Fin m → Bool) (b : Bool) : Fin (m + 1) → Bool :=
  Fin.snoc (α := fun _ ↦ Bool) x b

private theorem snocBool_injective {m : ℕ} (b : Bool) :
    Function.Injective (fun x : Fin m → Bool ↦ snocBool x b) := fun x y h ↦
  funext fun i ↦ by simpa [snocBool] using congrFun h i.castSucc

private def crossFlip (k : ℕ) (x : Fin (k + 1) → Bool) : Fin (k + 1) → Bool :=
  (crossedCubeNbr (k + 2) (snocBool x false) (Fin.last (k + 1))) ∘ Fin.castSucc

private theorem crossFlip_apply (k : ℕ) (x : Fin (k + 1) → Bool) (j : Fin (k + 1)) :
    crossFlip k x j = if j.val % 2 = 1 then x j != x ⟨j.val - 1, by omega⟩ else x j := by
  dsimp [crossFlip]
  rw [crossedCubeNbr_apply]
  have hne : j.castSucc ≠ Fin.last (k + 1) := Fin.castSucc_ne_last j
  have hlt : j.val < (Fin.last (k + 1)).val := by rw [Fin.val_last]; exact j.isLt
  have hval : j.castSucc.val = j.val := rfl
  simp only [hne, hval, hlt, true_and, ↓reduceIte]
  split_ifs with hpar
  · have hprev : (⟨j.val - 1, by omega⟩ : Fin (k + 2)) =
        (⟨j.val - 1, by omega⟩ : Fin (k + 1)).castSucc := rfl
    simp only [snocBool, hprev, Fin.snoc_castSucc]
  · simp [snocBool]

private theorem crossFlip_involutive (k : ℕ) (x : Fin (k + 1) → Bool) :
    crossFlip k (crossFlip k x) = x := by
  funext j
  rw [crossFlip_apply]
  by_cases hpar : j.val % 2 = 1
  · have hprev : ((⟨j.val - 1, by omega⟩ : Fin (k + 1)).val % 2) ≠ 1 := by dsimp; omega
    simp only [hpar, ↓reduceIte, crossFlip_apply, hprev]
    cases x j <;> cases x ⟨j.val - 1, by omega⟩ <;> decide
  · simp only [hpar, ↓reduceIte, crossFlip_apply]

private theorem snocBool_adj_crossFlip (k : ℕ) (x : Fin (k + 1) → Bool) :
    (crossedCubeGraph (k + 2)).Adj (snocBool x false) (snocBool (crossFlip k x) true) := by
  have heq : snocBool (crossFlip k x) true =
      crossedCubeNbr (k + 2) (snocBool x false) (Fin.last (k + 1)) :=
    funext fun j ↦ Fin.lastCases (by simp [snocBool, crossedCubeNbr_apply])
      (fun i ↦ by simp [snocBool, crossFlip]) j
  exact heq ▸ crossedCubeNbr_adj (k + 2) (snocBool x false) (Fin.last (k + 1))

private theorem card_cutEdgeFinset_crossedCubeGraph_split {k : ℕ}
    (U : Finset (Fin (k + 2) → Bool)) :
    let U₀ : Finset (Fin (k + 1) → Bool) := Finset.univ.filter fun x ↦ snocBool x false ∈ U
    let U₁ : Finset (Fin (k + 1) → Bool) := Finset.univ.filter fun x ↦ snocBool x true ∈ U
    #((crossedCubeGraph (k + 1)).cutEdgeFinset U₀) +
      #((crossedCubeGraph (k + 1)).cutEdgeFinset U₁) +
      (U₀.card - U₁.card) + (U₁.card - U₀.card) ≤
      #((crossedCubeGraph (k + 2)).cutEdgeFinset U) := by
  intro U₀ U₁
  let lift : Bool → Sym2 (Fin (k + 1) → Bool) → Sym2 (Fin (k + 2) → Bool) :=
    fun b e ↦ e.map (fun x ↦ snocBool x b)
  let E₀ := ((crossedCubeGraph (k + 1)).cutEdgeFinset U₀).image (lift false)
  let E₁ := ((crossedCubeGraph (k + 1)).cutEdgeFinset U₁).image (lift true)
  let crossEdge : (Fin (k + 1) → Bool) → Sym2 (Fin (k + 2) → Bool) :=
    fun x ↦ s(snocBool x false, snocBool (crossFlip k x) true)
  let A₀ := U₀.filter fun x ↦ crossFlip k x ∉ U₁
  let A₁ := Finset.univ.filter fun x ↦ x ∉ U₀ ∧ crossFlip k x ∈ U₁
  let E_c0 := A₀.image crossEdge
  let E_c1 := A₁.image crossEdge
  have hcf_inj : Function.Injective (crossFlip k) :=
    Function.Involutive.injective (crossFlip_involutive k)
  have hcross_inj : Function.Injective crossEdge := fun x y h ↦ by
    rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact snocBool_injective false h1
    · have := congrFun h1 (Fin.last (k + 1)); simp [snocBool] at this
  have hsub_lift : ∀ (b : Bool) (W : Finset (Fin (k + 1) → Bool)),
      (∀ x, x ∈ W ↔ snocBool x b ∈ U) →
      ((crossedCubeGraph (k + 1)).cutEdgeFinset W).image (lift b) ⊆
        (crossedCubeGraph (k + 2)).cutEdgeFinset U := by
    intro b W hW e he
    rcases Finset.mem_image.1 he with ⟨e', he', rfl⟩
    obtain ⟨x, hx, y, hy, hadj, rfl⟩ := (mem_edgeBoundaryFinset_iff_exists _).1 he'
    rw [mem_edgeBoundaryFinset_iff_exists]
    refine ⟨snocBool x b, (hW x).1 hx, snocBool y b, fun h ↦ hy ((hW y).2 h), ?_, rfl⟩
    rw [crossedCubeGraph_succ_succ_adj]
    have hc : ∀ z : Fin (k + 1) → Bool, (snocBool z b) ∘ Fin.castSucc = z := fun z ↦
      funext fun i ↦ by simp [snocBool]
    simpa [snocBool, hc] using hadj
  have hsubc0 : E_c0 ⊆ (crossedCubeGraph (k + 2)).cutEdgeFinset U := by
    intro e he; rcases Finset.mem_image.1 he with ⟨x, hx, rfl⟩
    obtain ⟨hx0, hx1⟩ := Finset.mem_filter.1 hx
    rw [mem_edgeBoundaryFinset_iff_exists]
    exact ⟨snocBool x false, (Finset.mem_filter.1 hx0).2, snocBool (crossFlip k x) true,
      fun h ↦ hx1 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩), snocBool_adj_crossFlip k x, rfl⟩
  have hsubc1 : E_c1 ⊆ (crossedCubeGraph (k + 2)).cutEdgeFinset U := by
    intro e he; rcases Finset.mem_image.1 he with ⟨x, hx, rfl⟩
    obtain ⟨_, hx0, hx1⟩ := Finset.mem_filter.1 hx
    rw [mem_edgeBoundaryFinset_iff_exists]
    exact ⟨snocBool (crossFlip k x) true, (Finset.mem_filter.1 hx1).2, snocBool x false,
      fun h ↦ hx0 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩),
      (snocBool_adj_crossFlip k x).symm, Sym2.eq_swap⟩
  have hlast_E : ∀ b W e, e ∈ ((crossedCubeGraph (k + 1)).cutEdgeFinset W).image (lift b) →
      ∀ w ∈ e, w (Fin.last (k + 1)) = b := by
    intro b W e he w hw
    rcases Finset.mem_image.1 he with ⟨e', _, rfl⟩
    rcases Sym2.mem_map.1 hw with ⟨z, _, rfl⟩; simp [snocBool]
  have hdisj01 : Disjoint E₀ E₁ := Finset.disjoint_left.2 fun e h0 h1 ↦ by
    induction e using Sym2.ind with | _ x y =>
    exact Bool.false_ne_true
      ((hlast_E false _ _ h0 x (Sym2.mem_mk_left _ _)).symm.trans
        (hlast_E true _ _ h1 x (Sym2.mem_mk_left _ _)))
  have hdisj_c01 : Disjoint E_c0 E_c1 := Finset.disjoint_left.2 fun e h0 h1 ↦ by
    rcases Finset.mem_image.1 h0 with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.1 h1 with ⟨y, hy, hxy⟩
    have hxy' : x = y := hcross_inj hxy.symm
    subst hxy'
    exact (Finset.mem_filter.1 hy).2.1 (Finset.mem_filter.1 hx).1
  have hdisj_all : Disjoint (E₀ ∪ E₁) (E_c0 ∪ E_c1) := Finset.disjoint_left.2 fun e h01 hc ↦ by
    have hex : ∃ x, e = crossEdge x := by
      rcases Finset.mem_union.1 hc with h | h <;>
        rcases Finset.mem_image.1 h with ⟨x, _, rfl⟩ <;> exact ⟨x, rfl⟩
    rcases hex with ⟨x, rfl⟩
    rcases Finset.mem_union.1 h01 with h0 | h1
    · have := hlast_E false _ _ h0 (snocBool (crossFlip k x) true) (Sym2.mem_mk_right _ _)
      simp [snocBool] at this
    · have := hlast_E true _ _ h1 (snocBool x false) (Sym2.mem_mk_left _ _)
      simp [snocBool] at this
  have hle_cut : E₀.card + E₁.card + E_c0.card + E_c1.card ≤
      #((crossedCubeGraph (k + 2)).cutEdgeFinset U) := by
    have hu : (E₀ ∪ E₁ ∪ (E_c0 ∪ E_c1)).card = E₀.card + E₁.card + E_c0.card + E_c1.card := by
      rw [Finset.card_union_of_disjoint hdisj_all, Finset.card_union_of_disjoint hdisj01,
        Finset.card_union_of_disjoint hdisj_c01]; omega
    exact hu ▸ Finset.card_le_card (Finset.union_subset
      (Finset.union_subset (hsub_lift false U₀ (fun x ↦ by simp [U₀]))
        (hsub_lift true U₁ (fun x ↦ by simp [U₁])))
      (Finset.union_subset hsubc0 hsubc1))
  have hdiff_le : ∀ (P Q : Finset (Fin (k + 1) → Bool)),
      P.card - Q.card ≤ (P.filter fun x ↦ crossFlip k x ∉ Q).card := by
    intro P Q
    have hpart := Finset.card_filter_add_card_filter_not (s := P) (fun x ↦ crossFlip k x ∈ Q)
    have hle : (P.filter fun x ↦ crossFlip k x ∈ Q).card ≤ Q.card := by
      calc (P.filter fun x ↦ crossFlip k x ∈ Q).card
          = ((P.filter fun x ↦ crossFlip k x ∈ Q).image (crossFlip k)).card :=
            (Finset.card_image_of_injective _ hcf_inj).symm
        _ ≤ Q.card := Finset.card_le_card fun y hy ↦ by
            rcases Finset.mem_image.1 hy with ⟨x, hx, rfl⟩; exact (Finset.mem_filter.1 hx).2
    omega
  have hA0_ge : U₀.card - U₁.card ≤ A₀.card := hdiff_le U₀ U₁
  have hA1_ge : U₁.card - U₀.card ≤ A₁.card := by
    refine (hdiff_le U₁ U₀).trans ?_
    calc (U₁.filter fun y ↦ crossFlip k y ∉ U₀).card
        = ((U₁.filter fun y ↦ crossFlip k y ∉ U₀).image (crossFlip k)).card :=
          (Finset.card_image_of_injective _ hcf_inj).symm
      _ ≤ A₁.card := Finset.card_le_card fun x hx ↦ by
          rcases Finset.mem_image.1 hx with ⟨y, hy, rfl⟩
          obtain ⟨hy1, hy0⟩ := Finset.mem_filter.1 hy
          exact Finset.mem_filter.2
            ⟨Finset.mem_univ _, hy0, by simpa [crossFlip_involutive] using hy1⟩
  have hE0 : E₀.card = #((crossedCubeGraph (k + 1)).cutEdgeFinset U₀) :=
    Finset.card_image_of_injective _ (Sym2.map.injective (snocBool_injective false))
  have hE1 : E₁.card = #((crossedCubeGraph (k + 1)).cutEdgeFinset U₁) :=
    Finset.card_image_of_injective _ (Sym2.map.injective (snocBool_injective true))
  have hEc0 : E_c0.card = A₀.card := Finset.card_image_of_injective _ hcross_inj
  have hEc1 : E_c1.card = A₁.card := Finset.card_image_of_injective _ hcross_inj
  omega

private theorem card_split_eq {k : ℕ} (U : Finset (Fin (k + 2) → Bool)) :
    (Finset.univ.filter fun x : Fin (k + 1) → Bool ↦ snocBool x false ∈ U).card +
      (Finset.univ.filter fun x : Fin (k + 1) → Bool ↦ snocBool x true ∈ U).card = U.card := by
  let U₀ := Finset.univ.filter fun x : Fin (k + 1) → Bool ↦ snocBool x false ∈ U
  let U₁ := Finset.univ.filter fun x : Fin (k + 1) → Bool ↦ snocBool x true ∈ U
  have hdisj : Disjoint (U₀.image (fun x ↦ snocBool x false))
      (U₁.image (fun x ↦ snocBool x true)) := Finset.disjoint_left.2 fun w h0 h1 ↦ by
    rcases Finset.mem_image.1 h0 with ⟨x, _, rfl⟩
    rcases Finset.mem_image.1 h1 with ⟨y, _, hxy⟩
    have := congrFun hxy (Fin.last (k + 1)); simp [snocBool] at this
  have hunion : U₀.image (fun x ↦ snocBool x false) ∪ U₁.image (fun x ↦ snocBool x true) = U := by
    ext w; simp only [Finset.mem_union, Finset.mem_image, U₀, U₁, Finset.mem_filter,
      Finset.mem_univ, true_and]
    refine ⟨fun h ↦ h.elim (fun ⟨_, hx, h⟩ ↦ h ▸ hx) (fun ⟨_, hx, h⟩ ↦ h ▸ hx), fun hw ↦ ?_⟩
    have hsnoc : snocBool (w ∘ Fin.castSucc) (w (Fin.last (k + 1))) = w :=
      funext fun j ↦ Fin.lastCases (by simp [snocBool]) (fun i ↦ by simp [snocBool]) j
    cases hb : w (Fin.last (k + 1))
    · left; exact ⟨w ∘ Fin.castSucc, by rwa [← hb, hsnoc], by rw [← hb, hsnoc]⟩
    · right; exact ⟨w ∘ Fin.castSucc, by rwa [← hb, hsnoc], by rw [← hb, hsnoc]⟩
  conv_rhs => rw [← hunion]
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (snocBool_injective false),
    Finset.card_image_of_injective _ (snocBool_injective true)]

private theorem card_fin_bool (n : ℕ) : Fintype.card (Fin n → Bool) = 2 ^ n := by simp

private theorem two_pow_ge_succ (k : ℕ) : k + 2 ≤ 2 ^ (k + 1) := by
  induction k with
  | zero => decide
  | succ m ih =>
    have hpow : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by ring
    omega

private theorem two_pow_ge_two_mul (k : ℕ) : 2 * (k + 2) ≤ 2 ^ (k + 2) := by
  induction k with
  | zero => decide
  | succ m ih =>
    have hpow : 2 ^ (m + 1 + 2) = 2 * 2 ^ (m + 2) := by ring
    omega

private theorem two_pow_ge_three_mul (k : ℕ) : 3 * (k + 5) ≤ 2 ^ (k + 4) := by
  induction k with
  | zero => decide
  | succ m ih =>
    have hpow : 2 ^ (m + 1 + 4) = 2 * 2 ^ (m + 4) := by ring
    omega

private theorem card_cutEdgeFinset_crossedCubeGraph_ge_of_one_aux :
    ∀ {n : ℕ}, 1 ≤ n → ∀ U : Finset (Fin n → Bool),
      1 ≤ U.card → U.card ≤ 2 ^ n - 1 → n ≤ #((crossedCubeGraph n).cutEdgeFinset U)
  | 0, hn, _, _, _ => by omega
  | 1, _, U, h1, h2 => by
    obtain ⟨u, rfl⟩ := Finset.card_eq_one.1 (by omega : U.card = 1)
    have hsum := two_mul_card_internalEdgeFinset_add_card_edgeBoundaryFinset
      (crossedCubeGraph 1) {u}
    have hint : #((crossedCubeGraph 1).internalEdgeFinset {u}) = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro e he; induction e using Sym2.ind with | _ x y =>
      obtain ⟨hadj, hx, hy⟩ := (mk_mem_internalEdgeFinset _).1 he
      rw [Finset.mem_singleton] at hx hy; exact hadj.ne (hx.trans hy.symm)
    rw [hint, Finset.sum_singleton, degree_crossedCubeGraph] at hsum; omega
  | k + 2, _, U, h1, h2 => by
    have hsplit := card_cutEdgeFinset_crossedCubeGraph_split U
    have hsum := card_split_eq U
    set U₀ := Finset.univ.filter fun x : Fin (k + 1) → Bool ↦ snocBool x false ∈ U
    set U₁ := Finset.univ.filter fun x : Fin (k + 1) → Bool ↦ snocBool x true ∈ U
    have hU0_le : U₀.card ≤ 2 ^ (k + 1) := by simpa [card_fin_bool] using Finset.card_le_univ U₀
    have hU1_le : U₁.card ≤ 2 ^ (k + 1) := by simpa [card_fin_bool] using Finset.card_le_univ U₁
    have hpow : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by ring
    have h2pow := two_pow_ge_succ k
    have hsub_ge : ∀ A : Finset (Fin (k + 1) → Bool), 1 ≤ A.card → A.card ≤ 2 ^ (k + 1) - 1 →
        k + 1 ≤ #((crossedCubeGraph (k + 1)).cutEdgeFinset A) :=
      fun A ha1 ha2 ↦ card_cutEdgeFinset_crossedCubeGraph_ge_of_one_aux (by omega) A ha1 ha2
    by_cases h0 : U₀.card = 0
    · by_cases hf : U₁.card = 2 ^ (k + 1)
      · omega
      · have := hsub_ge U₁ (by omega) (by omega); omega
    · by_cases h1' : U₁.card = 0
      · by_cases hf : U₀.card = 2 ^ (k + 1)
        · omega
        · have := hsub_ge U₀ (by omega) (by omega); omega
      · by_cases hf0 : U₀.card = 2 ^ (k + 1)
        · have := hsub_ge U₁ (by omega) (by omega); omega
        · by_cases hf1 : U₁.card = 2 ^ (k + 1)
          · have := hsub_ge U₀ (by omega) (by omega); omega
          · have := hsub_ge U₀ (by omega) (by omega)
            have := hsub_ge U₁ (by omega) (by omega); omega

/-- Edge-isoperimetric lower bound for nonempty subsets of $CQ_n$ ($n \ge 1$): any subset
`1 ≤ U.card ≤ 2^(n-1)` has at least `n` cut edges. -/
theorem card_cutEdgeFinset_crossedCubeGraph_ge_of_one {n : ℕ} (hn : 1 ≤ n)
    {U : Finset (Fin n → Bool)} (h1 : 1 ≤ U.card) (h2 : U.card ≤ 2 ^ (n - 1)) :
    n ≤ #((crossedCubeGraph n).cutEdgeFinset U) := by
  have hpow : 2 ^ (n - 1) ≤ 2 ^ n - 1 := by
    cases n with
    | zero => omega
    | succ m =>
      simp only [Nat.add_sub_cancel]
      have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      have : 1 ≤ 2 ^ m := Nat.one_le_two_pow; omega
  exact card_cutEdgeFinset_crossedCubeGraph_ge_of_one_aux hn U h1 (h2.trans hpow)

private theorem card_cutEdgeFinset_crossedCubeGraph_ge_of_two_aux :
    ∀ {n : ℕ}, 2 ≤ n → ∀ U : Finset (Fin n → Bool),
      2 ≤ U.card → U.card ≤ 2 ^ n - 2 → 2 * n - 2 ≤ #((crossedCubeGraph n).cutEdgeFinset U)
  | 0, hn, _, _, _ => by omega
  | 1, hn, _, _, _ => by omega
  | 2, _, U, h1, h2 => by
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.1 (by omega : U.card = 2)
    have hsum := two_mul_card_internalEdgeFinset_add_card_edgeBoundaryFinset
      (crossedCubeGraph 2) {u, v}
    have hint : #((crossedCubeGraph 2).internalEdgeFinset {u, v}) ≤ 1 := by
      have hsub : (crossedCubeGraph 2).internalEdgeFinset {u, v} ⊆ {s(u, v)} := by
        intro e he; induction e using Sym2.ind with | _ x y =>
        obtain ⟨hadj, hx, hy⟩ := (mk_mem_internalEdgeFinset _).1 he
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy ⊢
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
          first | exact (hadj.ne rfl).elim | rfl | exact Sym2.eq_swap
      exact (Finset.card_le_card hsub).trans (by simp)
    rw [Finset.sum_pair huv, degree_crossedCubeGraph, degree_crossedCubeGraph] at hsum; omega
  | k + 3, _, U, h1, h2 => by
    suffices hhalf : ∀ W : Finset (Fin (k + 3) → Bool), 2 ≤ W.card → W.card ≤ 2 ^ (k + 2) →
        2 * (k + 3) - 2 ≤ #((crossedCubeGraph (k + 3)).cutEdgeFinset W) by
      by_cases hle : U.card ≤ 2 ^ (k + 2)
      · exact hhalf U h1 hle
      · rw [← cutEdgeFinset_compl]
        have hc : Uᶜ.card = 2 ^ (k + 3) - U.card := by rw [Finset.card_compl, card_fin_bool]
        have hpow : 2 ^ (k + 3) = 2 * 2 ^ (k + 2) := by ring
        exact hhalf Uᶜ (by omega) (by omega)
    intro W hW1 hW2
    have hsplit : #((crossedCubeGraph (k + 2)).cutEdgeFinset
        (Finset.univ.filter fun x ↦ snocBool x false ∈ W)) +
      #((crossedCubeGraph (k + 2)).cutEdgeFinset
        (Finset.univ.filter fun x ↦ snocBool x true ∈ W)) +
      ((Finset.univ.filter fun x ↦ snocBool x false ∈ W).card -
        (Finset.univ.filter fun x ↦ snocBool x true ∈ W).card) +
      ((Finset.univ.filter fun x ↦ snocBool x true ∈ W).card -
        (Finset.univ.filter fun x ↦ snocBool x false ∈ W).card) ≤
      #((crossedCubeGraph (k + 3)).cutEdgeFinset W) :=
      card_cutEdgeFinset_crossedCubeGraph_split (k := k + 1) W
    have hsum := card_split_eq (k := k + 1) W
    set W₀ := Finset.univ.filter fun x : Fin (k + 2) → Bool ↦ snocBool x false ∈ W
    set W₁ := Finset.univ.filter fun x : Fin (k + 2) → Bool ↦ snocBool x true ∈ W
    have h2pow := two_pow_ge_two_mul k
    have hside : ∀ A : Finset (Fin (k + 2) → Bool), 2 ≤ A.card → A.card ≤ 2 ^ (k + 2) →
        2 * (k + 3) - 2 ≤ #((crossedCubeGraph (k + 2)).cutEdgeFinset A) + A.card := by
      intro A hA1 hA2
      by_cases hf : A.card = 2 ^ (k + 2)
      · omega
      · by_cases hf1 : A.card = 2 ^ (k + 2) - 1
        · have := card_cutEdgeFinset_crossedCubeGraph_ge_of_one_aux (n := k + 2) (by omega) A
            (by omega) (by omega); omega
        · have := card_cutEdgeFinset_crossedCubeGraph_ge_of_two_aux (n := k + 2) (by omega) A
            hA1 (by omega); omega
    by_cases h0 : W₀.card = 0
    · have := hside W₁ (by omega) (by omega); omega
    · by_cases h1' : W₁.card = 0
      · have := hside W₀ (by omega) (by omega); omega
      · have := card_cutEdgeFinset_crossedCubeGraph_ge_of_one_aux (n := k + 2) (by omega) W₀
          (by omega) (by omega)
        have := card_cutEdgeFinset_crossedCubeGraph_ge_of_one_aux (n := k + 2) (by omega) W₁
          (by omega) (by omega); omega

/-- Edge-isoperimetric lower bound on $CQ_n$ for sets of size at least $2$:
for `2 ≤ n` and `2 ≤ U.card ≤ 2^(n-1)`, at least `2 * n - 2` edges leave `U`. -/
theorem card_cutEdgeFinset_crossedCubeGraph_ge_of_two {n : ℕ} (hn : 2 ≤ n)
    {U : Finset (Fin n → Bool)} (h1 : 2 ≤ U.card) (h2 : U.card ≤ 2 ^ (n - 1)) :
    2 * n - 2 ≤ #((crossedCubeGraph n).cutEdgeFinset U) := by
  have hpow : 2 ^ (n - 1) ≤ 2 ^ n - 2 := by
    cases n with
    | zero => omega
    | succ m =>
      simp only [Nat.add_sub_cancel]
      have h2m : 2 ≤ 2 ^ m :=
        (by decide : 2 = 2 ^ 1).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      omega
  exact card_cutEdgeFinset_crossedCubeGraph_ge_of_two_aux hn U h1 (h2.trans hpow)

private theorem card_cutEdgeFinset_crossedCubeGraph_three_of_card_three
    {U : Finset (Fin 3 → Bool)} (hU : U.card = 3) :
    5 ≤ #((crossedCubeGraph 3).cutEdgeFinset U) := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hU
  have hsum := two_mul_card_internalEdgeFinset_add_card_edgeBoundaryFinset
    (crossedCubeGraph 3) {a, b, c}
  have hdeg : ∑ v ∈ ({a, b, c} : Finset (Fin 3 → Bool)), (crossedCubeGraph 3).degree v = 9 := by
    rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc,
      degree_crossedCubeGraph, degree_crossedCubeGraph, degree_crossedCubeGraph]
    rfl
  have hsub : (crossedCubeGraph 3).internalEdgeFinset {a, b, c} ⊆ {s(a, b), s(a, c), s(b, c)} := by
    intro e he; induction e using Sym2.ind with | _ x y =>
    obtain ⟨hadj, hx, hy⟩ := (mk_mem_internalEdgeFinset _).1 he
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy ⊢
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact (hadj.ne rfl).elim | exact Or.inl rfl | exact Or.inl Sym2.eq_swap |
        exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inl Sym2.eq_swap) |
        exact Or.inr (Or.inr rfl) | exact Or.inr (Or.inr Sym2.eq_swap)
  have hint_le : #((crossedCubeGraph 3).internalEdgeFinset {a, b, c}) ≤ 2 := by
    have hlt : #((crossedCubeGraph 3).internalEdgeFinset {a, b, c}) <
        ({s(a, b), s(a, c), s(b, c)} : Finset (Sym2 (Fin 3 → Bool))).card := by
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub, fun heq ↦ ?_⟩)
      have h1 : s(a, b) ∈ (crossedCubeGraph 3).internalEdgeFinset {a, b, c} := heq.symm ▸ by simp
      have h2 : s(b, c) ∈ (crossedCubeGraph 3).internalEdgeFinset {a, b, c} := heq.symm ▸ by simp
      have h3 : s(a, c) ∈ (crossedCubeGraph 3).internalEdgeFinset {a, b, c} := heq.symm ▸ by simp
      exact not_adj_of_adj_of_adj_crossedCubeGraph ((mk_mem_internalEdgeFinset _).1 h1).1
        ((mk_mem_internalEdgeFinset _).1 h2).1 ((mk_mem_internalEdgeFinset _).1 h3).1
    have h3 : ({s(a, b), s(a, c), s(b, c)} : Finset (Sym2 (Fin 3 → Bool))).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)
    omega
  omega

private def cutLowerThree (m : ℕ) : ℕ :=
  if m = 0 ∨ m = 8 then 0
  else if m = 1 ∨ m = 7 then 3
  else if m = 3 ∨ m = 5 then 5
  else 4

private theorem cutLowerThree_le (A : Finset (Fin 3 → Bool)) :
    cutLowerThree A.card ≤ #((crossedCubeGraph 3).cutEdgeFinset A) := by
  have hle : A.card ≤ 8 := by simpa [card_fin_bool] using Finset.card_le_univ A
  unfold cutLowerThree
  split_ifs with h0 h1 h3
  · omega
  · exact card_cutEdgeFinset_crossedCubeGraph_ge_of_one_aux (n := 3) (by omega) A
      (by omega) (by omega)
  · rcases h3 with h3 | h5
    · exact card_cutEdgeFinset_crossedCubeGraph_three_of_card_three h3
    · rw [← cutEdgeFinset_compl]
      have hc : Aᶜ.card = 3 := by rw [Finset.card_compl, card_fin_bool]; omega
      exact card_cutEdgeFinset_crossedCubeGraph_three_of_card_three hc
  · exact card_cutEdgeFinset_crossedCubeGraph_ge_of_two_aux (n := 3) (by omega) A
      (by omega) (by omega)

private theorem cutLowerThree_pair_ge {a b : ℕ} (ha : a ≤ 8) (hb : b ≤ 8)
    (h1 : 3 ≤ a + b) (h2 : a + b ≤ 8) :
    8 ≤ cutLowerThree a + cutLowerThree b + (a - b) + (b - a) := by
  unfold cutLowerThree; split_ifs <;> omega

private theorem card_cutEdgeFinset_crossedCubeGraph_ge_of_three_aux :
    ∀ {n : ℕ}, 4 ≤ n → ∀ U : Finset (Fin n → Bool),
      3 ≤ U.card → U.card ≤ 2 ^ n - 3 → 3 * n - 4 ≤ #((crossedCubeGraph n).cutEdgeFinset U)
  | 0, hn, _, _, _ => by omega
  | 1, hn, _, _, _ => by omega
  | 2, hn, _, _, _ => by omega
  | 3, hn, _, _, _ => by omega
  | 4, _, U, h1, h2 => by
    suffices hhalf : ∀ W : Finset (Fin 4 → Bool), 3 ≤ W.card → W.card ≤ 8 →
        8 ≤ #((crossedCubeGraph 4).cutEdgeFinset W) by
      by_cases hle : U.card ≤ 8
      · exact hhalf U h1 hle
      · rw [← cutEdgeFinset_compl]
        have hc : Uᶜ.card = 16 - U.card := by rw [Finset.card_compl, card_fin_bool]; rfl
        exact hhalf Uᶜ (by omega) (by omega)
    intro W hW1 hW2
    have hsplit : #((crossedCubeGraph 3).cutEdgeFinset
        (Finset.univ.filter fun x ↦ snocBool x false ∈ W)) +
      #((crossedCubeGraph 3).cutEdgeFinset
        (Finset.univ.filter fun x ↦ snocBool x true ∈ W)) +
      ((Finset.univ.filter fun x ↦ snocBool x false ∈ W).card -
        (Finset.univ.filter fun x ↦ snocBool x true ∈ W).card) +
      ((Finset.univ.filter fun x ↦ snocBool x true ∈ W).card -
        (Finset.univ.filter fun x ↦ snocBool x false ∈ W).card) ≤
      #((crossedCubeGraph 4).cutEdgeFinset W) :=
      card_cutEdgeFinset_crossedCubeGraph_split (k := 2) W
    have hsum := card_split_eq (k := 2) W
    set W₀ := Finset.univ.filter fun x : Fin 3 → Bool ↦ snocBool x false ∈ W
    set W₁ := Finset.univ.filter fun x : Fin 3 → Bool ↦ snocBool x true ∈ W
    have hW0_le : W₀.card ≤ 8 := by simpa [card_fin_bool] using Finset.card_le_univ W₀
    have hW1_le : W₁.card ≤ 8 := by simpa [card_fin_bool] using Finset.card_le_univ W₁
    have hpair := cutLowerThree_pair_ge hW0_le hW1_le (by omega) (by omega)
    have h0 := cutLowerThree_le W₀
    have h1' := cutLowerThree_le W₁
    omega
  | k + 5, _, U, h1, h2 => by
    suffices hhalf : ∀ W : Finset (Fin (k + 5) → Bool), 3 ≤ W.card → W.card ≤ 2 ^ (k + 4) →
        3 * (k + 5) - 4 ≤ #((crossedCubeGraph (k + 5)).cutEdgeFinset W) by
      by_cases hle : U.card ≤ 2 ^ (k + 4)
      · exact hhalf U h1 hle
      · rw [← cutEdgeFinset_compl]
        have hc : Uᶜ.card = 2 ^ (k + 5) - U.card := by rw [Finset.card_compl, card_fin_bool]
        have hpow : 2 ^ (k + 5) = 2 * 2 ^ (k + 4) := by ring
        exact hhalf Uᶜ (by omega) (by omega)
    intro W hW1 hW2
    have hsplit : #((crossedCubeGraph (k + 4)).cutEdgeFinset
        (Finset.univ.filter fun x ↦ snocBool x false ∈ W)) +
      #((crossedCubeGraph (k + 4)).cutEdgeFinset
        (Finset.univ.filter fun x ↦ snocBool x true ∈ W)) +
      ((Finset.univ.filter fun x ↦ snocBool x false ∈ W).card -
        (Finset.univ.filter fun x ↦ snocBool x true ∈ W).card) +
      ((Finset.univ.filter fun x ↦ snocBool x true ∈ W).card -
        (Finset.univ.filter fun x ↦ snocBool x false ∈ W).card) ≤
      #((crossedCubeGraph (k + 5)).cutEdgeFinset W) :=
      card_cutEdgeFinset_crossedCubeGraph_split (k := k + 3) W
    have hsum := card_split_eq (k := k + 3) W
    set W₀ := Finset.univ.filter fun x : Fin (k + 4) → Bool ↦ snocBool x false ∈ W
    set W₁ := Finset.univ.filter fun x : Fin (k + 4) → Bool ↦ snocBool x true ∈ W
    have h2pow := two_pow_ge_three_mul k
    have hstep0 : ∀ A : Finset (Fin (k + 4) → Bool), 3 ≤ A.card → A.card ≤ 2 ^ (k + 4) →
        3 * (k + 5) - 4 ≤ #((crossedCubeGraph (k + 4)).cutEdgeFinset A) + A.card := by
      intro A hA1 hA2
      by_cases hf : A.card = 2 ^ (k + 4)
      · omega
      · by_cases hf1 : A.card = 2 ^ (k + 4) - 1
        · have := card_cutEdgeFinset_crossedCubeGraph_ge_of_one_aux (n := k + 4) (by omega) A
            (by omega) (by omega); omega
        · by_cases hf2 : A.card = 2 ^ (k + 4) - 2
          · have := card_cutEdgeFinset_crossedCubeGraph_ge_of_two_aux (n := k + 4) (by omega) A
              (by omega) (by omega); omega
          · have := card_cutEdgeFinset_crossedCubeGraph_ge_of_three_aux (n := k + 4) (by omega) A
              hA1 (by omega); omega
    have hstep1 : ∀ A B : Finset (Fin (k + 4) → Bool),
        B.card = 1 → 2 ≤ A.card → A.card ≤ 2 ^ (k + 4) - 1 →
        3 * (k + 5) - 4 ≤ #((crossedCubeGraph (k + 4)).cutEdgeFinset A) +
          #((crossedCubeGraph (k + 4)).cutEdgeFinset B) + (A.card - B.card) := by
      intro A B hB hA1 hA2
      have := card_cutEdgeFinset_crossedCubeGraph_ge_of_one_aux (n := k + 4) (by omega) B
        (by omega) (by omega)
      by_cases hf1 : A.card = 2 ^ (k + 4) - 1
      · have := card_cutEdgeFinset_crossedCubeGraph_ge_of_one_aux (n := k + 4) (by omega) A
          (by omega) (by omega); omega
      · have := card_cutEdgeFinset_crossedCubeGraph_ge_of_two_aux (n := k + 4) (by omega) A
          hA1 (by omega); omega
    by_cases h0 : W₀.card = 0
    · have := hstep0 W₁ (by omega) (by omega); omega
    · by_cases h1' : W₁.card = 0
      · have := hstep0 W₀ (by omega) (by omega); omega
      · by_cases hb0 : W₀.card = 1
        · have := hstep1 W₁ W₀ hb0 (by omega) (by omega); omega
        · by_cases hb1 : W₁.card = 1
          · have := hstep1 W₀ W₁ hb1 (by omega) (by omega); omega
          · have := card_cutEdgeFinset_crossedCubeGraph_ge_of_two_aux (n := k + 4) (by omega) W₀
              (by omega) (by omega)
            have := card_cutEdgeFinset_crossedCubeGraph_ge_of_two_aux (n := k + 4) (by omega) W₁
              (by omega) (by omega); omega

/-- Edge-isoperimetric lower bound on $CQ_n$ for sets of size at least $3$:
for `4 ≤ n` and `3 ≤ U.card ≤ 2^(n-1)`, at least `3 * n - 4` edges leave `U`. -/
theorem card_cutEdgeFinset_crossedCubeGraph_ge_of_three {n : ℕ} (hn : 4 ≤ n)
    {U : Finset (Fin n → Bool)} (h1 : 3 ≤ U.card) (h2 : U.card ≤ 2 ^ (n - 1)) :
    3 * n - 4 ≤ #((crossedCubeGraph n).cutEdgeFinset U) := by
  have hpow : 2 ^ (n - 1) ≤ 2 ^ n - 3 := by
    cases n with
    | zero => omega
    | succ m =>
      simp only [Nat.add_sub_cancel]
      have h2m : 8 ≤ 2 ^ m :=
        (by decide : 8 = 2 ^ 3).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      omega
  exact card_cutEdgeFinset_crossedCubeGraph_ge_of_three_aux hn U h1 (h2.trans hpow)

/-- Non-vacuity witness: a singleton in $CQ_3$ has at least $3$ cut edges, and a pair of adjacent
vertices in $CQ_4$ has at least $6$ cut edges. -/
theorem card_cutEdgeFinset_crossedCubeGraph_three_witness :
    3 ≤ #((crossedCubeGraph 3).cutEdgeFinset {(fun _ ↦ false)}) ∧
      6 ≤ #((crossedCubeGraph 4).cutEdgeFinset
        {(fun _ ↦ false), crossedCubeNbr 4 (fun _ ↦ false) 0}) := by
  refine ⟨card_cutEdgeFinset_crossedCubeGraph_ge_of_one (by decide) (by simp) (by decide), ?_⟩
  have hne : (fun _ : Fin 4 ↦ false) ≠ crossedCubeNbr 4 (fun _ ↦ false) 0 :=
    (crossedCubeNbr_adj 4 (fun _ ↦ false) 0).ne
  exact card_cutEdgeFinset_crossedCubeGraph_ge_of_two (n := 4) (by decide)
    (by rw [Finset.card_pair hne]) (by rw [Finset.card_pair hne]; decide)

end SimpleGraph
