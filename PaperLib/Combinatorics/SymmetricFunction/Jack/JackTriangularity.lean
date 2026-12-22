/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SymmetricFunction.Jack.JackSpectral

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Composition Dominance Order and Cherednik Monomial Triangularity

This module defines the dominance–lexicographic partial order on compositions
$\mathrm{Fin}\, N \to \mathbb{N}$ and proves that the Cherednik operators $\xi_i$ act
triangularly on the monomial basis of `MvPolynomial (Fin N) R`.

## Main declarations

- `TauCeti.compSortDesc`, `TauCeti.compDomLe`, `TauCeti.compLexLe`, `TauCeti.compLe`,
  `TauCeti.compLt`: composition partial order and its reflexivity, antisymmetry, transitivity,
  Robin Hood lowering, and swap lowering lemmas.
- `TauCeti.cherednikOp_monomial_triangular`: every monomial occurring in $\xi_i(x^m)$ satisfies
  $\mu \le m$ in the composition order, with diagonal coefficient $\bar{m}_i$.
-/

public section

namespace TauCeti

open Finset MvPolynomial

/-! ### Composition Dominance–Lexicographic Order -/

section CompositionOrder

/-- The nonincreasing rearrangement of a composition $\eta : \mathrm{Fin}\, N \to \mathbb{N}$. -/
@[expose] def compSortDesc {N : ℕ} (η : Fin N → ℕ) : Fin N → ℕ :=
  η ∘ Tuple.sortDesc η

/-- Dominance order on the sorted partitions underlying two compositions:
$\mu \trianglelefteq \alpha$ iff $\sum_{t \le k} \mu^+_t \le \sum_{t \le k} \alpha^+_t$ for all
$k$. -/
@[expose] def compDomLe {N : ℕ} (μ α : Fin N → ℕ) : Prop :=
  ∀ k : Fin N, ∑ t ∈ Iic k, compSortDesc μ t ≤ ∑ t ∈ Iic k, compSortDesc α t

/-- Left-to-right lexicographic order on compositions $\mathrm{Fin}\, N \to \mathbb{N}$. -/
@[expose] def compLexLe {N : ℕ} (μ α : Fin N → ℕ) : Prop :=
  μ = α ∨ ∃ i : Fin N, (∀ j < i, μ j = α j) ∧ μ i < α i

/-- Composition partial order used for nonsymmetric Jack triangularity:
$\mu \le \alpha$ iff $\mu^+ \trianglelefteq \alpha^+$, and if $\mu^+ = \alpha^+$ then
$\mu \le_{\mathrm{lex}} \alpha$. -/
@[expose] def compLe {N : ℕ} (μ α : Fin N → ℕ) : Prop :=
  compDomLe μ α ∧ (compSortDesc μ ≠ compSortDesc α ∨ compLexLe μ α)

/-- Strict composition partial order $\mu < \alpha \iff \mu \le \alpha \wedge \mu \neq \alpha$. -/
@[expose] def compLt {N : ℕ} (μ α : Fin N → ℕ) : Prop :=
  compLe μ α ∧ μ ≠ α

@[simp]
theorem compDomLe_refl {N : ℕ} (α : Fin N → ℕ) : compDomLe α α :=
  fun _ ↦ le_rfl

@[simp]
theorem compLexLe_refl {N : ℕ} (α : Fin N → ℕ) : compLexLe α α :=
  Or.inl rfl

@[simp]
theorem compLe_refl {N : ℕ} (α : Fin N → ℕ) : compLe α α :=
  ⟨compDomLe_refl α, Or.inr (compLexLe_refl α)⟩

@[simp]
theorem compLt_irrefl {N : ℕ} (α : Fin N → ℕ) : ¬ compLt α α :=
  fun h ↦ h.2 rfl

private lemma compDomLe_antisymm {N : ℕ} {μ α : Fin N → ℕ}
    (h1 : compDomLe μ α) (h2 : compDomLe α μ) :
    compSortDesc μ = compSortDesc α := by
  ext k
  have hsum : ∀ m : Fin N, ∑ t ∈ Iic m, compSortDesc μ t = ∑ t ∈ Iic m, compSortDesc α t :=
    fun m ↦ le_antisymm (h1 m) (h2 m)
  rcases eq_or_ne k.val 0 with hk0 | hkpos
  · have hIic0 : Iic k = {k} := by
      ext j; simp only [mem_Iic, mem_singleton, Fin.ext_iff, Fin.le_def]; omega
    simpa [hIic0] using hsum k
  · let k0 : Fin N := ⟨k.val - 1, by omega⟩
    have hIic : Iic k = insert k (Iic k0) := by
      ext j; simp only [mem_Iic, mem_insert, Fin.ext_iff, Fin.le_def, k0]; omega
    have hnot : k ∉ Iic k0 := by simp [mem_Iic, Fin.le_def, k0]; omega
    have hs := hsum k
    rw [hIic, Finset.sum_insert hnot, Finset.sum_insert hnot, hsum k0] at hs
    exact add_right_cancel hs

private lemma compLexLe_antisymm {N : ℕ} {μ α : Fin N → ℕ}
    (h1 : compLexLe μ α) (h2 : compLexLe α μ) : μ = α := by
  rcases h1 with rfl | ⟨i1, hpre1, hlt1⟩
  · rfl
  · rcases h2 with rfl | ⟨i2, hpre2, hlt2⟩
    · rfl
    · rcases lt_trichotomy i1 i2 with h | rfl | h
      · have := hpre2 i1 h; omega
      · omega
      · have := hpre1 i2 h; omega

private lemma compLexLe_trans {N : ℕ} {μ ν α : Fin N → ℕ}
    (h1 : compLexLe μ ν) (h2 : compLexLe ν α) : compLexLe μ α := by
  rcases h1 with rfl | ⟨i1, hpre1, hlt1⟩
  · exact h2
  · rcases h2 with rfl | ⟨i2, hpre2, hlt2⟩
    · exact Or.inr ⟨i1, hpre1, hlt1⟩
    · right
      rcases le_total i1 i2 with h | h
      · refine ⟨i1, fun j hj ↦ (hpre1 j hj).trans (hpre2 j (lt_of_lt_of_le hj h)), ?_⟩
        rcases h.eq_or_lt with rfl | hlt
        · exact lt_trans hlt1 hlt2
        · rw [← hpre2 i1 hlt]; exact hlt1
      · refine ⟨i2, fun j hj ↦ (hpre1 j (lt_of_lt_of_le hj h)).trans (hpre2 j hj), ?_⟩
        rcases h.eq_or_lt with rfl | hlt
        · exact lt_trans hlt1 hlt2
        · rw [hpre1 i2 hlt]; exact hlt2

theorem compLe_antisymm {N : ℕ} {μ α : Fin N → ℕ} (h1 : compLe μ α) (h2 : compLe α μ) :
    μ = α := by
  have hsort : compSortDesc μ = compSortDesc α := compDomLe_antisymm h1.1 h2.1
  rcases h1.2 with hne | hlex1
  · exact absurd hsort hne
  · rcases h2.2 with hne | hlex2
    · exact absurd hsort.symm hne
    · exact compLexLe_antisymm hlex1 hlex2

theorem compLe_trans {N : ℕ} {μ ν α : Fin N → ℕ} (h1 : compLe μ ν) (h2 : compLe ν α) :
    compLe μ α := by
  refine ⟨fun k ↦ (h1.1 k).trans (h2.1 k), ?_⟩
  by_cases hsort : compSortDesc μ = compSortDesc α
  · right
    have hsort1 : compSortDesc μ = compSortDesc ν :=
      compDomLe_antisymm h1.1 (fun k ↦ (h2.1 k).trans (by rw [← hsort]))
    have hsort2 : compSortDesc ν = compSortDesc α := hsort1.symm.trans hsort
    rcases h1.2 with hne | hlex1
    · exact absurd hsort1 hne
    · rcases h2.2 with hne | hlex2
      · exact absurd hsort2 hne
      · exact compLexLe_trans hlex1 hlex2
  · exact Or.inl hsort

private lemma sum_subset_le_sum_Iic_sortDesc {N : ℕ} (α : Fin N → ℕ) (k : Fin N)
    (U : Finset (Fin N)) (hcard : U.card = (Iic k).card) :
    ∑ x ∈ U, α x ≤ ∑ t ∈ Iic k, compSortDesc α t := by
  let σα := Tuple.sortDesc α
  let V : Finset (Fin N) := univ.filter (fun t ↦ σα t ∈ U)
  have hU_eq : ∑ x ∈ U, α x = ∑ t ∈ V, compSortDesc α t := by
    refine (Finset.sum_bij (fun t _ ↦ σα t) (fun t ht ↦ (mem_filter.mp ht).2)
      (fun a _ b _ hab ↦ σα.injective hab)
      (fun x hx ↦ ⟨σα.symm x, mem_filter.mpr ⟨mem_univ _, by simpa using hx⟩, by simp⟩)
      (fun _ _ ↦ rfl)).symm
  have hV_card : V.card = (Iic k).card := by
    rw [← hcard]
    exact Finset.card_bij (fun t _ ↦ σα t) (fun t ht ↦ (mem_filter.mp ht).2)
      (fun a _ b _ hab ↦ σα.injective hab)
      (fun x hx ↦ ⟨σα.symm x, mem_filter.mpr ⟨mem_univ _, by simpa using hx⟩, by simp⟩)
  have hdiff_card : (V \ Iic k).card = (Iic k \ V).card := by
    have h1 := Finset.card_sdiff_add_card_inter V (Iic k)
    have h2 := Finset.card_sdiff_add_card_inter (Iic k) V
    rw [Finset.inter_comm] at h2
    omega
  have hanti : Antitone (compSortDesc α) := Tuple.antitone_sortDesc α
  have hdiff_le : ∑ t ∈ V \ Iic k, compSortDesc α t ≤ ∑ t ∈ Iic k \ V, compSortDesc α t := by
    have hlo : ∑ t ∈ V \ Iic k, compSortDesc α t ≤ (V \ Iic k).card * compSortDesc α k := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun t ht ↦ ?_
      have hkt : k ≤ t := le_of_not_ge (fun h ↦ (mem_sdiff.mp ht).2 (mem_Iic.mpr h))
      exact hanti hkt
    have hhi : (Iic k \ V).card * compSortDesc α k ≤ ∑ t ∈ Iic k \ V, compSortDesc α t := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun t ht ↦ ?_
      exact hanti (mem_Iic.mp (mem_sdiff.mp ht).1)
    rw [hdiff_card] at hlo
    exact hlo.trans hhi
  have hV_split : ∑ t ∈ V, compSortDesc α t =
      ∑ t ∈ V \ Iic k, compSortDesc α t + ∑ t ∈ V ∩ Iic k, compSortDesc α t := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter _ _), Finset.sdiff_union_inter]
  have hIic_split : ∑ t ∈ Iic k, compSortDesc α t =
      ∑ t ∈ Iic k \ V, compSortDesc α t + ∑ t ∈ Iic k ∩ V, compSortDesc α t := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter _ _), Finset.sdiff_union_inter]
  rw [hU_eq, hV_split, hIic_split, Finset.inter_comm (Iic k) V]
  omega

theorem compLt_of_robinHood {N : ℕ} {μ α : Fin N → ℕ} {i j : Fin N}
    (hij : i ≠ j) (hrest : ∀ k, k ≠ i → k ≠ j → μ k = α k)
    (hsum : μ i + μ j = α i + α j)
    (hlo : min (α i) (α j) < μ i) (hhi : μ i < max (α i) (α j)) :
    compLt μ α := by
  have hdom : compDomLe μ α := by
    intro k
    let σμ := Tuple.sortDesc μ
    let S : Finset (Fin N) := (Iic k).image σμ
    have hS_sum : ∑ t ∈ Iic k, compSortDesc μ t = ∑ x ∈ S, μ x := by
      refine Finset.sum_bij (fun t _ ↦ σμ t) (fun t ht ↦ mem_image_of_mem σμ ht)
        (fun a _ b _ hab ↦ σμ.injective hab)
        (fun x hx ↦ by obtain ⟨a, ha, rfl⟩ := mem_image.mp hx; exact ⟨a, ha, rfl⟩)
        (fun _ _ ↦ rfl)
    have hS_card : S.card = (Iic k).card :=
      Finset.card_image_of_injective (Iic k) σμ.injective
    rw [hS_sum]
    have h_step : ∃ T : Finset (Fin N), T.card = (Iic k).card ∧ ∑ x ∈ S, μ x ≤ ∑ x ∈ T, α x := by
      by_cases hiS : i ∈ S <;> by_cases hjS : j ∈ S
      · refine ⟨S, hS_card, le_of_eq ?_⟩
        rw [← Finset.add_sum_erase _ _ hiS]
        have hj_er : j ∈ S.erase i := mem_erase.mpr ⟨hij.symm, hjS⟩
        rw [← Finset.add_sum_erase _ _ hj_er, ← Finset.add_sum_erase S α hiS,
          ← Finset.add_sum_erase (S.erase i) α hj_er]
        have h_eq : ∑ x ∈ (S.erase i).erase j, μ x = ∑ x ∈ (S.erase i).erase j, α x :=
          Finset.sum_congr rfl fun x hx ↦
            hrest x (mem_erase.mp (mem_erase.mp hx).2).1 (mem_erase.mp hx).1
        omega
      · by_cases hμi : μ i ≤ α i
        · refine ⟨S, hS_card, ?_⟩
          rw [← Finset.add_sum_erase S μ hiS, ← Finset.add_sum_erase S α hiS]
          have h_eq : ∑ x ∈ S.erase i, μ x = ∑ x ∈ S.erase i, α x :=
            Finset.sum_congr rfl fun x hx ↦
              hrest x (mem_erase.mp hx).1 (fun h ↦ hjS (h ▸ (mem_erase.mp hx).2))
          omega
        · have hαj : μ i < α j := by omega
          refine ⟨insert j (S.erase i), ?_, ?_⟩
          · have hpos : 0 < S.card := Finset.card_pos.mpr ⟨i, hiS⟩
            rw [Finset.card_insert_of_notMem (fun h ↦ hjS (mem_erase.mp h).2),
              Finset.card_erase_of_mem hiS, ← hS_card]
            omega
          · rw [← Finset.add_sum_erase S μ hiS,
              Finset.sum_insert (fun h ↦ hjS (mem_erase.mp h).2)]
            have h_eq : ∑ x ∈ S.erase i, μ x = ∑ x ∈ S.erase i, α x :=
              Finset.sum_congr rfl fun x hx ↦
                hrest x (mem_erase.mp hx).1 (fun h ↦ hjS (h ▸ (mem_erase.mp hx).2))
            omega
      · by_cases hμj : μ j ≤ α j
        · refine ⟨S, hS_card, ?_⟩
          rw [← Finset.add_sum_erase S μ hjS, ← Finset.add_sum_erase S α hjS]
          have h_eq : ∑ x ∈ S.erase j, μ x = ∑ x ∈ S.erase j, α x :=
            Finset.sum_congr rfl fun x hx ↦
              hrest x (fun h ↦ hiS (h ▸ (mem_erase.mp hx).2)) (mem_erase.mp hx).1
          omega
        · have hμj_lt : μ j < α i := by omega
          refine ⟨insert i (S.erase j), ?_, ?_⟩
          · have hpos : 0 < S.card := Finset.card_pos.mpr ⟨j, hjS⟩
            rw [Finset.card_insert_of_notMem (fun h ↦ hiS (mem_erase.mp h).2),
              Finset.card_erase_of_mem hjS, ← hS_card]
            omega
          · rw [← Finset.add_sum_erase S μ hjS,
              Finset.sum_insert (fun h ↦ hiS (mem_erase.mp h).2)]
            have h_eq : ∑ x ∈ S.erase j, μ x = ∑ x ∈ S.erase j, α x :=
              Finset.sum_congr rfl fun x hx ↦
                hrest x (fun h ↦ hiS (h ▸ (mem_erase.mp hx).2)) (mem_erase.mp hx).1
            omega
      · refine ⟨S, hS_card, le_of_eq ?_⟩
        refine Finset.sum_congr rfl fun x hx ↦
          hrest x (fun h ↦ hiS (h ▸ hx)) (fun h ↦ hjS (h ▸ hx))
    obtain ⟨T, hT_card, hST⟩ := h_step
    exact hST.trans (sum_subset_le_sum_Iic_sortDesc α k T hT_card)
  have hsq : ∑ x : Fin N, (μ x : ℤ) ^ 2 < ∑ x : Fin N, (α x : ℤ) ^ 2 := by
    have hsplit : ∀ f : Fin N → ℕ, ∑ x : Fin N, (f x : ℤ) ^ 2 =
        (f i : ℤ) ^ 2 + (f j : ℤ) ^ 2 +
          ∑ x ∈ (univ.erase i).erase j, (f x : ℤ) ^ 2 := fun f ↦ by
      rw [← Finset.add_sum_erase _ _ (mem_univ i),
        ← Finset.add_sum_erase _ _ (mem_erase.mpr ⟨hij.symm, mem_univ j⟩)]
      ring
    rw [hsplit μ, hsplit α]
    have hrest_sq : ∑ x ∈ (univ.erase i).erase j, (μ x : ℤ) ^ 2 =
        ∑ x ∈ (univ.erase i).erase j, (α x : ℤ) ^ 2 := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [hrest x (mem_erase.mp (mem_erase.mp hx).2).1 (mem_erase.mp hx).1]
    rw [hrest_sq]
    have hsumZ : (μ i : ℤ) + (μ j : ℤ) = (α i : ℤ) + (α j : ℤ) := by exact_mod_cast hsum
    have hprod : 0 < ((α i : ℤ) - (μ i : ℤ)) * ((μ i : ℤ) - (α j : ℤ)) := by
      rcases le_total (α i) (α j) with hij_le | hji_le
      · rw [min_eq_left hij_le] at hlo
        rw [max_eq_right hij_le] at hhi
        have h1 : (α i : ℤ) < (μ i : ℤ) := by exact_mod_cast hlo
        have h2 : (μ i : ℤ) < (α j : ℤ) := by exact_mod_cast hhi
        exact mul_pos_of_neg_of_neg (sub_neg.mpr h1) (sub_neg.mpr h2)
      · rw [min_eq_right hji_le] at hlo
        rw [max_eq_left hji_le] at hhi
        have h1 : (α j : ℤ) < (μ i : ℤ) := by exact_mod_cast hlo
        have h2 : (μ i : ℤ) < (α i : ℤ) := by exact_mod_cast hhi
        exact mul_pos (sub_pos.mpr h2) (sub_pos.mpr h1)
    linarith [show ((α i : ℤ) ^ 2 + (α j : ℤ) ^ 2) - ((μ i : ℤ) ^ 2 + (μ j : ℤ) ^ 2) =
        2 * (((α i : ℤ) - (μ i : ℤ)) * ((μ i : ℤ) - (α j : ℤ))) by
      have : (μ j : ℤ) = (α i : ℤ) + (α j : ℤ) - (μ i : ℤ) := by linarith
      rw [this]; ring]
  have hne_sort : compSortDesc μ ≠ compSortDesc α := by
    intro h
    have hsq_eq : ∑ x : Fin N, (compSortDesc μ x : ℤ) ^ 2 =
        ∑ x : Fin N, (compSortDesc α x : ℤ) ^ 2 := by rw [h]
    have hperm : ∀ f : Fin N → ℕ, ∑ x : Fin N, (compSortDesc f x : ℤ) ^ 2 =
        ∑ x : Fin N, (f x : ℤ) ^ 2 := fun f ↦
      Equiv.sum_comp (Tuple.sortDesc f) (fun x ↦ (f x : ℤ) ^ 2)
    rw [hperm μ, hperm α] at hsq_eq
    omega
  have hne : μ ≠ α := fun h ↦ hne_sort (by rw [h])
  exact ⟨⟨hdom, Or.inl hne_sort⟩, hne⟩

theorem compLt_swap {N : ℕ} {α : Fin N → ℕ} {a b : Fin N} (hab : a < b)
    (hlt : α b < α a) :
    compLt (α ∘ Equiv.swap a b) α := by
  have hsort : compSortDesc (α ∘ Equiv.swap a b) = compSortDesc α :=
    Tuple.comp_perm_comp_sortDesc_eq_comp_sortDesc
  have hlex : compLexLe (α ∘ Equiv.swap a b) α := by
    right
    refine ⟨a, fun j hj ↦ ?_, by simp [Equiv.swap_apply_left, hlt]⟩
    have hja : j ≠ a := hj.ne
    have hjb : j ≠ b := (lt_trans hj hab).ne
    simp [Equiv.swap_apply_of_ne_of_ne hja hjb]
  have hne : α ∘ Equiv.swap a b ≠ α := by
    intro h
    have ha := congrFun h a
    simp [Equiv.swap_apply_left] at ha
    omega
  exact ⟨⟨fun k ↦ by rw [hsort], Or.inr hlex⟩, hne⟩

theorem exists_maximal_compLe {N : ℕ} (S : Finset (Fin N →₀ ℕ)) (hS : S.Nonempty) :
    ∃ m ∈ S, ∀ x ∈ S, compLe (⇑m) (⇑x) → x = m := by
  induction S using Finset.induction with
  | empty => simp at hS
  | @insert a s has ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨a, mem_singleton_self a, fun x hx _ ↦ mem_singleton.mp hx⟩
    · obtain ⟨m, hm, hmax⟩ := ih hs
      by_cases hma : compLe (⇑m) (⇑a)
      · refine ⟨a, mem_insert_self a s, fun x hx hax ↦ ?_⟩
        rcases mem_insert.mp hx with rfl | hxs
        · rfl
        · exfalso
          have hxm : x = m := hmax x hxs (compLe_trans hma hax)
          have ham : a = m := DFunLike.coe_injective (compLe_antisymm (hxm ▸ hax) hma)
          exact has (ham ▸ hm)
      · refine ⟨m, mem_insert_of_mem hm, fun x hx hmx ↦ ?_⟩
        rcases mem_insert.mp hx with rfl | hxs
        · exact absurd hmx hma
        · exact hmax x hxs hmx

end CompositionOrder

/-! ### Triangularity of Cherednik Operators on Monomials -/

section Triangularity

variable {R : Type*} [CommRing R]

private lemma X_mul_monomial_update {σ : Type*} (i : σ) (m : σ →₀ ℕ) (a : ℕ) :
    (X i : MvPolynomial σ R) * monomial (m.update i a) 1 = monomial (m.update i (a + 1)) 1 := by
  classical
  rw [X, monomial_mul_monomial, one_mul]
  refine congrArg (fun d ↦ monomial d (1 : R)) (Finsupp.ext fun k ↦ ?_)
  by_cases hki : k = i
  · subst hki; simp [add_comm]
  · simp [hki]

private lemma divDiff_monomial_of_lt {σ : Type*} {i j : σ} (hij : i ≠ j)
    (m : σ →₀ ℕ) (hmlt : m j < m i) :
    divDiff (R := R) i j (monomial m 1) =
      ∑ r ∈ Finset.range (m i - m j),
        monomial ((m.update i (m i - 1 - r)).update j (m j + r)) 1 := by
  classical
  let F : ℕ → MvPolynomial σ R := fun r ↦ monomial ((m.update i (m i - r)).update j (m j + r)) 1
  refine (eq_divDiff_of_mul_eq hij ?_).symm
  have hstep : ∀ r ∈ Finset.range (m i - m j),
      (X i - X j : MvPolynomial σ R) *
        monomial ((m.update i (m i - 1 - r)).update j (m j + r)) 1 = F r - F (r + 1) := by
    intro r hr
    have hrm : r < m i - m j := mem_range.mp hr
    have hcomm : (m.update i (m i - 1 - r)).update j (m j + r) =
        (m.update j (m j + r)).update i (m i - 1 - r) := by
      ext k
      by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [hki, hkj, hij, hij.symm]
    have hx1 : (X i : MvPolynomial σ R) *
        monomial ((m.update i (m i - 1 - r)).update j (m j + r)) 1 = F r := by
      rw [hcomm, X_mul_monomial_update]
      refine congrArg (fun d ↦ monomial d (1 : R)) (Finsupp.ext fun k ↦ ?_)
      by_cases hki : k = i
      · subst hki; simp [hij]; omega
      · by_cases hkj : k = j
        · subst hkj; simp [hij.symm]
        · simp [hki, hkj]
    have hx2 : (X j : MvPolynomial σ R) *
        monomial ((m.update i (m i - 1 - r)).update j (m j + r)) 1 = F (r + 1) := by
      rw [X_mul_monomial_update]
      refine congrArg (fun d ↦ monomial d (1 : R)) (Finsupp.ext fun k ↦ ?_)
      by_cases hkj : k = j
      · subst hkj; simp; omega
      · by_cases hki : k = i
        · subst hki; simp [hij]; omega
        · simp [hki, hkj]
    rw [sub_mul, hx1, hx2]
  rw [mul_sum, Finset.sum_congr rfl hstep, Finset.sum_range_sub' F (m i - m j)]
  have hF0 : F 0 = monomial m 1 := by
    refine congrArg (fun d ↦ monomial d (1 : R)) (Finsupp.ext fun k ↦ ?_)
    by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [hki, hkj]
  have hFn : F (m i - m j) = swapVar i j (monomial m 1) := by
    rw [swapVar_apply, rename_monomial]
    refine congrArg (fun d ↦ monomial d (1 : R)) (Finsupp.ext fun k ↦ ?_)
    rw [Finsupp.mapDomain_equiv_apply]
    simp only [Equiv.symm_swap]
    by_cases hki : k = i
    · subst hki; simp [hij]; omega
    · by_cases hkj : k = j
      · subst hkj; simp; omega
      · simp [hki, hkj, Equiv.swap_apply_of_ne_of_ne hki hkj]
  rw [hF0, hFn]

private lemma divDiff_monomial_of_eq {σ : Type*} (i j : σ)
    (m : σ →₀ ℕ) (hmeq : m i = m j) :
    divDiff (R := R) i j (monomial m 1) = 0 := by
  classical
  by_cases hij : i = j
  · subst hij; simp
  · symm
    refine eq_divDiff_of_mul_eq hij ?_
    have hswap : swapVar i j (monomial m (1 : R)) = monomial m 1 := by
      rw [swapVar_apply, rename_monomial]
      refine congrArg (fun d ↦ monomial d (1 : R)) (Finsupp.ext fun k ↦ ?_)
      rw [Finsupp.mapDomain_equiv_apply]
      simp only [Equiv.symm_swap]
      by_cases hki : k = i
      · subst hki; simp [hmeq]
      · by_cases hkj : k = j
        · subst hkj; simp [hmeq]
        · simp [Equiv.swap_apply_of_ne_of_ne hki hkj]
    rw [mul_zero, hswap, sub_self]

private lemma X_left_mul_divDiff_monomial_lt {σ : Type*} {i j : σ} (hij : i ≠ j)
    (m : σ →₀ ℕ) (hmlt : m j < m i) :
    (X i : MvPolynomial σ R) * divDiff i j (monomial m 1) =
      ∑ r ∈ Finset.range (m i - m j),
        monomial ((m.update i (m i - r)).update j (m j + r)) 1 := by
  classical
  rw [divDiff_monomial_of_lt hij m hmlt, mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrm : r < m i - m j := mem_range.mp hr
  have hcomm : (m.update i (m i - 1 - r)).update j (m j + r) =
      (m.update j (m j + r)).update i (m i - 1 - r) := by
    ext k
    by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [hki, hkj, hij, hij.symm]
  rw [hcomm, X_mul_monomial_update]
  refine congrArg (fun d ↦ monomial d (1 : R)) (Finsupp.ext fun k ↦ ?_)
  by_cases hki : k = i
  · subst hki; simp [hij]; omega
  · by_cases hkj : k = j
    · subst hkj; simp [hij.symm]
    · simp [hki, hkj]

private lemma X_right_mul_divDiff_monomial_lt {σ : Type*} {i j : σ} (hij : i ≠ j)
    (m : σ →₀ ℕ) (hmlt : m j < m i) :
    (X j : MvPolynomial σ R) * divDiff i j (monomial m 1) =
      ∑ r ∈ Finset.range (m i - m j),
        monomial ((m.update i (m i - 1 - r)).update j (m j + 1 + r)) 1 := by
  classical
  rw [divDiff_monomial_of_lt hij m hmlt, mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [X_mul_monomial_update]
  refine congrArg (fun d ↦ monomial d (1 : R)) (Finsupp.ext fun k ↦ ?_)
  by_cases hkj : k = j
  · subst hkj; simp; omega
  · by_cases hki : k = i
    · subst hki; simp [hij]
    · simp [hki, hkj]

private lemma support_X_mul_divDiff_Iio {N : ℕ} {i j : Fin N} (hji : j < i)
    (m μ : Fin N →₀ ℕ) (hμ : μ ∈ (X i * divDiff (R := R) i j (monomial m 1)).support) :
    compLe (⇑μ) (⇑m) := by
  rcases lt_trichotomy (m j) (m i) with hlt | heq | hgt
  · rw [X_left_mul_divDiff_monomial_lt hji.ne' m hlt] at hμ
    have hex : ∃ r ∈ Finset.range (m i - m j),
        (m.update i (m i - r)).update j (m j + r) = μ := by
      by_contra hno; push Not at hno
      exact (mem_support_iff.mp hμ) (by
        simp only [coeff_sum, coeff_monomial]
        exact Finset.sum_eq_zero fun r hr ↦ by simp [(hno r hr).symm])
    obtain ⟨r, hr, hμr⟩ := hex
    subst hμr
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · have hmeq : (m.update i (m i - 0)).update j (m j + 0) = m := by
        ext k; by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [hki, hkj]
      rw [hmeq]; exact compLe_refl _
    · have hrm : r < m i - m j := mem_range.mp hr
      exact (compLt_of_robinHood hji.ne' (fun k hki hkj ↦ by simp [hki, hkj])
        (by simp [hji.ne']; omega)
        (by simp [hji.ne']; omega)
        (by simp [hji.ne']; omega)).1
  · rw [divDiff_monomial_of_eq i j m heq.symm, mul_zero, support_zero] at hμ
    simp at hμ
  · rw [divDiff_swap_indices j i, mul_neg] at hμ
    simp only [mem_support_iff, AddMonoidAlgebra.coeff_neg, neg_apply,
      neg_ne_zero] at hμ
    rw [X_right_mul_divDiff_monomial_lt hji.ne m hgt] at hμ
    have hex : ∃ r ∈ Finset.range (m j - m i),
        (m.update j (m j - 1 - r)).update i (m i + 1 + r) = μ := by
      by_contra hno; push Not at hno
      exact hμ (by
        simp only [coeff_sum, coeff_monomial]
        exact Finset.sum_eq_zero fun r hr ↦ by simp [(hno r hr).symm])
    obtain ⟨r, hr, hμr⟩ := hex
    subst hμr
    have hrm : r < m j - m i := mem_range.mp hr
    by_cases hlast : r + 1 = m j - m i
    · have hswap : (m.update j (m j - 1 - r)).update i (m i + 1 + r) =
          m.mapDomain (Equiv.swap j i) := by
        ext k
        rw [Finsupp.mapDomain_equiv_apply]
        simp only [Equiv.symm_swap]
        by_cases hki : k = i
        · subst hki; simp; omega
        · by_cases hkj : k = j
          · subst hkj; simp [hji.ne]; omega
          · simp [hki, hkj, Equiv.swap_apply_of_ne_of_ne hkj hki]
      rw [hswap]
      have hfn : ⇑(m.mapDomain (Equiv.swap j i)) = ⇑m ∘ Equiv.swap j i := by
        ext k; simp [Finsupp.mapDomain_equiv_apply]
      rw [hfn]
      exact (compLt_swap hji hgt).1
    · exact (compLt_of_robinHood hji.ne (fun k hkj hki ↦ by simp [hkj, hki])
        (by simp [hji.ne]; omega)
        (by simp [hji.ne]; omega)
        (by simp [hji.ne]; omega)).1

private lemma support_X_mul_divDiff_Ioi {N : ℕ} {i j : Fin N} (hij : i < j)
    (m μ : Fin N →₀ ℕ) (hμ : μ ∈ (X j * divDiff (R := R) i j (monomial m 1)).support) :
    compLe (⇑μ) (⇑m) := by
  rcases lt_trichotomy (m j) (m i) with hlt | heq | hgt
  · rw [X_right_mul_divDiff_monomial_lt hij.ne m hlt] at hμ
    have hex : ∃ r ∈ Finset.range (m i - m j),
        (m.update i (m i - 1 - r)).update j (m j + 1 + r) = μ := by
      by_contra hno; push Not at hno
      exact (mem_support_iff.mp hμ) (by
        simp only [coeff_sum, coeff_monomial]
        exact Finset.sum_eq_zero fun r hr ↦ by simp [(hno r hr).symm])
    obtain ⟨r, hr, hμr⟩ := hex
    subst hμr
    have hrm : r < m i - m j := mem_range.mp hr
    by_cases hlast : r + 1 = m i - m j
    · have hswap : (m.update i (m i - 1 - r)).update j (m j + 1 + r) =
          m.mapDomain (Equiv.swap i j) := by
        ext k
        rw [Finsupp.mapDomain_equiv_apply]
        simp only [Equiv.symm_swap]
        by_cases hkj : k = j
        · subst hkj; simp; omega
        · by_cases hki : k = i
          · subst hki; simp [hij.ne]; omega
          · simp [hki, hkj, Equiv.swap_apply_of_ne_of_ne hki hkj]
      rw [hswap]
      have hfn : ⇑(m.mapDomain (Equiv.swap i j)) = ⇑m ∘ Equiv.swap i j := by
        ext k; simp [Finsupp.mapDomain_equiv_apply]
      rw [hfn]
      exact (compLt_swap hij hlt).1
    · exact (compLt_of_robinHood hij.ne (fun k hki hkj ↦ by simp [hki, hkj])
        (by simp [hij.ne]; omega)
        (by simp [hij.ne]; omega)
        (by simp [hij.ne]; omega)).1
  · rw [divDiff_monomial_of_eq i j m heq.symm, mul_zero, support_zero] at hμ
    simp at hμ
  · rw [divDiff_swap_indices j i, mul_neg] at hμ
    simp only [mem_support_iff, AddMonoidAlgebra.coeff_neg, neg_apply,
      neg_ne_zero] at hμ
    rw [X_left_mul_divDiff_monomial_lt hij.ne' m hgt] at hμ
    have hex : ∃ r ∈ Finset.range (m j - m i),
        (m.update j (m j - r)).update i (m i + r) = μ := by
      by_contra hno; push Not at hno
      exact hμ (by
        simp only [coeff_sum, coeff_monomial]
        exact Finset.sum_eq_zero fun r hr ↦ by simp [(hno r hr).symm])
    obtain ⟨r, hr, hμr⟩ := hex
    subst hμr
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · have hmeq : (m.update j (m j - 0)).update i (m i + 0) = m := by
        ext k; by_cases hkj : k = j <;> by_cases hki : k = i <;> simp [hkj, hki]
      rw [hmeq]; exact compLe_refl _
    · have hrm : r < m j - m i := mem_range.mp hr
      exact (compLt_of_robinHood hij.ne' (fun k hkj hki ↦ by simp [hkj, hki])
        (by simp [hij.ne']; omega)
        (by simp [hij.ne']; omega)
        (by simp [hij.ne']; omega)).1

private lemma coeff_X_mul_divDiff_Iio_self {N : ℕ} {i j : Fin N} (hji : j < i) (m : Fin N →₀ ℕ) :
    (X i * divDiff (R := R) i j (monomial m 1)).coeff m = if m j < m i then 1 else 0 := by
  rcases lt_trichotomy (m j) (m i) with hlt | heq | hgt
  · simp only [hlt, reduceIte]
    rw [X_left_mul_divDiff_monomial_lt hji.ne' m hlt, coeff_sum]
    have h0 : 0 ∈ Finset.range (m i - m j) := mem_range.mpr (by omega)
    rw [← Finset.add_sum_erase _ _ h0]
    have hterm0 : (monomial ((m.update i (m i - 0)).update j (m j + 0)) (1 : R)).coeff m = 1 := by
      have hmeq : (m.update i (m i - 0)).update j (m j + 0) = m := by
        ext k; by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [hki, hkj]
      rw [hmeq, coeff_monomial]; simp
    have hrest : ∑ r ∈ (Finset.range (m i - m j)).erase 0,
        (monomial ((m.update i (m i - r)).update j (m j + r)) (1 : R)).coeff m = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      rw [coeff_monomial]
      have hne : (m.update i (m i - r)).update j (m j + r) ≠ m := fun h ↦ by
        have hi_eq := Finsupp.ext_iff.mp h j
        simp only [Finsupp.coe_update, Function.update_self, Nat.add_eq_left] at hi_eq
        exact (mem_erase.mp hr).1 hi_eq
      simp [hne.symm]
    rw [hterm0, hrest, add_zero]
  · rw [divDiff_monomial_of_eq i j m heq.symm, mul_zero]
    simp [heq]
  · simp only [not_lt.mpr hgt.le, reduceIte]
    rw [divDiff_swap_indices j i, mul_neg, AddMonoidAlgebra.coeff_neg, neg_apply,
      X_right_mul_divDiff_monomial_lt hji.ne m hgt, coeff_sum]
    refine neg_eq_zero.mpr (Finset.sum_eq_zero fun r _ ↦ ?_)
    rw [coeff_monomial]
    have hne : (m.update j (m j - 1 - r)).update i (m i + 1 + r) ≠ m := fun h ↦ by
      have hi_eq := Finsupp.ext_iff.mp h i
      simp at hi_eq
      omega
    simp [hne.symm]

private lemma coeff_X_mul_divDiff_Ioi_self {N : ℕ} {i j : Fin N} (hij : i < j) (m : Fin N →₀ ℕ) :
    (X j * divDiff (R := R) i j (monomial m 1)).coeff m = if m i < m j then -1 else 0 := by
  rcases lt_trichotomy (m j) (m i) with hlt | heq | hgt
  · simp only [not_lt.mpr hlt.le, reduceIte]
    rw [X_right_mul_divDiff_monomial_lt hij.ne m hlt, coeff_sum]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [coeff_monomial]
    have hne : (m.update i (m i - 1 - r)).update j (m j + 1 + r) ≠ m := fun h ↦ by
      have hj_eq := Finsupp.ext_iff.mp h j
      simp at hj_eq
      omega
    simp [hne.symm]
  · rw [divDiff_monomial_of_eq i j m heq.symm, mul_zero]
    simp [heq]
  · simp only [hgt, reduceIte]
    rw [divDiff_swap_indices j i, mul_neg, AddMonoidAlgebra.coeff_neg, neg_apply,
      X_left_mul_divDiff_monomial_lt hij.ne' m hgt, coeff_sum]
    have h0 : 0 ∈ Finset.range (m j - m i) := mem_range.mpr (by omega)
    rw [← Finset.add_sum_erase _ _ h0]
    have hterm0 : (monomial ((m.update j (m j - 0)).update i (m i + 0)) (1 : R)).coeff m = 1 := by
      have hmeq : (m.update j (m j - 0)).update i (m i + 0) = m := by
        ext k; by_cases hkj : k = j <;> by_cases hki : k = i <;> simp [hkj, hki]
      rw [hmeq, coeff_monomial]; simp
    have hrest : ∑ r ∈ (Finset.range (m j - m i)).erase 0,
        (monomial ((m.update j (m j - r)).update i (m i + r)) (1 : R)).coeff m = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      rw [coeff_monomial]
      have hne : (m.update j (m j - r)).update i (m i + r) ≠ m := fun h ↦ by
        have hi_eq := Finsupp.ext_iff.mp h i
        simp only [Finsupp.coe_update, Function.update_self, Nat.add_eq_left] at hi_eq
        exact (mem_erase.mp hr).1 hi_eq
      simp [hne.symm]
    rw [hterm0, hrest, add_zero]

/-- Triangularity of Cherednik operators on the monomial basis:
every monomial occurring in $\xi_i(x^m)$ satisfies $\mu \le m$ in the composition order, and the
diagonal coefficient at $x^m$ is the eigenvalue $\bar{m}_i$. -/
theorem cherednikOp_monomial_triangular {N : ℕ} (θ : R) (i : Fin N) (m : Fin N →₀ ℕ) :
    (∀ μ ∈ (cherednikOp N θ i (monomial m (1 : R))).support, compLe (⇑μ) (⇑m)) ∧
      (cherednikOp N θ i (monomial m (1 : R))).coeff m = cherednikEigenvalue θ (⇑m) i := by
  constructor
  · intro μ hμ
    rw [cherednikOp_apply] at hμ
    have hnz : (X i * pderiv i (monomial m (1 : R)) - C (θ * (i.val : R)) * monomial m 1 +
        C θ * (∑ j ∈ Iio i, X i * divDiff (R := R) i j (monomial m 1) +
          ∑ j ∈ Ioi i, X j * divDiff (R := R) i j (monomial m 1))).coeff μ ≠ 0 :=
      mem_support_iff.mp hμ
    by_cases h1 : (X i * pderiv i (monomial m (1 : R))).coeff μ ≠ 0
    · rw [X_mul_pderiv_monomial, nsmul_eq_mul, ← C_eq_natCast, coeff_C_mul, coeff_monomial] at h1
      split_ifs at h1 with hmeq
      · subst hmeq; exact compLe_refl _
      · exact absurd (mul_zero _) h1
    · by_cases h2 : (C (θ * (i.val : R)) * monomial m (1 : R)).coeff μ ≠ 0
      · rw [coeff_C_mul, coeff_monomial] at h2
        split_ifs at h2 with hmeq
        · subst hmeq; exact compLe_refl _
        · exact absurd (mul_zero _) h2
      · have h1z : (X i * pderiv i (monomial m (1 : R))).coeff μ = 0 := not_not.mp h1
        have h2z : (C (θ * (i.val : R)) * monomial m (1 : R)).coeff μ = 0 := not_not.mp h2
        have h3 : (C θ * (∑ j ∈ Iio i, X i * divDiff (R := R) i j (monomial m 1) +
            ∑ j ∈ Ioi i, X j * divDiff (R := R) i j (monomial m 1))).coeff μ ≠ 0 := by
          intro h3z
          apply hnz
          simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub,
            add_apply, sub_apply]
          rw [h1z, h2z, h3z, sub_zero, zero_add]
        simp only [coeff_C_mul, AddMonoidAlgebra.coeff_add, add_apply,
          coeff_sum] at h3
        have hex : (∃ j ∈ Iio i, (X i * divDiff (R := R) i j (monomial m 1)).coeff μ ≠ 0) ∨
            (∃ j ∈ Ioi i, (X j * divDiff (R := R) i j (monomial m 1)).coeff μ ≠ 0) := by
          by_contra hno
          push Not at hno
          have hs1 : ∑ j ∈ Iio i, (X i * divDiff (R := R) i j (monomial m 1)).coeff μ = 0 :=
            Finset.sum_eq_zero fun j hj ↦ hno.1 j hj
          have hs2 : ∑ j ∈ Ioi i, (X j * divDiff (R := R) i j (monomial m 1)).coeff μ = 0 :=
            Finset.sum_eq_zero fun j hj ↦ hno.2 j hj
          rw [hs1, hs2, add_zero, mul_zero] at h3
          exact h3 rfl
        rcases hex with ⟨j, hj, hne⟩ | ⟨j, hj, hne⟩
        · exact support_X_mul_divDiff_Iio (mem_Iio.mp hj) m μ (mem_support_iff.mpr hne)
        · exact support_X_mul_divDiff_Ioi (mem_Ioi.mp hj) m μ (mem_support_iff.mpr hne)
  · rw [cherednikOp_apply, AddMonoidAlgebra.coeff_add, add_apply,
      AddMonoidAlgebra.coeff_sub, sub_apply]
    rw [X_mul_pderiv_monomial, nsmul_eq_mul, ← C_eq_natCast, coeff_C_mul, coeff_monomial,
      coeff_C_mul, coeff_monomial, coeff_C_mul, AddMonoidAlgebra.coeff_add, add_apply,
      coeff_sum, coeff_sum]
    simp only [↓reduceIte, mul_one]
    have hsum1 : ∑ j ∈ Iio i, (X i * divDiff (R := R) i j (monomial m 1)).coeff m =
        (#{j : Fin N | j < i ∧ m j < m i} : R) := by
      rw [Finset.sum_congr rfl fun j hj ↦ coeff_X_mul_divDiff_Iio_self (mem_Iio.mp hj) m]
      simp only [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one, mul_zero, add_zero]
      exact congrArg (fun s : Finset (Fin N) ↦ (s.card : R)) (by ext j; simp)
    have hsum2 : ∑ j ∈ Ioi i, (X j * divDiff (R := R) i j (monomial m 1)).coeff m =
        -(#{j : Fin N | i < j ∧ m i < m j} : R) := by
      rw [Finset.sum_congr rfl fun j hj ↦ coeff_X_mul_divDiff_Ioi_self (mem_Ioi.mp hj) m]
      simp only [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_neg, mul_one, mul_zero,
        add_zero]
      exact congrArg (fun s : Finset (Fin N) ↦ -(s.card : R)) (by ext j; simp)
    have hsplit : (#{j : Fin N | j < i ∧ m j < m i} : ℕ) +
        #{j : Fin N | j < i ∧ m i ≤ m j} = i.val := by
      rw [← Finset.card_union_of_disjoint]
      · have hunion : univ.filter (fun j : Fin N ↦ j < i ∧ m j < m i) ∪
            univ.filter (fun j : Fin N ↦ j < i ∧ m i ≤ m j) =
            univ.filter (fun j : Fin N ↦ j < i) := by
          ext j; simp only [mem_union, mem_filter, mem_univ, true_and]; omega
        rw [hunion]
        have hsub : (univ.filter (fun j : Fin N ↦ j < i)).image Fin.val = Finset.range i.val := by
          ext a
          simp only [mem_image, mem_filter, mem_univ, true_and, mem_range, Fin.lt_def]
          exact ⟨fun ⟨b, hb, hab⟩ ↦ hab ▸ hb,
            fun ha ↦ ⟨⟨a, lt_trans ha i.isLt⟩, ha, rfl⟩⟩
        rw [← Finset.card_image_of_injective _ Fin.val_injective, hsub, Finset.card_range]
      · rw [Finset.disjoint_left]
        intro j hj1 hj2
        simp only [mem_filter, mem_univ, true_and] at hj1 hj2
        omega
    have hsplitR : ((#{j : Fin N | j < i ∧ m j < m i} : ℕ) : R) =
        (i.val : R) - ((#{j : Fin N | j < i ∧ m i ≤ m j} : ℕ) : R) := by
      have : ((#{j : Fin N | j < i ∧ m j < m i} +
            #{j : Fin N | j < i ∧ m i ≤ m j} : ℕ) : R) = (i.val : R) :=
        congrArg Nat.cast hsplit
      push_cast at this
      exact eq_sub_of_add_eq this
    rw [cherednikEigenvalue_apply, hsum1, hsum2, hsplitR]
    push_cast
    ring

end Triangularity

end TauCeti
