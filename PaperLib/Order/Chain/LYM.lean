module

public import PaperLib.Combinatorics.MatroidHodge.LogConcave
public import PaperLib.Order.Chain.SymmetricChain

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Normalized Matching and Rank-Density LYM Inequalities for Chain Products

This module develops Harper's normalized matching property (`Order.HasNormalizedMatching`),
abstract Lubell–Yamamoto–Meshalkin (LYM) and multi-layer $k$-Sperner inequalities on ranked finite
partial orders, Harper's log-concave product theorem for `α × Fin (s + 1)`, and the Anderson–Harper
normalized rank-density LYM and unconditional $k$-Sperner inequalities on finite products of chains
`(i : ι) → Fin (s i + 1)`:

1. **Rank-layer upward shadows and normalized matching**: `Order.rankUpShadow` and
   `Order.HasNormalizedMatching` formalize the upward rank-shadow operator and the normalized
   matching condition `#B * #(rankLayer ρ (k + 1)) ≤ #(rankUpShadow ρ k B) * #(rankLayer ρ k)`,
   together with order-isomorphism invariance (`Order.OrderIso.hasNormalizedMatching_iff`).
2. **Abstract LYM and $k$-Sperner inequalities**: From `Order.HasNormalizedMatching ρ N` alone,
   inductive shadow accumulation across rank layers establishes the slice-density and reciprocal
   rank-layer LYM bounds (`≤ 1` for antichains, `≤ k` for `k`-chain-free families via Mirsky's
   antichain partition `Finset.isChainFree_coe_iff_exists_antichain_partition`). Combined with rank
   symmetry and `IsUnimodalFin`, LYM weight minimization yields the unconditional middle-layer
   $k$-Sperner bound `#𝒜 ≤ ∑ r ∈ centralRankIndices N k, #(rankLayer ρ r)` for all `k : ℕ`.
3. **Harper's log-concave product lifting and chain products**: Discrete sliding-window
   log-concavity and a max-shift inequality on internal-zero-free log-concave sequences show that
   `× Fin (s + 1)` preserves both `Order.HasNormalizedMatching` and `IsLogConcaveFin` of rank-layer
   sizes (`Order.HasNormalizedMatching.prod_fin`). Inducting over finite index types establishes
   rank-layer positivity, rank-size log-concavity, normalized matching, antichain and $k$-Sperner
   LYM inequalities, and the unconditional middle-layer $k$-Sperner bound on
   `(i : ι) → Fin (s i + 1)`.
4. **Non-vacuity and sharpness witnesses**: Concrete witnesses on `Fin 2 → Fin 3` separate
   `Order.HasNormalizedMatching`, exhibit middle-layer equality `= 1` in the antichain LYM bound,
   and show that a $2$-element chain exceeds `1`.

## Main declarations

- `Order.rankUpShadow`, `Order.HasNormalizedMatching`,
  `Order.OrderIso.hasNormalizedMatching_iff`.
- `Order.HasNormalizedMatching.sum_card_inter_rankLayer_div_le_one_of_isAntichain`,
  `Order.HasNormalizedMatching.sum_inv_card_rankLayer_le_one_of_isAntichain`,
  `Order.HasNormalizedMatching.sum_card_inter_rankLayer_div_le_of_isChainFree`,
  `Order.HasNormalizedMatching.sum_inv_card_rankLayer_le_of_isChainFree`,
  `Order.HasNormalizedMatching.card_le_sum_centralRankIndices_of_isChainFree`.
- `Order.HasNormalizedMatching.prod_fin`,
  `Order.rankLayer_chainProdRank_nonempty`, `Order.rankLayer_chainProdRank_nonempty_iff`,
  `Order.rankLayer_chainProdRank_eq_empty_of_sum_lt`,
  `Order.card_rankLayer_chainProdRank_pos`, `Order.card_rankLayer_chainProdRank_symm`,
  `Order.hasNormalizedMatching_chainProd`, `Order.isLogConcaveFin_card_rankLayer_chainProd`.
- `Order.sum_card_inter_rankLayer_div_le_one_of_isAntichain`,
  `Order.sum_inv_card_rankLayer_le_one_of_isAntichain`,
  `Order.sum_card_inter_rankLayer_div_le_of_isChainFree`,
  `Order.sum_inv_card_rankLayer_le_of_isChainFree`,
  `Order.card_le_sum_centralRankIndices_of_isChainFree_chainProd`.
- `Order.exists_hasNormalizedMatching_and_not_fin_two_three`,
  `Order.exists_lym_eq_one_and_chain_gt_one_fin_two_three`.

## References

* Tomas Juškevičius, *The sharp form of the Kolmogorov--Rogozin inequality and a conjecture of
  Leader--Radcliffe*, arXiv:2201.09861 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset

namespace Order

/-! ### 1. Rank-layer upward shadows and the normalized matching property -/

section NormalizedMatchingDefs

variable {α : Type*} [Fintype α] [LE α]

/-- The upward rank-shadow of `B : Finset α` into `rankLayer ρ (k + 1)`, consisting of all elements
`y` of rank `k + 1` lying above at least one element `x ∈ B`. -/
@[expose] noncomputable def rankUpShadow (ρ : α → ℕ) (k : ℕ) (B : Finset α) : Finset α := by
  classical exact (rankLayer ρ (k + 1)).filter fun y ↦ ∃ x ∈ B, x ≤ y

/-- Definitional unfolding of `Order.rankUpShadow`. -/
theorem rankUpShadow_def (ρ : α → ℕ) (k : ℕ) (B : Finset α) :
    rankUpShadow ρ k B = by
      classical exact (rankLayer ρ (k + 1)).filter fun y ↦ ∃ x ∈ B, x ≤ y := rfl

/-- Membership characterization for `Order.rankUpShadow`. -/
@[simp, grind =]
theorem mem_rankUpShadow_iff {ρ : α → ℕ} {k : ℕ} {B : Finset α} {y : α} :
    y ∈ rankUpShadow ρ k B ↔ ρ y = k + 1 ∧ ∃ x ∈ B, x ≤ y := by
  classical rw [rankUpShadow_def, Finset.mem_filter, mem_rankLayer_iff]

/-- Every element of `rankUpShadow ρ k B` belongs to `rankLayer ρ (k + 1)`. -/
theorem rankUpShadow_subset_rankLayer (ρ : α → ℕ) (k : ℕ) (B : Finset α) :
    rankUpShadow ρ k B ⊆ rankLayer ρ (k + 1) := fun _ hy ↦
  mem_rankLayer_iff.mpr (mem_rankUpShadow_iff.mp hy).1

/-- The upward rank-shadow of the empty set is empty. -/
@[simp]
theorem rankUpShadow_empty (ρ : α → ℕ) (k : ℕ) : rankUpShadow ρ k ∅ = ∅ := by ext y; simp

/-- Monotonicity of `Order.rankUpShadow` in the subset argument `B`. -/
theorem rankUpShadow_mono {ρ : α → ℕ} {k : ℕ} {B₁ B₂ : Finset α} (hB : B₁ ⊆ B₂) :
    rankUpShadow ρ k B₁ ⊆ rankUpShadow ρ k B₂ := fun _ hy ↦ by
  rcases mem_rankUpShadow_iff.mp hy with ⟨hyk, x, hx, hxy⟩
  exact mem_rankUpShadow_iff.mpr ⟨hyk, x, hB hx, hxy⟩

/-- A finite ordered type `α` equipped with `ρ : α → ℕ` and top rank `N : ℕ` satisfies the
normalized matching property if every element has rank at most `N`, every rank layer `0 ≤ k ≤ N` is
nonempty, and every subset `B ⊆ rankLayer ρ k` (`k < N`) expands in normalized rank density into
`rankLayer ρ (k + 1)`. -/
@[expose] def HasNormalizedMatching (ρ : α → ℕ) (N : ℕ) : Prop :=
  (∀ x : α, ρ x ≤ N) ∧ (∀ k ≤ N, (rankLayer ρ k).Nonempty) ∧
    ∀ k < N, ∀ B : Finset α, B ⊆ rankLayer ρ k →
      #B * #(rankLayer ρ (k + 1)) ≤ #(rankUpShadow ρ k B) * #(rankLayer ρ k)

/-- Definitional unfolding of `Order.HasNormalizedMatching`. -/
theorem hasNormalizedMatching_def (ρ : α → ℕ) (N : ℕ) :
    HasNormalizedMatching ρ N = ((∀ x : α, ρ x ≤ N) ∧ (∀ k ≤ N, (rankLayer ρ k).Nonempty) ∧
      ∀ k < N, ∀ B : Finset α, B ⊆ rankLayer ρ k →
        #B * #(rankLayer ρ (k + 1)) ≤ #(rankUpShadow ρ k B) * #(rankLayer ρ k)) := rfl

/-- Characterization equivalence for `Order.HasNormalizedMatching`. -/
theorem hasNormalizedMatching_iff {ρ : α → ℕ} {N : ℕ} :
    HasNormalizedMatching ρ N ↔ (∀ x : α, ρ x ≤ N) ∧ (∀ k ≤ N, (rankLayer ρ k).Nonempty) ∧
      ∀ k < N, ∀ B : Finset α, B ⊆ rankLayer ρ k →
        #B * #(rankLayer ρ (k + 1)) ≤ #(rankUpShadow ρ k B) * #(rankLayer ρ k) := Iff.rfl

/-- Under `HasNormalizedMatching ρ N`, every element of `α` has rank at most `N`. -/
theorem HasNormalizedMatching.rank_le {ρ : α → ℕ} {N : ℕ}
    (h : HasNormalizedMatching ρ N) (x : α) : ρ x ≤ N := h.1 x

/-- Under `HasNormalizedMatching ρ N`, every rank layer `k ≤ N` is nonempty. -/
theorem HasNormalizedMatching.rankLayer_nonempty {ρ : α → ℕ} {N : ℕ}
    (h : HasNormalizedMatching ρ N) {k : ℕ} (hk : k ≤ N) : (rankLayer ρ k).Nonempty := h.2.1 k hk

/-- Under `HasNormalizedMatching ρ N`, every rank layer `k ≤ N` has positive cardinality. -/
theorem HasNormalizedMatching.card_rankLayer_pos {ρ : α → ℕ} {N : ℕ}
    (h : HasNormalizedMatching ρ N) {k : ℕ} (hk : k ≤ N) : 0 < #(rankLayer ρ k) :=
  Finset.card_pos.mpr (h.rankLayer_nonempty hk)

/-- Under `HasNormalizedMatching ρ N`, every rank layer above `N` is empty. -/
theorem HasNormalizedMatching.rankLayer_eq_empty_of_lt {ρ : α → ℕ} {N : ℕ}
    (h : HasNormalizedMatching ρ N) {k : ℕ} (hk : N < k) : rankLayer ρ k = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
    have := h.rank_le x; have := mem_rankLayer_iff.mp hx; omega

/-- Multiplicative normalized matching inequality for `B ⊆ rankLayer ρ k` (`k < N`). -/
theorem HasNormalizedMatching.card_mul_le_card_rankUpShadow_mul {ρ : α → ℕ} {N : ℕ}
    (h : HasNormalizedMatching ρ N) {k : ℕ} (hk : k < N) {B : Finset α}
    (hB : B ⊆ rankLayer ρ k) :
    #B * #(rankLayer ρ (k + 1)) ≤ #(rankUpShadow ρ k B) * #(rankLayer ρ k) := h.2.2 k hk B hB

/-- Normalized-density upward shadow inequality over any strictly ordered semifield `𝕜`. -/
theorem HasNormalizedMatching.div_le_div_rankUpShadow {𝕜 : Type*}
    [Semifield 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] {ρ : α → ℕ} {N : ℕ}
    (h : HasNormalizedMatching ρ N) {k : ℕ} (hk : k < N) {B : Finset α}
    (hB : B ⊆ rankLayer ρ k) :
    (#B : 𝕜) / (#(rankLayer ρ k) : 𝕜) ≤
      (#(rankUpShadow ρ k B) : 𝕜) / (#(rankLayer ρ (k + 1)) : 𝕜) := by
  have hk_pos : (0 : 𝕜) < (#(rankLayer ρ k) : 𝕜) := Nat.cast_pos.mpr (h.card_rankLayer_pos hk.le)
  have hk1_pos : (0 : 𝕜) < (#(rankLayer ρ (k + 1)) : 𝕜) :=
    Nat.cast_pos.mpr (h.card_rankLayer_pos (Nat.succ_le_of_lt hk))
  rw [div_le_div_iff₀ hk_pos hk1_pos]
  exact_mod_cast h.card_mul_le_card_rankUpShadow_mul hk hB

end NormalizedMatchingDefs

section OrderIsoNormalizedMatching

private lemma card_rankLayer_eq_of_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) {ρα : α → ℕ} {ρβ : β → ℕ} (hρ : ∀ x, ρβ (e x) = ρα x) (k : ℕ) :
    #(rankLayer ρβ k) = #(rankLayer ρα k) := by
  symm
  refine Finset.card_bij (fun x _ ↦ e x) (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
    fun y hy ↦ ⟨e.symm y, ?_, e.apply_symm_apply y⟩
  · rw [mem_rankLayer_iff] at hx ⊢; exact (hρ x).trans hx
  · rw [mem_rankLayer_iff] at hy ⊢; rw [← hρ (e.symm y), e.apply_symm_apply]; exact hy

private lemma map_rankUpShadow_eq {α β : Type*} [Fintype α] [Fintype β]
    [Preorder α] [Preorder β] (e : α ≃o β) {ρα : α → ℕ} {ρβ : β → ℕ}
    (hρ : ∀ x, ρβ (e x) = ρα x) (k : ℕ) (B : Finset α) :
    (rankUpShadow ρα k B).map e.toEquiv.toEmbedding =
      rankUpShadow ρβ k (B.map e.toEquiv.toEmbedding) := by
  ext y
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv, mem_rankUpShadow_iff]
  refine ⟨fun ⟨x, ⟨hxk, z, hz, hzx⟩, hxy⟩ ↦ ?_, fun ⟨hyk, w, ⟨z, hz, hzw⟩, hwy⟩ ↦ ?_⟩
  · subst hxy; exact ⟨(hρ x).trans hxk, e z, ⟨z, hz, rfl⟩, e.monotone hzx⟩
  · subst hzw
    refine ⟨e.symm y, ⟨?_, z, hz, ?_⟩, e.apply_symm_apply y⟩
    · rw [← hρ (e.symm y), e.apply_symm_apply]; exact hyk
    · exact e.le_iff_le.mp (by simpa only [e.apply_symm_apply] using hwy)

private lemma hasNormalizedMatching_of_orderIso {α β : Type*} [Fintype α] [Fintype β]
    [Preorder α] [Preorder β] (e : α ≃o β) {ρα : α → ℕ} {ρβ : β → ℕ}
    (hρ : ∀ x, ρβ (e x) = ρα x) {N : ℕ} (hNMP : HasNormalizedMatching ρα N) :
    HasNormalizedMatching ρβ N := by
  refine ⟨fun y ↦ ?_, fun k hk ↦ ?_, fun k hk B hB ↦ ?_⟩
  · rw [← e.apply_symm_apply y, hρ]; exact hNMP.rank_le _
  · rw [← Finset.card_pos, card_rankLayer_eq_of_equiv e.toEquiv hρ]
    exact hNMP.card_rankLayer_pos hk
  · let B₀ : Finset α := B.map e.symm.toEquiv.toEmbedding
    have hB₀_map : B₀.map e.toEquiv.toEmbedding = B := by ext y; simp [B₀]
    have hB₀_sub : B₀ ⊆ rankLayer ρα k := fun x hx ↦ by
      rw [Finset.mem_map] at hx; rcases hx with ⟨y, hy, rfl⟩
      simp only [Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
      rw [mem_rankLayer_iff, ← hρ (e.symm y), e.apply_symm_apply]
      exact mem_rankLayer_iff.mp (hB hy)
    have hcard_sh : #(rankUpShadow ρβ k B) = #(rankUpShadow ρα k B₀) := by
      rw [← hB₀_map, ← map_rankUpShadow_eq e hρ k B₀, Finset.card_map]
    have hcardB : #B = #B₀ := (Finset.card_map _).symm
    rw [card_rankLayer_eq_of_equiv e.toEquiv hρ k,
      card_rankLayer_eq_of_equiv e.toEquiv hρ (k + 1), hcard_sh, hcardB]
    exact hNMP.card_mul_le_card_rankUpShadow_mul hk hB₀_sub

/-- Invariance of `Order.HasNormalizedMatching` under a rank-preserving order isomorphism
`e : α ≃o β`. -/
theorem OrderIso.hasNormalizedMatching_iff {α β : Type*} [Fintype α] [Fintype β]
    [Preorder α] [Preorder β] (e : α ≃o β) {ρα : α → ℕ} {ρβ : β → ℕ}
    (hρ : ∀ x, ρβ (e x) = ρα x) {N : ℕ} :
    HasNormalizedMatching ρβ N ↔ HasNormalizedMatching ρα N :=
  ⟨hasNormalizedMatching_of_orderIso e.symm fun y ↦ by rw [← hρ (e.symm y), e.apply_symm_apply],
    hasNormalizedMatching_of_orderIso e hρ⟩

end OrderIsoNormalizedMatching

/-! ### 2. Abstract LYM and $k$-Sperner inequalities from normalized matching -/

section SymmUnimodalHelpers

private lemma isModeOfFin_half_of_symm {N : ℕ} {w : Fin (N + 1) → ℕ}
    (hsymm : ∀ (r : ℕ) (hr : r ≤ N), w ⟨r, Nat.lt_succ_of_le hr⟩ = w ⟨N - r, by omega⟩)
    (hunim : IsUnimodalFin w) :
    IsModeOfFin w ⟨N / 2, Nat.lt_succ_of_le (Nat.div_le_self N 2)⟩ := by
  have hrev : ∀ i : Fin (N + 1), w i.rev = w i := fun i ↦ by
    have hi : i.val ≤ N := Nat.le_of_lt_succ i.isLt
    have hrev_eq : i.rev = ⟨N - i.val, by omega⟩ := by
      simp only [Fin.ext_iff, Fin.val_rev]; omega
    rw [hrev_eq, ← hsymm i.val hi]
  obtain ⟨m, hm⟩ := hunim
  obtain ⟨m', hm'_ge, hm'_mode⟩ : ∃ m' : Fin (N + 1), N / 2 ≤ m'.val ∧ IsModeOfFin w m' := by
    rcases le_or_gt (N / 2) m.val with hge | hlt
    · exact ⟨m, hge, hm⟩
    · have hm_lt : m.val < N + 1 := m.isLt
      refine ⟨m.rev, by rw [Fin.val_rev]; omega, ?_⟩
      rw [← isModeOfFin_comp_rev_iff]
      simpa only [Function.comp_def, hrev] using hm
  refine ⟨fun i j hij hjk ↦ hm'_mode.mono_left hij (Fin.mk_le_mk.mpr (hjk.trans hm'_ge)),
    fun i j hki hij ↦ ?_⟩
  have hiN : i.val ≤ N := Nat.le_of_lt_succ i.isLt
  have hjN : j.val ≤ N := Nat.le_of_lt_succ j.isLt
  have hki' : N / 2 ≤ i.val := Fin.val_le_of_le hki
  have hij' : i.val ≤ j.val := Fin.val_le_of_le hij
  by_cases hNi : N - i.val ≤ N / 2
  · rw [← hrev j, ← hrev i]
    exact hm'_mode.mono_left (Fin.rev_le_rev.mpr hij)
      (Fin.le_iff_val_le_val.mpr (by rw [Fin.val_rev]; omega))
  · have hi_eq : i.val = N / 2 := by omega
    by_cases hNj : N - j.val ≤ N / 2
    · rw [← hrev j]
      exact hm'_mode.mono_left (Fin.le_iff_val_le_val.mpr (by rw [Fin.val_rev]; omega))
        (Fin.le_iff_val_le_val.mpr (by omega))
    · rcases show j.val = i.val ∨ j = i.rev from
        (show j.val = N / 2 ∨ j.val = N - N / 2 by omega).imp
          (fun h ↦ h.trans hi_eq.symm)
          (fun h ↦ by simp only [Fin.ext_iff, Fin.val_rev]; omega) with hj_eq | rfl
      · rw [Fin.ext hj_eq]
      · rw [hrev]

private lemma card_rankLayer_le_of_mem_centralRankIndices {α : Type*} [Fintype α]
    {ρ : α → ℕ} {N : ℕ} (hsymm : ∀ r ≤ N, #(rankLayer ρ r) = #(rankLayer ρ (N - r)))
    (hmode : IsModeOfFin (fun r : Fin (N + 1) ↦ #(rankLayer ρ r.val))
      ⟨N / 2, Nat.lt_succ_of_le (Nat.div_le_self N 2)⟩)
    {k r : ℕ} (hk : k ≤ N + 1) (hr : r ∈ centralRankIndices N k) :
    #(rankLayer ρ ((N + 1 - k) / 2)) ≤ #(rankLayer ρ r) := by
  rw [mem_centralRankIndices_iff] at hr
  have hrN : r ≤ N := by omega
  rcases le_or_gt r (N / 2) with hr_half | hr_half
  · exact hmode.mono_left (i := ⟨(N + 1 - k) / 2, by omega⟩) (j := ⟨r, by omega⟩)
      (Fin.mk_le_mk.mpr hr.1) (Fin.mk_le_mk.mpr hr_half)
  · rw [hsymm r hrN]
    exact hmode.mono_left (i := ⟨(N + 1 - k) / 2, by omega⟩) (j := ⟨N - r, by omega⟩)
      (Fin.mk_le_mk.mpr (by omega)) (Fin.mk_le_mk.mpr (by omega))

private lemma card_rankLayer_le_of_notMem_centralRankIndices {α : Type*} [Fintype α]
    {ρ : α → ℕ} {N : ℕ} (hsymm : ∀ r ≤ N, #(rankLayer ρ r) = #(rankLayer ρ (N - r)))
    (hmode : IsModeOfFin (fun r : Fin (N + 1) ↦ #(rankLayer ρ r.val))
      ⟨N / 2, Nat.lt_succ_of_le (Nat.div_le_self N 2)⟩)
    {k s : ℕ} (hk₀ : 1 ≤ k) (hk : k ≤ N + 1) (hsN : s ≤ N)
    (hs_not : s ∉ centralRankIndices N k) :
    #(rankLayer ρ s) ≤ #(rankLayer ρ ((N + 1 - k) / 2)) := by
  rw [mem_centralRankIndices_iff] at hs_not
  have ha_half : (N + 1 - k) / 2 ≤ N / 2 := by omega
  rcases lt_or_ge s ((N + 1 - k) / 2) with hsa | hsa
  · exact hmode.mono_left (i := ⟨s, by omega⟩) (j := ⟨(N + 1 - k) / 2, by omega⟩)
      (Fin.mk_le_mk.mpr hsa.le) (Fin.mk_le_mk.mpr ha_half)
  · rw [hsymm s hsN]
    exact hmode.mono_left (i := ⟨N - s, by omega⟩) (j := ⟨(N + 1 - k) / 2, by omega⟩)
      (Fin.mk_le_mk.mpr (by omega)) (Fin.mk_le_mk.mpr ha_half)

end SymmUnimodalHelpers

section AbstractLYM

variable {α : Type*} [Fintype α] [PartialOrder α] {ρ : α → ℕ} {N : ℕ}

private noncomputable def risingAccum [DecidableEq α] (ρ : α → ℕ) (𝒜 : Finset α) :
    ℕ → Finset α
  | 0 => 𝒜 ∩ rankLayer ρ 0
  | k + 1 => rankUpShadow ρ k (risingAccum ρ 𝒜 k) ∪ (𝒜 ∩ rankLayer ρ (k + 1))

private lemma risingAccum_subset_and_witness [DecidableEq α] (ρ : α → ℕ) (𝒜 : Finset α) :
    ∀ k : ℕ, risingAccum ρ 𝒜 k ⊆ rankLayer ρ k ∧
      ∀ y ∈ risingAccum ρ 𝒜 k, ∃ x ∈ 𝒜, ρ x ≤ k ∧ x ≤ y
  | 0 => ⟨Finset.inter_subset_right, fun y hy ↦
      ⟨y, (Finset.mem_inter.mp hy).1, (mem_rankLayer_iff.mp (Finset.mem_inter.mp hy).2).le, le_rfl⟩⟩
  | k + 1 => by
    obtain ⟨_, hwit⟩ := risingAccum_subset_and_witness ρ 𝒜 k
    refine ⟨Finset.union_subset (rankUpShadow_subset_rankLayer ρ k _) Finset.inter_subset_right,
      fun y hy ↦ ?_⟩
    rcases Finset.mem_union.mp hy with hsh | hint
    · rcases mem_rankUpShadow_iff.mp hsh with ⟨_, z, hz, hzy⟩
      obtain ⟨x, hx𝒜, hxk, hxz⟩ := hwit z hz
      exact ⟨x, hx𝒜, Nat.le_succ_of_le hxk, hxz.trans hzy⟩
    · exact ⟨y, (Finset.mem_inter.mp hint).1,
        (mem_rankLayer_iff.mp (Finset.mem_inter.mp hint).2).le, le_rfl⟩

private lemma disjoint_rankUpShadow_risingAccum [DecidableEq α] {𝒜 : Finset α}
    (h𝒜 : IsAntichain (· ≤ ·) (𝒜 : Set α)) (k : ℕ) :
    Disjoint (rankUpShadow ρ k (risingAccum ρ 𝒜 k)) (𝒜 ∩ rankLayer ρ (k + 1)) := by
  rw [Finset.disjoint_left]
  intro y hy_sh hy_int
  rcases mem_rankUpShadow_iff.mp hy_sh with ⟨_, z, hz, hzy⟩
  rcases Finset.mem_inter.mp hy_int with ⟨hy𝒜, hyk⟩
  obtain ⟨x, hx𝒜, hxk, hxz⟩ := (risingAccum_subset_and_witness ρ 𝒜 k).2 z hz
  have hy_rank : ρ y = k + 1 := mem_rankLayer_iff.mp hyk
  exact h𝒜 hx𝒜 hy𝒜 (fun h ↦ by subst h; omega) (hxz.trans hzy)

private lemma sum_div_le_risingAccum_div {𝕜 : Type*}
    [Semifield 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [DecidableEq α]
    (hNMP : HasNormalizedMatching ρ N) {𝒜 : Finset α}
    (h𝒜 : IsAntichain (· ≤ ·) (𝒜 : Set α)) :
    ∀ k ≤ N, ∑ r ∈ Finset.range (k + 1),
        (#(𝒜 ∩ rankLayer ρ r) : 𝕜) / (#(rankLayer ρ r) : 𝕜) ≤
        (#(risingAccum ρ 𝒜 k) : 𝕜) / (#(rankLayer ρ k) : 𝕜)
  | 0, _ => by simp [risingAccum]
  | k + 1, hk => by
    have hk_lt : k < N := Nat.lt_of_succ_le hk
    have ih := sum_div_le_risingAccum_div (𝕜 := 𝕜) hNMP h𝒜 k hk_lt.le
    have hstep := hNMP.div_le_div_rankUpShadow (𝕜 := 𝕜) hk_lt
      (risingAccum_subset_and_witness ρ 𝒜 k).1
    have hdisj := disjoint_rankUpShadow_risingAccum (ρ := ρ) h𝒜 k
    rw [Finset.sum_range_succ]
    calc (∑ r ∈ Finset.range (k + 1), (#(𝒜 ∩ rankLayer ρ r) : 𝕜) / (#(rankLayer ρ r) : 𝕜)) +
            (#(𝒜 ∩ rankLayer ρ (k + 1)) : 𝕜) / (#(rankLayer ρ (k + 1)) : 𝕜)
        ≤ (#(rankUpShadow ρ k (risingAccum ρ 𝒜 k)) : 𝕜) / (#(rankLayer ρ (k + 1)) : 𝕜) +
            (#(𝒜 ∩ rankLayer ρ (k + 1)) : 𝕜) / (#(rankLayer ρ (k + 1)) : 𝕜) :=
          add_le_add_left (ih.trans hstep) _
      _ = (#(risingAccum ρ 𝒜 (k + 1)) : 𝕜) / (#(rankLayer ρ (k + 1)) : 𝕜) := by
          rw [← add_div, ← Nat.cast_add, ← Finset.card_union_of_disjoint hdisj]; rfl

/-- Abstract slice-density LYM inequality: on any finite partial order `(α, ρ, N)` satisfying
`HasNormalizedMatching ρ N`, every antichain `𝒜` has rank-density sum at most `1`. -/
theorem HasNormalizedMatching.sum_card_inter_rankLayer_div_le_one_of_isAntichain {𝕜 : Type*}
    [Semifield 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [DecidableEq α]
    (hNMP : HasNormalizedMatching ρ N) {𝒜 : Finset α}
    (h𝒜 : IsAntichain (· ≤ ·) (𝒜 : Set α)) :
    ∑ r ∈ Finset.range (N + 1), (#(𝒜 ∩ rankLayer ρ r) : 𝕜) / (#(rankLayer ρ r) : 𝕜) ≤ 1 := by
  have htop := sum_div_le_risingAccum_div (𝕜 := 𝕜) hNMP h𝒜 N le_rfl
  have hpos : (0 : 𝕜) < (#(rankLayer ρ N) : 𝕜) := Nat.cast_pos.mpr (hNMP.card_rankLayer_pos le_rfl)
  exact htop.trans ((div_le_one hpos).mpr
    (Nat.cast_le.mpr (Finset.card_le_card (risingAccum_subset_and_witness ρ 𝒜 N).1)))

private lemma sum_inv_card_rankLayer_eq_sum_div {𝕜 : Type*} [Semifield 𝕜] [DecidableEq α]
    (hNMP : HasNormalizedMatching ρ N) (𝒜 : Finset α) :
    ∑ x ∈ 𝒜, ((#(rankLayer ρ (ρ x)) : 𝕜))⁻¹ =
      ∑ r ∈ Finset.range (N + 1), (#(𝒜 ∩ rankLayer ρ r) : 𝕜) / (#(rankLayer ρ r) : 𝕜) := by
  have hmaps : ∀ x ∈ 𝒜, ρ x ∈ Finset.range (N + 1) := fun x _ ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (hNMP.rank_le x))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hfilt : (𝒜.filter fun x ↦ ρ x = r) = 𝒜 ∩ rankLayer ρ r := by ext x; simp
  have hcongr : ∑ x ∈ 𝒜.filter (fun x ↦ ρ x = r), ((#(rankLayer ρ (ρ x)) : 𝕜))⁻¹ =
      ∑ _x ∈ 𝒜.filter (fun x ↦ ρ x = r), ((#(rankLayer ρ r) : 𝕜))⁻¹ :=
    Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
  rw [hcongr, hfilt, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- Abstract elementwise LYM inequality: on any finite partial order `(α, ρ, N)` satisfying
`HasNormalizedMatching ρ N`, every antichain `𝒜` satisfies
`∑ x ∈ 𝒜, (#(rankLayer ρ (ρ x)) : 𝕜)⁻¹ ≤ 1`. -/
theorem HasNormalizedMatching.sum_inv_card_rankLayer_le_one_of_isAntichain {𝕜 : Type*}
    [Semifield 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    (hNMP : HasNormalizedMatching ρ N) {𝒜 : Finset α}
    (h𝒜 : IsAntichain (· ≤ ·) (𝒜 : Set α)) :
    ∑ x ∈ 𝒜, ((#(rankLayer ρ (ρ x)) : 𝕜))⁻¹ ≤ 1 := by
  classical
  rw [sum_inv_card_rankLayer_eq_sum_div hNMP 𝒜]
  exact hNMP.sum_card_inter_rankLayer_div_le_one_of_isAntichain h𝒜

/-- Abstract elementwise $k$-Sperner LYM inequality: for any `k`-chain-free finite set `𝒜` on a
poset satisfying `HasNormalizedMatching ρ N`, `∑ x ∈ 𝒜, (#(rankLayer ρ (ρ x)) : 𝕜)⁻¹ ≤ k`. -/
theorem HasNormalizedMatching.sum_inv_card_rankLayer_le_of_isChainFree {𝕜 : Type*}
    [Semifield 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    (hNMP : HasNormalizedMatching ρ N) {k : ℕ} {𝒜 : Finset α}
    (h𝒜 : (𝒜 : Set α).IsChainFree k) :
    ∑ x ∈ 𝒜, ((#(rankLayer ρ (ρ x)) : 𝕜))⁻¹ ≤ k := by
  classical
  obtain ⟨A, hdisj, hanti, rfl⟩ := Finset.isChainFree_coe_iff_exists_antichain_partition.mp h𝒜
  rw [Finset.sum_biUnion (hdisj.set_pairwise _)]
  calc ∑ i : Fin k, ∑ x ∈ A i, ((#(rankLayer ρ (ρ x)) : 𝕜))⁻¹
      ≤ ∑ _i : Fin k, (1 : 𝕜) := Finset.sum_le_sum fun i _ ↦
        hNMP.sum_inv_card_rankLayer_le_one_of_isAntichain (hanti i)
    _ = k := by simp

/-- Abstract slice-density $k$-Sperner LYM inequality: for any `k`-chain-free finite set `𝒜` on a
poset satisfying `HasNormalizedMatching ρ N`, the sum of rank-layer densities is at most `k`. -/
theorem HasNormalizedMatching.sum_card_inter_rankLayer_div_le_of_isChainFree {𝕜 : Type*}
    [Semifield 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [DecidableEq α]
    (hNMP : HasNormalizedMatching ρ N) {k : ℕ} {𝒜 : Finset α}
    (h𝒜 : (𝒜 : Set α).IsChainFree k) :
    ∑ r ∈ Finset.range (N + 1), (#(𝒜 ∩ rankLayer ρ r) : 𝕜) / (#(rankLayer ρ r) : 𝕜) ≤ k := by
  rw [← sum_inv_card_rankLayer_eq_sum_div hNMP 𝒜]
  exact hNMP.sum_inv_card_rankLayer_le_of_isChainFree h𝒜

private lemma card_eq_sum_card_inter_rankLayer [DecidableEq α]
    (hNMP : HasNormalizedMatching ρ N) (𝒜 : Finset α) :
    #𝒜 = ∑ r ∈ Finset.range (N + 1), #(𝒜 ∩ rankLayer ρ r) := by
  have hmaps : ∀ x ∈ 𝒜, ρ x ∈ Finset.range (N + 1) := fun x _ ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (hNMP.rank_le x))
  rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hfilt : (𝒜.filter fun x ↦ ρ x = r) = 𝒜 ∩ rankLayer ρ r := by ext x; simp
  rw [hfilt, Finset.card_eq_sum_ones]

/-- Unconditional $k$-Sperner bound via LYM weight minimization: on any finite partial order
`(α, ρ, N)` satisfying `HasNormalizedMatching ρ N`, rank symmetry, and rank unimodality, every
`k`-chain-free finite subset `𝒜` has cardinality at most the sum of the central rank-layer sizes
(for all `k : ℕ`, with no upper-bound assumption on `k`). -/
theorem HasNormalizedMatching.card_le_sum_centralRankIndices_of_isChainFree
    (hNMP : HasNormalizedMatching ρ N)
    (hsymm : ∀ r ≤ N, #(rankLayer ρ r) = #(rankLayer ρ (N - r)))
    (hunim : IsUnimodalFin (fun r : Fin (N + 1) ↦ #(rankLayer ρ r.val)))
    {k : ℕ} {𝒜 : Finset α} (h𝒜 : (𝒜 : Set α).IsChainFree k) :
    #𝒜 ≤ ∑ r ∈ centralRankIndices N k, #(rankLayer ρ r) := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · rw [Finset.coe_eq_empty.mp (Set.isChainFree_zero_iff.mp h𝒜)]; exact Nat.zero_le _
  obtain hk_gt | hk_le := lt_or_ge (N + 1) k
  · have hsub : Finset.range (N + 1) ⊆ centralRankIndices N k := fun r hr ↦ by
      rw [Finset.mem_range] at hr
      rw [mem_centralRankIndices_iff, Nat.sub_eq_zero_of_le hk_gt.le, Nat.zero_div, zero_add]
      exact ⟨Nat.zero_le r, hr.trans hk_gt⟩
    calc #𝒜 = ∑ r ∈ Finset.range (N + 1), #(𝒜 ∩ rankLayer ρ r) :=
          card_eq_sum_card_inter_rankLayer hNMP 𝒜
      _ ≤ ∑ r ∈ Finset.range (N + 1), #(rankLayer ρ r) :=
          Finset.sum_le_sum fun r _ ↦ Finset.card_le_card Finset.inter_subset_right
      _ ≤ ∑ r ∈ centralRankIndices N k, #(rankLayer ρ r) := Finset.sum_le_sum_of_subset hsub
  · have hmode := isModeOfFin_half_of_symm (fun r hr ↦ hsymm r hr) hunim
    have hlym : (∑ r ∈ Finset.range (N + 1),
        (#(𝒜 ∩ rankLayer ρ r) : ℚ) / (#(rankLayer ρ r) : ℚ)) ≤ k :=
      hNMP.sum_card_inter_rankLayer_div_le_of_isChainFree h𝒜
    let M := centralRankIndices N k
    have hM_sub : M ⊆ Finset.range (N + 1) := fun r hr ↦
      Finset.mem_range.mpr (by have := (mem_centralRankIndices_iff.mp hr).2; omega)
    have hM_card : #M = k := card_centralRankIndices N k
    let C : ℚ := #(rankLayer ρ ((N + 1 - k) / 2))
    have hrest_le : (∑ s ∈ Finset.range (N + 1) \ M, (#(𝒜 ∩ rankLayer ρ s) : ℚ)) ≤
        C * ∑ s ∈ Finset.range (N + 1) \ M,
          (#(𝒜 ∩ rankLayer ρ s) : ℚ) / (#(rankLayer ρ s) : ℚ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun s hs ↦ ?_
      rw [Finset.mem_sdiff, Finset.mem_range] at hs
      have hsN : s ≤ N := Nat.lt_succ_iff.mp hs.1
      have hpos : (0 : ℚ) < (#(rankLayer ρ s) : ℚ) := Nat.cast_pos.mpr (hNMP.card_rankLayer_pos hsN)
      rw [← mul_div_assoc, le_div_iff₀ hpos, mul_comm C]
      exact mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr
          (card_rankLayer_le_of_notMem_centralRankIndices hsymm hmode hk_pos hk_le hsN hs.2))
        (Nat.cast_nonneg _)
    have hsplit := Finset.sum_sdiff
      (f := fun r ↦ (#(𝒜 ∩ rankLayer ρ r) : ℚ) / (#(rankLayer ρ r) : ℚ)) hM_sub
    have hdiff_le : (∑ s ∈ Finset.range (N + 1) \ M,
        (#(𝒜 ∩ rankLayer ρ s) : ℚ) / (#(rankLayer ρ s) : ℚ)) ≤
        ∑ r ∈ M, (1 - (#(𝒜 ∩ rankLayer ρ r) : ℚ) / (#(rankLayer ρ r) : ℚ)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, hM_card, nsmul_one]; linarith
    have hmid_le : C * (∑ r ∈ M, (1 - (#(𝒜 ∩ rankLayer ρ r) : ℚ) / (#(rankLayer ρ r) : ℚ))) ≤
        ∑ r ∈ M, ((#(rankLayer ρ r) : ℚ) - (#(𝒜 ∩ rankLayer ρ r) : ℚ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun r hr ↦ ?_
      have hrN : r ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp (hM_sub hr))
      have hpos : (0 : ℚ) < (#(rankLayer ρ r) : ℚ) := Nat.cast_pos.mpr (hNMP.card_rankLayer_pos hrN)
      have hnonneg : 0 ≤ 1 - (#(𝒜 ∩ rankLayer ρ r) : ℚ) / (#(rankLayer ρ r) : ℚ) := by
        rw [sub_nonneg, div_le_iff₀ hpos, one_mul]
        exact Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)
      calc C * (1 - (#(𝒜 ∩ rankLayer ρ r) : ℚ) / (#(rankLayer ρ r) : ℚ))
          ≤ (#(rankLayer ρ r) : ℚ) *
              (1 - (#(𝒜 ∩ rankLayer ρ r) : ℚ) / (#(rankLayer ρ r) : ℚ)) :=
            mul_le_mul_of_nonneg_right
              (Nat.cast_le.mpr (card_rankLayer_le_of_mem_centralRankIndices hsymm hmode hk_le hr))
              hnonneg
        _ = (#(rankLayer ρ r) : ℚ) - (#(𝒜 ∩ rankLayer ρ r) : ℚ) := by
            rw [mul_sub, mul_one, mul_div_cancel₀ _ hpos.ne']
    have htot_rat : (#𝒜 : ℚ) ≤ ∑ r ∈ M, (#(rankLayer ρ r) : ℚ) := by
      have hcard_eq : (#𝒜 : ℚ) =
          (∑ s ∈ Finset.range (N + 1) \ M, (#(𝒜 ∩ rankLayer ρ s) : ℚ)) +
            ∑ r ∈ M, (#(𝒜 ∩ rankLayer ρ r) : ℚ) := by
        rw [Finset.sum_sdiff hM_sub, ← Nat.cast_sum, ← card_eq_sum_card_inter_rankLayer hNMP 𝒜]
      have hchain := hrest_le.trans
        ((mul_le_mul_of_nonneg_left hdiff_le (Nat.cast_nonneg _)).trans hmid_le)
      rw [Finset.sum_sub_distrib] at hchain; linarith
    exact_mod_cast htot_rat

end AbstractLYM

/-! ### 3. Harper's log-concave product lifting for `α × Fin (s + 1)` -/

section LogConcaveMaxShift

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

private lemma mul_sub_add_le {n : ℕ} {c : Fin n → R}
    (hc0 : ∀ i, 0 ≤ c i) (hnoz : HasNoInternalZerosFin c) (hlc : IsLogConcaveFin c)
    {a b : ℕ} (hab : a ≤ b) :
    ∀ (m : ℕ) (_ : m ≤ a) (hbm : b + m < n),
      c ⟨a - m, by omega⟩ * c ⟨b + m, hbm⟩ ≤ c ⟨a, by omega⟩ * c ⟨b, by omega⟩
  | 0, _, _ => le_rfl
  | m + 1, hm, hbm => by
    have hstep := hlc.mul_sub_one_add_one_le hc0 hnoz (i := a - m) (j := b + m)
      (by omega) (by omega) (by omega : (b + m) + 1 < n)
    have h1 : (⟨a - m - 1, by omega⟩ : Fin n) = ⟨a - (m + 1), by omega⟩ :=
      Fin.ext (by simp only; omega)
    have h2 : (⟨b + m + 1, by omega⟩ : Fin n) = ⟨b + (m + 1), hbm⟩ :=
      Fin.ext (by simp only; omega)
    rw [h1, h2] at hstep
    exact hstep.trans (mul_sub_add_le hc0 hnoz hlc hab m (by omega) (by omega))

private lemma zeroExtend_mul_zero_succ_le {s : ℕ} {c : Fin (s + 2) → R}
    (hc0 : ∀ i, 0 ≤ c i) (hnoz : HasNoInternalZerosFin c) (hlc : IsLogConcaveFin c)
    {l j : ℕ} (hlj : l ≤ j) (hjs : j ≤ s) :
    zeroExtendFin c ((j + 1 : ℕ) : ℤ) * zeroExtendFin c ((0 : ℕ) : ℤ) ≤
      zeroExtendFin c (l : ℤ) * zeroExtendFin c ((j - l + 1 : ℕ) : ℤ) := by
  rw [zeroExtendFin_natCast c (by omega), zeroExtendFin_natCast c (by omega),
    zeroExtendFin_natCast c (by omega), zeroExtendFin_natCast c (by omega), mul_comm]
  rcases le_or_gt l (j - l + 1) with hle | hgt
  · have h := mul_sub_add_le hc0 hnoz hlc hle l le_rfl (by omega : (j - l + 1) + l < s + 2)
    have h1 : (⟨l - l, by omega⟩ : Fin (s + 2)) = ⟨0, by omega⟩ := Fin.ext (by simp only; omega)
    have h2 : (⟨j - l + 1 + l, by omega⟩ : Fin (s + 2)) = ⟨j + 1, by omega⟩ :=
      Fin.ext (by simp only; omega)
    rwa [h1, h2] at h
  · have h := mul_sub_add_le hc0 hnoz hlc hgt.le (j - l + 1) le_rfl
      (by omega : l + (j - l + 1) < s + 2)
    have h1 : (⟨j - l + 1 - (j - l + 1), by omega⟩ : Fin (s + 2)) = ⟨0, by omega⟩ :=
      Fin.ext (by simp only; omega)
    have h2 : (⟨l + (j - l + 1), by omega⟩ : Fin (s + 2)) = ⟨j + 1, by omega⟩ :=
      Fin.ext (by simp only; omega)
    rw [h1, h2, mul_comm (c ⟨j - l + 1, _⟩) (c ⟨l, _⟩)] at h; exact h

private lemma zeroExtend_succ_mul_le {n : ℕ} {c : Fin n → R}
    (hc0 : ∀ i, 0 ≤ c i) (hnoz : HasNoInternalZerosFin c) (hlc : IsLogConcaveFin c)
    {i j : ℕ} (hij : i ≤ j) :
    zeroExtendFin c ((j + 1 : ℕ) : ℤ) * zeroExtendFin c (i : ℤ) ≤
      zeroExtendFin c (j : ℤ) * zeroExtendFin c ((i + 1 : ℕ) : ℤ) := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · rw [mul_comm]
  · have hle_Z : ((i + 1 : ℕ) : ℤ) ≤ (j : ℤ) := Int.ofNat_le.mpr (Nat.succ_le_of_lt hlt)
    have h := hlc.zeroExtendFin_mul_le hc0 hnoz hle_Z
    have heq1 : ((i + 1 : ℕ) : ℤ) - 1 = (i : ℤ) := by push_cast; ring
    have heq2 : (j : ℤ) + 1 = ((j + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [heq1, heq2] at h; linarith

private lemma interval_shift_top_le {s l : ℕ} (hls : l ≤ s) {c : Fin (s + 2) → R}
    (hc0 : ∀ i, 0 ≤ c i) (hnoz : HasNoInternalZerosFin c) (hlc : IsLogConcaveFin c) :
    let C : ℕ → R := fun k ↦ zeroExtendFin c (k : ℤ)
    (∑ j ∈ Finset.Ico l (s + 1), C (j + 1)) * (∑ i ∈ Finset.range (s + 1), C i) ≤
      (∑ j ∈ Finset.Ico l (s + 1), C j) * (∑ i ∈ Finset.range (s + 1), C (i + 1)) := by
  intro C
  have hhl : l ≤ s + 1 := by omega
  rw [← Finset.sum_range_add_sum_Ico C hhl,
    ← Finset.sum_range_add_sum_Ico (fun i ↦ C (i + 1)) hhl, mul_add, mul_add,
    mul_comm (∑ j ∈ Finset.Ico l (s + 1), C (j + 1)) (∑ i ∈ Finset.Ico l (s + 1), C i)]
  refine add_le_add_left ?_ _
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun i hi ↦ ?_
  rw [Finset.mem_Ico] at hj; rw [Finset.mem_range] at hi
  exact zeroExtend_succ_mul_le hc0 hnoz hlc (by omega)

private lemma interval_shift_interior_le {s l u : ℕ} (hlu : l ≤ u) (hus : u < s)
    {c : Fin (s + 2) → R}
    (hc0 : ∀ i, 0 ≤ c i) (hnoz : HasNoInternalZerosFin c) (hlc : IsLogConcaveFin c) :
    let C : ℕ → R := fun k ↦ zeroExtendFin c (k : ℤ)
    (∑ j ∈ Finset.Ico l (u + 1), C (j + 1)) * (∑ i ∈ Finset.range (s + 1), C i) ≤
      (∑ j ∈ Finset.Ico l (u + 2), C j) * (∑ i ∈ Finset.range (s + 1), C (i + 1)) := by
  intro C
  have hC0 : ∀ k, 0 ≤ C k := fun k ↦ zeroExtendFin_nonneg hc0 _
  let M : R := ∑ j ∈ Finset.Ico l (u + 1), C (j + 1)
  let Smid : R := ∑ i ∈ Finset.Ico 1 (s + 1), C i
  have hrange0 : ∑ i ∈ Finset.range (s + 1), C i = C 0 + Smid := by
    rw [← Finset.sum_range_add_sum_Ico C (by omega : 1 ≤ s + 1), Finset.sum_range_one]
  have hrange1 : ∑ i ∈ Finset.range (s + 1), C (i + 1) = Smid + C (s + 1) := by
    rw [Finset.sum_range_succ, ← Nat.Ico_zero_eq_range, Finset.sum_Ico_add' C 0 s 1]
  have hexp : ∑ j ∈ Finset.Ico l (u + 2), C j = C l + M := by
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : l < u + 2) C,
      ← Finset.sum_Ico_add' C l (u + 1) 1]
  have hMC0 : M * C 0 ≤ C l * Smid := by
    have h1 : M * C 0 ≤ C l * ∑ j ∈ Finset.Ico l (u + 1), C (j - l + 1) := by
      dsimp only [M]; rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_le_sum fun j hj ↦ zeroExtend_mul_zero_succ_le hc0 hnoz hlc
        (Finset.mem_Ico.mp hj).1 (by have := (Finset.mem_Ico.mp hj).2; omega)
    have hbij : ∑ j ∈ Finset.Ico l (u + 1), C (j - l + 1) =
        ∑ i ∈ Finset.Ico 1 (u - l + 2), C i := by
      refine Finset.sum_nbij (fun j ↦ j - l + 1) (fun j hj ↦ ?_) (fun x hx y hy h ↦ ?_)
        (fun i hi ↦ ⟨i + l - 1, ?_, ?_⟩) (fun _ _ ↦ rfl)
      · rw [Finset.mem_Ico] at hj ⊢; omega
      · rw [Finset.mem_coe, Finset.mem_Ico] at hx hy; dsimp only at h; omega
      · rw [Finset.mem_coe, Finset.mem_Ico] at hi ⊢; omega
      · rw [Finset.mem_coe, Finset.mem_Ico] at hi; dsimp only; omega
    have hsub : ∑ i ∈ Finset.Ico 1 (u - l + 2), C i ≤ Smid :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun i hi ↦ by rw [Finset.mem_Ico] at hi ⊢; omega) (fun i _ _ ↦ hC0 i)
    exact h1.trans (by rw [hbij]; exact mul_le_mul_of_nonneg_left hsub (hC0 l))
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ hC0 _
  have h1 : 0 ≤ C l * C (s + 1) := mul_nonneg (hC0 l) (hC0 (s + 1))
  have h2 : 0 ≤ M * C (s + 1) := mul_nonneg hM_nonneg (hC0 (s + 1))
  change M * (∑ i ∈ Finset.range (s + 1), C i) ≤ _
  rw [hrange0, hrange1, hexp]; linarith

private def expandSet (s : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (Finset.range (s + 1)).filter fun j ↦ j ∈ S ∨ (1 ≤ j ∧ j - 1 ∈ S)

private lemma subset_shift_mul_le (s : ℕ) {c : Fin (s + 2) → R}
    (hc0 : ∀ i, 0 ≤ c i) (hnoz : HasNoInternalZerosFin c) (hlc : IsLogConcaveFin c) :
    ∀ (n : ℕ) (S : Finset ℕ), #S = n → S ⊆ Finset.range (s + 1) →
      (∑ j ∈ S, zeroExtendFin c ((j + 1 : ℕ) : ℤ)) *
          (∑ i ∈ Finset.range (s + 1), zeroExtendFin c (i : ℤ)) ≤
        (∑ j ∈ expandSet s S, zeroExtendFin c (j : ℤ)) *
          (∑ i ∈ Finset.range (s + 1), zeroExtendFin c ((i + 1 : ℕ) : ℤ)) := by
  let C : ℕ → R := fun k ↦ zeroExtendFin c (k : ℤ)
  have hC0 : ∀ k, 0 ≤ C k := fun k ↦ zeroExtendFin_nonneg hc0 _
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro S hcard hS_sub
    rcases S.eq_empty_or_nonempty with rfl | hne
    · rw [Finset.sum_empty, zero_mul]
      exact mul_nonneg (Finset.sum_nonneg fun _ _ ↦ hC0 _) (Finset.sum_nonneg fun _ _ ↦ hC0 _)
    · let l := S.min' hne
      have hl_mem : l ∈ S := S.min'_mem hne
      have hl_le_s : l ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp (hS_sub hl_mem))
      let gaps := (Finset.Ico l (s + 1)).filter (· ∉ S)
      rcases gaps.eq_empty_or_nonempty with hgaps_empty | hgaps_ne
      · have hS_eq : S = Finset.Ico l (s + 1) := by
          refine Finset.Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
          · exact Finset.mem_Ico.mpr ⟨S.min'_le x hx, Finset.mem_range.mp (hS_sub hx)⟩
          · by_contra hx_not
            have hmem : x ∈ gaps := Finset.mem_filter.mpr ⟨hx, hx_not⟩
            rw [hgaps_empty] at hmem; exact Finset.notMem_empty x hmem
        have hexp_sub : Finset.Ico l (s + 1) ⊆ expandSet s (Finset.Ico l (s + 1)) := fun j hj ↦ by
          rw [expandSet, Finset.mem_filter, Finset.mem_range]
          exact ⟨(Finset.mem_Ico.mp hj).2, Or.inl hj⟩
        have htop := interval_shift_top_le hl_le_s hc0 hnoz hlc
        dsimp only at htop; rw [hS_eq]
        exact htop.trans (mul_le_mul_of_nonneg_right
          (Finset.sum_le_sum_of_subset_of_nonneg hexp_sub fun _ _ _ ↦ hC0 _)
          (Finset.sum_nonneg fun _ _ ↦ hC0 _))
      · let g := gaps.min' hgaps_ne
        have hg_mem : g ∈ Finset.Ico l (s + 1) ∧ g ∉ S :=
          Finset.mem_filter.mp (gaps.min'_mem hgaps_ne)
        have hg_Ico := Finset.mem_Ico.mp hg_mem.1
        have hlg : l < g := lt_of_le_of_ne hg_Ico.1 fun h ↦ hg_mem.2 (h ▸ hl_mem)
        let u := g - 1
        have hlu : l ≤ u := by omega
        have hus : u < s := by omega
        have hI_sub : Finset.Ico l (u + 1) ⊆ S := fun x hx ↦ by
          by_contra hx_not
          have hx_gap : x ∈ gaps := Finset.mem_filter.mpr
            ⟨Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hx).1,
              by have := (Finset.mem_Ico.mp hx).2; omega⟩, hx_not⟩
          have := gaps.min'_le x hx_gap; have := (Finset.mem_Ico.mp hx).2; omega
        let S' := S \ Finset.Ico l (u + 1)
        have hl_I : l ∈ Finset.Ico l (u + 1) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
        have hcard_lt : #S' < n := by
          rw [← hcard]
          exact Finset.card_lt_card ⟨Finset.sdiff_subset, fun hsub ↦
            (Finset.mem_sdiff.mp (hsub hl_mem)).2 hl_I⟩
        have hS'_ge : ∀ x ∈ S', u + 2 ≤ x := fun x hx ↦ by
          rcases Finset.mem_sdiff.mp hx with ⟨hxS, hx_notI⟩
          have hxl : l ≤ x := S.min'_le x hxS
          rw [Finset.mem_Ico] at hx_notI
          have hne_g : x ≠ g := fun h ↦ hg_mem.2 (h ▸ hxS)
          omega
        have hdisj_exp : Disjoint (Finset.Ico l (u + 2)) (expandSet s S') := by
          rw [Finset.disjoint_left]; intro j hj1 hj2
          rw [Finset.mem_Ico] at hj1; rw [expandSet, Finset.mem_filter] at hj2
          rcases hj2.2 with hjS' | ⟨_, hj_pred⟩
          · have := hS'_ge j hjS'; omega
          · have := hS'_ge (j - 1) hj_pred; omega
        have hunion_sub : Finset.Ico l (u + 2) ∪ expandSet s S' ⊆ expandSet s S := fun j hj ↦ by
          rw [expandSet, Finset.mem_filter, Finset.mem_range]
          rcases Finset.mem_union.mp hj with hjI | hjS'
          · rw [Finset.mem_Ico] at hjI
            refine ⟨by omega, ?_⟩
            rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hjI.2) with hlt | rfl
            · exact Or.inl (hI_sub (Finset.mem_Ico.mpr ⟨hjI.1, hlt⟩))
            · exact Or.inr ⟨by omega, hI_sub (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)⟩
          · rw [expandSet, Finset.mem_filter, Finset.mem_range] at hjS'
            exact ⟨hjS'.1, hjS'.2.imp (fun h ↦ Finset.sdiff_subset h)
              (fun ⟨h1, h2⟩ ↦ ⟨h1, Finset.sdiff_subset h2⟩)⟩
        have hpart : ∑ j ∈ S, C (j + 1) =
            (∑ j ∈ Finset.Ico l (u + 1), C (j + 1)) + ∑ j ∈ S', C (j + 1) := by
          rw [add_comm, Finset.sum_sdiff hI_sub]
        have hstep1 := interval_shift_interior_le hlu hus hc0 hnoz hlc
        dsimp only at hstep1
        have hstep2 := ih #S' hcard_lt S' rfl (Finset.sdiff_subset.trans hS_sub)
        calc (∑ j ∈ S, C (j + 1)) * (∑ i ∈ Finset.range (s + 1), C i)
            = (∑ j ∈ Finset.Ico l (u + 1), C (j + 1)) * (∑ i ∈ Finset.range (s + 1), C i) +
                (∑ j ∈ S', C (j + 1)) * (∑ i ∈ Finset.range (s + 1), C i) := by
              rw [hpart, add_mul]
          _ ≤ ((∑ j ∈ Finset.Ico l (u + 2), C j) + ∑ j ∈ expandSet s S', C j) *
                (∑ i ∈ Finset.range (s + 1), C (i + 1)) := by
              rw [add_mul]; exact add_le_add hstep1 hstep2
          _ = (∑ j ∈ Finset.Ico l (u + 2) ∪ expandSet s S', C j) *
                (∑ i ∈ Finset.range (s + 1), C (i + 1)) := by rw [Finset.sum_union hdisj_exp]
          _ ≤ (∑ j ∈ expandSet s S, C j) * (∑ i ∈ Finset.range (s + 1), C (i + 1)) :=
              mul_le_mul_of_nonneg_right
                (Finset.sum_le_sum_of_subset_of_nonneg hunion_sub fun _ _ _ ↦ hC0 _)
                (Finset.sum_nonneg fun _ _ ↦ hC0 _)

private def maxShift {s : ℕ} (d : Fin (s + 1) → R) (j : Fin (s + 1)) : R :=
  if hj : j.val = 0 then d j else max (d j) (d ⟨j.val - 1, by omega⟩)

private lemma max_shift_mul_le (s : ℕ) {c : Fin (s + 2) → R}
    (hc0 : ∀ i, 0 ≤ c i) (hnoz : HasNoInternalZerosFin c) (hlc : IsLogConcaveFin c) :
    ∀ (m : ℕ) (d : Fin (s + 1) → R),
      #(Finset.univ.filter fun j : Fin (s + 1) ↦ 0 < d j) = m → (∀ j, 0 ≤ d j) →
      (∑ j : Fin (s + 1), d j * c j.succ) * (∑ i : Fin (s + 1), c i.castSucc) ≤
        (∑ j : Fin (s + 1), maxShift d j * c j.castSucc) * (∑ i : Fin (s + 1), c i.succ) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro d hcard hd
    let posSet := Finset.univ.filter fun j : Fin (s + 1) ↦ 0 < d j
    rcases posSet.eq_empty_or_nonempty with hpos_empty | hpos_ne
    · have hd0 : ∀ j, d j = 0 := fun j ↦ le_antisymm
        (le_of_not_gt fun hp ↦ Finset.notMem_empty j
          (hpos_empty ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hp⟩)) (hd j)
      simp only [hd0, zero_mul, Finset.sum_const_zero]
      exact mul_nonneg
        (Finset.sum_nonneg fun j _ ↦ mul_nonneg (by simp [maxShift, hd0]) (hc0 _))
        (Finset.sum_nonneg fun _ _ ↦ hc0 _)
    · let t : R := (posSet.image d).min' (hpos_ne.image d)
      obtain ⟨j₀, hj₀_mem, hj₀_eq⟩ :=
        Finset.mem_image.mp ((posSet.image d).min'_mem (hpos_ne.image d))
      have hj₀_t : d j₀ = t := hj₀_eq
      have ht_pos : 0 < t := hj₀_t ▸ (Finset.mem_filter.mp hj₀_mem).2
      have ht_le : ∀ j ∈ posSet, t ≤ d j := fun j hj ↦
        (posSet.image d).min'_le (d j) (Finset.mem_image_of_mem d hj)
      let d' : Fin (s + 1) → R := fun j ↦ if j ∈ posSet then d j - t else 0
      have hd'_nonneg : ∀ j, 0 ≤ d' j := fun j ↦ by
        dsimp only [d']; split_ifs with hj
        · exact sub_nonneg.mpr (ht_le j hj)
        · exact le_rfl
      have hcard_lt : #(Finset.univ.filter fun j ↦ 0 < d' j) < m := by
        rw [← hcard]
        refine Finset.card_lt_card ⟨fun j hj ↦ ?_, fun hsub ↦ ?_⟩
        · have hj_pos : 0 < d' j := (Finset.mem_filter.mp hj).2
          by_contra hnot
          change j ∉ posSet at hnot
          have h0 : d' j = 0 := by simp [d', hnot]
          exact lt_irrefl 0 (h0 ▸ hj_pos)
        · have hj₀_in : 0 < d' j₀ := (Finset.mem_filter.mp (hsub hj₀_mem)).2
          have hj₀_0 : d' j₀ = 0 := by simp [d', hj₀_mem, hj₀_t]
          exact lt_irrefl 0 (hj₀_0 ▸ hj₀_in)
      have hd_zero_of_not : ∀ x : Fin (s + 1), x ∉ posSet → d x = 0 := fun x hx ↦
        le_antisymm (le_of_not_gt fun hp ↦ hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hp⟩))
          (hd x)
      have hd_decomp : ∀ j : Fin (s + 1), d j = d' j + t * (if j ∈ posSet then 1 else 0) := by
        intro j; dsimp only [d']; split_ifs with hj
        · ring
        · simp [hd_zero_of_not j hj]
      let S : Finset ℕ := posSet.map ⟨Fin.val, Fin.val_injective⟩
      have hS_sub : S ⊆ Finset.range (s + 1) := fun k hk ↦ by
        rcases Finset.mem_map.mp hk with ⟨j, _, rfl⟩; exact Finset.mem_range.mpr j.isLt
      have hmem_S : ∀ j : Fin (s + 1), j.val ∈ S ↔ j ∈ posSet := fun j ↦ by simp [S]
      have hmax_decomp : ∀ j : Fin (s + 1),
          maxShift d j = maxShift d' j + t * (if j.val ∈ expandSet s S then 1 else 0) := by
        intro j
        by_cases hj0 : j.val = 0
        · have hexp_iff : 0 ∈ expandSet s S ↔ j ∈ posSet := by
            rw [← hj0, expandSet, Finset.mem_filter, Finset.mem_range, ← hmem_S]; simp [hj0]
          simp only [maxShift, hj0, ↓reduceDIte, hexp_iff]
          exact hd_decomp j
        · let j' : Fin (s + 1) := ⟨j.val - 1, by omega⟩
          have hexp_iff : j.val ∈ expandSet s S ↔ j ∈ posSet ∨ j' ∈ posSet := by
            rw [expandSet, Finset.mem_filter, Finset.mem_range, ← hmem_S j, ← hmem_S j']
            exact ⟨fun h ↦ h.2.imp_right And.right,
              fun h ↦ ⟨j.isLt, h.imp_right fun hp ↦ ⟨by omega, hp⟩⟩⟩
          simp only [maxShift, hj0, ↓reduceDIte, hexp_iff]
          by_cases hj_in : j ∈ posSet <;> by_cases hj'_in : j' ∈ posSet
          · simp only [hj_in, hj'_in, or_self, ↓reduceIte, mul_one]
            change max (d j) (d j') = max (d' j) (d' j') + t
            have h1 : d j = d' j + t := by simpa [hj_in] using hd_decomp j
            have h2 : d j' = d' j' + t := by simpa [hj'_in] using hd_decomp j'
            rw [h1, h2, max_add_add_right]
          · simp only [hj_in, hj'_in, or_false, ↓reduceIte, mul_one]
            change max (d j) (d j') = max (d' j) (d' j') + t
            have h1 : d j = d' j + t := by simpa [hj_in] using hd_decomp j
            have h2' : d' j' = 0 := by simp [d', hj'_in]
            rw [h1, hd_zero_of_not j' hj'_in, h2',
              max_eq_left (add_nonneg (hd'_nonneg j) ht_pos.le), max_eq_left (hd'_nonneg j)]
          · simp only [hj_in, hj'_in, false_or, ↓reduceIte, mul_one]
            change max (d j) (d j') = max (d' j) (d' j') + t
            have h1' : d' j = 0 := by simp [d', hj_in]
            have h2 : d j' = d' j' + t := by simpa [hj'_in] using hd_decomp j'
            rw [hd_zero_of_not j hj_in, h1', h2,
              max_eq_right (add_nonneg (hd'_nonneg j') ht_pos.le), max_eq_right (hd'_nonneg j')]
          · simp only [hj_in, hj'_in, or_self, ↓reduceIte, mul_zero, add_zero]
            change max (d j) (d j') = max (d' j) (d' j')
            have h1' : d' j = 0 := by simp [d', hj_in]
            have h2' : d' j' = 0 := by simp [d', hj'_in]
            rw [hd_zero_of_not j hj_in, h1', hd_zero_of_not j' hj'_in, h2']
      have hsum_c0 : ∑ i : Fin (s + 1), c i.castSucc =
          ∑ i ∈ Finset.range (s + 1), zeroExtendFin c (i : ℤ) :=
        Finset.sum_nbij Fin.val (fun i _ ↦ Finset.mem_range.mpr i.isLt)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun k hk ↦ ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩) fun i _ ↦
          (zeroExtendFin_natCast c (by omega : i.val < s + 2)).symm
      have hsum_c1 : ∑ i : Fin (s + 1), c i.succ =
          ∑ i ∈ Finset.range (s + 1), zeroExtendFin c ((i + 1 : ℕ) : ℤ) :=
        Finset.sum_nbij Fin.val (fun i _ ↦ Finset.mem_range.mpr i.isLt)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun k hk ↦ ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩) fun i _ ↦
          (zeroExtendFin_natCast c (by omega : i.val + 1 < s + 2)).symm
      have hsum_S : ∑ j : Fin (s + 1), (if j ∈ posSet then (1 : R) else 0) * c j.succ =
          ∑ k ∈ S, zeroExtendFin c ((k + 1 : ℕ) : ℤ) := by
        rw [Finset.sum_map]; simp only [Function.Embedding.coeFn_mk, ite_mul, one_mul, zero_mul]
        rw [← Finset.sum_filter]
        exact Finset.sum_congr (by ext j; simp [posSet]) fun j _ ↦
          (zeroExtendFin_natCast c (by omega : j.val + 1 < s + 2)).symm
      have hsum_exp : ∑ j : Fin (s + 1),
          (if j.val ∈ expandSet s S then (1 : R) else 0) * c j.castSucc =
          ∑ k ∈ expandSet s S, zeroExtendFin c (k : ℤ) := by
        simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
        refine Finset.sum_nbij Fin.val (fun j hj ↦ (Finset.mem_filter.mp hj).2)
          (fun _ _ _ _ h ↦ Fin.ext h) (fun k hk ↦ ?_) fun j _ ↦ ?_
        · have hk_lt : k < s + 1 := Finset.mem_range.mp (Finset.filter_subset _ _ hk)
          exact ⟨⟨k, hk_lt⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩),
            rfl⟩
        · exact (zeroExtendFin_natCast c (by omega : j.val < s + 2)).symm
      have hlhs_eq : ∑ j : Fin (s + 1), d j * c j.succ =
          (∑ j : Fin (s + 1), d' j * c j.succ) +
            t * ∑ k ∈ S, zeroExtendFin c ((k + 1 : ℕ) : ℤ) := by
        rw [← hsum_S, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [hd_decomp j]; ring
      have hrhs_eq : ∑ j : Fin (s + 1), maxShift d j * c j.castSucc =
          (∑ j : Fin (s + 1), maxShift d' j * c j.castSucc) +
            t * ∑ k ∈ expandSet s S, zeroExtendFin c (k : ℤ) := by
        rw [← hsum_exp, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [hmax_decomp j]; ring
      have h1 := ih _ hcard_lt d' rfl hd'_nonneg
      have h2 := mul_le_mul_of_nonneg_left (subset_shift_mul_le s hc0 hnoz hlc #S S rfl hS_sub)
        ht_pos.le
      rw [← hsum_c0, ← hsum_c1, ← mul_assoc, ← mul_assoc] at h2
      rw [hlhs_eq, hrhs_eq, add_mul, add_mul]
      exact add_le_add h1 h2

private lemma isLogConcaveFin_sliding_sum {N : ℕ} {W : Fin (N + 1) → ℤ}
    (hW0 : ∀ i, 0 ≤ W i) (hnoz : HasNoInternalZerosFin W) (hlc : IsLogConcaveFin W) (s : ℕ) :
    IsLogConcaveFin (fun r : Fin (N + s + 1) ↦
      ∑ j : Fin (s + 1), zeroExtendFin W ((r.val : ℤ) - (j.val : ℤ))) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · intro r hr; dsimp only
    have hval : ∀ (k : ℕ) (hk : k < N + 1),
        (∑ j : Fin 1, zeroExtendFin W ((k : ℤ) - (j.val : ℤ))) = W ⟨k, hk⟩ := fun k hk ↦ by
      rw [Fin.sum_univ_one, Fin.val_zero, Int.ofNat_zero, sub_zero]
      exact zeroExtendFin_natCast W hk
    rw [hval r (by omega), hval (r + 2) (by omega), hval (r + 1) (by omega)]
    exact hlc r (by omega)
  · intro r hr; dsimp only
    let u : ℕ → ℤ := fun q ↦ zeroExtendFin W ((r : ℤ) + (q : ℤ) - (s : ℤ))
    have hrew : ∀ m : ℕ,
        (∑ j : Fin (s + 1), zeroExtendFin W (((r + m : ℕ) : ℤ) - (j.val : ℤ))) =
          ∑ p ∈ Finset.range (s + 1), u (p + m) := fun m ↦ by
      rw [← Fintype.sum_equiv Fin.revPerm _ _ (fun _ ↦ rfl)]
      refine Finset.sum_nbij Fin.val (fun i _ ↦ Finset.mem_range.mpr i.isLt)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun k hk ↦ ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩) fun i _ ↦ ?_
      dsimp only [u]; rw [Fin.revPerm_apply, Fin.val_rev]
      have hi : i.val ≤ s := Nat.le_of_lt_succ i.isLt
      congr 1; omega
    have hrew0 : (∑ j : Fin (s + 1), zeroExtendFin W ((r : ℤ) - (j.val : ℤ))) =
        ∑ p ∈ Finset.range (s + 1), u p := by simpa only [Nat.add_zero] using hrew 0
    rw [hrew0, hrew 1, hrew 2]
    let B := ∑ p ∈ Finset.range (s + 1), u p
    let A := ∑ p ∈ Finset.range (s + 1), u (p + 1)
    let C := ∑ p ∈ Finset.range (s + 1), u (p + 2)
    let M := ∑ p ∈ Finset.Ico 1 (s + 1), u p
    let K := ∑ p ∈ Finset.Ico 1 (s + 1), u (p + 1)
    have hB : B = u 0 + M := by
      dsimp only [B, M]
      rw [← Finset.sum_range_add_sum_Ico u (by omega : 1 ≤ s + 1), Finset.sum_range_one]
    have hA1 : A = M + u (s + 1) := by
      dsimp only [A, M]
      rw [Finset.sum_range_succ, ← Nat.Ico_zero_eq_range, Finset.sum_Ico_add' u 0 s 1]
    have hA2 : A = u 1 + K := by
      dsimp only [A, K]
      rw [← Finset.sum_range_add_sum_Ico (fun p ↦ u (p + 1)) (by omega : 1 ≤ s + 1),
        Finset.sum_range_one]
    have hC : C = K + u (s + 2) := by
      dsimp only [C, K]
      rw [Finset.sum_range_succ, ← Nat.Ico_zero_eq_range,
        Finset.sum_Ico_add' (fun p ↦ u (p + 1)) 0 s 1]
    have hident : A ^ 2 - B * C = (u 1 * A - u 0 * C) + (K * u (s + 1) - M * u (s + 2)) := by
      have hK : K = M + u (s + 1) - u 1 := by linarith
      rw [hB, hA1, hC, hK]; ring
    have hterm1 : 0 ≤ u 1 * A - u 0 * C := by
      dsimp only [A, C]; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_nonneg fun q _ ↦ sub_nonneg.mpr ?_
      dsimp only [u]
      have h := hlc.zeroExtendFin_mul_le hW0 hnoz
        (i := (r : ℤ) + 1 - s) (j := (r : ℤ) + ((q + 1 : ℕ) : ℤ) - s) (by omega)
      convert h using 2 <;> [congr 1; congr 1] <;> omega
    have hterm2 : 0 ≤ K * u (s + 1) - M * u (s + 2) := by
      dsimp only [K, M]; rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_nonneg fun p hp ↦ sub_nonneg.mpr ?_
      rw [Finset.mem_Ico] at hp; dsimp only [u]
      have h := hlc.zeroExtendFin_mul_le hW0 hnoz
        (i := (r : ℤ) + ((p + 1 : ℕ) : ℤ) - s) (j := (r : ℤ) + ((s + 1 : ℕ) : ℤ) - s) (by omega)
      convert h using 2 <;> [congr 1; congr 1] <;> omega
    change B * C ≤ A ^ 2; linarith

end LogConcaveMaxShift

section HarperProduct

private lemma isLogConcaveFin_intCast_iff {n : ℕ} {a : Fin n → ℕ} :
    IsLogConcaveFin (fun i ↦ (a i : ℤ)) ↔ IsLogConcaveFin a := by
  rw [isLogConcaveFin_iff, isLogConcaveFin_iff]
  exact ⟨fun h k hk ↦ by exact_mod_cast h k hk, fun h k hk ↦ by exact_mod_cast h k hk⟩

private lemma card_prod_fin_eq_sum_slices {α : Type*} [Fintype α] [DecidableEq α] {s : ℕ}
    (A : Finset (α × Fin (s + 1))) :
    #A = ∑ j : Fin (s + 1), #(Finset.univ.filter fun x : α ↦ (x, j) ∈ A) := by
  have hmaps : ∀ p ∈ A, p.2 ∈ (Finset.univ : Finset (Fin (s + 1))) := fun _ _ ↦ Finset.mem_univ _
  rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.card_eq_sum_ones]
  refine Finset.card_bij (fun p _ ↦ p.1) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_)
    fun x hx ↦ ⟨(x, j), ?_, rfl⟩
  · rw [Finset.mem_filter] at hp ⊢; exact ⟨Finset.mem_univ _, hp.2 ▸ hp.1⟩
  · rw [Finset.mem_filter] at hp₁ hp₂; exact Prod.ext h (hp₁.2.trans hp₂.2.symm)
  · rw [Finset.mem_filter] at hx ⊢; exact ⟨hx.2, rfl⟩

private lemma card_rankLayer_prod_fin_eq_sliding_sum {α : Type*} [Fintype α] [LE α]
    {ρ : α → ℕ} {N : ℕ} (hNMP : HasNormalizedMatching ρ N) (s r : ℕ) :
    (#(rankLayer (fun p : α × Fin (s + 1) ↦ ρ p.1 + p.2.val) r) : ℤ) =
      ∑ j : Fin (s + 1),
        zeroExtendFin (fun k : Fin (N +
            1) ↦ (#(rankLayer ρ k.val) : ℤ)) ((r : ℤ) - (j.val : ℤ)) := by
  classical
  rw [card_prod_fin_eq_sum_slices, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hjr : j.val ≤ r
  · by_cases hrN : r - j.val ≤ N
    · have hfilt : (Finset.univ.filter fun x : α ↦
          (x, j) ∈ rankLayer (fun p : α × Fin (s + 1) ↦ ρ p.1 + p.2.val) r) =
          rankLayer ρ (r - j.val) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_rankLayer_iff]; omega
      rw [hfilt, show ((r : ℤ) - (j.val : ℤ)) = ((r - j.val : ℕ) : ℤ) by omega,
        zeroExtendFin_natCast _ (by omega : r - j.val < N + 1)]
    · have hempty : (Finset.univ.filter fun x : α ↦
          (x, j) ∈ rankLayer (fun p : α × Fin (s + 1) ↦ ρ p.1 + p.2.val) r) = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_rankLayer_iff] at hx
          have := hNMP.rank_le x; omega
      rw [hempty, Finset.card_empty, Nat.cast_zero,
        zeroExtendFin_of_le _ (by omega : ((N + 1 : ℕ) : ℤ) ≤ (r : ℤ) - (j.val : ℤ))]
  · have hempty : (Finset.univ.filter fun x : α ↦
        (x, j) ∈ rankLayer (fun p : α × Fin (s + 1) ↦ ρ p.1 + p.2.val) r) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_rankLayer_iff] at hx; omega
    rw [hempty, Finset.card_empty, Nat.cast_zero,
      zeroExtendFin_of_neg _ (by omega : (r : ℤ) - (j.val : ℤ) < 0)]

/-- **Harper's product theorem**: if a finite preordered type `(α, ρ, N)` satisfies
`HasNormalizedMatching ρ N` and its rank-layer cardinalities are log-concave (`IsLogConcaveFin`),
then for every `s : ℕ`, `α × Fin (s + 1)` with rank `fun p ↦ ρ p.1 + p.2.val` and top rank `N + s`
also satisfies both `HasNormalizedMatching` and rank-size log-concavity. -/
theorem HasNormalizedMatching.prod_fin {α : Type*} [Fintype α] [Preorder α] {ρ : α → ℕ} {N : ℕ}
    (hNMP : HasNormalizedMatching ρ N)
    (hlc : IsLogConcaveFin (fun k : Fin (N + 1) ↦ #(rankLayer ρ k.val))) (s : ℕ) :
    HasNormalizedMatching (fun p : α × Fin (s + 1) ↦ ρ p.1 + p.2.val) (N + s) ∧
      IsLogConcaveFin (fun r : Fin (N + s + 1) ↦
        #(rankLayer (fun p : α × Fin (s + 1) ↦ ρ p.1 + p.2.val) r.val)) := by
  classical
  let ρ' : α × Fin (s + 1) → ℕ := fun p ↦ ρ p.1 + p.2.val
  let W : Fin (N + 1) → ℤ := fun k ↦ (#(rankLayer ρ k.val) : ℤ)
  have hW_pos : ∀ k : Fin (N + 1), 0 < W k := fun k ↦
    Nat.cast_pos.mpr (hNMP.card_rankLayer_pos (Nat.le_of_lt_succ k.isLt))
  have hW0 : ∀ k, 0 ≤ W k := fun k ↦ (hW_pos k).le
  have hnoz_W : HasNoInternalZerosFin W := hasNoInternalZerosFin_of_pos hW_pos
  have hlc_W : IsLogConcaveFin W := isLogConcaveFin_intCast_iff.mpr hlc
  have hlc' : IsLogConcaveFin (fun r : Fin (N + s + 1) ↦ #(rankLayer ρ' r.val)) := by
    rw [← isLogConcaveFin_intCast_iff]
    have hfun : (fun r : Fin (N + s + 1) ↦ (#(rankLayer ρ' r.val) : ℤ)) =
        fun r : Fin (N + s + 1) ↦ ∑ j : Fin (s + 1), zeroExtendFin W ((r.val : ℤ) - (j.val : ℤ)) :=
      funext fun r ↦ card_rankLayer_prod_fin_eq_sliding_sum hNMP s r.val
    rw [hfun]; exact isLogConcaveFin_sliding_sum hW0 hnoz_W hlc_W s
  refine ⟨⟨fun p ↦ add_le_add (hNMP.rank_le p.1) (Nat.le_of_lt_succ p.2.isLt),
    fun r hr ↦ ?_, fun r hr A hA ↦ ?_⟩, hlc'⟩
  · let j₀ := min r s
    obtain ⟨x, hx⟩ := hNMP.rankLayer_nonempty (k := r - j₀) (by omega)
    refine ⟨(x, ⟨j₀, by omega⟩), mem_rankLayer_iff.mpr ?_⟩
    change ρ x + j₀ = r; rw [mem_rankLayer_iff.mp hx]; omega
  · let WQ : Fin (N + 1) → ℚ := fun k ↦ (#(rankLayer ρ k.val) : ℚ)
    have hWQ_pos : ∀ k : Fin (N + 1), 0 < WQ k := fun k ↦
      Nat.cast_pos.mpr (hNMP.card_rankLayer_pos (Nat.le_of_lt_succ k.isLt))
    have hWQ0 : ∀ k, 0 ≤ WQ k := fun k ↦ (hWQ_pos k).le
    have hnoz_WQ : HasNoInternalZerosFin WQ := hasNoInternalZerosFin_of_pos hWQ_pos
    have hlc_WQ : IsLogConcaveFin WQ := fun k hk ↦ by dsimp only [WQ]; exact_mod_cast hlc k hk
    have hWQ_ext : ∀ z : ℤ, zeroExtendFin WQ z = ((zeroExtendFin W z : ℤ) : ℚ) := fun z ↦ by
      rcases lt_or_ge z 0 with hz0 | hz0
      · rw [zeroExtendFin_of_neg WQ hz0, zeroExtendFin_of_neg W hz0, Int.cast_zero]
      · rcases le_or_gt ((N + 1 : ℕ) : ℤ) z with hzN | hzN
        · rw [zeroExtendFin_of_le WQ hzN, zeroExtendFin_of_le W hzN, Int.cast_zero]
        · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hz0
          have hk : k < N + 1 := Int.ofNat_lt.mp hzN
          rw [zeroExtendFin_natCast WQ hk, zeroExtendFin_natCast W hk]; simp [WQ, W]
    let c : Fin (s + 2) → ℚ := fun m ↦ zeroExtendFin WQ ((r : ℤ) + 1 - (m.val : ℤ))
    have hc0 : ∀ m, 0 ≤ c m := fun m ↦ zeroExtendFin_nonneg hWQ0 _
    have hc_noz : HasNoInternalZerosFin c := fun m₁ m₂ m₃ h12 h23 hm1 hm3 ↦ by
      have h12' : m₁.val ≤ m₂.val := Fin.val_le_of_le h12
      have h23' : m₂.val ≤ m₃.val := Fin.val_le_of_le h23
      exact hnoz_WQ.zeroExtendFin (by omega) (by omega) hm3 hm1
    have hc_lc : IsLogConcaveFin c := fun m hm ↦ by
      dsimp only [c]
      have h := hlc_WQ.zeroExtendFin_mul_le hWQ0 hnoz_WQ
        (i := (r : ℤ) - (m : ℤ)) (j := (r : ℤ) - (m : ℤ)) le_rfl
      have h1 : (r : ℤ) + 1 - ((m + 2 : ℕ) : ℤ) = (r : ℤ) - (m : ℤ) - 1 := by omega
      have h2 : (r : ℤ) + 1 - (m : ℤ) = (r : ℤ) - (m : ℤ) + 1 := by omega
      have h3 : (r : ℤ) + 1 - ((m + 1 : ℕ) : ℤ) = (r : ℤ) - (m : ℤ) := by omega
      rw [h1, h2, h3, sq, mul_comm (zeroExtendFin WQ ((r : ℤ) - (m : ℤ) + 1))]
      exact h
    let B : Fin (s + 1) → Finset α := fun j ↦ Finset.univ.filter fun x ↦ (x, j) ∈ A
    let U : Fin (s + 1) → Finset α := fun j ↦
      Finset.univ.filter fun y ↦ (y, j) ∈ rankUpShadow ρ' r A
    let d : Fin (s + 1) → ℚ := fun j ↦ (#(B j) : ℚ) / c j.succ
    have hd_nonneg : ∀ j, 0 ≤ d j := fun j ↦ div_nonneg (Nat.cast_nonneg _) (hc0 _)
    have hB_empty_of_c_zero : ∀ j : Fin (s + 1), c j.succ = 0 → B j = ∅ := fun j hcj ↦ by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
      have hrank := mem_rankLayer_iff.mp (hA (Finset.mem_filter.mp hx).2)
      dsimp only at hrank
      have hxN : ρ x ≤ N := hNMP.rank_le x
      have hc_eq : c j.succ = WQ ⟨ρ x, by omega⟩ := by
        dsimp only [c]
        rw [Fin.val_succ, show (r : ℤ) + 1 - ((j.val + 1 : ℕ) : ℤ) = (ρ x : ℤ) by omega]
        exact zeroExtendFin_natCast WQ (by omega)
      exact (hWQ_pos ⟨ρ x, by omega⟩).ne' (hc_eq ▸ hcj)
    have hdc_eq : ∀ j : Fin (s + 1), d j * c j.succ = (#(B j) : ℚ) := fun j ↦ by
      rcases eq_or_lt_of_le (hc0 j.succ) with h0 | hpos
      · rw [← h0, mul_zero, hB_empty_of_c_zero j h0.symm, Finset.card_empty, Nat.cast_zero]
      · exact div_mul_cancel₀ _ hpos.ne'
    have hslice1 : ∀ j : Fin (s + 1), d j * c j.castSucc ≤ (#(U j) : ℚ) := fun j ↦ by
      rcases eq_or_lt_of_le (hc0 j.succ) with hcs0 | hcs_pos
      · simp only [d, ← hcs0, div_zero, zero_mul, Nat.cast_nonneg]
      · rcases eq_or_lt_of_le (hc0 j.castSucc) with hcc0 | hcc_pos
        · rw [← hcc0, mul_zero]; exact Nat.cast_nonneg _
        · have hjr : j.val ≤ r := by
            by_contra hgt
            exact hcs_pos.ne' (zeroExtendFin_of_neg WQ (by simp only [Fin.val_succ]; omega))
          have hrjN : r - j.val < N := by
            by_contra hge
            exact hcc_pos.ne' (zeroExtendFin_of_le WQ (by simp only [Fin.val_castSucc]; omega))
          let k := r - j.val
          have hBj_sub : B j ⊆ rankLayer ρ k := fun x hx ↦ by
            have hrank := mem_rankLayer_iff.mp (hA (Finset.mem_filter.mp hx).2)
            dsimp only at hrank
            exact mem_rankLayer_iff.mpr (by omega)
          have hsh_sub : rankUpShadow ρ k (B j) ⊆ U j := fun y hy ↦ by
            rcases mem_rankUpShadow_iff.mp hy with ⟨hyk, x, hxB, hxy⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, mem_rankUpShadow_iff.mpr
              ⟨by dsimp only [ρ']; omega, (x, j), (Finset.mem_filter.mp hxB).2, ⟨hxy, le_rfl⟩⟩⟩
          have hc_succ_eq : c j.succ = (#(rankLayer ρ k) : ℚ) := by
            dsimp only [c]; rw [Fin.val_succ,
              show (r : ℤ) + 1 - ((j.val + 1 : ℕ) : ℤ) = (k : ℤ) by omega,
              zeroExtendFin_natCast WQ (by omega)]
          have hc_cast_eq : c j.castSucc = (#(rankLayer ρ (k + 1)) : ℚ) := by
            dsimp only [c]; rw [Fin.val_castSucc,
              show (r : ℤ) + 1 - (j.val : ℤ) = ((k + 1 : ℕ) : ℤ) by omega,
              zeroExtendFin_natCast WQ (by omega)]
          have hdiv := hNMP.div_le_div_rankUpShadow (𝕜 := ℚ) hrjN hBj_sub
          have hk1_pos : (0 : ℚ) < (#(rankLayer ρ (k + 1)) : ℚ) :=
            Nat.cast_pos.mpr (hNMP.card_rankLayer_pos (by omega))
          rw [div_le_div_iff₀ (hc_succ_eq ▸ hcs_pos) hk1_pos] at hdiv
          dsimp only [d]
          rw [hc_succ_eq, hc_cast_eq, div_mul_eq_mul_div, div_le_iff₀ (hc_succ_eq ▸ hcs_pos)]
          exact hdiv.trans (mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr (Finset.card_le_card hsh_sub)) (Nat.cast_nonneg _))
    have hslice_max : ∀ j : Fin (s + 1), maxShift d j * c j.castSucc ≤ (#(U j) : ℚ) := fun j ↦ by
      by_cases hj0 : j.val = 0
      · simp only [maxShift, hj0, ↓reduceDIte]; exact hslice1 j
      · simp only [maxShift, hj0, ↓reduceDIte]
        let j' : Fin (s + 1) := ⟨j.val - 1, by omega⟩
        have hstep2 : d j' * c j.castSucc ≤ (#(U j) : ℚ) := by
          have hc_eq : c j.castSucc = c j'.succ := by
            dsimp only [c, j']; congr 1; simp only [Fin.val_castSucc, Fin.val_succ]; omega
          have hsub : B j' ⊆ U j := fun x hx ↦ by
            have hxA := (Finset.mem_filter.mp hx).2
            have hrank := mem_rankLayer_iff.mp (hA hxA)
            dsimp only [j'] at hrank
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, mem_rankUpShadow_iff.mpr
              ⟨by dsimp only [ρ']; omega, (x, j'), hxA,
                ⟨le_rfl, Fin.le_iff_val_le_val.mpr (by dsimp only [j']; omega)⟩⟩⟩
          rw [hc_eq, hdc_eq j']; exact Nat.cast_le.mpr (Finset.card_le_card hsub)
        rcases le_total (d j) (d j') with hle | hge
        · rw [max_eq_right hle]; exact hstep2
        · rw [max_eq_left hge]; exact hslice1 j
    have hsum_c_cast : ∑ i : Fin (s + 1), c i.castSucc = (#(rankLayer ρ' (r + 1)) : ℚ) := by
      have hQ : ((#(rankLayer ρ' (r + 1)) : ℤ) : ℚ) =
          ∑ j : Fin (s + 1), ((zeroExtendFin W (((r + 1 : ℕ) : ℤ) - (j.val : ℤ)) : ℤ) : ℚ) := by
        exact_mod_cast card_rankLayer_prod_fin_eq_sliding_sum hNMP s (r + 1)
      rw [Int.cast_natCast] at hQ; rw [hQ]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [c]; rw [Fin.val_castSucc, ← hWQ_ext]; congr 1
    have hsum_c_succ : ∑ i : Fin (s + 1), c i.succ = (#(rankLayer ρ' r) : ℚ) := by
      have hQ : ((#(rankLayer ρ' r) : ℤ) : ℚ) =
          ∑ j : Fin (s + 1), ((zeroExtendFin W ((r : ℤ) - (j.val : ℤ)) : ℤ) : ℚ) := by
        exact_mod_cast card_rankLayer_prod_fin_eq_sliding_sum hNMP s r
      rw [Int.cast_natCast] at hQ; rw [hQ]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [c]; rw [Fin.val_succ, ← hWQ_ext]; congr 1; omega
    have hcardA_Q : (#A : ℚ) = ∑ j : Fin (s + 1), d j * c j.succ := by
      rw [card_prod_fin_eq_sum_slices A, Nat.cast_sum]
      exact Finset.sum_congr rfl fun j _ ↦ (hdc_eq j).symm
    have hcardU_Q : ∑ j : Fin (s + 1), maxShift d j * c j.castSucc ≤
        (#(rankUpShadow ρ' r A) : ℚ) := by
      rw [card_prod_fin_eq_sum_slices (rankUpShadow ρ' r A), Nat.cast_sum]
      exact Finset.sum_le_sum fun j _ ↦ hslice_max j
    have hmain_Q : (#A : ℚ) * (#(rankLayer ρ' (r + 1)) : ℚ) ≤
        (#(rankUpShadow ρ' r A) : ℚ) * (#(rankLayer ρ' r) : ℚ) := by
      rw [hcardA_Q, ← hsum_c_cast, ← hsum_c_succ]
      exact (max_shift_mul_le s hc0 hc_noz hc_lc _ d rfl hd_nonneg).trans
        (mul_le_mul_of_nonneg_right hcardU_Q (Finset.sum_nonneg fun _ _ ↦ hc0 _))
    exact_mod_cast hmain_Q

end HarperProduct

/-! ### 4. Chain products: rank-layer positivity, normalized matching, LYM, and $k$-Sperner -/

section ChainProdLYM

section PositivityAndSymmetry

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every rank layer `0 ≤ r ≤ ∑ i, s i` of a finite chain product `(i : ι) → Fin (s i + 1)` is
nonempty. -/
theorem rankLayer_chainProdRank_nonempty {s : ι → ℕ} {r : ℕ} (hr : r ≤ ∑ i, s i) :
    (rankLayer (chainProdRank s) r).Nonempty := by
  rw [← Finset.card_pos, card_rankLayer_chainProdRank_eq_card_boundedWeakCompositions,
    Finset.card_pos, Combinatorics.boundedWeakCompositions_nonempty_iff]
  exact hr

/-- Any rank layer above `∑ i, s i` on `(i : ι) → Fin (s i + 1)` is empty. -/
theorem rankLayer_chainProdRank_eq_empty_of_sum_lt {s : ι → ℕ} {r : ℕ} (hr : ∑ i, s i < r) :
    rankLayer (chainProdRank s) r = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
    have := chainProdRank_le_sum s x; have := mem_rankLayer_iff.mp hx; omega

/-- Exact nonemptiness characterization for `rankLayer (chainProdRank s) r`. -/
@[simp, grind =]
theorem rankLayer_chainProdRank_nonempty_iff (s : ι → ℕ) (r : ℕ) :
    (rankLayer (chainProdRank s) r).Nonempty ↔ r ≤ ∑ i, s i := by
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, rankLayer_chainProdRank_nonempty⟩
  rw [← mem_rankLayer_iff.mp hx]; exact chainProdRank_le_sum s x

/-- Every rank layer `0 ≤ r ≤ ∑ i, s i` of `(i : ι) → Fin (s i + 1)` has strictly positive
cardinality. -/
theorem card_rankLayer_chainProdRank_pos {s : ι → ℕ} {r : ℕ} (hr : r ≤ ∑ i, s i) :
    0 < #(rankLayer (chainProdRank s) r) :=
  Finset.card_pos.mpr (rankLayer_chainProdRank_nonempty hr)

/-- Rank-layer cardinality symmetry on `(i : ι) → Fin (s i + 1)`. -/
theorem card_rankLayer_chainProdRank_symm (s : ι → ℕ) {r : ℕ} (hr : r ≤ ∑ i, s i) :
    #(rankLayer (chainProdRank s) r) = #(rankLayer (chainProdRank s) ((∑ i, s i) - r)) := by
  obtain ⟨𝒞, h𝒞⟩ := exists_isSymmetricChainDecomp_chainProd s
  exact h𝒞.card_rankLayer_symm hr

end PositivityAndSymmetry

section ChainProdNMP

private def snocChainProdOrderIso' {n : ℕ} (s : Fin (n + 1) → ℕ) :
    (((i : Fin n) → Fin (s i.castSucc + 1)) × Fin (s (Fin.last n) + 1)) ≃o
      ((i : Fin (n + 1)) → Fin (s i + 1)) where
  toFun p := Fin.snoc p.1 p.2
  invFun z := (Fin.init z, z (Fin.last n))
  left_inv p := by ext i <;> simp
  right_inv z := by ext i; exact Fin.lastCases (by simp) (fun j ↦ by simp [Fin.init]) i
  map_rel_iff' {p q} :=
    ⟨fun h ↦ ⟨fun i ↦ by simpa using h i.castSucc, by simpa using h (Fin.last n)⟩,
      fun h i ↦ Fin.lastCases (by simpa using h.2) (fun j ↦ by simpa using h.1 j) i⟩

private lemma chainProdRank_snoc' {n : ℕ} (s : Fin (n + 1) → ℕ)
    (p : ((i : Fin n) → Fin (s i.castSucc + 1)) × Fin (s (Fin.last n) + 1)) :
    chainProdRank s (snocChainProdOrderIso' s p) =
      chainProdRank (fun i : Fin n ↦ s i.castSucc) p.1 + p.2.val := by
  rw [chainProdRank_def, chainProdRank_def, Fin.sum_univ_castSucc]; congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ by simp [snocChainProdOrderIso']
  · simp [snocChainProdOrderIso']

private def piCongrOrderIso' {ι κ : Type*} (e : ι ≃ κ) (s : κ → ℕ) :
    ((i : ι) → Fin (s (e i) + 1)) ≃o ((j : κ) → Fin (s j + 1)) where
  toFun x j := Fin.cast (congrArg (· + 1) (congrArg s (e.apply_symm_apply j))) (x (e.symm j))
  invFun y i := y (e i)
  left_inv x := funext fun i ↦ Fin.ext (congrArg (fun k ↦ (x k : ℕ)) (e.symm_apply_apply i))
  right_inv y := funext fun j ↦ Fin.ext (congrArg (fun k ↦ (y k : ℕ)) (e.apply_symm_apply j))
  map_rel_iff' {x y} := by
    refine ⟨fun h i ↦ ?_, fun h j ↦ Fin.val_le_of_le (h (e.symm j))⟩
    have hi : (x (e.symm (e i)) : ℕ) ≤ (y (e.symm (e i)) : ℕ) := Fin.val_le_of_le (h (e i))
    change (x i : ℕ) ≤ (y i : ℕ)
    rwa [congrArg (fun k ↦ (x k : ℕ)) (e.symm_apply_apply i),
      congrArg (fun k ↦ (y k : ℕ)) (e.symm_apply_apply i)] at hi

private lemma hasNormalizedMatching_and_isLogConcaveFin_fin (n : ℕ) (s : Fin n → ℕ) :
    HasNormalizedMatching (chainProdRank s) (∑ i, s i) ∧
      IsLogConcaveFin (fun r : Fin ((∑ i, s i) + 1) ↦ #(rankLayer (chainProdRank s) r.val)) := by
  induction n with
  | zero =>
    refine ⟨⟨fun x ↦ chainProdRank_le_sum s x, fun k hk ↦ rankLayer_chainProdRank_nonempty hk,
      fun k hk ↦ ?_⟩, isLogConcaveFin_of_le_two (by simp) _⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hk; exact absurd hk (Nat.not_lt_zero k)
  | succ n ih =>
    obtain ⟨hNMP₀, hlc₀⟩ := ih (fun i : Fin n ↦ s i.castSucc)
    obtain ⟨hNMP_prod, hlc_prod⟩ := hNMP₀.prod_fin hlc₀ (s (Fin.last n))
    have hsum : (∑ i : Fin n, s i.castSucc) + s (Fin.last n) = ∑ i : Fin (n + 1), s i :=
      (Fin.sum_univ_castSucc s).symm
    refine ⟨by rw [← hsum]; exact (OrderIso.hasNormalizedMatching_iff (snocChainProdOrderIso' s)
      (chainProdRank_snoc' s)).mpr hNMP_prod, fun k hk ↦ ?_⟩
    have hstep := hlc_prod k (by omega)
    dsimp only at hstep ⊢
    rwa [card_rankLayer_eq_of_equiv (snocChainProdOrderIso' s).toEquiv (chainProdRank_snoc' s),
      card_rankLayer_eq_of_equiv (snocChainProdOrderIso' s).toEquiv (chainProdRank_snoc' s),
      card_rankLayer_eq_of_equiv (snocChainProdOrderIso' s).toEquiv (chainProdRank_snoc' s)]

/-- Every finite product of finite chains `(i : ι) → Fin (s i + 1)` satisfies Harper's normalized
matching property with respect to `chainProdRank s` and top rank `∑ i, s i`. -/
theorem hasNormalizedMatching_chainProd {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → ℕ) :
    HasNormalizedMatching (chainProdRank s) (∑ i, s i) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  obtain ⟨hNMP₀, _⟩ := hasNormalizedMatching_and_isLogConcaveFin_fin (Fintype.card ι) (s ∘ e)
  have hrank : ∀ x, chainProdRank s (piCongrOrderIso' e s x) = chainProdRank (s ∘ e) x := fun x ↦ by
    rw [chainProdRank_def, chainProdRank_def]; symm
    refine Fintype.sum_equiv e _ (fun j ↦ ((piCongrOrderIso' e s x j : Fin (s j + 1)) : ℕ))
      fun i ↦ ?_
    simp only [piCongrOrderIso', RelIso.coe_fn_mk, Equiv.coe_fn_mk, Fin.val_cast]
    exact congrArg (fun k ↦ (x k : ℕ)) (e.symm_apply_apply i).symm
  rw [← e.sum_comp s]
  exact (OrderIso.hasNormalizedMatching_iff (piCongrOrderIso' e s) hrank).mpr hNMP₀

/-- The rank-layer cardinality sequence `r ↦ #(rankLayer (chainProdRank s) r)` of any finite product
of finite chains `(i : ι) → Fin (s i + 1)` is log-concave (`IsLogConcaveFin`). -/
theorem isLogConcaveFin_card_rankLayer_chainProd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) :
    IsLogConcaveFin (fun r : Fin ((∑ i, s i) + 1) ↦ #(rankLayer (chainProdRank s) r.val)) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  obtain ⟨_, hlc₀⟩ := hasNormalizedMatching_and_isLogConcaveFin_fin (Fintype.card ι) (s ∘ e)
  have hrank : ∀ x, chainProdRank s (piCongrOrderIso' e s x) = chainProdRank (s ∘ e) x := fun x ↦ by
    rw [chainProdRank_def, chainProdRank_def]; symm
    refine Fintype.sum_equiv e _ (fun j ↦ ((piCongrOrderIso' e s x j : Fin (s j + 1)) : ℕ))
      fun i ↦ ?_
    simp only [piCongrOrderIso', RelIso.coe_fn_mk, Equiv.coe_fn_mk, Fin.val_cast]
    exact congrArg (fun k ↦ (x k : ℕ)) (e.symm_apply_apply i).symm
  have hsum : ∑ i : Fin (Fintype.card ι), s (e i) = ∑ j : ι, s j := e.sum_comp s
  intro k hk
  have hstep := hlc₀ k (by dsimp only [Function.comp_apply]; omega)
  dsimp only at hstep ⊢
  rwa [card_rankLayer_eq_of_equiv (piCongrOrderIso' e s).toEquiv hrank,
    card_rankLayer_eq_of_equiv (piCongrOrderIso' e s).toEquiv hrank,
    card_rankLayer_eq_of_equiv (piCongrOrderIso' e s).toEquiv hrank]

end ChainProdNMP

section MainInequalities

/-- **Anderson–Harper LYM inequality (slice-density form)**: for any finite antichain `𝒜` in the
finite chain product `(i : ι) → Fin (s i + 1)` and any strictly ordered semifield `𝕜`,
`∑ r ∈ Finset.range (∑ i, s i + 1), (#(𝒜 ∩ rankLayer (chainProdRank s) r) : 𝕜) /
#(rankLayer (chainProdRank s) r) ≤ 1`. -/
theorem sum_card_inter_rankLayer_div_le_one_of_isAntichain {𝕜 ι : Type*}
    [Semifield 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [Fintype ι] [DecidableEq ι]
    {s : ι → ℕ} {𝒜 : Finset ((i : ι) → Fin (s i + 1))}
    (h𝒜 : IsAntichain (· ≤ ·) (𝒜 : Set ((i : ι) → Fin (s i + 1)))) :
    ∑ r ∈ Finset.range (∑ i, s i + 1),
      (#(𝒜 ∩ rankLayer (chainProdRank s) r) : 𝕜) / (#(rankLayer (chainProdRank s) r) : 𝕜) ≤ 1 :=
  (hasNormalizedMatching_chainProd s).sum_card_inter_rankLayer_div_le_one_of_isAntichain h𝒜

/-- **Anderson–Harper LYM inequality (elementwise form)**: for any finite antichain `𝒜` in
`(i : ι) → Fin (s i + 1)` and any strictly ordered semifield `𝕜`,
`∑ x ∈ 𝒜, (#(rankLayer (chainProdRank s) (chainProdRank s x)) : 𝕜)⁻¹ ≤ 1`. -/
theorem sum_inv_card_rankLayer_le_one_of_isAntichain {𝕜 ι : Type*}
    [Semifield 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [Fintype ι] [DecidableEq ι]
    {s : ι → ℕ} {𝒜 : Finset ((i : ι) → Fin (s i + 1))}
    (h𝒜 : IsAntichain (· ≤ ·) (𝒜 : Set ((i : ι) → Fin (s i + 1)))) :
    ∑ x ∈ 𝒜, ((#(rankLayer (chainProdRank s) (chainProdRank s x)) : 𝕜))⁻¹ ≤ 1 :=
  (hasNormalizedMatching_chainProd s).sum_inv_card_rankLayer_le_one_of_isAntichain h𝒜

/-- **Multi-layer $k$-Sperner LYM inequality (slice-density form)**: for any `k`-chain-free finite
subset `𝒜` of `(i : ι) → Fin (s i + 1)` and any strictly ordered semifield `𝕜`,
`∑ r ∈ Finset.range (∑ i, s i + 1), (#(𝒜 ∩ rankLayer (chainProdRank s) r) : 𝕜) /
#(rankLayer (chainProdRank s) r) ≤ k`. -/
theorem sum_card_inter_rankLayer_div_le_of_isChainFree {𝕜 ι : Type*}
    [Semifield 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [Fintype ι] [DecidableEq ι]
    {s : ι → ℕ} {k : ℕ} {𝒜 : Finset ((i : ι) → Fin (s i + 1))}
    (h𝒜 : (𝒜 : Set ((i : ι) → Fin (s i + 1))).IsChainFree k) :
    ∑ r ∈ Finset.range (∑ i, s i + 1),
      (#(𝒜 ∩ rankLayer (chainProdRank s) r) : 𝕜) / (#(rankLayer (chainProdRank s) r) : 𝕜) ≤ k :=
  (hasNormalizedMatching_chainProd s).sum_card_inter_rankLayer_div_le_of_isChainFree h𝒜

/-- **Multi-layer $k$-Sperner LYM inequality (elementwise form)**: for any `k`-chain-free finite
subset `𝒜` of `(i : ι) → Fin (s i + 1)` and any strictly ordered semifield `𝕜`,
`∑ x ∈ 𝒜, (#(rankLayer (chainProdRank s) (chainProdRank s x)) : 𝕜)⁻¹ ≤ k`. -/
theorem sum_inv_card_rankLayer_le_of_isChainFree {𝕜 ι : Type*}
    [Semifield 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [Fintype ι] [DecidableEq ι]
    {s : ι → ℕ} {k : ℕ} {𝒜 : Finset ((i : ι) → Fin (s i + 1))}
    (h𝒜 : (𝒜 : Set ((i : ι) → Fin (s i + 1))).IsChainFree k) :
    ∑ x ∈ 𝒜, ((#(rankLayer (chainProdRank s) (chainProdRank s x)) : 𝕜))⁻¹ ≤ k :=
  (hasNormalizedMatching_chainProd s).sum_inv_card_rankLayer_le_of_isChainFree h𝒜

/-- **Unconditional $k$-Sperner theorem for finite chain products**: for every `k : ℕ` (with no
`k ≤ ∑ i, s i + 1` assumption) and every `k`-chain-free finite subset `𝒜` of
`(i : ι) → Fin (s i + 1)`, `#𝒜 ≤ ∑ r ∈ centralRankIndices (∑ i, s i) k,
#(rankLayer (chainProdRank s) r)`. -/
theorem card_le_sum_centralRankIndices_of_isChainFree_chainProd {ι : Type*} [Fintype ι]
    [DecidableEq ι] {s : ι → ℕ} {k : ℕ} {𝒜 : Finset ((i : ι) → Fin (s i + 1))}
    (h𝒜 : (𝒜 : Set ((i : ι) → Fin (s i + 1))).IsChainFree k) :
    #𝒜 ≤ ∑ r ∈ centralRankIndices (∑ i, s i) k, #(rankLayer (chainProdRank s) r) :=
  (hasNormalizedMatching_chainProd s).card_le_sum_centralRankIndices_of_isChainFree
    (fun m hm ↦ card_rankLayer_chainProdRank_symm s (r := m) hm)
    (isUnimodalFin_card_rankLayer_chainProd s) h𝒜

end MainInequalities

end ChainProdLYM

/-! ### 5. Non-vacuity and sharpness witnesses on `Fin 2 → Fin 3` -/

section Witnesses

/-- Positive and negative witnesses for `Order.HasNormalizedMatching` on the nontrivial chain
product `Fin 2 → Fin 3`: top rank `4` satisfies normalized matching, whereas top rank `5` fails
because rank layer `5` is empty. -/
theorem exists_hasNormalizedMatching_and_not_fin_two_three :
    HasNormalizedMatching (chainProdRank (fun _ : Fin 2 ↦ 2)) 4 ∧
      ¬ HasNormalizedMatching (chainProdRank (fun _ : Fin 2 ↦ 2)) 5 := by
  have hsum : ∑ _i : Fin 2, (2 : ℕ) = 4 := by decide
  refine ⟨hsum ▸ hasNormalizedMatching_chainProd (fun _ : Fin 2 ↦ 2), fun h5 ↦ ?_⟩
  have hne := h5.rankLayer_nonempty (k := 5) le_rfl
  rw [rankLayer_chainProdRank_eq_empty_of_sum_lt (s := fun _ : Fin 2 ↦ 2) (by rw [hsum]; decide)]
    at hne
  exact Finset.not_nonempty_empty hne

/-- Sharpness and hypothesis-necessity witnesses for the Anderson–Harper LYM inequality on
`Fin 2 → Fin 3`: the middle rank layer `rankLayer (chainProdRank (fun _ ↦ 2)) 2` is a nonempty
antichain attaining LYM sum `= 1`, whereas the $2$-element chain `{![0, 0], ![1, 0]}` violates
`IsAntichain` and has LYM sum strictly greater than `1`. -/
theorem exists_lym_eq_one_and_chain_gt_one_fin_two_three :
    (∃ 𝒜 : Finset (Fin 2 → Fin 3),
        𝒜.Nonempty ∧ IsAntichain (· ≤ ·) (𝒜 : Set (Fin 2 → Fin 3)) ∧
          ∑ r ∈ Finset.range (∑ _i : Fin 2, 2 + 1),
            (#(𝒜 ∩ rankLayer (chainProdRank (fun _ : Fin 2 ↦ 2)) r) : ℚ) /
              (#(rankLayer (chainProdRank (fun _ : Fin 2 ↦ 2)) r) : ℚ) = 1) ∧
      ∃ 𝒟 : Finset (Fin 2 → Fin 3),
        ¬ IsAntichain (· ≤ ·) (𝒟 : Set (Fin 2 → Fin 3)) ∧
          1 < ∑ r ∈ Finset.range (∑ _i : Fin 2, 2 + 1),
            (#(𝒟 ∩ rankLayer (chainProdRank (fun _ : Fin 2 ↦ 2)) r) : ℚ) /
              (#(rankLayer (chainProdRank (fun _ : Fin 2 ↦ 2)) r) : ℚ) := by
  have hsum : ∑ _i : Fin 2, (2 : ℕ) = 4 := by decide
  refine ⟨⟨rankLayer (chainProdRank (fun _ : Fin 2 ↦ 2)) 2,
      rankLayer_chainProdRank_nonempty (s := fun _ : Fin 2 ↦ 2) (by rw [hsum]; decide),
      isAntichain_rankLayer (fun _ _ hxy ↦ chainProdRank_strictMono (fun _ : Fin 2 ↦ 2) hxy) 2,
      ?_⟩,
    ⟨{![0, 0], ![1, 0]}, ?_, ?_⟩⟩
  · have hterm : ∀ r ∈ Finset.range (∑ _i : Fin 2, 2 + 1),
        (#(rankLayer (chainProdRank (fun _ : Fin 2 ↦ 2)) 2 ∩
            rankLayer (chainProdRank (fun _ : Fin 2 ↦ 2)) r) : ℚ) /
          (#(rankLayer (chainProdRank (fun _ : Fin 2 ↦ 2)) r) : ℚ) =
          if r = 2 then 1 else 0 := fun r _ ↦ by
      split_ifs with hr2
      · subst hr2; rw [Finset.inter_self]
        have hpos : (0 : ℚ) < (#(rankLayer (chainProdRank (fun _ : Fin 2 ↦ 2)) 2) : ℚ) :=
          Nat.cast_pos.mpr
            (card_rankLayer_chainProdRank_pos (s := fun _ : Fin 2 ↦ 2) (by rw [hsum]; decide))
        exact div_self hpos.ne'
      · have hempty : rankLayer (chainProdRank (fun _ : Fin 2 ↦ 2)) 2 ∩
            rankLayer (chainProdRank (fun _ : Fin 2 ↦ 2)) r = ∅ :=
          Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
            rcases Finset.mem_inter.mp hx with ⟨h1, h2⟩
            rw [mem_rankLayer_iff] at h1 h2; exact hr2 (h2.symm.trans h1)
        simp [hempty]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']; simp [hsum]
  · intro hanti
    exact hanti (x := ![0, 0]) (by simp) (y := ![1, 0]) (by simp) (by decide) (by decide)
  · let 𝒟 : Finset (Fin 2 → Fin 3) := {![0, 0], ![1, 0]}
    let f : ℕ → ℚ := fun r ↦
      (#(𝒟 ∩ rankLayer (chainProdRank (fun _ : Fin 2 ↦ 2)) r) : ℚ) /
        (#(rankLayer (chainProdRank (fun _ : Fin 2 ↦ 2)) r) : ℚ)
    have hf0 : f 0 = 1 := by
      have hL0 : rankLayer (chainProdRank (fun _ : Fin 2 ↦ 2)) 0 = {![0, 0]} := by
        ext x
        rw [mem_rankLayer_iff, chainProdRank_eq_zero_iff (fun _ : Fin 2 ↦ 2),
          Finset.mem_singleton]
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> (subst h; ext i; fin_cases i <;> rfl)
      have hint0 : 𝒟 ∩ rankLayer (chainProdRank (fun _ : Fin 2 ↦ 2)) 0 = {![0, 0]} := by
        rw [hL0]; ext x; simp [𝒟]
      dsimp only [f]; rw [hint0, hL0]; norm_num
    have hf1_pos : 0 < f 1 := by
      have hmem1 : (![1, 0] : Fin 2 → Fin 3) ∈
          𝒟 ∩ rankLayer (chainProdRank (fun _ : Fin 2 ↦ 2)) 1 :=
        Finset.mem_inter.mpr ⟨by simp [𝒟], mem_rankLayer_iff.mpr (by decide)⟩
      have hnum : (0 : ℚ) < (#(𝒟 ∩ rankLayer (chainProdRank (fun _ : Fin 2 ↦ 2)) 1) : ℚ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨![1, 0], hmem1⟩)
      have hden : (0 : ℚ) < (#(rankLayer (chainProdRank (fun _ : Fin 2 ↦ 2)) 1) : ℚ) :=
        Nat.cast_pos.mpr
          (card_rankLayer_chainProdRank_pos (s := fun _ : Fin 2 ↦ 2) (by rw [hsum]; decide))
      exact div_pos hnum hden
    have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (∑ _i : Fin 2, 2 + 1) := fun r hr ↦ by
      rw [hsum]; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rw [Finset.mem_range]; omega
    have hge := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (f := f) (fun r _ _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    rw [Finset.sum_pair (by decide), hf0] at hge
    change 1 < ∑ r ∈ Finset.range (∑ _i : Fin 2, 2 + 1), f r; linarith

end Witnesses

end Order
