module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Combinatorics.SetFamily.Shadow

import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Data.Nat.Choose.Sum

/-!
# Upward Local LYM, Equality Rigidity, and Erdős's $k$-Sperner Theorem

This module develops shadow duality, exact equality characterizations for local and global
Lubell–Yamamoto–Meshalkin (LYM) inequalities and Sperner's theorem, Mirsky's minimal-element
peeling decomposition of $k$-chain-free finite posets, and Erdős's sharp $k$-Sperner theorem on the
Boolean lattice:

1. **Upward local LYM inequalities**: dualizing downward local LYM via elementwise complementation
   `Finset.compls` proves `#𝒜 * (Fintype.card α - r) ≤ #(∂⁺ 𝒜) * (r + 1)` and, for
   `r < Fintype.card α`, `(#𝒜 : 𝕜) / (Fintype.card α).choose r ≤
   #(∂⁺ 𝒜) / (Fintype.card α).choose (r + 1)` over any strictly ordered semifield `𝕜`.
2. **Equality rigidity in local LYM, global LYM, and Sperner's theorem**: exchange connectivity on
   `powersetCard r univ` forces equality in downward local LYM (`1 ≤ r ≤ Fintype.card α`) and upward
   local LYM (`r < Fintype.card α`) iff `𝒜 = ∅ ∨ 𝒜 = powersetCard r univ`. Telescoping across
   `Finset.falling` characterizes equality `= 1` in global LYM iff `𝒜 = powersetCard r univ` for
   some `r ≤ Fintype.card α`, and binomial unimodality/symmetry characterizes equality in Sperner's
   theorem (with even and odd parity specializations).
3. **$k$-chain-free sets, Mirsky peeling, and Erdős's $k$-Sperner theorem**: `Set.IsChainFree k s`
   forbids strict `(k + 1)`-chains; `Finset.isChainFree_coe_iff_exists_antichain_partition` proves
   finite `k`-chain-free posets decompose into `k` antichains; and `Finset.middleLayerIndices` /
   `Finset.middleLayers` give Erdős's sharp $k$-Sperner bounds.

## Main declarations

- `Finset.local_lubell_yamamoto_meshalkin_upShadow_mul`,
  `Finset.local_lubell_yamamoto_meshalkin_upShadow_div`: multiplicative and normalized-density
  upward local LYM inequalities.
- `Finset.local_lubell_yamamoto_meshalkin_inequality_mul_eq_iff`,
  `Finset.local_lubell_yamamoto_meshalkin_inequality_div_eq_iff`,
  `Finset.local_lubell_yamamoto_meshalkin_upShadow_mul_eq_iff`,
  `Finset.local_lubell_yamamoto_meshalkin_upShadow_div_eq_iff`: exact equality characterizations
  `𝒜 = ∅ ∨ 𝒜 = powersetCard r univ` in downward and upward local LYM.
- `Finset.sum_card_slice_div_choose_eq_one_iff`, `Finset.sum_inv_choose_eq_one_iff`: equality
  `= 1` in the slice-density and reciprocal-binomial LYM inequalities.
- `IsAntichain.sperner_eq_iff`, `IsAntichain.sperner_eq_iff_of_even`,
  `IsAntichain.sperner_eq_iff_of_odd`: equality characterization in Sperner's theorem and its
  even/odd ambient cardinality corollaries.
- `Set.IsChainFree`, `Set.isChainFree_def`, `Set.isChainFree_iff`, `Set.isChainFree_zero_iff`,
  `Set.isChainFree_one_iff_isAntichain`, `Set.IsChainFree.mono_left`, `Set.IsChainFree.mono`,
  `Set.exists_isChainFree_and_not_isChainFree_int`,
  `Set.exists_isChainFree_and_not_isChainFree_finset_fin_three`: $k$-chain-free predicate API and
  nontrivial positive/negative witnesses.
- `Finset.middleLayerIndices`, `Finset.middleLayers`, `Finset.card_middleLayerIndices`,
  `Finset.card_middleLayers`: middle layer index intervals and middle $k$-layer families.
- `Finset.isChainFree_coe_iff_exists_antichain_partition`: Mirsky peeling characterization of
  $k$-chain-free finite subsets of a partial order.
- `Finset.sum_inv_choose_le_of_isChainFree`, `Finset.sum_card_slice_div_choose_le_of_isChainFree`,
  `Finset.card_le_sum_choose_middleLayerIndices_of_isChainFree`,
  `Finset.isChainFree_middleLayers`, `Finset.card_middleLayers_univ`: Erdős's $k$-Sperner LYM
  bounds, cardinality bound, and sharpness of middle $k$-layer families.
-/

@[expose] public section

open Finset Nat
open scoped FinsetFamily

namespace Finset

section UpwardLocalLYM

variable {α : Type*} [DecidableEq α] [Fintype α] {𝒜 : Finset (Finset α)} {r : ℕ}

/-- Multiplicative upward local LYM inequality: for any $r$-uniform family $\mathcal{A}$ of subsets
of a finite type $\alpha$, $|\mathcal{A}| (|\alpha| - r) \le |\partial^+ \mathcal{A}| (r + 1)$ in
$\mathbb{N}$ (with saturating subtraction when $r \ge |\alpha|$). -/
theorem local_lubell_yamamoto_meshalkin_upShadow_mul (h𝒜 : (𝒜 : Set (Finset α)).Sized r) :
    #𝒜 * (Fintype.card α - r) ≤ #(∂⁺ 𝒜) * (r + 1) := by
  obtain hr | hr := le_or_gt (Fintype.card α) r
  · rw [Nat.sub_eq_zero_of_le hr, mul_zero]; exact Nat.zero_le _
  · have h := local_lubell_yamamoto_meshalkin_inequality_mul h𝒜.compls
    rwa [card_compls, shadow_compls, card_compls, Nat.sub_sub_self hr.le] at h

/-- Normalized upward local LYM inequality: for any $r$-uniform family $\mathcal{A}$ of subsets of
a finite type $\alpha$ with $r < |\alpha|$ and any strictly ordered semifield $\mathbb{k}$,
$|\mathcal{A}| / \binom{|\alpha|}{r} \le |\partial^+ \mathcal{A}| / \binom{|\alpha|}{r + 1}$. -/
theorem local_lubell_yamamoto_meshalkin_upShadow_div {𝕜 : Type*}
    [Semifield 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    (hr : r < Fintype.card α) (h𝒜 : (𝒜 : Set (Finset α)).Sized r) :
    (#𝒜 : 𝕜) / (Fintype.card α).choose r ≤ #(∂⁺ 𝒜) / (Fintype.card α).choose (r + 1) := by
  have h := local_lubell_yamamoto_meshalkin_inequality_div (𝕜 := 𝕜) (Nat.sub_ne_zero_of_lt hr)
    h𝒜.compls
  have hch₁ : (Fintype.card α).choose (Fintype.card α - r) = (Fintype.card α).choose r :=
    Nat.choose_symm hr.le
  have hch₂ :
      (Fintype.card α).choose (Fintype.card α - r - 1) = (Fintype.card α).choose (r + 1) := by
    rw [Nat.sub_sub, ← Nat.choose_symm (Nat.succ_le_of_lt hr)]
  rwa [card_compls, shadow_compls, card_compls, hch₁, hch₂] at h

end UpwardLocalLYM

section LocalLYMEquality
private lemma mem_of_forall_insert_mem_shadow {α : Type*} [DecidableEq α]
    {𝒜 : Finset (Finset α)} {r : ℕ} (h𝒜 : (𝒜 : Set (Finset α)).Sized r)
    (hsat : ∀ t ∈ ∂ 𝒜, ∀ y, y ∉ t → insert y t ∈ 𝒜) :
    ∀ d, ∀ s ∈ 𝒜, ∀ b : Finset α, #b = r → #(b \ s) = d → b ∈ 𝒜
  | 0, s, hs, b, hb, hd =>
    eq_of_subset_of_card_le (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hd))
      (hb ▸ (h𝒜 hs).le) ▸ hs
  | d + 1, s, hs, b, hb, hd => by
    obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < #(b \ s))
    obtain ⟨hyb, hys⟩ := mem_sdiff.mp hy
    have hcard_eq : #s = #b := (h𝒜 hs).trans hb.symm
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < #(s \ b) by
      have h₁ := card_sdiff_add_card_inter s b
      have h₂ := card_sdiff_add_card_inter b s
      rw [inter_comm] at h₁; omega)
    obtain ⟨hxs, hxb⟩ := mem_sdiff.mp hx
    have hs' : insert y (s.erase x) ∈ 𝒜 :=
      hsat _ (erase_mem_shadow hs hxs) y fun h ↦ hys (mem_of_mem_erase h)
    have hbs' : b \ insert y (s.erase x) = (b \ s).erase y := by
      ext z; simp only [mem_sdiff, mem_insert, mem_erase]
      exact ⟨fun ⟨hzb, hnot⟩ ↦ ⟨fun hzy ↦ hnot (Or.inl hzy), hzb,
        fun hzs ↦ hnot (Or.inr ⟨fun hzx ↦ hxb (hzx ▸ hzb), hzs⟩)⟩,
        fun ⟨hzy, hzb, hzs⟩ ↦ ⟨hzb, fun h ↦ h.elim hzy fun hze ↦ hzs hze.2⟩⟩
    exact mem_of_forall_insert_mem_shadow h𝒜 hsat d _ hs' b hb
      (by rw [hbs', card_erase_of_mem hy, hd, Nat.add_sub_cancel])

variable {α : Type*} [DecidableEq α] [Fintype α] {𝒜 : Finset (Finset α)} {r : ℕ}
private lemma shadow_powersetCard_univ (hr₀ : 1 ≤ r) (hr : r ≤ Fintype.card α) :
    ∂ (powersetCard r (univ : Finset α)) = powersetCard (r - 1) univ := by
  ext t; simp only [mem_shadow_iff_insert_mem, mem_powersetCard_univ]
  refine ⟨fun ⟨a, hat, hcard⟩ ↦ by rw [card_insert_of_notMem hat] at hcard; omega, fun ht ↦ ?_⟩
  obtain ⟨a, _, hat⟩ := exists_mem_notMem_of_card_lt_card
    (show #t < #(univ : Finset α) by rw [ht, card_univ]; omega)
  exact ⟨a, hat, by rw [card_insert_of_notMem hat, ht]; omega⟩

private lemma compls_powersetCard_univ (hr : r ≤ Fintype.card α) :
    (powersetCard r (univ : Finset α))ᶜˢ = powersetCard (Fintype.card α - r) univ := by
  ext s; simp only [mem_compls, mem_powersetCard_univ, card_compl]
  have hs : #s ≤ Fintype.card α := s.card_le_univ
  omega

/-- Multiplicative equality rigidity in downward local LYM: for $1 \le r \le |\alpha|$ and an
$r$-uniform family $\mathcal{A}$ on $\alpha$, $|\mathcal{A}| r = |\partial \mathcal{A}| (|\alpha| -
r + 1)$ holds if and only if $\mathcal{A} = \emptyset$ or $\mathcal{A} = \binom{\alpha}{r}$. -/
theorem local_lubell_yamamoto_meshalkin_inequality_mul_eq_iff
    (hr₀ : 1 ≤ r) (hr : r ≤ Fintype.card α) (h𝒜 : (𝒜 : Set (Finset α)).Sized r) :
    #𝒜 * r = #(∂ 𝒜) * (Fintype.card α - r + 1) ↔ 𝒜 = ∅ ∨ 𝒜 = powersetCard r univ := by
  constructor
  · intro heq
    by_cases hne : 𝒜 = ∅
    · exact Or.inl hne
    · right
      obtain ⟨s₀, hs₀⟩ := ne_empty_iff_nonempty.mp hne
      let rel : Finset α → Finset α → Prop := (· ⊆ ·)
      let instDec : DecidableRel rel := fun _ _ ↦ Classical.dec _
      have hbelow : ∀ s ∈ 𝒜, #(@bipartiteBelow _ _ rel (∂ 𝒜) s _) = r := fun s hs ↦ by
        have hsub : @bipartiteBelow _ _ rel (∂ 𝒜) s _ = s.image (erase s) := by
          ext t; simp only [mem_bipartiteBelow, rel, mem_image]
          exact ⟨fun ⟨ht, hts⟩ ↦ covBy_iff_exists_erase.mp (covBy_iff_card_sdiff_eq_one.mpr
            ⟨hts, by rw [card_sdiff_of_subset hts, h𝒜 hs, h𝒜.shadow ht]; omega⟩),
            fun ⟨a, ha, h_eq⟩ ↦ h_eq ▸ ⟨erase_mem_shadow hs ha, erase_subset _ _⟩⟩
        rw [hsub, card_image_of_injOn s.erase_injOn, h𝒜 hs]
      have habove_sub : ∀ t ∈ ∂ 𝒜,
          @bipartiteAbove _ _ rel 𝒜 t _ ⊆ tᶜ.image (fun y ↦ insert y t) := by
        intro t ht u hu
        rw [mem_bipartiteAbove] at hu
        have ht_card : #t = r - 1 := h𝒜.shadow ht
        have hu_card : #u = r := h𝒜 hu.1
        obtain ⟨y, hy, rfl⟩ := exists_eq_insert_iff.mpr ⟨hu.2, by omega⟩
        exact mem_image_of_mem _ (mem_compl.mpr hy)
      have habove_le : ∀ t ∈ ∂ 𝒜,
          #(@bipartiteAbove _ _ rel 𝒜 t _) ≤ Fintype.card α - r + 1 := fun t ht ↦
        calc #(@bipartiteAbove _ _ rel 𝒜 t _)
            ≤ #(tᶜ.image fun y ↦ insert y t) := card_le_card (habove_sub t ht)
          _ = Fintype.card α - (r - 1) := by
              rw [card_image_of_injOn (insert_inj_on' t), card_compl, h𝒜.shadow ht]
          _ = Fintype.card α - r + 1 := by omega
      have hsum_eq : ∑ t ∈ ∂ 𝒜, #(@bipartiteAbove _ _ rel 𝒜 t _) =
          ∑ _t ∈ ∂ 𝒜, (Fintype.card α - r + 1) := by
        rw [sum_const, Nat.nsmul_eq_mul, ← heq,
          @sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _ _ rel (∂ 𝒜) 𝒜 instDec,
          sum_congr rfl hbelow, sum_const, Nat.nsmul_eq_mul]
      have habove_eq : ∀ t ∈ ∂ 𝒜,
          #(@bipartiteAbove _ _ rel 𝒜 t _) = Fintype.card α - r + 1 := fun t ht ↦ by
        by_contra hlt_ne
        exact (sum_lt_sum habove_le ⟨t, ht, lt_of_le_of_ne (habove_le t ht) hlt_ne⟩).ne hsum_eq
      have hsat : ∀ t ∈ ∂ 𝒜, ∀ y, y ∉ t → insert y t ∈ 𝒜 := fun t ht y hyt ↦ by
        have himg_card : #(tᶜ.image fun z ↦ insert z t) = Fintype.card α - r + 1 := by
          rw [card_image_of_injOn (insert_inj_on' t), card_compl, h𝒜.shadow ht]; omega
        have heq_set : @bipartiteAbove _ _ rel 𝒜 t _ = tᶜ.image (fun z ↦ insert z t) :=
          eq_of_subset_of_card_le (habove_sub t ht) (by rw [himg_card, habove_eq t ht])
        have hmem : insert y t ∈ @bipartiteAbove _ _ rel 𝒜 t _ :=
          heq_set.symm ▸ mem_image_of_mem _ (mem_compl.mpr hyt)
        exact ((@mem_bipartiteAbove _ _ rel 𝒜 t _ (insert y t)).mp hmem).1
      exact Subset.antisymm (subset_powersetCard_univ_iff.mpr h𝒜) fun b hb ↦
        mem_of_forall_insert_mem_shadow h𝒜 hsat #(b \ s₀) s₀ hs₀ b
          (mem_powersetCard_univ.mp hb) rfl
  · rintro (rfl | rfl)
    · simp
    · rw [shadow_powersetCard_univ hr₀ hr, card_powersetCard, card_powersetCard, card_univ]
      rcases r with _ | r'
      · omega
      · have hch := Nat.choose_succ_right_eq (Fintype.card α) r'
        have hsub : Fintype.card α - (r' + 1) + 1 = Fintype.card α - r' := by omega
        rwa [Nat.add_sub_cancel, hsub]

/-- Normalized-density equality rigidity in downward local LYM: over any strictly ordered semifield
$\mathbb{k}$, for $1 \le r \le |\alpha|$ and an $r$-uniform family $\mathcal{A}$ on $\alpha$,
$|\mathcal{A}| / \binom{|\alpha|}{r} = |\partial \mathcal{A}| / \binom{|\alpha|}{r - 1}$ holds if
and only if $\mathcal{A} = \emptyset$ or $\mathcal{A} = \binom{\alpha}{r}$. -/
theorem local_lubell_yamamoto_meshalkin_inequality_div_eq_iff {𝕜 : Type*}
    [Semifield 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    (hr₀ : 1 ≤ r) (hr : r ≤ Fintype.card α) (h𝒜 : (𝒜 : Set (Finset α)).Sized r) :
    (#𝒜 : 𝕜) / (Fintype.card α).choose r = #(∂ 𝒜) / (Fintype.card α).choose (r - 1) ↔
      𝒜 = ∅ ∨ 𝒜 = powersetCard r univ := by
  rw [← local_lubell_yamamoto_meshalkin_inequality_mul_eq_iff hr₀ hr h𝒜]
  have hpos₁ : (0 : 𝕜) < (Fintype.card α).choose r := Nat.cast_pos.mpr (Nat.choose_pos hr)
  have hpos₂ : (0 : 𝕜) < (Fintype.card α).choose (r - 1) :=
    Nat.cast_pos.mpr (Nat.choose_pos ((Nat.sub_le r 1).trans hr))
  rw [div_eq_div_iff hpos₁.ne' hpos₂.ne']
  norm_cast
  rcases r with _ | r'
  · omega
  · have hsub : Fintype.card α - (r' + 1) + 1 = Fintype.card α - r' := by omega
    have hch := Nat.choose_succ_right_eq (Fintype.card α) r'
    have hch_pos : 0 < (Fintype.card α).choose r' := Nat.choose_pos (by omega)
    rw [Nat.add_sub_cancel, hsub]
    refine ⟨fun h ↦ Nat.eq_of_mul_eq_mul_right hch_pos ?_,
      fun h ↦ Nat.eq_of_mul_eq_mul_right (Nat.succ_pos r') ?_⟩
    · calc #𝒜 * (r' + 1) * (Fintype.card α).choose r'
          = #𝒜 * (Fintype.card α).choose r' * (r' + 1) := by ring
        _ = #(∂ 𝒜) * ((Fintype.card α).choose (r' + 1) * (r' + 1)) := by rw [h, mul_assoc]
        _ = #(∂ 𝒜) * (Fintype.card α - r') * (Fintype.card α).choose r' := by rw [hch]; ring
    · calc #𝒜 * (Fintype.card α).choose r' * (r' + 1)
          = #𝒜 * (r' + 1) * (Fintype.card α).choose r' := by ring
        _ = #(∂ 𝒜) * ((Fintype.card α).choose r' * (Fintype.card α - r')) := by rw [h]; ring
        _ = #(∂ 𝒜) * (Fintype.card α).choose (r' + 1) * (r' + 1) := by rw [← hch, mul_assoc]

/-- Multiplicative equality rigidity in upward local LYM: for $r < |\alpha|$ and an $r$-uniform
family $\mathcal{A}$ on $\alpha$, $|\mathcal{A}| (|\alpha| - r) = |\partial^+ \mathcal{A}| (r + 1)$
holds if and only if $\mathcal{A} = \emptyset$ or $\mathcal{A} = \binom{\alpha}{r}$. -/
theorem local_lubell_yamamoto_meshalkin_upShadow_mul_eq_iff
    (hr : r < Fintype.card α) (h𝒜 : (𝒜 : Set (Finset α)).Sized r) :
    #𝒜 * (Fintype.card α - r) = #(∂⁺ 𝒜) * (r + 1) ↔ 𝒜 = ∅ ∨ 𝒜 = powersetCard r univ := by
  have hr₀' : 1 ≤ Fintype.card α - r := Nat.le_sub_of_add_le (by omega)
  have hr' : Fintype.card α - r ≤ Fintype.card α := Nat.sub_le _ _
  have hiff := local_lubell_yamamoto_meshalkin_inequality_mul_eq_iff hr₀' hr' h𝒜.compls
  rw [card_compls, shadow_compls, card_compls, Nat.sub_sub_self hr.le, compls_eq_empty] at hiff
  refine hiff.trans (or_congr_right ⟨fun h ↦ ?_, fun h ↦ h ▸ compls_powersetCard_univ hr.le⟩)
  rw [← compls_compls 𝒜, h, compls_powersetCard_univ hr', Nat.sub_sub_self hr.le]

/-- Normalized-density equality rigidity in upward local LYM: over any strictly ordered semifield
$\mathbb{k}$, for $r < |\alpha|$ and an $r$-uniform family $\mathcal{A}$ on $\alpha$,
$|\mathcal{A}| / \binom{|\alpha|}{r} = |\partial^+ \mathcal{A}| / \binom{|\alpha|}{r + 1}$ holds if
and only if $\mathcal{A} = \emptyset$ or $\mathcal{A} = \binom{\alpha}{r}$. -/
theorem local_lubell_yamamoto_meshalkin_upShadow_div_eq_iff {𝕜 : Type*}
    [Semifield 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    (hr : r < Fintype.card α) (h𝒜 : (𝒜 : Set (Finset α)).Sized r) :
    (#𝒜 : 𝕜) / (Fintype.card α).choose r = #(∂⁺ 𝒜) / (Fintype.card α).choose (r + 1) ↔
      𝒜 = ∅ ∨ 𝒜 = powersetCard r univ := by
  have hr₀' : 1 ≤ Fintype.card α - r := Nat.le_sub_of_add_le (by omega)
  have hr' : Fintype.card α - r ≤ Fintype.card α := Nat.sub_le _ _
  have hiff := local_lubell_yamamoto_meshalkin_inequality_div_eq_iff (𝕜 := 𝕜) hr₀' hr' h𝒜.compls
  have hch₁ : (Fintype.card α).choose (Fintype.card α - r) = (Fintype.card α).choose r :=
    Nat.choose_symm hr.le
  have hch₂ :
      (Fintype.card α).choose (Fintype.card α - r - 1) = (Fintype.card α).choose (r + 1) := by
    rw [Nat.sub_sub, ← Nat.choose_symm (Nat.succ_le_of_lt hr)]
  rw [card_compls, shadow_compls, card_compls, hch₁, hch₂, compls_eq_empty] at hiff
  refine hiff.trans (or_congr_right ⟨fun h ↦ ?_, fun h ↦ h ▸ compls_powersetCard_univ hr.le⟩)
  rw [← compls_compls 𝒜, h, compls_powersetCard_univ hr', Nat.sub_sub_self hr.le]

end LocalLYMEquality

section LYMEquality
private lemma falling_step_div_eq {𝕜 α : Type*}
    [Semifield 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [DecidableEq α] [Fintype α] {𝒜 : Finset (Finset α)}
    (h𝒜 : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset α))) :
    ∀ k ≤ Fintype.card α,
      (#(falling (Fintype.card α - k) 𝒜) : 𝕜) /
          (Fintype.card α).choose (Fintype.card α - k) =
        (∑ r ∈ range (k + 1),
          (#(𝒜 # (Fintype.card α - r)) : 𝕜) / (Fintype.card α).choose (Fintype.card α - r)) →
      ∀ j < k,
        (#(falling (Fintype.card α - j) 𝒜) : 𝕜) /
            (Fintype.card α).choose (Fintype.card α - j) =
          #(∂ (falling (Fintype.card α - j) 𝒜)) /
            (Fintype.card α).choose (Fintype.card α - j - 1)
  | 0, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | k + 1, hk, heq, j, hj => by
    have hk' : k ≤ Fintype.card α := Nat.le_of_succ_le hk
    have hstep₁ := le_card_falling_div_choose (𝕜 := 𝕜) hk' h𝒜
    have hstep₂ := local_lubell_yamamoto_meshalkin_inequality_div (𝕜 := 𝕜)
      (tsub_pos_iff_lt.2 (Nat.succ_le_iff.1 hk)).ne' (sized_falling _ 𝒜)
    have hcomb :
        (#(falling (Fintype.card α - (k + 1)) 𝒜) : 𝕜) /
            (Fintype.card α).choose (Fintype.card α - (k + 1)) =
          (#(∂ (falling (Fintype.card α - k) 𝒜)) : 𝕜) /
              (Fintype.card α).choose (Fintype.card α - k - 1) +
            (#(𝒜 # (Fintype.card α - (k + 1))) : 𝕜) /
              (Fintype.card α).choose (Fintype.card α - (k + 1)) := by
      have hsub₁ : Fintype.card α - (k + 1) + 1 = Fintype.card α - k := by omega
      have hsub₂ : Fintype.card α - k - 1 = Fintype.card α - (k + 1) := by omega
      rw [← slice_union_shadow_falling_succ, hsub₁, hsub₂,
        card_union_of_disjoint (IsAntichain.disjoint_slice_shadow_falling h𝒜),
        Nat.cast_add, add_div, add_comm]
    rw [sum_range_succ] at heq
    have hsum_eq := add_right_cancel (hcomb.symm.trans heq)
    have heq₁ := le_antisymm (hstep₂.trans_eq hsum_eq) hstep₁
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · exact falling_step_div_eq h𝒜 k hk' heq₁ j hlt
    · exact heq₁.trans hsum_eq.symm

/-- Equality characterization in the slice-density LYM inequality: for an antichain $\mathcal{A}$
of subsets of a finite type $\alpha$ and any strictly ordered semifield $\mathbb{k}$,
$\sum_{r = 0}^{|\alpha|} |\mathcal{A}^{(r)}| / \binom{|\alpha|}{r} = 1$ holds if and only if
$\mathcal{A} = \binom{\alpha}{r}$ for some $r \le |\alpha|$. -/
theorem sum_card_slice_div_choose_eq_one_iff {𝕜 α : Type*}
    [Semifield 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [Fintype α]
    {𝒜 : Finset (Finset α)} (h𝒜 : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset α))) :
    (∑ r ∈ range (Fintype.card α + 1), (#(𝒜 # r) : 𝕜) / (Fintype.card α).choose r) = 1 ↔
      ∃ r ≤ Fintype.card α, 𝒜 = powersetCard r univ := by
  classical
  constructor
  · intro hsum
    have hflip : (∑ r ∈ range (Fintype.card α + 1), (#(𝒜 # (Fintype.card α - r)) : 𝕜) /
        (Fintype.card α).choose (Fintype.card α - r)) = 1 := by
      rw [sum_flip (f := fun r ↦ (#(𝒜 # r) : 𝕜) / (Fintype.card α).choose r), hsum]
    have hfall_le : (#(falling 0 𝒜) : 𝕜) ≤ 1 := by
      exact_mod_cast (sized_falling 0 𝒜).card_le.trans_eq (Nat.choose_zero_right _)
    have hfall_ge : (1 : 𝕜) ≤ (#(falling (Fintype.card α - Fintype.card α) 𝒜) : 𝕜) /
        (Fintype.card α).choose (Fintype.card α - Fintype.card α) :=
      hflip ▸ le_card_falling_div_choose le_rfl h𝒜
    have hfall_zero : (#(falling 0 𝒜) : 𝕜) = 1 := le_antisymm hfall_le (by simpa using hfall_ge)
    have htop_eq : (#(falling (Fintype.card α - Fintype.card α) 𝒜) : 𝕜) /
        (Fintype.card α).choose (Fintype.card α - Fintype.card α) =
        ∑ r ∈ range (Fintype.card α + 1), (#(𝒜 # (Fintype.card α - r)) : 𝕜) /
          (Fintype.card α).choose (Fintype.card α - r) := by rw [hflip]; simpa using hfall_zero
    have hlocal := falling_step_div_eq (𝕜 := 𝕜) h𝒜 (Fintype.card α) le_rfl htop_eq
    have h𝒜_ne : 𝒜.Nonempty := by
      have hcard_one : #(falling 0 𝒜) = 1 := by exact_mod_cast hfall_zero
      obtain ⟨s, hs⟩ := card_pos.mp (hcard_one ▸ Nat.one_pos)
      obtain ⟨⟨t, ht, _⟩, _⟩ := mem_falling.mp hs
      exact ⟨t, ht⟩
    let sizes : Finset ℕ := 𝒜.image card
    have hsizes_ne : sizes.Nonempty := h𝒜_ne.image card
    obtain ⟨s_max, hs_max, hs_max_card⟩ := mem_image.mp (max'_mem sizes hsizes_ne)
    set r := sizes.max' hsizes_ne
    have hr_le : r ≤ Fintype.card α := hs_max_card ▸ s_max.card_le_univ
    refine ⟨r, hr_le, ?_⟩
    rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
    · rw [hr0]
      refine Subset.antisymm (fun s hs ↦ ?_) (fun s hs ↦ ?_)
      · have hle0 : #s ≤ r := le_max' sizes #s (mem_image_of_mem card hs)
        exact mem_powersetCard_univ.mpr (by omega)
      · rw [mem_powersetCard_univ, card_eq_zero] at hs
        exact hs ▸ card_eq_zero.mp (hs_max_card.trans hr0) ▸ hs_max
    · have hfall_succ_empty : falling (r + 1) 𝒜 = ∅ := by
        rw [eq_empty_iff_forall_notMem]; intro u hu
        obtain ⟨⟨t, ht, hut⟩, hu_card⟩ := mem_falling.mp hu
        have ht_le : #t ≤ r := le_max' sizes #t (mem_image_of_mem card ht)
        have hut_le : #u ≤ #t := card_le_card hut
        omega
      have hdiv_r := hlocal (Fintype.card α - r) (by omega)
      rw [Nat.sub_sub_self hr_le] at hdiv_r
      have hfall_r_or := (local_lubell_yamamoto_meshalkin_inequality_div_eq_iff hr_pos hr_le
        (sized_falling r 𝒜)).mp hdiv_r
      have hfall_r_ne : falling r 𝒜 ≠ ∅ :=
        ne_empty_iff_nonempty.mpr
          ⟨s_max, mem_falling.mpr ⟨⟨s_max, hs_max, Subset.rfl⟩, hs_max_card⟩⟩
      have hslice_r : 𝒜 # r = powersetCard r univ := by
        have hun := slice_union_shadow_falling_succ r 𝒜
        rwa [hfall_succ_empty, shadow_empty, union_empty,
          hfall_r_or.resolve_left hfall_r_ne] at hun
      have hpow_sub : powersetCard r univ ⊆ 𝒜 := hslice_r ▸ slice_subset
      refine Subset.antisymm (fun b hb ↦ ?_) hpow_sub
      rcases eq_or_lt_of_le (le_max' sizes #b (mem_image_of_mem card hb)) with hb_eq | hb_lt
      · exact mem_powersetCard_univ.mpr hb_eq
      · obtain ⟨c, hbc, _, hc_card⟩ :=
          exists_subsuperset_card_eq (subset_univ b) hb_lt.le (card_univ (α := α) ▸ hr_le)
        exact False.elim (h𝒜 hb (hpow_sub (mem_powersetCard_univ.mpr hc_card))
          (fun h ↦ hb_lt.ne (h ▸ hc_card)) hbc)
  · rintro ⟨r, hr, rfl⟩
    have hterm : ∀ m ∈ range (Fintype.card α + 1),
        (#((powersetCard r (univ : Finset α)).slice m) : 𝕜) / (Fintype.card α).choose m =
          if m = r then 1 else 0 := fun m _ ↦ by
      split_ifs with hmr
      · subst hmr
        have hsl : (powersetCard m (univ : Finset α)).slice m = powersetCard m univ := by
          ext u; simp [mem_slice]
        have hpos : (0 : 𝕜) < (Fintype.card α).choose m := Nat.cast_pos.mpr (Nat.choose_pos hr)
        rw [hsl, card_powersetCard, card_univ, div_self hpos.ne']
      · have hsl : (powersetCard r (univ : Finset α)).slice m = ∅ := by
          ext u; simp only [mem_slice, mem_powersetCard_univ, notMem_empty, iff_false, not_and]
          exact fun hur hum ↦ hmr (hum.symm.trans hur)
        simp [hsl]
    rw [sum_congr rfl hterm, sum_ite_eq']
    simp [Nat.lt_succ_of_le hr]

/-- Equality characterization in the reciprocal-binomial LYM inequality: for an antichain
$\mathcal{A}$ of subsets of a finite type $\alpha$ and any strictly ordered semifield $\mathbb{k}$,
$\sum_{A \in \mathcal{A}} \binom{|\alpha|}{|A|}^{-1} = 1$ holds if and only if
$\mathcal{A} = \binom{\alpha}{r}$ for some $r \le |\alpha|$. -/
theorem sum_inv_choose_eq_one_iff {𝕜 α : Type*}
    [Semifield 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [Fintype α]
    {𝒜 : Finset (Finset α)} (h𝒜 : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset α))) :
    (∑ s ∈ 𝒜, ((Fintype.card α).choose #s : 𝕜)⁻¹) = 1 ↔
      ∃ r ≤ Fintype.card α, 𝒜 = powersetCard r univ := by
  have hconv : (∑ s ∈ 𝒜, ((Fintype.card α).choose #s : 𝕜)⁻¹) =
      ∑ r ∈ range (Fintype.card α + 1), (#(𝒜 # r) : 𝕜) / (Fintype.card α).choose r := by
    calc ∑ s ∈ 𝒜, ((Fintype.card α).choose #s : 𝕜)⁻¹
        = ∑ r ∈ range (Fintype.card α + 1),
            ∑ s ∈ 𝒜 with #s = r, ((Fintype.card α).choose r : 𝕜)⁻¹ := by
          rw [sum_fiberwise_of_maps_to']; simp [card_le_univ]
      _ = ∑ r ∈ range (Fintype.card α + 1), (#(𝒜 # r) : 𝕜) / (Fintype.card α).choose r := by
          simp [slice, div_eq_mul_inv]
  rw [hconv, sum_card_slice_div_choose_eq_one_iff h𝒜]

end LYMEquality

end Finset

namespace IsAntichain

section SpernerEquality

variable {α : Type*} [Fintype α] {𝒜 : Finset (Finset α)}
private lemma choose_lt_choose_of_lt_half {n a b : ℕ} (hab : a < b) (hb : b ≤ n / 2) :
    n.choose a < n.choose b := by
  induction hab with
  | refl =>
    have hlt_mul : n.choose a * (a + 1) < n.choose (a + 1) * (a + 1) := by
      rw [Nat.choose_succ_right_eq n a]
      exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.choose_pos (by omega))
    exact Nat.lt_of_mul_lt_mul_right hlt_mul
  | @step m _ ih =>
    have hlt_mul : n.choose m * (m + 1) < n.choose (m + 1) * (m + 1) := by
      rw [Nat.choose_succ_right_eq n m]
      exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.choose_pos (by omega))
    exact (ih (le_trans (Nat.le_succ m) hb)).trans (Nat.lt_of_mul_lt_mul_right hlt_mul)

private lemma choose_eq_middle_iff {n r : ℕ} (hr : r ≤ n) :
    n.choose r = n.choose (n / 2) ↔ r = n / 2 ∨ r = (n + 1) / 2 := by
  have hsub : n - n / 2 = (n + 1) / 2 := by omega
  refine ⟨fun heq ↦ ?_, ?_⟩
  · rcases lt_trichotomy r (n / 2) with hlt | rfl | hgt
    · exact absurd heq (choose_lt_choose_of_lt_half hlt le_rfl).ne
    · exact Or.inl rfl
    · have hsymm : n.choose (n - r) = n.choose (n / 2) := by rw [Nat.choose_symm hr, heq]
      rcases lt_or_eq_of_le (show n - r ≤ n / 2 by omega) with hlt' | heq'
      · exact absurd hsymm (choose_lt_choose_of_lt_half hlt' le_rfl).ne
      · exact Or.inr (by omega)
  · rintro (rfl | rfl)
    · rfl
    · rw [← hsub, Nat.choose_symm (Nat.div_le_self n 2)]

/-- Equality characterization in Sperner's theorem: an antichain $\mathcal{A}$ of subsets of a
finite type $\alpha$ of cardinality $n = |\alpha|$ has size $\binom{n}{\lfloor n / 2 \rfloor}$ if
and only if $\mathcal{A} = \binom{\alpha}{\lfloor n / 2 \rfloor}$ or
$\mathcal{A} = \binom{\alpha}{\lfloor (n + 1) / 2 \rfloor}$. -/
theorem sperner_eq_iff (h𝒜 : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset α))) :
    #𝒜 = (Fintype.card α).choose (Fintype.card α / 2) ↔
      𝒜 = powersetCard (Fintype.card α / 2) univ ∨
        𝒜 = powersetCard ((Fintype.card α + 1) / 2) univ := by
  let n := Fintype.card α
  constructor
  · intro hcard
    have hmid_pos : (0 : ℚ) < n.choose (n / 2) :=
      Nat.cast_pos.mpr (Nat.choose_pos (Nat.div_le_self n 2))
    have hle₁ : (1 : ℚ) ≤ ∑ s ∈ 𝒜, (n.choose #s : ℚ)⁻¹ := by
      calc (1 : ℚ)
          = (#𝒜 : ℚ) * (n.choose (n / 2) : ℚ)⁻¹ := by rw [hcard, mul_inv_cancel₀ hmid_pos.ne']
        _ = ∑ _s ∈ 𝒜, (n.choose (n / 2) : ℚ)⁻¹ := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ s ∈ 𝒜, (n.choose #s : ℚ)⁻¹ := sum_le_sum fun s _ ↦
            inv_anti₀ (Nat.cast_pos.mpr (Nat.choose_pos s.card_le_univ))
              (Nat.cast_le.mpr (Nat.choose_le_middle #s n))
    have hlym_eq : (∑ s ∈ 𝒜, (n.choose #s : ℚ)⁻¹) = 1 :=
      le_antisymm (Finset.lubell_yamamoto_meshalkin_inequality_sum_inv_choose h𝒜) hle₁
    obtain ⟨r, hr, rfl⟩ := (Finset.sum_inv_choose_eq_one_iff h𝒜).mp hlym_eq
    rw [card_powersetCard, card_univ] at hcard
    exact (choose_eq_middle_iff hr).mp hcard |>.imp (fun h ↦ by rw [h]) (fun h ↦ by rw [h])
  · rintro (rfl | rfl)
    · rw [card_powersetCard, card_univ]
    · rw [card_powersetCard, card_univ]
      exact (choose_eq_middle_iff (by omega)).mpr (Or.inr rfl)

/-- Even-cardinality Sperner equality characterization: when $|\alpha|$ is even, an antichain
$\mathcal{A}$ on $\alpha$ has size $\binom{|\alpha|}{|\alpha| / 2}$ if and only if
$\mathcal{A} = \binom{\alpha}{|\alpha| / 2}$. -/
theorem sperner_eq_iff_of_even (h𝒜 : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset α)))
    (heven : Even (Fintype.card α)) :
    #𝒜 = (Fintype.card α).choose (Fintype.card α / 2) ↔
      𝒜 = powersetCard (Fintype.card α / 2) univ := by
  obtain ⟨m, hm⟩ := heven
  have hdiv : (Fintype.card α + 1) / 2 = Fintype.card α / 2 := by omega
  rw [h𝒜.sperner_eq_iff, hdiv, or_self]

/-- Odd-cardinality Sperner equality characterization: when $|\alpha|$ is odd, an antichain
$\mathcal{A}$ on $\alpha$ has size $\binom{|\alpha|}{\lfloor |\alpha| / 2 \rfloor}$ if and only if
$\mathcal{A} = \binom{\alpha}{\lfloor |\alpha| / 2 \rfloor}$ or
$\mathcal{A} = \binom{\alpha}{\lfloor |\alpha| / 2 \rfloor + 1}$. -/
theorem sperner_eq_iff_of_odd (h𝒜 : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset α)))
    (hodd : Odd (Fintype.card α)) :
    #𝒜 = (Fintype.card α).choose (Fintype.card α / 2) ↔
      𝒜 = powersetCard (Fintype.card α / 2) univ ∨
        𝒜 = powersetCard (Fintype.card α / 2 + 1) univ := by
  obtain ⟨m, hm⟩ := hodd
  have hdiv : (Fintype.card α + 1) / 2 = Fintype.card α / 2 + 1 := by omega
  rw [h𝒜.sperner_eq_iff, hdiv]

end SpernerEquality

end IsAntichain

namespace Set

section ChainFree

variable {P : Type*}

section Preorder

variable [Preorder P]

/-- A subset $s$ of a preorder $P$ is $k$-chain-free if there exists no strictly monotone map
$f : \mathrm{Fin}(k + 1) \to P$ with image contained in $s$ (that is, $s$ contains no strict chain
$x_0 < x_1 < \dots < x_k$ of $k + 1$ elements). -/
def IsChainFree (k : ℕ) (s : Set P) : Prop :=
  ¬ ∃ f : Fin (k + 1) → P, StrictMono f ∧ ∀ i, f i ∈ s

/-- Definitional unfolding of `Set.IsChainFree`. -/
theorem isChainFree_def (k : ℕ) (s : Set P) :
    s.IsChainFree k = ¬ ∃ f : Fin (k + 1) → P, StrictMono f ∧ ∀ i, f i ∈ s :=
  rfl

/-- Universal characterization of `Set.IsChainFree` over strict chains of length `k + 1`. -/
@[simp, grind =]
theorem isChainFree_iff {k : ℕ} {s : Set P} :
    s.IsChainFree k ↔ ∀ f : Fin (k + 1) → P, StrictMono f → ∃ i, f i ∉ s := by
  simp [IsChainFree]

/-- A subset of a preorder is $0$-chain-free if and only if it is empty. -/
theorem isChainFree_zero_iff {s : Set P} : s.IsChainFree 0 ↔ s = ∅ := by
  rw [IsChainFree, eq_empty_iff_forall_notMem]
  exact ⟨fun h x hx ↦ h ⟨fun _ ↦ x, fun _ _ hij ↦ absurd hij (by omega), fun _ ↦ hx⟩,
    fun h ⟨f, _, hf⟩ ↦ h (f 0) (hf 0)⟩

/-- Monotonicity of `Set.IsChainFree` in the chain-length bound $k$: if $k \le m$ and $s$ is
$k$-chain-free, then $s$ is $m$-chain-free. -/
theorem IsChainFree.mono_left {k m : ℕ} {s : Set P} (hkm : k ≤ m) (hs : s.IsChainFree k) :
    s.IsChainFree m := by
  rw [IsChainFree] at hs ⊢
  rintro ⟨f, hmono, hf⟩
  let emb : Fin (k + 1) → Fin (m + 1) := Fin.castLE (Nat.succ_le_succ hkm)
  exact hs ⟨f ∘ emb, hmono.comp (fun _ _ h ↦ h), fun i ↦ hf (emb i)⟩

/-- Contravariance of `Set.IsChainFree` under subset inclusion: if $s \subseteq t$ and $t$ is
$k$-chain-free, then $s$ is $k$-chain-free. -/
theorem IsChainFree.mono {k : ℕ} {s t : Set P} (hst : s ⊆ t) (ht : t.IsChainFree k) :
    s.IsChainFree k := by
  rw [IsChainFree] at ht ⊢
  rintro ⟨f, hmono, hf⟩
  exact ht ⟨f, hmono, fun i ↦ hst (hf i)⟩

end Preorder

section PartialOrder

variable [PartialOrder P]

/-- In a partial order, a subset is $1$-chain-free if and only if it is an antichain under $\le$. -/
theorem isChainFree_one_iff_isAntichain {s : Set P} :
    s.IsChainFree 1 ↔ IsAntichain (· ≤ ·) s := by
  rw [IsChainFree]
  refine ⟨fun h x hx y hy hne hle ↦ ?_, fun h ⟨f, hmono, hf⟩ ↦
    h.not_lt (hf 0) (hf 1) (hmono (by decide))⟩
  have hlt : x < y := lt_of_le_of_ne hle hne
  refine h ⟨fun i ↦ if i.val = 0 then x else y, fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · have hi : i.val = 0 := by omega
    have hj : j.val = 1 := by omega
    simp [hi, hj, hlt]
  · dsimp only; split_ifs <;> assumption

end PartialOrder

section Witnesses

/-- Nontrivial positive and negative witnesses on $\mathbb{Z}$: $\{0, 1\} \subseteq \mathbb{Z}$ is
$2$-chain-free while $\{0, 1, 2\} \subseteq \mathbb{Z}$ is not $2$-chain-free. -/
theorem exists_isChainFree_and_not_isChainFree_int :
    (∃ s : Set ℤ, s.Nonempty ∧ s.IsChainFree 2) ∧ ∃ t : Set ℤ, ¬ t.IsChainFree 2 := by
  refine ⟨⟨({0, 1} : Set ℤ), ⟨0, by simp⟩, ?_⟩, ⟨({0, 1, 2} : Set ℤ), ?_⟩⟩
  · rw [IsChainFree]; rintro ⟨f, hmono, hf⟩
    have h01 : f 0 < f 1 := hmono (by decide)
    have h12 : f 1 < f 2 := hmono (by decide)
    have hf0 : f 0 = 0 ∨ f 0 = 1 := by simpa using hf 0
    have hf1 : f 1 = 0 ∨ f 1 = 1 := by simpa using hf 1
    have hf2 : f 2 = 0 ∨ f 2 = 1 := by simpa using hf 2
    omega
  · rw [IsChainFree, not_not]
    refine ⟨fun i ↦ (i.val : ℤ), fun _ _ hij ↦ Int.ofNat_lt.mpr hij, fun i ↦ ?_⟩
    rcases i with ⟨_ | _ | _ | _, hi⟩ <;> simp; omega

/-- Nontrivial positive and negative witnesses on the Boolean lattice `Finset (Fin 3)`: the two
middle layers of sizes $1$ and $2$ form a nonempty $2$-chain-free family, whereas the full Boolean
lattice is not $2$-chain-free. -/
theorem exists_isChainFree_and_not_isChainFree_finset_fin_three :
    (∃ s : Set (Finset (Fin 3)), s.Nonempty ∧ s.IsChainFree 2) ∧
      ∃ t : Set (Finset (Fin 3)), ¬ t.IsChainFree 2 := by
  refine ⟨⟨{A : Finset (Fin 3) | #A = 1 ∨ #A = 2}, ⟨{0}, by simp⟩, ?_⟩, ⟨Set.univ, ?_⟩⟩
  · rw [IsChainFree]; rintro ⟨f, hmono, hf⟩
    have h01 : #(f 0) < #(f 1) := Finset.card_lt_card (hmono (show (0 : Fin 3) < 1 by decide))
    have h12 : #(f 1) < #(f 2) := Finset.card_lt_card (hmono (show (1 : Fin 3) < 2 by decide))
    have hc0 : #(f 0) = 1 ∨ #(f 0) = 2 := hf 0
    have hc1 : #(f 1) = 1 ∨ #(f 1) = 2 := hf 1
    have hc2 : #(f 2) = 1 ∨ #(f 2) = 2 := hf 2
    omega
  · rw [IsChainFree, not_not]
    refine ⟨fun i ↦ Finset.filter (fun x : Fin 3 ↦ x.val < i.val) Finset.univ,
      fun i j hij ↦ ?_, fun _ ↦ trivial⟩
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨⟨i.val, i.isLt⟩, by simp [hij], by simp⟩
    · intro x hx
      simp only [mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hx.trans hij

end Witnesses

end ChainFree

end Set

namespace Finset

section MiddleLayersAndMirsky

/-- Middle layer index interval $M(n, k) := [\lfloor ((n + 1) \dotminus k) / 2 \rfloor,\;
\lfloor ((n + 1) \dotminus k) / 2 \rfloor + \min(k, n + 1))$ in $\{0, \dots, n\}$. -/
def middleLayerIndices (n k : ℕ) : Finset ℕ :=
  Ico ((n + 1 - k) / 2) ((n + 1 - k) / 2 + min k (n + 1))

/-- Definitional unfolding of `Finset.middleLayerIndices`. -/
theorem middleLayerIndices_def (n k : ℕ) :
    middleLayerIndices n k = Ico ((n + 1 - k) / 2) ((n + 1 - k) / 2 + min k (n + 1)) :=
  rfl

/-- Membership characterization for `Finset.middleLayerIndices`. -/
@[simp, grind =]
theorem mem_middleLayerIndices {n k r : ℕ} :
    r ∈ middleLayerIndices n k ↔
      (n + 1 - k) / 2 ≤ r ∧ r < (n + 1 - k) / 2 + min k (n + 1) := by
  rw [middleLayerIndices, mem_Ico]

/-- The number of middle layer indices $M(n, k)$ equals $\min(k, n + 1)$. -/
@[simp]
theorem card_middleLayerIndices (n k : ℕ) : #(middleLayerIndices n k) = min k (n + 1) := by
  simp [middleLayerIndices]

/-- The middle $k$-layer family $\mathcal{M}_k(X) := \bigcup_{r \in M(|X|, k)} \binom{X}{r}$ of
subsets of a finite set $X$. -/
def middleLayers {α : Type*} [DecidableEq α] (k : ℕ) (X : Finset α) : Finset (Finset α) :=
  (middleLayerIndices #X k).biUnion fun r ↦ powersetCard r X

/-- Definitional unfolding of `Finset.middleLayers`. -/
theorem middleLayers_def {α : Type*} [DecidableEq α] (k : ℕ) (X : Finset α) :
    middleLayers k X = (middleLayerIndices #X k).biUnion fun r ↦ powersetCard r X :=
  rfl

/-- Membership characterization for `Finset.middleLayers`. -/
@[simp, grind =]
theorem mem_middleLayers {α : Type*} [DecidableEq α] {k : ℕ} {X A : Finset α} :
    A ∈ middleLayers k X ↔ A ⊆ X ∧ #A ∈ middleLayerIndices #X k := by
  rw [middleLayers, mem_biUnion]
  exact ⟨fun ⟨_, hr, hA⟩ ↦ ⟨(mem_powersetCard.mp hA).1, (mem_powersetCard.mp hA).2 ▸ hr⟩,
    fun ⟨hAX, hcard⟩ ↦ ⟨#A, hcard, mem_powersetCard.mpr ⟨hAX, rfl⟩⟩⟩

/-- Exact cardinality of the middle $k$-layer family $\mathcal{M}_k(X)$ on any finite set $X$. -/
@[simp]
theorem card_middleLayers {α : Type*} [DecidableEq α] (k : ℕ) (X : Finset α) :
    #(middleLayers k X) = ∑ r ∈ middleLayerIndices #X k, (#X).choose r := by
  rw [middleLayers, card_biUnion (X.pairwise_disjoint_powersetCard.set_pairwise _)]
  exact sum_congr rfl fun r _ ↦ card_powersetCard r X

/-- Mirsky's minimal-element peeling characterization of $k$-chain-free finite posets: for any
partial order $P$, $k \in \mathbb{N}$, and finite subset $S \subseteq P$, $S$ is $k$-chain-free if
and only if $S$ is the union of $k$ pairwise disjoint finite antichains $A_0, \dots, A_{k - 1}$. -/
theorem isChainFree_coe_iff_exists_antichain_partition {P : Type*}
    [PartialOrder P] [DecidableEq P] {k : ℕ} {S : Finset P} :
    (S : Set P).IsChainFree k ↔
      ∃ A : Fin k → Finset P,
        Pairwise (Function.onFun Disjoint A) ∧
        (∀ i, IsAntichain (· ≤ ·) (A i : Set P)) ∧
        univ.biUnion A = S := by
  constructor
  · induction k generalizing S with
    | zero =>
      intro hS
      have hempty : S = ∅ := coe_eq_empty.mp (Set.isChainFree_zero_iff.mp hS)
      subst hempty
      exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, by simp⟩
    | succ k ih =>
      intro hS; classical
      let M : Finset P := {x ∈ S | Minimal (· ∈ S) x}
      have hM_sub : M ⊆ S := filter_subset _ _
      have hM_anti : IsAntichain (· ≤ ·) (M : Set P) := fun x hx y hy hne hle ↦ by
        rw [mem_coe, mem_filter] at hx hy; exact hne (hy.2.eq_of_le hx.1 hle)
      let S' : Finset P := S \ M
      have hS'_cf : (S' : Set P).IsChainFree k := by
        rw [Set.IsChainFree]; rintro ⟨f, hmono, hf⟩
        have hf0 := mem_sdiff.mp (mem_coe.mp (hf 0))
        have hnot_min : ¬ Minimal (· ∈ S) (f 0) := fun hm ↦ hf0.2 (mem_filter.mpr ⟨hf0.1, hm⟩)
        obtain ⟨m, hm_min⟩ := ({y ∈ S | y ≤ f 0}).exists_minimal
          ⟨f 0, mem_filter.mpr ⟨hf0.1, le_rfl⟩⟩
        have hm_low := mem_filter.mp hm_min.prop
        have hm_min_S : Minimal (· ∈ S) m :=
          ⟨hm_low.1, fun z hz hzm ↦ hm_min.2 (mem_filter.mpr ⟨hz, hzm.trans hm_low.2⟩) hzm⟩
        have hm_lt : m < f 0 := lt_of_le_of_ne hm_low.2 fun heq ↦ hnot_min (heq ▸ hm_min_S)
        rw [Set.IsChainFree] at hS
        refine hS ⟨Fin.cons m f, fun i j hij ↦ ?_, fun i ↦ ?_⟩
        · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
          · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
            · exact absurd hij (lt_irrefl _)
            · simp only [Fin.cons_zero, Fin.cons_succ]
              exact hm_lt.trans_le (hmono.monotone (Nat.zero_le _))
          · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
            · exact absurd hij (Nat.not_lt_zero _)
            · simp only [Fin.cons_succ]; exact hmono (Fin.succ_lt_succ_iff.mp hij)
        · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
          · simpa using hm_low.1
          · simp only [Fin.cons_succ]; exact sdiff_subset (hf i')
      obtain ⟨A', hdisj', hanti', hunion'⟩ := ih hS'_cf
      refine ⟨Fin.cons M A', fun i j hij ↦ ?_, fun i ↦ Fin.cases hM_anti hanti' i, ?_⟩
      · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
        · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
          · exact absurd rfl hij
          · simp only [Function.onFun, Fin.cons_zero, Fin.cons_succ]
            exact disjoint_of_subset_right
              (hunion' ▸ subset_biUnion_of_mem A' (mem_univ j')) disjoint_sdiff_self_right
        · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
          · simp only [Function.onFun, Fin.cons_succ, Fin.cons_zero]
            exact (disjoint_of_subset_right
              (hunion' ▸ subset_biUnion_of_mem A' (mem_univ i')) disjoint_sdiff_self_right).symm
          · simp only [Function.onFun, Fin.cons_succ]
            exact hdisj' fun heq ↦ hij (congrArg Fin.succ heq)
      · ext x
        simp only [mem_biUnion, mem_univ, true_and, Fin.exists_fin_succ, Fin.cons_zero,
          Fin.cons_succ]
        have hx' : (∃ i, x ∈ A' i) ↔ x ∈ S' := by simpa using congrArg (x ∈ ·) hunion'
        rw [hx', mem_sdiff]
        exact ⟨fun h ↦ h.elim (fun hxM ↦ hM_sub hxM) And.left,
          fun hxS ↦ (em (x ∈ M)).imp_right (⟨hxS, ·⟩)⟩
  · rintro ⟨A, _, hanti, rfl⟩
    rw [Set.IsChainFree]; rintro ⟨f, hmono, hf⟩
    have hex : ∀ j : Fin (k + 1), ∃ i : Fin k, f j ∈ A i := fun j ↦ by simpa using hf j
    choose g hg using hex
    obtain ⟨j₁, j₂, hj_ne, hgj⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simp)
    rcases lt_trichotomy j₁ j₂ with hlt | heq | hgt
    · exact (hanti (g j₁)).not_lt (hg j₁) (hgj ▸ hg j₂) (hmono hlt)
    · exact hj_ne heq
    · exact (hanti (g j₂)).not_lt (hg j₂) (hgj.symm ▸ hg j₁) (hmono hgt)

end MiddleLayersAndMirsky

section ErdosKSperner
private lemma choose_mono_half {n a b : ℕ} (hab : a ≤ b) (hb : b ≤ n / 2) :
    n.choose a ≤ n.choose b := by
  induction hab with
  | refl => exact le_rfl
  | step _ ih =>
    exact (ih (le_trans (Nat.le_succ _) hb)).trans
      (Nat.choose_le_succ_of_lt_half_left (Nat.lt_of_succ_le hb))

private lemma choose_le_of_mem_middleLayerIndices {n k r : ℕ}
    (hk : k ≤ n + 1) (hr : r ∈ middleLayerIndices n k) :
    n.choose ((n + 1 - k) / 2) ≤ n.choose r := by
  rw [mem_middleLayerIndices, min_eq_left hk] at hr
  have hr_le_n : r ≤ n := by omega
  rcases le_or_gt r (n / 2) with hr_half | hr_half
  · exact choose_mono_half hr.1 hr_half
  · rw [← Nat.choose_symm hr_le_n]
    exact choose_mono_half (by omega) (by omega)

private lemma choose_le_of_notMem_middleLayerIndices {n k s : ℕ}
    (hk₀ : 1 ≤ k) (hk : k ≤ n + 1) (hs_le : s ≤ n) (hs_not : s ∉ middleLayerIndices n k) :
    n.choose s ≤ n.choose ((n + 1 - k) / 2) := by
  rw [mem_middleLayerIndices, min_eq_left hk] at hs_not
  have ha_half : (n + 1 - k) / 2 ≤ n / 2 := by omega
  rcases lt_or_ge s ((n + 1 - k) / 2) with hsa | hsa
  · exact choose_mono_half hsa.le ha_half
  · rw [← Nat.choose_symm hs_le]
    exact choose_mono_half (by omega) ha_half

/-- Multi-layer LYM inequality (reciprocal-binomial form): for any $k$-chain-free family
$\mathcal{A}$ of subsets of a finite type $\alpha$ and any strictly ordered semifield $\mathbb{k}$,
$\sum_{A \in \mathcal{A}} \binom{|\alpha|}{|A|}^{-1} \le k$. -/
theorem sum_inv_choose_le_of_isChainFree {𝕜 α : Type*}
    [Semifield 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [Fintype α]
    {k : ℕ} {𝒜 : Finset (Finset α)} (h𝒜 : (𝒜 : Set (Finset α)).IsChainFree k) :
    ∑ s ∈ 𝒜, ((Fintype.card α).choose #s : 𝕜)⁻¹ ≤ k := by
  classical
  obtain ⟨A, hdisj, hanti, rfl⟩ :=
    isChainFree_coe_iff_exists_antichain_partition.mp h𝒜
  rw [sum_biUnion (hdisj.set_pairwise _)]
  calc ∑ i : Fin k, ∑ s ∈ A i, ((Fintype.card α).choose #s : 𝕜)⁻¹
      ≤ ∑ _i : Fin k, (1 : 𝕜) := sum_le_sum fun i _ ↦
        lubell_yamamoto_meshalkin_inequality_sum_inv_choose (hanti i)
    _ = k := by simp

/-- Multi-layer LYM inequality (slice-density form): for any $k$-chain-free family $\mathcal{A}$ of
subsets of a finite type $\alpha$ and any strictly ordered semifield $\mathbb{k}$,
$\sum_{r = 0}^{|\alpha|} |\mathcal{A}^{(r)}| / \binom{|\alpha|}{r} \le k$. -/
theorem sum_card_slice_div_choose_le_of_isChainFree {𝕜 α : Type*}
    [Semifield 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [Fintype α]
    {k : ℕ} {𝒜 : Finset (Finset α)} (h𝒜 : (𝒜 : Set (Finset α)).IsChainFree k) :
    ∑ r ∈ range (Fintype.card α + 1), (#(𝒜 # r) : 𝕜) / (Fintype.card α).choose r ≤ k := by
  calc ∑ r ∈ range (Fintype.card α + 1), (#(𝒜 # r) : 𝕜) / (Fintype.card α).choose r
      = ∑ r ∈ range (Fintype.card α + 1),
          ∑ s ∈ 𝒜 with #s = r, ((Fintype.card α).choose r : 𝕜)⁻¹ := by
        simp [slice, div_eq_mul_inv]
    _ = ∑ s ∈ 𝒜, ((Fintype.card α).choose #s : 𝕜)⁻¹ := by
        symm; rw [sum_fiberwise_of_maps_to']; simp [card_le_univ]
    _ ≤ k := sum_inv_choose_le_of_isChainFree h𝒜

/-- Erdős's $k$-Sperner theorem: every $k$-chain-free family $\mathcal{A}$ of subsets of a finite
type $\alpha$ of cardinality $n = |\alpha|$ has size at most the sum of the $\min(k, n + 1)$
largest middle binomial coefficients $\sum_{r \in M(n, k)} \binom{n}{r}$. -/
theorem card_le_sum_choose_middleLayerIndices_of_isChainFree {α : Type*} [Fintype α]
    {k : ℕ} {𝒜 : Finset (Finset α)} (h𝒜 : (𝒜 : Set (Finset α)).IsChainFree k) :
    #𝒜 ≤ ∑ r ∈ middleLayerIndices (Fintype.card α) k, (Fintype.card α).choose r := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · rw [coe_eq_empty.mp (Set.isChainFree_zero_iff.mp h𝒜)]
    exact Nat.zero_le _
  let n := Fintype.card α
  obtain hk | hk := lt_or_ge (n + 1) k
  · have hM : middleLayerIndices n k = range (n + 1) := by
      rw [middleLayerIndices, Nat.sub_eq_zero_of_le hk.le, Nat.zero_div, zero_add,
        min_eq_right hk.le, Ico_zero_eq_range]
    rw [hM, Nat.sum_range_choose]
    exact (card_le_univ _).trans_eq (by simp [n])
  · have hlym : (∑ r ∈ range (n + 1), (#(𝒜 # r) : ℚ) / n.choose r) ≤ k :=
      sum_card_slice_div_choose_le_of_isChainFree h𝒜
    let M := middleLayerIndices n k
    have hM_sub : M ⊆ range (n + 1) := fun r hr ↦ by
      have hr' := (mem_middleLayerIndices.mp hr).2
      rw [min_eq_left hk] at hr'
      exact mem_range.mpr (by omega)
    have hM_card : #M = k := by rw [card_middleLayerIndices, min_eq_left hk]
    let C : ℚ := n.choose ((n + 1 - k) / 2)
    have hrest_le :
        (∑ s ∈ range (n + 1) \ M, (#(𝒜 # s) : ℚ)) ≤
          C * ∑ s ∈ range (n + 1) \ M, (#(𝒜 # s) : ℚ) / n.choose s := by
      rw [mul_sum]
      refine sum_le_sum fun s hs ↦ ?_
      rw [mem_sdiff, mem_range] at hs
      have hs_le : s ≤ n := Nat.lt_succ_iff.mp hs.1
      have hpos : (0 : ℚ) < n.choose s := Nat.cast_pos.mpr (Nat.choose_pos hs_le)
      rw [← mul_div_assoc, le_div_iff₀ hpos, mul_comm C]
      exact mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (choose_le_of_notMem_middleLayerIndices hk_pos hk hs_le hs.2))
        (Nat.cast_nonneg _)
    have hsplit := sum_sdiff (f := fun r ↦ (#(𝒜 # r) : ℚ) / n.choose r) hM_sub
    have hdiff_le :
        (∑ s ∈ range (n + 1) \ M, (#(𝒜 # s) : ℚ) / n.choose s) ≤
          ∑ r ∈ M, (1 - (#(𝒜 # r) : ℚ) / n.choose r) := by
      rw [sum_sub_distrib, sum_const, hM_card, nsmul_one]
      linarith
    have hmid_le :
        C * (∑ r ∈ M, (1 - (#(𝒜 # r) : ℚ) / n.choose r)) ≤
          ∑ r ∈ M, ((n.choose r : ℚ) - #(𝒜 # r)) := by
      rw [mul_sum]
      refine sum_le_sum fun r hr ↦ ?_
      have hr_le : r ≤ n := Nat.lt_succ_iff.mp (mem_range.mp (hM_sub hr))
      have hpos : (0 : ℚ) < n.choose r := Nat.cast_pos.mpr (Nat.choose_pos hr_le)
      have hnonneg : 0 ≤ 1 - (#(𝒜 # r) : ℚ) / n.choose r := by
        rw [sub_nonneg, div_le_iff₀ hpos, one_mul]
        exact Nat.cast_le.mpr sized_slice.card_le
      calc C * (1 - (#(𝒜 # r) : ℚ) / n.choose r)
          ≤ (n.choose r : ℚ) * (1 - (#(𝒜 # r) : ℚ) / n.choose r) :=
            mul_le_mul_of_nonneg_right
              (Nat.cast_le.mpr (choose_le_of_mem_middleLayerIndices hk hr)) hnonneg
        _ = (n.choose r : ℚ) - #(𝒜 # r) := by rw [mul_sub, mul_one, mul_div_cancel₀ _ hpos.ne']
    have htot_rat : (#𝒜 : ℚ) ≤ ∑ r ∈ M, (n.choose r : ℚ) := by
      have hrange : range (n + 1) = Iic n := by ext; simp
      have hcard_eq :
          (#𝒜 : ℚ) = (∑ s ∈ range (n + 1) \ M, (#(𝒜 # s) : ℚ)) + ∑ r ∈ M, (#(𝒜 # r) : ℚ) := by
        rw [sum_sdiff hM_sub, ← Nat.cast_sum, hrange, sum_card_slice]
      have hchain := hrest_le.trans
        ((mul_le_mul_of_nonneg_left hdiff_le (Nat.cast_nonneg _)).trans hmid_le)
      rw [sum_sub_distrib] at hchain
      linarith
    exact_mod_cast htot_rat

/-- Sharpness of Erdős's $k$-Sperner theorem: for any finite set $X$ and any $k \in \mathbb{N}$,
the middle $k$-layer family $\mathcal{M}_k(X)$ is $k$-chain-free under inclusion. -/
theorem isChainFree_middleLayers {α : Type*} [DecidableEq α] (k : ℕ) (X : Finset α) :
    (middleLayers k X : Set (Finset α)).IsChainFree k := by
  rw [Set.IsChainFree]
  rintro ⟨f, hmono, hf⟩
  have hstrict : StrictMono (fun i ↦ #(f i)) := fun _ _ hij ↦ Finset.card_lt_card (hmono hij)
  let emb : Fin (k + 1) ↪ ℕ := ⟨fun i ↦ #(f i), hstrict.injective⟩
  have hsub : univ.map emb ⊆ middleLayerIndices #X k := fun r hr ↦ by
    obtain ⟨i, _, rfl⟩ := mem_map.mp hr
    exact (mem_middleLayers.mp (hf i)).2
  have hcard_le := card_le_card hsub
  rw [card_map, card_univ, Fintype.card_fin, card_middleLayerIndices] at hcard_le
  have hmin : min k (#X + 1) ≤ k := min_le_left _ _
  omega

/-- Exact cardinality of the ambient middle $k$-layer family $\mathcal{M}_k(\mathrm{univ})$ on a
finite type $\alpha$, matching the upper bound in Erdős's $k$-Sperner theorem. -/
theorem card_middleLayers_univ {α : Type*} [DecidableEq α] [Fintype α] (k : ℕ) :
    #(middleLayers k (univ : Finset α)) =
      ∑ r ∈ middleLayerIndices (Fintype.card α) k, (Fintype.card α).choose r := by
  rw [card_middleLayers, card_univ]

end ErdosKSperner

end Finset
