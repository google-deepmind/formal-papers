module

public import PaperLib.Combinatorics.SetFamily.Wilson

/-!
# Wilson Rigidity for Maximum Uniform $t$-Intersecting Families

This module completes the spectral classification of extremal $k$-uniform $t$-intersecting set
families strictly above Wilson's threshold `(t + 1) * (k - t + 1) < Fintype.card α`:

1. **Injectivity of upward inclusion operators**: whenever `i ≤ k` and `i + k ≤ Fintype.card α`,
   `Johnson.inclOpAdj (α := α) i k : Johnson.Space α i →ₗ[ℝ] Johnson.Space α k` is injective
   (`Johnson.injective_inclOpAdj_of_le_add_le`), proved by harmonic decomposition of
   `Johnson.Space α i`, lifting each harmonic component into `Johnson.harmonicSubspace α k m`,
   orthogonal annihilation, and inversion through `Johnson.disjOp m k`.
2. **General-`t` Wilson star rigidity**: for `t ≤ k` and
   `(t + 1) * (k - t + 1) < Fintype.card α`, any `k`-sized `t`-intersecting family `ℱ` attains
   `#ℱ = (Fintype.card α - t).choose (k - t)` iff `ℱ = Finset.trivialIntersectingStar T k`
   for some `t`-element subset `T` (`Finset.card_eq_choose_sub_iff_exists_trivialIntersectingStar`).
3. **Corollaries**: above the threshold, extremal families are trivially `t`-intersecting
   (`Finset.isTriviallyTIntersecting_of_sized_isTIntersecting_card_eq`), and families that are not
   trivially `t`-intersecting suffer a strict cardinality drop
   (`Finset.card_lt_choose_sub_of_sized_isTIntersecting_not_isTriviallyTIntersecting`,
   `Finset.card_lt_choose_sub_of_sized_isNontriviallyTIntersecting`).
4. **Non-vacuity and threshold sharpness witnesses**: concrete `[Nontrivial]` witnesses on `Fin 5`
   and `Fin 4` for `Johnson.injective_inclOpAdj_of_le_add_le`, on `Fin 7` (`t = 2, k = 3`) for
   rigidity and strict suboptimality, and on `Fin 6` (`t = 2, k = 3`) for sharpness of `<` at
   the threshold `6 = (2 + 1) * (3 - 2 + 1)`.

## Main declarations

- `Johnson.injective_inclOpAdj_of_le_add_le`: injectivity of `Johnson.inclOpAdj (α := α) i k`
  when `i ≤ k` and `i + k ≤ Fintype.card α`.
- `Finset.card_eq_choose_sub_iff_exists_trivialIntersectingStar`: general-`t` Wilson star rigidity
  strictly above `(t + 1) * (k - t + 1) < Fintype.card α`.
- `Finset.isTriviallyTIntersecting_of_sized_isTIntersecting_card_eq`: trivial `t`-intersection of
  extremal families above threshold.
- `Finset.card_lt_choose_sub_of_sized_isTIntersecting_not_isTriviallyTIntersecting`,
  `Finset.card_lt_choose_sub_of_sized_isNontriviallyTIntersecting`: strict cardinality drop for
  nontrivially `t`-intersecting families above threshold.
- `Johnson.exists_injective_inclOpAdj_fin_five_and_not_fin_four`,
  `Finset.exists_wilsonRigidity_witnesses_fin_seven`,
  `Finset.exists_wilsonRigidity_threshold_sharpness_fin_six`: `[Nontrivial]` boundary,
  rigidity, and threshold-sharpness witnesses.

## References

* Xuan Wang, Tuvi Etzion, Denis Krotov, Minjia Shi, *Maximum Size $t$-Intersecting Families and
  Anticodes*, arXiv:2503.15116 (2025) (source licensed under CC BY 4.0).
-/

public section

open Finset

/-! ### 1. Injectivity of upward inclusion operators -/

namespace Johnson

open scoped RealInnerProductSpace

private lemma disj_sum_of_ker_inclOp_self {α : Type*} [Fintype α] [DecidableEq α] {i : ℕ}
    {y : Space α i} (hyker : inclOp (i - 1) i y = 0) (hi : 1 ≤ i) (S : Slice α i) :
    ∑ T : Slice α i, (if Disjoint S.val T.val then y T else 0) =
      (-1 : ℝ) ^ i * inclOpAdj i i y S := by
  have hIE (T : Slice α i) : (if Disjoint S.val T.val then y T else 0) =
      ∑ R ∈ S.val.powerset, (-1 : ℝ) ^ #R * (if R ⊆ T.val then y T else 0) := by
    have hsub : ∑ R ∈ S.val.powerset, (-1 : ℝ) ^ #R * (if R ⊆ T.val then y T else 0) =
        (∑ R ∈ (S.val ∩ T.val).powerset, (-1 : ℝ) ^ #R) * y T := by
      rw [sum_mul, ← sum_subset (powerset_mono.mpr inter_subset_left)]
      · exact sum_congr rfl fun R hR ↦ by simp [(mem_powerset.mp hR).trans inter_subset_right]
      · intro R hRS hRint
        rw [mem_powerset] at hRS hRint
        simp [show ¬ R ⊆ T.val from fun h ↦ hRint (subset_inter hRS h)]
    rw [hsub, sum_powerset_neg_one_pow]
    by_cases hST : Disjoint S.val T.val
    · simp [hST, disjoint_iff_inter_eq_empty.mp hST]
    · simp [hST, show S.val ∩ T.val ≠ ∅ from fun h ↦ hST (disjoint_iff_inter_eq_empty.mpr h)]
  simp_rw [hIE]
  rw [sum_comm]
  have hterm : ∀ R ∈ S.val.powerset,
      ∑ T : Slice α i, (-1 : ℝ) ^ #R * (if R ⊆ T.val then y T else 0) =
        if R = S.val then (-1 : ℝ) ^ i * y S else 0 := fun R hR ↦ by
    rw [← mul_sum]
    have hRsub : R ⊆ S.val := mem_powerset.mp hR
    by_cases hRS : R = S.val
    · subst hRS
      rw [ite_eq_left rfl, S.property]
      have hsum : ∑ T : Slice α i, (if S.val ⊆ T.val then y T else 0) = y S := by
        rw [sum_eq_single S (fun T _ hTS ↦ ?_) (fun hS ↦ absurd (mem_univ S) hS)]
        · simp
        · have hnot : ¬ S.val ⊆ T.val := fun h ↦
            hTS (Subtype.ext (eq_of_subset_of_card_le h (by rw [T.property, S.property])).symm)
          simp [hnot]
      rw [hsum]
    · rw [ite_eq_right hRS]
      have hlt : #R < i := by
        have hle : #R ≤ #S.val := card_le_card hRsub
        rw [S.property] at hle
        rcases lt_or_eq_of_le hle with h | heq
        · exact h
        · exact absurd (eq_of_subset_of_card_le hRsub (by rw [S.property, heq])) hRS
      have h0 := congrArg (fun x : Space α #R ↦ x ⟨R, rfl⟩)
        (ker_inclOp_mono (by omega) (by omega) hyker)
      simp only [inclOp_apply, WithLp.ofLp_zero, Pi.zero_apply] at h0
      rw [h0, mul_zero]
  rw [sum_congr rfl hterm, sum_ite_eq' S.val.powerset S.val,
    ite_eq_left (mem_powerset.mpr Subset.rfl), inclOpAdj_self_eq_id]

/-- **Injectivity of Upward Inclusion Operators**: for `i ≤ k` and `i + k ≤ Fintype.card α`,
`Johnson.inclOpAdj (α := α) i k : Space α i →ₗ[ℝ] Space α k` is injective. -/
theorem injective_inclOpAdj_of_le_add_le {α : Type*} [Fintype α] [DecidableEq α] {i k : ℕ}
    (hik : i ≤ k) (hn : i + k ≤ Fintype.card α) :
    Function.Injective (Johnson.inclOpAdj (α := α) i k) := by
  rw [injective_iff_map_eq_zero]
  intro g hg
  rcases exists_decomp_space i g with ⟨f, hfV, hg_sum⟩
  have hhV : ∀ m ≤ i, inclOpAdj i k (f m) ∈ harmonicSubspace α k m := by
    intro m hm
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · rcases mem_inclSubspace_iff.mp (hfV 0 (Nat.zero_le i)) with ⟨y₀, hy₀⟩
      rw [← hy₀, inclOpAdj_comp_inclOpAdj (Nat.zero_le i)]
      exact Submodule.smul_mem _ _ ⟨y₀, rfl⟩
    · rcases (mem_harmonicSubspace_succ_iff hm_pos).mp (hfV m hm) with ⟨y, hyker, hy⟩
      rw [hy, inclOpAdj_comp_inclOpAdj hm]
      exact Submodule.smul_mem _ _ (inclOpAdj_mem_harmonicSubspace_of_ker hm_pos hyker)
  have hsum_zero : (0 : Space α k) = ∑ m ∈ range (i + 1), inclOpAdj i k (f m) := by
    rw [← map_sum, ← hg_sum, hg]
  have hnorm := norm_sq_eq_sum_of_decomp hik hhV hsum_zero
  rw [norm_zero, zero_pow two_ne_zero] at hnorm
  have hcomp_zero : ∀ m ∈ range (i + 1), inclOpAdj i k (f m) = 0 := by
    have hsq0 := (sum_eq_zero_iff_of_nonneg fun m _ ↦ sq_nonneg _).mp hnorm.symm
    intro m hm
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hsq0 m hm))
  have hf_zero : ∀ m ≤ i, f m = 0 := by
    intro m hm
    have hm_zero : inclOpAdj i k (f m) = 0 := hcomp_zero m (mem_range.mpr (by omega))
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · rcases mem_inclSubspace_iff.mp (hfV 0 (Nat.zero_le i)) with ⟨y₀, hy₀⟩
      rw [← hy₀, inclOpAdj_comp_inclOpAdj (Nat.zero_le i)] at hm_zero
      have hpos_ki : (0 : ℝ) < ((k - 0).choose (i - 0) : ℝ) := by
        exact_mod_cast Nat.choose_pos (by omega)
      have h0k : inclOpAdj 0 k y₀ = 0 := (smul_eq_zero.mp hm_zero).resolve_left hpos_ki.ne'
      have hdisj := disjOp_comp_inclOpAdj_eq (Nat.zero_le k) y₀ (⟨∅, card_empty⟩ : Slice α 0)
      rw [h0k, map_zero, WithLp.ofLp_zero, Pi.zero_apply] at hdisj
      have hsum0 : ∑ T : Slice α 0, (if Disjoint (∅ : Finset α) T.val then y₀ T else 0) =
          y₀ ⟨∅, card_empty⟩ := by
        rw [sum_eq_single (⟨∅, card_empty⟩ : Slice α 0)
          (fun T _ hT ↦ absurd (Subtype.ext (card_eq_zero.mp T.property)) hT)
          (fun h ↦ absurd (mem_univ _) h)]
        simp
      rw [hsum0] at hdisj
      have hpos_nk : (0 : ℝ) < ((Fintype.card α - 0 - 0).choose (k - 0) : ℝ) := by
        exact_mod_cast Nat.choose_pos (by omega)
      have hy₀_empty : y₀ ⟨∅, card_empty⟩ = 0 :=
        (mul_eq_zero.mp hdisj.symm).resolve_left hpos_nk.ne'
      have hy₀_zero : y₀ = 0 := by
        ext S
        rw [show S = ⟨∅, card_empty⟩ from Subtype.ext (card_eq_zero.mp S.property), hy₀_empty]
        rfl
      rw [← hy₀, hy₀_zero, map_zero]
    · rcases (mem_harmonicSubspace_succ_iff hm_pos).mp (hfV m hm) with ⟨y, hyker, hy⟩
      rw [hy, inclOpAdj_comp_inclOpAdj hm] at hm_zero
      have hpos_km : (0 : ℝ) < ((k - m).choose (i - m) : ℝ) := by
        exact_mod_cast Nat.choose_pos (by omega)
      have hmk : inclOpAdj m k y = 0 := (smul_eq_zero.mp hm_zero).resolve_left hpos_km.ne'
      have hy_zero : y = 0 := by
        ext S
        have hdisj := disjOp_comp_inclOpAdj_eq (by omega : m ≤ k) y S
        rw [hmk, map_zero, WithLp.ofLp_zero, Pi.zero_apply,
          disj_sum_of_ker_inclOp_self hyker hm_pos S, inclOpAdj_self_eq_id] at hdisj
        have hpos_nm : (0 : ℝ) < ((Fintype.card α - m - m).choose (k - m) : ℝ) := by
          exact_mod_cast Nat.choose_pos (by omega)
        have hmul0 : (-1 : ℝ) ^ m * y S = 0 :=
          (mul_eq_zero.mp hdisj.symm).resolve_left hpos_nm.ne'
        have hpow_ne : (-1 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
        exact (mul_eq_zero.mp hmul0).resolve_left hpow_ne
      rw [hy, hy_zero, map_zero]
  rw [hg_sum]
  exact sum_eq_zero fun m hm ↦ hf_zero m (by have := mem_range.mp hm; omega)

end Johnson

/-! ### 2. General-`t` Wilson star rigidity and corollaries -/

namespace Finset

section WilsonRigidity

private lemma threshold_mul_decomp {t k : ℕ} (ht : 1 ≤ t) (htk : t < k) :
    (t - 1) * (k - t - 1) + 2 * k = (t + 1) * (k - t + 1) := by
  zify [ht, show t ≤ k by omega, show 1 ≤ k - t by omega]
  ring

private lemma wilsonRigidity_forward {α : Type*} [Fintype α] [DecidableEq α]
    {ℱ : Finset (Finset α)} {t k : ℕ} (htk : t ≤ k)
    (hn : (t + 1) * (k - t + 1) < Fintype.card α)
    (hsz : (ℱ : Set (Finset α)).Sized k) (hint : (ℱ : Set (Finset α)).IsTIntersecting t)
    (hcard : #ℱ = (Fintype.card α - t).choose (k - t)) :
    ∃ T : Finset α, #T = t ∧ ℱ = trivialIntersectingStar T k := by
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · simp only [zero_add, Nat.sub_zero, one_mul] at hn hcard
    have hkn : k ≤ Fintype.card α := by omega
    refine ⟨∅, card_empty, ?_⟩
    have hsub : ℱ ⊆ (univ : Finset α).powersetCard k :=
      fun A hA ↦ mem_powersetCard.mpr ⟨subset_univ A, hsz hA⟩
    have hcard_eq : #ℱ = #((univ : Finset α).powersetCard k) := by
      rw [card_powersetCard, card_univ]
      exact hcard
    rw [eq_of_subset_of_card_le hsub hcard_eq.ge]
    ext A
    simp [mem_trivialIntersectingStar]
  · rcases eq_or_lt_of_le htk with rfl | htk_lt
    · rw [Nat.sub_self, Nat.choose_zero_right] at hcard
      obtain ⟨A, rfl⟩ := card_eq_one.mp hcard
      have hAt : #A = t := hsz (mem_coe.mpr (mem_singleton_self A))
      refine ⟨A, hAt, ?_⟩
      ext F
      rw [mem_singleton, mem_trivialIntersectingStar]
      refine ⟨by rintro rfl; exact ⟨hAt, Subset.rfl⟩, fun ⟨hFk, hAF⟩ ↦ ?_⟩
      exact (eq_of_subset_of_card_le hAF (by rw [hFk, hAt])).symm
    · have hdecomp := threshold_mul_decomp ht_pos htk_lt
      have h2k_lt : 2 * k < Fintype.card α := by omega
      have hpos_choose : 0 < (Fintype.card α - t).choose (k - t) :=
        Nat.choose_pos (by omega)
      obtain ⟨A₀, hA₀⟩ := card_pos.mp (hcard ▸ hpos_choose)
      have hA₀k : #A₀ = k := hsz hA₀
      obtain ⟨g, hg⟩ := Johnson.mem_inclSubspace_iff.mp
        (Johnson.sliceIndicator_mem_inclSubspace_of_card_eq_choose_sub ht_pos htk hn hsz hint
          hcard)
      have hg_not_sub : ∀ T : Johnson.Slice α t, ¬ T.val ⊆ A₀ → g T = 0 := by
        intro T hTnot
        have hTA_lt : #(T.val ∩ A₀) < t := by
          have hle : #(T.val ∩ A₀) ≤ #T.val := card_le_card inter_subset_left
          rw [T.property] at hle
          rcases lt_or_eq_of_le hle with h | heq
          · exact h
          · exact absurd ((eq_of_subset_of_card_le inter_subset_left
              (by rw [T.property, heq])) ▸ inter_subset_right) hTnot
        obtain ⟨R', hR'sub, hR'card⟩ := exists_subset_card_eq (s := A₀ \ (T.val ∩ A₀))
          (show (t - 1) - #(T.val ∩ A₀) ≤ #(A₀ \ (T.val ∩ A₀)) by
            rw [card_sdiff_of_subset inter_subset_right, hA₀k]
            omega)
        let R : Finset α := (T.val ∩ A₀) ∪ R'
        have hRA₀ : R ⊆ A₀ := union_subset inter_subset_right (hR'sub.trans sdiff_subset)
        have hRcard : #R = t - 1 := by
          have hdisj : Disjoint (T.val ∩ A₀) R' := disjoint_sdiff_self_right.mono_right hR'sub
          rw [card_union_of_disjoint hdisj, hR'card]
          omega
        let U : Finset α := (univ \ A₀) ∪ R
        have hdisj_UR : Disjoint (univ \ A₀) R :=
          disjoint_sdiff_self_left.mono_right hRA₀
        have hUcard : #U = (Fintype.card α - k) + (t - 1) := by
          rw [card_union_of_disjoint hdisj_UR, card_sdiff_of_subset (subset_univ A₀),
            card_univ, hA₀k, hRcard]
        have hTU : T.val ⊆ U := fun x hx ↦ by
          by_cases hxA : x ∈ A₀
          · exact mem_union_right _ (mem_union_left _ (mem_inter.mpr ⟨hx, hxA⟩))
          · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_univ x, hxA⟩)
        let M := {x : α // x ∈ U}
        let emb : ∀ {j : ℕ}, Johnson.Slice M j → Johnson.Slice α j := fun {j} S' ↦
          ⟨S'.val.map ⟨Subtype.val, Subtype.val_injective⟩, by rw [card_map, S'.property]⟩
        let gM : Johnson.Space M t := WithLp.toLp 2 fun S' ↦ g (emb S')
        have heval_M : ∀ B' : Johnson.Slice M k,
            Johnson.inclOpAdj t k gM B' = Johnson.inclOpAdj t k g (emb B') := by
          intro B'
          rw [Johnson.inclOpAdj_apply, Johnson.inclOpAdj_apply, ← sum_filter, ← sum_filter]
          refine sum_bij (fun S' _ ↦ emb S') ?_ ?_ ?_ ?_
          · intro S' hS'
            simp only [mem_filter, mem_univ, true_and] at hS' ⊢
            exact map_subset_map.mpr hS'
          · intro S₁' _ S₂' _ heq
            exact Subtype.ext ((Finset.map_injective ⟨Subtype.val, Subtype.val_injective⟩)
              (congrArg Subtype.val heq))
          · intro S hS
            simp only [mem_filter, mem_univ, true_and] at hS
            let S'_val : Finset M := B'.val.filter fun y : M ↦ y.val ∈ S.val
            have hS'_map : S'_val.map ⟨Subtype.val, Subtype.val_injective⟩ = S.val := by
              ext x
              simp only [S'_val, mem_map, mem_filter, Function.Embedding.coeFn_mk]
              refine ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy.2, fun hxS ↦ ?_⟩
              have hxB : x ∈ (emb B').val := hS hxS
              simp only [emb, mem_map, Function.Embedding.coeFn_mk] at hxB
              obtain ⟨y, hyB, hyx⟩ := hxB
              exact ⟨y, ⟨hyB, hyx.symm ▸ hxS⟩, hyx⟩
            have hS'_card : #S'_val = t := by
              rw [← card_map ⟨Subtype.val, Subtype.val_injective⟩, hS'_map, S.property]
            exact ⟨⟨S'_val, hS'_card⟩, mem_filter.mpr ⟨mem_univ _, filter_subset _ _⟩,
              Subtype.ext hS'_map⟩
          · intro _ _; rfl
        have hgM_op0 : Johnson.inclOpAdj t k gM = 0 := by
          ext B'
          rw [heval_M B', hg, Johnson.sliceIndicator_apply, WithLp.ofLp_zero, Pi.zero_apply]
          have hBnot : (emb B').val ∉ ℱ := by
            intro hBmem
            have hinter := hint hBmem hA₀
            have hsub_R : (emb B').val ∩ A₀ ⊆ R := by
              intro x hx
              rw [mem_inter] at hx
              rcases hx with ⟨hxB, hxA⟩
              simp only [emb, mem_map, Function.Embedding.coeFn_mk] at hxB
              obtain ⟨y, _, rfl⟩ := hxB
              rcases mem_union.mp y.property with hy_diff | hy_R
              · exact absurd hxA (mem_sdiff.mp hy_diff).2
              · exact hy_R
            have hcard_le := (card_le_card hsub_R).trans_eq hRcard
            omega
          simp [hBnot]
        have hM_card : t + k ≤ Fintype.card M := by
          rw [Fintype.card_coe, hUcard]
          omega
        have hgM_zero : gM = 0 :=
          Johnson.injective_inclOpAdj_of_le_add_le htk (by omega)
            (hgM_op0.trans (map_zero _).symm)
        let T'_val : Finset M := univ.filter fun y : M ↦ y.val ∈ T.val
        have hT'_map : T'_val.map ⟨Subtype.val, Subtype.val_injective⟩ = T.val := by
          ext x
          simp only [T'_val, mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk]
          exact ⟨fun ⟨y, hyT, hyx⟩ ↦ hyx ▸ hyT, fun hxT ↦ ⟨⟨x, hTU hxT⟩, hxT, rfl⟩⟩
        have hT'_card : #T'_val = t := by
          rw [← card_map ⟨Subtype.val, Subtype.val_injective⟩, hT'_map, T.property]
        have hT_eq : emb ⟨T'_val, hT'_card⟩ = T := Subtype.ext hT'_map
        have h0 := congrArg (fun x : Johnson.Space M t ↦ x ⟨T'_val, hT'_card⟩) hgM_zero
        simpa [gM, hT_eq] using h0
      have hg_sub_zero_or_one : ∀ T : Johnson.Slice α t, T.val ⊆ A₀ → g T = 0 ∨ g T = 1 := by
        intro T hTA₀
        obtain ⟨C, hCsub, hCcard⟩ := exists_subset_card_eq (s := univ \ A₀)
          (show k - t ≤ #(univ \ A₀) by
            rw [card_sdiff_of_subset (subset_univ A₀), card_univ, hA₀k]
            omega)
        let B : Finset α := T.val ∪ C
        have hdisj_TC : Disjoint T.val C := disjoint_sdiff_self_right.mono hTA₀ hCsub
        have hBk : #B = k := by
          rw [card_union_of_disjoint hdisj_TC, T.property, hCcard]
          omega
        have hBA₀ : B ∩ A₀ = T.val := by
          have hCA₀ : C ∩ A₀ = ∅ :=
            disjoint_iff_inter_eq_empty.mp (disjoint_sdiff_self_left.mono_left hCsub)
          rw [show B = T.val ∪ C from rfl, union_inter_distrib_right,
            inter_eq_left.mpr hTA₀, hCA₀, union_empty]
        have heval := congrArg (fun v : Johnson.Space α k ↦ v ⟨B, hBk⟩) hg
        rw [Johnson.inclOpAdj_apply, Johnson.sliceIndicator_apply] at heval
        have hsum_T : ∑ S : Johnson.Slice α t, (if S.val ⊆ B then g S else 0) = g T := by
          rw [sum_eq_single T]
          · simp [show T.val ⊆ B from subset_union_left]
          · intro S _ hST
            by_cases hSB : S.val ⊆ B
            · have hSnot : ¬ S.val ⊆ A₀ := fun hSA₀ ↦ hST <| Subtype.ext <|
                eq_of_subset_of_card_le (by rw [← hBA₀]; exact subset_inter hSB hSA₀)
                  (by rw [T.property, S.property])
              simp [hSB, hg_not_sub S hSnot]
            · simp [hSB]
          · intro hT; exact absurd (mem_univ T) hT
        rw [hsum_T] at heval
        by_cases hBmem : B ∈ ℱ
        · right; simpa [hBmem] using heval
        · left; simpa [hBmem] using heval
      let sA₀ : Finset (Johnson.Slice α t) := univ.filter fun T : Johnson.Slice α t ↦ T.val ⊆ A₀
      have hsum_A₀ : ∑ T ∈ sA₀, g T = 1 := by
        have heval := congrArg (fun v : Johnson.Space α k ↦ v ⟨A₀, hA₀k⟩) hg
        rw [Johnson.inclOpAdj_apply, Johnson.sliceIndicator_apply, ite_eq_left hA₀] at heval
        simpa [sA₀, sum_filter] using heval
      obtain ⟨T₀, hT₀s, hT₀ne⟩ : ∃ T₀ ∈ sA₀, g T₀ ≠ 0 := by
        by_contra! hall0
        rw [sum_eq_zero hall0] at hsum_A₀
        norm_num at hsum_A₀
      have hT₀1 : g T₀ = 1 :=
        (hg_sub_zero_or_one T₀ (mem_filter.mp hT₀s).2).resolve_left hT₀ne
      have herase_zero : ∀ T ∈ sA₀.erase T₀, g T = 0 := by
        have hadd := add_sum_erase sA₀ g hT₀s
        rw [hsum_A₀, hT₀1] at hadd
        have hnonneg : ∀ T ∈ sA₀.erase T₀, 0 ≤ g T := fun T hT ↦ by
          rcases hg_sub_zero_or_one T (mem_filter.mp (mem_of_mem_erase hT)).2 with h | h <;>
            linarith
        exact (sum_eq_zero_iff_of_nonneg hnonneg).mp (by linarith)
      have hg_char : ∀ T : Johnson.Slice α t, g T = if T = T₀ then 1 else 0 := fun T ↦ by
        by_cases hTT₀ : T = T₀
        · subst hTT₀; simp [hT₀1]
        · rw [ite_eq_right hTT₀]
          by_cases hTA₀ : T.val ⊆ A₀
          · exact herase_zero T (mem_erase.mpr ⟨hTT₀, mem_filter.mpr ⟨mem_univ T, hTA₀⟩⟩)
          · exact hg_not_sub T hTA₀
      refine ⟨T₀.val, T₀.property, ?_⟩
      ext B
      rw [mem_trivialIntersectingStar]
      have hB_eval (hBk : #B = k) :
          (if B ∈ ℱ then (1 : ℝ) else 0) = if T₀.val ⊆ B then 1 else 0 := by
        have heval := congrArg (fun v : Johnson.Space α k ↦ v ⟨B, hBk⟩) hg
        rw [Johnson.sliceIndicator_apply, Johnson.inclOpAdj_apply] at heval
        rw [← heval]
        simp_rw [hg_char]
        rw [sum_eq_single T₀ (fun T _ hT ↦ by simp [hT]) (fun h ↦ absurd (mem_univ T₀) h)]
        simp
      refine ⟨fun hB ↦ ⟨hsz hB, ?_⟩, fun ⟨hBk, hT₀B⟩ ↦ ?_⟩
      · have heq := hB_eval (hsz hB)
        rw [ite_eq_left hB] at heq
        by_contra hnot
        rw [ite_eq_right hnot] at heq
        norm_num at heq
      · have heq := hB_eval hBk
        rw [ite_eq_left hT₀B] at heq
        by_contra hnot
        rw [ite_eq_right hnot] at heq
        norm_num at heq

/-- **General-`t` Wilson Star Rigidity Theorem**: for `t ≤ k` and
`(t + 1) * (k - t + 1) < Fintype.card α`, a `k`-sized `t`-intersecting family `ℱ` attains
`#ℱ = (Fintype.card α - t).choose (k - t)` iff `ℱ = trivialIntersectingStar T k` for some
`t`-element subset `T ⊆ univ`. -/
theorem card_eq_choose_sub_iff_exists_trivialIntersectingStar
    {α : Type*} [Fintype α] [DecidableEq α] {ℱ : Finset (Finset α)} {t k : ℕ}
    (htk : t ≤ k) (hn : (t + 1) * (k - t + 1) < Fintype.card α)
    (hsz : (ℱ : Set (Finset α)).Sized k) (hint : (ℱ : Set (Finset α)).IsTIntersecting t) :
    #ℱ = (Fintype.card α - t).choose (k - t) ↔
      ∃ T : Finset α, #T = t ∧ ℱ = trivialIntersectingStar T k :=
  ⟨wilsonRigidity_forward htk hn hsz hint,
    fun ⟨_T, hT, hEq⟩ ↦ hEq ▸ card_trivialIntersectingStar hT htk⟩

/-- Above Wilson's threshold `(t + 1) * (k - t + 1) < Fintype.card α`, any `k`-sized
`t`-intersecting family (`t ≤ k`) attaining `(Fintype.card α - t).choose (k - t)` is trivially
`t`-intersecting. -/
theorem isTriviallyTIntersecting_of_sized_isTIntersecting_card_eq
    {α : Type*} [Fintype α] [DecidableEq α] {ℱ : Finset (Finset α)} {t k : ℕ}
    (htk : t ≤ k) (hn : (t + 1) * (k - t + 1) < Fintype.card α)
    (hsz : (ℱ : Set (Finset α)).Sized k) (hint : (ℱ : Set (Finset α)).IsTIntersecting t)
    (hcard : #ℱ = (Fintype.card α - t).choose (k - t)) :
    (ℱ : Set (Finset α)).IsTriviallyTIntersecting t := by
  obtain ⟨T, hT, rfl⟩ :=
    (card_eq_choose_sub_iff_exists_trivialIntersectingStar htk hn hsz hint).mp hcard
  exact isTriviallyTIntersecting_trivialIntersectingStar hT k

/-- Above Wilson's threshold `(t + 1) * (k - t + 1) < Fintype.card α`, any `k`-sized
`t`-intersecting family (`t ≤ k`) that is not trivially `t`-intersecting has cardinality strictly
below `(Fintype.card α - t).choose (k - t)`. -/
theorem card_lt_choose_sub_of_sized_isTIntersecting_not_isTriviallyTIntersecting
    {α : Type*} [Fintype α] [DecidableEq α] {ℱ : Finset (Finset α)} {t k : ℕ}
    (htk : t ≤ k) (hn : (t + 1) * (k - t + 1) < Fintype.card α)
    (hsz : (ℱ : Set (Finset α)).Sized k) (hint : (ℱ : Set (Finset α)).IsTIntersecting t)
    (hnot : ¬ (ℱ : Set (Finset α)).IsTriviallyTIntersecting t) :
    #ℱ < (Fintype.card α - t).choose (k - t) := by
  refine lt_of_le_of_ne (card_le_choose_sub_of_sized_isTIntersecting htk hn.le hsz hint) ?_
  intro hcard
  exact hnot (isTriviallyTIntersecting_of_sized_isTIntersecting_card_eq htk hn hsz hint hcard)

/-- Above Wilson's threshold `(t + 1) * (k - t + 1) < Fintype.card α`, any `k`-sized
nontrivially `t`-intersecting family (`t ≤ k`) satisfies
`#ℱ < (Fintype.card α - t).choose (k - t)`. -/
theorem card_lt_choose_sub_of_sized_isNontriviallyTIntersecting
    {α : Type*} [Fintype α] [DecidableEq α] {ℱ : Finset (Finset α)} {t k : ℕ}
    (htk : t ≤ k) (hn : (t + 1) * (k - t + 1) < Fintype.card α)
    (hsz : (ℱ : Set (Finset α)).Sized k) (hnt : ℱ.IsNontriviallyTIntersecting t) :
    #ℱ < (Fintype.card α - t).choose (k - t) :=
  card_lt_choose_sub_of_sized_isTIntersecting_not_isTriviallyTIntersecting
    htk hn hsz hnt.isTIntersecting hnt.not_isTriviallyTIntersecting

end WilsonRigidity

end Finset

/-! ### 3. Non-vacuity and threshold sharpness witnesses -/

section Witnesses

private def finFourKerPairInt (S : Finset (Fin 4)) : ℤ :=
  if S = {0, 1} ∨ S = {2, 3} then 1
  else if S = {0, 2} ∨ S = {1, 3} then -1
  else 0

private noncomputable def finFourKerPairVec : Johnson.Space (Fin 4) 2 :=
  WithLp.toLp 2 fun S ↦ (finFourKerPairInt S.val : ℝ)

/-- Concrete `[Nontrivial]` positive and boundary-sharpness witnesses for
`Johnson.injective_inclOpAdj_of_le_add_le`: on `Fin 5` (`2 + 3 = 5 ≤ 5`) `inclOpAdj 2 3` is
injective, whereas on `Fin 4` (`2 + 3 = 5 > 4`) `inclOpAdj 2 3` has a nonzero kernel vector. -/
theorem Johnson.exists_injective_inclOpAdj_fin_five_and_not_fin_four :
    Nontrivial (Fin 5) ∧ Nontrivial (Fin 4) ∧
      Function.Injective (Johnson.inclOpAdj (α := Fin 5) 2 3) ∧
      ¬ Function.Injective (Johnson.inclOpAdj (α := Fin 4) 2 3) := by
  refine ⟨inferInstance, inferInstance,
    Johnson.injective_inclOpAdj_of_le_add_le (by decide) (by simp), fun hinj ↦ ?_⟩
  have hker : Johnson.inclOpAdj (α := Fin 4) 2 3 finFourKerPairVec = 0 := by
    ext A
    rw [Johnson.inclOpAdj_apply, WithLp.ofLp_zero, Pi.zero_apply]
    have hsum_eq :
        ∑ S : Johnson.Slice (Fin 4) 2, (if S.val ⊆ A.val then finFourKerPairVec S else 0) =
        ((∑ S ∈ (univ : Finset (Fin 4)).powersetCard 2,
          if S ⊆ A.val then finFourKerPairInt S else 0 : ℤ) : ℝ) := by
      rw [Int.cast_sum]
      refine sum_bij (fun S _ ↦ S.val) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_ ?_
      · intro S _; exact mem_powersetCard.mpr ⟨subset_univ _, S.property⟩
      · intro S hS; rw [mem_powersetCard] at hS; exact ⟨⟨S, hS.2⟩, mem_univ _, rfl⟩
      · intro S _; by_cases hSA : S.val ⊆ A.val <;> simp [hSA, finFourKerPairVec]
    have hzero_int : ∀ B ∈ (univ : Finset (Fin 4)).powersetCard 3,
        (∑ S ∈ (univ : Finset (Fin 4)).powersetCard 2,
          if S ⊆ B then finFourKerPairInt S else 0) = 0 := by
      decide
    rw [hsum_eq, hzero_int A.val (mem_powersetCard.mpr ⟨subset_univ _, A.property⟩), Int.cast_zero]
  have h0 : finFourKerPairVec = 0 := hinj (hker.trans (map_zero _).symm)
  have hval := congrArg (fun v : Johnson.Space (Fin 4) 2 ↦ v ⟨{0, 1}, by decide⟩) h0
  simp only [finFourKerPairVec, WithLp.ofLp_zero, Pi.zero_apply] at hval
  norm_num [finFourKerPairInt] at hval

/-- Concrete `[Nontrivial]` rigidity and strict suboptimality witnesses on `Fin 7` (`t = 2, k = 3`,
`(2 + 1) * (3 - 2 + 1) = 6 < 7`): the trivial `2`-star `trivialIntersectingStar {0, 1} 3`
attains `5 = (7 - 2).choose (3 - 2)`, every extremal `3`-uniform `2`-intersecting family of size
`5` is a trivial `2`-star, and `akFirstFamily {0, 1, 2, 3} 2 3` is nontrivially `2`-intersecting
of size `4 < 5`. -/
theorem Finset.exists_wilsonRigidity_witnesses_fin_seven :
    let 𝒮₇ := Finset.trivialIntersectingStar ({0, 1} : Finset (Fin 7)) 3
    let 𝒜₇ := Finset.akFirstFamily ({0, 1, 2, 3} : Finset (Fin 7)) 2 3
    Nontrivial (Fin 7) ∧
      (𝒮₇ : Set (Finset (Fin 7))).Sized 3 ∧
      (𝒮₇ : Set (Finset (Fin 7))).IsTIntersecting 2 ∧
      #𝒮₇ = (Fintype.card (Fin 7) - 2).choose (3 - 2) ∧
      (∀ ℱ : Finset (Finset (Fin 7)),
        (ℱ : Set (Finset (Fin 7))).Sized 3 →
        (ℱ : Set (Finset (Fin 7))).IsTIntersecting 2 →
        #ℱ = (Fintype.card (Fin 7) - 2).choose (3 - 2) →
        ∃ T : Finset (Fin 7), #T = 2 ∧ ℱ = Finset.trivialIntersectingStar T 3) ∧
      (𝒜₇ : Set (Finset (Fin 7))).Sized 3 ∧
      𝒜₇.IsNontriviallyTIntersecting 2 ∧
      #𝒜₇ = 4 ∧
      #𝒜₇ < (Fintype.card (Fin 7) - 2).choose (3 - 2) := by
  dsimp only
  have hT : #({0, 1} : Finset (Fin 7)) = 2 := by decide
  have hX : #({0, 1, 2, 3} : Finset (Fin 7)) = 2 + 2 := by decide
  have hnt := Finset.isNontriviallyTIntersecting_akFirstFamily (t := 2) (k := 3)
    (by decide) (by decide) (by decide) hX
  have hcard_eq := Finset.card_akFirstFamily_add_choose_eq (t := 2) (k := 3) (by decide) hX
  rw [Fintype.card_fin] at hcard_eq
  have hcard_A7 : #(Finset.akFirstFamily ({0, 1, 2, 3} : Finset (Fin 7)) 2 3) = 4 := by
    have hchoose1 : (7 - 2 - 2).choose (3 - 2) = 3 := by decide
    have hchoose2 : (7 - 2).choose (3 - 2) = 5 := by decide
    have hchoose3 : (7 - 2 - 2).choose (3 - 2 - 1) = 1 := by decide
    omega
  refine ⟨inferInstance, Finset.sized_trivialIntersectingStar _ 3,
    Finset.isTriviallyTIntersecting_trivialIntersectingStar hT 3 |>.isTIntersecting,
    Finset.card_trivialIntersectingStar hT (by decide),
    fun ℱ hsz hint hcard ↦
      (Finset.card_eq_choose_sub_iff_exists_trivialIntersectingStar (by decide) (by decide)
        hsz hint).mp hcard,
    Finset.sized_akFirstFamily _ 2 3, hnt, hcard_A7, ?_⟩
  rw [hcard_A7, Fintype.card_fin]
  decide

/-- Concrete `[Nontrivial]` threshold-sharpness witness on `Fin 6` (`t = 2, k = 3`,
`6 = (2 + 1) * (3 - 2 + 1)`): `akFirstFamily {0, 1, 2, 3} 2 3` is `3`-sized, `2`-intersecting,
not trivially `2`-intersecting, attains `4 = (6 - 2).choose (3 - 2)`, and differs from every
`trivialIntersectingStar T 3` (`#T = 2`). -/
theorem Finset.exists_wilsonRigidity_threshold_sharpness_fin_six :
    let 𝒜₆ := Finset.akFirstFamily ({0, 1, 2, 3} : Finset (Fin 6)) 2 3
    Nontrivial (Fin 6) ∧
      Fintype.card (Fin 6) = (2 + 1) * (3 - 2 + 1) ∧
      (𝒜₆ : Set (Finset (Fin 6))).Sized 3 ∧
      (𝒜₆ : Set (Finset (Fin 6))).IsTIntersecting 2 ∧
      ¬ (𝒜₆ : Set (Finset (Fin 6))).IsTriviallyTIntersecting 2 ∧
      #𝒜₆ = (Fintype.card (Fin 6) - 2).choose (3 - 2) ∧
      ∀ T : Finset (Fin 6), #T = 2 → 𝒜₆ ≠ Finset.trivialIntersectingStar T 3 := by
  dsimp only
  have hX : #({0, 1, 2, 3} : Finset (Fin 6)) = 4 := by decide
  have hnt := Finset.isNontriviallyTIntersecting_akFirstFamily (t := 2) (k := 3)
    (by decide) (by decide) (by decide) hX
  have hcard : #(Finset.akFirstFamily ({0, 1, 2, 3} : Finset (Fin 6)) 2 3) =
      (Fintype.card (Fin 6) - 2).choose (3 - 2) :=
    (Finset.card_akFirstFamily_eq_choose_sub_iff (t := 2) (k := 3)
      (by decide) (by decide) hX).mpr (by decide)
  refine ⟨inferInstance, by decide, Finset.sized_akFirstFamily _ 2 3, hnt.isTIntersecting,
    hnt.not_isTriviallyTIntersecting, hcard, fun T hT hEq ↦ ?_⟩
  exact hnt.not_isTriviallyTIntersecting
    (hEq ▸ Finset.isTriviallyTIntersecting_trivialIntersectingStar hT 3)

end Witnesses

end
