module

public import PaperLib.Analysis.UnconditionalBasisRigidity.TsirelsonLower
public import PaperLib.Analysis.UnconditionalBasisRigidity.Equivalence

/-!
# Permutative Uniqueness of Unconditional Bases of `T^{(2)}` (BCLT Theorem 3.1)

Completes the Bourgain–Casazza–Lindenstrauss–Tzafriri proof that every normalized unconditional
Schauder basis `u` of `TsirelsonConvexified 𝕜 2` is permutatively equivalent to the canonical
basis `TsirelsonConvexified.unconditionalBasis 𝕜 2` along `permEquiv u hu`:
1. **Gap-`ℓ_1` Theorem** (`gap_l1_bound`): any interval `[N, M)` across which
   `N ≤ π n → M ≤ m n` is uniformly equivalent to `ℓ_1` in `T`.
2. **Upper Bound** (`bclt_two_upper_bound`): 4-piece decomposition of the left-truncated square
   function using column sums, `left_supported_matrix_bound`, `blockSeq`, `tENorm_block_sum_le`,
   `tENorm_universal_pullback_le`, and `tENorm_lump_le`.
3. **Main Theorem** (`bclt_two_hasPermutativelyUniqueUnconditionalBasis_aux`): wires the two-sided
   norm bounds through `isEquivalent_iff_exists_norm_sum_bounds` to
   `NormedSpace.HasPermutativelyUniqueUnconditionalBasis ℕ 𝕜 (TsirelsonConvexified 𝕜 2)`.
-/

public section

open Filter Function Set
open scoped BigOperators ENNReal NNReal

namespace Tsirelson

section UniqueBasis

variable {𝕜 : Type*} [RCLike 𝕜]

/-! ### Part 1: Gap-`ℓ_1` Theorem -/

private lemma sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (t : ι → Finset α) {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ s.biUnion t, f a ≤ ∑ i ∈ s, ∑ a ∈ t i, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have h1 := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
    have hnn : 0 ≤ ∑ a ∈ t i ∩ s.biUnion t, f a := Finset.sum_nonneg fun a _ ↦ hf a
    linarith

private lemma sum_le_two_mul_tNorm_of_card_le {S : Finset ℕ} {y : ℕ → ℝ}
    (hy : ∀ j, 0 ≤ y j) (hS : ∀ j ∈ S, S.card ≤ j) :
    ∑ j ∈ S, y j ≤ 2 * tNorm (Tsirelson.restrict S y) := by
  classical
  by_cases hne : S.Nonempty
  · let k := S.card
    have hk1 : 1 ≤ k := Finset.Nonempty.card_pos hne
    let emb : Fin k ↪o ℕ := S.orderEmbOfFin rfl
    let E : Fin k → Finset ℕ := fun i ↦ {emb i}
    let f : Fin k → ℕ → ℝ := fun i n ↦ if n = emb i then 1 else 0
    have hE_adm : IsAdmissible E :=
      (isAdmissible_iff E).2 ⟨hk1, fun i ↦ Finset.singleton_nonempty _,
        fun i n hn ↦ by
          rw [Finset.mem_singleton.1 hn]
          exact hS _ (Finset.orderEmbOfFin_mem S rfl i),
        fun hij a ha b hb ↦ by
          rw [Finset.mem_singleton.1 ha, Finset.mem_singleton.1 hb]
          exact emb.strictMono hij⟩
    have hfK (i : Fin k) : KPlus (f i) (E i) :=
      KPlus.single (emb i) (hk1.trans (hS _ (Finset.orderEmbOfFin_mem S rfl i)))
    have havg := KPlus.avg hE_adm hfK
    have hU : Finset.univ.biUnion E = S := by
      ext n; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, E, Finset.mem_singleton]
      constructor
      · rintro ⟨i, rfl⟩; exact Finset.orderEmbOfFin_mem S rfl i
      · intro hn
        have : n ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hn
        obtain ⟨i, hi⟩ := this
        exact ⟨i, hi.symm⟩
    have hval (n : ℕ) (hn : n ∈ S) : (1 / 2 : ℝ) * ∑ i : Fin k, f i n = 1 / 2 := by
      have : n ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hn
      obtain ⟨i₀, rfl⟩ := this
      rw [Finset.sum_eq_single i₀]
      · simp [f]
      · intro i _ hine; simp [f, emb.injective.ne hine.symm]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    have hpair := havg.sum_mul_le_tNorm (x := Tsirelson.restrict S y) (tENorm_restrict_lt_top S y)
    rw [hU] at hpair
    have hlhs : ∑ j ∈ S, ((1 / 2 : ℝ) * ∑ i : Fin k, f i j) * |Tsirelson.restrict S y j| =
        (1 / 2 : ℝ) * ∑ j ∈ S, y j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [hval j hj]
      simp only [restrict_apply, hj, ↓reduceIte, abs_of_nonneg (hy j)]
    rw [hlhs] at hpair
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.sum_empty]
    exact mul_nonneg (by norm_num) (tNorm_nonneg _)

/-- **Gap-`ℓ_1` Theorem**: if `1 ≤ N ≤ M` and every index `n` with `N ≤ permEquiv u hu n` has
`M ≤ medianIdx u hu n`, then `[N, M)` is uniformly equivalent to `ℓ_1` in `T`. -/
theorem gap_l1_bound
    (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonConvexified 𝕜 2))
    (hu : u.IsNormalized) {N M : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M)
    (hgap : ∀ n, N ≤ permEquiv u hu n → M ≤ medianIdx u hu n)
    {y : ℕ → ℝ} (hy : ∀ j, 0 ≤ y j) :
    ∑ j ∈ Finset.Ico N M, y j ≤
      (2 * (Nat.ceil (2 * (u.nnNormProjBound : ℝ)) : ℝ) +
        106266624 * (u.nnNormProjBound : ℝ) ^ 6) *
        tNorm (Tsirelson.restrict (Finset.Ico N M) y) := by
  classical
  set π := permEquiv u hu
  set m := medianIdx u hu
  set K : ℝ := (u.nnNormProjBound : ℝ)
  have hK1 : 1 ≤ K := one_le_nnnormProjBound u
  let e (j : ℕ) : TsirelsonConvexified 𝕜 2 := TsirelsonConvexified.basisVec 𝕜 2 j
  let A0 : Finset ℕ := (Finset.range N).image π.symm
  have hA0_card : A0.card = N := by
    rw [Finset.card_image_of_injective _ π.symm.injective, Finset.card_range]
  let w (j : ℕ) : TsirelsonConvexified 𝕜 2 := e j - u.proj A0 (e j)
  let J_A : Finset ℕ := (Finset.Ico N M).filter fun j ↦ ‖w j‖ < 1 / 2
  let J_B : Finset ℕ := (Finset.Ico N M).filter fun j ↦ ¬ ‖w j‖ < 1 / 2
  have hsplit : ∑ j ∈ Finset.Ico N M, y j = ∑ j ∈ J_A, y j + ∑ j ∈ J_B, y j :=
    (Finset.sum_filter_add_sum_filter_not (Finset.Ico N M) (fun j ↦ ‖w j‖ < 1 / 2) y).symm
  -- Part A: `J_A` has cardinality `≤ ⌈2 * K⌉ * N` inside `[N, ∞)`.
  set D : ℕ := Nat.ceil (2 * K)
  have hD_pos : 1 ≤ D := Nat.one_le_iff_ne_zero.2 fun h0 ↦ by
    have hle : 2 * K ≤ (D : ℝ) := Nat.le_ceil _
    rw [h0, Nat.cast_zero] at hle; linarith
  have hJA_card : J_A.card ≤ D * N := by
    have hhalf (j : ℕ) (hj : j ∈ J_A) : (1 / 2 : ℝ) ≤ ∑ n ∈ A0, biorthWeight u n j := by
      have hwlt : ‖w j‖ < 1 / 2 := (Finset.mem_filter.1 hj).2
      have hcoord_diff : ‖(1 : 𝕜) - (u.proj A0 (e j)) j‖ < 1 / 2 := by
        have h1 : (w j) j = (1 : 𝕜) - (u.proj A0 (e j)) j := by
          simp [w, e, TsirelsonConvexified.basisVec_apply]
        rw [← h1]
        exact (TsirelsonConvexified.coord_norm_le_norm (w j) j).trans_lt hwlt
      have hproj_ge : (1 / 2 : ℝ) ≤ ‖(u.proj A0 (e j)) j‖ := by
        have htri : ‖(1 : 𝕜)‖ - ‖(u.proj A0 (e j)) j‖ ≤ ‖(1 : 𝕜) - (u.proj A0 (e j)) j‖ :=
          norm_sub_norm_le _ _
        rw [norm_one] at htri
        linarith
      have hproj_le : ‖(u.proj A0 (e j)) j‖ ≤ ∑ n ∈ A0, biorthWeight u n j := by
        simp only [GeneralSchauderBasis.proj_apply, TsirelsonConvexified.finset_sum_apply,
          TsirelsonConvexified.smul_apply]
        calc ‖∑ n ∈ A0, u.coord n (e j) * u n j‖
            ≤ ∑ n ∈ A0, ‖u.coord n (e j) * u n j‖ := norm_sum_le A0 _
          _ = ∑ n ∈ A0, biorthWeight u n j :=
              Finset.sum_congr rfl fun n _ ↦ by rw [norm_mul, mul_comm]; rfl
      exact hproj_ge.trans hproj_le
    have hreal : (J_A.card : ℝ) ≤ 2 * K * (N : ℝ) := by
      have h1 : (1 / 2 : ℝ) * (J_A.card : ℝ) ≤ (N : ℝ) * K := by
        calc (1 / 2 : ℝ) * (J_A.card : ℝ)
            = ∑ _j ∈ J_A, (1 / 2 : ℝ) := by simp [mul_comm]
          _ ≤ ∑ j ∈ J_A, ∑ n ∈ A0, biorthWeight u n j := Finset.sum_le_sum hhalf
          _ = ∑ n ∈ A0, ∑ j ∈ J_A, biorthWeight u n j := Finset.sum_comm
          _ ≤ ∑ _n ∈ A0, K := Finset.sum_le_sum fun n _ ↦ sum_biorthWeight_row_le u hu n J_A
          _ = (N : ℝ) * K := by simp [hA0_card]
      linarith
    have hnat : (J_A.card : ℝ) ≤ ((D * N : ℕ) : ℝ) := by
      push_cast
      exact hreal.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg N))
    exact_mod_cast hnat
  have hpartA :
      ∑ j ∈ J_A, y j ≤ 2 * (D : ℝ) * tNorm (Tsirelson.restrict (Finset.Ico N M) y) := by
    let eqv : Fin J_A.card ≃ J_A := (Fintype.equivFinOfCardEq (by simp)).symm
    let S_r (r : Fin D) : Finset ℕ :=
      (Finset.univ.filter fun t : Fin J_A.card ↦ t.val / N = r.val).image fun t ↦ (eqv t).val
    have hJA_sub : J_A ⊆ Finset.univ.biUnion S_r := by
      intro j hj
      let t : Fin J_A.card := eqv.symm ⟨j, hj⟩
      have hr : t.val / N < D :=
        Nat.div_lt_of_lt_mul (lt_of_lt_of_le t.isLt (by rw [mul_comm]; exact hJA_card))
      refine Finset.mem_biUnion.2 ⟨⟨t.val / N, hr⟩, Finset.mem_univ _, ?_⟩
      exact Finset.mem_image.2 ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ t, rfl⟩, by simp [t]⟩
    have hSr_sub (r : Fin D) : S_r r ⊆ Finset.Ico N M := fun j hj ↦ by
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.1 hj
      exact (Finset.mem_filter.1 (eqv t).property).1
    have hSr_card (r : Fin D) : (S_r r).card ≤ N := by
      have h1 : (S_r r).card ≤ (Finset.univ.filter fun t : Fin J_A.card ↦ t.val / N = r.val).card :=
        Finset.card_image_le
      have h2 : (Finset.univ.filter fun t : Fin J_A.card ↦ t.val / N = r.val).card ≤
          (Finset.range N).card :=
        Finset.card_le_card_of_injOn (fun t : Fin J_A.card ↦ t.val % N)
          (fun t _ ↦ Finset.mem_range.2 (Nat.mod_lt t.val (by omega)))
          (fun t₁ ht₁ t₂ ht₂ hmod ↦ by
            dsimp only at hmod
            have hd1 : t₁.val / N = r.val := (Finset.mem_filter.1 ht₁).2
            have hd2 : t₂.val / N = r.val := (Finset.mem_filter.1 ht₂).2
            ext
            rw [← Nat.div_add_mod t₁.val N, ← Nat.div_add_mod t₂.val N, hd1, hd2, hmod])
      simpa using h1.trans h2
    have hSr_bound (r : Fin D) :
        ∑ j ∈ S_r r, y j ≤ 2 * tNorm (Tsirelson.restrict (Finset.Ico N M) y) := by
      have h1 := sum_le_two_mul_tNorm_of_card_le hy fun j hj ↦
        (hSr_card r).trans (Finset.mem_Ico.1 (hSr_sub r hj)).1
      have h2 : tNorm (Tsirelson.restrict (S_r r) y) ≤
          tNorm (Tsirelson.restrict (Finset.Ico N M) y) :=
        tNorm_mono (tENorm_restrict_lt_top _ _) fun j ↦ by
          simp only [restrict_apply]
          by_cases h1j : j ∈ S_r r
          · simp [h1j, hSr_sub r h1j]
          · simp [h1j]
      linarith
    calc ∑ j ∈ J_A, y j
        ≤ ∑ j ∈ Finset.univ.biUnion S_r, y j :=
          Finset.sum_le_sum_of_subset_of_nonneg hJA_sub fun j _ _ ↦ hy j
      _ ≤ ∑ r : Fin D, ∑ j ∈ S_r r, y j := sum_biUnion_le_of_nonneg Finset.univ S_r hy
      _ ≤ ∑ _r : Fin D, (2 * tNorm (Tsirelson.restrict (Finset.Ico N M) y)) :=
          Finset.sum_le_sum fun r _ ↦ hSr_bound r
      _ = 2 * (D : ℝ) * tNorm (Tsirelson.restrict (Finset.Ico N M) y) := by simp; ring
  -- Part B: `J_B` — approximate `e j - u.proj A0 (e j)` by `u.proj A1 (e j)` supported in `[M, ∞)`.
  have hpartB :
      ∑ j ∈ J_B, y j ≤ 106266624 * K ^ 6 * tNorm (Tsirelson.restrict (Finset.Ico N M) y) := by
    by_cases hJB : J_B.Nonempty
    · have hexF (j : J_B) : ∃ F_j : Finset ℕ, ∀ F : Finset ℕ, F_j ⊆ F →
          ‖u.proj F (e j.val) - e j.val‖ < 1 / 4 := by
        have ht := Metric.tendsto_nhds.1 (u.expansion (e j.val)) (1 / 4) (by norm_num)
        obtain ⟨F_j, hFj⟩ := Filter.eventually_atTop.1 ht
        refine ⟨F_j, fun F hF ↦ ?_⟩
        simpa [dist_eq_norm, GeneralSchauderBasis.proj_apply] using hFj F hF
      choose F_sub hF_sub using hexF
      let F : Finset ℕ := A0 ∪ Finset.univ.biUnion F_sub
      let A1 : Finset ℕ := F \ A0
      have hA1_m (n : ℕ) (hn : n ∈ A1) : M ≤ m n := by
        have hnotA0 : n ∉ A0 := (Finset.mem_sdiff.1 hn).2
        have hN_le : N ≤ π n := by
          by_contra hlt; push Not at hlt
          exact hnotA0 (Finset.mem_image.2 ⟨π n, Finset.mem_range.2 hlt, by simp⟩)
        exact hgap n hN_le
      have hA1_norm (j : J_B) : (1 / 4 : ℝ) ≤ ‖u.proj A1 (e j.val)‖ := by
        have hFsub : F_sub j ⊆ F :=
          (Finset.subset_biUnion_of_mem F_sub (Finset.mem_univ j)).trans Finset.subset_union_right
        have hlt := hF_sub j F hFsub
        have hsplitF : u.proj F (e j.val) = u.proj A0 (e j.val) + u.proj A1 (e j.val) := by
          simp only [GeneralSchauderBasis.proj_apply]
          have hdisj : Disjoint A0 A1 := Finset.disjoint_sdiff
          have hunion : A0 ∪ A1 = F := Finset.union_sdiff_of_subset Finset.subset_union_left
          rw [← hunion, Finset.sum_union hdisj]
        have hdiff : w j.val - u.proj A1 (e j.val) = -(u.proj F (e j.val) - e j.val) := by
          simp only [w, hsplitF]; abel
        have hw_ge : (1 / 2 : ℝ) ≤ ‖w j.val‖ := not_lt.1 (Finset.mem_filter.1 j.property).2
        have htri : ‖w j.val‖ - ‖u.proj A1 (e j.val)‖ ≤ ‖w j.val - u.proj A1 (e j.val)‖ :=
          norm_sub_norm_le _ _
        rw [hdiff, norm_neg] at htri
        linarith
      let v (j k : ℕ) : ℝ :=
        ∑ n ∈ A1, if m n ≤ k then ‖u.coord n (e j)‖ ^ 2 * ‖u n k‖ ^ 2 else 0
      have hv_nn (j k : ℕ) : 0 ≤ v j k :=
        Finset.sum_nonneg fun n _ ↦ by split_ifs <;> positivity
      have hv_supp (j k : ℕ) (hk : k < M) : v j k = 0 :=
        Finset.sum_eq_zero fun n hn ↦ by
          have hMle := hA1_m n hn
          simp [show ¬ m n ≤ k by omega]
      have hv_fin (j : ℕ) : tENorm (v j) < ⊤ := by
        refine lt_of_le_of_lt (tENorm_mono fun k ↦ ?_)
          (tENorm_sqFunc_lt_top u A1 (fun n ↦ u.coord n (e j)))
        rw [abs_of_nonneg (hv_nn j k),
          abs_of_nonneg (Finset.sum_nonneg fun n _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))]
        exact Finset.sum_le_sum fun n _ ↦ by
          split_ifs <;> [exact le_rfl; exact mul_nonneg (sq_nonneg _) (sq_nonneg _)]
      have hv_lb (j : J_B) : (1 : ℝ) / (16 * 138368 * K ^ 2) ≤ tNorm (v j.val) := by
        have hrt := norm_sq_le_tNorm_rightTail u hu A1 (fun n ↦ u.coord n (e j.val))
        have hsq : (1 / 16 : ℝ) ≤ ‖∑ n ∈ A1, u.coord n (e j.val) • u n‖ ^ 2 := by
          have h1 := pow_le_pow_left₀ (by norm_num) (hA1_norm j) 2
          have h2 : (1 / 16 : ℝ) ≤ (1 / 4 : ℝ) ^ 2 := by norm_num
          simpa [GeneralSchauderBasis.proj_apply] using h2.trans h1
        have hpos : (0 : ℝ) < 16 * 138368 * K ^ 2 := by positivity
        rw [div_le_iff₀' hpos]
        linarith
      -- Rademacher average over `δ : J_B → Bool`.
      let xδ (δ : J_B → Bool) : TsirelsonConvexified 𝕜 2 :=
        ∑ j : J_B, (((boolSgn (δ j) * Real.sqrt (y j.val) : ℝ) : 𝕜)) • e j.val
      have hxδ_norm (δ : J_B → Bool) :
          ‖xδ δ‖ ^ 2 = tNorm (Tsirelson.restrict J_B y) := by
        rw [norm_sq_eq_tNorm]
        congr 1; ext k
        have hcoord : xδ δ k = if hk : k ∈ J_B then
            (((boolSgn (δ ⟨k, hk⟩) * Real.sqrt (y k) : ℝ) : 𝕜)) else 0 := by
          simp only [xδ, TsirelsonConvexified.finset_sum_apply, TsirelsonConvexified.smul_apply,
            e, TsirelsonConvexified.basisVec_apply, Pi.single_apply]
          by_cases hk : k ∈ J_B
          · simp only [hk, ↓reduceDIte]
            rw [Finset.sum_eq_single ⟨k, hk⟩]
            · simp
            · intro j _ hne
              have hne' : k ≠ j.val := fun h ↦ hne (Subtype.ext h.symm)
              simp [hne']
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp only [hk, ↓reduceDIte]
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            have hne' : k ≠ j.val := fun h ↦ hk (h ▸ j.property)
            simp [hne']
        rw [hcoord, restrict_apply]
        by_cases hk : k ∈ J_B
        · simp only [hk, ↓reduceDIte, ↓reduceIte, RCLike.norm_ofReal, sq_abs, mul_pow,
            Real.sq_sqrt (hy k)]
          rw [sq, boolSgn_sq, one_mul]
        · simp [hk]
      let Sδ (δ : J_B → Bool) (k : ℕ) : ℝ :=
        ∑ n ∈ A1, if m n ≤ k then ‖u.coord n (xδ δ)‖ ^ 2 * ‖u n k‖ ^ 2 else 0
      have hSδ_fin (δ : J_B → Bool) : tENorm (Sδ δ) < ⊤ := by
        refine lt_of_le_of_lt (tENorm_mono fun k ↦ ?_)
          (tENorm_sqFunc_lt_top u A1 (fun n ↦ u.coord n (xδ δ)))
        rw [abs_of_nonneg (Finset.sum_nonneg fun n _ ↦ by split_ifs <;> positivity),
          abs_of_nonneg (Finset.sum_nonneg fun n _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))]
        exact Finset.sum_le_sum fun n _ ↦ by
          split_ifs <;> [exact le_rfl; exact mul_nonneg (sq_nonneg _) (sq_nonneg _)]
      have hSδ_norm (δ : J_B → Bool) :
          tNorm (Sδ δ) ≤ 4 * K ^ 4 * tNorm (Tsirelson.restrict J_B y) := by
        have h1 : tNorm (Sδ δ) ≤
            tNorm (fun k ↦ ∑ n ∈ A1, ‖u.coord n (xδ δ)‖ ^ 2 * ‖u n k‖ ^ 2) :=
          tNorm_mono (tENorm_sqFunc_lt_top u A1 _) fun k ↦ by
            rw [abs_of_nonneg (Finset.sum_nonneg fun n _ ↦ by split_ifs <;> positivity),
              abs_of_nonneg (Finset.sum_nonneg fun n _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))]
            exact Finset.sum_le_sum fun n _ ↦ by
              split_ifs <;> [exact le_rfl; exact mul_nonneg (sq_nonneg _) (sq_nonneg _)]
        have h2 := tNorm_sqFunc_le u A1 (fun n ↦ u.coord n (xδ δ))
        have hproj_norm : ‖∑ n ∈ A1, u.coord n (xδ δ) • u n‖ ^ 2 ≤
            K ^ 2 * tNorm (Tsirelson.restrict J_B y) := by
          have hp := (u.proj A1).le_of_opNorm_le (u.norm_proj_le_nnNormProjBound A1) (xδ δ)
          have hsq := pow_le_pow_left₀ (norm_nonneg _) hp 2
          rw [mul_pow, hxδ_norm δ] at hsq
          simpa [GeneralSchauderBasis.proj_apply] using hsq
        calc tNorm (Sδ δ)
            ≤ (2 * K) ^ 2 * ‖∑ n ∈ A1, u.coord n (xδ δ) • u n‖ ^ 2 := h1.trans h2
          _ ≤ (2 * K) ^ 2 * (K ^ 2 * tNorm (Tsirelson.restrict J_B y)) :=
              mul_le_mul_of_nonneg_left hproj_norm (by positivity)
          _ = 4 * K ^ 4 * tNorm (Tsirelson.restrict J_B y) := by ring
      let cardB : ℕ := Fintype.card (J_B → Bool)
      have hcardB_pos : (0 : ℝ) < (cardB : ℝ) := by
        exact_mod_cast Fintype.card_pos (α := J_B → Bool)
      have havg_eq (k : ℕ) :
          ∑ j ∈ J_B, y j * v j k = (cardB : ℝ)⁻¹ * ∑ δ : J_B → Bool, Sδ δ k := by
        have hrad (n : ℕ) :
            (cardB : ℝ)⁻¹ * ∑ δ : J_B → Bool, ‖u.coord n (xδ δ)‖ ^ 2 =
              ∑ j ∈ J_B, y j * ‖u.coord n (e j)‖ ^ 2 := by
          have hcoord_eq (δ : J_B → Bool) :
              u.coord n (xδ δ) = ∑ j : J_B, (boolSgn (δ j) : 𝕜) *
                (((Real.sqrt (y j.val) : ℝ) : 𝕜) * u.coord n (e j.val)) := by
            simp only [xδ, map_sum, map_smul, smul_eq_mul, RCLike.ofReal_mul, mul_assoc]
          have h2m := radAvg_norm_sq_eq J_B
            (fun j : J_B ↦ ((Real.sqrt (y j.val) : ℝ) : 𝕜) * u.coord n (e j.val))
          rw [radAvg_def, div_eq_inv_mul] at h2m
          calc (cardB : ℝ)⁻¹ * ∑ δ : J_B → Bool, ‖u.coord n (xδ δ)‖ ^ 2
              = (cardB : ℝ)⁻¹ * ∑ δ : J_B → Bool,
                  ‖∑ j : J_B, (boolSgn (δ j) : 𝕜) *
                    (((Real.sqrt (y j.val) : ℝ) : 𝕜) * u.coord n (e j.val))‖ ^ 2 := by
                congr 1; exact Finset.sum_congr rfl fun δ _ ↦ by rw [hcoord_eq δ]
            _ = ∑ j : J_B, ‖((Real.sqrt (y j.val) : ℝ) : 𝕜) * u.coord n (e j.val)‖ ^ 2 := h2m
            _ = ∑ j ∈ J_B, y j * ‖u.coord n (e j)‖ ^ 2 := by
                rw [← Finset.sum_coe_sort J_B]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [norm_mul, mul_pow, RCLike.norm_ofReal, sq_abs, Real.sq_sqrt (hy j.val)]
        symm
        calc (cardB : ℝ)⁻¹ * ∑ δ : J_B → Bool, Sδ δ k
            = (cardB : ℝ)⁻¹ * ∑ n ∈ A1, ∑ δ : J_B → Bool,
                (if m n ≤ k then ‖u.coord n (xδ δ)‖ ^ 2 * ‖u n k‖ ^ 2 else 0) := by
              congr 1; exact Finset.sum_comm
          _ = ∑ n ∈ A1, if m n ≤ k then
                ((cardB : ℝ)⁻¹ * ∑ δ : J_B → Bool, ‖u.coord n (xδ δ)‖ ^ 2) * ‖u n k‖ ^ 2
              else 0 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun n _ ↦ ?_
              split_ifs
              · rw [← Finset.sum_mul, mul_assoc]
              · simp
          _ = ∑ n ∈ A1, ∑ j ∈ J_B,
                y j * (if m n ≤ k then ‖u.coord n (e j)‖ ^ 2 * ‖u n k‖ ^ 2 else 0) := by
              refine Finset.sum_congr rfl fun n _ ↦ ?_
              rw [hrad n]
              split_ifs
              · rw [Finset.sum_mul]
                exact Finset.sum_congr rfl fun j _ ↦ by ring
              · simp
          _ = ∑ j ∈ J_B, y j * v j k := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum A1 _ _).symm
      have hsum_v_norm :
          tNorm (fun k ↦ ∑ j ∈ J_B, y j * v j k) ≤
            4 * K ^ 4 * tNorm (Tsirelson.restrict J_B y) := by
        have hEq : (fun k ↦ ∑ j ∈ J_B, y j * v j k) =
            (cardB : ℝ)⁻¹ • fun k ↦ ∑ δ : J_B → Bool, Sδ δ k := funext havg_eq
        rw [hEq, tNorm_smul, abs_of_pos (inv_pos.2 hcardB_pos)]
        calc (cardB : ℝ)⁻¹ * tNorm (fun k ↦ ∑ δ : J_B → Bool, Sδ δ k)
            ≤ (cardB : ℝ)⁻¹ * ∑ δ : J_B → Bool, tNorm (Sδ δ) :=
              mul_le_mul_of_nonneg_left
                (tNorm_finset_sum_le Finset.univ fun δ _ ↦ hSδ_fin δ)
                (inv_nonneg.2 hcardB_pos.le)
          _ ≤ (cardB : ℝ)⁻¹ * ∑ _δ : J_B → Bool,
                (4 * K ^ 4 * tNorm (Tsirelson.restrict J_B y)) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun δ _ ↦ hSδ_norm δ)
                (inv_nonneg.2 hcardB_pos.le)
          _ = 4 * K ^ 4 * tNorm (Tsirelson.restrict J_B y) := by
              simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, cardB]
              exact inv_mul_cancel_left₀ hcardB_pos.ne' _
      -- Apply `sum_tENorm_le_twelve_mul_tENorm_sum` at `M` (`J_B.card ≤ M`).
      have hM1 : 1 ≤ M := hN.trans hNM
      have hJB_le_M : J_B.card ≤ M := by
        calc J_B.card ≤ (Finset.Ico N M).card := Finset.card_le_card (Finset.filter_subset _ _)
          _ = M - N := Nat.card_Ico N M
          _ ≤ M := Nat.sub_le M N
      let eqvB : Fin J_B.card ≃ J_B := (Fintype.equivFinOfCardEq (by simp)).symm
      let Y (r : Fin M) (k : ℕ) : ℝ :=
        if hr : r.val < J_B.card then y (eqvB ⟨r.val, hr⟩).val * v (eqvB ⟨r.val, hr⟩).val k else 0
      have hY_nn (r : Fin M) (k : ℕ) : 0 ≤ Y r k := by
        simp only [Y]; split_ifs with hr
        · exact mul_nonneg (hy _) (hv_nn _ k)
        · exact le_rfl
      have hY_supp (r : Fin M) (k : ℕ) (hk : k < M) : Y r k = 0 := by
        simp only [Y]; split_ifs with hr
        · rw [hv_supp _ k hk, mul_zero]
        · rfl
      have hY_sum (k : ℕ) : ∑ r : Fin M, Y r k = ∑ j ∈ J_B, y j * v j k := by
        have h1 : ∑ r : Fin M, Y r k = ∑ i : Fin J_B.card, y (eqvB i).val * v (eqvB i).val k := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin M ↦ r.val < J_B.card)]
          have h0 : ∑ r ∈ Finset.univ.filter (fun r : Fin M ↦ ¬ r.val < J_B.card), Y r k = 0 :=
            Finset.sum_eq_zero fun r hr ↦ by simp [Y, (Finset.mem_filter.1 hr).2]
          rw [h0, add_zero]
          refine Finset.sum_bij (fun r hr ↦ ⟨r.val, (Finset.mem_filter.1 hr).2⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun r₁ _ r₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
            (fun i _ ↦ ⟨⟨i.val, lt_of_lt_of_le i.isLt hJB_le_M⟩,
              Finset.mem_filter.2 ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩)
            (fun r hr ↦ by simp [Y, (Finset.mem_filter.1 hr).2])
        rw [h1, Equiv.sum_comp eqvB (fun j : J_B ↦ y j.val * v j.val k)]
        exact Finset.sum_coe_sort J_B (fun j ↦ y j * v j k)
      have hY_tENorm : ∑ r : Fin M, tENorm (Y r) =
          ∑ j ∈ J_B, ENNReal.ofReal (y j * tNorm (v j)) := by
        have h1 : ∑ r : Fin M, tENorm (Y r) =
            ∑ i : Fin J_B.card, tENorm (y (eqvB i).val • v (eqvB i).val) := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin M ↦ r.val < J_B.card)]
          have h0 : ∑ r ∈ Finset.univ.filter (fun r : Fin M ↦ ¬ r.val < J_B.card),
              tENorm (Y r) = 0 := Finset.sum_eq_zero fun r hr ↦ by
            have hYr : Y r = 0 := funext fun k ↦ by simp [Y, (Finset.mem_filter.1 hr).2]
            rw [hYr, tENorm_zero]
          rw [h0, add_zero]
          refine Finset.sum_bij (fun r hr ↦ ⟨r.val, (Finset.mem_filter.1 hr).2⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun r₁ _ r₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
            (fun i _ ↦ ⟨⟨i.val, lt_of_lt_of_le i.isLt hJB_le_M⟩,
              Finset.mem_filter.2 ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩)
            (fun r hr ↦ by
              congr 1; ext k; simp [Y, (Finset.mem_filter.1 hr).2])
        rw [h1, Equiv.sum_comp eqvB (fun j : J_B ↦ tENorm (y j.val • v j.val)),
          Finset.sum_coe_sort J_B (fun j ↦ tENorm (y j • v j))]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [show tENorm (y j • v j) = ‖y j‖ₑ * tENorm (v j) from convexENorm_smul (p := 1) _ _,
          ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (hy j),
          ← ENNReal.ofReal_toReal (hv_fin j).ne, ← ENNReal.ofReal_mul (hy j)]
        rfl
      have h12 := sum_tENorm_le_twelve_mul_tENorm_sum hM1 hY_nn hY_supp
      have hsum_v_fin : tENorm (fun k ↦ ∑ j ∈ J_B, y j * v j k) < ⊤ := by
        refine lt_of_le_of_lt (tENorm_finset_sum_le J_B fun j k ↦ y j * v j k) ?_
        refine ENNReal.sum_lt_top.2 fun j _ ↦ ?_
        change tENorm (y j • v j) < ⊤
        rw [show tENorm (y j • v j) = ‖y j‖ₑ * tENorm (v j) from convexENorm_smul (p := 1) _ _]
        exact ENNReal.mul_lt_top eNorm_lt_top (hv_fin j)
      have h12_real : ∑ j ∈ J_B, y j * tNorm (v j) ≤
          12 * tNorm (fun k ↦ ∑ j ∈ J_B, y j * v j k) := by
        rw [hY_tENorm, ← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ mul_nonneg (hy j) (tNorm_nonneg _),
          show (fun k ↦ ∑ r : Fin M, Y r k) = fun k ↦ ∑ j ∈ J_B, y j * v j k from funext hY_sum,
          ← ENNReal.ofReal_toReal hsum_v_fin.ne,
          show (12 : ℝ≥0∞) = ENNReal.ofReal 12 by norm_num,
          ← ENNReal.ofReal_mul (by norm_num)] at h12
        exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num) (tNorm_nonneg _))).1 h12
      have hJB_le_tNorm : tNorm (Tsirelson.restrict J_B y) ≤
          tNorm (Tsirelson.restrict (Finset.Ico N M) y) :=
        tNorm_mono (tENorm_restrict_lt_top _ _) fun j ↦ by
          simp only [restrict_apply]
          by_cases h1 : j ∈ J_B
          · simp [h1, (Finset.mem_filter.1 h1).1]
          · simp [h1]
      have hsum_lb : (1 / (16 * 138368 * K ^ 2)) * ∑ j ∈ J_B, y j ≤
          ∑ j ∈ J_B, y j * tNorm (v j) := by
        rw [Finset.mul_sum, ← Finset.sum_coe_sort J_B, ← Finset.sum_coe_sort J_B]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (hv_lb j) (hy j.val)
      have hcomb : (1 / (16 * 138368 * K ^ 2)) * ∑ j ∈ J_B, y j ≤
          48 * K ^ 4 * tNorm (Tsirelson.restrict (Finset.Ico N M) y) := by
        calc (1 / (16 * 138368 * K ^ 2)) * ∑ j ∈ J_B, y j
            ≤ 12 * tNorm (fun k ↦ ∑ j ∈ J_B, y j * v j k) := hsum_lb.trans h12_real
          _ ≤ 12 * (4 * K ^ 4 * tNorm (Tsirelson.restrict J_B y)) :=
              mul_le_mul_of_nonneg_left hsum_v_norm (by norm_num)
          _ ≤ 12 * (4 * K ^ 4 * tNorm (Tsirelson.restrict (Finset.Ico N M) y)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hJB_le_tNorm (by positivity)) (by norm_num)
          _ = 48 * K ^ 4 * tNorm (Tsirelson.restrict (Finset.Ico N M) y) := by ring
      have hpos : (0 : ℝ) < 16 * 138368 * K ^ 2 := by positivity
      have hmul := mul_le_mul_of_nonneg_left hcomb hpos.le
      have hcancel : (16 * 138368 * K ^ 2) * ((1 / (16 * 138368 * K ^ 2)) * ∑ j ∈ J_B, y j) =
          ∑ j ∈ J_B, y j := by field_simp [hpos.ne']
      rw [hcancel] at hmul
      calc ∑ j ∈ J_B, y j
          ≤ (16 * 138368 * K ^ 2) * (48 * K ^ 4 * tNorm (Tsirelson.restrict (Finset.Ico N M) y)) :=
            hmul
        _ = 106266624 * K ^ 6 * tNorm (Tsirelson.restrict (Finset.Ico N M) y) := by ring
    · rw [Finset.not_nonempty_iff_eq_empty.1 hJB, Finset.sum_empty]
      exact mul_nonneg (by positivity) (tNorm_nonneg _)
  linarith

/-! ### Part 2: Block Sequence and BCLT Upper Bound -/

/-- Recursive block endpoints `p 0 = 1`, `p (r + 1) = max (2 * p r) (medianIdx (π⁻¹ (p r)) + 1)`. -/
noncomputable def blockSeq
    (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonConvexified 𝕜 2))
    (hu : u.IsNormalized) : ℕ → ℕ
  | 0 => 1
  | r + 1 =>
    max (2 * blockSeq u hu r) (medianIdx u hu ((permEquiv u hu).symm (blockSeq u hu r)) + 1)

private lemma blockSeq_ge_two_pow
    (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonConvexified 𝕜 2))
    (hu : u.IsNormalized) (r : ℕ) : 2 ^ r ≤ blockSeq u hu r := by
  induction r with
  | zero => simp [blockSeq]
  | succ r ih =>
    have h1 : 2 * blockSeq u hu r ≤ blockSeq u hu (r + 1) := le_max_left _ _
    have h2 : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
    omega

private lemma blockSeq_strictMono
    (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonConvexified 𝕜 2))
    (hu : u.IsNormalized) : StrictMono (blockSeq u hu) :=
  strictMono_nat_of_lt_succ fun r ↦ by
    have hpos : 1 ≤ blockSeq u hu r := Nat.one_le_two_pow.trans (blockSeq_ge_two_pow u hu r)
    have h2 : 2 * blockSeq u hu r ≤ blockSeq u hu (r + 1) := le_max_left _ _
    omega

private lemma blockSeq_l1_bound
    (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonConvexified 𝕜 2))
    (hu : u.IsNormalized) (r : ℕ) {y : ℕ → ℝ} (hy : ∀ j, 0 ≤ y j) :
    ∑ j ∈ Finset.Ico (blockSeq u hu r) (blockSeq u hu (r + 1)), y j ≤
      (2 * (Nat.ceil (2 * (u.nnNormProjBound : ℝ)) : ℝ) +
        106266624 * (u.nnNormProjBound : ℝ) ^ 6 + 1) *
        tNorm (Tsirelson.restrict (Finset.Ico (blockSeq u hu r) (blockSeq u hu (r + 1))) y) := by
  set p := blockSeq u hu
  set K : ℝ := (u.nnNormProjBound : ℝ)
  set C_gap : ℝ := 2 * (Nat.ceil (2 * K) : ℝ) + 106266624 * K ^ 6
  have hK1 : 1 ≤ K := one_le_nnnormProjBound u
  have hCgap_ge : 2 ≤ C_gap := by
    have hceil : (0 : ℝ) ≤ (Nat.ceil (2 * K) : ℝ) := Nat.cast_nonneg _
    have hK6 : (1 : ℝ) ≤ K ^ 6 := one_le_pow₀ hK1
    dsimp only [C_gap]; linarith
  have hpr1 : 1 ≤ p r := Nat.one_le_two_pow.trans (blockSeq_ge_two_pow u hu r)
  set M := medianIdx u hu ((permEquiv u hu).symm (p r))
  by_cases hcase : M + 1 ≤ 2 * p r
  · have hsucc : p (r + 1) = 2 * p r := max_eq_left hcase
    rw [hsucc]
    have h1 := sum_le_two_mul_tNorm_of_card_le hy (S := Finset.Ico (p r) (2 * p r)) fun j hj ↦ by
      rw [Nat.card_Ico]
      have := (Finset.mem_Ico.1 hj).1
      omega
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (tNorm_nonneg _))
  · push Not at hcase
    have hsucc : p (r + 1) = M + 1 := max_eq_right hcase.le
    have hprM : p r ≤ M := by omega
    rw [hsucc]
    have hsplit : ∑ j ∈ Finset.Ico (p r) (M + 1), y j =
        (∑ j ∈ Finset.Ico (p r) M, y j) + y M := by
      have hEq : Finset.Ico (p r) (M + 1) = insert M (Finset.Ico (p r) M) := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hEq, Finset.sum_insert (by simp), add_comm]
    have hgap_r : ∑ j ∈ Finset.Ico (p r) M, y j ≤
        C_gap * tNorm (Tsirelson.restrict (Finset.Ico (p r) (M + 1)) y) := by
      have h1 := gap_l1_bound u hu hpr1 hprM (fun n hn ↦ by
        have := medianIdx_mono_permEquiv_symm u hu hn
        simpa using this) hy
      have h2 : tNorm (Tsirelson.restrict (Finset.Ico (p r) M) y) ≤
          tNorm (Tsirelson.restrict (Finset.Ico (p r) (M + 1)) y) :=
        tNorm_mono (tENorm_restrict_lt_top _ _) fun j ↦ by
          simp only [restrict_apply, Finset.mem_Ico]
          split_ifs with h1 h2
          · exact le_rfl
          · omega
          · rw [abs_zero]; exact abs_nonneg _
          · exact le_rfl
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by linarith))
    have hlast : y M ≤ tNorm (Tsirelson.restrict (Finset.Ico (p r) (M + 1)) y) := by
      have hmem : M ∈ Finset.Ico (p r) (M + 1) := Finset.mem_Ico.2 ⟨hprM, Nat.lt_succ_self M⟩
      have h1 := (KPlus.single M (hpr1.trans hprM)).sum_mul_le_tNorm
        (x := Tsirelson.restrict (Finset.Ico (p r) (M + 1)) y) (tENorm_restrict_lt_top _ _)
      simp only [Finset.sum_singleton, ↓reduceIte, one_mul, restrict_apply, hmem,
        abs_of_nonneg (hy M)] at h1
      exact h1
    linarith

/-- **BCLT Upper Bound**: for every normalized unconditional basis `u` of
`TsirelsonConvexified 𝕜 2`, there exists `C > 0` such that for all finite `A` and scalars `a`,
`‖∑ n ∈ A, a n • u n‖ ^ 2 ≤ C * ‖∑ n ∈ A, a n • e_{π n}‖ ^ 2`, where `π = permEquiv u hu`. -/
theorem bclt_two_upper_bound
    (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonConvexified 𝕜 2))
    (hu : u.IsNormalized) :
    ∃ C > 0, ∀ (A : Finset ℕ) (a : ℕ → 𝕜),
      ‖∑ n ∈ A, a n • u n‖ ^ 2 ≤
        C * ‖∑ n ∈ A, a n • TsirelsonConvexified.basisVec 𝕜 2 (permEquiv u hu n)‖ ^ 2 := by
  classical
  set π := permEquiv u hu
  set m := medianIdx u hu
  set K : ℝ := (u.nnNormProjBound : ℝ)
  have hK1 : 1 ≤ K := one_le_nnnormProjBound u
  set M_col : ℝ := 2162 * (2 * K) ^ 2
  set C_lump : ℝ := 2 * (Nat.ceil (2 * K) : ℝ) + 106266624 * K ^ 6 + 1
  have hMcol_nn : 0 ≤ M_col := by positivity
  have hClump_pos : 0 < C_lump := by positivity
  let C_total : ℝ := 138368 * K ^ 2 * (M_col + 1 + 72 * (M_col + 1) + 216 * C_lump)
  refine ⟨C_total, by positivity, fun A a ↦ ?_⟩
  let c (k : ℕ) : ℝ := if π.symm k ∈ A then ‖a (π.symm k)‖ ^ 2 else 0
  have hc_nn (k : ℕ) : 0 ≤ c k := by simp only [c]; split_ifs <;> positivity
  let sAll : Finset ℕ := A.image π
  let sPos : Finset ℕ := sAll.filter (1 ≤ ·)
  have hc_eq_res : c = Tsirelson.restrict sAll c := by
    ext k; simp only [restrict_apply, c]
    by_cases hk : π.symm k ∈ A
    · have hmem : k ∈ sAll := Finset.mem_image.2 ⟨π.symm k, hk, by simp⟩
      simp [hk, hmem]
    · simp [hk]
  have hc_fin : tENorm c < ⊤ := by rw [hc_eq_res]; exact tENorm_restrict_lt_top _ _
  have hc_le_tNorm (k : ℕ) : c k ≤ tNorm c := by
    have h1 := TsirelsonConvexified.coord_norm_le_norm
      (∑ n ∈ A, a n • TsirelsonConvexified.basisVec 𝕜 2 (π n)) k
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [norm_sq_basisVec_perm_eq_tNorm π A a] at hsq
    have hcoord : (∑ n ∈ A, a n • TsirelsonConvexified.basisVec 𝕜 2 (π n)) k =
        if π.symm k ∈ A then a (π.symm k) else 0 := by
      simp only [TsirelsonConvexified.finset_sum_apply, TsirelsonConvexified.smul_apply,
        TsirelsonConvexified.basisVec_apply, Pi.single_apply]
      by_cases hk : π.symm k ∈ A
      · simp only [hk, ↓reduceIte]
        rw [Finset.sum_eq_single (π.symm k)]
        · simp
        · intro n _ hne
          have hne' : k ≠ π n := fun h ↦ hne (π.injective (by simp [h]))
          simp [hne']
        · intro h; exact absurd hk h
      · simp only [hk, ↓reduceIte]
        refine Finset.sum_eq_zero fun n hn ↦ ?_
        have hne' : k ≠ π n := fun h ↦ hk (by simpa [h] using hn)
        simp [hne']
    rw [hcoord] at hsq
    by_cases hk : π.symm k ∈ A <;> simpa [c, hk] using hsq
  rw [norm_sq_basisVec_perm_eq_tNorm π A a]
  -- Start from Left-Tail Truncation Equivalence.
  have hlt := norm_sq_le_tNorm_leftTail u hu A a
  let S_L (j : ℕ) : ℝ := ∑ n ∈ A, if j ≤ m n then ‖a n‖ ^ 2 * ‖u n j‖ ^ 2 else 0
  have hSL_nn (j : ℕ) : 0 ≤ S_L j := Finset.sum_nonneg fun n _ ↦ by split_ifs <;> positivity
  have hSL_eq (j : ℕ) :
      S_L j = ∑ k ∈ sAll, if j ≤ m (π.symm k) then c k * ‖u (π.symm k) j‖ ^ 2 else 0 := by
    simp only [S_L, sAll]
    rw [Finset.sum_image (fun _ _ _ _ h ↦ π.injective h)]
    refine Finset.sum_congr rfl fun n hn ↦ by simp [c, hn]
  -- Define the 4 pieces P1, P2, P3, P4.
  let P1 : ℕ → ℝ := Pi.single 0 (S_L 0)
  let P2 (j : ℕ) : ℝ := c 0 * ‖u (π.symm 0) j‖ ^ 2
  let P3 (j : ℕ) : ℝ :=
    ∑ k ∈ sPos, c k * (if 1 ≤ j ∧ j ≤ k then ‖u (π.symm k) j‖ ^ 2 else 0)
  let P4 (j : ℕ) : ℝ :=
    ∑ k ∈ sPos, c k * (if k < j ∧ j ≤ m (π.symm k) then ‖u (π.symm k) j‖ ^ 2 else 0)
  have hP1_nn (j : ℕ) : 0 ≤ P1 j := by
    simp only [P1, Pi.single_apply]; split_ifs <;> [exact hSL_nn 0; exact le_rfl]
  have hP2_nn (j : ℕ) : 0 ≤ P2 j := mul_nonneg (hc_nn 0) (sq_nonneg _)
  have hP3_nn (j : ℕ) : 0 ≤ P3 j :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hc_nn k) (by split_ifs <;> positivity)
  have hP4_nn (j : ℕ) : 0 ≤ P4 j :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hc_nn k) (by split_ifs <;> positivity)
  have hSL_le_sum (j : ℕ) : S_L j ≤ P1 j + P2 j + P3 j + P4 j := by
    by_cases hj0 : j = 0
    · subst hj0
      have h1 : P1 0 = S_L 0 := by simp [P1]
      linarith [hP2_nn 0, hP3_nn 0, hP4_nn 0]
    · have hj1 : 1 ≤ j := by omega
      rw [hSL_eq j]
      have h0_split : ∑ k ∈ sAll, (if j ≤ m (π.symm k) then c k * ‖u (π.symm k) j‖ ^ 2 else 0) ≤
          P2 j + ∑ k ∈ sPos, (if j ≤ m (π.symm k) then c k * ‖u (π.symm k) j‖ ^ 2 else 0) := by
        rw [← Finset.sum_filter_add_sum_filter_not sAll (fun k ↦ 1 ≤ k)]
        rw [add_comm]
        refine add_le_add ?_ le_rfl
        by_cases h0mem : 0 ∈ sAll
        · have hEq0 : sAll.filter (fun k ↦ ¬ 1 ≤ k) = {0} := by
            ext k; simp only [Finset.mem_filter, Finset.mem_singleton]
            exact ⟨fun h ↦ by omega, fun h ↦ h ▸ ⟨h0mem, by omega⟩⟩
          rw [hEq0, Finset.sum_singleton]
          split_ifs <;> [exact le_rfl; exact hP2_nn j]
        · have hEq0 : sAll.filter (fun k ↦ ¬ 1 ≤ k) = ∅ := by
            ext k; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
            rintro ⟨hk, hnot⟩
            have : k = 0 := by omega
            exact h0mem (this ▸ hk)
          rw [hEq0, Finset.sum_empty]
          exact hP2_nn j
      have hpos_split : ∑ k ∈ sPos, (if j ≤ m (π.symm k) then c k * ‖u (π.symm k) j‖ ^ 2 else 0) ≤
          P3 j + P4 j := by
        simp only [P3, P4, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        by_cases hjm : j ≤ m (π.symm k)
        · by_cases hjk : j ≤ k
          · have hnot : ¬ k < j := not_lt.2 hjk
            simp [hjm, hj1, hjk, hnot]
          · have hlt : k < j := not_le.1 hjk
            simp [hjm, hjk, hlt]
        · simp only [hjm, ↓reduceIte]
          exact add_nonneg (mul_nonneg (hc_nn k) (by split_ifs <;> positivity))
            (mul_nonneg (hc_nn k) (by split_ifs <;> positivity))
      linarith [hP1_nn j]
  -- Piece 1 bound: `tENorm P1 ≤ ENNReal.ofReal M_col * tENorm c`.
  have hP1_enorm : tENorm P1 ≤ ENNReal.ofReal M_col * tENorm c := by
    have hSL0 : S_L 0 ≤ M_col * tNorm c := by
      calc S_L 0 = ∑ n ∈ A, ‖a n‖ ^ 2 * ‖u n 0‖ ^ 2 :=
            Finset.sum_congr rfl fun n _ ↦ by simp
        _ ≤ ∑ n ∈ A, tNorm c * ‖u n 0‖ ^ 2 :=
            Finset.sum_le_sum fun n hn ↦ by
              have hcn : ‖a n‖ ^ 2 ≤ tNorm c := by
                have := hc_le_tNorm (π n); simpa [c, hn] using this
              exact mul_le_mul_of_nonneg_right hcn (sq_nonneg _)
        _ = tNorm c * ∑ n ∈ A, ‖u n 0‖ ^ 2 := (Finset.mul_sum A _ _).symm
        _ ≤ tNorm c * M_col :=
            mul_le_mul_of_nonneg_left (sum_norm_sq_coord_le u hu A 0) (tNorm_nonneg c)
        _ = M_col * tNorm c := mul_comm _ _
    rw [show tENorm P1 = ENNReal.ofReal (S_L 0) by
      rw [tENorm_single, abs_of_nonneg (hSL_nn 0)],
      ← ENNReal.ofReal_toReal hc_fin.ne, ← ENNReal.ofReal_mul hMcol_nn]
    exact ENNReal.ofReal_le_ofReal hSL0
  -- Piece 2 bound: `tENorm P2 ≤ 1 * tENorm c`.
  have hP2_enorm : tENorm P2 ≤ ENNReal.ofReal 1 * tENorm c := by
    change tENorm (c 0 • fun j ↦ ‖u (π.symm 0) j‖ ^ 2) ≤ _
    rw [show tENorm (c 0 • _) = ‖c 0‖ₑ * tENorm _ from convexENorm_smul (p := 1) _ _,
      ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (hc_nn 0),
      ← ENNReal.ofReal_toReal (tENorm_sq_lt_top (u (π.symm 0))).ne,
      show (tENorm (fun j ↦ ‖u (π.symm 0) j‖ ^ 2)).toReal = ‖u (π.symm 0)‖ ^ 2 from
        (norm_sq_eq_tNorm (u (π.symm 0))).symm,
      GeneralSchauderBasis.isNormalized_iff.1 hu (π.symm 0), one_pow, ENNReal.ofReal_one, mul_one,
      one_mul, ← ENNReal.ofReal_toReal hc_fin.ne]
    exact ENNReal.ofReal_le_ofReal (hc_le_tNorm 0)
  -- Piece 3 bound: direct application of `left_supported_matrix_bound`.
  have hP3_enorm : tENorm P3 ≤ ENNReal.ofReal (72 * (M_col + 1)) * tENorm c := by
    have h3 := left_supported_matrix_bound (s := sPos)
      (fun k hk ↦ (Finset.mem_filter.1 hk).2)
      (x := fun k j ↦ if 1 ≤ j ∧ j ≤ k then ‖u (π.symm k) j‖ ^ 2 else 0)
      (M := M_col) hMcol_nn
      (fun k _ j ↦ by split_ifs <;> positivity)
      (fun k _ j hj ↦ by by_contra hnot; exact hj (by simp [hnot]))
      (fun k _ ↦ by
        calc tENorm (fun j ↦ if 1 ≤ j ∧ j ≤ k then ‖u (π.symm k) j‖ ^ 2 else 0)
            ≤ tENorm (fun j ↦ ‖u (π.symm k) j‖ ^ 2) := tENorm_mono fun j ↦ by split_ifs <;> simp
          _ = ENNReal.ofReal (‖u (π.symm k)‖ ^ 2) := by
              rw [← ENNReal.ofReal_toReal (tENorm_sq_lt_top _).ne]
              congr 1; exact (norm_sq_eq_tNorm _).symm
          _ = 1 := by
              rw [GeneralSchauderBasis.isNormalized_iff.1 hu _, one_pow, ENNReal.ofReal_one])
      (fun j ↦ by
        calc ∑ k ∈ sPos, (if 1 ≤ j ∧ j ≤ k then ‖u (π.symm k) j‖ ^ 2 else 0)
            ≤ ∑ k ∈ sPos, ‖u (π.symm k) j‖ ^ 2 :=
              Finset.sum_le_sum fun k _ ↦ by split_ifs <;> [exact le_rfl; exact sq_nonneg _]
          _ = ∑ n ∈ sPos.image π.symm, ‖u n j‖ ^ 2 :=
              (Finset.sum_image (f := fun n ↦ ‖u n j‖ ^ 2)
                (fun _ _ _ _ h ↦ π.symm.injective h)).symm
          _ ≤ M_col := sum_norm_sq_coord_le u hu _ j)
      hc_nn
    refine h3.trans (mul_le_mul_right (tENorm_mono fun k ↦ ?_) _)
    simp only [restrict_apply]; split_ifs <;> simp
  -- Piece 4 bound: split `sPos` along `blockSeq u hu` into even and odd blocks.
  have hP4_enorm : tENorm P4 ≤ ENNReal.ofReal (216 * C_lump) * tENorm c := by
    let p := blockSeq u hu
    have hp_mono : StrictMono p := blockSeq_strictMono u hu
    have hp0 : 1 ≤ p 0 := by simp [p, blockSeq]
    let M0 : ℕ := sPos.sup id
    let T : ℕ := M0 + 1
    have hsPos_lt (k : ℕ) (hk : k ∈ sPos) : k < p (2 * T) := by
      have hkM : k ≤ M0 := Finset.le_sup (f := id) hk
      have hpow : 2 ^ (2 * T) ≤ p (2 * T) := blockSeq_ge_two_pow u hu (2 * T)
      have hlt : 2 * T < 2 ^ (2 * T) := Nat.lt_two_pow_self
      omega
    let wblk (r : ℕ) (j : ℕ) : ℝ :=
      ∑ k ∈ sPos ∩ Finset.Ico (p r) (p (r + 1)),
        c k * (if k < j ∧ j ≤ m (π.symm k) then ‖u (π.symm k) j‖ ^ 2 else 0)
    have hwblk_nn (r j : ℕ) : 0 ≤ wblk r j :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (hc_nn k) (by split_ifs <;> positivity)
    have hwblk_supp (r j : ℕ) (hj : wblk r j ≠ 0) : p r < j ∧ j ≤ p (r + 2) - 1 := by
      have hex : ∃ k ∈ sPos ∩ Finset.Ico (p r) (p (r + 1)),
          c k * (if k < j ∧ j ≤ m (π.symm k) then ‖u (π.symm k) j‖ ^ 2 else 0) ≠ 0 := by
        by_contra hall; push Not at hall
        exact hj (Finset.sum_eq_zero hall)
      obtain ⟨k, hk, hkne⟩ := hex
      have hcond : k < j ∧ j ≤ m (π.symm k) := by
        by_contra hnot; exact hkne (by simp [hnot])
      have hkI := Finset.mem_Ico.1 (Finset.mem_inter.1 hk).2
      have hm_le : m (π.symm k) ≤ m (π.symm (p (r + 1))) :=
        medianIdx_mono_permEquiv_symm u hu hkI.2.le
      have hp2 : m (π.symm (p (r + 1))) + 1 ≤ p (r + 2) := le_max_right _ _
      omega
    have hwblk_norm (r : ℕ) :
        tNorm (wblk r) ≤ ∑ k ∈ Finset.Ico (p r) (p (r + 1)), c k := by
      have hfin (k : ℕ) (_ : k ∈ sPos ∩ Finset.Ico (p r) (p (r + 1))) :
          tENorm (fun j ↦ c k *
            (if k < j ∧ j ≤ m (π.symm k) then ‖u (π.symm k) j‖ ^ 2 else 0)) < ⊤ := by
        refine lt_of_le_of_lt (tENorm_mono fun j ↦ ?_)
          (show tENorm (c k • fun j ↦ ‖u (π.symm k) j‖ ^ 2) < ⊤ by
            rw [show tENorm (c k • _) = ‖c k‖ₑ * tENorm _ from convexENorm_smul (p := 1) _ _]
            exact ENNReal.mul_lt_top eNorm_lt_top (tENorm_sq_lt_top _))
        simp only [Pi.smul_apply, smul_eq_mul]
        split_ifs
        · exact le_rfl
        · simp only [mul_zero, abs_zero, abs_mul, abs_pow, abs_norm]; positivity
      calc tNorm (wblk r)
          ≤ ∑ k ∈ sPos ∩ Finset.Ico (p r) (p (r + 1)),
              tNorm (fun j ↦ c k *
                (if k < j ∧ j ≤ m (π.symm k) then ‖u (π.symm k) j‖ ^ 2 else 0)) :=
            tNorm_finset_sum_le _ hfin
        _ ≤ ∑ k ∈ sPos ∩ Finset.Ico (p r) (p (r + 1)), c k :=
            Finset.sum_le_sum fun k _ ↦ by
              have hle : tNorm (fun j ↦ c k *
                    (if k < j ∧ j ≤ m (π.symm k) then ‖u (π.symm k) j‖ ^ 2 else 0)) ≤
                  tNorm (c k • fun j ↦ ‖u (π.symm k) j‖ ^ 2) := by
                refine tNorm_mono ?_ fun j ↦ by
                  simp only [Pi.smul_apply, smul_eq_mul]
                  split_ifs
                  · exact le_rfl
                  · simp only [mul_zero, abs_zero, abs_mul, abs_pow, abs_norm]; positivity
                rw [show tENorm (c k • _) = ‖c k‖ₑ * tENorm _ from convexENorm_smul (p := 1) _ _]
                exact ENNReal.mul_lt_top eNorm_lt_top (tENorm_sq_lt_top _)
              rw [tNorm_smul, abs_of_nonneg (hc_nn k), ← norm_sq_eq_tNorm,
                GeneralSchauderBasis.isNormalized_iff.1 hu _, one_pow, mul_one] at hle
              exact hle
        _ ≤ ∑ k ∈ Finset.Ico (p r) (p (r + 1)), c k :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun k _ _ ↦ hc_nn k
    -- Helper bounding a parity subsequence `r = 2 * t + offset` (`offset ∈ {0, 1}`).
    have hparity (off : ℕ) :
        tENorm (fun j ↦ ∑ t : Fin T, wblk (2 * t.val + off) j) ≤
          ENNReal.ofReal (108 * C_lump) * tENorm c := by
      let b (t : Fin T) : ℕ := p (2 * t.val + off + 2) - 1
      let q (t : Fin T) : ℕ := p (2 * t.val + off)
      have hb_mono : StrictMono b := fun t₁ t₂ hlt ↦ by
        have h1 : p (2 * t₁.val + off + 2) < p (2 * t₂.val + off + 2) := hp_mono (by omega)
        have hpos : 1 ≤ p (2 * t₁.val + off + 2) := hp0.trans (hp_mono.monotone (Nat.zero_le _))
        dsimp only [b]; omega
      have hq_mono : StrictMono q := fun t₁ t₂ hlt ↦ hp_mono (by omega)
      have hb_pos (t : Fin T) : 1 ≤ b t := by
        have h1 : p 0 < p (2 * t.val + off + 2) := hp_mono (by omega)
        dsimp only [b]; omega
      have hq_pos : 1 ≤ q 0 := hp0.trans (hp_mono.monotone (Nat.zero_le _))
      have hdom (t : Fin M0) : b t.castSucc ≤ q t.succ := by
        have hEq : 2 * t.castSucc.val + off + 2 = 2 * t.succ.val + off := by
          simp only [Fin.val_castSucc, Fin.val_succ]; omega
        dsimp only [b, q]; rw [hEq]; exact Nat.sub_le _ 1
      have hblk := tENorm_block_sum_le (w := fun t : Fin T ↦ wblk (2 * t.val + off)) (b := b)
        hb_mono hb_pos
        (fun t j hj ↦ (hwblk_supp _ j hj).2)
        (fun {t₁ t₂} hlt j hj ↦ by
          have h1 := (hwblk_supp _ j hj).1
          have h2 : p (2 * t₁.val + off + 2) ≤ p (2 * t₂.val + off) := hp_mono.monotone (by omega)
          have hpos : 1 ≤ p (2 * t₁.val + off + 2) := hp0.trans (hp_mono.monotone (Nat.zero_le _))
          dsimp only [b]; omega)
      let a_blk (t : Fin T) : ℝ :=
          ∑ k ∈ Finset.Ico (p (2 * t.val + off)) (p (2 * t.val + off + 1)), c k
      have ha_nn (t : Fin T) : 0 ≤ a_blk t := Finset.sum_nonneg fun k _ ↦ hc_nn k
      have hpull := tENorm_universal_pullback_le (m := M0) (p := b) (q := q)
        hb_mono hq_mono (hb_pos 0) hq_pos hdom ha_nn
      let M_tot : ℕ := 2 * T + off
      have hlump := tENorm_lump_le (M := M_tot) (p := p) hp_mono hp0 (C := C_lump) hc_nn
        fun r ↦ by
          have h1 := blockSeq_l1_bound u hu r.val hc_nn
          have hfin := tENorm_restrict_lt_top (Finset.Ico (p r.val) (p (r.val + 1))) c
          rw [← ENNReal.ofReal_toReal hfin.ne, ← ENNReal.ofReal_mul hClump_pos.le]
          exact ENNReal.ofReal_le_ofReal h1
      have hmono1 :
          tENorm (fun j ↦ ∑ t : Fin T, if j = b t then tNorm (wblk (2 * t.val + off)) else 0) ≤
            tENorm (fun j ↦ ∑ t : Fin T, if j = b t then a_blk t else 0) :=
        tENorm_mono fun j ↦ by
          have hnn1 : 0 ≤ ∑ t : Fin T, if j = b t then tNorm (wblk (2 * t.val + off)) else 0 :=
            Finset.sum_nonneg fun t _ ↦ by split_ifs <;> [exact tNorm_nonneg _; exact le_rfl]
          have hnn2 : 0 ≤ ∑ t : Fin T, if j = b t then a_blk t else 0 :=
            Finset.sum_nonneg fun t _ ↦ by split_ifs <;> [exact ha_nn t; exact le_rfl]
          rw [abs_of_nonneg hnn1, abs_of_nonneg hnn2]
          exact Finset.sum_le_sum fun t _ ↦ by
            split_ifs <;> [exact hwblk_norm _; exact le_rfl]
      have hmono2 : tENorm (fun j ↦ ∑ t : Fin T, if j = q t then a_blk t else 0) ≤
          tENorm (fun j ↦ ∑ r : Fin M_tot,
            if j = p r.val then ∑ k ∈ Finset.Ico (p r.val) (p (r.val + 1)), c k else 0) := by
        refine tENorm_mono fun j ↦ ?_
        have hnn1 : 0 ≤ ∑ t : Fin T, if j = q t then a_blk t else 0 :=
          Finset.sum_nonneg fun t _ ↦ by split_ifs <;> [exact ha_nn t; exact le_rfl]
        have hnn2 : 0 ≤ ∑ r : Fin M_tot,
            if j = p r.val then ∑ k ∈ Finset.Ico (p r.val) (p (r.val + 1)), c k else 0 :=
          Finset.sum_nonneg fun r _ ↦ by
            split_ifs <;> [exact Finset.sum_nonneg fun k _ ↦ hc_nn k; exact le_rfl]
        rw [abs_of_nonneg hnn1, abs_of_nonneg hnn2]
        let emb : Fin T ↪ Fin M_tot := ⟨fun t ↦ ⟨2 * t.val + off, by omega⟩, fun t₁ t₂ h ↦ by
          have hval : 2 * t₁.val + off = 2 * t₂.val + off := congrArg Fin.val h
          ext; omega⟩
        have hsum_eq : (∑ t : Fin T, if j = q t then a_blk t else 0) =
            ∑ r ∈ Finset.univ.map emb,
              if j = p r.val then ∑ k ∈ Finset.Ico (p r.val) (p (r.val + 1)), c k else 0 := by
          rw [Finset.sum_map]; rfl
        rw [hsum_eq]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun r _ _ ↦ by
          split_ifs <;> [exact Finset.sum_nonneg fun k _ ↦ hc_nn k; exact le_rfl]
      have hmono3 : tENorm (Tsirelson.restrict (Finset.Ico (p 0) (p M_tot)) c) ≤ tENorm c :=
        tENorm_mono fun k ↦ by simp only [restrict_apply]; split_ifs <;> simp
      calc tENorm (fun j ↦ ∑ t : Fin T, wblk (2 * t.val + off) j)
          ≤ 36 * tENorm (fun j ↦
              ∑ t : Fin T, if j = b t then tNorm (wblk (2 * t.val + off)) else 0) :=
            hblk
        _ ≤ 36 * tENorm (fun j ↦ ∑ t : Fin T, if j = b t then a_blk t else 0) :=
            mul_le_mul_right hmono1 _
        _ ≤ 36 * (3 * tENorm (fun j ↦ ∑ t : Fin T, if j = q t then a_blk t else 0)) :=
            mul_le_mul_right hpull _
        _ ≤ 36 * (3 * (ENNReal.ofReal C_lump * tENorm c)) :=
            mul_le_mul_right (mul_le_mul_right (hmono2.trans (hlump.trans
              (mul_le_mul_right hmono3 _))) _) _
        _ = ENNReal.ofReal (108 * C_lump) * tENorm c := by
            rw [← mul_assoc, ← mul_assoc,
              show (36 : ℝ≥0∞) * 3 = ENNReal.ofReal 108 by norm_num,
              ← ENNReal.ofReal_mul (by norm_num)]
    have hP4_eq (j : ℕ) :
        P4 j = (∑ t : Fin T, wblk (2 * t.val + 0) j) + ∑ t : Fin T, wblk (2 * t.val + 1) j := by
      have hbiU : sPos = (Finset.range (2 * T)).biUnion
          (fun r ↦ sPos ∩ Finset.Ico (p r) (p (r + 1))) := by
        ext k; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_inter, Finset.mem_Ico]
        constructor
        · intro hk
          have hk1 : p 0 ≤ k := by simpa [p, blockSeq] using (Finset.mem_filter.1 hk).2
          have hklt : k < p (2 * T) := hsPos_lt k hk
          have hex : ∃ r, k < p (r + 1) := ⟨2 * T, hklt.trans (hp_mono (Nat.lt_succ_self _))⟩
          let r := Nat.find hex
          have hr1 : k < p (r + 1) := Nat.find_spec hex
          have hr2 : p r ≤ k := by
            cases hr0 : r with
            | zero => exact hk1
            | succ r' =>
              have hnot := Nat.find_min hex (show r' < r by omega)
              exact not_lt.1 hnot
          have hrlt : r < 2 * T := by
            by_contra hge; push Not at hge
            have := hp_mono.monotone hge
            omega
          exact ⟨r, hrlt, hk, hr2, hr1⟩
        · rintro ⟨_, _, hk, _, _⟩; exact hk
      have hdisj : Set.PairwiseDisjoint (↑(Finset.range (2 * T)) : Set ℕ)
          (fun r ↦ sPos ∩ Finset.Ico (p r) (p (r + 1))) := by
        intro r₁ _ r₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro k h1 h2
        have hI1 := Finset.mem_Ico.1 (Finset.mem_inter.1 h1).2
        have hI2 := Finset.mem_Ico.1 (Finset.mem_inter.1 h2).2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : p (r₁ + 1) ≤ p r₂ := hp_mono.monotone (by omega)
          omega
        · have : p (r₂ + 1) ≤ p r₁ := hp_mono.monotone (by omega)
          omega
      have hsum_all : P4 j = ∑ r ∈ Finset.range (2 * T), wblk r j := by
        conv_lhs => simp only [P4]; rw [hbiU, Finset.sum_biUnion hdisj]
      rw [hsum_all]
      have hpair : ∑ r ∈ Finset.range (2 * T), wblk r j =
          ∑ t ∈ Finset.range T, (wblk (2 * t) j + wblk (2 * t + 1) j) := by
        clear hsum_all hdisj hbiU
        induction T with
        | zero => simp
        | succ n ih =>
          rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Finset.sum_range_succ,
            Finset.sum_range_succ, Finset.sum_range_succ, ih, add_assoc]
      rw [hpair, Finset.sum_add_distrib, Fin.sum_univ_eq_sum_range (fun t ↦ wblk (2 * t + 0) j),
        Fin.sum_univ_eq_sum_range (fun t ↦ wblk (2 * t + 1) j)]
      simp
    calc tENorm P4
        = tENorm ((fun j ↦ ∑ t : Fin T, wblk (2 * t.val + 0) j) +
            fun j ↦ ∑ t : Fin T, wblk (2 * t.val + 1) j) := by congr 1; exact funext hP4_eq
      _ ≤ tENorm (fun j ↦ ∑ t : Fin T, wblk (2 * t.val + 0) j) +
            tENorm (fun j ↦ ∑ t : Fin T, wblk (2 * t.val + 1) j) := tENorm_add_le _ _
      _ ≤ ENNReal.ofReal (108 * C_lump) * tENorm c +
            ENNReal.ofReal (108 * C_lump) * tENorm c := add_le_add (hparity 0) (hparity 1)
      _ = ENNReal.ofReal (216 * C_lump) * tENorm c := by
          rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 2; ring
  -- Combine all 4 pieces!
  have hSL_enorm :
      tENorm S_L ≤ ENNReal.ofReal (M_col + 1 + 72 * (M_col + 1) + 216 * C_lump) * tENorm c := by
    calc tENorm S_L
        ≤ tENorm (P1 + P2 + P3 + P4) := tENorm_mono fun j ↦ by
          simp only [Pi.add_apply]
          rw [abs_of_nonneg (hSL_nn j),
            abs_of_nonneg (by linarith [hP1_nn j, hP2_nn j, hP3_nn j, hP4_nn j])]
          exact hSL_le_sum j
      _ ≤ tENorm P1 + tENorm P2 + tENorm P3 + tENorm P4 := by
          calc tENorm (P1 + P2 + P3 + P4)
              ≤ tENorm (P1 + P2 + P3) + tENorm P4 := tENorm_add_le _ _
            _ ≤ tENorm (P1 + P2) + tENorm P3 + tENorm P4 := add_le_add (tENorm_add_le _ _) le_rfl
            _ ≤ tENorm P1 + tENorm P2 + tENorm P3 + tENorm P4 :=
                add_le_add (add_le_add (tENorm_add_le _ _) le_rfl) le_rfl
      _ ≤ ENNReal.ofReal M_col * tENorm c + ENNReal.ofReal 1 * tENorm c +
            ENNReal.ofReal (72 * (M_col + 1)) * tENorm c +
            ENNReal.ofReal (216 * C_lump) * tENorm c :=
          add_le_add (add_le_add (add_le_add hP1_enorm hP2_enorm) hP3_enorm) hP4_enorm
      _ = ENNReal.ofReal (M_col + 1 + 72 * (M_col + 1) + 216 * C_lump) * tENorm c := by
          rw [← add_mul, ← add_mul, ← add_mul,
            ← ENNReal.ofReal_add hMcol_nn zero_le_one,
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hSL_norm :
      tNorm S_L ≤ (M_col + 1 + 72 * (M_col + 1) + 216 * C_lump) * tNorm c := by
    rw [← ENNReal.ofReal_toReal hc_fin.ne,
      ← ENNReal.ofReal_mul (by positivity)] at hSL_enorm
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hSL_enorm
    rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) ENNReal.toReal_nonneg)] at h
    exact h
  calc ‖∑ n ∈ A, a n • u n‖ ^ 2
      ≤ 138368 * K ^ 2 * tNorm S_L := hlt
    _ ≤ 138368 * K ^ 2 * ((M_col + 1 + 72 * (M_col + 1) + 216 * C_lump) * tNorm c) :=
        mul_le_mul_of_nonneg_left hSL_norm (by positivity)
    _ = C_total * tNorm c := by dsimp only [C_total]; ring

/-! ### Part 3: Permutative Equivalence and Uniqueness of Unconditional Basis -/

/-- Every normalized unconditional Schauder basis `u` of `TsirelsonConvexified 𝕜 2` is
permutatively equivalent to the canonical basis `TsirelsonConvexified.unconditionalBasis 𝕜 2`. -/
theorem bclt_two_isPermutativelyEquivalent
    (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonConvexified 𝕜 2))
    (hu : u.IsNormalized) :
    u.IsPermutativelyEquivalent (TsirelsonConvexified.unconditionalBasis 𝕜 2) := by
  obtain ⟨C_low, hClow_pos, hlow⟩ := bclt_two_lower_bound u hu
  obtain ⟨C_upp, hCupp_pos, hupp⟩ := bclt_two_upper_bound u hu
  let π := permEquiv u hu
  rw [UnconditionalSchauderBasis.isPermutativelyEquivalent_def]
  refine ⟨π, (UnconditionalSchauderBasis.isEquivalent_iff_exists_norm_sum_bounds
    (u.reindex π) (TsirelsonConvexified.unconditionalBasis 𝕜 2)).2 ?_⟩
  refine ⟨(Real.sqrt C_upp)⁻¹, inv_pos.2 (Real.sqrt_pos.2 hCupp_pos),
    Real.sqrt C_low, Real.sqrt_pos.2 hClow_pos, fun B b ↦ ?_⟩
  let A : Finset ℕ := B.image π.symm
  let a (n : ℕ) : 𝕜 := b (π n)
  have hsum_u : ∑ k ∈ B, b k • (u.reindex π) k = ∑ n ∈ A, a n • u n := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ π.symm.injective h)]
    refine Finset.sum_congr rfl fun k _ ↦ by
      simp [UnconditionalSchauderBasis.coe_reindex, a]
  have hsum_e : ∑ k ∈ B, b k • (TsirelsonConvexified.unconditionalBasis 𝕜 2) k =
      ∑ n ∈ A, a n • TsirelsonConvexified.basisVec 𝕜 2 (π n) := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ π.symm.injective h)]
    refine Finset.sum_congr rfl fun k _ ↦ by
      simp [TsirelsonConvexified.unconditionalBasis_apply, a]
  rw [hsum_u, hsum_e]
  constructor
  · rw [inv_mul_le_iff₀ (Real.sqrt_pos.2 hCupp_pos)]
    have hsq := Real.sqrt_le_sqrt (hupp A a)
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hCupp_pos.le,
      Real.sqrt_sq (norm_nonneg _)] at hsq
  · have hsq := Real.sqrt_le_sqrt (hlow A a)
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hClow_pos.le,
      Real.sqrt_sq (norm_nonneg _)] at hsq

end UniqueBasis

/-- **BCLT Theorem 3.1**: over `𝕜 ∈ {ℝ, ℂ}`, any two normalized unconditional Schauder bases of
`TsirelsonConvexified 𝕜 2` are permutatively equivalent. -/
theorem bclt_two_hasPermutativelyUniqueUnconditionalBasis_aux (𝕜 : Type*) [RCLike 𝕜] :
    NormedSpace.HasPermutativelyUniqueUnconditionalBasis ℕ 𝕜 (TsirelsonConvexified 𝕜 2) := by
  rw [NormedSpace.hasPermutativelyUniqueUnconditionalBasis_def]
  intro b₁ b₂ hb₁ hb₂
  exact (bclt_two_isPermutativelyEquivalent b₁ hb₁).trans
    (bclt_two_isPermutativelyEquivalent b₂ hb₂).symm

end Tsirelson
