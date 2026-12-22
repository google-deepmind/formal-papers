module

public import PaperLib.Analysis.Normed.TsirelsonOne.Lower
public import PaperLib.Analysis.UnconditionalBasisRigidity.Equivalence
import PaperLib.Analysis.UnconditionalBasisRigidity.TsirelsonLower
import TauCeti.Analysis.Matrix.Grothendieck

/-!
# Permutative Uniqueness of Unconditional Bases of `T` (BCLT Theorem 2.2)

Completes the Bourgain–Casazza–Lindenstrauss–Tzafriri proof that every normalized unconditional
Schauder basis `u` of `TsirelsonSpace 𝕜` (`p = 1`) is permutatively equivalent to the canonical
basis `TsirelsonConvexified.unconditionalBasis 𝕜 1` along `permEquiv1 u`:
1. **Gap-`ℓ_1` Theorem** (`gap_l1_bound_one`): any interval `[N, M)` across which
   `N ≤ π n → M ≤ m n` is uniformly equivalent to `ℓ_1` in `T`, proved via Rademacher sign
   averaging on `u`, `exists_tail_l1_approx`, `2`-concavity, and Grothendieck's inequality.
2. **BCLT Upper Bound** (`bclt_one_upper_bound`): 4-piece decomposition of `latticeMaxFun` using
   argmax disjointification + `left_supported_matrix_bound` (`M = 1`), `blockSeq1`,
   `tENorm_block_sum_le`, `tENorm_universal_pullback_le`, and `tENorm_lump_le`.
3. **Main Theorem** (`bclt_one_hasPermutativelyUniqueUnconditionalBasis_aux`): combines
   `bclt_one_lower_bound` and `bclt_one_upper_bound` to establish
   `NormedSpace.HasPermutativelyUniqueUnconditionalBasis ℕ 𝕜 (TsirelsonSpace 𝕜)`.
-/

public section

open Filter Function
open Set hiding restrict restrict_apply
open scoped BigOperators ENNReal NNReal InnerProductSpace

open Tsirelson

namespace PaperLib.TsirelsonOne

section OneUniqueBasis

variable {𝕜 : Type*} [RCLike 𝕜]

/-! ### Private Helpers -/

private lemma four_mul_le_two_pow_one {n : ℕ} (hn : 4 ≤ n) : 4 * n ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ]
    omega

private lemma abs_le_tNorm_one {x : ℕ → ℝ} (hx : tENorm x < ⊤) (k : ℕ) :
    |x k| ≤ tNorm x := by
  have h1 : tENorm (Pi.single k (x k) : ℕ → ℝ) ≤ tENorm x :=
    tENorm_mono fun j ↦ by
      simp only [Pi.single_apply]; split_ifs with h
      · subst h; exact le_rfl
      · simp
  rw [tENorm_single] at h1
  have h2 := ENNReal.toReal_mono hx.ne h1
  rwa [ENNReal.toReal_ofReal (abs_nonneg _)] at h2

private lemma sum_biUnion_le_of_nonneg_one {ι α : Type*} [DecidableEq α]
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

private lemma sum_le_two_mul_tNorm_of_card_le_one {S : Finset ℕ} {y : ℕ → ℝ}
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

/-! ### Part 1: Gap-`ℓ_1` Theorem in `TsirelsonSpace 𝕜` -/

/-- **Gap-`ℓ_1` Theorem for `T`**: if `1 ≤ N ≤ M` and every index `n` with
`N ≤ permEquiv1 u n` has `M ≤ medianIdx1 u n`, then `[N, M)` is uniformly equivalent to
`ℓ_1` in `T`. -/
theorem gap_l1_bound_one
    (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonSpace 𝕜))
    (hu : u.IsNormalized) :
    ∃ C_gap > 0, ∀ {N M : ℕ}, 1 ≤ N → N ≤ M →
      (∀ n, N ≤ permEquiv1 u n → M ≤ medianIdx1 u n) →
      ∀ {y : ℕ → ℝ}, (∀ j, 0 ≤ y j) →
        ∑ j ∈ Finset.Ico N M, y j ≤
          C_gap * tNorm (Tsirelson.restrict (Finset.Ico N M) y) := by
  classical
  set π := permEquiv1 u
  set m := medianIdx1 u
  set K : ℝ := (u.nnNormProjBound : ℝ)
  have hK1 : 1 ≤ K := one_le_nnnormProjBound_one u
  set D : ℕ := Nat.ceil (2 * K)
  have hD_pos : 1 ≤ D := Nat.one_le_iff_ne_zero.2 fun h0 ↦ by
    have hle : 2 * K ≤ (D : ℝ) := Nat.le_ceil _
    rw [h0, Nat.cast_zero] at hle; linarith
  set C₂ : ℝ := 8648 * K
  have hC₂_pos : 0 < C₂ := by positivity
  set r_gap : ℕ := Nat.ceil (122880 * C₂ * K) + 2
  set M₀ : ℕ := r_gap + 4
  set C_B : ℝ := max (M₀ : ℝ) (61440 * C₂ * K)
  let C_gap : ℝ := 2 * (D : ℝ) + C_B
  refine ⟨C_gap, by positivity, fun {N M} hN hNM hgap {y} hy ↦ ?_⟩
  let e (j : ℕ) : TsirelsonSpace 𝕜 := TsirelsonConvexified.basisVec 𝕜 1 j
  let A0 : Finset ℕ := (Finset.range N).image π.symm
  have hA0_card : A0.card = N := by
    rw [Finset.card_image_of_injective _ π.symm.injective, Finset.card_range]
  let J_A : Finset ℕ := (Finset.Ico N M).filter fun j ↦ 1 / 2 < ‖(u.proj A0 (e j)) j‖
  let J_B : Finset ℕ := (Finset.Ico N M).filter fun j ↦ ¬ (1 / 2 < ‖(u.proj A0 (e j)) j‖)
  have hsplit : ∑ j ∈ Finset.Ico N M, y j = ∑ j ∈ J_A, y j + ∑ j ∈ J_B, y j :=
    (Finset.sum_filter_add_sum_filter_not (Finset.Ico N M) _ y).symm
  -- Part A: `J_A` has cardinality `≤ D * N` inside `[N, M)`.
  have hJA_card : J_A.card ≤ D * N := by
    have hhalf (j : ℕ) (hj : j ∈ J_A) :
        (1 / 2 : ℝ) ≤ ∑ n ∈ A0, biorthWeight1 u n j := by
      have hgt : 1 / 2 < ‖(u.proj A0 (e j)) j‖ := (Finset.mem_filter.1 hj).2
      have hle : ‖(u.proj A0 (e j)) j‖ ≤ ∑ n ∈ A0, biorthWeight1 u n j := by
        simp only [GeneralSchauderBasis.proj_apply, TsirelsonConvexified.finset_sum_apply,
          TsirelsonConvexified.smul_apply]
        calc ‖∑ n ∈ A0, u.coord n (e j) * u n j‖
            ≤ ∑ n ∈ A0, ‖u.coord n (e j) * u n j‖ := norm_sum_le A0 _
          _ = ∑ n ∈ A0, biorthWeight1 u n j :=
              Finset.sum_congr rfl fun n _ ↦ by rw [norm_mul, mul_comm]; rfl
      exact hgt.le.trans hle
    have hreal : (J_A.card : ℝ) ≤ 2 * K * (N : ℝ) := by
      have h1 : (1 / 2 : ℝ) * (J_A.card : ℝ) ≤ (N : ℝ) * K := by
        calc (1 / 2 : ℝ) * (J_A.card : ℝ)
            = ∑ _j ∈ J_A, (1 / 2 : ℝ) := by simp [mul_comm]
          _ ≤ ∑ j ∈ J_A, ∑ n ∈ A0, biorthWeight1 u n j := Finset.sum_le_sum hhalf
          _ = ∑ n ∈ A0, ∑ j ∈ J_A, biorthWeight1 u n j := Finset.sum_comm
          _ ≤ ∑ _n ∈ A0, K :=
              Finset.sum_le_sum fun n _ ↦ sum_biorthWeight1_row_le u hu n J_A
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
      exact Finset.mem_image.2
        ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ t, rfl⟩, by simp [t]⟩
    have hSr_sub (r : Fin D) : S_r r ⊆ Finset.Ico N M := fun j hj ↦ by
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.1 hj
      exact (Finset.mem_filter.1 (eqv t).property).1
    have hSr_card (r : Fin D) : (S_r r).card ≤ N := by
      have h1 :
          (S_r r).card ≤ (Finset.univ.filter fun t : Fin J_A.card ↦ t.val / N = r.val).card :=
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
      have h1 := sum_le_two_mul_tNorm_of_card_le_one hy fun j hj ↦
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
      _ ≤ ∑ r : Fin D, ∑ j ∈ S_r r, y j := sum_biUnion_le_of_nonneg_one Finset.univ S_r hy
      _ ≤ ∑ _r : Fin D, (2 * tNorm (Tsirelson.restrict (Finset.Ico N M) y)) :=
          Finset.sum_le_sum fun r _ ↦ hSr_bound r
      _ = 2 * (D : ℝ) * tNorm (Tsirelson.restrict (Finset.Ico N M) y) := by simp; ring
  -- Part B: bound `∑ j ∈ J_B, y j ≤ C_B * tNorm (restrict (Ico N M) y)`.
  have hpartB : ∑ j ∈ J_B, y j ≤ C_B * tNorm (Tsirelson.restrict (Finset.Ico N M) y) := by
    by_cases hJB_empty : J_B = ∅
    · rw [hJB_empty, Finset.sum_empty]; exact mul_nonneg (by positivity) (tNorm_nonneg _)
    have hJB_le_M : J_B.card ≤ M := by
      calc J_B.card ≤ (Finset.Ico N M).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = M - N := Nat.card_Ico N M
        _ ≤ M := Nat.sub_le M N
    -- Small `M < M₀`: each `y j ≤ tNorm (restrict (Ico N M) y)`.
    by_cases hsmall : M < M₀
    · have hy_le (j : ℕ) (hj : j ∈ J_B) :
          y j ≤ tNorm (Tsirelson.restrict (Finset.Ico N M) y) := by
        have hjI : j ∈ Finset.Ico N M := (Finset.mem_filter.1 hj).1
        have hle := abs_le_tNorm_one (tENorm_restrict_lt_top (Finset.Ico N M) y) j
        simpa [restrict_apply, hjI, abs_of_nonneg (hy j)] using hle
      calc ∑ j ∈ J_B, y j
          ≤ ∑ _j ∈ J_B, tNorm (Tsirelson.restrict (Finset.Ico N M) y) :=
            Finset.sum_le_sum hy_le
        _ = (J_B.card : ℝ) * tNorm (Tsirelson.restrict (Finset.Ico N M) y) := by simp
        _ ≤ (M₀ : ℝ) * tNorm (Tsirelson.restrict (Finset.Ico N M) y) :=
            mul_le_mul_of_nonneg_right
              (by exact_mod_cast (hJB_le_M.trans hsmall.le)) (tNorm_nonneg _)
        _ ≤ C_B * tNorm (Tsirelson.restrict (Finset.Ico N M) y) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (tNorm_nonneg _)
    -- Large `M ≥ M₀`: Rademacher averaging on `u` + `exists_tail_l1_approx` + Grothendieck.
    have hM_ge : M₀ ≤ M := not_lt.1 hsmall
    have hM1 : 1 ≤ M := hN.trans hNM
    have hexF (j : J_B) : ∃ F_j : Finset ℕ, ∀ F : Finset ℕ, F_j ⊆ F →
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
    have hre_A1 (j : J_B) : (1 / 4 : ℝ) ≤ RCLike.re ((u.proj A1 (e j.val)) j.val) := by
      have hFsub : F_sub j ⊆ F :=
        (Finset.subset_biUnion_of_mem F_sub (Finset.mem_univ j)).trans Finset.subset_union_right
      have hlt := hF_sub j F hFsub
      have hsplitF : u.proj F (e j.val) = u.proj A0 (e j.val) + u.proj A1 (e j.val) := by
        simp only [GeneralSchauderBasis.proj_apply]
        have hdisj : Disjoint A0 A1 := Finset.disjoint_sdiff
        have hunion : A0 ∪ A1 = F := Finset.union_sdiff_of_subset Finset.subset_union_left
        rw [← hunion, Finset.sum_union hdisj]
      have hcoord_eq : (u.proj A1 (e j.val)) j.val =
          (1 : 𝕜) - (u.proj A0 (e j.val)) j.val + (u.proj F (e j.val) - e j.val) j.val := by
        have h1 : (e j.val) j.val = (1 : 𝕜) := by
          simp [e, TsirelsonConvexified.basisVec_apply]
        rw [TsirelsonConvexified.sub_apply, hsplitF, TsirelsonConvexified.add_apply, h1]
        ring
      have hA0_le : ‖(u.proj A0 (e j.val)) j.val‖ ≤ 1 / 2 :=
        not_lt.1 (Finset.mem_filter.1 j.property).2
      have hrem_lt : ‖(u.proj F (e j.val) - e j.val) j.val‖ < 1 / 4 :=
        (TsirelsonConvexified.coord_norm_le_norm _ j.val).trans_lt hlt
      have h1 : |RCLike.re ((u.proj A0 (e j.val)) j.val)| ≤ 1 / 2 :=
        (RCLike.abs_re_le_norm _).trans hA0_le
      have h2 : |RCLike.re ((u.proj F (e j.val) - e j.val) j.val)| < 1 / 4 :=
        (RCLike.abs_re_le_norm _).trans_lt hrem_lt
      rw [hcoord_eq, map_add, map_sub, RCLike.one_re]
      linarith [(abs_le.1 h1).2, (abs_lt.1 h2).1]
    -- Canonical tail projection `P_ge z = z - P_lt z` onto `[M, ∞)`.
    let P_lt := (TsirelsonConvexified.unconditionalBasis 𝕜 1).proj (Finset.range M)
    let P_ge (z : TsirelsonSpace 𝕜) : TsirelsonSpace 𝕜 := z - P_lt z
    have hPlt_coord (z : TsirelsonSpace 𝕜) (k : ℕ) :
        (P_lt z) k = if k < M then z k else 0 := by
      simp only [P_lt, GeneralSchauderBasis.proj_apply,
        TsirelsonConvexified.unconditionalBasis_coord,
        TsirelsonConvexified.unconditionalBasis_apply, TsirelsonConvexified.coordCLM_apply,
        TsirelsonConvexified.finset_sum_apply, TsirelsonConvexified.smul_apply,
        TsirelsonConvexified.basisVec_apply, Pi.single_apply]
      by_cases hk : k < M
      · rw [Finset.sum_eq_single k]
        · simp [hk]
        · intro i _ hik; simp [hik.symm]
        · intro h; exact absurd (Finset.mem_range.2 hk) h
      · simp only [hk, ↓reduceIte]
        exact Finset.sum_eq_zero fun i hi ↦ by
          simp [show k ≠ i from fun h ↦ hk (h ▸ Finset.mem_range.1 hi)]
    have hPge_norm (z : TsirelsonSpace 𝕜) : ‖P_ge z‖ ≤ ‖z‖ := by
      refine TsirelsonConvexified.norm_le_of_norm_coord_le fun k ↦ ?_
      rw [TsirelsonConvexified.sub_apply, hPlt_coord]
      split_ifs <;> simp
    have hPge_tail (z : TsirelsonSpace 𝕜) (k : ℕ) (hk : k < M) : (P_ge z) k = 0 := by
      simp [P_ge, TsirelsonConvexified.sub_apply, hPlt_coord, hk]
    -- Define `α n = u.coord n (P_ge (u n))`; for `n ∈ A1`, `1/2 ≤ Re (α n)` and `‖(α n)⁻¹‖ ≤ 2`.
    let α (n : ℕ) : 𝕜 := u.coord n (P_ge (u n))
    have hα_re (n : ℕ) (hn : n ∈ A1) : (1 / 2 : ℝ) ≤ RCLike.re (α n) := by
      have hval : α n = 1 - ∑ k ∈ Finset.range M, u n k * u.coord n (e k) := by
        simp only [α, P_ge, map_sub, P_lt, GeneralSchauderBasis.proj_apply, map_sum, map_smul,
          smul_eq_mul, TsirelsonConvexified.unconditionalBasis_coord,
          TsirelsonConvexified.unconditionalBasis_apply, TsirelsonConvexified.coordCLM_apply]
        rw [show u.coord n (u n) = 1 by simpa using u.ortho n n]
      rw [hval, map_sub, RCLike.one_re, map_sum]
      have hlt := sum_biorthRe_range_lt_half_of_le u (hA1_m n hn)
      simp only [biorthRe_eq] at hlt
      linarith
    have hα_ne (n : ℕ) (hn : n ∈ A1) : α n ≠ 0 := fun h0 ↦ by
      have hre := hα_re n hn
      rw [h0, map_zero] at hre; linarith
    have hα_inv_le (n : ℕ) (hn : n ∈ A1) : ‖(α n)⁻¹‖ ≤ 2 := by
      have hnorm_ge : (1 / 2 : ℝ) ≤ ‖α n‖ :=
        (hα_re n hn).trans ((le_abs_self _).trans (RCLike.abs_re_le_norm _))
      rw [norm_inv, inv_le_iff_one_le_mul₀ (by linarith)]
      linarith
    -- For each sign vector `θ : A1 → Bool`, define `w_θ` (supported in `[M, ∞)`) and `f_θ`.
    let sgnA (θ : A1 → Bool) (n : ℕ) : 𝕜 :=
      if hn : n ∈ A1 then (boolSgn (θ ⟨n, hn⟩) : 𝕜) else 0
    let w_θ (θ : A1 → Bool) (j : ℕ) : TsirelsonSpace 𝕜 :=
      P_ge (∑ n ∈ A1, (sgnA θ n * u.coord n (e j)) • u n)
    let f_θ (θ : A1 → Bool) (j : ℕ) (z : TsirelsonSpace 𝕜) : 𝕜 :=
      ∑ n ∈ A1, sgnA θ n * (α n)⁻¹ * u n j * u.coord n z
    -- Average `∑ j ∈ J_B, y j * Re (f_θ θ j (w_θ θ j))` over `θ : A1 → Bool`.
    set cardA1 : ℕ := Fintype.card (A1 → Bool)
    have hcardA1_pos : (0 : ℝ) < (cardA1 : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := A1 → Bool)
    have havg_f (j : J_B) :
        (((cardA1 : ℝ)⁻¹ : ℝ) : 𝕜) * ∑ θ : A1 → Bool, f_θ θ j.val (w_θ θ j.val) =
          (u.proj A1 (e j.val)) j.val := by
      let termA (m₁ n₁ : ℕ) : 𝕜 :=
        (α m₁)⁻¹ * u m₁ j.val * u.coord n₁ (e j.val) * u.coord m₁ (P_ge (u n₁))
      have hterm (θ : A1 → Bool) :
          f_θ θ j.val (w_θ θ j.val) =
            ∑ m₁ ∈ A1, ∑ n₁ ∈ A1, (sgnA θ m₁ * sgnA θ n₁) * termA m₁ n₁ := by
        dsimp only [f_θ, w_θ, termA]
        refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
        have hPge_sum : P_ge (∑ n₁ ∈ A1, (sgnA θ n₁ * u.coord n₁ (e j.val)) • u n₁) =
            ∑ n₁ ∈ A1, (sgnA θ n₁ * u.coord n₁ (e j.val)) • P_ge (u n₁) := by
          simp only [P_ge, map_sum, map_smul, Finset.sum_sub_distrib, smul_sub]
        rw [hPge_sum, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n₁ _ ↦ ?_
        rw [map_smul, smul_eq_mul]; ring
      have hortho (m₁ n₁ : ℕ) (hm₁ : m₁ ∈ A1) (hn₁ : n₁ ∈ A1) :
          ∑ θ : A1 → Bool, sgnA θ m₁ * sgnA θ n₁ =
            if m₁ = n₁ then (cardA1 : 𝕜) else 0 := by
        by_cases heq : m₁ = n₁
        · subst heq
          simp only [↓reduceIte, sgnA, hm₁, ↓reduceDIte]
          have hsq (θ : A1 → Bool) :
              (boolSgn (θ ⟨m₁, hm₁⟩) : 𝕜) * (boolSgn (θ ⟨m₁, hm₁⟩) : 𝕜) = 1 := by
            exact_mod_cast boolSgn_sq (θ ⟨m₁, hm₁⟩)
          simp [hsq, cardA1]
        · simp only [heq, ↓reduceIte]
          let flip : (A1 → Bool) → (A1 → Bool) := fun θ x ↦
            if x = ⟨m₁, hm₁⟩ then !(θ x) else θ x
          have hflip_invol : Function.Involutive flip := fun θ ↦ by
            ext x; simp only [flip]; split_ifs <;> simp
          have hflip_neg (θ : A1 → Bool) :
              sgnA (flip θ) m₁ * sgnA (flip θ) n₁ = -(sgnA θ m₁ * sgnA θ n₁) := by
            have hne_sub : (⟨n₁, hn₁⟩ : A1) ≠ ⟨m₁, hm₁⟩ := fun h ↦
              heq (congrArg Subtype.val h).symm
            simp only [sgnA, hm₁, hn₁, ↓reduceDIte, flip, ↓reduceIte, hne_sub, boolSgn_not,
              RCLike.ofReal_neg, neg_mul]
          have hsum_neg :
              ∑ θ : A1 → Bool, sgnA θ m₁ * sgnA θ n₁ =
                -(∑ θ : A1 → Bool, sgnA θ m₁ * sgnA θ n₁) := by
            rw [← Finset.sum_neg_distrib]
            refine Fintype.sum_equiv hflip_invol.toPerm _ _ fun θ ↦ ?_
            exact neg_eq_iff_eq_neg.1 (hflip_neg θ).symm
          have htwo : (2 : 𝕜) * ∑ θ : A1 → Bool, sgnA θ m₁ * sgnA θ n₁ = 0 := by
            rw [two_mul]; exact add_eq_zero_iff_eq_neg.2 hsum_neg
          exact (mul_eq_zero.1 htwo).resolve_left two_ne_zero
      calc (((cardA1 : ℝ)⁻¹ : ℝ) : 𝕜) * ∑ θ : A1 → Bool, f_θ θ j.val (w_θ θ j.val)
          = (((cardA1 : ℝ)⁻¹ : ℝ) : 𝕜) * ∑ m₁ ∈ A1, ∑ n₁ ∈ A1,
              (∑ θ : A1 → Bool, sgnA θ m₁ * sgnA θ n₁) * termA m₁ n₁ := by
            congr 1
            calc ∑ θ : A1 → Bool, f_θ θ j.val (w_θ θ j.val)
                = ∑ θ : A1 → Bool, ∑ m₁ ∈ A1, ∑ n₁ ∈ A1,
                    (sgnA θ m₁ * sgnA θ n₁) * termA m₁ n₁ :=
                  Finset.sum_congr rfl fun θ _ ↦ hterm θ
              _ = ∑ m₁ ∈ A1, ∑ θ : A1 → Bool, ∑ n₁ ∈ A1,
                    (sgnA θ m₁ * sgnA θ n₁) * termA m₁ n₁ :=
                  Finset.sum_comm
              _ = ∑ m₁ ∈ A1, ∑ n₁ ∈ A1, ∑ θ : A1 → Bool,
                    (sgnA θ m₁ * sgnA θ n₁) * termA m₁ n₁ :=
                  Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_comm
              _ = ∑ m₁ ∈ A1, ∑ n₁ ∈ A1,
                    (∑ θ : A1 → Bool, sgnA θ m₁ * sgnA θ n₁) * termA m₁ n₁ :=
                  Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_congr rfl fun n₁ _ ↦
                    (Finset.sum_mul _ _ _).symm
        _ = ∑ m₁ ∈ A1, u.coord m₁ (e j.val) * u m₁ j.val := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m₁ hm₁ ↦ ?_
            rw [Finset.sum_eq_single m₁]
            · rw [hortho m₁ m₁ hm₁ hm₁]; simp only [↓reduceIte]
              have hne_c : (cardA1 : 𝕜) ≠ 0 := by exact_mod_cast hcardA1_pos.ne'
              have hinv_c : (((cardA1 : ℝ)⁻¹ : ℝ) : 𝕜) = (cardA1 : 𝕜)⁻¹ := by simp
              rw [hinv_c, ← mul_assoc, inv_mul_cancel₀ hne_c, one_mul]
              dsimp only [termA]
              change (α m₁)⁻¹ * u m₁ j.val * u.coord m₁ (e j.val) * α m₁ = _
              rw [show (α m₁)⁻¹ * u m₁ j.val * u.coord m₁ (e j.val) * α m₁ =
                  ((α m₁)⁻¹ * α m₁) * (u.coord m₁ (e j.val) * u m₁ j.val) by ring,
                inv_mul_cancel₀ (hα_ne m₁ hm₁), one_mul]
            · intro n₁ hn₁ hnm
              rw [hortho m₁ n₁ hm₁ hn₁]; simp [hnm.symm]
            · intro h; exact absurd hm₁ h
        _ = (u.proj A1 (e j.val)) j.val := by
            simp [GeneralSchauderBasis.proj_apply, TsirelsonConvexified.finset_sum_apply,
              TsirelsonConvexified.smul_apply]
    set S : ℝ := ∑ j ∈ J_B, y j
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ hy j
    have havg_real :
        (1 / 4 : ℝ) * S ≤
          (cardA1 : ℝ)⁻¹ * ∑ θ : A1 → Bool,
            ∑ j ∈ J_B, y j * RCLike.re (f_θ θ j (w_θ θ j)) := by
      have hcomm :
          (cardA1 : ℝ)⁻¹ * ∑ θ : A1 → Bool,
              ∑ j ∈ J_B, y j * RCLike.re (f_θ θ j (w_θ θ j)) =
            ∑ j : J_B, y j.val * RCLike.re ((u.proj A1 (e j.val)) j.val) := by
        rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_coe_sort J_B]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.mul_sum, ← mul_assoc, mul_comm (cardA1 : ℝ)⁻¹, mul_assoc]
        congr 1
        have hre_eq := congrArg (RCLike.re (K := 𝕜)) (havg_f j)
        rw [RCLike.re_ofReal_mul, map_sum] at hre_eq
        exact hre_eq
      rw [hcomm, show S = ∑ j : J_B, y j.val from (Finset.sum_coe_sort J_B y).symm,
        Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (hre_A1 j) (hy j.val)
    -- Pick a single `θ₀ : A1 → Bool` attaining at least the average.
    have hex_θ : ∃ θ₀ : A1 → Bool,
        (1 / 4 : ℝ) * S ≤ ∑ j ∈ J_B, y j * RCLike.re (f_θ θ₀ j (w_θ θ₀ j)) := by
      by_contra hall; push Not at hall
      have hlt : ∑ θ : A1 → Bool, ∑ j ∈ J_B, y j * RCLike.re (f_θ θ j (w_θ θ j)) <
          ∑ _θ : A1 → Bool, ((1 / 4 : ℝ) * S) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun θ _ ↦ hall θ
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hlt
      have hlt2 := mul_lt_mul_of_pos_left hlt (inv_pos.2 hcardA1_pos)
      rw [inv_mul_cancel_left₀ hcardA1_pos.ne'] at hlt2
      linarith
    obtain ⟨θ₀, hθ₀⟩ := hex_θ
    -- Bound norms of `w_θ θ₀ j` and `f_θ θ₀ j`.
    have hw_norm (j : ℕ) : ‖w_θ θ₀ j‖ ≤ 4 * K := by
      refine (hPge_norm _).trans ?_
      have hrew : ∑ n ∈ A1, (sgnA θ₀ n * u.coord n (e j)) • u n =
          ∑ n ∈ A1, sgnA θ₀ n • u.coord n (e j) • u n :=
        Finset.sum_congr rfl fun n _ ↦ mul_smul _ _ _
      rw [hrew]
      have h1 := norm_uncond_multiplier_le u A1 (sgnA θ₀) zero_le_one (fun n hn ↦ by
        simp only [sgnA, hn, ↓reduceDIte, RCLike.norm_ofReal, abs_boolSgn, le_rfl]) (e j)
      have he1 : ‖e j‖ = 1 := by simp [e]
      rw [he1, mul_one, mul_one] at h1
      exact h1
    have hf_norm (j : ℕ) (z : TsirelsonSpace 𝕜) :
        ‖f_θ θ₀ j z‖ ≤ 8 * K * ‖z‖ := by
      let c_θ (n : ℕ) : 𝕜 := sgnA θ₀ n * (α n)⁻¹
      have hcθ_le (n : ℕ) (hn : n ∈ A1) : ‖c_θ n‖ ≤ 2 := by
        dsimp only [c_θ]; rw [norm_mul]
        have hs1 : ‖sgnA θ₀ n‖ = 1 := by
          simp only [sgnA, hn, ↓reduceDIte, RCLike.norm_ofReal, abs_boolSgn]
        rw [hs1, one_mul]; exact hα_inv_le n hn
      let v_z : TsirelsonSpace 𝕜 := ∑ n ∈ A1, c_θ n • u.coord n z • u n
      have hcoord_vz : v_z j = f_θ θ₀ j z := by
        simp only [v_z, f_θ, c_θ, TsirelsonConvexified.finset_sum_apply,
          TsirelsonConvexified.smul_apply]
        exact Finset.sum_congr rfl fun n _ ↦ by ring
      rw [← hcoord_vz]
      calc ‖v_z j‖ ≤ ‖v_z‖ := TsirelsonConvexified.coord_norm_le_norm v_z j
        _ ≤ 4 * 2 * K * ‖z‖ := norm_uncond_multiplier_le u A1 c_θ (by norm_num) hcθ_le z
        _ = 8 * K * ‖z‖ := by ring
    -- Apply `exists_tail_l1_approx` to `w_θ θ₀` on `Fin J_B.card` (`J_B.card ≤ M`).
    set L : ℕ := r_gap * M
    have hL1 : 1 ≤ L := Nat.mul_pos (by omega) hM1
    have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
    have hL2 : L ^ 2 ≤ 2 ^ (2 ^ M) := by
      have hr_lt : r_gap < 2 ^ r_gap := Nat.lt_two_pow_self
      have hM_lt : M < 2 ^ M := Nat.lt_two_pow_self
      have hL_le : L ≤ 2 ^ (r_gap + M) := by
        rw [pow_add]; exact Nat.mul_le_mul hr_lt.le hM_lt.le
      have hexp : 2 * (r_gap + M) ≤ 2 ^ M := by
        have h4M : 4 * M ≤ 2 ^ M := four_mul_le_two_pow_one (by omega)
        omega
      calc L ^ 2 ≤ (2 ^ (r_gap + M)) ^ 2 := Nat.pow_le_pow_left hL_le 2
        _ = 2 ^ (2 * (r_gap + M)) := by rw [← pow_mul, mul_comm]
        _ ≤ 2 ^ (2 ^ M) := Nat.pow_le_pow_right (by norm_num) hexp
    let φ : Fin J_B.card ≃ J_B := (Fintype.equivFinOfCardEq (Fintype.card_coe J_B)).symm
    let wVec (i : Fin J_B.card) : TsirelsonSpace 𝕜 := w_θ θ₀ (φ i).val
    obtain ⟨Γ, hFΓ, hDΓ, eΓ, Y, heΓ_norm, herr, hl1⟩ :=
      exists_tail_l1_approx hM1 hJB_le_M hL1 hL2 wVec (fun i k hk ↦ hPge_tail _ k hk)
    have hsum_w_le : ∑ i : Fin J_B.card, ‖wVec i‖ ≤ 4 * K * (M : ℝ) := by
      calc ∑ i : Fin J_B.card, ‖wVec i‖
          ≤ ∑ _i : Fin J_B.card, (4 * K) := Finset.sum_le_sum fun i _ ↦ hw_norm (φ i).val
        _ = (J_B.card : ℝ) * (4 * K) := by simp
        _ ≤ (M : ℝ) * (4 * K) := mul_le_mul_of_nonneg_right (by exact_mod_cast hJB_le_M)
            (by positivity)
        _ = 4 * K * (M : ℝ) := by ring
    have herr_le (i : Fin J_B.card) :
        ‖wVec i - ∑ γ : Γ, Y i γ • eΓ γ‖ ≤ 8 * K * (M : ℝ) / (L : ℝ) := by
      calc ‖wVec i - ∑ γ : Γ, Y i γ • eΓ γ‖
          ≤ (2 / (L : ℝ)) * (4 * K * (M : ℝ)) :=
            (herr i).trans (mul_le_mul_of_nonneg_left hsum_w_le (by positivity))
        _ = 8 * K * (M : ℝ) / (L : ℝ) := by ring
    have hL_ge : 122880 * C₂ * K * (M : ℝ) ≤ (L : ℝ) := by
      have hr_ge : 122880 * C₂ * K ≤ (r_gap : ℝ) :=
        (Nat.le_ceil _).trans (by dsimp only [r_gap]; push_cast; linarith)
      have hL_eq : (L : ℝ) = (r_gap : ℝ) * (M : ℝ) := by dsimp only [L]; push_cast; rfl
      rw [hL_eq]; exact mul_le_mul_of_nonneg_right hr_ge (Nat.cast_nonneg M)
    have hferr (i : Fin J_B.card) :
        ‖f_θ θ₀ (φ i).val (wVec i - ∑ γ : Γ, Y i γ • eΓ γ)‖ ≤ 1 / 8 := by
      calc ‖f_θ θ₀ (φ i).val (wVec i - ∑ γ : Γ, Y i γ • eΓ γ)‖
          ≤ 8 * K * (8 * K * (M : ℝ) / (L : ℝ)) :=
            (hf_norm _ _).trans (mul_le_mul_of_nonneg_left (herr_le i) (by positivity))
        _ = 64 * K ^ 2 * (M : ℝ) / (L : ℝ) := by ring
        _ ≤ 1 / 8 := by
            rw [div_le_iff₀ hLpos]
            have hC2_ge : 8648 * K = C₂ := rfl
            have hMnn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
            nlinarith
    -- Apply Grothendieck's inequality to `Z i γ = (y (φ i).val : 𝕜) * Y i γ`.
    let Z : Matrix (Fin J_B.card) Γ 𝕜 := Matrix.of fun i γ ↦ (y (φ i).val : 𝕜) * Y i γ
    let uVec : Fin J_B.card → EuclideanSpace 𝕜 (Fin J_B.card) :=
      fun i ↦ EuclideanSpace.single i (1 : 𝕜)
    let vVec : Γ → EuclideanSpace 𝕜 (Fin J_B.card) := fun γ ↦
      ((C₂ : 𝕜)⁻¹) • WithLp.toLp 2 (fun i : Fin J_B.card ↦ f_θ θ₀ (φ i).val (eΓ γ))
    have hu_norm (i : Fin J_B.card) : ‖uVec i‖ ≤ 1 := by
      have hsq : ‖uVec i‖ ^ 2 ≤ 1 := by
        rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single i]
        · simp [uVec]
        · intro i' _ hi'; simp [uVec, hi']
        · intro h; exact absurd (Finset.mem_univ _) h
      exact (sq_le_one_iff₀ (norm_nonneg _)).1 hsq
    have hv_norm (γ : Γ) : ‖vVec γ‖ ≤ 1 := by
      let c_θ (n : ℕ) : 𝕜 := sgnA θ₀ n * (α n)⁻¹
      have hcθ_le (n : ℕ) (hn : n ∈ A1) : ‖c_θ n‖ ≤ 2 := by
        dsimp only [c_θ]; rw [norm_mul]
        have hs1 : ‖sgnA θ₀ n‖ = 1 := by
          simp only [sgnA, hn, ↓reduceDIte, RCLike.norm_ofReal, abs_boolSgn]
        rw [hs1, one_mul]; exact hα_inv_le n hn
      let v_γ : TsirelsonSpace 𝕜 := ∑ n ∈ A1, c_θ n • u.coord n (eΓ γ) • u n
      have hvγ_norm : ‖v_γ‖ ≤ 8 * K := by
        calc ‖v_γ‖ ≤ 4 * 2 * K * ‖eΓ γ‖ :=
              norm_uncond_multiplier_le u A1 c_θ (by norm_num) hcθ_le (eΓ γ)
          _ = 8 * K := by rw [heΓ_norm γ]; ring
      have hvγ_coord (j : ℕ) : v_γ j = f_θ θ₀ j (eΓ γ) := by
        simp only [v_γ, f_θ, c_θ, TsirelsonConvexified.finset_sum_apply,
          TsirelsonConvexified.smul_apply]
        exact Finset.sum_congr rfl fun n _ ↦ by ring
      have htoLp_le :
          ‖WithLp.toLp 2 (fun i : Fin J_B.card ↦ f_θ θ₀ (φ i).val (eΓ γ))‖ ≤ C₂ := by
        rw [PiLp.norm_eq_of_L2]
        have hsum_eq : ∑ i : Fin J_B.card, ‖f_θ θ₀ (φ i).val (eΓ γ)‖ ^ 2 =
            ∑ j ∈ J_B, ‖v_γ j‖ ^ 2 := by
          rw [← Finset.sum_coe_sort J_B (fun j ↦ ‖v_γ j‖ ^ 2), ← Equiv.sum_comp φ]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [hvγ_coord]
        rw [hsum_eq]
        calc Real.sqrt (∑ j ∈ J_B, ‖v_γ j‖ ^ 2)
            ≤ 1081 * ‖v_γ‖ := sqrt_sum_coord_sq_le_two_concave v_γ J_B
          _ ≤ 1081 * (8 * K) := mul_le_mul_of_nonneg_left hvγ_norm (by norm_num)
          _ = C₂ := by dsimp only [C₂]; ring
      rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hC₂_pos,
        inv_mul_le_iff₀ hC₂_pos, mul_one]
      exact htoLp_le
    have hbilin : ∀ (s : Fin J_B.card → 𝕜) (t : Γ → 𝕜),
        (∀ i, ‖s i‖ ≤ 1) → (∀ γ, ‖t γ‖ ≤ 1) →
        ‖∑ i : Fin J_B.card, ∑ γ : Γ, Z i γ * s i * t γ‖ ≤
          60 * (4 * K * tNorm (Tsirelson.restrict (Finset.Ico N M) y) +
            (8 * K * (M : ℝ) / (L : ℝ)) * S) := by
      intro s t hs ht
      let c_s (i : Fin J_B.card) : 𝕜 := s i * (y (φ i).val : 𝕜)
      have h1 : ‖∑ i : Fin J_B.card, ∑ γ : Γ, Z i γ * s i * t γ‖ ≤
          ∑ γ : Γ, ‖∑ i : Fin J_B.card, c_s i * Y i γ‖ := by
        rw [Finset.sum_comm]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ _ ↦ ?_)
        have hfac : ∑ i : Fin J_B.card, Z i γ * s i * t γ =
            (∑ i : Fin J_B.card, c_s i * Y i γ) * t γ := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [Z, c_s, Matrix.of_apply]; ring
        rw [hfac, norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (ht γ)
      have h2 : ∑ γ : Γ, ‖∑ i : Fin J_B.card, c_s i * Y i γ‖ ≤
          60 * ‖∑ i : Fin J_B.card, c_s i • ∑ γ : Γ, Y i γ • eΓ γ‖ := by
        have hEq : ∑ γ : Γ, (∑ i : Fin J_B.card, c_s i * Y i γ) • eΓ γ =
            ∑ i : Fin J_B.card, c_s i • ∑ γ : Γ, Y i γ • eΓ γ := by
          simp_rw [Finset.smul_sum, smul_smul, Finset.sum_smul]; exact Finset.sum_comm
        rw [← hEq]; exact hl1 _
      have hw_sum_le :
          ‖∑ i : Fin J_B.card, c_s i • wVec i‖ ≤
            4 * K * tNorm (Tsirelson.restrict (Finset.Ico N M) y) := by
        let x_s : TsirelsonSpace 𝕜 := ∑ i : Fin J_B.card, c_s i • e (φ i).val
        have hEq : ∑ i : Fin J_B.card, c_s i • wVec i =
            P_ge (∑ n ∈ A1, sgnA θ₀ n • u.coord n x_s • u n) := by
          have hPge_lin : ∑ i : Fin J_B.card, c_s i • wVec i =
              P_ge (∑ i : Fin J_B.card, c_s i •
                ∑ n ∈ A1, (sgnA θ₀ n * u.coord n (e (φ i).val)) • u n) := by
            simp only [wVec, w_θ, P_ge, map_sum, map_smul, Finset.sum_sub_distrib, smul_sub]
          rw [hPge_lin]; congr 1
          simp_rw [Finset.smul_sum, smul_smul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          simp only [x_s, map_sum, map_smul, smul_eq_mul, Finset.mul_sum, Finset.sum_smul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          congr 1; ring
        rw [hEq]
        refine (hPge_norm _).trans ?_
        have hmult := norm_uncond_multiplier_le u A1 (sgnA θ₀) zero_le_one (fun n hn ↦ by
          simp only [sgnA, hn, ↓reduceDIte, RCLike.norm_ofReal, abs_boolSgn, le_rfl]) x_s
        rw [mul_one] at hmult
        refine hmult.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        rw [norm_eq_tNorm_one]
        refine tNorm_mono (tENorm_restrict_lt_top (Finset.Ico N M) y) fun k ↦ ?_
        have hcoord : x_s k = if hk : k ∈ J_B then c_s (φ.symm ⟨k, hk⟩) else 0 := by
          simp only [x_s, TsirelsonConvexified.finset_sum_apply, TsirelsonConvexified.smul_apply,
            e, TsirelsonConvexified.basisVec_apply, Pi.single_apply]
          by_cases hk : k ∈ J_B
          · simp only [hk, ↓reduceDIte]
            rw [Finset.sum_eq_single (φ.symm ⟨k, hk⟩)]
            · simp
            · intro i _ hi
              have hne : k ≠ (φ i).val := fun h ↦
                hi (by rw [← Equiv.symm_apply_apply φ i]; congr 1; exact Subtype.ext h.symm)
              simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp only [hk, ↓reduceDIte]
            exact Finset.sum_eq_zero fun i _ ↦ by
              have hne : k ≠ (φ i).val := fun h ↦ hk (h ▸ (φ i).property)
              simp [hne]
        rw [hcoord, restrict_apply]
        by_cases hk : k ∈ J_B
        · have hkI : k ∈ Finset.Ico N M := (Finset.mem_filter.1 hk).1
          simp only [hk, hkI, ↓reduceDIte, ↓reduceIte, c_s, norm_mul, RCLike.norm_ofReal,
            abs_of_nonneg (hy k), Equiv.apply_symm_apply]
          rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) (hy k))]
          exact mul_le_of_le_one_left (hy k) (hs _)
        · simp only [hk, ↓reduceDIte, norm_zero, abs_zero]
          exact abs_nonneg _
      have herr_sum :
          ‖(∑ i : Fin J_B.card, c_s i • ∑ γ : Γ, Y i γ • eΓ γ) -
            ∑ i : Fin J_B.card, c_s i • wVec i‖ ≤
              (8 * K * (M : ℝ) / (L : ℝ)) * S := by
        have hsub : (∑ i : Fin J_B.card, c_s i • ∑ γ : Γ, Y i γ • eΓ γ) -
            ∑ i : Fin J_B.card, c_s i • wVec i =
            ∑ i : Fin J_B.card, c_s i • ((∑ γ : Γ, Y i γ • eΓ γ) - wVec i) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ (smul_sub _ _ _).symm
        have hS_eq : S = ∑ i : Fin J_B.card, y (φ i).val := by
          dsimp only [S]; rw [← Finset.sum_coe_sort J_B y, ← Equiv.sum_comp φ]
        rw [hsub, hS_eq, Finset.mul_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [norm_smul, norm_sub_rev]
        have hcs_norm : ‖c_s i‖ = ‖s i‖ * y (φ i).val := by
          dsimp only [c_s]
          rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (hy _)]
        rw [hcs_norm]
        calc ‖s i‖ * y (φ i).val * ‖wVec i - ∑ γ : Γ, Y i γ • eΓ γ‖
            ≤ 1 * y (φ i).val * (8 * K * (M : ℝ) / (L : ℝ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_right (hs i) (hy _))
                (herr_le i) (norm_nonneg _) (mul_nonneg zero_le_one (hy _))
          _ = 8 * K * (M : ℝ) / (L : ℝ) * y (φ i).val := by ring
      have htri :
          ‖∑ i : Fin J_B.card, c_s i • ∑ γ : Γ, Y i γ • eΓ γ‖ ≤
            4 * K * tNorm (Tsirelson.restrict (Finset.Ico N M) y) +
              (8 * K * (M : ℝ) / (L : ℝ)) * S := by
        have := norm_sub_norm_le
          (∑ i : Fin J_B.card, c_s i • ∑ γ : Γ, Y i γ • eΓ γ)
          (∑ i : Fin J_B.card, c_s i • wVec i)
        linarith
      exact (h1.trans h2).trans (mul_le_mul_of_nonneg_left htri (by norm_num))
    have hgroth := Matrix.norm_sum_sum_mul_inner_le_sixteen_mul Z hbilin hu_norm hv_norm
    have hinner_eq :
        ∑ i : Fin J_B.card, ∑ γ : Γ, Z i γ * ⟪uVec i, vVec γ⟫_𝕜 =
          ((C₂ : 𝕜)⁻¹) * ∑ i : Fin J_B.card,
            (y (φ i).val : 𝕜) * f_θ θ₀ (φ i).val (∑ γ : Γ, Y i γ • eΓ γ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hlin : f_θ θ₀ (φ i).val (∑ γ : Γ, Y i γ • eΓ γ) =
          ∑ γ : Γ, Y i γ * f_θ θ₀ (φ i).val (eΓ γ) := by
        simp only [f_θ, map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring
      rw [hlin, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      have hip :
          ⟪uVec i, vVec γ⟫_𝕜 = ((C₂ : 𝕜)⁻¹) * f_θ θ₀ (φ i).val (eΓ γ) := by
        dsimp only [uVec, vVec]
        rw [inner_smul_right, EuclideanSpace.inner_single_left, map_one, one_mul]
      rw [hip]; dsimp only [Z, Matrix.of_apply]; ring
    have hlhs_ge :
        (8 * C₂)⁻¹ * S ≤ ‖∑ i : Fin J_B.card, ∑ γ : Γ, Z i γ * ⟪uVec i, vVec γ⟫_𝕜‖ := by
      rw [hinner_eq, norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos hC₂_pos]
      have hsum_re : (1 / 8 : ℝ) * S ≤
          RCLike.re (∑ i : Fin J_B.card,
            (y (φ i).val : 𝕜) * f_θ θ₀ (φ i).val (∑ γ : Γ, Y i γ • eΓ γ)) := by
        have hS_eq : S = ∑ i : Fin J_B.card, y (φ i).val := by
          dsimp only [S]; rw [← Finset.sum_coe_sort J_B y, ← Equiv.sum_comp φ]
        have hθ₀_i : (1 / 4 : ℝ) * S ≤
            ∑ i : Fin J_B.card, y (φ i).val * RCLike.re (f_θ θ₀ (φ i).val (wVec i)) := by
          rwa [← Finset.sum_coe_sort J_B
              (fun j ↦ y j * RCLike.re (f_θ θ₀ j (w_θ θ₀ j))),
            ← Equiv.sum_comp φ] at hθ₀
        have hdiff_le :
            ∑ i : Fin J_B.card,
                y (φ i).val * (RCLike.re (f_θ θ₀ (φ i).val (wVec i)) -
                  RCLike.re (f_θ θ₀ (φ i).val (∑ γ : Γ, Y i γ • eΓ γ))) ≤
              (1 / 8 : ℝ) * S := by
          rw [hS_eq, Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hlin_sub :
              f_θ θ₀ (φ i).val (wVec i) - f_θ θ₀ (φ i).val (∑ γ : Γ, Y i γ • eΓ γ) =
                f_θ θ₀ (φ i).val (wVec i - ∑ γ : Γ, Y i γ • eΓ γ) := by
            simp only [f_θ, map_sub, ← Finset.sum_sub_distrib, mul_sub]
          have hre_sub : RCLike.re (f_θ θ₀ (φ i).val (wVec i)) -
              RCLike.re (f_θ θ₀ (φ i).val (∑ γ : Γ, Y i γ • eΓ γ)) ≤ 1 / 8 := by
            rw [← map_sub, hlin_sub]
            exact (le_abs_self _).trans ((RCLike.abs_re_le_norm _).trans (hferr i))
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right hre_sub (hy _)
        have hre_sum :
            RCLike.re (∑ i : Fin J_B.card,
                (y (φ i).val : 𝕜) * f_θ θ₀ (φ i).val (∑ γ : Γ, Y i γ • eΓ γ)) =
              ∑ i : Fin J_B.card,
                y (φ i).val * RCLike.re (f_θ θ₀ (φ i).val (∑ γ : Γ, Y i γ • eΓ γ)) := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun i _ ↦ RCLike.re_ofReal_mul _ _
        rw [hre_sum]
        have hsub_eq :
            ∑ i : Fin J_B.card, y (φ i).val * RCLike.re (f_θ θ₀ (φ i).val (wVec i)) -
              ∑ i : Fin J_B.card,
                y (φ i).val * RCLike.re (f_θ θ₀ (φ i).val (∑ γ : Γ, Y i γ • eΓ γ)) =
              ∑ i : Fin J_B.card, y (φ i).val *
                (RCLike.re (f_θ θ₀ (φ i).val (wVec i)) -
                  RCLike.re (f_θ θ₀ (φ i).val (∑ γ : Γ, Y i γ • eΓ γ))) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ (mul_sub _ _ _).symm
        linarith only [hθ₀_i, hdiff_le, hsub_eq]
      have hsum_norm : (1 / 8 : ℝ) * S ≤
          ‖∑ i : Fin J_B.card,
            (y (φ i).val : 𝕜) * f_θ θ₀ (φ i).val (∑ γ : Γ, Y i γ • eΓ γ)‖ :=
        hsum_re.trans ((le_abs_self _).trans (RCLike.abs_re_le_norm _))
      calc (8 * C₂)⁻¹ * S = C₂⁻¹ * ((1 / 8 : ℝ) * S) := by ring
        _ ≤ C₂⁻¹ * ‖∑ i : Fin J_B.card,
              (y (φ i).val : 𝕜) * f_θ θ₀ (φ i).val (∑ γ : Γ, Y i γ • eΓ γ)‖ :=
            mul_le_mul_of_nonneg_left hsum_norm (inv_nonneg.2 hC₂_pos.le)
    have hcomb : S ≤ 30720 * C₂ * K * tNorm (Tsirelson.restrict (Finset.Ico N M) y) +
        (61440 * C₂ * K * (M : ℝ) / (L : ℝ)) * S := by
      have h1 := hlhs_ge.trans hgroth
      have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 8 * C₂ by positivity)
      rw [← mul_assoc, mul_inv_cancel₀ (by positivity : (8 * C₂) ≠ 0), one_mul] at h2
      calc S ≤ 8 * C₂ * (16 * (60 * (4 * K * tNorm (Tsirelson.restrict (Finset.Ico N M) y) +
              (8 * K * (M : ℝ) / (L : ℝ)) * S))) := h2
        _ = 30720 * C₂ * K * tNorm (Tsirelson.restrict (Finset.Ico N M) y) +
              (61440 * C₂ * K * (M : ℝ) / (L : ℝ)) * S := by ring
    have hcoef_le : 61440 * C₂ * K * (M : ℝ) / (L : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hLpos]; linarith only [hL_ge]
    have hS_le : S ≤ 61440 * C₂ * K * tNorm (Tsirelson.restrict (Finset.Ico N M) y) := by
      have hhalf : (61440 * C₂ * K * (M : ℝ) / (L : ℝ)) * S ≤ (1 / 2 : ℝ) * S :=
        mul_le_mul_of_nonneg_right hcoef_le hS_nn
      linarith only [hcomb, hhalf]
    exact hS_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (tNorm_nonneg _))
  calc ∑ j ∈ Finset.Ico N M, y j
      = ∑ j ∈ J_A, y j + ∑ j ∈ J_B, y j := hsplit
    _ ≤ 2 * (D : ℝ) * tNorm (Tsirelson.restrict (Finset.Ico N M) y) +
          C_B * tNorm (Tsirelson.restrict (Finset.Ico N M) y) := add_le_add hpartA hpartB
    _ = C_gap * tNorm (Tsirelson.restrict (Finset.Ico N M) y) := by dsimp only [C_gap]; ring

/-! ### Part 2: Block Sequence and BCLT Upper Bound in `TsirelsonSpace 𝕜` -/

/-- The exponentially growing block endpoints `p 0 = 1`,
`p (r + 1) = max (2 * p r) (medianIdx1 u ((permEquiv1 u).symm (p r)) + 1)`. -/
noncomputable def blockSeq1
    (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonSpace 𝕜)) : ℕ → ℕ
  | 0 => 1
  | r + 1 =>
    max (2 * blockSeq1 u r) (medianIdx1 u ((permEquiv1 u).symm (blockSeq1 u r)) + 1)

private lemma blockSeq1_ge_two_pow
    (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonSpace 𝕜)) (r : ℕ) :
    2 ^ r ≤ blockSeq1 u r := by
  induction r with
  | zero => simp [blockSeq1]
  | succ r ih =>
    have h1 : 2 * blockSeq1 u r ≤ blockSeq1 u (r + 1) := le_max_left _ _
    have h2 : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
    omega

private lemma blockSeq1_strictMono
    (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonSpace 𝕜)) :
    StrictMono (blockSeq1 u) :=
  strictMono_nat_of_lt_succ fun r ↦ by
    have hpos : 1 ≤ blockSeq1 u r := Nat.one_le_two_pow.trans (blockSeq1_ge_two_pow u r)
    have h2 : 2 * blockSeq1 u r ≤ blockSeq1 u (r + 1) := le_max_left _ _
    omega

private lemma blockSeq1_l1_bound
    (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonSpace 𝕜))
    {C_gap : ℝ} (hCgap_pos : 0 < C_gap)
    (hgap_all : ∀ {N M : ℕ}, 1 ≤ N → N ≤ M →
      (∀ n, N ≤ permEquiv1 u n → M ≤ medianIdx1 u n) →
      ∀ {y : ℕ → ℝ}, (∀ j, 0 ≤ y j) →
        ∑ j ∈ Finset.Ico N M, y j ≤ C_gap * tNorm (Tsirelson.restrict (Finset.Ico N M) y))
    (r : ℕ) {y : ℕ → ℝ} (hy : ∀ j, 0 ≤ y j) :
    ∑ j ∈ Finset.Ico (blockSeq1 u r) (blockSeq1 u (r + 1)), y j ≤
      (2 + C_gap + 1) *
        tNorm (Tsirelson.restrict (Finset.Ico (blockSeq1 u r) (blockSeq1 u (r + 1))) y) := by
  set p := blockSeq1 u
  set M := medianIdx1 u ((permEquiv1 u).symm (p r))
  have hpr1 : 1 ≤ p r := Nat.one_le_two_pow.trans (blockSeq1_ge_two_pow u r)
  by_cases hcase : p (r + 1) = 2 * p r
  · rw [hcase]
    have h1 := sum_le_two_mul_tNorm_of_card_le_one (S := Finset.Ico (p r) (2 * p r)) hy
      fun j hj ↦ by
        rw [Nat.card_Ico]; have := (Finset.mem_Ico.1 hj).1; omega
    have hle : (2 : ℝ) ≤ 2 + C_gap + 1 := by linarith
    exact h1.trans (mul_le_mul_of_nonneg_right hle (tNorm_nonneg _))
  · have hEq : p (r + 1) = M + 1 := by
      have hmax : p (r + 1) = max (2 * p r) (M + 1) := rfl
      rcases max_choice (2 * p r) (M + 1) with h1 | h2
      · exact absurd (hmax.trans h1) hcase
      · exact hmax.trans h2
    have hprM : p r ≤ M := by
      have hgt : 2 * p r < M + 1 := by
        have hge : 2 * p r ≤ p (r + 1) := le_max_left _ _
        omega
      omega
    have hsum_split :
        ∑ j ∈ Finset.Ico (p r) (p (r + 1)), y j =
          ∑ j ∈ Finset.Ico (p r) M, y j + y M := by
      rw [hEq, Finset.sum_Ico_succ_top hprM]
    have hgap_part :
        ∑ j ∈ Finset.Ico (p r) M, y j ≤
          C_gap * tNorm (Tsirelson.restrict (Finset.Ico (p r) (p (r + 1))) y) := by
      have h1 := hgap_all hpr1 hprM (fun n hn ↦ by
        have hmono := medianIdx1_mono_permEquiv1_symm u hn
        simpa [M] using hmono) hy
      have h2 : tNorm (Tsirelson.restrict (Finset.Ico (p r) M) y) ≤
          tNorm (Tsirelson.restrict (Finset.Ico (p r) (p (r + 1))) y) :=
        tNorm_mono (tENorm_restrict_lt_top _ _) fun j ↦ by
          simp only [restrict_apply]
          by_cases hj : j ∈ Finset.Ico (p r) M
          · have hj' : j ∈ Finset.Ico (p r) (p (r + 1)) := by
              rw [hEq, Finset.mem_Ico]; have := Finset.mem_Ico.1 hj; omega
            simp [hj, hj']
          · simp [hj]
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hCgap_pos.le)
    have hsingle : y M ≤ tNorm (Tsirelson.restrict (Finset.Ico (p r) (p (r + 1))) y) := by
      have hM_mem : M ∈ Finset.Ico (p r) (p (r + 1)) := by rw [hEq, Finset.mem_Ico]; omega
      have h1 := abs_le_tNorm_one (tENorm_restrict_lt_top (Finset.Ico (p r) (p (r + 1))) y) M
      simpa [restrict_apply, hM_mem, abs_of_nonneg (hy M)] using h1
    have hnn := tNorm_nonneg (Tsirelson.restrict (Finset.Ico (p r) (p (r + 1))) y)
    linarith

/-- **BCLT Upper Bound for `T`**: for every normalized unconditional Schauder basis `u` of
`TsirelsonSpace 𝕜`, there exists `C > 0` such that for every finite set `A` and scalars `a`,
`‖∑ n ∈ A, a n • u n‖ ≤ C * ‖∑ n ∈ A, a n • e_{π n}‖` along `π = permEquiv1 u`. -/
theorem bclt_one_upper_bound
    (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonSpace 𝕜))
    (hu : u.IsNormalized) :
    ∃ C > 0, ∀ (A : Finset ℕ) (a : ℕ → 𝕜),
      ‖∑ n ∈ A, a n • u n‖ ≤
        C * ‖∑ n ∈ A, a n • TsirelsonConvexified.basisVec 𝕜 1 (permEquiv1 u n)‖ := by
  classical
  obtain ⟨C_lm, hClm_pos, hlm⟩ := norm_le_latticeMax_trunc u hu
  obtain ⟨C_gap, hCgap_pos, hgap_all⟩ := gap_l1_bound_one u hu
  set π := permEquiv1 u
  set m := medianIdx1 u
  set C_lump : ℝ := 2 + C_gap + 1
  have hClump_pos : 0 < C_lump := by positivity
  let C_total : ℝ := C_lm * (1 + 1 + 144 + 216 * C_lump)
  refine ⟨C_total, by positivity, fun A a ↦ ?_⟩
  rw [norm_sum_basisVec_perm_eq_tNorm_one π A a]
  let c (k : ℕ) : ℝ := if π.symm k ∈ A then ‖a (π.symm k)‖ else 0
  have hc_nn (k : ℕ) : 0 ≤ c k := by simp only [c]; split_ifs <;> positivity
  have hc_fin : tENorm c < ⊤ := by
    have hEq : c = Tsirelson.restrict (A.image π) c := by
      ext k; simp only [restrict_apply, c]
      by_cases hk : π.symm k ∈ A
      · have hmem : k ∈ A.image π := Finset.mem_image.2 ⟨π.symm k, hk, by simp⟩
        simp [hk, hmem]
      · simp [hk]
    rw [hEq]; exact tENorm_restrict_lt_top _ _
  have hc_le_tNorm (k : ℕ) : c k ≤ tNorm c := by
    simpa [abs_of_nonneg (hc_nn k)] using abs_le_tNorm_one hc_fin k
  -- Apply `norm_le_latticeMax_trunc` with `Q n j := j ≤ m n`.
  have hL_mass (n : ℕ) (_ : n ∈ A) :
      (1 / 4 : ℝ) ≤ ∑' j, if j ≤ m n then biorthRe u n j else 0 := by
    have h1 := half_le_tsum_biorthRe_left u n
    linarith
  have hlm_left := hlm A a (fun n j ↦ j ≤ m n) hL_mass
  let S_L : ℕ → ℝ := latticeMaxFun A a u (fun n j ↦ j ≤ m n)
  have hSL_nn (j : ℕ) : 0 ≤ S_L j := latticeMaxFun_nonneg A a u _ j
  let sPos : Finset ℕ := (A.image π).filter (1 ≤ ·)
  -- For Piece 3 (`1 ≤ j ≤ k`), pick an argmax `kStar j` to make column sums `≤ 1`.
  let val3 (j k : ℕ) : ℝ := if 1 ≤ j ∧ j ≤ k then c k * ‖u (π.symm k) j‖ else 0
  let s3 (j : ℕ) : Finset ℕ := sPos.filter fun k ↦ 1 ≤ j ∧ j ≤ k
  have hkStar_ex (j : ℕ) :
      ∃ k₀ : ℕ, (s3 j).Nonempty →
        k₀ ∈ s3 j ∧ ∀ k ∈ s3 j, val3 j k ≤ val3 j k₀ := by
    by_cases hne : (s3 j).Nonempty
    · obtain ⟨k₀, hk₀, hmax⟩ := (s3 j).exists_max_image (val3 j) hne
      exact ⟨k₀, fun _ ↦ ⟨hk₀, hmax⟩⟩
    · exact ⟨0, fun h ↦ absurd h hne⟩
  choose kStar hkStar using hkStar_ex
  let x3 (k j : ℕ) : ℝ :=
    if k = kStar j ∧ 1 ≤ j ∧ j ≤ k then ‖u (π.symm k) j‖ else 0
  let P1 (j : ℕ) : ℝ := if j = 0 then tNorm c else 0
  let P2 (j : ℕ) : ℝ := c 0 * ‖u (π.symm 0) j‖
  let P3 (j : ℕ) : ℝ := ∑ k ∈ sPos, c k * x3 k j
  let P4 (j : ℕ) : ℝ :=
    ∑ k ∈ sPos, c k * (if k < j ∧ j ≤ m (π.symm k) then ‖u (π.symm k) j‖ else 0)
  have hP1_nn (j : ℕ) : 0 ≤ P1 j := by
    simp only [P1]; split_ifs <;> [exact tNorm_nonneg c; exact le_rfl]
  have hP2_nn (j : ℕ) : 0 ≤ P2 j := mul_nonneg (hc_nn 0) (norm_nonneg _)
  have hP3_nn (j : ℕ) : 0 ≤ P3 j :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hc_nn k) (by simp only [x3]; split_ifs <;> positivity)
  have hP4_nn (j : ℕ) : 0 ≤ P4 j :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hc_nn k) (by split_ifs <;> positivity)
  -- Pointwise bound `S_L j ≤ P1 j + P2 j + P3 j + P4 j`.
  have hSL_le_sum (j : ℕ) : S_L j ≤ P1 j + P2 j + P3 j + P4 j := by
    dsimp only [S_L]
    rw [latticeMaxFun_eq]
    set rhs : ℝ := P1 j + P2 j + P3 j + P4 j
    have hrhs_nn : 0 ≤ rhs := by linarith [hP1_nn j, hP2_nn j, hP3_nn j, hP4_nn j]
    change ((A.sup fun n ↦ if j ≤ m n then ‖a n‖₊ * ‖u n j‖₊ else 0 : ℝ≥0) : ℝ) ≤ rhs
    suffices hsup :
        (A.sup fun n ↦ if j ≤ m n then ‖a n‖₊ * ‖u n j‖₊ else 0) ≤
          (⟨rhs, hrhs_nn⟩ : ℝ≥0) from hsup
    refine Finset.sup_le fun n hn ↦ ?_
    change ((if j ≤ m n then ‖a n‖₊ * ‖u n j‖₊ else 0 : ℝ≥0) : ℝ) ≤ rhs
    split_ifs with hjm
    · push_cast
      have hu_le1 : ‖u n j‖ ≤ 1 :=
        (TsirelsonConvexified.coord_norm_le_norm (u n) j).trans_eq
          (GeneralSchauderBasis.isNormalized_iff.1 hu n)
      by_cases hj0 : j = 0
      · have h1 : ‖a n‖ * ‖u n j‖ ≤ tNorm c := by
          calc ‖a n‖ * ‖u n j‖
              ≤ ‖a n‖ * 1 := mul_le_mul_of_nonneg_left hu_le1 (norm_nonneg _)
            _ = c (π n) := by simp [c, hn]
            _ ≤ tNorm c := hc_le_tNorm (π n)
        have hP1_eq : P1 j = tNorm c := by simp [P1, hj0]
        dsimp only [rhs]; linarith [hP2_nn j, hP3_nn j, hP4_nn j]
      · have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.2 hj0
        by_cases hk0 : π n = 0
        · have hn0 : n = π.symm 0 := by rw [← hk0]; simp
          have hP2_eq : P2 j = ‖a n‖ * ‖u n j‖ := by
            simp only [P2, ← hn0, c, hn, ↓reduceIte]
          dsimp only [rhs]; linarith [hP1_nn j, hP3_nn j, hP4_nn j]
        · have hk1 : 1 ≤ π n := Nat.one_le_iff_ne_zero.2 hk0
          have hk_sPos : π n ∈ sPos :=
            Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨n, hn, rfl⟩, hk1⟩
          have hc_eq : c (π n) = ‖a n‖ := by simp [c, hn]
          by_cases hjk : j ≤ π n
          · have hk_s3 : π n ∈ s3 j := Finset.mem_filter.2 ⟨hk_sPos, hj1, hjk⟩
            obtain ⟨hk0_mem, hk0_max⟩ := hkStar j ⟨π n, hk_s3⟩
            have hk0_sPos : kStar j ∈ sPos := (Finset.mem_filter.1 hk0_mem).1
            have hk0_cond : 1 ≤ j ∧ j ≤ kStar j := (Finset.mem_filter.1 hk0_mem).2
            have hle_P3 : ‖a n‖ * ‖u n j‖ ≤ P3 j := by
              have hval_n : val3 j (π n) = ‖a n‖ * ‖u n j‖ := by
                simp [val3, hj1, hjk, hc_eq]
              have hval_k0 : val3 j (kStar j) = c (kStar j) * x3 (kStar j) j := by
                simp [val3, x3, hk0_cond.1, hk0_cond.2]
              calc ‖a n‖ * ‖u n j‖ = val3 j (π n) := hval_n.symm
                _ ≤ val3 j (kStar j) := hk0_max (π n) hk_s3
                _ = c (kStar j) * x3 (kStar j) j := hval_k0
                _ ≤ P3 j := Finset.single_le_sum
                    (f := fun k ↦ c k * x3 k j)
                    (fun k _ ↦ mul_nonneg (hc_nn k) (by simp only [x3]; split_ifs <;> positivity))
                    hk0_sPos
            dsimp only [rhs]; linarith [hP1_nn j, hP2_nn j, hP4_nn j]
          · have hkj : π n < j := not_le.1 hjk
            have hle_P4 : ‖a n‖ * ‖u n j‖ ≤ P4 j := by
              have hterm : c (π n) *
                  (if π n < j ∧ j ≤ m (π.symm (π n))
                    then ‖u (π.symm (π n)) j‖ else 0) =
                  ‖a n‖ * ‖u n j‖ := by
                simp [hc_eq, hkj, hjm]
              rw [← hterm]
              exact Finset.single_le_sum
                (f := fun k ↦
                  c k * if k < j ∧ j ≤ m (π.symm k) then ‖u (π.symm k) j‖ else 0)
                (fun k _ ↦ mul_nonneg (hc_nn k) (by split_ifs <;> positivity)) hk_sPos
            dsimp only [rhs]; linarith [hP1_nn j, hP2_nn j, hP3_nn j]
    · simpa using hrhs_nn
  -- Piece 1 bound: `P1 = Pi.single 0 (tNorm c)`.
  have hP1_enorm : tENorm P1 ≤ ENNReal.ofReal 1 * tENorm c := by
    have hEq : P1 = Pi.single 0 (tNorm c) := by
      ext j; simp only [P1, Pi.single_apply]
    rw [hEq, tENorm_single, abs_of_nonneg (tNorm_nonneg c), ENNReal.ofReal_one, one_mul,
      tNorm_def, ENNReal.ofReal_toReal hc_fin.ne]
  -- Piece 2 bound: `P2 = c 0 • (fun j ↦ ‖u (π.symm 0) j‖)`.
  have hP2_enorm : tENorm P2 ≤ ENNReal.ofReal 1 * tENorm c := by
    change tENorm (c 0 • fun j ↦ ‖u (π.symm 0) j‖) ≤ _
    rw [show tENorm (c 0 • fun j ↦ ‖u (π.symm 0) j‖) =
        ‖c 0‖ₑ * tENorm (fun j ↦ ‖u (π.symm 0) j‖) from convexENorm_smul (p := 1) _ _,
      tENorm_norm_eq_enorm_one, ← ofReal_norm, ← ofReal_norm, Real.norm_eq_abs,
      abs_of_nonneg (hc_nn 0), GeneralSchauderBasis.isNormalized_iff.1 hu _,
      ENNReal.ofReal_one, mul_one, one_mul, ← ENNReal.ofReal_toReal hc_fin.ne]
    exact ENNReal.ofReal_le_ofReal (hc_le_tNorm 0)
  -- Piece 3 bound: `left_supported_matrix_bound` with `M = 1`.
  have hP3_enorm : tENorm P3 ≤ ENNReal.ofReal 144 * tENorm c := by
    have h3 := left_supported_matrix_bound (s := sPos)
      (fun k hk ↦ (Finset.mem_filter.1 hk).2)
      (x := x3) (M := 1) zero_le_one
      (fun k _ j ↦ by simp only [x3]; split_ifs <;> positivity)
      (fun k _ j hj ↦ by
        simp only [x3] at hj
        by_contra hnot; exact hj (by simp [hnot]))
      (fun k _ ↦ by
        calc tENorm (x3 k)
            ≤ tENorm (fun j ↦ ‖u (π.symm k) j‖) := tENorm_mono fun j ↦ by
              simp only [x3]; split_ifs <;> simp
          _ = ENNReal.ofReal ‖u (π.symm k)‖ := by
              rw [tENorm_norm_eq_enorm_one, ofReal_norm]
          _ = 1 := by
              rw [GeneralSchauderBasis.isNormalized_iff.1 hu _, ENNReal.ofReal_one])
      (fun j ↦ by
        by_cases hk : kStar j ∈ sPos
        · rw [Finset.sum_eq_single (kStar j)]
          · simp only [x3]
            split_ifs
            · exact (TsirelsonConvexified.coord_norm_le_norm (u (π.symm (kStar j))) j).trans_eq
                (GeneralSchauderBasis.isNormalized_iff.1 hu _)
            · exact zero_le_one
          · intro k _ hne; simp [x3, hne]
          · intro h; exact absurd hk h
        · have h0 : ∑ k ∈ sPos, x3 k j = 0 := Finset.sum_eq_zero fun k hk' ↦ by
            have hne : k ≠ kStar j := fun h ↦ hk (h ▸ hk')
            simp [x3, hne]
          rw [h0]; exact zero_le_one)
      hc_nn
    have hcoef : (72 : ℝ) * (1 + 1) = 144 := by norm_num
    rw [hcoef] at h3
    refine h3.trans (mul_le_mul_right (tENorm_mono fun k ↦ ?_) _)
    simp only [restrict_apply]; split_ifs <;> simp
  -- Piece 4 bound: split `sPos` along `blockSeq1 u` into even and odd blocks.
  have hP4_enorm : tENorm P4 ≤ ENNReal.ofReal (216 * C_lump) * tENorm c := by
    let p := blockSeq1 u
    have hp_mono : StrictMono p := blockSeq1_strictMono u
    have hp0 : 1 ≤ p 0 := by simp [p, blockSeq1]
    let M0 : ℕ := sPos.sup id
    let T : ℕ := M0 + 1
    have hsPos_lt (k : ℕ) (hk : k ∈ sPos) : k < p (2 * T) := by
      have hkM : k ≤ M0 := Finset.le_sup (f := id) hk
      have hpow : 2 ^ (2 * T) ≤ p (2 * T) := blockSeq1_ge_two_pow u (2 * T)
      have hlt : 2 * T < 2 ^ (2 * T) := Nat.lt_two_pow_self
      omega
    let wblk (r : ℕ) (j : ℕ) : ℝ :=
      ∑ k ∈ sPos ∩ Finset.Ico (p r) (p (r + 1)),
        c k * (if k < j ∧ j ≤ m (π.symm k) then ‖u (π.symm k) j‖ else 0)
    have hwblk_nn (r j : ℕ) : 0 ≤ wblk r j :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (hc_nn k) (by split_ifs <;> positivity)
    have hwblk_supp (r j : ℕ) (hj : wblk r j ≠ 0) : p r < j ∧ j ≤ p (r + 2) - 1 := by
      have hex : ∃ k ∈ sPos ∩ Finset.Ico (p r) (p (r + 1)),
          c k * (if k < j ∧ j ≤ m (π.symm k) then ‖u (π.symm k) j‖ else 0) ≠ 0 := by
        by_contra hall; push Not at hall
        exact hj (Finset.sum_eq_zero hall)
      obtain ⟨k, hk, hkne⟩ := hex
      have hcond : k < j ∧ j ≤ m (π.symm k) := by
        by_contra hnot; exact hkne (by simp [hnot])
      have hkI := Finset.mem_Ico.1 (Finset.mem_inter.1 hk).2
      have hm_le : m (π.symm k) ≤ m (π.symm (p (r + 1))) :=
        medianIdx1_mono_permEquiv1_symm u hkI.2.le
      have hp2 : m (π.symm (p (r + 1))) + 1 ≤ p (r + 2) := le_max_right _ _
      omega
    have hwblk_norm (r : ℕ) :
        tNorm (wblk r) ≤ ∑ k ∈ Finset.Ico (p r) (p (r + 1)), c k := by
      have hck_fin (k : ℕ) : tENorm (c k • fun j ↦ ‖u (π.symm k) j‖) < ⊤ := by
        have hsm : tENorm (c k • fun j ↦ ‖u (π.symm k) j‖) =
            ‖c k‖ₑ * tENorm (fun j ↦ ‖u (π.symm k) j‖) := convexENorm_smul (p := 1) _ _
        rw [hsm]
        exact ENNReal.mul_lt_top eNorm_lt_top (tENorm_norm_lt_top_one _)
      have hfin (k : ℕ) (_ : k ∈ sPos ∩ Finset.Ico (p r) (p (r + 1))) :
          tENorm (fun j ↦ c k *
            (if k < j ∧ j ≤ m (π.symm k) then ‖u (π.symm k) j‖ else 0)) < ⊤ := by
        refine lt_of_le_of_lt (tENorm_mono fun j ↦ ?_) (hck_fin k)
        simp only [Pi.smul_apply, smul_eq_mul]
        split_ifs
        · exact le_rfl
        · simp only [mul_zero, abs_zero, abs_mul, abs_norm]; positivity
      calc tNorm (wblk r)
          ≤ ∑ k ∈ sPos ∩ Finset.Ico (p r) (p (r + 1)),
              tNorm (fun j ↦ c k *
                (if k < j ∧ j ≤ m (π.symm k) then ‖u (π.symm k) j‖ else 0)) :=
            tNorm_finset_sum_le _ hfin
        _ ≤ ∑ k ∈ sPos ∩ Finset.Ico (p r) (p (r + 1)), c k :=
            Finset.sum_le_sum fun k _ ↦ by
              have hle : tNorm (fun j ↦ c k *
                    (if k < j ∧ j ≤ m (π.symm k) then ‖u (π.symm k) j‖ else 0)) ≤
                  tNorm (c k • fun j ↦ ‖u (π.symm k) j‖) := by
                refine tNorm_mono (hck_fin k) fun j ↦ by
                  simp only [Pi.smul_apply, smul_eq_mul]
                  split_ifs
                  · exact le_rfl
                  · simp only [mul_zero, abs_zero, abs_mul, abs_norm]; positivity
              rw [tNorm_smul, abs_of_nonneg (hc_nn k), ← norm_eq_tNorm_one,
                GeneralSchauderBasis.isNormalized_iff.1 hu _, mul_one] at hle
              exact hle
        _ ≤ ∑ k ∈ Finset.Ico (p r) (p (r + 1)), c k :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun k _ _ ↦ hc_nn k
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
          have h1 := blockSeq1_l1_bound u hCgap_pos hgap_all r.val hc_nn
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
          exact Finset.sum_le_sum fun t _ ↦ by split_ifs <;> [exact hwblk_norm _; exact le_rfl]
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
        let emb : Fin T ↪ Fin M_tot :=
          ⟨fun t ↦ ⟨2 * t.val + off, by omega⟩, fun t₁ t₂ h ↦ by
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
              ∑ t : Fin T, if j = b t then tNorm (wblk (2 * t.val + off)) else 0) := hblk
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
          have hk1 : p 0 ≤ k := by simpa [p, blockSeq1] using (Finset.mem_filter.1 hk).2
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
      tENorm S_L ≤ ENNReal.ofReal (1 + 1 + 144 + 216 * C_lump) * tENorm c := by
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
      _ ≤ ENNReal.ofReal 1 * tENorm c + ENNReal.ofReal 1 * tENorm c +
            ENNReal.ofReal 144 * tENorm c + ENNReal.ofReal (216 * C_lump) * tENorm c :=
          add_le_add (add_le_add (add_le_add hP1_enorm hP2_enorm) hP3_enorm) hP4_enorm
      _ = ENNReal.ofReal (1 + 1 + 144 + 216 * C_lump) * tENorm c := by
          rw [← add_mul, ← add_mul, ← add_mul,
            ← ENNReal.ofReal_add zero_le_one zero_le_one,
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hSL_norm : tNorm S_L ≤ (1 + 1 + 144 + 216 * C_lump) * tNorm c := by
    rw [← ENNReal.ofReal_toReal hc_fin.ne, ← ENNReal.ofReal_mul (by positivity)] at hSL_enorm
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hSL_enorm
    rwa [ENNReal.toReal_ofReal (mul_nonneg (by positivity) ENNReal.toReal_nonneg)] at h
  calc ‖∑ n ∈ A, a n • u n‖
      ≤ C_lm * tNorm S_L := hlm_left
    _ ≤ C_lm * ((1 + 1 + 144 + 216 * C_lump) * tNorm c) :=
        mul_le_mul_of_nonneg_left hSL_norm hClm_pos.le
    _ = C_total * tNorm c := by dsimp only [C_total]; ring

/-! ### Part 3: Permutative Equivalence and Uniqueness of Unconditional Basis of `T` -/

/-- Every normalized unconditional Schauder basis `u` of `TsirelsonSpace 𝕜` is permutatively
equivalent to the canonical basis `TsirelsonConvexified.unconditionalBasis 𝕜 1`. -/
theorem bclt_one_isPermutativelyEquivalent
    (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonSpace 𝕜))
    (hu : u.IsNormalized) :
    u.IsPermutativelyEquivalent (TsirelsonConvexified.unconditionalBasis 𝕜 1) := by
  obtain ⟨C_low, hClow_pos, hlow⟩ := bclt_one_lower_bound u hu
  obtain ⟨C_upp, hCupp_pos, hupp⟩ := bclt_one_upper_bound u hu
  let π := permEquiv1 u
  rw [UnconditionalSchauderBasis.isPermutativelyEquivalent_def]
  refine ⟨π, (UnconditionalSchauderBasis.isEquivalent_iff_exists_norm_sum_bounds
    (u.reindex π) (TsirelsonConvexified.unconditionalBasis 𝕜 1)).2 ?_⟩
  refine ⟨C_upp⁻¹, inv_pos.2 hCupp_pos, C_low, hClow_pos, fun B b ↦ ?_⟩
  let A : Finset ℕ := B.image π.symm
  let a (n : ℕ) : 𝕜 := b (π n)
  have hsum_u : ∑ k ∈ B, b k • (u.reindex π) k = ∑ n ∈ A, a n • u n := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ π.symm.injective h)]
    exact Finset.sum_congr rfl fun k _ ↦ by
      simp [UnconditionalSchauderBasis.coe_reindex, a]
  have hsum_e : ∑ k ∈ B, b k • (TsirelsonConvexified.unconditionalBasis 𝕜 1) k =
      ∑ n ∈ A, a n • TsirelsonConvexified.basisVec 𝕜 1 (π n) := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ π.symm.injective h)]
    exact Finset.sum_congr rfl fun k _ ↦ by
      simp [TsirelsonConvexified.unconditionalBasis_apply, a]
  rw [hsum_u, hsum_e]
  exact ⟨(inv_mul_le_iff₀ hCupp_pos).2 (hupp A a), hlow A a⟩

end OneUniqueBasis

/-- **BCLT Theorem 2.2**: over `𝕜 ∈ {ℝ, ℂ}`, any two normalized unconditional Schauder bases
of `TsirelsonSpace 𝕜` are permutatively equivalent. -/
theorem bclt_one_hasPermutativelyUniqueUnconditionalBasis_aux (𝕜 : Type*) [RCLike 𝕜] :
    NormedSpace.HasPermutativelyUniqueUnconditionalBasis ℕ 𝕜 (TsirelsonSpace 𝕜) := by
  rw [NormedSpace.hasPermutativelyUniqueUnconditionalBasis_def]
  intro b₁ b₂ hb₁ hb₂
  exact (bclt_one_isPermutativelyEquivalent b₁ hb₁).trans
    (bclt_one_isPermutativelyEquivalent b₂ hb₂).symm

end PaperLib.TsirelsonOne
