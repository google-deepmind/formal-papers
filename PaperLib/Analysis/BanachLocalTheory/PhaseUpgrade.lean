module

public import PaperLib.Analysis.BanachLocalTheory.SpreadingModel

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Phase-Unconditionality Upgrade for Spreading Norms

Given a spreading norm `μ₀` finitely representable in a normed space `X` with finite cotype `q₁`
and constant-block growth `μ₀ (constBlock 𝕜 m) ≤ C * m ^ α`, this module constructs a
contiguous-block ultrafilter limit `μ_K` that is exact `ζ`-unconditional for any `K`-th root of
unity `ζ` (`K ≥ 2`, `ζ ^ K = 1`, `‖ζ‖ = 1`) while retaining
`μ_K (constBlock 𝕜 m) ≤ K * m ^ α'` for any `α' > α`.
-/

public section

noncomputable section

open Filter Finset Real
open scoped BigOperators ENNReal NNReal Topology

namespace TauCeti

private lemma mul_add_div_eq {M i r : ℕ} (hM : 0 < M) (hr : r < M) : (i * M + r) / M = i := by
  rw [mul_comm, Nat.mul_add_div hM, Nat.div_eq_of_lt hr, add_zero]

private lemma mul_add_mod_eq {M i r : ℕ} (hr : r < M) : (i * M + r) % M = r := by
  rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hr]

section PhaseUpgrade

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β] (s : Finset α)
    (t : α → Finset β) {f : β → ℝ} (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    have hunion := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have hnn : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := sum_nonneg fun b _ ↦ hf b
    linarith

/-- Given a spreading norm `μ₀` finitely representable in `X` with finite cotype `q₁` and
constant-block growth `μ₀ (constBlock 𝕜 m) ≤ C * m ^ α`, for every `α' > α` and every `K`-th root
of unity `ζ` (`K ≥ 2`, `ζ ^ K = 1`, `‖ζ‖ = 1`), there exists a spreading norm `μ_K` finitely
representable in `X` that is exact `ζ`-unconditional and satisfies
`μ_K (constBlock 𝕜 m) ≤ K * m ^ α'` for all `m ≥ 1`. -/
theorem exists_zeta_unconditional_spreadingNorm
    (μ₀ : SpreadingNorm 𝕜) (hFR : μ₀.FinRepIn X)
    {q₁ : ℝ} (hq₁ : 1 ≤ q₁) {C_q : ℝ≥0} (hCq : HasCotype X (ENNReal.ofReal q₁) C_q)
    {α α' C : ℝ} (hα_lt : α < α') (hC : 0 < C)
    (hup : ∀ m : ℕ, 1 ≤ m → μ₀ (constBlock 𝕜 m) ≤ C * (m : ℝ) ^ α)
    {K : ℕ} (hK : 2 ≤ K) {ζ : 𝕜} (hζ_pow : ζ ^ K = 1) (hζ_norm : ‖ζ‖ = 1) :
    ∃ μ_K : SpreadingNorm 𝕜,
      μ_K.FinRepIn X ∧ μ_K.IsPhaseUncond ζ ∧
      ∀ m : ℕ, 1 ≤ m → μ_K (constBlock 𝕜 m) ≤ (K : ℝ) * (m : ℝ) ^ α' := by
  classical
  have hK_pos : 0 < K := by omega
  have hCq_pos : (0 : ℝ) < (C_q : ℝ) := by
    have h1 := μ₀.constBlock_ge_of_cotype hFR hq₁ hCq 1
    rw [constBlock_one, μ₀.single_one, mul_one, Nat.cast_one, Real.one_rpow] at h1
    linarith
  have hR_pos (L : ℕ) (hL : 1 ≤ L) : 0 < μ₀ (constBlock 𝕜 L) := by
    have h1 := μ₀.constBlock_ge_of_cotype hFR hq₁ hCq L
    have hLpos : (0 : ℝ) < (L : ℝ) ^ (1 / q₁) := by positivity
    nlinarith
  let h : ℕ → ℝ := fun L ↦ μ₀ (constBlock 𝕜 L) / (L : ℝ) ^ α'
  have hh_decay (L : ℕ) (hL : 1 ≤ L) : h L ≤ C * (L : ℝ) ^ (α - α') := by
    dsimp [h]
    have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.2 hL
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hLpos _), mul_assoc, ← Real.rpow_add hLpos,
      sub_add_cancel]
    exact hup L hL
  -- For every `j`, pick `L_j ≥ j + 1` maximizing `h` on `[j + 1, ∞)`.
  have hex_L (j : ℕ) :
      ∃ L : ℕ, j + 1 ≤ L ∧ ∀ m : ℕ, 1 ≤ m →
        μ₀ (constBlock 𝕜 (m * L)) / μ₀ (constBlock 𝕜 L) ≤ (m : ℝ) ^ α' := by
    have hj1 : 1 ≤ j + 1 := Nat.succ_pos j
    have hhj_pos : 0 < h (j + 1) :=
      div_pos (hR_pos (j + 1) hj1) (Real.rpow_pos_of_pos (Nat.cast_pos.2 hj1) _)
    set δ : ℝ := α' - α
    have hδ : 0 < δ := sub_pos.2 hα_lt
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((C / h (j + 1)) ^ (1 / δ))
    set N := max (j + 1) N₀
    have hIcc_ne : (Icc (j + 1) N).Nonempty := ⟨j + 1, mem_Icc.2 ⟨le_rfl, le_max_left _ _⟩⟩
    obtain ⟨L, hL_mem, hL_max⟩ := exists_max_image (Icc (j + 1) N) h hIcc_ne
    have hL_ge : j + 1 ≤ L := (mem_Icc.1 hL_mem).1
    have hL_pos : 1 ≤ L := by omega
    have hL_ge_all (L' : ℕ) (hL' : j + 1 ≤ L') : h L' ≤ h L := by
      by_cases hleN : L' ≤ N
      · exact hL_max L' (mem_Icc.2 ⟨hL', hleN⟩)
      · push Not at hleN
        have hL'_gt : (C / h (j + 1)) ^ (1 / δ) < (L' : ℝ) :=
          hN₀.trans_le (by exact_mod_cast (le_max_right (j + 1) N₀).trans hleN.le)
        have hL'_pos : (0 : ℝ) < (L' : ℝ) := Nat.cast_pos.2 (by omega)
        have hrpow : C / h (j + 1) < (L' : ℝ) ^ δ := by
          have h1 := Real.rpow_lt_rpow (by positivity) hL'_gt hδ
          rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hδ.ne', Real.rpow_one] at h1
        have hsmall : h L' < h (j + 1) := by
          calc h L' ≤ C * (L' : ℝ) ^ (α - α') := hh_decay L' (by omega)
            _ = C / (L' : ℝ) ^ δ := by
                  rw [show α - α' = -δ by dsimp [δ]; ring, Real.rpow_neg hL'_pos.le,
                    div_eq_mul_inv]
            _ < h (j + 1) := by
                  rw [div_lt_iff₀ (Real.rpow_pos_of_pos hL'_pos _)]
                  have := (div_lt_iff₀ hhj_pos).1 hrpow
                  linarith
        exact hsmall.le.trans (hL_max (j + 1) (mem_Icc.2 ⟨le_rfl, le_max_left _ _⟩))
    refine ⟨L, hL_ge, fun m hm ↦ ?_⟩
    have hmL_ge : j + 1 ≤ m * L := by
      have : L ≤ m * L := Nat.le_mul_of_pos_left L hm
      omega
    have hstep := hL_ge_all (m * L) hmL_ge
    dsimp [h] at hstep
    have hL_rpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.2 hL_pos
    have hm_rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
    rw [Nat.cast_mul, Real.mul_rpow hm_rpos.le hL_rpos.le] at hstep
    rw [div_le_iff₀ (hR_pos L hL_pos)]
    have h1 := (div_le_div_iff₀ (mul_pos (Real.rpow_pos_of_pos hm_rpos _)
      (Real.rpow_pos_of_pos hL_rpos _)) (Real.rpow_pos_of_pos hL_rpos _)).1 hstep
    have h2 : μ₀ (constBlock 𝕜 (m * L)) * (L : ℝ) ^ α' ≤
        ((m : ℝ) ^ α' * μ₀ (constBlock 𝕜 L)) * (L : ℝ) ^ α' := by linarith
    exact le_of_mul_le_mul_right h2 (Real.rpow_pos_of_pos hL_rpos _)
  choose L hL_ge hL_ratio using hex_L
  -- Define `u j := ∑ r ∈ range (K * L j), ζ ^ r • single r 1`.
  let u (j : ℕ) : ℕ →₀ 𝕜 := ∑ r ∈ range (K * L j), ζ ^ r • Finsupp.single r (1 : 𝕜)
  have hu_apply (j k : ℕ) : u j k = if k < K * L j then ζ ^ k else 0 := by
    simp only [u, sum_apply, smul_apply, Finsupp.single_apply, smul_eq_mul]
    split_ifs with hk
    · rw [Finset.sum_eq_single k]
      · simp
      · intro r _ hne; simp [hne.symm]
      · intro h; exact absurd (mem_range.2 hk) h
    · refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hne : k ≠ r := by have := mem_range.1 hr; omega
      simp [hne]
  have hu_supp (j : ℕ) : (u j).support ⊆ range (K * L j) := by
    intro k hk
    rw [Finsupp.mem_support_iff, hu_apply] at hk
    rw [mem_range]
    by_contra! hge
    exact hk (by simp [not_lt.2 hge])
  have hKL_pos (j : ℕ) : 0 < K * L j := Nat.mul_pos hK_pos (by have := hL_ge j; omega)
  -- Lower bound `μ₀ (constBlock 𝕜 (L j)) ≤ μ₀ (u j)` by suppressing to multiples of `K`.
  have hu_ge (j : ℕ) : μ₀ (constBlock 𝕜 (L j)) ≤ μ₀ (u j) := by
    let S : Finset ℕ := (range (L j)).image (fun q ↦ q * K)
    have hfilt : (u j).filter (· ∈ S) = indicatorVec 𝕜 S := by
      ext k
      rw [Finsupp.filter_apply, hu_apply, indicatorVec_apply]
      by_cases hkS : k ∈ S
      · obtain ⟨q, hq, rfl⟩ := mem_image.1 hkS
        have hqL : q < L j := mem_range.1 hq
        have hlt : q * K < K * L j := by
          rw [mul_comm K (L j)]; exact Nat.mul_lt_mul_of_pos_right hqL hK_pos
        have hζ1 : ζ ^ (q * K) = 1 := by rw [mul_comm, pow_mul, hζ_pow, one_pow]
        simp [hkS, hlt, hζ1]
      · simp [hkS]
    have hScard : S.card = L j := by
      rw [card_image_of_injective _ (fun q₁ q₂ h ↦ Nat.eq_of_mul_eq_mul_right hK_pos h),
        card_range]
    rw [← hScard, ← μ₀.indicatorVec_eq_constBlock S, ← hfilt]
    exact μ₀.suppression S (u j)
  have hu_pos (j : ℕ) : 0 < μ₀ (u j) :=
    (hR_pos (L j) (by have := hL_ge j; omega)).trans_le (hu_ge j)
  have hu_tendsto_top : Tendsto (fun j ↦ μ₀ (u j)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    obtain ⟨j₀, hj₀⟩ := exists_nat_gt ((max B 0 * (2 * (C_q : ℝ))) ^ q₁)
    refine ⟨j₀, fun j hj ↦ ?_⟩
    have h1 := μ₀.constBlock_ge_of_cotype hFR hq₁ hCq (L j)
    have h2 := hu_ge j
    have hLj_gt : (max B 0 * (2 * (C_q : ℝ))) ^ q₁ ≤ (L j : ℝ) := by
      have hge1 : j₀ ≤ L j := by have := hL_ge j; omega
      exact hj₀.le.trans (by exact_mod_cast hge1)
    have h3 : max B 0 * (2 * (C_q : ℝ)) ≤ (L j : ℝ) ^ (1 / q₁) := by
      have hq₁_pos : 0 < q₁ := by linarith
      have hr := Real.rpow_le_rpow (by positivity) hLj_gt (by positivity : 0 ≤ 1 / q₁)
      rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel hq₁_pos.ne', Real.rpow_one] at hr
    have h4 : B * (2 * (C_q : ℝ)) ≤ 2 * (C_q : ℝ) * μ₀ (u j) := by
      have : B ≤ max B 0 := le_max_left _ _
      nlinarith
    exact le_of_mul_le_mul_left (by linarith) (by positivity : 0 < 2 * (C_q : ℝ))
  -- Define `μs j := μ₀.contigNorm (u j) ...` and take its ultrafilter limit `μ_K`.
  let μs : ℕ → SpreadingNorm 𝕜 := fun j ↦ μ₀.contigNorm (u j) (hu_supp j) (hKL_pos j) (hu_pos j)
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of atTop
  have h𝒰_le : (𝒰 : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  let μ_K : SpreadingNorm 𝕜 := SpreadingNorm.ultrafilterLimit μs 𝒰
  refine ⟨μ_K, SpreadingNorm.ultrafilterLimit_finRepIn μs 𝒰
    (fun j ↦ μ₀.contigNorm_finRepIn hFR _ _ _ _), ?_, ?_⟩
  · -- Exact `ζ`-unconditionality via block-internal shift invariance up to `2 * K` boundary terms.
    intro s a
    let s' : ℕ → ℕ := fun i ↦ s i % K
    have hphase_eq : mulPhase ζ s a = mulPhase ζ s' a := by
      ext i
      simp only [mulPhase_apply, s']
      have hpow : ζ ^ (s i) = ζ ^ (s i % K) := by
        conv_lhs => rw [← Nat.div_add_mod (s i) K, pow_add, pow_mul, hζ_pow, one_pow, one_mul]
      rw [hpow]
    rw [hphase_eq]
    have hdiff_le (j : ℕ) (hj : 1 ≤ L j) :
        |μs j (mulPhase ζ s' a) - μs j a| ≤
          (2 * (K : ℝ) * ∑ i ∈ a.support, ‖a i‖) / μ₀ (u j) := by
      set M := K * L j
      set W := M - K
      have hM_ge : K ≤ M := Nat.le_mul_of_pos_right K hj
      rcases Nat.eq_zero_or_pos W with hW0 | hW_pos
      · -- `L j = 1`, so `M = K` and `μ₀(contigBlock M (u j) b) ≤ K * ∑ ‖b i‖`.
        have hMK : M = K := by omega
        have hbound_vec (b : ℕ →₀ 𝕜) (hb_supp : b.support = a.support)
            (hb_norm : ∀ i, ‖b i‖ = ‖a i‖) :
            μ₀ (contigBlock M (u j) b) ≤ (K : ℝ) * ∑ i ∈ a.support, ‖a i‖ := by
          refine (μ₀.le_sum_norm _).trans ?_
          have hsupp_sub : (contigBlock M (u j) b).support ⊆
              a.support.biUnion (fun i ↦ (range K).image (fun r ↦ i * K + r)) := by
            intro k hk
            rw [Finsupp.mem_support_iff, contigBlock_apply (hu_supp j) (hKL_pos j)] at hk
            have hb_mem : k / M ∈ b.support :=
              Finsupp.mem_support_iff.2 fun h0 ↦ hk (by rw [h0, zero_mul])
            refine mem_biUnion.2 ⟨k / M, hb_supp ▸ hb_mem, mem_image.2 ⟨k % M, ?_, ?_⟩⟩
            · rw [mem_range, ← hMK]; exact Nat.mod_lt k (hKL_pos j)
            · rw [← hMK, mul_comm, Nat.div_add_mod]
          refine (sum_le_sum_of_subset_of_nonneg hsupp_sub fun _ _ _ ↦ norm_nonneg _).trans ?_
          refine (sum_biUnion_le_of_nonneg _ _ fun _ ↦ norm_nonneg _).trans ?_
          rw [mul_sum]
          refine sum_le_sum fun i _ ↦ ?_
          refine (Finset.sum_image_le_of_nonneg fun _ _ ↦ norm_nonneg _).trans ?_
          calc ∑ r ∈ range K, ‖contigBlock M (u j) b (i * K + r)‖
              ≤ ∑ _r ∈ range K, ‖a i‖ := sum_le_sum fun r hr ↦ by
                  have hrM : r < M := by rw [hMK]; exact mem_range.1 hr
                  rw [contigBlock_apply (hu_supp j) (hKL_pos j), hu_apply]
                  have h1 : (i * K + r) / M = i := by
                    rw [← hMK]; exact mul_add_div_eq (hKL_pos j) hrM
                  have h2 : (i * K + r) % M = r := by rw [← hMK]; exact mul_add_mod_eq hrM
                  have hrM' : r < K * L j := hrM
                  rw [h1, h2]
                  simp only [hrM', ↓reduceIte, norm_mul, norm_pow, hζ_norm, one_pow, mul_one,
                    hb_norm, le_rfl]
            _ = (K : ℝ) * ‖a i‖ := by simp
        have hb1 : μ₀ (contigBlock M (u j) (mulPhase ζ s' a)) ≤
            (K : ℝ) * ∑ i ∈ a.support, ‖a i‖ := by
          refine hbound_vec _ ?_ (fun i ↦ by
            rw [mulPhase_apply, norm_mul, norm_pow, hζ_norm, one_pow, one_mul])
          ext i
          simp only [Finsupp.mem_support_iff, mulPhase_apply, ne_eq, mul_eq_zero]
          have hζne : ζ ^ s' i ≠ 0 := by
            intro h0; have := congrArg norm h0
            rw [norm_pow, hζ_norm, one_pow, norm_zero] at this; norm_num at this
          simp [hζne]
        have hb2 : μ₀ (contigBlock M (u j) a) ≤ (K : ℝ) * ∑ i ∈ a.support, ‖a i‖ :=
          hbound_vec a rfl fun _ ↦ rfl
        simp only [μs, μ₀.contigNorm_apply]
        rw [← sub_div, abs_div, abs_of_pos (hu_pos j)]
        refine div_le_div_of_nonneg_right ?_ (hu_pos j).le
        have hnn1 := μ₀.nonneg (contigBlock M (u j) (mulPhase ζ s' a))
        have hnn2 := μ₀.nonneg (contigBlock M (u j) a)
        rw [abs_le]; constructor <;> linarith
      · -- `W = M - K > 0`: compare both vectors with a common interior bulk `bulk₀`.
        let bulk₀ : ℕ →₀ 𝕜 := ∑ i ∈ a.support, ∑ r ∈ range W,
          (a i * ζ ^ (r + s' i)) • Finsupp.single (i * W + r) (1 : 𝕜)
        have hbulk₀_apply (k : ℕ) :
            bulk₀ k = a (k / W) * ζ ^ (k % W + s' (k / W)) := by
          simp only [bulk₀, sum_apply, smul_apply, Finsupp.single_apply,
            smul_eq_mul, mul_ite, mul_one, mul_zero]
          by_cases hdiv : k / W ∈ a.support
          · rw [Finset.sum_eq_single (k / W)]
            · rw [Finset.sum_eq_single (k % W)]
              · simp [mul_comm, Nat.div_add_mod]
              · intro r hr hne
                have hne' : k ≠ k / W * W + r := fun heq ↦ by
                  have hm : k % W = r := by
                    rw [heq]; exact mul_add_mod_eq (mem_range.1 hr)
                  exact hne hm.symm
                simp [hne']
              · intro h; exact absurd (mem_range.2 (Nat.mod_lt k hW_pos)) h
            · intro i _ hne
              refine Finset.sum_eq_zero fun r hr ↦ ?_
              have hne' : k ≠ i * W + r := fun heq ↦ by
                have hd : k / W = i := by
                  rw [heq]; exact mul_add_div_eq hW_pos (mem_range.1 hr)
                exact hne hd.symm
              simp [hne']
            · intro h; exact absurd hdiv h
          · rw [Finsupp.notMem_support_iff.1 hdiv, zero_mul]
            refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun r hr ↦ ?_
            have hne' : k ≠ i * W + r := fun heq ↦ by
              have hd : k / W = i := by
                rw [heq]; exact mul_add_div_eq hW_pos (mem_range.1 hr)
              exact hdiv (hd ▸ hi)
            simp [hne']
        let φ₁ : ℕ → ℕ := fun k ↦ (k / W) * M + k % W
        let φ₂ : ℕ → ℕ := fun k ↦ (k / W) * M + (k % W + s' (k / W))
        have hWM : W + K = M := Nat.sub_add_cancel hM_ge
        have hφ₁ : StrictMono φ₁ := strictMono_div_mod hW_pos strictMono_id strictMono_id
          fun r hr ↦ lt_of_lt_of_le hr (Nat.sub_le M K)
        have hφ₂ : StrictMono φ₂ := by
          intro k₁ k₂ hlt
          dsimp [φ₂]
          have hq : k₁ / W ≤ k₂ / W := Nat.div_le_div_right hlt.le
          rcases eq_or_lt_of_le hq with heq | hqlt
          · rw [heq]
            have hr : k₁ % W < k₂ % W := by
              have h1 : k₁ = (k₁ / W) * W + k₁ % W := by rw [mul_comm, Nat.div_add_mod]
              have h2 : k₂ = (k₂ / W) * W + k₂ % W := by rw [mul_comm, Nat.div_add_mod]
              nlinarith
            omega
          · have hmul : (k₁ / W + 1) * M ≤ (k₂ / W) * M := Nat.mul_le_mul_right M hqlt
            have hmul' : (k₁ / W) * M + M ≤ (k₂ / W) * M := by
              have hadd : (k₁ / W + 1) * M = (k₁ / W) * M + M := by ring
              omega
            have hr1 : k₁ % W < W := Nat.mod_lt k₁ hW_pos
            have hs1 : s' (k₁ / W) < K := Nat.mod_lt _ hK_pos
            have hltM : k₁ % W + s' (k₁ / W) < M := by omega
            omega
        -- Bound `μ₀ (contigBlock M (u j) (mulPhase ζ s' a) - bulk₀.mapDomain φ₁) ≤ K * ∑ ‖a i‖`.
        have herr₁ : μ₀ (contigBlock M (u j) (mulPhase ζ s' a) - bulk₀.mapDomain φ₁) ≤
            (K : ℝ) * ∑ i ∈ a.support, ‖a i‖ := by
          refine (μ₀.le_sum_norm _).trans ?_
          have hsupp : (contigBlock M (u j) (mulPhase ζ s' a) - bulk₀.mapDomain φ₁).support ⊆
              a.support.biUnion (fun i ↦ (range K).image (fun t ↦ i * M + (W + t))) := by
            intro k hk
            rw [Finsupp.mem_support_iff, sub_apply,
              contigBlock_apply (hu_supp j) (hKL_pos j), mulPhase_apply, hu_apply] at hk
            have hrM : k % M < M := Nat.mod_lt k (hKL_pos j)
            by_cases hrW : k % M < W
            · exfalso
              have hk_eq : φ₁ ((k / M) * W + k % M) = k := by
                dsimp [φ₁]
                rw [mul_add_div_eq hW_pos hrW, mul_add_mod_eq hrW, mul_comm, Nat.div_add_mod]
              rw [← hk_eq, Finsupp.mapDomain_apply_of_injective hφ₁.injective, hbulk₀_apply,
                mul_add_div_eq hW_pos hrW, mul_add_mod_eq hrW, hk_eq] at hk
              have hrM' : k % (K * L j) < K * L j := hrM
              simp only [hrM', ↓reduceIte] at hk
              exact hk (by rw [pow_add]; ring)
            · have ha_mem : k / M ∈ a.support := by
                by_contra hnot
                have ha0 : a (k / M) = 0 := Finsupp.notMem_support_iff.1 hnot
                have hnotφ₁ : k ∉ Set.range φ₁ := by
                  rintro ⟨p, hp⟩
                  have hmod : φ₁ p % M = p % W :=
                    mul_add_mod_eq ((Nat.mod_lt p hW_pos).trans_le (Nat.sub_le M K))
                  exact hrW (by rw [← hp, hmod]; exact Nat.mod_lt p hW_pos)
                rw [Finsupp.mapDomain_of_notMem_range _ _ hnotφ₁, ha0] at hk
                simp at hk
              refine mem_biUnion.2 ⟨k / M, ha_mem, mem_image.2 ⟨k % M - W, ?_, ?_⟩⟩
              · rw [mem_range]; omega
              · have : W + (k % M - W) = k % M := by omega
                rw [this, mul_comm, Nat.div_add_mod]
          refine (sum_le_sum_of_subset_of_nonneg hsupp fun _ _ _ ↦ norm_nonneg _).trans ?_
          refine (sum_biUnion_le_of_nonneg _ _ fun _ ↦ norm_nonneg _).trans ?_
          rw [mul_sum]
          refine sum_le_sum fun i _ ↦ ?_
          refine (Finset.sum_image_le_of_nonneg fun _ _ ↦ norm_nonneg _).trans ?_
          calc ∑ t ∈ range K,
                ‖(contigBlock M (u j) (mulPhase ζ s' a) - bulk₀.mapDomain φ₁) (i * M + (W + t))‖
              ≤ ∑ _t ∈ range K, ‖a i‖ := sum_le_sum fun t ht ↦ by
                  have htK : t < K := mem_range.1 ht
                  have hrM : W + t < M := by omega
                  have hnotφ₁ : i * M + (W + t) ∉ Set.range φ₁ := by
                    rintro ⟨p, hp⟩
                    have hmod1 : (i * M + (W + t)) % M = W + t := mul_add_mod_eq hrM
                    have hmod2 : φ₁ p % M = p % W :=
                      mul_add_mod_eq ((Nat.mod_lt p hW_pos).trans_le (Nat.sub_le M K))
                    have hEq : W + t = p % W := by rw [← hmod1, ← hp, hmod2]
                    have := Nat.mod_lt p hW_pos
                    omega
                  rw [sub_apply, contigBlock_apply (hu_supp j) (hKL_pos j),
                    mulPhase_apply, hu_apply, Finsupp.mapDomain_of_notMem_range _ _ hnotφ₁,
                    mul_add_div_eq (hKL_pos j) hrM, mul_add_mod_eq hrM, sub_zero]
                  have hrM' : W + t < K * L j := hrM
                  simp only [hrM', ↓reduceIte, norm_mul, norm_pow, hζ_norm, one_pow, one_mul,
                    mul_one, le_rfl]
            _ = (K : ℝ) * ‖a i‖ := by simp
        -- Bound `μ₀ (contigBlock M (u j) a - bulk₀.mapDomain φ₂) ≤ K * ∑ ‖a i‖`.
        have herr₂ : μ₀ (contigBlock M (u j) a - bulk₀.mapDomain φ₂) ≤
            (K : ℝ) * ∑ i ∈ a.support, ‖a i‖ := by
          refine (μ₀.le_sum_norm _).trans ?_
          let bdy (i : ℕ) : Finset ℕ :=
            (range M).filter (fun r ↦ r < s' i ∨ s' i + W ≤ r)
          have hbdy_card (i : ℕ) : (bdy i).card = K := by
            have hsK : s' i < K := Nat.mod_lt _ hK_pos
            have hdisj : Disjoint (range (s' i)) (Ico (s' i + W) M) :=
              Finset.disjoint_left.2 fun r h1 h2 ↦ by
                rw [mem_range] at h1; rw [mem_Ico] at h2; omega
            have heq : bdy i = range (s' i) ∪ Ico (s' i + W) M := by
              ext r
              simp only [bdy, mem_filter, mem_range, mem_union, mem_Ico]
              omega
            rw [heq, card_union_of_disjoint hdisj, card_range, Nat.card_Ico]
            omega
          have hsupp : (contigBlock M (u j) a - bulk₀.mapDomain φ₂).support ⊆
              a.support.biUnion (fun i ↦ (bdy i).image (fun r ↦ i * M + r)) := by
            intro k hk
            rw [Finsupp.mem_support_iff, sub_apply,
              contigBlock_apply (hu_supp j) (hKL_pos j), hu_apply] at hk
            have hrM : k % M < M := Nat.mod_lt k (hKL_pos j)
            by_cases hmid : s' (k / M) ≤ k % M ∧ k % M < s' (k / M) + W
            · exfalso
              have hr' : k % M - s' (k / M) < W := by omega
              have hk_eq : φ₂ ((k / M) * W + (k % M - s' (k / M))) = k := by
                dsimp [φ₂]
                rw [mul_add_div_eq hW_pos hr', mul_add_mod_eq hr', Nat.sub_add_cancel hmid.1,
                  mul_comm, Nat.div_add_mod]
              rw [← hk_eq, Finsupp.mapDomain_apply_of_injective hφ₂.injective, hbulk₀_apply,
                mul_add_div_eq hW_pos hr', mul_add_mod_eq hr', Nat.sub_add_cancel hmid.1, hk_eq]
                at hk
              have hrM' : k % (K * L j) < K * L j := hrM
              simp only [hrM', ↓reduceIte] at hk
              exact hk (sub_self _)
            · have ha_mem : k / M ∈ a.support := by
                by_contra hnot
                have ha0 : a (k / M) = 0 := Finsupp.notMem_support_iff.1 hnot
                have hnotφ₂ : k ∉ Set.range φ₂ := by
                  rintro ⟨p, hp⟩
                  have hlt_p : p % W + s' (p / W) < M := by
                    have := Nat.mod_lt p hW_pos; have := Nat.mod_lt (s (p / W)) hK_pos
                    dsimp [s']; omega
                  have hdiv_p : φ₂ p / M = p / W := mul_add_div_eq (hKL_pos j) hlt_p
                  have hmod_p : φ₂ p % M = p % W + s' (p / W) := mul_add_mod_eq hlt_p
                  have hd : k / M = p / W := by rw [← hp, hdiv_p]
                  have hm' : k % M = p % W + s' (p / W) := by rw [← hp, hmod_p]
                  have := Nat.mod_lt p hW_pos
                  rw [← hd] at hm'
                  exact hmid ⟨by omega, by omega⟩
                rw [Finsupp.mapDomain_of_notMem_range _ _ hnotφ₂, ha0] at hk
                simp at hk
              refine mem_biUnion.2 ⟨k / M, ha_mem, mem_image.2 ⟨k % M, ?_, ?_⟩⟩
              · simp only [bdy, mem_filter, mem_range]
                exact ⟨hrM, by omega⟩
              · rw [mul_comm, Nat.div_add_mod]
          refine (sum_le_sum_of_subset_of_nonneg hsupp fun _ _ _ ↦ norm_nonneg _).trans ?_
          refine (sum_biUnion_le_of_nonneg _ _ fun _ ↦ norm_nonneg _).trans ?_
          rw [mul_sum]
          refine sum_le_sum fun i _ ↦ ?_
          refine (Finset.sum_image_le_of_nonneg fun _ _ ↦ norm_nonneg _).trans ?_
          calc ∑ r ∈ bdy i, ‖(contigBlock M (u j) a - bulk₀.mapDomain φ₂) (i * M + r)‖
              ≤ ∑ _r ∈ bdy i, ‖a i‖ := sum_le_sum fun r hr ↦ by
                  have hrM : r < M := mem_range.1 (mem_filter.1 hr).1
                  have hrout : r < s' i ∨ s' i + W ≤ r := (mem_filter.1 hr).2
                  have hnotφ₂ : i * M + r ∉ Set.range φ₂ := by
                    rintro ⟨p, hp⟩
                    have hlt_p : p % W + s' (p / W) < M := by
                      have := Nat.mod_lt p hW_pos; have := Nat.mod_lt (s (p / W)) hK_pos
                      dsimp [s']; omega
                    have hdiv1 : (i * M + r) / M = i := mul_add_div_eq (hKL_pos j) hrM
                    have hmod1 : (i * M + r) % M = r := mul_add_mod_eq hrM
                    have hdiv2 : φ₂ p / M = p / W := mul_add_div_eq (hKL_pos j) hlt_p
                    have hmod2 : φ₂ p % M = p % W + s' (p / W) := mul_add_mod_eq hlt_p
                    have hd : i = p / W := by rw [← hdiv1, ← hp, hdiv2]
                    have hm' : r = p % W + s' (p / W) := by rw [← hmod1, ← hp, hmod2]
                    have := Nat.mod_lt p hW_pos
                    rw [← hd] at hm'
                    omega
                  rw [sub_apply, contigBlock_apply (hu_supp j) (hKL_pos j), hu_apply,
                    Finsupp.mapDomain_of_notMem_range _ _ hnotφ₂,
                    mul_add_div_eq (hKL_pos j) hrM, mul_add_mod_eq hrM, sub_zero]
                  have hrM' : r < K * L j := hrM
                  simp only [hrM', ↓reduceIte, norm_mul, norm_pow, hζ_norm, one_pow, mul_one,
                    le_rfl]
            _ = (K : ℝ) * ‖a i‖ := by rw [sum_const, hbdy_card i, nsmul_eq_mul]
        have hbulk_eq : μ₀ (bulk₀.mapDomain φ₁) = μ₀ (bulk₀.mapDomain φ₂) := by
          rw [μ₀.spreading hφ₁, μ₀.spreading hφ₂]
        have h1 : |μ₀ (contigBlock M (u j) (mulPhase ζ s' a)) - μ₀ (bulk₀.mapDomain φ₂)| ≤
            (K : ℝ) * ∑ i ∈ a.support, ‖a i‖ := by
          rw [← hbulk_eq]; exact (μ₀.abs_sub_le _ _).trans herr₁
        have h2 : |μ₀ (contigBlock M (u j) a) - μ₀ (bulk₀.mapDomain φ₂)| ≤
            (K : ℝ) * ∑ i ∈ a.support, ‖a i‖ := (μ₀.abs_sub_le _ _).trans herr₂
        simp only [μs, μ₀.contigNorm_apply]
        rw [← sub_div, abs_div, abs_of_pos (hu_pos j)]
        refine div_le_div_of_nonneg_right ?_ (hu_pos j).le
        have htri := abs_sub_le (μ₀ (contigBlock M (u j) (mulPhase ζ s' a)))
          (μ₀ (bulk₀.mapDomain φ₂)) (μ₀ (contigBlock M (u j) a))
        rw [abs_sub_comm (μ₀ (bulk₀.mapDomain φ₂))] at htri
        linarith
    -- Pass to the ultrafilter limit: `|μs j (mulPhase ζ s' a) - μs j a| → 0`.
    have h0 : Tendsto (fun j ↦ (2 * (K : ℝ) * ∑ i ∈ a.support, ‖a i‖) / μ₀ (u j))
        (𝒰 : Filter ℕ) (𝓝 0) := by
      have hinv := (tendsto_inv_atTop_zero.comp hu_tendsto_top).const_mul
        (2 * (K : ℝ) * ∑ i ∈ a.support, ‖a i‖)
      simpa [div_eq_mul_inv] using hinv.mono_left h𝒰_le
    have hdiff_zero : Tendsto (fun j ↦ |μs j (mulPhase ζ s' a) - μs j a|) (𝒰 : Filter ℕ) (𝓝 0) :=
      squeeze_zero_norm' (h𝒰_le (eventually_atTop.2 ⟨0, fun j _ ↦ by
        rw [Real.norm_eq_abs, abs_abs]
        exact hdiff_le j (by have := hL_ge j; omega)⟩)) h0
    have hlim_abs : Tendsto (fun j ↦ |μs j (mulPhase ζ s' a) - μs j a|)
        (𝒰 : Filter ℕ) (𝓝 |μ_K (mulPhase ζ s' a) - μ_K a|) :=
      ((SpreadingNorm.tendsto_ultrafilterLimit μs 𝒰 _).sub
        (SpreadingNorm.tendsto_ultrafilterLimit μs 𝒰 _)).abs
    exact sub_eq_zero.1 (abs_eq_zero.1 (tendsto_nhds_unique hlim_abs hdiff_zero))
  · -- Upper constant-block bound `μ_K (constBlock 𝕜 m) ≤ K * m ^ α'`.
    intro m hm
    refine le_of_tendsto (SpreadingNorm.tendsto_ultrafilterLimit μs 𝒰 (constBlock 𝕜 m)) ?_
    refine Filter.univ_mem' fun j ↦ ?_
    change μs j (constBlock 𝕜 m) ≤ (K : ℝ) * (m : ℝ) ^ α'
    simp only [μs, μ₀.contigNorm_apply]
    -- Decompose `contigBlock (K * L j) (u j) (constBlock 𝕜 m)` into `K` residue classes mod `K`.
    let slice (t : Fin K) : Finset ℕ :=
      (range (m * L j)).image (fun q ↦ q * K + t.val)
    have hdecomp : contigBlock (K * L j) (u j) (constBlock 𝕜 m) =
        ∑ t : Fin K, ζ ^ t.val • indicatorVec 𝕜 (slice t) := by
      ext k
      rw [contigBlock_apply (hu_supp j) (hKL_pos j), constBlock_apply, hu_apply,
        sum_apply]
      simp only [smul_apply, indicatorVec_apply, smul_eq_mul]
      by_cases hlt : k < m * (K * L j)
      · have hdiv_lt : k / (K * L j) < m :=
          Nat.div_lt_of_lt_mul (by linarith [mul_comm m (K * L j)])
        have hmod_lt : k % (K * L j) < K * L j := Nat.mod_lt k (hKL_pos j)
        have hq_lt : k / K < m * L j :=
          Nat.div_lt_of_lt_mul (by
            have : m * (K * L j) = K * (m * L j) := by ring
            omega)
        have ht0 : k % K < K := Nat.mod_lt k hK_pos
        rw [Finset.sum_eq_single (⟨k % K, ht0⟩ : Fin K)]
        · have hk_mem : k ∈ slice ⟨k % K, ht0⟩ :=
            mem_image.2 ⟨k / K, mem_range.2 hq_lt, by dsimp; rw [mul_comm, Nat.div_add_mod]⟩
          have hpow_eq : ζ ^ (k % (K * L j)) = ζ ^ (k % K) := by
            have hmodK : (k % (K * L j)) % K = k % K := Nat.mod_mul_right_mod k K (L j)
            conv_lhs => rw [← Nat.div_add_mod (k % (K * L j)) K, pow_add, pow_mul, hζ_pow,
              one_pow, one_mul, hmodK]
          simp [hdiv_lt, hmod_lt, hk_mem, hpow_eq]
        · intro t _ hne
          have hnot : k ∉ slice t := by
            intro hmem
            obtain ⟨q, _, hqeq⟩ := mem_image.1 hmem
            have hmod : k % K = t.val := by rw [← hqeq]; exact mul_add_mod_eq t.isLt
            exact hne (Fin.ext hmod.symm)
          simp [hnot]
        · intro h; exact absurd (mem_univ _) h
      · have hdiv_ge : ¬k / (K * L j) < m := fun hlt' ↦ hlt (by
          have hle : (k / (K * L j) + 1) * (K * L j) ≤ m * (K * L j) :=
            Nat.mul_le_mul_right _ hlt'
          have hdm : k = (k / (K * L j)) * (K * L j) + k % (K * L j) := by
            rw [mul_comm, Nat.div_add_mod]
          have hmod : k % (K * L j) < K * L j := Nat.mod_lt k (hKL_pos j)
          nlinarith)
        have hsum0 : ∑ t : Fin K, ζ ^ t.val * (if k ∈ slice t then (1 : 𝕜) else 0) = 0 := by
          refine Finset.sum_eq_zero fun t _ ↦ ?_
          have hnot : k ∉ slice t := by
            intro hmem
            obtain ⟨q, hq, hqeq⟩ := mem_image.1 hmem
            have hqlt : q < m * L j := mem_range.1 hq
            have hle : (q + 1) * K ≤ (m * L j) * K := Nat.mul_le_mul_right K hqlt
            have hmul_eq : (m * L j) * K = m * (K * L j) := by ring
            have ht : t.val < K := t.isLt
            have hqK : q * K + K ≤ m * (K * L j) := by nlinarith
            omega
          simp [hnot]
        rw [hsum0]
        simp [hdiv_ge]
    have hslice_norm (t : Fin K) :
        μ₀ (ζ ^ t.val • indicatorVec 𝕜 (slice t)) = μ₀ (constBlock 𝕜 (m * L j)) := by
      rw [μ₀.smul, norm_pow, hζ_norm, one_pow, one_mul, μ₀.indicatorVec_eq_constBlock]
      congr 1
      rw [card_image_of_injective _ (fun q₁ q₂ h ↦
        Nat.eq_of_mul_eq_mul_right hK_pos (Nat.add_right_cancel h)), card_range]
    have hnum_le : μ₀ (contigBlock (K * L j) (u j) (constBlock 𝕜 m)) ≤
        (K : ℝ) * μ₀ (constBlock 𝕜 (m * L j)) := by
      rw [hdecomp]
      refine (μ₀.sum_le _ _).trans ?_
      simp_rw [hslice_norm]
      simp
    calc μ₀ (contigBlock (K * L j) (u j) (constBlock 𝕜 m)) / μ₀ (u j)
        ≤ ((K : ℝ) * μ₀ (constBlock 𝕜 (m * L j))) / μ₀ (u j) :=
            div_le_div_of_nonneg_right hnum_le (hu_pos j).le
      _ ≤ ((K : ℝ) * μ₀ (constBlock 𝕜 (m * L j))) / μ₀ (constBlock 𝕜 (L j)) :=
            div_le_div_of_nonneg_left
              (mul_nonneg (Nat.cast_nonneg K) (μ₀.nonneg _))
              (hR_pos (L j) (by have := hL_ge j; omega)) (hu_ge j)
      _ = (K : ℝ) * (μ₀ (constBlock 𝕜 (m * L j)) / μ₀ (constBlock 𝕜 (L j))) := by ring
      _ ≤ (K : ℝ) * (m : ℝ) ^ α' :=
            mul_le_mul_of_nonneg_left (hL_ratio j m hm) (by positivity)

end PhaseUpgrade

end TauCeti

end
