module

public import PaperLib.Probability.HypoellipticDiffusion.WienerExponential
public import PaperLib.Probability.StochasticCalculus.QuadraticVariation.Bracket

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticIntegration.Elementary
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.BrownianMotion.Integral.Elementary
import TauCeti.Probability.Finance.SimpleStrategy.Approximation
import TauCeti.Probability.Finance.SimpleStrategy.Refinement
import TauCeti.Probability.Process.TimeIntegral

/-!
# Cross-Brownian Orthogonality and Bounded Multi-Brownian Itô Processes

This module proves cross-Brownian martingale orthogonality, the predictable factor pull-out lemma
for Itô integrals over `(a, b]`, and introduces `IsBoundedMultiItoProcess` together with its linear
and deterministic closure properties.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

/-! ### Section 4: Cross-Brownian Martingale Orthogonality and Bounded Itô Product Rule -/

section CrossOrthogonalityAndProductRule

variable {κ : Type*} [Fintype κ]

/-- For distinct Brownian coordinates `k₁ ≠ k₂`, the product of two simple gains on a common
grid is a martingale relative to `multiWienerFiltration κ`. -/
private lemma setIntegral_simpleGains_mul_eq_of_ne {k₁ k₂ : κ} (hne : k₁ ≠ k₂)
    {N : ℕ} {τ : ℕ → ℝ≥0} (hτ : Monotone τ) {s t : ℝ≥0} (hst : s ≤ t)
    {a₁ a₂ : ℕ → MultiWienerSpace κ → ℝ} {K : ℝ}
    (ha₁ : ∀ j < N, StronglyMeasurable[multiWienerFiltration κ (τ j)] (a₁ j))
    (ha₂ : ∀ j < N, StronglyMeasurable[multiWienerFiltration κ (τ j)] (a₂ j))
    (hb₁ : ∀ j < N, ∀ ω, |a₁ j ω| ≤ K) (hb₂ : ∀ j < N, ∀ ω, |a₂ j ω| ≤ K)
    {B : Set (MultiWienerSpace κ)} (hB : MeasurableSet[multiWienerFiltration κ s] B) :
    ∫ ω in B, simpleGains τ N a₁ (multiWienerCoord k₁) t ω *
        simpleGains τ N a₂ (multiWienerCoord k₂) t ω ∂(multiWienerMeasure κ) =
      ∫ ω in B, simpleGains τ N a₁ (multiWienerCoord k₁) s ω *
        simpleGains τ N a₂ (multiWienerCoord k₂) s ω ∂(multiWienerMeasure κ) := by
  classical
  let P := multiWienerMeasure κ
  let ℱ := multiWienerFiltration κ
  let W₁ := multiWienerCoord (κ := κ) k₁
  let W₂ := multiWienerCoord (κ := κ) k₂
  let hW₁ := isFilteredPreBrownianReal_multiWienerCoord (κ := κ) k₁
  let hW₂ := isFilteredPreBrownianReal_multiWienerCoord (κ := κ) k₂
  let d : Finset ℝ≥0 :=
    insert 0 (insert s (insert t ((Finset.range (N + 1)).image (fun j ↦ min (τ j) t))))
  obtain ⟨ρ₀, -, hρ₀_strict, -, hρ₀_img, -⟩ :=
    d.exists_strictMonoOn_Iic_surj ⟨0, Finset.mem_insert_self _ _⟩
  let M : ℕ := d.card - 1
  have hsurj (x : ℝ≥0) (hx : x ∈ d) : ∃ r ≤ M, ρ₀ r = x := by
    have : x ∈ ρ₀ '' Set.Iic M := by rw [hρ₀_img]; exact hx
    exact this
  let ρ (r : ℕ) : ℝ≥0 := ρ₀ (min r M)
  have hρ_mono : Monotone ρ := fun _ _ h ↦
    hρ₀_strict.monotoneOn (min_le_right _ M) (min_le_right _ M) (min_le_min_right M h)
  have hρ_eq {r : ℕ} (hr : r ≤ M) : ρ r = ρ₀ r := by simp [ρ, min_eq_left hr]
  obtain ⟨r_s, hrsM, hrs_eq⟩ := hsurj s (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  obtain ⟨r_t, hrtM, hrt_eq⟩ :=
    hsurj t (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
  have hrs_le_rt : r_s ≤ r_t := by
    by_contra hgt; push Not at hgt
    have : t < s := by
      rw [← hrt_eq, ← hrs_eq]; exact hρ₀_strict hrtM hrsM hgt
    exact hst.not_gt this
  let K' : ℝ := max 0 K
  have hK : 0 ≤ K' := le_max_left _ _
  let c (a : ℕ → MultiWienerSpace κ → ℝ) (r : ℕ) (ω : MultiWienerSpace κ) : ℝ :=
    if r < M then simpleHolding τ N a (ρ (r + 1)) ω else 0
  have hc_props (a : ℕ → MultiWienerSpace κ → ℝ)
      (ha : ∀ j < N, StronglyMeasurable[ℱ (τ j)] (a j))
      (hb : ∀ j < N, ∀ ω, |a j ω| ≤ K') :
      (∀ r < M, StronglyMeasurable[ℱ (ρ r)] (c a r)) ∧
      (∀ r < M, ∀ ω, |c a r ω| ≤ K') ∧
      (∀ u ∈ Set.Ioc 0 t, ∀ ω,
        simpleHolding ρ M (c a) u ω = simpleHolding τ N a u ω) := by
    have hρ₀_zero : ρ₀ 0 = 0 := by
      obtain ⟨r, hr, heq⟩ := hsurj 0 (Finset.mem_insert_self _ _)
      refine le_bot_iff.mp ?_
      calc ρ₀ 0 ≤ ρ₀ r := hρ₀_strict.monotoneOn (Nat.zero_le M) hr (Nat.zero_le r)
        _ = 0 := heq
    have hρ₀_le (r : ℕ) (hr : r ≤ M) : ρ₀ r ≤ t := by
      have hmem : ρ₀ r ∈ d := Finset.mem_coe.mp (hρ₀_img ▸ ⟨r, hr, rfl⟩)
      simp only [d, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hmem
      rcases hmem with h0 | hs | ht | ⟨j, _, hmin⟩
      · rw [h0]; exact zero_le
      · rw [hs]; exact hst
      · exact ht.le
      · rw [← hmin]; exact min_le_right _ _
    have hρ₀_last : ρ₀ M = t := le_antisymm (hρ₀_le M le_rfl) <|
      calc t = ρ₀ r_t := hrt_eq.symm
        _ ≤ ρ₀ M := hρ₀_strict.monotoneOn hrtM (Set.mem_Iic.mpr le_rfl) hrtM
    have hρ_lt {r : ℕ} (hr : r < M) : ρ r < ρ (r + 1) := by
      rw [hρ_eq hr.le, hρ_eq (Nat.succ_le_of_lt hr)]
      exact hρ₀_strict hr.le (Nat.succ_le_of_lt hr) (Nat.lt_succ_self r)
    have hc_eq (r : ℕ) (hr : r < M) :
        (∃ j < N, ρ (r + 1) ∈ Set.Ioc (τ j) (τ (j + 1)) ∧ τ j ≤ ρ r ∧
          ∀ ω, c a r ω = a j ω) ∨
        ((∀ j < N, ρ (r + 1) ∉ Set.Ioc (τ j) (τ (j + 1))) ∧ ∀ ω, c a r ω = 0) := by
      by_cases hex : ∃ j < N, ρ (r + 1) ∈ Set.Ioc (τ j) (τ (j + 1))
      · obtain ⟨j, hj, hmem⟩ := hex
        left; refine ⟨j, hj, hmem, ?_, fun ω ↦ ?_⟩
        · have hle_t : τ j ≤ t := hmem.1.le.trans (hρ_eq (Nat.succ_le_of_lt hr) ▸
            hρ₀_le (r + 1) (Nat.succ_le_of_lt hr))
          have hmemd : τ j ∈ d := Finset.mem_insert_of_mem <| Finset.mem_insert_of_mem <|
            Finset.mem_insert_of_mem <| Finset.mem_image.mpr
              ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_lt hj), min_eq_left hle_t⟩
          obtain ⟨q, hqM, hqeq⟩ := hsurj (τ j) hmemd
          have hqlt : q < r + 1 := by
            by_contra hge; push Not at hge
            exact hmem.1.not_ge (by
              rw [hρ_eq (Nat.succ_le_of_lt hr), ← hqeq]
              exact hρ₀_strict.monotoneOn (Nat.succ_le_of_lt hr) hqM hge)
          rw [← hqeq, hρ_eq hr.le]
          exact hρ₀_strict.monotoneOn hqM hr.le (Nat.le_of_lt_succ hqlt)
        · simp only [c, hr, ↓reduceIte]
          exact simpleHolding_of_mem_Ioc (hτ.monotoneOn _) hj hmem ω
      · right; push Not at hex
        refine ⟨hex, fun ω ↦ ?_⟩
        simp only [c, hr, ↓reduceIte, simpleHolding_def]
        exact Finset.sum_eq_zero fun j hj ↦
          Set.indicator_of_notMem (hex j (Finset.mem_range.mp hj)) _
    refine ⟨fun r hr ↦ ?_, fun r hr ω ↦ ?_, fun u hu ω ↦ ?_⟩
    · rcases hc_eq r hr with ⟨j, hj, _, hle, heq⟩ | ⟨_, heq⟩
      · rw [show c a r = a j from funext heq]; exact (ha j hj).mono (ℱ.mono hle)
      · rw [show c a r = 0 from funext heq]; exact stronglyMeasurable_zero
    · rcases hc_eq r hr with ⟨j, hj, _, _, heq⟩ | ⟨_, heq⟩
      · rw [heq ω]; exact hb j hj ω
      · rw [heq ω, abs_zero]; exact hK
    · have hu_mem : u ∈ Set.Ioc (ρ 0) (ρ M) := by
        rwa [hρ_eq (Nat.zero_le M), hρ₀_zero, hρ_eq le_rfl, hρ₀_last]
      obtain ⟨r, hr, hur⟩ := exists_lt_mem_Ioc_of_mem_Ioc hu_mem
      rw [simpleHolding_of_mem_Ioc (hρ_mono.monotoneOn _) hr hur]
      rcases hc_eq r hr with ⟨j, hj, hmem, hle, heq⟩ | ⟨hnone, heq⟩
      · rw [heq ω]
        exact (simpleHolding_of_mem_Ioc (hτ.monotoneOn _) hj
          ⟨hle.trans_lt hur.1, hur.2.trans hmem.2⟩ ω).symm
      · rw [heq ω]; symm; simp only [simpleHolding_def]
        refine Finset.sum_eq_zero fun j hj ↦ Set.indicator_of_notMem (fun hu_j ↦ ?_) _
        have hj' := Finset.mem_range.mp hj
        have hle_t : τ j ≤ t := hu_j.1.le.trans hu.2
        have hmemd : τ j ∈ d := Finset.mem_insert_of_mem <| Finset.mem_insert_of_mem <|
          Finset.mem_insert_of_mem <| Finset.mem_image.mpr
            ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_lt hj'), min_eq_left hle_t⟩
        obtain ⟨q, hqM, hqeq⟩ := hsurj (τ j) hmemd
        have hq_le_r : q ≤ r := by
          by_contra hgt; push Not at hgt
          exact hu_j.1.not_ge (hur.2.trans (by
            rw [hρ_eq (Nat.succ_le_of_lt hr), ← hqeq]
            exact hρ₀_strict.monotoneOn (Nat.succ_le_of_lt hr) hqM (Nat.succ_le_of_lt hgt)))
        have hlt1 : τ j < ρ (r + 1) :=
          (by rw [← hqeq, hρ_eq hr.le]; exact hρ₀_strict.monotoneOn hqM hr.le hq_le_r
            : τ j ≤ ρ r).trans_lt (hρ_lt hr)
        have hle2 : ρ (r + 1) ≤ τ (j + 1) := by
          by_cases hle1 : τ (j + 1) ≤ t
          · have hmem1 : τ (j + 1) ∈ d :=
              Finset.mem_insert_of_mem <| Finset.mem_insert_of_mem <|
              Finset.mem_insert_of_mem <| Finset.mem_image.mpr
                ⟨j + 1, Finset.mem_range.mpr (Nat.succ_lt_succ hj'), min_eq_left hle1⟩
            obtain ⟨q₁, hq₁M, hq₁eq⟩ := hsurj (τ (j + 1)) hmem1
            have hr_lt_q₁ : r < q₁ := by
              by_contra hge; push Not at hge
              exact hur.1.not_ge (hu_j.2.trans (by
                rw [← hq₁eq, hρ_eq hr.le]; exact hρ₀_strict.monotoneOn hq₁M hr.le hge))
            rw [hρ_eq (Nat.succ_le_of_lt hr), ← hq₁eq]
            exact hρ₀_strict.monotoneOn (Nat.succ_le_of_lt hr) hq₁M
              (Nat.succ_le_of_lt hr_lt_q₁)
          · exact (hρ_eq (Nat.succ_le_of_lt hr) ▸
              hρ₀_le (r + 1) (Nat.succ_le_of_lt hr)).trans (le_of_not_ge hle1)
        exact hnone j hj' ⟨hlt1, hle2⟩
  obtain ⟨hc₁_m, hc₁_b, hc₁_eq⟩ :=
    hc_props a₁ ha₁ fun j hj ω ↦ (hb₁ j hj ω).trans (le_max_right _ _)
  obtain ⟨hc₂_m, hc₂_b, hc₂_eq⟩ :=
    hc_props a₂ ha₂ fun j hj ω ↦ (hb₂ j hj ω).trans (le_max_right _ _)
  have hG1_t : simpleGains τ N a₁ W₁ t = simpleGains ρ M (c a₁) W₁ (ρ r_t) :=
    funext fun ω ↦ by
      rw [hρ_eq hrtM, hrt_eq]
      exact (simpleGains_congr_of_eq_on_Ioc (hρ_mono.monotoneOn _) (hτ.monotoneOn _) W₁ t ω
        fun u hu ↦ hc₁_eq u hu ω).symm
  have hG2_t : simpleGains τ N a₂ W₂ t = simpleGains ρ M (c a₂) W₂ (ρ r_t) :=
    funext fun ω ↦ by
      rw [hρ_eq hrtM, hrt_eq]
      exact (simpleGains_congr_of_eq_on_Ioc (hρ_mono.monotoneOn _) (hτ.monotoneOn _) W₂ t ω
        fun u hu ↦ hc₂_eq u hu ω).symm
  have hG1_s : simpleGains τ N a₁ W₁ s = simpleGains ρ M (c a₁) W₁ (ρ r_s) :=
    funext fun ω ↦ by
      rw [hρ_eq hrsM, hrs_eq]
      exact (simpleGains_congr_of_eq_on_Ioc (hρ_mono.monotoneOn _) (hτ.monotoneOn _) W₁ s ω
        fun u hu ↦ hc₁_eq u ⟨hu.1, hu.2.trans hst⟩ ω).symm
  have hG2_s : simpleGains τ N a₂ W₂ s = simpleGains ρ M (c a₂) W₂ (ρ r_s) :=
    funext fun ω ↦ by
      rw [hρ_eq hrsM, hrs_eq]
      exact (simpleGains_congr_of_eq_on_Ioc (hρ_mono.monotoneOn _) (hτ.monotoneOn _) W₂ s ω
        fun u hu ↦ hc₂_eq u ⟨hu.1, hu.2.trans hst⟩ ω).symm
  rw [hG1_t, hG2_t, hG1_s, hG2_s]
  let S₁ (r : ℕ) := simpleGains ρ M (c a₁) W₁ (ρ r)
  let S₂ (r : ℕ) := simpleGains ρ M (c a₂) W₂ (ρ r)
  have hstep (r : ℕ) (hrs : r_s ≤ r) (hrM : r < M) :
      ∫ ω in B, S₁ (r + 1) ω * S₂ (r + 1) ω ∂P =
        ∫ ω in B, S₁ r ω * S₂ r ω ∂P := by
    have hS₁_inc (ω : MultiWienerSpace κ) :
        S₁ (r + 1) ω - S₁ r ω = c a₁ r ω * (W₁ (ρ (r + 1)) ω - W₁ (ρ r) ω) := by
      simp only [S₁, simpleGains_def, ← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single r]
      · simp [min_eq_left (hρ_mono (Nat.le_succ r)), min_eq_right (hρ_mono (Nat.le_succ r))]
      · intro j hj hne
        have hj' := Finset.mem_range.mp hj
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · simp [min_eq_left (hρ_mono (Nat.succ_le_of_lt hlt)),
            min_eq_left (hρ_mono (hlt.le.trans (Nat.le_succ r))),
            min_eq_left (hρ_mono hlt.le),
            min_eq_left (hρ_mono (Nat.succ_le_of_lt (Nat.lt_succ_of_lt hlt)))]
        · simp [min_eq_right (hρ_mono (Nat.succ_le_of_lt hgt)),
            min_eq_right (hρ_mono (hgt.le.trans (Nat.le_succ j))),
            min_eq_right (hρ_mono hgt.le),
            min_eq_right (hρ_mono ((Nat.succ_le_of_lt hgt).trans (Nat.le_succ j)))]
      · intro hnot; exact absurd (Finset.mem_range.mpr hrM) hnot
    have hS₂_inc (ω : MultiWienerSpace κ) :
        S₂ (r + 1) ω - S₂ r ω = c a₂ r ω * (W₂ (ρ (r + 1)) ω - W₂ (ρ r) ω) := by
      simp only [S₂, simpleGains_def, ← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single r]
      · simp [min_eq_left (hρ_mono (Nat.le_succ r)), min_eq_right (hρ_mono (Nat.le_succ r))]
      · intro j hj hne
        have hj' := Finset.mem_range.mp hj
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · simp [min_eq_left (hρ_mono (Nat.succ_le_of_lt hlt)),
            min_eq_left (hρ_mono (hlt.le.trans (Nat.le_succ r))),
            min_eq_left (hρ_mono hlt.le),
            min_eq_left (hρ_mono (Nat.succ_le_of_lt (Nat.lt_succ_of_lt hlt)))]
        · simp [min_eq_right (hρ_mono (Nat.succ_le_of_lt hgt)),
            min_eq_right (hρ_mono (hgt.le.trans (Nat.le_succ j))),
            min_eq_right (hρ_mono hgt.le),
            min_eq_right (hρ_mono ((Nat.succ_le_of_lt hgt).trans (Nat.le_succ j)))]
      · intro hnot; exact absurd (Finset.mem_range.mpr hrM) hnot
    have hBr : MeasurableSet[ℱ (ρ r)] B :=
      ℱ.mono (hrs_eq ▸ hρ_eq hrsM ▸ hρ_mono hrs) B hB
    have hS₁_m : StronglyMeasurable[ℱ (ρ r)] (S₁ r) :=
      (hW₁.martingale_simpleGains (hρ_mono.monotoneOn _) hc₁_m
        (fun j hj ↦ MemLp.of_bound ((hc₁_m j hj).mono (ℱ.le _)).aestronglyMeasurable K'
          (.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs]; exact hc₁_b j hj ω))).stronglyAdapted (ρ r)
    have hS₂_m : StronglyMeasurable[ℱ (ρ r)] (S₂ r) :=
      (hW₂.martingale_simpleGains (hρ_mono.monotoneOn _) hc₂_m
        (fun j hj ↦ MemLp.of_bound ((hc₂_m j hj).mono (ℱ.le _)).aestronglyMeasurable K'
          (.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs]; exact hc₂_b j hj ω))).stronglyAdapted (ρ r)
    have hS₁_lp (q : ℕ) : MemLp (S₁ q) 2 P :=
      hW₁.memLp_simpleGains (hρ_mono.monotoneOn _) hc₁_m
        (fun j hj ↦ MemLp.of_bound ((hc₁_m j hj).mono (ℱ.le _)).aestronglyMeasurable K'
          (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hc₁_b j hj ω)) (ρ q)
    have hS₂_lp (q : ℕ) : MemLp (S₂ q) 2 P :=
      hW₂.memLp_simpleGains (hρ_mono.monotoneOn _) hc₂_m
        (fun j hj ↦ MemLp.of_bound ((hc₂_m j hj).mono (ℱ.le _)).aestronglyMeasurable K'
          (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hc₂_b j hj ω)) (ρ q)
    have hdiff_eq (ω : MultiWienerSpace κ) :
        S₁ (r + 1) ω * S₂ (r + 1) ω - S₁ r ω * S₂ r ω =
          (S₁ r ω * c a₂ r ω) * (W₂ (ρ (r + 1)) ω - W₂ (ρ r) ω) +
          (S₂ r ω * c a₁ r ω) * (W₁ (ρ (r + 1)) ω - W₁ (ρ r) ω) +
          (c a₁ r ω * c a₂ r ω) *
            ((W₁ (ρ (r + 1)) ω - W₁ (ρ r) ω) *
              (W₂ (ρ (r + 1)) ω - W₂ (ρ r) ω)) := by
      have h1 :
          S₁ (r + 1) ω = S₁ r ω + c a₁ r ω * (W₁ (ρ (r + 1)) ω - W₁ (ρ r) ω) := by
        linarith [hS₁_inc ω]
      have h2 :
          S₂ (r + 1) ω = S₂ r ω + c a₂ r ω * (W₂ (ρ (r + 1)) ω - W₂ (ρ r) ω) := by
        linarith [hS₂_inc ω]
      rw [h1, h2]; ring
    have ht1 :
        ∫ ω in B, (S₁ r ω * c a₂ r ω) *
          (W₂ (ρ (r + 1)) ω - W₂ (ρ r) ω) ∂P = 0 := by
      rw [← integral_indicator (ℱ.le _ B hBr)]
      have hmeas : StronglyMeasurable[ℱ (ρ r)]
          (fun ω ↦ B.indicator (fun ω' ↦ S₁ r ω' * c a₂ r ω') ω) :=
        (hS₁_m.mul (hc₂_m r hrM)).indicator hBr
      simpa only [Set.indicator_mul_left] using
        hW₂.integral_mul_sub_eq_zero (hρ_mono (Nat.le_succ r)) hmeas
    have ht2 :
        ∫ ω in B, (S₂ r ω * c a₁ r ω) *
          (W₁ (ρ (r + 1)) ω - W₁ (ρ r) ω) ∂P = 0 := by
      rw [← integral_indicator (ℱ.le _ B hBr)]
      have hmeas : StronglyMeasurable[ℱ (ρ r)]
          (fun ω ↦ B.indicator (fun ω' ↦ S₂ r ω' * c a₁ r ω') ω) :=
        (hS₂_m.mul (hc₁_m r hrM)).indicator hBr
      simpa only [Set.indicator_mul_left] using
        hW₁.integral_mul_sub_eq_zero (hρ_mono (Nat.le_succ r)) hmeas
    have ht3 : ∫ ω in B, (c a₁ r ω * c a₂ r ω) *
        ((W₁ (ρ (r + 1)) ω - W₁ (ρ r) ω) *
          (W₂ (ρ (r + 1)) ω - W₂ (ρ r) ω)) ∂P = 0 := by
      rw [← integral_indicator (ℱ.le _ B hBr)]
      have hB_ind : StronglyMeasurable[ℱ (ρ r)]
          (fun ω ↦ B.indicator (fun ω' ↦ c a₁ r ω' * c a₂ r ω') ω) :=
        ((hc₁_m r hrM).mul (hc₂_m r hrM)).indicator hBr
      have hΔ2_m : StronglyMeasurable[MeasurableSpace.comap
          (W₂ (ρ (r + 1)) - W₂ (ρ r)) inferInstance]
          (fun ω ↦ W₂ (ρ (r + 1)) ω - W₂ (ρ r) ω) :=
        (comap_measurable _).stronglyMeasurable
      let m2 := ℱ (ρ r) ⊔ MeasurableSpace.comap (W₂ (ρ (r + 1)) - W₂ (ρ r)) inferInstance
      have hleft_m : StronglyMeasurable[m2]
          (fun ω ↦ B.indicator (fun ω' ↦ c a₁ r ω' * c a₂ r ω') ω *
            (W₂ (ρ (r + 1)) ω - W₂ (ρ r) ω)) :=
        (hB_ind.mono le_sup_left).mul (hΔ2_m.mono le_sup_right)
      have hind1 : IndepFun
          (fun ω ↦ B.indicator (fun ω' ↦ c a₁ r ω' * c a₂ r ω') ω *
            (W₂ (ρ (r + 1)) ω - W₂ (ρ r) ω))
          (W₁ (ρ (r + 1)) - W₁ (ρ r)) P := by
        have hsup := indep_comap_sub_multiWienerCoord_sup (hρ_mono (Nat.le_succ r))
          (S := {k₂}) (k := k₁) (by simp [hne])
        have hm2_le : m2 ≤ ℱ (ρ r) ⊔ ⨆ j ∈ ({k₂} : Finset κ),
            MeasurableSpace.comap
              (multiWienerCoord j (ρ (r + 1)) - multiWienerCoord j (ρ r)) inferInstance :=
          sup_le le_sup_left (le_sup_of_le_right (by simp [W₂]))
        exact (IndepFun_iff_Indep _ _ _).mpr
          (indep_of_indep_of_le_left
            (indep_of_indep_of_le_right hsup hm2_le).symm hleft_m.measurable.comap_le)
      have hmean1 : ∫ ω, W₁ (ρ (r + 1)) ω - W₁ (ρ r) ω ∂P = 0 := by
        simpa only [Pi.sub_apply] using
          (hW₁.hasLaw_sub_of_le (hρ_mono (Nat.le_succ r))).integral_eq.trans
            integral_id_gaussianReal
      have hW2_1 : Measurable[MeasurableSpace.pi] (W₂ (ρ (r + 1))) :=
        (adapted_multiWienerCoord k₂ _).mono (ℱ.le _) le_rfl
      have hW2_0 : Measurable[MeasurableSpace.pi] (W₂ (ρ r)) :=
        (adapted_multiWienerCoord k₂ _).mono (ℱ.le _) le_rfl
      have hW1_1 : Measurable[MeasurableSpace.pi] (W₁ (ρ (r + 1))) :=
        (adapted_multiWienerCoord k₁ _).mono (ℱ.le _) le_rfl
      have hW1_0 : Measurable[MeasurableSpace.pi] (W₁ (ρ r)) :=
        (adapted_multiWienerCoord k₁ _).mono (ℱ.le _) le_rfl
      have hm2_le_amb : m2 ≤ MeasurableSpace.pi := sup_le (ℱ.le _) (hW2_1.sub hW2_0).comap_le
      have hprod := hind1.integral_fun_mul_eq_mul_integral
        (hleft_m.mono hm2_le_amb).aestronglyMeasurable (hW1_1.sub hW1_0).aestronglyMeasurable
      have hrew : (fun ω ↦ B.indicator (fun ω' ↦ (c a₁ r ω' * c a₂ r ω') *
          ((W₁ (ρ (r + 1)) ω' - W₁ (ρ r) ω') *
            (W₂ (ρ (r + 1)) ω' - W₂ (ρ r) ω'))) ω) =
          fun ω ↦ (B.indicator (fun ω' ↦ c a₁ r ω' * c a₂ r ω') ω *
            (W₂ (ρ (r + 1)) ω - W₂ (ρ r) ω)) * (W₁ (ρ (r + 1)) ω - W₁ (ρ r) ω) := by
        ext ω; by_cases hω : ω ∈ B <;> simp [hω]; ring
      simp only [Pi.sub_apply] at hprod
      rw [hrew, hprod]
      simp only [hmean1, mul_zero]
    have hi1 : IntegrableOn
        (fun ω ↦ (S₁ r ω * c a₂ r ω) * (W₂ (ρ (r + 1)) ω - W₂ (ρ r) ω)) B P := by
      have hlp : MemLp (fun ω ↦ S₁ r ω * c a₂ r ω) 2 P :=
        ((hS₁_lp r).const_mul K').mono
          ((hS₁_lp r).aestronglyMeasurable.mul
            ((hc₂_m r hrM).mono (ℱ.le _)).aestronglyMeasurable)
          (.of_forall fun ω ↦ by
            simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hK, mul_comm K']
            exact mul_le_mul_of_nonneg_left (hc₂_b r hrM ω) (abs_nonneg _))
      exact ((hW₂.memLp_mul_sub (hρ_mono (Nat.le_succ r)) (hS₁_m.mul (hc₂_m r hrM))
        hlp).integrable one_le_two).integrableOn
    have hi2 : IntegrableOn
        (fun ω ↦ (S₂ r ω * c a₁ r ω) * (W₁ (ρ (r + 1)) ω - W₁ (ρ r) ω)) B P := by
      have hlp : MemLp (fun ω ↦ S₂ r ω * c a₁ r ω) 2 P :=
        ((hS₂_lp r).const_mul K').mono
          ((hS₂_lp r).aestronglyMeasurable.mul
            ((hc₁_m r hrM).mono (ℱ.le _)).aestronglyMeasurable)
          (.of_forall fun ω ↦ by
            simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hK, mul_comm K']
            exact mul_le_mul_of_nonneg_left (hc₁_b r hrM ω) (abs_nonneg _))
      exact ((hW₁.memLp_mul_sub (hρ_mono (Nat.le_succ r)) (hS₂_m.mul (hc₁_m r hrM))
        hlp).integrable one_le_two).integrableOn
    have hi3 : IntegrableOn (fun ω ↦ (c a₁ r ω * c a₂ r ω) *
        ((W₁ (ρ (r + 1)) ω - W₁ (ρ r) ω) *
          (W₂ (ρ (r + 1)) ω - W₂ (ρ r) ω))) B P := by
      have h1 : MemLp (fun ω ↦ c a₁ r ω * (W₁ (ρ (r + 1)) ω - W₁ (ρ r) ω)) 2 P :=
        hW₁.memLp_mul_sub (hρ_mono (Nat.le_succ r)) (hc₁_m r hrM)
          (MemLp.of_bound ((hc₁_m r hrM).mono (ℱ.le _)).aestronglyMeasurable K'
            (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hc₁_b r hrM ω))
      have h2 : MemLp (fun ω ↦ c a₂ r ω * (W₂ (ρ (r + 1)) ω - W₂ (ρ r) ω)) 2 P :=
        hW₂.memLp_mul_sub (hρ_mono (Nat.le_succ r)) (hc₂_m r hrM)
          (MemLp.of_bound ((hc₂_m r hrM).mono (ℱ.le _)).aestronglyMeasurable K'
            (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hc₂_b r hrM ω))
      exact ((h1.integrable_mul h2).congr (.of_forall fun ω ↦ by
        simp only [Pi.mul_apply]; ring)).integrableOn
    have hsub0 :
        ∫ ω in B, (S₁ (r + 1) ω * S₂ (r + 1) ω - S₁ r ω * S₂ r ω) ∂P = 0 := by
      simp_rw [hdiff_eq]
      have hi12 : IntegrableOn (fun ω ↦
          (S₁ r ω * c a₂ r ω) * (W₂ (ρ (r + 1)) ω - W₂ (ρ r) ω) +
          (S₂ r ω * c a₁ r ω) * (W₁ (ρ (r + 1)) ω - W₁ (ρ r) ω)) B P := hi1.add hi2
      rw [integral_add hi12 hi3, integral_add hi1 hi2, ht1, ht2, ht3, add_zero, add_zero]
    have hS_int (q : ℕ) : Integrable (fun ω ↦ S₁ q ω * S₂ q ω) P :=
      (hS₁_lp q).integrable_mul (hS₂_lp q)
    have := integral_sub ((hS_int (r + 1)).integrableOn (s := B))
      ((hS_int r).integrableOn (s := B))
    linarith
  have hind : ∀ d : ℕ, r_s + d ≤ r_t →
      ∫ ω in B, S₁ (r_s + d) ω * S₂ (r_s + d) ω ∂P =
        ∫ ω in B, S₁ r_s ω * S₂ r_s ω ∂P := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hle
      have hlt : r_s + d < M := lt_of_lt_of_le (Nat.lt_of_succ_le hle) hrtM
      rw [← Nat.add_assoc, hstep (r_s + d) (Nat.le_add_right r_s d) hlt,
        ih (Nat.le_of_succ_le hle)]
  simpa [Nat.add_sub_of_le hrs_le_rt] using hind (r_t - r_s) (Nat.add_sub_of_le hrs_le_rt).le

/-- **Cross-Brownian martingale orthogonality**: for distinct coordinates `k₁ ≠ k₂`, the
product of two Brownian Itô integrals against `W_{k₁}` and `W_{k₂}` is a martingale. -/
theorem martingale_itoIntegral_mul_of_ne {k₁ k₂ : κ} (hne : k₁ ≠ k₂)
    {H₁ H₂ : ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hH₁ : BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) H₁)
    (hH₂ : BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) H₂) :
    Martingale (fun t ω ↦
      (isFilteredPreBrownianReal_multiWienerCoord k₁).itoIntegral H₁ t ω *
      (isFilteredPreBrownianReal_multiWienerCoord k₂).itoIntegral H₂ t ω)
      (multiWienerFiltration κ) (multiWienerMeasure κ) := by
  let P := multiWienerMeasure κ
  let ℱ := multiWienerFiltration κ
  let hW₁ := isFilteredPreBrownianReal_multiWienerCoord (κ := κ) k₁
  let hW₂ := isFilteredPreBrownianReal_multiWienerCoord (κ := κ) k₂
  have hc₁ : ∀ᵐ ω ∂P, Continuous (fun u ↦ multiWienerCoord k₁ u ω) :=
    Filter.Eventually.of_forall (continuous_multiWienerCoord k₁)
  have hc₂ : ∀ᵐ ω ∂P, Continuous (fun u ↦ multiWienerCoord k₂ u ω) :=
    Filter.Eventually.of_forall (continuous_multiWienerCoord k₂)
  let I₁ := hW₁.itoIntegral H₁
  let I₂ := hW₂.itoIntegral H₂
  refine ⟨fun t ↦ ((hW₁.martingale_itoIntegral hc₁ hH₁).stronglyAdapted t).mul
      ((hW₂.martingale_itoIntegral hc₂ hH₂).stronglyAdapted t), fun {s t} hst ↦ ?_⟩
  have hI_int (u : ℝ≥0) : Integrable (fun ω ↦ I₁ u ω * I₂ u ω) P :=
    (hW₁.memLp_itoIntegral hc₁ hH₁ u).integrable_mul (hW₂.memLp_itoIntegral hc₂ hH₂ u)
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) (hI_int t)
    (fun _ _ _ ↦ (hI_int s).integrableOn) (fun B hB _ ↦ ?_)
    ((((hW₁.martingale_itoIntegral hc₁ hH₁).stronglyAdapted s).mul
      ((hW₂.martingale_itoIntegral hc₂ hH₂).stronglyAdapted s)).aestronglyMeasurable)).symm
  obtain ⟨n₁, τ₁, a₁, C₁, _, hτ₁, ha₁, hb₁, herr₁⟩ :=
    hH₁.exists_seq_simpleHolding_tendsto_eLpNorm
  obtain ⟨n₂, τ₂, a₂, C₂, _, hτ₂, ha₂, hb₂, herr₂⟩ :=
    hH₂.exists_seq_simpleHolding_tendsto_eLpNorm
  let M₁ (m : ℕ) := simpleGains (τ₁ m) (n₁ m) (a₁ m) (multiWienerCoord k₁)
  let M₂ (m : ℕ) := simpleGains (τ₂ m) (n₂ m) (a₂ m) (multiWienerCoord k₂)
  have hM₁_lp (m : ℕ) (u : ℝ≥0) : MemLp (M₁ m u) 2 P :=
    hW₁.memLp_simpleGains (hτ₁ m).monotoneOn (ha₁ m)
      (fun j hj ↦ MemLp.of_bound ((ha₁ m j hj).mono (ℱ.le _)).aestronglyMeasurable (C₁ m)
        (.of_forall fun ω ↦ hb₁ m j hj ω)) u
  have hM₂_lp (m : ℕ) (u : ℝ≥0) : MemLp (M₂ m u) 2 P :=
    hW₂.memLp_simpleGains (hτ₂ m).monotoneOn (ha₂ m)
      (fun j hj ↦ MemLp.of_bound ((ha₂ m j hj).mono (ℱ.le _)).aestronglyMeasurable (C₂ m)
        (.of_forall fun ω ↦ hb₂ m j hj ω)) u
  have hM₁_lim (u : ℝ≥0) :
      Tendsto (fun m ↦ eLpNorm (M₁ m u - I₁ u) 2 P) atTop (𝓝 0) :=
    (hW₁.isBrownianItoIntegral_itoIntegral hc₁ hH₁).tendsto_simpleGains u n₁ τ₁ a₁
      (fun m ↦ (hτ₁ m).monotoneOn) ha₁
      (fun m j hj ↦ MemLp.of_bound ((ha₁ m j hj).mono (ℱ.le _)).aestronglyMeasurable (C₁ m)
        (.of_forall fun ω ↦ hb₁ m j hj ω)) (herr₁ u)
  have hM₂_lim (u : ℝ≥0) :
      Tendsto (fun m ↦ eLpNorm (M₂ m u - I₂ u) 2 P) atTop (𝓝 0) :=
    (hW₂.isBrownianItoIntegral_itoIntegral hc₂ hH₂).tendsto_simpleGains u n₂ τ₂ a₂
      (fun m ↦ (hτ₂ m).monotoneOn) ha₂
      (fun m j hj ↦ MemLp.of_bound ((ha₂ m j hj).mono (ℱ.le _)).aestronglyMeasurable (C₂ m)
        (.of_forall fun ω ↦ hb₂ m j hj ω)) (herr₂ u)
  have hset_lim (u : ℝ≥0) :
      Tendsto (fun m ↦ ∫ ω in B, M₁ m u ω * M₂ m u ω ∂P) atTop
        (𝓝 (∫ ω in B, I₁ u ω * I₂ u ω ∂P)) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    have hL2_1 : Tendsto (fun m ↦ (eLpNorm (M₁ m u - I₁ u) 2 P).toReal) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.toReal_zero] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp (hM₁_lim u)
    have hL2_2 : Tendsto (fun m ↦ (eLpNorm (M₂ m u - I₂ u) 2 P).toReal) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.toReal_zero] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp (hM₂_lim u)
    have hM1_bdd : ∀ᶠ m in atTop, (eLpNorm (M₁ m u) 2 P).toReal ≤
        (eLpNorm (I₁ u) 2 P).toReal + 1 := by
      filter_upwards [(tendsto_order.mp hL2_1).2 1 zero_lt_one] with m hm
      have htri :
          eLpNorm (M₁ m u) 2 P ≤ eLpNorm (M₁ m u - I₁ u) 2 P + eLpNorm (I₁ u) 2 P := by
        simpa only [sub_add_cancel] using
          eLpNorm_add_le (f := M₁ m u - I₁ u) (g := I₁ u) one_le_two
      have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
        ⟨((hM₁_lp m u).sub (hW₁.memLp_itoIntegral hc₁ hH₁ u)).eLpNorm_ne_top,
          (hW₁.memLp_itoIntegral hc₁ hH₁ u).eLpNorm_ne_top⟩) htri
      rw [ENNReal.toReal_add
        ((hM₁_lp m u).sub (hW₁.memLp_itoIntegral hc₁ hH₁ u)).eLpNorm_ne_top
        (hW₁.memLp_itoIntegral hc₁ hH₁ u).eLpNorm_ne_top] at htr
      linarith
    let C : ℝ := ((eLpNorm (I₁ u) 2 P).toReal + 1) + (eLpNorm (I₂ u) 2 P).toReal + 1
    have hC_pos : 0 < C := by positivity
    filter_upwards [hM1_bdd,
      (tendsto_order.mp hL2_1).2 (ε / (2 * C)) (by positivity),
      (tendsto_order.mp hL2_2).2 (ε / (2 * C)) (by positivity)] with m hbm h1m h2m
    have hM_int : Integrable (fun ω ↦ M₁ m u ω * M₂ m u ω) P :=
      (hM₁_lp m u).integrable_mul (hM₂_lp m u)
    rw [Real.dist_eq, ← integral_sub hM_int.integrableOn (hI_int u).integrableOn]
    have hcs (f g : MultiWienerSpace κ → ℝ) (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
        ∫ ω, |f ω * g ω| ∂P ≤ (eLpNorm f 2 P).toReal * (eLpNorm g 2 P).toReal := by
      have h1 := ENNReal.toReal_mono
        (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top)
        (eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1)
          hf.aestronglyMeasurable hg.aestronglyMeasurable)
      have hsm : AEStronglyMeasurable (f • g) P :=
        hf.aestronglyMeasurable.smul hg.aestronglyMeasurable
      rw [ENNReal.toReal_mul, eLpNorm_one_eq_lintegral_eNorm hsm,
        ← integral_norm_eq_lintegral_eNorm hsm] at h1
      simpa only [Pi.smul_apply, smul_eq_mul, Pi.mul_apply, Real.norm_eq_abs] using h1
    have habs : |∫ ω in B, (M₁ m u ω * M₂ m u ω - I₁ u ω * I₂ u ω) ∂P| ≤
        ∫ ω, |M₁ m u ω * (M₂ m u ω - I₂ u ω)| ∂P +
        ∫ ω, |(M₁ m u ω - I₁ u ω) * I₂ u ω| ∂P := by
      calc |∫ ω in B, (M₁ m u ω * M₂ m u ω - I₁ u ω * I₂ u ω) ∂P|
          ≤ ∫ ω in B, |M₁ m u ω * M₂ m u ω - I₁ u ω * I₂ u ω| ∂P :=
            abs_integral_le_integral_abs
        _ ≤ ∫ ω, |M₁ m u ω * M₂ m u ω - I₁ u ω * I₂ u ω| ∂P :=
            setIntegral_le_integral (hM_int.sub (hI_int u)).norm
              (.of_forall fun _ ↦ abs_nonneg _)
        _ ≤ ∫ ω, (|M₁ m u ω * (M₂ m u ω - I₂ u ω)| +
              |(M₁ m u ω - I₁ u ω) * I₂ u ω|) ∂P :=
            integral_mono (hM_int.sub (hI_int u)).norm
              (((hM₁_lp m u).integrable_mul ((hM₂_lp m u).sub
                (hW₂.memLp_itoIntegral hc₂ hH₂ u))).norm.add
                ((((hM₁_lp m u).sub (hW₁.memLp_itoIntegral hc₁ hH₁ u)).integrable_mul
                  (hW₂.memLp_itoIntegral hc₂ hH₂ u)).norm))
              fun ω ↦ by
                rw [show M₁ m u ω * M₂ m u ω - I₁ u ω * I₂ u ω =
                  M₁ m u ω * (M₂ m u ω - I₂ u ω) +
                    (M₁ m u ω - I₁ u ω) * I₂ u ω by ring]
                exact abs_add_le _ _
        _ = _ := integral_add
            ((hM₁_lp m u).integrable_mul ((hM₂_lp m u).sub
              (hW₂.memLp_itoIntegral hc₂ hH₂ u))).norm
            (((hM₁_lp m u).sub (hW₁.memLp_itoIntegral hc₁ hH₁ u)).integrable_mul
              (hW₂.memLp_itoIntegral hc₂ hH₂ u)).norm
    have hcs1 := hcs (M₁ m u) (M₂ m u - I₂ u) (hM₁_lp m u)
      ((hM₂_lp m u).sub (hW₂.memLp_itoIntegral hc₂ hH₂ u))
    have hcs2 := hcs (M₁ m u - I₁ u) (I₂ u)
      ((hM₁_lp m u).sub (hW₁.memLp_itoIntegral hc₁ hH₁ u))
      (hW₂.memLp_itoIntegral hc₂ hH₂ u)
    have hb1 :
        (eLpNorm (M₁ m u) 2 P).toReal * (eLpNorm (M₂ m u - I₂ u) 2 P).toReal < ε / 2 := by
      have h1 : (eLpNorm (M₁ m u) 2 P).toReal ≤ C := hbm.trans (by
        dsimp only [C]; linarith [ENNReal.toReal_nonneg (a := eLpNorm (I₂ u) 2 P)])
      calc (eLpNorm (M₁ m u) 2 P).toReal * (eLpNorm (M₂ m u - I₂ u) 2 P).toReal
          ≤ C * (eLpNorm (M₂ m u - I₂ u) 2 P).toReal :=
            mul_le_mul_of_nonneg_right h1 ENNReal.toReal_nonneg
        _ < C * (ε / (2 * C)) := mul_lt_mul_of_pos_left h2m hC_pos
        _ = ε / 2 := by field_simp
    have hb2 :
        (eLpNorm (M₁ m u - I₁ u) 2 P).toReal * (eLpNorm (I₂ u) 2 P).toReal < ε / 2 := by
      have h2 : (eLpNorm (I₂ u) 2 P).toReal ≤ C := by
        dsimp only [C]; linarith [ENNReal.toReal_nonneg (a := eLpNorm (I₁ u) 2 P)]
      calc (eLpNorm (M₁ m u - I₁ u) 2 P).toReal * (eLpNorm (I₂ u) 2 P).toReal
          ≤ (eLpNorm (M₁ m u - I₁ u) 2 P).toReal * C :=
            mul_le_mul_of_nonneg_left h2 ENNReal.toReal_nonneg
        _ < (ε / (2 * C)) * C := mul_lt_mul_of_pos_right h1m hC_pos
        _ = ε / 2 := by field_simp
    simp only [Pi.sub_apply] at hcs1 hcs2
    linarith
  have heq_m (m : ℕ) :
      ∫ ω in B, M₁ m t ω * M₂ m t ω ∂P =
        ∫ ω in B, M₁ m s ω * M₂ m s ω ∂P := by
    let Km : ℝ := max 0 (max (C₁ m) (C₂ m))
    have hKm : 0 ≤ Km := le_max_left _ _
    obtain ⟨Nm, ρm, bm, hρm_mono, -, -, hbm_m, hbm_b, hbm_eq⟩ :=
      refine_finite_simpleHoldings (κ := Bool) (ℱ := ℱ) t hKm
        (fun b ↦ if b then n₁ m else n₂ m)
        (fun b ↦ if b then τ₁ m else τ₂ m)
        (fun b ↦ if b then a₁ m else a₂ m)
        (fun b ↦ by cases b <;> simp [(hτ₁ m).monotoneOn, (hτ₂ m).monotoneOn])
        (fun b j hj ↦ by
          cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hj ⊢
          exacts [ha₂ m j hj, ha₁ m j hj])
        (fun b j ω hj ↦ by
          cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hj ⊢
          · have h2 := hb₂ m j hj ω; rw [Real.norm_eq_abs] at h2
            exact h2.trans ((le_max_right _ _).trans (le_max_right _ _))
          · have h1 := hb₁ m j hj ω; rw [Real.norm_eq_abs] at h1
            exact h1.trans ((le_max_left _ _).trans (le_max_right _ _)))
    have hM1_eq (u : ℝ≥0) (hu : u ≤ t) :
        M₁ m u = simpleGains ρm Nm (bm true) (multiWienerCoord k₁) u := funext fun ω ↦
      (simpleGains_congr_of_eq_on_Ioc (hρm_mono.monotoneOn _) (hτ₁ m).monotoneOn _ u ω
        fun v hv ↦ by simpa using hbm_eq true v ⟨hv.1, hv.2.trans hu⟩ ω).symm
    have hM2_eq (u : ℝ≥0) (hu : u ≤ t) :
        M₂ m u = simpleGains ρm Nm (bm false) (multiWienerCoord k₂) u := funext fun ω ↦
      (simpleGains_congr_of_eq_on_Ioc (hρm_mono.monotoneOn _) (hτ₂ m).monotoneOn _ u ω
        fun v hv ↦ by simpa using hbm_eq false v ⟨hv.1, hv.2.trans hu⟩ ω).symm
    rw [hM1_eq t le_rfl, hM2_eq t le_rfl, hM1_eq s hst, hM2_eq s hst]
    exact setIntegral_simpleGains_mul_eq_of_ne hne hρm_mono hst
      (hbm_m true) (hbm_m false) (fun j hj ω ↦ hbm_b true j ω hj)
      (fun j hj ω ↦ hbm_b false j ω hj) hB
  exact tendsto_nhds_unique (hset_lim s) ((hset_lim t).congr fun m ↦ heq_m m)

/-- Pulling a bounded `ℱ a`-measurable factor `ξ` out of an Itô integral over `(a, b]`. -/
lemma itoIntegral_mul_indicator_Ioc_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun u ↦ W u ω))
    {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H)
    {a b : ℝ≥0} (hab : a ≤ b) {ξ : Ω → ℝ} {M : ℝ}
    (hξ_m : StronglyMeasurable[ℱ a] ξ) (hξ_b : ∀ ω, |ξ ω| ≤ M) :
    hW.itoIntegral (fun u ω ↦ if a < u ∧ u ≤ b then ξ ω * H u ω else 0) b =ᵐ[P]
      fun ω ↦ ξ ω * (hW.itoIntegral H b ω - hW.itoIntegral H a ω) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let H_ind (u : ℝ≥0) (ω : Ω) : ℝ := if a < u ∧ u ≤ b then H u ω else 0
  let ξH (u : ℝ≥0) (ω : Ω) : ℝ := if a < u ∧ u ≤ b then ξ ω * H u ω else 0
  have hH_ind_eq : H_ind = (fun u ω ↦ if u ≤ b then H u ω else 0) -
      (fun u ω ↦ if u ≤ a then H u ω else 0) := by
    ext u ω; simp only [H_ind, Pi.sub_apply]
    by_cases hub : u ≤ b <;> by_cases hua : u ≤ a
    · simp [hub, hua, not_lt.mpr hua]
    · simp [hub, hua, lt_of_not_ge hua]
    · exact absurd (hua.trans hab) hub
    · simp [hub, hua]
  have hH_ind_bi : BrownianIntegrable ℱ P H_ind := by
    rw [hH_ind_eq]; exact (hH.ite_le_const b).sub (hH.ite_le_const a)
  have hξ_pred :
      IsStronglyPredictable ℱ (fun u ω ↦ if a < u ∧ u ≤ b then ξ ω else 0) := by
    have heq : (fun u ω ↦ if a < u ∧ u ≤ b then ξ ω else 0) =
        simpleHolding (fun j ↦ if j = 0 then a else b) 1 (fun _ ↦ ξ) := by
      ext u ω; simp [simpleHolding_def, Set.indicator, Set.mem_Ioc]
    rw [heq]
    exact isStronglyPredictable_simpleHolding fun j hj ↦ by
      obtain rfl := Nat.lt_one_iff.mp hj; simpa using hξ_m
  have hξH_eq : ξH = fun u ω ↦ (if a < u ∧ u ≤ b then ξ ω else 0) * H u ω := by
    ext u ω; dsimp only [ξH]; split_ifs <;> simp
  have hξH_bi : BrownianIntegrable ℱ P ξH := by
    have hξH_pred : IsStronglyPredictable ℱ ξH := by
      rw [hξH_eq]; exact hξ_pred.mul hH.isStronglyPredictable
    refine ⟨hξH_pred, fun T ↦ ?_⟩
    have hM0 : 0 ≤ max 0 M := le_max_left _ _
    refine ((hH.memLp T).const_mul (max 0 M)).mono
      (hξH_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ ?_)
    rcases p with ⟨u, ω⟩
    simp only [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul, abs_of_nonneg hM0, ξH]
    split_ifs
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_right ((hξ_b ω).trans (le_max_right _ _)) (abs_nonneg _)
    · rw [abs_zero]; positivity
  obtain ⟨n, τ, c, C, _, hτ, hc_m, hc_b, herr⟩ := hH.exists_seq_simpleHolding_tendsto_eLpNorm
  let τ' (m j : ℕ) : ℝ≥0 := max a (min (τ m j) b)
  let c' (m j : ℕ) (ω : Ω) : ℝ := if τ m j ≤ b then c m j ω else 0
  let ξc' (m j : ℕ) (ω : Ω) : ℝ := ξ ω * c' m j ω
  have hτ'_mono (m : ℕ) : MonotoneOn (τ' m) (Set.Iic (n m)) := fun i hi j hj hij ↦
    max_le_max_left a (min_le_min_right b ((hτ m).monotoneOn hi hj hij))
  have hc'_m (m j : ℕ) (hj : j < n m) : StronglyMeasurable[ℱ (τ' m j)] (c' m j) := by
    by_cases hjb : τ m j ≤ b
    · have heq : c' m j = c m j := funext fun ω ↦ by simp [c', hjb]
      rw [heq]
      have hle : τ m j ≤ τ' m j := by
        dsimp only [τ']; rw [min_eq_left hjb]; exact le_max_right _ _
      exact (hc_m m j hj).mono (ℱ.mono hle)
    · have heq : c' m j = 0 := funext fun ω ↦ by simp [c', hjb]
      rw [heq]; exact stronglyMeasurable_zero
  have hξc'_m (m j : ℕ) (hj : j < n m) : StronglyMeasurable[ℱ (τ' m j)] (ξc' m j) :=
    (hξ_m.mono (ℱ.mono (le_max_left a _))).mul (hc'_m m j hj)
  have hξc'_lp (m j : ℕ) (hj : j < n m) : MemLp (ξc' m j) 2 P := by
    refine MemLp.of_bound ((hξc'_m m j hj).mono (ℱ.le _)).aestronglyMeasurable
      (max 0 M * max 0 (C m)) (.of_forall fun ω ↦ ?_)
    simp only [Real.norm_eq_abs, ξc', c', abs_mul]
    split_ifs
    · have hcb := hc_b m j hj ω; rw [Real.norm_eq_abs] at hcb
      exact mul_le_mul ((hξ_b ω).trans (le_max_right _ _))
        (hcb.trans (le_max_right _ _))
        (abs_nonneg _) (le_max_left _ _)
    · rw [abs_zero, mul_zero]; positivity
  have hhold_eq (m : ℕ) (u : ℝ≥0) (hu : u ∈ Set.Ioc 0 b) (ω : Ω) :
      simpleHolding (τ' m) (n m) (ξc' m) u ω =
        if a < u ∧ u ≤ b then ξ ω * simpleHolding (τ m) (n m) (c m) u ω else 0 := by
    by_cases hua : a < u
    · have hcond : a < u ∧ u ≤ b := ⟨hua, hu.2⟩
      simp only [hcond, and_self, ↓reduceIte, simpleHolding_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' := Finset.mem_range.mp hj
      have hiff : u ∈ Set.Ioc (τ' m j) (τ' m (j + 1)) ↔
          u ∈ Set.Ioc (τ m j) (τ m (j + 1)) := by
        simp only [Set.mem_Ioc, τ', max_lt_iff, le_max_iff, min_lt_iff, le_min_iff]
        constructor
        · rintro ⟨⟨_, h1 | h1⟩, h2 | ⟨h2, _⟩⟩
          · exact absurd h2 hua.not_ge
          · exact ⟨h1, h2⟩
          · exact absurd hu.2 h1.not_ge
          · exact absurd hu.2 h1.not_ge
        · rintro ⟨h1, h2⟩
          exact ⟨⟨hua, Or.inl h1⟩, Or.inr ⟨h2, hu.2⟩⟩
      by_cases hmem : u ∈ Set.Ioc (τ m j) (τ m (j + 1))
      · have hjb : τ m j ≤ b := hmem.1.le.trans hu.2
        rw [Set.indicator_of_mem (hiff.mpr hmem), Set.indicator_of_mem hmem]
        simp [ξc', c', hjb]
      · rw [Set.indicator_of_notMem (mt hiff.mp hmem), Set.indicator_of_notMem hmem, mul_zero]
    · have hnot : ¬ (a < u ∧ u ≤ b) := fun h ↦ hua h.1
      simp only [hnot, ↓reduceIte, simpleHolding_def]
      refine Finset.sum_eq_zero fun j _ ↦ Set.indicator_of_notMem (fun hmem ↦ ?_) _
      exact hua ((le_max_left a _).trans_lt hmem.1)
  have hgains_eq (m : ℕ) (ω : Ω) :
      simpleGains (τ' m) (n m) (ξc' m) W b ω =
        ξ ω * (simpleGains (τ m) (n m) (c m) W b ω -
          simpleGains (τ m) (n m) (c m) W a ω) := by
    simp only [simpleGains_def, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' := Finset.mem_range.mp hj
    have hstep : τ m j ≤ τ m (j + 1) :=
      (hτ m).monotoneOn hj'.le (Nat.succ_le_of_lt hj') (Nat.le_succ j)
    have hτ'b (k : ℕ) : min (τ' m k) b = τ' m k :=
      min_eq_left (max_le hab (min_le_right _ _))
    rw [hτ'b (j + 1), hτ'b j]
    dsimp only [ξc', c', τ']
    by_cases h1 : τ m (j + 1) ≤ a
    · have h0 : τ m j ≤ a := hstep.trans h1
      have h0b : τ m j ≤ b := h0.trans hab
      have h1b : τ m (j + 1) ≤ b := h1.trans hab
      simp [h0b, min_eq_left h1b, min_eq_left h0, min_eq_left h1,
        max_eq_left h0, max_eq_left h1]
    · push Not at h1
      by_cases h0 : τ m j ≤ a
      · have h0b : τ m j ≤ b := h0.trans hab
        simp only [h0b, ↓reduceIte, min_eq_left h0b, min_eq_left h0, min_eq_right h1.le,
          max_eq_left h0, max_eq_right (le_min h1.le hab)]
        ring
      · push Not at h0
        by_cases h0b : τ m j ≤ b
        · simp only [h0b, ↓reduceIte, min_eq_left h0b, min_eq_right h0.le, min_eq_right h1.le,
            max_eq_right h0.le, max_eq_right (le_min h1.le hab)]
          ring
        · push Not at h0b
          have h1b : b ≤ τ m (j + 1) := h0b.le.trans hstep
          have hjb' : ¬ τ m j ≤ b := not_le.mpr h0b
          simp only [hjb', ↓reduceIte, min_eq_right h0b.le, min_eq_right h1b, min_eq_right h0.le,
            min_eq_right h1.le]
          ring
  have herr_ξ : Tendsto (fun m ↦ eLpNorm
      (fun p ↦ simpleHolding (τ' m) (n m) (ξc' m) p.1 p.2 - ξH p.1 p.2) 2
        ((timeMeasure b).prod P)) atTop (𝓝 0) := by
    have hM0 : 0 ≤ max 0 M := le_max_left _ _
    have hbound : ∀ m, eLpNorm
        (fun p ↦ simpleHolding (τ' m) (n m) (ξc' m) p.1 p.2 - ξH p.1 p.2) 2
          ((timeMeasure b).prod P) ≤
        ENNReal.ofReal (max 0 M) * eLpNorm
          (fun p ↦ simpleHolding (τ m) (n m) (c m) p.1 p.2 - H p.1 p.2) 2
            ((timeMeasure b).prod P) := fun m ↦ by
      have hnull : ((timeMeasure b).prod P) ((Set.Ioc 0 b)ᶜ ×ˢ (Set.univ : Set Ω)) = 0 := by
        rw [Measure.prod_prod, timeMeasure_def, Measure.restrict_apply measurableSet_Ioc.compl,
          Set.compl_inter_self, measure_empty, zero_mul]
      have hsm : AEStronglyMeasurable
          (fun p : ℝ≥0 × Ω ↦ simpleHolding (τ' m) (n m) (ξc' m) p.1 p.2 - ξH p.1 p.2)
          ((timeMeasure b).prod P) :=
        (((isStronglyPredictable_simpleHolding (hξc'_m m)).mono ℱ.predictable_le_prod).sub
          (hξH_bi.isStronglyPredictable.mono ℱ.predictable_le_prod)).aestronglyMeasurable
      have hsc := eLpNorm_const_smul (max 0 M)
        (fun p : ℝ≥0 × Ω ↦ simpleHolding (τ m) (n m) (c m) p.1 p.2 - H p.1 p.2) 2
        ((timeMeasure b).prod P)
      rw [Real.eNorm_eq_ofReal hM0] at hsc
      rw [← hsc]
      refine eLpNorm_mono_ae hsm ?_
      filter_upwards [compl_mem_ae_iff.mpr hnull] with p hp
      have hpIoc : p.1 ∈ Set.Ioc 0 b := by simpa using hp
      rw [hhold_eq m p.1 hpIoc p.2]
      simp only [ξH, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hM0]
      split_ifs
      · rw [← mul_sub, abs_mul]
        exact mul_le_mul_of_nonneg_right ((hξ_b p.2).trans (le_max_right _ _)) (abs_nonneg _)
      · rw [sub_self, abs_zero]; positivity
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ENNReal.Tendsto.const_mul (herr b) (Or.inr ENNReal.ofReal_ne_top))
      (fun _ ↦ zero_le) hbound
  have hlim1 := (hW.isBrownianItoIntegral_itoIntegral hc hξH_bi).tendsto_simpleGains b n τ' ξc'
    hτ'_mono hξc'_m hξc'_lp herr_ξ
  have hlim2 : Tendsto (fun m ↦ eLpNorm
      (simpleGains (τ' m) (n m) (ξc' m) W b -
        fun ω ↦ ξ ω * (hW.itoIntegral H b ω - hW.itoIntegral H a ω)) 2 P)
      atTop (𝓝 0) := by
    have hM0 : 0 ≤ max 0 M := le_max_left _ _
    have hlim_b := (hW.isBrownianItoIntegral_itoIntegral hc hH).tendsto_simpleGains b n τ c
      (fun m ↦ (hτ m).monotoneOn) hc_m
      (fun m j hj ↦ MemLp.of_bound ((hc_m m j hj).mono (ℱ.le _)).aestronglyMeasurable (C m)
        (.of_forall fun ω ↦ hc_b m j hj ω)) (herr b)
    have hlim_a := (hW.isBrownianItoIntegral_itoIntegral hc hH).tendsto_simpleGains a n τ c
      (fun m ↦ (hτ m).monotoneOn) hc_m
      (fun m j hj ↦ MemLp.of_bound ((hc_m m j hj).mono (ℱ.le _)).aestronglyMeasurable (C m)
        (.of_forall fun ω ↦ hc_b m j hj ω)) (herr a)
    have hsum_lim : Tendsto (fun m ↦ ENNReal.ofReal (max 0 M) *
        (eLpNorm (simpleGains (τ m) (n m) (c m) W b - hW.itoIntegral H b) 2 P +
         eLpNorm (simpleGains (τ m) (n m) (c m) W a - hW.itoIntegral H a) 2 P))
        atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (max 0 M))
        (hlim_b.add hlim_a) (Or.inr ENNReal.ofReal_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_lim
      (fun _ ↦ zero_le) fun m ↦ ?_
    have hrew : simpleGains (τ' m) (n m) (ξc' m) W b -
        (fun ω ↦ ξ ω * (hW.itoIntegral H b ω - hW.itoIntegral H a ω)) =
        fun ω ↦ ξ ω * ((simpleGains (τ m) (n m) (c m) W b ω - hW.itoIntegral H b ω) -
          (simpleGains (τ m) (n m) (c m) W a ω - hW.itoIntegral H a ω)) := funext fun ω ↦ by
      simp only [Pi.sub_apply, hgains_eq m ω]; ring
    rw [hrew]
    have hsm : AEStronglyMeasurable (fun ω ↦ ξ ω * ((simpleGains (τ m) (n m) (c m) W b ω -
        hW.itoIntegral H b ω) -
        (simpleGains (τ m) (n m) (c m) W a ω - hW.itoIntegral H a ω))) P :=
      ((hξ_m.mono (ℱ.le _)).aestronglyMeasurable).mul
        ((((hW.memLp_simpleGains (hτ m).monotoneOn (hc_m m)
          (fun j hj ↦ MemLp.of_bound ((hc_m m j hj).mono (ℱ.le _)).aestronglyMeasurable (C m)
            (.of_forall fun ω ↦ hc_b m j hj ω)) b).sub (hW.memLp_itoIntegral hc hH b)).sub
         ((hW.memLp_simpleGains (hτ m).monotoneOn (hc_m m)
          (fun j hj ↦ MemLp.of_bound ((hc_m m j hj).mono (ℱ.le _)).aestronglyMeasurable (C m)
            (.of_forall fun ω ↦ hc_b m j hj ω)) a).sub
            (hW.memLp_itoIntegral hc hH a))).aestronglyMeasurable)
    have h1 : eLpNorm (fun ω ↦ ξ ω * ((simpleGains (τ m) (n m) (c m) W b ω -
          hW.itoIntegral H b ω) -
          (simpleGains (τ m) (n m) (c m) W a ω - hW.itoIntegral H a ω))) 2 P ≤
        ENNReal.ofReal (max 0 M) * eLpNorm
          ((simpleGains (τ m) (n m) (c m) W b - hW.itoIntegral H b) -
           (simpleGains (τ m) (n m) (c m) W a - hW.itoIntegral H a)) 2 P := by
      have hsc := eLpNorm_const_smul (max 0 M)
        ((simpleGains (τ m) (n m) (c m) W b - hW.itoIntegral H b) -
         (simpleGains (τ m) (n m) (c m) W a - hW.itoIntegral H a)) 2 P
      rw [Real.eNorm_eq_ofReal hM0] at hsc
      rw [← hsc]
      refine eLpNorm_mono_ae hsm (.of_forall fun ω ↦ ?_)
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg hM0]
      exact mul_le_mul_of_nonneg_right ((hξ_b ω).trans (le_max_right _ _)) (abs_nonneg _)
    exact h1.trans (mul_le_mul_right (eLpNorm_sub_le one_le_two) _)
  have hdiff_lp : MemLp (fun ω ↦ hW.itoIntegral H b ω - hW.itoIntegral H a ω) 2 P :=
    (hW.memLp_itoIntegral hc hH b).sub (hW.memLp_itoIntegral hc hH a)
  exact ae_eq_of_tendsto_eLpNorm_two
    (fun m ↦ hW.memLp_simpleGains (hτ'_mono m) (hξc'_m m) (hξc'_lp m) b)
    (hW.memLp_itoIntegral hc hξH_bi b)
    ((hdiff_lp.const_mul (max 0 M)).mono
      (((hξ_m.mono (ℱ.le _)).aestronglyMeasurable).mul hdiff_lp.aestronglyMeasurable)
      (.of_forall fun ω ↦ by
        simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_left (0 : ℝ) M)]
        exact mul_le_mul_of_nonneg_right ((hξ_b ω).trans (le_max_right _ _)) (abs_nonneg _)))
    hlim1 hlim2

/-- Locally bounded multi-Brownian Itô process on `MultiWienerSpace κ`: a continuous, strongly
predictable, locally bounded process satisfying
$X_t = X_0 + \int_0^t a_s\,ds + \sum_{k \in \kappa} \int_0^t b^{(k)}_s\,dW^{(k)}_s$ a.s. for all
$t \in \mathbb{R}_{\ge 0}$, with locally bounded strongly predictable drift $a$ and diffusions
$b^{(k)}$. -/
structure IsBoundedMultiItoProcess (X : ℝ≥0 → MultiWienerSpace κ → ℝ)
    (X₀ : MultiWienerSpace κ → ℝ) (drift : ℝ≥0 → MultiWienerSpace κ → ℝ)
    (diff : κ → ℝ≥0 → MultiWienerSpace κ → ℝ) : Prop where
  /-- Strong predictability of `X`. -/
  isStronglyPredictable_X : IsStronglyPredictable (multiWienerFiltration κ) X
  /-- Almost-sure sample-path continuity of `X`. -/
  ae_continuous_X : ∀ᵐ ω ∂(multiWienerMeasure κ), Continuous (fun t ↦ X t ω)
  /-- Local uniform bound on `X` over compact horizons `[0, T]`. -/
  local_bound_X : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ t ≤ T, ∀ ω, |X t ω| ≤ M
  /-- Strong predictability of the drift `drift`. -/
  isStronglyPredictable_drift : IsStronglyPredictable (multiWienerFiltration κ) drift
  /-- Local uniform bound on `drift` over compact horizons `[0, T]`. -/
  local_bound_drift : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ t ≤ T, ∀ ω, |drift t ω| ≤ M
  /-- Strong predictability of each diffusion integrand `diff k`. -/
  isStronglyPredictable_diff : ∀ k : κ, IsStronglyPredictable (multiWienerFiltration κ) (diff k)
  /-- Local uniform bound on `diff` over compact horizons `[0, T]`. -/
  local_bound_diff :
    ∀ T : ℝ≥0, ∃ M : ℝ, ∀ k : κ, ∀ t ≤ T, ∀ ω, |diff k t ω| ≤ M
  /-- Integral representation at every time `t`. -/
  ae_eq : ∀ t : ℝ≥0, X t =ᵐ[multiWienerMeasure κ] fun ω ↦
    X₀ ω + (∫ s in Set.Ioc 0 t, drift s ω ∂nnvolume) + multiItoIntegral diff t ω

/-- Each diffusion coefficient of an `IsBoundedMultiItoProcess` is `BrownianIntegrable`. -/
lemma IsBoundedMultiItoProcess.brownianIntegrable_diff
    {X : ℝ≥0 → MultiWienerSpace κ → ℝ} {X₀ : MultiWienerSpace κ → ℝ}
    {drift : ℝ≥0 → MultiWienerSpace κ → ℝ}
    {diff : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hX : IsBoundedMultiItoProcess X X₀ drift diff) (k : κ) :
    BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (diff k) :=
  brownianIntegrable_of_local_bound (hX.isStronglyPredictable_diff k) fun T ↦ by
    obtain ⟨M, hM⟩ := hX.local_bound_diff T; exact ⟨M, hM k⟩

/-- Addition of two bounded multi-Brownian Itô processes. -/
lemma IsBoundedMultiItoProcess.add
    {X Y : ℝ≥0 → MultiWienerSpace κ → ℝ} {X₀ Y₀ : MultiWienerSpace κ → ℝ}
    {a c : ℝ≥0 → MultiWienerSpace κ → ℝ}
    {b d : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hX : IsBoundedMultiItoProcess X X₀ a b) (hY : IsBoundedMultiItoProcess Y Y₀ c d) :
    IsBoundedMultiItoProcess (fun t ω ↦ X t ω + Y t ω) (fun ω ↦ X₀ ω + Y₀ ω)
      (fun t ω ↦ a t ω + c t ω) (fun k t ω ↦ b k t ω + d k t ω) := by
  let P := multiWienerMeasure κ
  let ℱ := multiWienerFiltration κ
  let hW (k : κ) := isFilteredPreBrownianReal_multiWienerCoord (κ := κ) k
  have hc (k : κ) : ∀ᵐ ω ∂P, Continuous (fun u ↦ multiWienerCoord k u ω) :=
    Filter.Eventually.of_forall (continuous_multiWienerCoord k)
  refine ⟨hX.isStronglyPredictable_X.add hY.isStronglyPredictable_X, ?_, ?_,
    hX.isStronglyPredictable_drift.add hY.isStronglyPredictable_drift, ?_,
    fun k ↦ (hX.isStronglyPredictable_diff k).add (hY.isStronglyPredictable_diff k), ?_, ?_⟩
  · filter_upwards [hX.ae_continuous_X, hY.ae_continuous_X] with ω h1 h2; exact h1.add h2
  · intro T
    obtain ⟨M₁, hM₁⟩ := hX.local_bound_X T
    obtain ⟨M₂, hM₂⟩ := hY.local_bound_X T
    exact ⟨M₁ + M₂, fun t ht ω ↦
      (abs_add_le _ _).trans (add_le_add (hM₁ t ht ω) (hM₂ t ht ω))⟩
  · intro T
    obtain ⟨M₁, hM₁⟩ := hX.local_bound_drift T
    obtain ⟨M₂, hM₂⟩ := hY.local_bound_drift T
    exact ⟨M₁ + M₂, fun t ht ω ↦
      (abs_add_le _ _).trans (add_le_add (hM₁ t ht ω) (hM₂ t ht ω))⟩
  · intro T
    obtain ⟨M₁, hM₁⟩ := hX.local_bound_diff T
    obtain ⟨M₂, hM₂⟩ := hY.local_bound_diff T
    exact ⟨M₁ + M₂, fun k t ht ω ↦
      (abs_add_le _ _).trans (add_le_add (hM₁ k t ht ω) (hM₂ k t ht ω))⟩
  · intro t
    obtain ⟨Ma, hMa⟩ := hX.local_bound_drift t
    obtain ⟨Mc, hMc⟩ := hY.local_bound_drift t
    have hadd_ito (k : κ) : (hW k).itoIntegral (fun u ω ↦ b k u ω + d k u ω) t =ᵐ[P]
        fun ω ↦ (hW k).itoIntegral (b k) t ω + (hW k).itoIntegral (d k) t ω :=
      ((hW k).itoIntegral_add_indist (hc k) (hX.brownianIntegrable_diff k)
        (hY.brownianIntegrable_diff k)).ae_eq_eval t
    filter_upwards [hX.ae_eq t, hY.ae_eq t, ae_all_iff.mpr hadd_ito] with ω h1 h2 h3
    have hint_a : IntegrableOn (fun s ↦ a s ω) (Set.Ioc 0 t) nnvolume :=
      IntegrableOn.of_bound (by simp [nnvolume_Ioc])
        (((hX.isStronglyPredictable_drift.mono ℱ.predictable_le_prod).measurable.comp
          (measurable_id.prodMk measurable_const)).aestronglyMeasurable) Ma
        (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ by
          rw [Real.norm_eq_abs]; exact hMa s hs.2 ω)
    have hint_c : IntegrableOn (fun s ↦ c s ω) (Set.Ioc 0 t) nnvolume :=
      IntegrableOn.of_bound (by simp [nnvolume_Ioc])
        (((hY.isStronglyPredictable_drift.mono ℱ.predictable_le_prod).measurable.comp
          (measurable_id.prodMk measurable_const)).aestronglyMeasurable) Mc
        (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ by
          rw [Real.norm_eq_abs]; exact hMc s hs.2 ω)
    have hsum_ito : multiItoIntegral (fun k u ω ↦ b k u ω + d k u ω) t ω =
        multiItoIntegral b t ω + multiItoIntegral d t ω := by
      simp only [multiItoIntegral_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ h3 k
    rw [h1, h2, integral_add hint_a hint_c, hsum_ito]; ring

/-- Scalar multiplication of a bounded multi-Brownian Itô process. -/
lemma IsBoundedMultiItoProcess.const_mul (r : ℝ)
    {X : ℝ≥0 → MultiWienerSpace κ → ℝ} {X₀ : MultiWienerSpace κ → ℝ}
    {a : ℝ≥0 → MultiWienerSpace κ → ℝ}
    {b : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hX : IsBoundedMultiItoProcess X X₀ a b) :
    IsBoundedMultiItoProcess (fun t ω ↦ r * X t ω) (fun ω ↦ r * X₀ ω)
      (fun t ω ↦ r * a t ω) (fun k t ω ↦ r * b k t ω) := by
  let P := multiWienerMeasure κ
  let hW (k : κ) := isFilteredPreBrownianReal_multiWienerCoord (κ := κ) k
  have hc (k : κ) : ∀ᵐ ω ∂P, Continuous (fun u ↦ multiWienerCoord k u ω) :=
    Filter.Eventually.of_forall (continuous_multiWienerCoord k)
  refine ⟨hX.isStronglyPredictable_X.const_mul r,
    hX.ae_continuous_X.mono fun _ h ↦ continuous_const.mul h, ?_,
    hX.isStronglyPredictable_drift.const_mul r, ?_,
    fun k ↦ (hX.isStronglyPredictable_diff k).const_mul r, ?_, ?_⟩
  · intro T; obtain ⟨M, hM⟩ := hX.local_bound_X T
    exact ⟨|r| * M, fun t ht ω ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM t ht ω) (abs_nonneg r)⟩
  · intro T; obtain ⟨M, hM⟩ := hX.local_bound_drift T
    exact ⟨|r| * M, fun t ht ω ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM t ht ω) (abs_nonneg r)⟩
  · intro T; obtain ⟨M, hM⟩ := hX.local_bound_diff T
    exact ⟨|r| * M, fun k t ht ω ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM k t ht ω) (abs_nonneg r)⟩
  · intro t
    have hmul_ito (k : κ) : (hW k).itoIntegral (fun u ω ↦ r * b k u ω) t =ᵐ[P]
        fun ω ↦ r * (hW k).itoIntegral (b k) t ω :=
      ((hW k).itoIntegral_const_mul_indist (hc k) (hX.brownianIntegrable_diff k) r).ae_eq_eval t
    filter_upwards [hX.ae_eq t, ae_all_iff.mpr hmul_ito] with ω h1 h2
    have hsum_ito : multiItoIntegral (fun k u ω ↦ r * b k u ω) t ω =
        r * multiItoIntegral b t ω := by
      simp only [multiItoIntegral_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ h2 k
    rw [h1, integral_const_mul, hsum_ito]; ring

/-- Any deterministic $C^1$ function $\varphi : \mathbb{R} \to \mathbb{R}$ defines a bounded
multi-Brownian Itô process with drift $\varphi'$ and zero diffusion. -/
lemma isBoundedMultiItoProcess_deterministic (φ φ' : ℝ → ℝ)
    (hφ : ∀ x : ℝ, HasDerivAt φ (φ' x) x) (hφ'_cont : Continuous φ') :
    IsBoundedMultiItoProcess (κ := κ) (fun t _ ↦ φ (t : ℝ)) (fun _ ↦ φ 0)
      (fun t _ ↦ φ' (t : ℝ)) (fun _ _ _ ↦ 0) := by
  have hφ_cont : Continuous φ := continuous_iff_continuousAt.mpr fun x ↦ (hφ x).continuousAt
  refine ⟨StronglyAdapted.isStronglyPredictable_of_continuous
      (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ hφ_cont.comp NNReal.continuous_coe),
    .of_forall fun _ ↦ hφ_cont.comp NNReal.continuous_coe, ?_,
    StronglyAdapted.isStronglyPredictable_of_continuous
      (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ hφ'_cont.comp NNReal.continuous_coe), ?_,
    fun _ ↦ StronglyAdapted.isStronglyPredictable_of_continuous
      (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ continuous_const),
    fun _ ↦ ⟨0, fun _ _ _ _ ↦ by simp⟩, ?_⟩
  · intro T
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hφ_cont.continuousOn (s := Set.Icc 0 (T : ℝ)))
    exact ⟨M, fun t ht _ ↦ by
      simpa only [Real.norm_eq_abs] using
        hM (t : ℝ) ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩⟩
  · intro T
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hφ'_cont.continuousOn (s := Set.Icc 0 (T : ℝ)))
    exact ⟨M, fun t ht _ ↦ by
      simpa only [Real.norm_eq_abs] using
        hM (t : ℝ) ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩⟩
  · intro t
    have hzero (k : κ) : (isFilteredPreBrownianReal_multiWienerCoord (κ := κ) k).itoIntegral 0 t
        =ᵐ[multiWienerMeasure κ] 0 :=
      ((isFilteredPreBrownianReal_multiWienerCoord k).itoIntegral_zero_indist
        (.of_forall (continuous_multiWienerCoord k))).ae_eq_eval t
    filter_upwards [ae_all_iff.mpr hzero] with ω hω
    have hmi : multiItoIntegral (fun (_ : κ) _ _ ↦ (0 : ℝ)) t ω = 0 := by
      simp only [multiItoIntegral_apply]
      exact Finset.sum_eq_zero fun k _ ↦ hω k
    rw [hmi, add_zero]
    have hint_eq :
        ∫ s in Set.Ioc 0 t, φ' (s : ℝ) ∂nnvolume = ∫ r in (0 : ℝ)..(t : ℝ), φ' r := by
      rw [intervalIntegral.integral_of_le t.coe_nonneg]
      have hmap := map_coe_nnvolume
      have h1 : ∫ r in Set.Ioc (0 : ℝ) (t : ℝ), φ' r =
          ∫ r in Set.Ioc (0 : ℝ) (t : ℝ), φ' r
            ∂(nnvolume.map ((↑) : ℝ≥0 → ℝ)) := by
        rw [hmap, Measure.restrict_restrict measurableSet_Ioc,
          Set.inter_eq_left.mpr fun (r : ℝ) (hr : r ∈ Set.Ioc (0 : ℝ) (t : ℝ)) ↦ hr.1.le]
      rw [h1, setIntegral_map measurableSet_Ioc hφ'_cont.aestronglyMeasurable
        NNReal.continuous_coe.aemeasurable]
      congr 1
    rw [hint_eq, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hφ x)
      (hφ'_cont.intervalIntegrable 0 (t : ℝ))]
    ring


private lemma condExp_martingale_sub_eq_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ}
    (hM : Martingale M ℱ P) {u v : ℝ≥0} (huv : u ≤ v) :
    P[M v - M u | ℱ u] =ᵐ[P] 0 := by
  filter_upwards [MeasureTheory.condExp_sub (m := ℱ u) (hM.integrable v) (hM.integrable u),
    hM.condExp_ae_eq huv] with ω h1 h2
  rw [condExp_of_stronglyMeasurable (ℱ.le u) (hM.stronglyAdapted u) (hM.integrable u)] at h1
  dsimp only [Pi.sub_apply, Pi.zero_apply] at h1 h2 ⊢
  linarith

/-- Conditional expectation of the quadratic-variation-compensated product of increments of
two multi-Brownian Itô integrals vanishes almost surely. -/
theorem condExp_multiItoIntegral_mul_sub_covariation_eq_zero
    {b d : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hb_bi : ∀ k, BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (b k))
    (hd_bi : ∀ k, BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (d k))
    {u v : ℝ≥0} (huv : u ≤ v) :
    (multiWienerMeasure κ)[fun ω ↦
      (multiItoIntegral b v ω - multiItoIntegral b u ω) *
        (multiItoIntegral d v ω - multiItoIntegral d u ω) -
        ∑ k : κ, (itoCovariation (b k) (d k) v ω - itoCovariation (b k) (d k) u ω) |
      multiWienerFiltration κ u] =ᵐ[multiWienerMeasure κ] 0 := by
  classical
  let P := multiWienerMeasure κ
  let ℱ := multiWienerFiltration κ
  let hW (k : κ) := isFilteredPreBrownianReal_multiWienerCoord (κ := κ) k
  have hc (k : κ) : ∀ᵐ ω ∂P, Continuous fun s ↦ multiWienerCoord k s ω :=
    .of_forall (continuous_multiWienerCoord k)
  let term (p : κ × κ) (ω : MultiWienerSpace κ) : ℝ :=
    ((hW p.1).itoIntegral (b p.1) v ω - (hW p.1).itoIntegral (b p.1) u ω) *
    ((hW p.2).itoIntegral (d p.2) v ω - (hW p.2).itoIntegral (d p.2) u ω) -
    (if p.1 = p.2 then itoCovariation (b p.1) (d p.2) v ω -
      itoCovariation (b p.1) (d p.2) u ω else 0)
  have hcoord (k₁ k₂ : κ) : P[term (k₁, k₂) | ℱ u] =ᵐ[P] 0 := by
    let I₁ := (hW k₁).itoIntegral (b k₁); let I₂ := (hW k₂).itoIntegral (d k₂)
    have hM₁ := (hW k₁).martingale_itoIntegral (hc k₁) (hb_bi k₁)
    have hM₂ := (hW k₂).martingale_itoIntegral (hc k₂) (hd_bi k₂)
    have hI₁_lp (s : ℝ≥0) := (hW k₁).memLp_itoIntegral (hc k₁) (hb_bi k₁) s
    have hI₂_lp (s : ℝ≥0) := (hW k₂).memLp_itoIntegral (hc k₂) (hd_bi k₂) s
    have hcross1 : P[I₁ u * (I₂ v - I₂ u) | ℱ u] =ᵐ[P] 0 := by
      filter_upwards [condExp_mul_of_stronglyMeasurable_left (m := ℱ u)
        (hM₁.stronglyAdapted u) ((hI₁_lp u).integrable_mul ((hI₂_lp v).sub (hI₂_lp u)))
        ((hM₂.integrable v).sub (hM₂.integrable u)),
        condExp_martingale_sub_eq_zero hM₂ huv] with ω h1 h2
      rw [h1, Pi.mul_apply, h2, Pi.zero_apply, mul_zero]
    have hcross2 : P[I₂ u * (I₁ v - I₁ u) | ℱ u] =ᵐ[P] 0 := by
      filter_upwards [condExp_mul_of_stronglyMeasurable_left (m := ℱ u)
        (hM₂.stronglyAdapted u) ((hI₂_lp u).integrable_mul ((hI₁_lp v).sub (hI₁_lp u)))
        ((hM₁.integrable v).sub (hM₁.integrable u)),
        condExp_martingale_sub_eq_zero hM₁ huv] with ω h1 h2
      rw [h1, Pi.mul_apply, h2, Pi.zero_apply, mul_zero]
    have hcomb {Z : ℝ≥0 → MultiWienerSpace κ → ℝ} (hZ : Martingale Z ℱ P) :
        P[(Z v - Z u) - I₁ u * (I₂ v - I₂ u) -
          I₂ u * (I₁ v - I₁ u) | ℱ u] =ᵐ[P] 0 := by
      have hiZ := (hZ.integrable v).sub (hZ.integrable u)
      have hi1 := (hI₁_lp u).integrable_mul ((hI₂_lp v).sub (hI₂_lp u))
      have hi2 := (hI₂_lp u).integrable_mul ((hI₁_lp v).sub (hI₁_lp u))
      filter_upwards [MeasureTheory.condExp_sub (m := ℱ u) (hiZ.sub hi1) hi2,
        MeasureTheory.condExp_sub (m := ℱ u) hiZ hi1,
        condExp_martingale_sub_eq_zero hZ huv, hcross1, hcross2]
        with ω hs1 hs2 hz hc1 hc2
      dsimp only [Pi.sub_apply, Pi.zero_apply] at hs1 hs2 hz hc1 hc2 ⊢; linarith
    by_cases hkk : k₁ = k₂
    · subst hkk
      have hmart := (hW k₁).martingale_itoIntegral_mul_sub_itoCovariation (hc k₁)
        (hb_bi k₁) (hd_bi k₁)
      have halg : term (k₁, k₁) =
          ((fun ω ↦ I₁ v ω * I₂ v ω - itoCovariation (b k₁) (d k₁) v ω) -
           (fun ω ↦ I₁ u ω * I₂ u ω - itoCovariation (b k₁) (d k₁) u ω)) -
          I₁ u * (I₂ v - I₂ u) - I₂ u * (I₁ v - I₁ u) := by
        ext ω; simp only [term, ↓reduceIte, Pi.sub_apply, Pi.mul_apply, I₁, I₂]; ring
      rw [halg]; exact hcomb hmart
    · have hmart := martingale_itoIntegral_mul_of_ne hkk (hb_bi k₁) (hd_bi k₂)
      have halg : term (k₁, k₂) =
          ((fun ω ↦ I₁ v ω * I₂ v ω) - (fun ω ↦ I₁ u ω * I₂ u ω)) -
          I₁ u * (I₂ v - I₂ u) - I₂ u * (I₁ v - I₁ u) := by
        ext ω
        simp only [term, hkk, ↓reduceIte, sub_zero, Pi.sub_apply, Pi.mul_apply, I₁, I₂]
        ring
      rw [halg]; exact hcomb hmart
  have hterm_int (p : κ × κ) : Integrable (term p) P := by
    rcases p with ⟨k₁, k₂⟩
    have h1 : Integrable (fun ω ↦
        ((hW k₁).itoIntegral (b k₁) v ω - (hW k₁).itoIntegral (b k₁) u ω) *
        ((hW k₂).itoIntegral (d k₂) v ω - (hW k₂).itoIntegral (d k₂) u ω)) P :=
      (((hW k₁).memLp_itoIntegral (hc k₁) (hb_bi k₁) v).sub
        ((hW k₁).memLp_itoIntegral (hc k₁) (hb_bi k₁) u)).integrable_mul
      (((hW k₂).memLp_itoIntegral (hc k₂) (hd_bi k₂) v).sub
        ((hW k₂).memLp_itoIntegral (hc k₂) (hd_bi k₂) u))
    by_cases heq : k₁ = k₂
    · subst heq
      have hcov_int (s : ℝ≥0) : Integrable (itoCovariation (b k₁) (d k₁) s) P := by
        have hm := ((hW k₁).martingale_itoIntegral_mul_sub_itoCovariation (hc k₁)
          (hb_bi k₁) (hd_bi k₁)).integrable s
        have hprod := ((hW k₁).memLp_itoIntegral (hc k₁) (hb_bi k₁) s).integrable_mul
          ((hW k₁).memLp_itoIntegral (hc k₁) (hd_bi k₁) s)
        exact (hprod.sub hm).congr (.of_forall fun ω ↦ by simp [sub_sub_cancel])
      exact (h1.sub ((hcov_int v).sub (hcov_int u))).congr
        (.of_forall fun ω ↦ by simp [term])
    · exact h1.congr (.of_forall fun ω ↦ by simp [term, heq])
  have hsum : (fun ω ↦ (multiItoIntegral b v ω - multiItoIntegral b u ω) *
      (multiItoIntegral d v ω - multiItoIntegral d u ω) -
      ∑ k : κ, (itoCovariation (b k) (d k) v ω - itoCovariation (b k) (d k) u ω)) =
      ∑ p : κ × κ, term p := by
    ext ω; dsimp only [term]
    simp only [multiItoIntegral_apply, Finset.sum_apply, Fintype.sum_prod_type,
      Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.sum_mul]
    simp only [Finset.mul_sum]
  rw [hsum]
  filter_upwards [condExp_finsetSum (m := ℱ u) (s := Finset.univ) fun p _ ↦ hterm_int p,
    ae_all_iff.mpr fun p : κ × κ ↦ hcoord p.1 p.2] with ω h1 h2
  rw [h1, Finset.sum_apply]
  exact Finset.sum_eq_zero fun p _ ↦ h2 p
end CrossOrthogonalityAndProductRule

end ProbabilityTheory
