module

public import PaperLib.Probability.Martingale.Superhedging.Operators
public import Mathlib.Data.ENat.Lattice

/-!
# Trajectorial Maximal Inequality, Upcrossing Bound, and Portfolio Convergence

This module establishes the discrete-time non-probabilistic maximal tail bound, trajectorial
upcrossing inequality, and `Ī`-almost-everywhere convergence theorem for nonnegative and
uniformly bounded-below portfolio value processes `(Π_{0, n}^{V, H})_{n ≥ 0}`.

## Main declarations

* `PaperLib.ProbabilityTheory.Superhedging.overlineI0_indicator_exists_ge_le`,
  `PaperLib.ProbabilityTheory.Superhedging.overlineI0_indicator_iSup_ge_le`,
  `PaperLib.ProbabilityTheory.Superhedging.isNullSet_iSup_portfolioVal_eq_top`,
  `PaperLib.ProbabilityTheory.Superhedging.isNullSet_not_bddAbove_portfolioVal`: trajectorial
  maximal tail inequality `Ī(1_{sup_n X_n ≥ M}) ≤ V / M` and nullity of unbounded portfolio
  trajectories.
* `PaperLib.ProbabilityTheory.Superhedging.upActive`,
  `PaperLib.ProbabilityTheory.Superhedging.upcrossingCount`,
  `PaperLib.ProbabilityTheory.Superhedging.upCrossingTimes`,
  `PaperLib.ProbabilityTheory.Superhedging.upExitTime`,
  `PaperLib.ProbabilityTheory.Superhedging.upEntryTime`,
  `PaperLib.ProbabilityTheory.Superhedging.totalUpcrossings`,
  `PaperLib.ProbabilityTheory.Superhedging.upcrossingPortfolio`: buy-low/sell-high investment
  indicator, completed upcrossing counter, inductive entry/exit stopping times, asymptotic
  upcrossing count, and upcrossing portfolio strategy.
* `PaperLib.ProbabilityTheory.Superhedging.upcrossing_portfolioVal_bound_of_nonneg`,
  `PaperLib.ProbabilityTheory.Superhedging.upcrossing_portfolioVal_bound`,
  `PaperLib.ProbabilityTheory.Superhedging.overlineI0_totalUpcrossings_le`,
  `PaperLib.ProbabilityTheory.Superhedging.isNullSet_totalUpcrossings_eq_top`: pathwise and
  outer-integral upcrossing inequalities `(b - a) U_n ≤ Π_{0, n}^{V, H̃}` and
  `(b - a) Ī(U_∞) ≤ min(V, a)`, and nullity of `{U_∞ = ⊤}`.
* `PaperLib.ProbabilityTheory.Superhedging.nonneg_portfolio_ae_converges`,
  `PaperLib.ProbabilityTheory.Superhedging.bounded_below_portfolio_ae_converges`: `Ī`-a.e. pointwise
  convergence in `ℝ` of nonnegative and uniformly bounded-below non-anticipative portfolio wealth
  processes.

## References

* C. Bender, S. E. Ferrando, K. Gajewski, A. L. Gonzalez, *Superhedging Supermartingales*,
  arXiv:2312.14445 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped NNReal ENNReal BigOperators Topology
open Filter Set

namespace PaperLib.ProbabilityTheory.Superhedging

/-! ### Helper: single-portfolio outer-integral bound -/

private lemma overlineI0_le_of_single_portfolio {𝒮 : TrajectorySpace} {f : (ℕ → ℝ) → EReal}
    {V : ℝ} {H : ℕ → (ℕ → ℝ) → ℝ}
    (hnp : IsNonnegCondPortfolio 𝒮 (fun _ ↦ 𝒮.s0) 0 V H)
    (hcov : ∀ S ∈ 𝒮, f S ≤ liminfPortfolio V H 0 S) :
    overlineI0 𝒮 f ≤ (V : EReal) := by
  let Vseq : ℕ → ℝ := fun m ↦ if m = 0 then V else 0
  let Hseq : ℕ → ℕ → (ℕ → ℝ) → ℝ := fun m ↦ if m = 0 then H else fun _ _ ↦ 0
  have hnp_seq : ∀ m, IsNonnegCondPortfolio 𝒮 (fun _ ↦ 𝒮.s0) 0 (Vseq m) (Hseq m) := fun m ↦ by
    dsimp only [Vseq, Hseq]
    split_ifs
    · exact hnp
    · exact isNonnegCondPortfolio_const le_rfl
  have hcov_seq : ∀ T ∈ condSpace 𝒮 (fun _ ↦ 𝒮.s0) 0,
      f T ≤ nonnegSeries (fun m ↦ liminfPortfolio (Vseq m) (Hseq m) 0 T) := by
    intro T hT
    have hT_mem : T ∈ 𝒮 := by simpa using hT
    have h0 : liminfPortfolio (Vseq 0) (Hseq 0) 0 T = liminfPortfolio V H 0 T := rfl
    exact (hcov T hT_mem).trans
      (h0 ▸ le_nonnegSeries (fun m ↦ liminfPortfolio (Vseq m) (Hseq m) 0 T) 0)
  rw [overlineI0_def]
  refine (overlineI_le_of_cover hnp_seq hcov_seq).trans_eq ?_
  have hv_eq : (fun m ↦ (Vseq m : EReal)) = fun m ↦ if m = 0 then (V : EReal) else 0 := by
    ext m
    dsimp only [Vseq]
    split_ifs <;> simp
  rw [hv_eq, nonnegSeries_single 0 (EReal.coe_nonneg.mpr hnp.2.1)]

/-! ### Part (a): Maximal tail bound and nullity of unbounded trajectories -/

private noncomputable def hitTimeGe (V : ℝ) (H : ℕ → (ℕ → ℝ) → ℝ) (M : ℝ) (S : ℕ → ℝ) : ℕ∞ :=
  sInf {k : ℕ∞ | ∃ n : ℕ, k = (n : ℕ∞) ∧ M ≤ portfolioVal V H 0 n S}

private lemma isStoppingTime_hitTimeGe {𝒮 : TrajectorySpace} (V : ℝ) {H : ℕ → (ℕ → ℝ) → ℝ}
    (hH : IsNonAnticipativeSeq 𝒮 H) (M : ℝ) :
    IsStoppingTime 𝒮 (hitTimeGe V H M) := by
  rw [isStoppingTime_def]
  intro S hS S' hS' hagree
  induction hval : hitTimeGe V H M S with
  | top =>
    have heq : S = S' := by
      ext k
      exact hagree k (hval ▸ le_top)
    rw [← hval, heq]
  | coe n =>
    have hlt_succ : hitTimeGe V H M S < ((n + 1 : ℕ) : ℕ∞) := by
      rw [hval, ENat.natCast_lt_natCast]
      exact Nat.lt_succ_self n
    dsimp only [hitTimeGe] at hlt_succ
    rw [sInf_lt_iff] at hlt_succ
    rcases hlt_succ with ⟨_, ⟨m, rfl, hge_m⟩, hm_lt⟩
    have hm_le : m ≤ n := Nat.lt_succ_iff.mp (ENat.natCast_lt_natCast.mp hm_lt)
    have hn_le_m : n ≤ m := by
      have hle : hitTimeGe V H M S ≤ (m : ℕ∞) := sInf_le ⟨m, rfl, hge_m⟩
      rwa [hval, ENat.natCast_le_natCast] at hle
    have hge_n : M ≤ portfolioVal V H 0 n S := le_antisymm hm_le hn_le_m ▸ hge_m
    have hS'_mem : S' ∈ condSpace 𝒮 S n :=
      ⟨hS', fun k hk ↦ (hagree k (hval ▸ ENat.natCast_le_natCast.mpr hk)).symm⟩
    have hge_S' : M ≤ portfolioVal V H 0 n S' := by
      rwa [hasMaturity_portfolioVal V hH n S hS S' hS'_mem]
    refine le_antisymm ?_ (sInf_le ⟨n, rfl, hge_S'⟩)
    refine le_sInf ?_
    rintro _ ⟨r, rfl, hge_r⟩
    by_contra hlt_r
    have hr_lt_n : r < n := ENat.natCast_lt_natCast.mp (lt_of_not_ge hlt_r)
    have hS'_r : S' ∈ condSpace 𝒮 S r := condSpace_mono hr_lt_n.le hS'_mem
    have hge_Sr : M ≤ portfolioVal V H 0 r S := by
      rwa [← hasMaturity_portfolioVal V hH r S hS S' hS'_r]
    have hle_r : hitTimeGe V H M S ≤ (r : ℕ∞) := sInf_le ⟨r, rfl, hge_Sr⟩
    rw [hval, ENat.natCast_le_natCast] at hle_r
    exact not_lt_of_ge hle_r hr_lt_n

/-- Maximal tail bound for finite hitting: if `0 ≤ V`, `H` is non-anticipative, and
`0 ≤ portfolioVal V H 0 n S` for all `n` and `S ∈ 𝒮`, then for every `M > 0`,
`Ī(1_{{S ∈ 𝒮 | ∃ n, M ≤ Π_{0, n}^{V, H}(S)}}) ≤ V / M`. -/
theorem overlineI0_indicator_exists_ge_le {𝒮 : TrajectorySpace} {V : ℝ} (hV : 0 ≤ V)
    {H : ℕ → (ℕ → ℝ) → ℝ} (hH : IsNonAnticipativeSeq 𝒮 H)
    (hnonneg : ∀ n, ∀ S ∈ 𝒮, 0 ≤ portfolioVal V H 0 n S) {M : ℝ} (hM : 0 < M) :
    overlineI0 𝒮 (indicatorEReal {S ∈ 𝒮 | ∃ n, M ≤ portfolioVal V H 0 n S}) ≤
      ((V / M : ℝ) : EReal) := by
  let τ := hitTimeGe V H M
  let H_st : ℕ → (ℕ → ℝ) → ℝ := stPortfolio τ H (fun _ _ ↦ 0)
  have hH_st : IsNonAnticipativeSeq 𝒮 H_st :=
    isNonAnticipativeSeq_stPortfolio (isStoppingTime_hitTimeGe V hH M) hH
      (fun i ↦ hasMaturity_const 𝒮 i 0)
  have hval_st : ∀ S ∈ 𝒮,
      (∀ n, 0 ≤ portfolioVal V H_st 0 n S) ∧
        ((∃ m, M ≤ portfolioVal V H 0 m S) → ∃ r, ∀ n ≥ r, M ≤ portfolioVal V H_st 0 n S) := by
    intro S hS
    have hbefore : ∀ n : ℕ, (n : ℕ∞) ≤ τ S →
        portfolioVal V H_st 0 n S = portfolioVal V H 0 n S := by
      intro n hn
      rw [portfolioVal_def, portfolioVal_def]; congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_lt : (i : ℕ∞) < τ S :=
        lt_of_lt_of_le (ENat.natCast_lt_natCast.mpr (Finset.mem_Ico.mp hi).2) hn
      dsimp only [H_st]; rw [stPortfolio_of_lt hi_lt]
    have hafter : ∀ r : ℕ, τ S = (r : ℕ∞) → M ≤ portfolioVal V H 0 r S ∧
        ∀ n ≥ r, portfolioVal V H_st 0 n S = portfolioVal V H 0 r S := by
      intro r hr
      have hlt_succ : hitTimeGe V H M S < ((r + 1 : ℕ) : ℕ∞) := by
        change τ S < ((r + 1 : ℕ) : ℕ∞)
        rw [hr, ENat.natCast_lt_natCast]; exact Nat.lt_succ_self r
      dsimp only [hitTimeGe] at hlt_succ; rw [sInf_lt_iff] at hlt_succ
      rcases hlt_succ with ⟨_, ⟨m, rfl, hge_m⟩, hm_lt⟩
      have hm_le : m ≤ r := Nat.lt_succ_iff.mp (ENat.natCast_lt_natCast.mp hm_lt)
      have hr_le_m : r ≤ m := ENat.natCast_le_natCast.mp (hr ▸ sInf_le ⟨m, rfl, hge_m⟩)
      refine ⟨le_antisymm hm_le hr_le_m ▸ hge_m, fun n hn ↦ ?_⟩
      rw [portfolioVal_split V H_st (Nat.zero_le r) hn S, hbefore r (hr ▸ le_rfl), portfolioVal_def]
      have htail : ∑ i ∈ Finset.Ico r n, H_st i S * delta S i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have hi_ge : τ S ≤ (i : ℕ∞) := hr ▸ ENat.natCast_le_natCast.mpr (Finset.mem_Ico.mp hi).1
          dsimp only [H_st]; rw [stPortfolio_of_le hi_ge, zero_mul]
      rw [htail, add_zero]
    refine ⟨fun n ↦ ?_, fun ⟨m, hm⟩ ↦ ?_⟩
    · by_cases hn : (n : ℕ∞) ≤ τ S
      · rw [hbefore n hn]; exact hnonneg n S hS
      · have hlt : τ S < (n : ℕ∞) := lt_of_not_ge hn
        induction hτ : τ S with
        | top => rw [hτ] at hlt; exact absurd hlt (not_lt_of_ge le_top)
        | coe r =>
          rcases hafter r hτ with ⟨hge_r, heq_r⟩
          rw [heq_r n (ENat.natCast_lt_natCast.mp (hτ ▸ hlt)).le]
          exact hM.le.trans hge_r
    · have hτ_le : τ S ≤ (m : ℕ∞) := sInf_le ⟨m, rfl, hm⟩
      induction hτ : τ S with
      | top => exact absurd (hτ ▸ hτ_le) (not_le_of_gt (ENat.natCast_lt_top m))
      | coe r =>
        rcases hafter r hτ with ⟨hge_r, heq_r⟩
        exact ⟨r, fun n hn ↦ heq_r n hn ▸ hge_r⟩
  let H_sc : ℕ → (ℕ → ℝ) → ℝ := fun i U ↦ M⁻¹ * H_st i U
  have hnp_st : IsNonnegCondPortfolio 𝒮 (fun _ ↦ 𝒮.s0) 0 V H_st :=
    ⟨hH_st.isCondPortfolio _ 0, hV, fun n _ T hT ↦ (hval_st T (by simpa using hT)).1 n⟩
  have hnp_sc : IsNonnegCondPortfolio 𝒮 (fun _ ↦ 𝒮.s0) 0 (M⁻¹ * V) H_sc :=
    hnp_st.smul (inv_nonneg.mpr hM.le)
  have hcov : ∀ S ∈ 𝒮,
      indicatorEReal {T ∈ 𝒮 | ∃ n, M ≤ portfolioVal V H 0 n T} S ≤
        liminfPortfolio (M⁻¹ * V) H_sc 0 S := by
    intro S hS
    by_cases hmem : S ∈ {T ∈ 𝒮 | ∃ n, M ≤ portfolioVal V H 0 n T}
    · rw [indicatorEReal_of_mem hmem, liminfPortfolio_def]
      rcases (hval_st S hS).2 hmem.2 with ⟨r, hr⟩
      refine le_liminf_of_le (by isBoundedDefault) ?_
      filter_upwards [eventually_ge_atTop r] with n hn
      rw [portfolioVal_smul]
      change ((1 : ℝ) : EReal) ≤ ((M⁻¹ * portfolioVal V H_st 0 n S : ℝ) : EReal)
      rw [EReal.coe_le_coe_iff]
      have hmul := mul_le_mul_of_nonneg_left (hr n hn) (inv_nonneg.mpr hM.le)
      rwa [inv_mul_cancel₀ hM.ne'] at hmul
    · rw [indicatorEReal_of_notMem hmem]
      exact liminfPortfolio_nonneg hnp_sc (by simpa using hS)
  have hbound := overlineI0_le_of_single_portfolio hnp_sc hcov
  rwa [div_eq_inv_mul]

/-- Trajectorial maximal tail bound: for `0 ≤ V`, non-anticipative `H` with
`0 ≤ portfolioVal V H 0 n S` on `𝒮`, and `M > 0`,
`Ī(1_{{S ∈ 𝒮 | M ≤ ⨆_n Π_{0, n}^{V, H}(S)}}) ≤ V / M`. -/
theorem overlineI0_indicator_iSup_ge_le {𝒮 : TrajectorySpace} {V : ℝ} (hV : 0 ≤ V)
    {H : ℕ → (ℕ → ℝ) → ℝ} (hH : IsNonAnticipativeSeq 𝒮 H)
    (hnonneg : ∀ n, ∀ S ∈ 𝒮, 0 ≤ portfolioVal V H 0 n S) {M : ℝ} (hM : 0 < M) :
    overlineI0 𝒮
      (indicatorEReal {S ∈ 𝒮 | (M : EReal) ≤ ⨆ n : ℕ, (portfolioVal V H 0 n S : EReal)}) ≤
      ((V / M : ℝ) : EReal) := by
  have hsub_of_lt : ∀ {c : ℝ}, 0 < c → c < M →
      overlineI0 𝒮
        (indicatorEReal {S ∈ 𝒮 | (M : EReal) ≤ ⨆ n : ℕ, (portfolioVal V H 0 n S : EReal)}) ≤
        ((V / c : ℝ) : EReal) := by
    intro c hc0 hcM
    refine (overlineI_mono (fun S _ ↦ indicatorEReal_mono ?_ S) _).trans
      (overlineI0_indicator_exists_ge_le hV hH hnonneg hc0)
    rintro T ⟨hT, hsup⟩
    have hlt_sup : (c : EReal) < ⨆ n : ℕ, (portfolioVal V H 0 n T : EReal) :=
      (EReal.coe_lt_coe_iff.mpr hcM).trans_le hsup
    rw [lt_iSup_iff] at hlt_sup
    rcases hlt_sup with ⟨n, hn⟩
    exact ⟨hT, n, (EReal.coe_lt_coe_iff.mp hn).le⟩
  rcases hV.eq_or_lt with rfl | hV_pos
  · simpa using hsub_of_lt (half_pos hM) (half_lt_self hM)
  · refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
    induction b with
    | bot => exact absurd hb not_lt_bot
    | top => exact le_top
    | coe R =>
      have hR : V / M < R := EReal.coe_lt_coe_iff.mp hb
      let mid : ℝ := (V / M + R) / 2
      have hVM_pos : 0 < V / M := div_pos hV_pos hM
      have hmid_gt : V / M < mid := by dsimp only [mid]; linarith
      have hmid_lt : mid < R := by dsimp only [mid]; linarith
      have hmid_pos : 0 < mid := hVM_pos.trans hmid_gt
      let c : ℝ := V / mid
      have hc_pos : 0 < c := div_pos hV_pos hmid_pos
      have hc_lt_M : c < M := by
        dsimp only [c]
        rw [div_lt_iff₀ hmid_pos]
        have h1 : V < mid * M := (div_lt_iff₀ hM).mp hmid_gt
        linarith
      have hVc : V / c = mid := by
        dsimp only [c]
        rw [div_div_cancel₀ hV_pos.ne']
      exact (hsub_of_lt hc_pos hc_lt_M).trans
        (EReal.coe_le_coe_iff.mpr (hVc ▸ hmid_lt.le))

private lemma isNullSet_of_overlineI0_le_div {𝒮 : TrajectorySpace} {E : Set (ℕ → ℝ)} {A B : ℝ}
    (hB : 0 < B)
    (hle_k : ∀ k : ℕ,
      overlineI0 𝒮 (indicatorEReal E) ≤ ((A / (B * ((k : ℝ) + 1)) : ℝ) : EReal)) :
    IsNullSet 𝒮 E := by
  rw [isNullSet_def, norm0_def, condNorm_indicatorEReal, ← overlineI0_def]
  refine le_antisymm ?_ (overlineI_nonneg 𝒮 0 _ _)
  induction hval : overlineI0 𝒮 (indicatorEReal E) with
  | bot => exact bot_le
  | top => exact absurd (hval ▸ hle_k 0) (not_le_of_gt (EReal.coe_lt_top _))
  | coe r =>
    rw [EReal.coe_nonpos]
    by_contra hr_pos
    have hr : 0 < r := lt_of_not_ge hr_pos
    obtain ⟨k, hk⟩ := exists_nat_gt (A / (B * r))
    have hdiv : A / (B * ((k : ℝ) + 1)) < r := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 : A < (k : ℝ) * (B * r) := (div_lt_iff₀ (mul_pos hB hr)).mp hk
      nlinarith
    have hk_le := hval ▸ hle_k k
    exact not_lt_of_ge (EReal.coe_le_coe_iff.mp hk_le) hdiv

/-- The set of trajectories on which a nonnegative portfolio wealth process has infinite supremum is
an `Ī`-null set. -/
theorem isNullSet_iSup_portfolioVal_eq_top {𝒮 : TrajectorySpace} {V : ℝ} (hV : 0 ≤ V)
    {H : ℕ → (ℕ → ℝ) → ℝ} (hH : IsNonAnticipativeSeq 𝒮 H)
    (hnonneg : ∀ n, ∀ S ∈ 𝒮, 0 ≤ portfolioVal V H 0 n S) :
    IsNullSet 𝒮 {S ∈ 𝒮 | (⨆ n : ℕ, (portfolioVal V H 0 n S : EReal)) = ⊤} := by
  refine isNullSet_of_overlineI0_le_div (A := V) zero_lt_one fun k ↦ ?_
  rw [one_mul]
  refine (overlineI_mono (fun S _ ↦ indicatorEReal_mono ?_ S) _).trans
    (overlineI0_indicator_iSup_ge_le hV hH hnonneg (by positivity))
  exact fun T ⟨hT, htop⟩ ↦ ⟨hT, htop ▸ le_top⟩

/-- The set of trajectories on which a nonnegative portfolio wealth process is not bounded above
is an `Ī`-null set. -/
lemma isNullSet_not_bddAbove_portfolioVal {𝒮 : TrajectorySpace} {V : ℝ} (hV : 0 ≤ V)
    {H : ℕ → (ℕ → ℝ) → ℝ} (hH : IsNonAnticipativeSeq 𝒮 H)
    (hnonneg : ∀ n, ∀ S ∈ 𝒮, 0 ≤ portfolioVal V H 0 n S) :
    IsNullSet 𝒮 {S ∈ 𝒮 | ¬ BddAbove (Set.range (fun n ↦ portfolioVal V H 0 n S))} := by
  refine isNullSet_subset ?_ (isNullSet_iSup_portfolioVal_eq_top hV hH hnonneg)
  rintro S ⟨⟨hS, hnbdd⟩, _⟩
  refine ⟨hS, eq_top_iff.mpr ?_⟩
  refine le_of_forall_lt fun b hb ↦ ?_
  induction b with
  | bot =>
    exact lt_of_lt_of_le (EReal.bot_lt_coe (portfolioVal V H 0 0 S))
      (le_iSup (fun n : ℕ ↦ (portfolioVal V H 0 n S : EReal)) 0)
  | top => exact absurd hb (lt_irrefl ⊤)
  | coe B =>
    have hex : ∃ n : ℕ, B < portfolioVal V H 0 n S := by
      by_contra hle
      push Not at hle
      exact hnbdd ⟨B, by rintro _ ⟨n, rfl⟩; exact hle n⟩
    rcases hex with ⟨n, hn⟩
    exact (EReal.coe_lt_coe_iff.mpr hn).trans_le
      (le_iSup (fun m : ℕ ↦ (portfolioVal V H 0 m S : EReal)) n)

/-! ### Part (b): Upcrossing stopping times, state machine, and upcrossing inequality -/

/-- Buy-low/sell-high investment state at step `i` for a sequence `x` across `[a, b]`: enters
(`true`) when `x ≤ a` and exits (`false`) when `b ≤ x`. -/
noncomputable def upActive (a b : ℝ) (x : ℕ → ℝ) : ℕ → Bool
  | 0 => decide (x 0 ≤ a)
  | i + 1 => if upActive a b x i then decide (x (i + 1) < b) else decide (x (i + 1) ≤ a)

/-- Number `U_n(a, b; x)` of completed upcrossings of `[a, b]` by `x` up to step `n`. -/
noncomputable def upcrossingCount (a b : ℝ) (x : ℕ → ℝ) : ℕ → ℕ
  | 0 => 0
  | i + 1 =>
    if upActive a b x i && decide (b ≤ x (i + 1)) then
      upcrossingCount a b x i + 1
    else
      upcrossingCount a b x i

/-- Inductive pair `(σ_r, τ_{r + 1})` of upcrossing exit and entry times across `[a, b]`, with
`σ_0 = 0`, `τ_1 = inf {n ≥ 0 | x_n ≤ a}`, `σ_{r + 1} = inf {n > τ_{r + 1} | b ≤ x_n}`, and
`τ_{r + 2} = inf {n > σ_{r + 1} | x_n ≤ a}`. -/
noncomputable def upCrossingTimes (a b : ℝ) (x : ℕ → ℝ) : ℕ → ℕ∞ × ℕ∞
  | 0 => (0, sInf {k : ℕ∞ | ∃ n : ℕ, k = (n : ℕ∞) ∧ x n ≤ a})
  | r + 1 =>
    let τ_prev := (upCrossingTimes a b x r).2
    let σ_curr := sInf {k : ℕ∞ | ∃ n : ℕ, k = (n : ℕ∞) ∧ τ_prev < (n : ℕ∞) ∧ b ≤ x n}
    let τ_next := sInf {k : ℕ∞ | ∃ n : ℕ, k = (n : ℕ∞) ∧ σ_curr < (n : ℕ∞) ∧ x n ≤ a}
    (σ_curr, τ_next)

lemma upCrossingTimes_zero (a b : ℝ) (x : ℕ → ℝ) :
    upCrossingTimes a b x 0 =
      (0, sInf {k : ℕ∞ | ∃ n : ℕ, k = (n : ℕ∞) ∧ x n ≤ a}) := by rfl

lemma upCrossingTimes_succ (a b : ℝ) (x : ℕ → ℝ) (r : ℕ) :
    upCrossingTimes a b x (r + 1) =
      let τ_prev := (upCrossingTimes a b x r).2
      let σ_curr := sInf {k : ℕ∞ | ∃ n : ℕ, k = (n : ℕ∞) ∧ τ_prev < (n : ℕ∞) ∧ b ≤ x n}
      let τ_next := sInf {k : ℕ∞ | ∃ n : ℕ, k = (n : ℕ∞) ∧ σ_curr < (n : ℕ∞) ∧ x n ≤ a}
      (σ_curr, τ_next) := by rfl

/-- Upcrossing completion time `σ_r` (`r ≥ 0`, with `σ_0 = 0`) across `[a, b]`. -/
noncomputable def upExitTime (a b : ℝ) (x : ℕ → ℝ) (r : ℕ) : ℕ∞ :=
  (upCrossingTimes a b x r).1

lemma upExitTime_def (a b : ℝ) (x : ℕ → ℝ) (r : ℕ) :
    upExitTime a b x r = (upCrossingTimes a b x r).1 := by rfl

/-- Upcrossing entry time `τ_{r + 1}` (`r ≥ 0`) across `[a, b]`. -/
noncomputable def upEntryTime (a b : ℝ) (x : ℕ → ℝ) (r : ℕ) : ℕ∞ :=
  (upCrossingTimes a b x r).2

lemma upEntryTime_def (a b : ℝ) (x : ℕ → ℝ) (r : ℕ) :
    upEntryTime a b x r = (upCrossingTimes a b x r).2 := by rfl

/-- Total asymptotic upcrossings `U_∞(a, b; x) = ⨆_n U_n(a, b; x)` in `EReal`. -/
noncomputable def totalUpcrossings (a b : ℝ) (x : ℕ → ℝ) : EReal :=
  ⨆ n : ℕ, ((upcrossingCount a b x n : ℝ) : EReal)

lemma totalUpcrossings_def (a b : ℝ) (x : ℕ → ℝ) :
    totalUpcrossings a b x = ⨆ n : ℕ, ((upcrossingCount a b x n : ℝ) : EReal) := by rfl

@[simp, grind =]
lemma upActive_zero (a b : ℝ) (x : ℕ → ℝ) : upActive a b x 0 = decide (x 0 ≤ a) := by rfl

lemma upActive_succ (a b : ℝ) (x : ℕ → ℝ) (i : ℕ) :
    upActive a b x (i + 1) =
      if upActive a b x i then decide (x (i + 1) < b) else decide (x (i + 1) ≤ a) := by rfl

@[simp, grind =]
lemma upcrossingCount_zero (a b : ℝ) (x : ℕ → ℝ) : upcrossingCount a b x 0 = 0 := by rfl

lemma upcrossingCount_succ (a b : ℝ) (x : ℕ → ℝ) (i : ℕ) :
    upcrossingCount a b x (i + 1) =
      if upActive a b x i && decide (b ≤ x (i + 1)) then upcrossingCount a b x i + 1
      else upcrossingCount a b x i := by rfl

@[simp, grind =]
lemma upExitTime_zero (a b : ℝ) (x : ℕ → ℝ) : upExitTime a b x 0 = 0 := by rfl

lemma monotone_upcrossingCount (a b : ℝ) (x : ℕ → ℝ) : Monotone (upcrossingCount a b x) := by
  refine monotone_nat_of_le_succ fun i ↦ ?_
  dsimp only [upcrossingCount]; split_ifs; exacts [Nat.le_succ _, le_rfl]

lemma upExitTime_le_upEntryTime (a b : ℝ) (x : ℕ → ℝ) (r : ℕ) :
    upExitTime a b x r ≤ upEntryTime a b x r := by
  rcases r with _ | r
  · exact bot_le
  · rw [upEntryTime_def]; dsimp only [upCrossingTimes]
    refine le_sInf ?_; rintro _ ⟨n, rfl, hlt, _⟩; exact hlt.le

lemma upEntryTime_le_upExitTime_succ (a b : ℝ) (x : ℕ → ℝ) (r : ℕ) :
    upEntryTime a b x r ≤ upExitTime a b x (r + 1) := by
  rw [upExitTime_def]; dsimp only [upCrossingTimes]
  refine le_sInf ?_; rintro _ ⟨n, rfl, hlt, _⟩; exact hlt.le

lemma monotone_upExitTime (a b : ℝ) (x : ℕ → ℝ) : Monotone (upExitTime a b x) :=
  monotone_nat_of_le_succ fun r ↦
    (upExitTime_le_upEntryTime a b x r).trans (upEntryTime_le_upExitTime_succ a b x r)

private lemma natCast_lt_sInf_of_forall_gt {P : ℕ → Prop} (n : ℕ) (h : ∀ m, P m → n < m) :
    (n : ℕ∞) < sInf {k : ℕ∞ | ∃ m : ℕ, k = (m : ℕ∞) ∧ P m} := by
  refine lt_of_lt_of_le (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self n)) (le_sInf ?_)
  rintro _ ⟨m, rfl, hm⟩
  exact ENat.natCast_le_natCast.mpr (Nat.succ_le_of_lt (h m hm))

private lemma succ_le_of_natCast_lt {i : ℕ} {t : ℕ∞} (h : (i : ℕ∞) < t) :
    ((i + 1 : ℕ) : ℕ∞) ≤ t := by
  induction t with
  | top => exact le_top
  | coe m => exact ENat.natCast_le_natCast.mpr (Nat.succ_le_of_lt (ENat.natCast_lt_natCast.mp h))

private lemma upCrossingTimes_invariant (a b : ℝ) (x : ℕ → ℝ) (n : ℕ) :
    let k := upcrossingCount a b x n
    upExitTime a b x k ≤ (n : ℕ∞) ∧
      (n : ℕ∞) < upExitTime a b x (k + 1) ∧
      (if upActive a b x n then upEntryTime a b x k ≤ (n : ℕ∞)
       else (n : ℕ∞) < upEntryTime a b x k) := by
  induction n with
  | zero =>
    dsimp only [upcrossingCount]
    have hex1 : ((0 : ℕ) : ℕ∞) < upExitTime a b x 1 :=
      natCast_lt_sInf_of_forall_gt 0 fun m ⟨hlt, _⟩ ↦
        Nat.pos_of_ne_zero fun hm0 ↦ not_lt_of_ge bot_le (hm0 ▸ hlt)
    refine ⟨le_rfl, hex1, ?_⟩
    by_cases h0 : x 0 ≤ a
    · simp only [upActive, decide_eq_true h0, ↓reduceIte]
      exact sInf_le ⟨0, rfl, h0⟩
    · simp only [upActive, decide_eq_false h0, Bool.false_eq_true, ↓reduceIte]
      exact natCast_lt_sInf_of_forall_gt 0 fun m hm ↦ Nat.pos_of_ne_zero fun hm0 ↦ h0 (hm0 ▸ hm)
  | succ i ih =>
    let k := upcrossingCount a b x i
    rcases ih with ⟨hex_le, hex_lt, hentry⟩
    cases hact : upActive a b x i with
    | false =>
      rw [hact] at hentry
      simp only [Bool.false_eq_true, ↓reduceIte] at hentry
      have hentry_ge : ((i + 1 : ℕ) : ℕ∞) ≤ upEntryTime a b x k := succ_le_of_natCast_lt hentry
      have hex_succ_lt : ((i + 1 : ℕ) : ℕ∞) < upExitTime a b x (k + 1) :=
        natCast_lt_sInf_of_forall_gt (i + 1) fun m ⟨hlt, _⟩ ↦
          ENat.natCast_lt_natCast.mp (hentry_ge.trans_lt hlt)
      rw [show upcrossingCount a b x (i + 1) = k by simp [upcrossingCount, hact, k],
        show upActive a b x (i + 1) = decide (x (i + 1) ≤ a) by simp [upActive, hact]]
      refine ⟨hex_le.trans (ENat.natCast_le_natCast.mpr (Nat.le_succ i)), hex_succ_lt, ?_⟩
      by_cases hle : x (i + 1) ≤ a
      · simp only [decide_eq_true hle, ↓reduceIte]
        rcases hk : k with _ | r
        · exact sInf_le ⟨i + 1, rfl, hle⟩
        · have hex_le' : upExitTime a b x (r + 1) ≤ (i : ℕ∞) := hk ▸ hex_le
          exact sInf_le ⟨i + 1, rfl,
            lt_of_le_of_lt hex_le' (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self i)), hle⟩
      · simp only [decide_eq_false hle, Bool.false_eq_true, ↓reduceIte]
        rcases k with _ | r
        · refine natCast_lt_sInf_of_forall_gt (i + 1) fun m hm ↦ lt_of_le_of_ne ?_ ?_
          · exact ENat.natCast_le_natCast.mp (hentry_ge.trans (sInf_le ⟨m, rfl, hm⟩))
          · exact fun heq ↦ hle (heq ▸ hm)
        · refine natCast_lt_sInf_of_forall_gt (i + 1) fun m ⟨hgt, hm⟩ ↦ lt_of_le_of_ne ?_ ?_
          · exact ENat.natCast_le_natCast.mp (hentry_ge.trans (sInf_le ⟨m, rfl, hgt, hm⟩))
          · exact fun heq ↦ hle (heq ▸ hm)
    | true =>
      rw [hact] at hentry
      simp only [↓reduceIte] at hentry
      have hex_succ_ge : ((i + 1 : ℕ) : ℕ∞) ≤ upExitTime a b x (k + 1) :=
        succ_le_of_natCast_lt hex_lt
      by_cases hlt : x (i + 1) < b
      · have hnle : ¬ b ≤ x (i + 1) := not_le_of_gt hlt
        rw [show upcrossingCount a b x (i + 1) = k by
            simp [upcrossingCount, hact, decide_eq_false hnle, k],
          show upActive a b x (i + 1) = true by simp [upActive, hact, decide_eq_true hlt]]
        simp only [↓reduceIte]
        refine ⟨hex_le.trans (ENat.natCast_le_natCast.mpr (Nat.le_succ i)), ?_,
          hentry.trans (ENat.natCast_le_natCast.mpr (Nat.le_succ i))⟩
        refine natCast_lt_sInf_of_forall_gt (i + 1) fun m ⟨hgt, hm⟩ ↦ lt_of_le_of_ne ?_ ?_
        · exact ENat.natCast_le_natCast.mp (hex_succ_ge.trans (sInf_le ⟨m, rfl, hgt, hm⟩))
        · exact fun heq ↦ hnle (heq ▸ hm)
      · have hge : b ≤ x (i + 1) := le_of_not_gt hlt
        have hex_eq : upExitTime a b x (k + 1) = ((i + 1 : ℕ) : ℕ∞) :=
          le_antisymm (sInf_le ⟨i + 1, rfl,
            lt_of_le_of_lt hentry (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self i)), hge⟩)
            hex_succ_ge
        have hentry_next_gt : ((i + 1 : ℕ) : ℕ∞) < upEntryTime a b x (k + 1) :=
          natCast_lt_sInf_of_forall_gt (i + 1) fun m ⟨hgt, _⟩ ↦ by
            change upExitTime a b x (k + 1) < (m : ℕ∞) at hgt
            exact ENat.natCast_lt_natCast.mp (hex_eq ▸ hgt)
        rw [show upcrossingCount a b x (i + 1) = k + 1 by
            simp [upcrossingCount, hact, decide_eq_true hge, k],
          show upActive a b x (i + 1) = false by simp [upActive, hact, decide_eq_false hlt]]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨hex_eq.le,
          hentry_next_gt.trans_le (upEntryTime_le_upExitTime_succ a b x (k + 1)), hentry_next_gt⟩

/-- Equivalence between completion of `r` upcrossings (`σ_r ≤ n`) and `r ≤ U_n(a, b; x)`. -/
theorem upExitTime_le_iff (a b : ℝ) (x : ℕ → ℝ) (r n : ℕ) :
    upExitTime a b x r ≤ (n : ℕ∞) ↔ r ≤ upcrossingCount a b x n := by
  rcases upCrossingTimes_invariant a b x n with ⟨hle, hlt, _⟩
  constructor
  · intro hr
    by_contra hgt
    have hsucc : upcrossingCount a b x n + 1 ≤ r := Nat.succ_le_of_lt (lt_of_not_ge hgt)
    exact not_lt_of_ge ((monotone_upExitTime a b x hsucc).trans hr) hlt
  · intro hr
    exact (monotone_upExitTime a b x hr).trans hle

/-- Buy-low/sell-high upcrossing portfolio `H̃_i(S) = 1_{upActive} H_i(S)` associated with `(V, H)`
and interval `[a, b]`. -/
noncomputable def upcrossingPortfolio (V : ℝ) (H : ℕ → (ℕ → ℝ) → ℝ) (a b : ℝ) (i : ℕ)
    (S : ℕ → ℝ) : ℝ :=
  (if upActive a b (fun k ↦ portfolioVal V H 0 k S) i then (1 : ℝ) else 0) * H i S

lemma upcrossingPortfolio_def (V : ℝ) (H : ℕ → (ℕ → ℝ) → ℝ) (a b : ℝ) (i : ℕ) (S : ℕ → ℝ) :
    upcrossingPortfolio V H a b i S =
      (if upActive a b (fun k ↦ portfolioVal V H 0 k S) i then (1 : ℝ) else 0) * H i S := by rfl

private lemma upActive_congr (a b : ℝ) {x y : ℕ → ℝ} {i : ℕ} (h : ∀ k ≤ i, x k = y k) :
    upActive a b x i = upActive a b y i := by
  induction i with
  | zero => simp [upActive, h 0 le_rfl]
  | succ m ih =>
    dsimp only [upActive]
    rw [ih fun k hk ↦ h k (hk.trans (Nat.le_succ m)), h (m + 1) le_rfl]

lemma isNonAnticipativeSeq_upcrossingPortfolio {𝒮 : TrajectorySpace} (V : ℝ)
    {H : ℕ → (ℕ → ℝ) → ℝ} (hH : IsNonAnticipativeSeq 𝒮 H) (a b : ℝ) :
    IsNonAnticipativeSeq 𝒮 (upcrossingPortfolio V H a b) := by
  rw [isNonAnticipativeSeq_def]
  intro i S hS T hT
  rw [upcrossingPortfolio_def, upcrossingPortfolio_def]
  have hact : upActive a b (fun k ↦ portfolioVal V H 0 k T) i =
      upActive a b (fun k ↦ portfolioVal V H 0 k S) i :=
    upActive_congr a b fun k hk ↦
      hasMaturity_portfolioVal V hH k S hS T (condSpace_mono hk hT)
  rw [hact, hH i S hS T hT]

private noncomputable def upGain (a b : ℝ) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, (if upActive a b x i then (1 : ℝ) else 0) * (x (i + 1) - x i)

private lemma upGain_invariant (a b : ℝ) (x : ℕ → ℝ) (n : ℕ) :
    (if upActive a b x n then x n else a) + (b - a) * (upcrossingCount a b x n : ℝ) ≤
      min (x 0) a + upGain a b x n := by
  induction n with
  | zero =>
    dsimp only [upGain, upcrossingCount]
    simp only [Finset.range_zero, Finset.sum_empty, add_zero, Nat.cast_zero, mul_zero]
    by_cases h0 : x 0 ≤ a
    · rw [min_eq_left h0]; simp [upActive, h0]
    · rw [min_eq_right (le_of_not_ge h0)]; simp [upActive, h0]
  | succ i ih =>
    dsimp only [upGain] at ih ⊢
    rw [Finset.sum_range_succ]
    cases hact : upActive a b x i with
    | false =>
      rw [hact] at ih
      simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero] at ih ⊢
      rw [show upcrossingCount a b x (i + 1) = upcrossingCount a b x i by
          simp [upcrossingCount, hact],
        show upActive a b x (i + 1) = decide (x (i + 1) ≤ a) by simp [upActive, hact]]
      by_cases hle : x (i + 1) ≤ a
      · simp only [decide_eq_true hle, ↓reduceIte]; linarith
      · simp only [decide_eq_false hle, Bool.false_eq_true, ↓reduceIte]; linarith
    | true =>
      rw [hact] at ih
      simp only [↓reduceIte, one_mul] at ih ⊢
      by_cases hlt : x (i + 1) < b
      · have hnle : ¬ b ≤ x (i + 1) := not_le_of_gt hlt
        rw [show upcrossingCount a b x (i + 1) = upcrossingCount a b x i by
            simp [upcrossingCount, hact, decide_eq_false hnle],
          show upActive a b x (i + 1) = true by simp [upActive, hact, decide_eq_true hlt]]
        simp only [↓reduceIte]; linarith
      · have hge : b ≤ x (i + 1) := le_of_not_gt hlt
        rw [show upcrossingCount a b x (i + 1) = upcrossingCount a b x i + 1 by
            simp [upcrossingCount, hact, decide_eq_true hge],
          show upActive a b x (i + 1) = false by simp [upActive, hact, decide_eq_false hlt],
          Nat.cast_add, Nat.cast_one]
        simp only [Bool.false_eq_true, ↓reduceIte]; linarith

private lemma portfolioVal_upcrossingPortfolio_eq (c V : ℝ) (H : ℕ → (ℕ → ℝ) → ℝ) (a b : ℝ)
    (n : ℕ) (S : ℕ → ℝ) :
    portfolioVal c (upcrossingPortfolio V H a b) 0 n S =
      c + upGain a b (fun k ↦ portfolioVal V H 0 k S) n := by
  induction n with
  | zero => simp [upGain]
  | succ i ih =>
    rw [portfolioVal_succ _ _ (Nat.zero_le i) S, ih]
    dsimp only [upGain]
    rw [Finset.sum_range_succ, upcrossingPortfolio_def, portfolioVal_succ V H (Nat.zero_le i) S]
    ring

/-- Pathwise upcrossing wealth bound: for `0 ≤ a`, `b : ℝ`, and any trajectory `S` with
`0 ≤ portfolioVal V H 0 n S`, the buy-low/sell-high portfolio satisfies
`(b - a) U_n(a, b; S) ≤ Π_{0, n}^{min V a, H̃}(S) ≤ Π_{0, n}^{V, H̃}(S)`. -/
theorem upcrossing_portfolioVal_bound_of_nonneg {V : ℝ} {H : ℕ → (ℕ → ℝ) → ℝ}
    {a : ℝ} (ha : 0 ≤ a) (b : ℝ) {S : ℕ → ℝ} {n : ℕ}
    (hnonneg : 0 ≤ portfolioVal V H 0 n S) :
    (b - a) * (upcrossingCount a b (fun k ↦ portfolioVal V H 0 k S) n : ℝ) ≤
      portfolioVal (min V a) (upcrossingPortfolio V H a b) 0 n S ∧
    portfolioVal (min V a) (upcrossingPortfolio V H a b) 0 n S ≤
      portfolioVal V (upcrossingPortfolio V H a b) 0 n S := by
  let x : ℕ → ℝ := fun k ↦ portfolioVal V H 0 k S
  have hinv := upGain_invariant a b x n
  rw [show x 0 = V from portfolioVal_self V H 0 S] at hinv
  have hhead_nonneg : 0 ≤ (if upActive a b x n then x n else a) := by
    split_ifs
    · exact hnonneg
    · exact ha
  rw [portfolioVal_upcrossingPortfolio_eq, portfolioVal_upcrossingPortfolio_eq]
  exact ⟨by linarith, by linarith [min_le_left V a]⟩

/-- Pathwise upcrossing wealth bound on `𝒮`: for `0 ≤ a`, `b : ℝ`, and `S ∈ 𝒮` with
`0 ≤ portfolioVal V H 0 n T` on `𝒮`, the buy-low/sell-high portfolio satisfies
`(b - a) U_n(a, b; S) ≤ Π_{0, n}^{min V a, H̃}(S) ≤ Π_{0, n}^{V, H̃}(S)`. -/
theorem upcrossing_portfolioVal_bound {𝒮 : TrajectorySpace} {V : ℝ} {H : ℕ → (ℕ → ℝ) → ℝ}
    {a : ℝ} (ha : 0 ≤ a) (b : ℝ) {S : ℕ → ℝ} (hS : S ∈ 𝒮)
    (hnonneg : ∀ n, ∀ T ∈ 𝒮, 0 ≤ portfolioVal V H 0 n T) (n : ℕ) :
    (b - a) * (upcrossingCount a b (fun k ↦ portfolioVal V H 0 k S) n : ℝ) ≤
      portfolioVal (min V a) (upcrossingPortfolio V H a b) 0 n S ∧
    portfolioVal (min V a) (upcrossingPortfolio V H a b) 0 n S ≤
      portfolioVal V (upcrossingPortfolio V H a b) 0 n S :=
  upcrossing_portfolioVal_bound_of_nonneg ha b (hnonneg n S hS)

/-- Trajectorial upcrossing inequality: for `0 ≤ V`, non-anticipative `H` with
`0 ≤ portfolioVal V H 0 n S` on `𝒮`, and `0 ≤ a < b`,
`(b - a) * Ī(U_∞(a, b; ·)) ≤ min(V, a)`. -/
theorem overlineI0_totalUpcrossings_le {𝒮 : TrajectorySpace} {V : ℝ} (hV : 0 ≤ V)
    {H : ℕ → (ℕ → ℝ) → ℝ} (hH : IsNonAnticipativeSeq 𝒮 H)
    (hnonneg : ∀ n, ∀ S ∈ 𝒮, 0 ≤ portfolioVal V H 0 n S) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a < b) :
    ((b - a : ℝ) : EReal) *
      overlineI0 𝒮 (fun S ↦ totalUpcrossings a b (fun k ↦ portfolioVal V H 0 k S)) ≤
      ((min V a : ℝ) : EReal) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  let H_up := upcrossingPortfolio V H a b
  have hnp_min : IsNonnegCondPortfolio 𝒮 (fun _ ↦ 𝒮.s0) 0 (min V a) H_up := by
    rw [isNonnegCondPortfolio_def]
    refine ⟨(isNonAnticipativeSeq_upcrossingPortfolio V hH a b).isCondPortfolio _ 0,
      le_min hV ha, fun n _ T hT ↦ ?_⟩
    have hT_mem : T ∈ 𝒮 := by simpa using hT
    exact (mul_nonneg hba.le (Nat.cast_nonneg _)).trans
      (upcrossing_portfolioVal_bound ha b hT_mem hnonneg n).1
  have hnp_sc : IsNonnegCondPortfolio 𝒮 (fun _ ↦ 𝒮.s0) 0 ((b - a)⁻¹ * min V a)
      (fun i U ↦ (b - a)⁻¹ * H_up i U) :=
    hnp_min.smul (inv_nonneg.mpr hba.le)
  have hcov : ∀ S ∈ 𝒮,
      totalUpcrossings a b (fun k ↦ portfolioVal V H 0 k S) ≤
        liminfPortfolio ((b - a)⁻¹ * min V a) (fun i U ↦ (b - a)⁻¹ * H_up i U) 0 S := by
    intro S hS
    rw [totalUpcrossings_def, liminfPortfolio_def]
    refine iSup_le fun k ↦ le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_ge_atTop k] with n hn
    rw [portfolioVal_smul, EReal.coe_le_coe_iff]
    have hmono : (upcrossingCount a b (fun m ↦ portfolioVal V H 0 m S) k : ℝ) ≤
        (upcrossingCount a b (fun m ↦ portfolioVal V H 0 m S) n : ℝ) :=
      Nat.cast_le.mpr (monotone_upcrossingCount a b _ hn)
    have hmul := mul_le_mul_of_nonneg_left
      (upcrossing_portfolioVal_bound ha b hS hnonneg n).1 (inv_nonneg.mpr hba.le)
    rw [← mul_assoc, inv_mul_cancel₀ hba.ne', one_mul] at hmul
    exact hmono.trans hmul
  have hI_le := overlineI0_le_of_single_portfolio hnp_sc hcov
  refine (mul_le_mul_of_nonneg_left hI_le (EReal.coe_nonneg.mpr hba.le)).trans_eq ?_
  rw [← EReal.coe_mul, ← mul_assoc, mul_inv_cancel₀ hba.ne', one_mul]

/-- For `0 ≤ V`, non-anticipative `H` with `0 ≤ portfolioVal V H 0 n S` on `𝒮`, and `0 ≤ a < b`,
the set `{S ∈ 𝒮 | U_∞(a, b; S) = ⊤}` of trajectories making infinitely many upcrossings across
`[a, b]` is an `Ī`-null set. -/
theorem isNullSet_totalUpcrossings_eq_top {𝒮 : TrajectorySpace} {V : ℝ} (hV : 0 ≤ V)
    {H : ℕ → (ℕ → ℝ) → ℝ} (hH : IsNonAnticipativeSeq 𝒮 H)
    (hnonneg : ∀ n, ∀ S ∈ 𝒮, 0 ≤ portfolioVal V H 0 n S) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a < b) :
    IsNullSet 𝒮
      {S ∈ 𝒮 | totalUpcrossings a b (fun k ↦ portfolioVal V H 0 k S) = ⊤} := by
  let E := {S ∈ 𝒮 | totalUpcrossings a b (fun k ↦ portfolioVal V H 0 k S) = ⊤}
  have hba : 0 < b - a := sub_pos.mpr hab
  have hm : overlineI0 𝒮 (fun S ↦ totalUpcrossings a b (fun k ↦ portfolioVal V H 0 k S)) ≤
      ((((b - a)⁻¹ * min V a : ℝ)) : EReal) := by
    have h1 := mul_le_mul_of_nonneg_left (overlineI0_totalUpcrossings_le hV hH hnonneg ha hab)
      (EReal.coe_nonneg.mpr (inv_nonneg.mpr hba.le))
    rwa [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hba.ne', EReal.coe_one, one_mul,
      ← EReal.coe_mul] at h1
  refine isNullSet_of_overlineI0_le_div (A := min V a) hba fun k ↦ ?_
  let c : ℝ := ((k : ℝ) + 1)⁻¹
  have hc_pos : 0 < c := by positivity
  have hdom : ∀ S ∈ 𝒮, indicatorEReal E S ≤
      (c : EReal) * totalUpcrossings a b (fun m ↦ portfolioVal V H 0 m S) := fun S _ ↦ by
    by_cases hmem : S ∈ E
    · rw [indicatorEReal_of_mem hmem, hmem.2, EReal.coe_mul_top_of_pos hc_pos]; exact le_top
    · rw [indicatorEReal_of_notMem hmem]
      exact mul_nonneg (EReal.coe_nonneg.mpr hc_pos.le)
        (le_trans (by simp) (le_iSup (fun n : ℕ ↦ ((upcrossingCount a b _ n : ℝ) : EReal)) 0))
  refine (overlineI_mono hdom _).trans ?_
  rw [overlineI_smul_of_nonneg hc_pos.le]
  refine (mul_le_mul_of_nonneg_left hm (EReal.coe_nonneg.mpr hc_pos.le)).trans_eq ?_
  rw [← EReal.coe_mul]; congr 1; dsimp only [c]; field_simp

/-! ### Part (c): Almost-everywhere convergence of portfolio value processes -/

private lemma exists_upActive_transition {a b : ℝ} {x : ℕ → ℝ} {n₁ : ℕ}
    (h1 : upActive a b x n₁ = true) :
    ∀ d : ℕ, upActive a b x (n₁ + d) = false →
      ∃ i, n₁ ≤ i ∧ i < n₁ + d ∧ upActive a b x i = true ∧ upActive a b x (i + 1) = false
  | 0, h0 => by rw [Nat.add_zero, h1] at h0; cases h0
  | d + 1, hd => by
    cases hm : upActive a b x (n₁ + d) with
    | true => exact ⟨n₁ + d, Nat.le_add_right n₁ d, Nat.lt_succ_self _, hm, hd⟩
    | false =>
      rcases exists_upActive_transition h1 d hm with ⟨i, hge, hlt, hi1, hi2⟩
      exact ⟨i, hge, hlt.trans (Nat.lt_succ_self _), hi1, hi2⟩

private lemma totalUpcrossings_eq_top_of_oscillates {a b : ℝ} (hab : a < b) {x : ℕ → ℝ}
    (hlow : ∀ N, ∃ n ≥ N, x n ≤ a) (hhigh : ∀ N, ∃ n ≥ N, b ≤ x n) :
    totalUpcrossings a b x = ⊤ := by
  have hunbdd : ∀ k : ℕ, ∃ n, k ≤ upcrossingCount a b x n := by
    intro k
    induction k with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ m ih =>
      rcases ih with ⟨n₀, hn₀⟩
      rcases hlow n₀ with ⟨n₁, hn₁, hx₁⟩
      have hact₁ : upActive a b x n₁ = true := by
        rcases n₁ with _ | r
        · simp [upActive, hx₁]
        · have hlt_b : x (r + 1) < b := hx₁.trans_lt hab
          dsimp only [upActive]; split_ifs <;> simp [hx₁, hlt_b]
      rcases hhigh (n₁ + 1) with ⟨n₂, hn₂, hx₂⟩
      have hact₂ : upActive a b x n₂ = false := by
        rcases n₂ with _ | r
        · exact absurd hn₂ (Nat.not_succ_le_zero n₁)
        · have hnlt_b : ¬ x (r + 1) < b := not_lt_of_ge hx₂
          have hnle_a : ¬ x (r + 1) ≤ a := not_le_of_gt (hab.trans_le hx₂)
          dsimp only [upActive]; split_ifs <;> simp [hnlt_b, hnle_a]
      have hact₂' : upActive a b x (n₁ + (n₂ - n₁)) = false := by
        rwa [Nat.add_sub_of_le (Nat.le_of_succ_le hn₂)]
      rcases exists_upActive_transition hact₁ (n₂ - n₁) hact₂' with ⟨i, hge, _, hi_t, hi_f⟩
      have hge_b : b ≤ x (i + 1) := by
        dsimp only [upActive] at hi_f; rw [hi_t] at hi_f
        simpa only [↓reduceIte, decide_eq_false_iff_not, not_lt] using hi_f
      refine ⟨i + 1, ?_⟩
      rw [show upcrossingCount a b x (i + 1) = upcrossingCount a b x i + 1 by
        simp [upcrossingCount, hi_t, decide_eq_true hge_b]]
      exact Nat.succ_le_succ (hn₀.trans (monotone_upcrossingCount a b x (hn₁.trans hge)))
  rw [totalUpcrossings_def, eq_top_iff]
  refine le_of_forall_lt fun c hc ↦ ?_
  induction c with
  | bot =>
    have h0 : ((0 : ℝ) : EReal) ≤ ⨆ n : ℕ, ((upcrossingCount a b x n : ℝ) : EReal) :=
      le_trans (by simp) (le_iSup (fun n : ℕ ↦ ((upcrossingCount a b x n : ℝ) : EReal)) 0)
    exact (EReal.bot_lt_coe 0).trans_le h0
  | top => exact absurd hc (lt_irrefl ⊤)
  | coe r =>
    obtain ⟨k, hk⟩ := exists_nat_gt r
    rcases hunbdd k with ⟨n, hn⟩
    exact (EReal.coe_lt_coe_iff.mpr (hk.trans_le (Nat.cast_le.mpr hn))).trans_le
      (le_iSup (fun m : ℕ ↦ ((upcrossingCount a b x m : ℝ) : EReal)) n)

private noncomputable def nonnegRatEnum (p : ℕ) : ℝ :=
  ((Nat.unpair p).1 : ℝ) / (((Nat.unpair p).2 : ℝ) + 1)

private lemma nonnegRatEnum_nonneg (p : ℕ) : 0 ≤ nonnegRatEnum p := by
  dsimp only [nonnegRatEnum]; positivity

private lemma exists_nonnegRatEnum_eq {q : ℚ} (hq : 0 < (q : ℝ)) :
    ∃ p : ℕ, nonnegRatEnum p = (q : ℝ) := by
  have hnum : 0 ≤ q.num := Rat.num_nonneg.mpr (Rat.cast_pos.mp hq).le
  have hden : 1 ≤ q.den := Nat.succ_le_of_lt q.den_pos
  refine ⟨Nat.pair q.num.toNat (q.den - 1), ?_⟩
  dsimp only [nonnegRatEnum]
  rw [Nat.unpair_pair, Rat.cast_def]
  have hn : ((q.num.toNat : ℕ) : ℝ) = (q.num : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hnum
  have hd : ((q.den - 1 : ℕ) : ℝ) + 1 = (q.den : ℝ) := by exact_mod_cast Nat.sub_add_cancel hden
  rw [hn, hd]

private lemma tendsto_of_bdd_of_no_upcrossings {x : ℕ → ℝ} (hnonneg : ∀ n, 0 ≤ x n)
    (hbdd : BddAbove (Set.range x))
    (hnoup : ∀ p₁ p₂ : ℕ, nonnegRatEnum p₁ < nonnegRatEnum p₂ →
      totalUpcrossings (nonnegRatEnum p₁) (nonnegRatEnum p₂) x ≠ ⊤) :
    ∃ L : ℝ, 0 ≤ L ∧ Tendsto x atTop (𝓝 L) := by
  rcases hbdd with ⟨B, hB⟩
  let xe : ℕ → EReal := fun n ↦ (x n : EReal)
  have hli_ge : (0 : EReal) ≤ liminf xe atTop :=
    le_liminf_of_le (by isBoundedDefault)
      (Eventually.of_forall fun n ↦ EReal.coe_nonneg.mpr (hnonneg n))
  have hls_le : limsup xe atTop ≤ (B : EReal) :=
    limsup_le_of_le (by isBoundedDefault)
      (Eventually.of_forall fun n ↦ EReal.coe_le_coe_iff.mpr (hB ⟨n, rfl⟩))
  have hli_le_ls : liminf xe atTop ≤ limsup xe atTop := liminf_le_limsup
  have hli_ne_bot : liminf xe atTop ≠ ⊥ := ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero hli_ge)
  have hli_ne_top : liminf xe atTop ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (hli_le_ls.trans hls_le) (EReal.coe_lt_top B))
  have hls_ne_bot : limsup xe atTop ≠ ⊥ :=
    ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (hli_ge.trans hli_le_ls))
  have hls_ne_top : limsup xe atTop ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hls_le (EReal.coe_lt_top B))
  lift liminf xe atTop to ℝ using ⟨hli_ne_top, hli_ne_bot⟩ with l hl
  lift limsup xe atTop to ℝ using ⟨hls_ne_top, hls_ne_bot⟩ with u hu
  have hl0 : 0 ≤ l := EReal.coe_nonneg.mp hli_ge
  have hlu : l ≤ u := EReal.coe_le_coe_iff.mp hli_le_ls
  rcases hlu.eq_or_lt with rfl | hlt_lu
  · refine ⟨l, hl0, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    have hev_lo : ∀ᶠ n in atTop, (((l - ε : ℝ) : EReal)) < xe n :=
      eventually_lt_of_lt_liminf
        ((EReal.coe_lt_coe_iff.mpr (by linarith)).trans_eq hl) (by isBoundedDefault)
    have hev_hi : ∀ᶠ n in atTop, xe n < (((l + ε : ℝ) : EReal)) :=
      eventually_lt_of_limsup_lt
        (hu.symm.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith))) (by isBoundedDefault)
    rcases (hev_lo.and hev_hi).exists_forall_of_atTop with ⟨N, hN⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    rcases hN n hn with ⟨hlo, hhi⟩
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [EReal.coe_lt_coe_iff.mp hlo], by linarith [EReal.coe_lt_coe_iff.mp hhi]⟩
  · exfalso
    obtain ⟨q₁, hq₁_gt, hq₁_lt⟩ := exists_rat_btwn hlt_lu
    obtain ⟨q₂, hq₂_gt, hq₂_lt⟩ := exists_rat_btwn hq₁_lt
    obtain ⟨p₁, hp₁⟩ := exists_nonnegRatEnum_eq (hl0.trans_lt hq₁_gt)
    obtain ⟨p₂, hp₂⟩ := exists_nonnegRatEnum_eq ((hl0.trans_lt hq₁_gt).trans hq₂_gt)
    have hp12 : nonnegRatEnum p₁ < nonnegRatEnum p₂ := by rwa [hp₁, hp₂]
    have hfreq_lo : ∃ᶠ n in atTop, xe n < ((q₁ : ℝ) : EReal) :=
      frequently_lt_of_liminf_lt (by isBoundedDefault)
        (hl.symm.trans_lt (EReal.coe_lt_coe_iff.mpr hq₁_gt))
    have hfreq_hi : ∃ᶠ n in atTop, ((q₂ : ℝ) : EReal) < xe n :=
      frequently_lt_of_lt_limsup (by isBoundedDefault)
        ((EReal.coe_lt_coe_iff.mpr hq₂_lt).trans_eq hu)
    rw [Filter.frequently_atTop] at hfreq_lo hfreq_hi
    have htop := totalUpcrossings_eq_top_of_oscillates hp12
      (fun N ↦ by
        rcases hfreq_lo N with ⟨n, hn, hlt⟩
        exact ⟨n, hn, hp₁ ▸ (EReal.coe_lt_coe_iff.mp hlt).le⟩)
      (fun N ↦ by
        rcases hfreq_hi N with ⟨n, hn, hgt⟩
        exact ⟨n, hn, hp₂ ▸ (EReal.coe_lt_coe_iff.mp hgt).le⟩)
    exact hnoup p₁ p₂ hp12 htop

/-- Nonnegative portfolio convergence theorem: for any `V : ℝ` and non-anticipative portfolio `H`
satisfying `0 ≤ portfolioVal V H 0 n S` for all `n` and `S ∈ 𝒮`, there exists an `Ī`-null set `N₀`
outside which `n ↦ portfolioVal V H 0 n S` converges in `[0, ∞)`. -/
theorem nonneg_portfolio_ae_converges {𝒮 : TrajectorySpace} {V : ℝ}
    {H : ℕ → (ℕ → ℝ) → ℝ} (hH : IsNonAnticipativeSeq 𝒮 H)
    (hnonneg : ∀ n, ∀ S ∈ 𝒮, 0 ≤ portfolioVal V H 0 n S) :
    ∃ N₀ : Set (ℕ → ℝ), IsNullSet 𝒮 N₀ ∧
      ∀ S ∈ 𝒮.carrier \ N₀,
        ∃ L : ℝ, 0 ≤ L ∧ Tendsto (fun n ↦ portfolioVal V H 0 n S) atTop (𝓝 L) := by
  by_cases hne : 𝒮.carrier.Nonempty
  · rcases hne with ⟨S₀, hS₀⟩
    have hV : 0 ≤ V := by simpa using hnonneg 0 S₀ hS₀
    let E_unbdd : Set (ℕ → ℝ) :=
      {S ∈ 𝒮 | ¬ BddAbove (Set.range (fun n ↦ portfolioVal V H 0 n S))}
    let E_pair : ℕ → Set (ℕ → ℝ) := fun code ↦
      let p₁ := (Nat.unpair code).1
      let p₂ := (Nat.unpair code).2
      if nonnegRatEnum p₁ < nonnegRatEnum p₂ then
        {S ∈ 𝒮 |
          totalUpcrossings (nonnegRatEnum p₁) (nonnegRatEnum p₂)
            (fun n ↦ portfolioVal V H 0 n S) = ⊤}
      else ∅
    have hnull_pair : ∀ code, IsNullSet 𝒮 (E_pair code) := fun code ↦ by
      dsimp only [E_pair]
      split_ifs with hlt
      · exact isNullSet_totalUpcrossings_eq_top hV hH hnonneg (nonnegRatEnum_nonneg _) hlt
      · exact isNullSet_empty 𝒮
    let N₀ : Set (ℕ → ℝ) := E_unbdd ∪ ⋃ code, E_pair code
    have hnull_N₀ : IsNullSet 𝒮 N₀ :=
      isNullSet_union (isNullSet_not_bddAbove_portfolioVal hV hH hnonneg)
        (isNullSet_iUnion hnull_pair)
    refine ⟨N₀, hnull_N₀, ?_⟩
    rintro S ⟨hS, hnotMem⟩
    have hbdd : BddAbove (Set.range (fun n ↦ portfolioVal V H 0 n S)) := by
      by_contra hnb
      exact hnotMem (Or.inl ⟨hS, hnb⟩)
    have hnoup : ∀ p₁ p₂ : ℕ, nonnegRatEnum p₁ < nonnegRatEnum p₂ →
        totalUpcrossings (nonnegRatEnum p₁) (nonnegRatEnum p₂)
          (fun n ↦ portfolioVal V H 0 n S) ≠ ⊤ := by
      intro p₁ p₂ hlt htop
      apply hnotMem
      refine Or.inr (mem_iUnion.mpr ⟨Nat.pair p₁ p₂, ?_⟩)
      dsimp only [E_pair]
      rw [Nat.unpair_pair, ite_eq_left hlt]
      exact ⟨hS, htop⟩
    exact tendsto_of_bdd_of_no_upcrossings (fun n ↦ hnonneg n S hS) hbdd hnoup
  · rw [not_nonempty_iff_eq_empty] at hne
    refine ⟨∅, isNullSet_empty 𝒮, ?_⟩
    rintro S ⟨hS, _⟩
    rw [hne] at hS
    exact absurd hS (notMem_empty S)

/-- Uniformly bounded-below portfolio convergence theorem: if `H` is non-anticipative and
`c ≤ portfolioVal V H 0 n S` for all `n` and `S ∈ 𝒮`, then `n ↦ portfolioVal V H 0 n S` converges
in `ℝ` outside an `Ī`-null set. -/
theorem bounded_below_portfolio_ae_converges {𝒮 : TrajectorySpace} {V c : ℝ}
    {H : ℕ → (ℕ → ℝ) → ℝ} (hH : IsNonAnticipativeSeq 𝒮 H)
    (hbdd : ∀ n, ∀ S ∈ 𝒮, c ≤ portfolioVal V H 0 n S) :
    ∃ N₀ : Set (ℕ → ℝ), IsNullSet 𝒮 N₀ ∧
      ∀ S ∈ 𝒮.carrier \ N₀, ∃ L : ℝ, Tendsto (fun n ↦ portfolioVal V H 0 n S) atTop (𝓝 L) := by
  have hshift_eq : ∀ n S, portfolioVal (V - c) H 0 n S = portfolioVal V H 0 n S - c := fun n S ↦ by
    rw [portfolioVal_def, portfolioVal_def]; ring
  have hnonneg : ∀ n, ∀ S ∈ 𝒮, 0 ≤ portfolioVal (V - c) H 0 n S := fun n S hS ↦ by
    rw [hshift_eq]; linarith [hbdd n S hS]
  rcases nonneg_portfolio_ae_converges hH hnonneg with ⟨N₀, hN₀, hconv⟩
  refine ⟨N₀, hN₀, fun S hS ↦ ?_⟩
  rcases hconv S hS with ⟨L, _, hL⟩
  refine ⟨L + c, ?_⟩
  have hfun : (fun n ↦ portfolioVal V H 0 n S) = fun n ↦ portfolioVal (V - c) H 0 n S + c := by
    ext n; rw [hshift_eq]; ring
  rw [hfun]; exact hL.add_const c

end PaperLib.ProbabilityTheory.Superhedging
