module

public import PaperLib.MeasureTheory.Geometric.GaugeAhlfors

import Mathlib.MeasureTheory.Covering.Vitali

/-!
# Divergent-Ratio Weighted Ball-Branching Construction for Mass Transference

Weighted ball-branching step for the Beresnevich--Velani Mass Transference Principle in the
divergent-ratio regime $f(r)/g(r) \to \infty$ as $r \to 0^+$: given a gauge-Ahlfors regular
measure $\mu$ on a subset $K$ with a doubling dimension function $g$, a dimension function $f$
with $r \mapsto f(r)/g(r)$ antitone and diverging to $\infty$ as $r \to 0^+$, and a sequence of
balls $B_i = B(x_i, r_i)$ ($x_i \in K$, $r_i \to 0^+$) whose transformed $\limsup$ set has full
$\mu$-measure in every open ball centered in $K$, every sufficiently small weighted ball admits
a nonempty finite list of well-separated subballs inside target balls $B_i$ ($i \ge m$) that
conserves total weight and obeys the uniform $f$-gauge ball-intersection bound.

## Main declarations

- `MeasureTheory.exists_massTransference_ballBranching`
-/

@[expose] public section

open Filter Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### Divergent-Ratio Weighted Cantor Tree Construction -/

section DivergentRatioCantor

private lemma list_sum_flatMap {α : Type*} (l : List α) (h : α → List ℝ) :
    (l.flatMap h).sum = (l.map fun a ↦ (h a).sum).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]

private lemma list_sublist_filter_of_forall {α : Type*} {p : α → Bool} {s l : List α}
    (hs : s.Sublist l) (hp : ∀ a ∈ s, p a = true) : s.Sublist (l.filter p) := by
  induction hs with
  | slnil => simp
  | cons a _ ih =>
    simp only [List.filter_cons]
    split_ifs
    · exact List.Sublist.cons a (ih hp)
    · exact ih hp
  | cons_cons a _ ih =>
    have ha : p a = true := hp a (List.mem_cons_self ..)
    simp only [List.filter_cons, ha, ↓reduceIte]
    exact List.Sublist.cons_cons a (ih fun b hb ↦ hp b (List.mem_cons_of_mem a hb))

private lemma list_sum_map_le_of_sublist {α : Type*} {w : α → ℝ} {s l : List α}
    (hs : s.Sublist l) (hw : ∀ a ∈ l, 0 ≤ w a) : (s.map w).sum ≤ (l.map w).sum := by
  induction hs with
  | slnil => simp
  | cons a _ ih =>
    have ha : 0 ≤ w a := hw a (List.mem_cons_self ..)
    have hrest := ih fun b hb ↦ hw b (List.mem_cons_of_mem a hb)
    simp only [List.map_cons, List.sum_cons]; linarith
  | cons_cons a _ ih =>
    have hrest := ih fun b hb ↦ hw b (List.mem_cons_of_mem a hb)
    simp only [List.map_cons, List.sum_cons]; linarith

private structure MtpNode (X : Type*) where
  center : X
  rad : ℝ
  weight : ℝ

private structure MtpCtx (X : Type*) [MetricSpace X] [MeasurableSpace X] [BorelSpace X] where
  μ : Measure X
  g : ℝ → ℝ
  f : ℝ → ℝ
  c₁ : ℝ
  c₂ : ℝ
  r₀ : ℝ
  K : Set X
  hreg : IsGaugeAhlforsRegularUpTo μ g c₁ c₂ r₀ K
  hg : IsDoublingDimensionFunction g
  hf : IsDimensionFunction f
  hanti : AntitoneOn (fun r : ℝ ↦ f r / g r) (Set.Ioi 0)
  hdiv : Filter.Tendsto (fun r : ℝ ↦ f r / g r) (𝓝[>] 0) Filter.atTop
  x : ℕ → X
  r : ℕ → ℝ
  hx : ∀ i, x i ∈ K
  hr : ∀ i, 0 < r i
  hr_tend : Filter.Tendsto r Filter.atTop (𝓝 0)
  hfull : ∀ z ∈ K, ∀ ρ : ℝ, 0 < ρ →
    μ (Metric.ball z ρ ∩ Filter.limsup (fun i ↦ transformedBall g f (x i) (r i)) Filter.atTop) =
      μ (Metric.ball z ρ)
  Cg : ℝ
  hCg : 0 < Cg
  rg : ℝ
  hrg : 0 < rg
  hg_scale : ∀ t : ℝ, 0 < t → t ≤ rg → g (20 * t) ≤ Cg * g t
  Cf : ℝ
  hCf : 0 < Cf
  rf_scale : ℝ
  hrf_scale : 0 < rf_scale
  hf_scale : ∀ t : ℝ, 0 < t → t ≤ rf_scale → f (4 * t) ≤ Cf * f t
  r_div : ℝ
  hr_div : 0 < r_div
  hdiv_ge_one : ∀ t : ℝ, 0 < t → t ≤ r_div → 1 ≤ f t / g t

private noncomputable def MtpCtx.rf {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (ctx : MtpCtx X) (i : ℕ) : ℝ :=
  transformedRadius ctx.g ctx.f (ctx.r i)

private noncomputable def MtpCtx.Ef {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (ctx : MtpCtx X) : Set X :=
  Filter.limsup (fun i ↦ transformedBall ctx.g ctx.f (ctx.x i) (ctx.r i)) Filter.atTop

private noncomputable def MtpCtx.ρmax {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (ctx : MtpCtx X) : ℝ :=
  min (ctx.r₀ / 20) (min ctx.rg (min ctx.rf_scale ctx.r_div))

private noncomputable def MtpCtx.c_round {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (ctx : MtpCtx X) : ℝ :=
  ctx.c₁ / (4 * ctx.c₂ * ctx.Cg ^ 2 * ctx.Cf)

private noncomputable def MtpCtx.C_ball {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (ctx : MtpCtx X) : ℝ :=
  1 + (ctx.c_round⁻¹ + 1) * (ctx.c₂ * ctx.Cg / ctx.c₁)

section MtpCtxLemmas

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

private lemma MtpCtx.ρmax_pos (ctx : MtpCtx X) : 0 < ctx.ρmax :=
  lt_min (by linarith [ctx.hreg.r₀_pos]) (lt_min ctx.hrg (lt_min ctx.hrf_scale ctx.hr_div))

private lemma MtpCtx.c_round_pos (ctx : MtpCtx X) : 0 < ctx.c_round := by
  dsimp only [MtpCtx.c_round]
  exact div_pos ctx.hreg.c₁_pos
    (by have := ctx.hreg.c₂_pos; have := ctx.hCg; have := ctx.hCf; positivity)

private lemma MtpCtx.one_le_C_ball (ctx : MtpCtx X) : 1 ≤ ctx.C_ball := by
  dsimp only [MtpCtx.C_ball]
  have h1 : 0 ≤ (ctx.c_round⁻¹ + 1) * (ctx.c₂ * ctx.Cg / ctx.c₁) := by
    have := ctx.c_round_pos; have := ctx.hreg.c₁_pos; have := ctx.hreg.c₂_pos; have := ctx.hCg
    positivity
  linarith

private lemma MtpCtx.C_ball_pos (ctx : MtpCtx X) : 0 < ctx.C_ball :=
  zero_lt_one.trans_le ctx.one_le_C_ball

private lemma MtpCtx.g_mul_le (ctx : MtpCtx X) {k t : ℝ} (hk0 : 0 < k) (hk20 : k ≤ 20) (ht : 0 < t)
    (ht_le : t ≤ ctx.ρmax) : ctx.g (k * t) ≤ ctx.Cg * ctx.g t :=
  (ctx.hg.isDimensionFunction.monotoneOn (mem_Ioi.mpr (mul_pos hk0 ht))
    (mem_Ioi.mpr (by positivity)) (mul_le_mul_of_nonneg_right hk20 ht.le)).trans
    (ctx.hg_scale t ht (ht_le.trans ((min_le_right _ _).trans (min_le_left _ _))))

private lemma MtpCtx.f_mul_le (ctx : MtpCtx X) {k t : ℝ} (hk0 : 0 < k) (hk4 : k ≤ 4) (ht : 0 < t)
    (ht_le : t ≤ ctx.ρmax) : ctx.f (k * t) ≤ ctx.Cf * ctx.f t :=
  (ctx.hf.monotoneOn (mem_Ioi.mpr (mul_pos hk0 ht))
    (mem_Ioi.mpr (by positivity)) (mul_le_mul_of_nonneg_right hk4 ht.le)).trans
    (ctx.hf_scale t ht (ht_le.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))))

private lemma MtpCtx.g_le_f (ctx : MtpCtx X) {t : ℝ} (ht : 0 < t) (ht_le : t ≤ ctx.ρmax) :
    ctx.g t ≤ ctx.f t := by
  have h1 := ctx.hdiv_ge_one t ht
    (ht_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  simpa using (le_div_iff₀ (ctx.hg.isDimensionFunction.pos ht)).mp h1

private lemma MtpCtx.measure_ball_half_bounds (ctx : MtpCtx X) {c : X} (hc : c ∈ ctx.K) {ρ : ℝ}
    (hρ : 0 < ρ) (hρ_le : ρ ≤ ctx.ρmax) :
    ENNReal.ofReal (ctx.c₁ / ctx.Cg * ctx.g ρ) ≤ ctx.μ (Metric.ball c (ρ / 2)) ∧
      ctx.μ (Metric.ball c (ρ / 2)) < ⊤ := by
  have hρ_r0 : ρ ≤ ctx.r₀ := by linarith [hρ_le.trans (min_le_left _ _), ctx.hreg.r₀_pos]
  have hlow : ENNReal.ofReal (ctx.c₁ * ctx.g (ρ / 4)) ≤ ctx.μ (Metric.ball c (ρ / 2)) :=
    (ctx.hreg.le_measure_closedBall hc (by positivity) (by linarith)).trans
      (measure_mono (Metric.closedBall_subset_ball (by linarith)))
  have hsc : ctx.g ρ ≤ ctx.Cg * ctx.g (ρ / 4) := by
    simpa [show (4 : ℝ) * (ρ / 4) = ρ by ring] using
      ctx.g_mul_le (k := 4) (t := ρ / 4) (by norm_num) (by norm_num) (by positivity) (by linarith)
  have hreal : ctx.c₁ / ctx.Cg * ctx.g ρ ≤ ctx.c₁ * ctx.g (ρ / 4) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ ctx.hCg]
    have hmul := mul_le_mul_of_nonneg_left hsc ctx.hreg.c₁_pos.le
    linarith
  have hfin : ctx.μ (Metric.ball c (ρ / 2)) < ⊤ :=
    (measure_mono Metric.ball_subset_closedBall).trans_lt
      ((ctx.hreg.measure_closedBall_le hc (half_pos hρ) (by linarith)).trans_lt
        ENNReal.ofReal_lt_top)
  exact ⟨(ENNReal.ofReal_le_ofReal hreal).trans hlow, hfin⟩

/-- Single Vitali $5r$-covering round inside an open subset $U \subseteq B(c_L, r_L / 2)$ carrying
at least half of the $\mu$-measure of $B(c_L, r_L / 2)$. -/
private lemma MtpCtx.exists_vitali_round (ctx : MtpCtx X) {c_L : X} (hc_L : c_L ∈ ctx.K) {r_L : ℝ}
    (hr_L : 0 < r_L) (hr_L_le : r_L ≤ ctx.ρmax) {U : Set X} (hU_open : IsOpen U)
    (hU_sub : U ⊆ Metric.ball c_L (r_L / 2))
    (hU_half : ENNReal.ofReal (1 / 2) * ctx.μ (Metric.ball c_L (r_L / 2)) ≤ ctx.μ U)
    (m : ℕ) {η : ℝ} (hη : 0 < η) (hη_le : η ≤ ctx.ρmax) (s : ℕ) :
    ∃ G : Finset ℕ,
      G.Nonempty ∧
      (∀ i ∈ G, m ≤ i ∧ ctx.r i / 2 < ctx.rf i ∧ ctx.rf i ≤ η ∧
        ctx.g (ctx.rf i) = ctx.f (ctx.r i) ∧
        Metric.closedBall (ctx.x i) (4 * ctx.rf i) ⊆ U) ∧
      (G : Set ℕ).PairwiseDisjoint (fun i ↦ Metric.closedBall (ctx.x i) (4 * ctx.rf i)) ∧
      ctx.c_round * ctx.g r_L ≤ ∑ i ∈ G, ctx.f (ctx.r i / 2) ∧
      ctx.μ (⋃ i ∈ G, Metric.closedBall (ctx.x i) (3 * (ctx.r i / 2))) ≤
        ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (s + 2)) * ctx.μ (Metric.ball c_L (r_L / 2)) := by
  classical
  have hg_dim := ctx.hg.isDimensionFunction
  have hB_bounds := ctx.measure_ball_half_bounds hc_L hr_L hr_L_le
  have hB_pos : 0 < ctx.μ (Metric.ball c_L (r_L / 2)) :=
    (ENNReal.ofReal_pos.mpr
      (mul_pos (div_pos ctx.hreg.c₁_pos ctx.hCg) (hg_dim.pos hr_L))).trans_le hB_bounds.1
  have hB_fin : ctx.μ (Metric.ball c_L (r_L / 2)) < ⊤ := hB_bounds.2
  have hU_pos : 0 < ctx.μ U :=
    (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by norm_num)).ne' hB_pos.ne').trans_le hU_half
  have hU_fin : ctx.μ U < ⊤ := (measure_mono hU_sub).trans_lt hB_fin
  have hU_full : ctx.μ (U ∩ ctx.Ef) = ctx.μ U := by
    have hEf_meas : MeasurableSet ctx.Ef := by
      dsimp only [MtpCtx.Ef]; rw [Filter.limsup_eq_iInf_iSup_of_nat]
      exact MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun k ↦
        MeasurableSet.iUnion fun _ ↦ Metric.isOpen_ball.measurableSet
    have hdiff_B : ctx.μ (Metric.ball c_L (r_L / 2) \ ctx.Ef) = 0 := by
      have hadd := measure_inter_add_sdiff (Metric.ball c_L (r_L / 2)) hEf_meas (μ := ctx.μ)
      have hEq := ctx.hfull c_L hc_L (r_L / 2) (half_pos hr_L)
      change ctx.μ (Metric.ball c_L (r_L / 2) ∩ ctx.Ef) = ctx.μ (Metric.ball c_L (r_L / 2)) at hEq
      rw [hEq] at hadd
      exact (ENNReal.add_right_inj hB_fin.ne).mp (by simpa using hadd)
    have hdiff_U : ctx.μ (U \ ctx.Ef) = 0 :=
      le_antisymm ((measure_mono (sdiff_subset_sdiff_left hU_sub)).trans_eq hdiff_B) zero_le
    have hadd_U := measure_inter_add_sdiff U hEf_meas (μ := ctx.μ)
    rw [hdiff_U, add_zero] at hadd_U; exact hadd_U
  have hrf_tend : Filter.Tendsto ctx.rf Filter.atTop (𝓝[>] 0) :=
    tendsto_transformedRadius_zero hg_dim ctx.hf ctx.hr ctx.hr_tend
  have hrf_tend0 : Filter.Tendsto ctx.rf Filter.atTop (𝓝 0) :=
    hrf_tend.mono_right nhdsWithin_le_nhds
  have hr_gt : Filter.Tendsto ctx.r Filter.atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ctx.hr_tend
      (Eventually.of_forall ctx.hr)
  let M_rat : ℝ := (2 : ℝ) ^ (s + 2) * ctx.c₂ * ctx.Cg / ctx.c₁
  have hMrat_pos : 0 < M_rat := by
    dsimp only [M_rat]
    have := ctx.hreg.c₁_pos; have := ctx.hreg.c₂_pos; have := ctx.hCg; positivity
  have hev_i : ∀ᶠ i : ℕ in Filter.atTop,
      m ≤ i ∧ ctx.r i ≤ ctx.ρmax ∧ ctx.rf i ≤ η ∧ ctx.r i ≤ ctx.rf i ∧
        ctx.g (ctx.rf i) = ctx.f (ctx.r i) ∧ M_rat ≤ ctx.f (ctx.r i) / ctx.g (ctx.r i) := by
    have h1 : ∀ᶠ i : ℕ in Filter.atTop, m ≤ i := Filter.eventually_ge_atTop m
    have h2 : ∀ᶠ i : ℕ in Filter.atTop, ctx.r i < ctx.ρmax :=
      ctx.hr_tend.eventually (gt_mem_nhds ctx.ρmax_pos)
    have h3 : ∀ᶠ i : ℕ in Filter.atTop, ctx.rf i < η :=
      hrf_tend0.eventually (gt_mem_nhds hη)
    have h4 : ∀ᶠ i : ℕ in Filter.atTop, ctx.f (ctx.r i) < ctx.g ctx.r₀ :=
      (ctx.hf.tendsto_zero.comp hr_gt).eventually (gt_mem_nhds (hg_dim.pos ctx.hreg.r₀_pos))
    have h5 : ∀ᶠ i : ℕ in Filter.atTop, M_rat ≤ ctx.f (ctx.r i) / ctx.g (ctx.r i) :=
      (ctx.hdiv.comp hr_gt).eventually (Filter.eventually_ge_atTop M_rat)
    filter_upwards [h1, h2, h3, h4, h5] with i hi1 hi2 hi3 hi4 hi5
    have hle_rf : ctx.r i ≤ ctx.rf i := by
      have hbdd : BddAbove {t : ℝ | 0 < t ∧ ctx.g t ≤ ctx.f (ctx.r i)} := ⟨ctx.r₀, fun t ht ↦ by
        by_contra hlt
        exact (hi4.trans_le (hg_dim.monotoneOn ctx.hreg.r₀_pos ht.1 (not_le.mp hlt).le)).not_ge
          ht.2⟩
      exact le_csSup hbdd ⟨ctx.hr i, ctx.g_le_f (ctx.hr i) hi2.le⟩
    exact ⟨hi1, hi2.le, hi3.le, hle_rf,
      apply_gaugeInv_eq_of_isDimensionFunction hg_dim ctx.hreg.r₀_pos (ctx.hf.pos (ctx.hr i)) hi4,
      hi5⟩
  obtain ⟨m₁, hm₁⟩ := Filter.eventually_atTop.mp hev_i
  let I_U : Set ℕ := {i : ℕ | m₁ ≤ i ∧ Metric.closedBall (ctx.x i) (4 * ctx.rf i) ⊆ U}
  have hcov_IU : U ∩ ctx.Ef ⊆ ⋃ i ∈ I_U, Metric.closedBall (ctx.x i) (4 * ctx.rf i) := by
    intro y ⟨hyU, hyEf⟩
    obtain ⟨δ, hδ_pos, hδU⟩ := Metric.isOpen_iff.mp hU_open y hyU
    obtain ⟨m₂, hm₂⟩ := Filter.eventually_atTop.mp
      (hrf_tend0.eventually (gt_mem_nhds (show 0 < δ / 5 by positivity)))
    dsimp only [MtpCtx.Ef] at hyEf; rw [Filter.limsup_eq_iInf_iSup_of_nat] at hyEf
    simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion] at hyEf
    obtain ⟨i, hi_ge, hyi⟩ := hyEf (max m₁ m₂)
    have hri_lt : ctx.rf i < δ / 5 := hm₂ i ((le_max_right m₁ m₂).trans hi_ge)
    have hsubU : Metric.closedBall (ctx.x i) (4 * ctx.rf i) ⊆ U := fun w hw ↦ hδU <| by
      rw [Metric.mem_ball]; rw [Metric.mem_closedBall] at hw
      rw [transformedBall_def, Metric.mem_ball] at hyi
      have htri := dist_triangle w (ctx.x i) y; rw [dist_comm (ctx.x i) y] at htri
      change dist y (ctx.x i) < ctx.rf i at hyi; linarith
    refine mem_iUnion₂.mpr ⟨i, ⟨(le_max_left m₁ m₂).trans hi_ge, hsubU⟩, ?_⟩
    change y ∈ Metric.ball (ctx.x i) (ctx.rf i) at hyi
    have hnn : 0 ≤ ctx.rf i := transformedRadius_nonneg ctx.g ctx.f (ctx.r i)
    exact (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by linarith))) hyi
  obtain ⟨J, hJI, hJ_disj, hJ_cov⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall I_U ctx.x
      (fun i ↦ 4 * ctx.rf i) (4 * η)
      (fun i hi ↦ mul_le_mul_of_nonneg_left (hm₁ i hi.1).2.2.1 (by norm_num)) 5 (by norm_num)
  have hcov_J : U ∩ ctx.Ef ⊆ ⋃ i ∈ J, Metric.closedBall (ctx.x i) (20 * ctx.rf i) := by
    intro y hy
    rcases mem_iUnion₂.mp (hcov_IU hy) with ⟨i, hiI, hyi⟩
    obtain ⟨j, hjJ, hij⟩ := hJ_cov i hiI
    refine mem_iUnion₂.mpr ⟨j, hjJ, ?_⟩
    simpa [show (5 : ℝ) * (4 * ctx.rf j) = 20 * ctx.rf j by ring] using hij hyi
  have hU_le_tsum : ctx.μ U ≤ ENNReal.ofReal (ctx.c₂ * ctx.Cg) *
      ∑' i : J, ENNReal.ofReal (ctx.f (ctx.r i)) := by
    have hstep : ∀ i : J, ctx.μ (Metric.closedBall (ctx.x i) (20 * ctx.rf i)) ≤
        ENNReal.ofReal (ctx.c₂ * ctx.Cg) * ENNReal.ofReal (ctx.f (ctx.r i)) := fun i ↦ by
      obtain ⟨-, -, hrf_η, hle_rf, hgrf, -⟩ := hm₁ i (hJI i.property).1
      have hrf_pos : 0 < ctx.rf i := (ctx.hr i).trans_le hle_rf
      have hrf_ρ : ctx.rf i ≤ ctx.ρmax := hrf_η.trans hη_le
      have h20_r0 : 20 * ctx.rf i ≤ ctx.r₀ := by
        linarith [hrf_ρ.trans (min_le_left _ _), ctx.hreg.r₀_pos]
      calc ctx.μ (Metric.closedBall (ctx.x i) (20 * ctx.rf i))
          ≤ ENNReal.ofReal (ctx.c₂ * ctx.g (20 * ctx.rf i)) :=
            ctx.hreg.measure_closedBall_le (ctx.hx i) (by positivity) h20_r0
        _ ≤ ENNReal.ofReal (ctx.c₂ * (ctx.Cg * ctx.g (ctx.rf i))) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
              (ctx.g_mul_le (by norm_num : (0 : ℝ) < 20) le_rfl hrf_pos hrf_ρ) ctx.hreg.c₂_pos.le)
        _ = ENNReal.ofReal (ctx.c₂ * ctx.Cg) * ENNReal.ofReal (ctx.f (ctx.r i)) := by
            rw [hgrf, ← mul_assoc, ENNReal.ofReal_mul (mul_pos ctx.hreg.c₂_pos ctx.hCg).le]
    calc ctx.μ U = ctx.μ (U ∩ ctx.Ef) := hU_full.symm
      _ ≤ ctx.μ (⋃ i ∈ J, Metric.closedBall (ctx.x i) (20 * ctx.rf i)) := measure_mono hcov_J
      _ ≤ ∑' i : J, ctx.μ (Metric.closedBall (ctx.x i) (20 * ctx.rf i)) := by
          rw [biUnion_eq_iUnion]; exact measure_iUnion_le _
      _ ≤ ∑' i : J, (ENNReal.ofReal (ctx.c₂ * ctx.Cg) * ENNReal.ofReal (ctx.f (ctx.r i))) :=
          tsum_le_tsum hstep
      _ = ENNReal.ofReal (ctx.c₂ * ctx.Cg) * ∑' i : J, ENNReal.ofReal (ctx.f (ctx.r i)) :=
          ENNReal.tsum_mul_left
  have hc2Cg_pos : 0 < ctx.c₂ * ctx.Cg := mul_pos ctx.hreg.c₂_pos ctx.hCg
  have hhalf_pos : 0 < 1 / (2 * ctx.c₂ * ctx.Cg) := div_pos one_pos (by linarith)
  have htarget_lt : ENNReal.ofReal (1 / (2 * ctx.c₂ * ctx.Cg)) * ctx.μ U <
      ∑' i : J, ENNReal.ofReal (ctx.f (ctx.r i)) := by
    have hdiv_le : ENNReal.ofReal (ctx.c₂ * ctx.Cg)⁻¹ * ctx.μ U ≤
        ∑' i : J, ENNReal.ofReal (ctx.f (ctx.r i)) := by
      have hmul := mul_le_mul_of_nonneg_left hU_le_tsum
        (zero_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal (ctx.c₂ * ctx.Cg)⁻¹)
      rw [← mul_assoc, ENNReal.ofReal_inv_of_pos hc2Cg_pos,
        ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hc2Cg_pos).ne' ENNReal.ofReal_ne_top,
        one_mul] at hmul
      rwa [← ENNReal.ofReal_inv_of_pos hc2Cg_pos] at hmul
    refine lt_of_lt_of_le ?_ hdiv_le
    have hlt_real : (1 : ℝ) / (2 * ctx.c₂ * ctx.Cg) < (ctx.c₂ * ctx.Cg)⁻¹ := by
      rw [one_div, inv_lt_inv₀ (by linarith) hc2Cg_pos]; linarith
    rw [mul_comm _ (ctx.μ U), mul_comm _ (ctx.μ U)]
    exact ENNReal.mul_lt_mul_right hU_pos.ne' hU_fin.ne
      ((ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr hc2Cg_pos)).mpr hlt_real)
  rw [tsum_eq_iSup_sum] at htarget_lt
  obtain ⟨F, hF_gt⟩ := lt_iSup_iff.mp htarget_lt
  let G : Finset ℕ := F.map ⟨Subtype.val, Subtype.val_injective⟩
  have hGJ : (G : Set ℕ) ⊆ J := fun i hi ↦ by
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hi) with ⟨j, -, rfl⟩; exact j.property
  have hsum_G_eq : ∑ i ∈ G, ENNReal.ofReal (ctx.f (ctx.r i)) =
      ∑ j ∈ F, ENNReal.ofReal (ctx.f (ctx.r j)) := by
    simp [G]
  have hG_sum_f_ge : (1 / (2 * ctx.c₂ * ctx.Cg)) * (ctx.μ U).toReal ≤
      ∑ i ∈ G, ctx.f (ctx.r i) := by
    have h1 : ENNReal.ofReal ((1 / (2 * ctx.c₂ * ctx.Cg)) * (ctx.μ U).toReal) ≤
        ENNReal.ofReal (∑ i ∈ G, ctx.f (ctx.r i)) := by
      rw [ENNReal.ofReal_mul hhalf_pos.le, ENNReal.ofReal_toReal hU_fin.ne,
        ENNReal.ofReal_sum_of_nonneg fun i _ ↦ (ctx.hf.pos (ctx.hr i)).le, hsum_G_eq]
      exact hF_gt.le
    exact (ENNReal.ofReal_le_ofReal_iff
      (Finset.sum_nonneg fun i _ ↦ (ctx.hf.pos (ctx.hr i)).le)).mp h1
  have hG_ne : G.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hG_sum_f_ge
    have hpos : 0 < (1 / (2 * ctx.c₂ * ctx.Cg)) * (ctx.μ U).toReal :=
      mul_pos hhalf_pos (ENNReal.toReal_pos hU_pos.ne' hU_fin.ne)
    linarith
  have hG_sum_half : ctx.c_round * ctx.g r_L ≤ ∑ i ∈ G, ctx.f (ctx.r i / 2) := by
    have hU_toReal : (ctx.c₁ / (2 * ctx.Cg)) * ctx.g r_L ≤ (ctx.μ U).toReal := by
      have h1 : ENNReal.ofReal ((ctx.c₁ / (2 * ctx.Cg)) * ctx.g r_L) ≤ ctx.μ U := by
        calc ENNReal.ofReal ((ctx.c₁ / (2 * ctx.Cg)) * ctx.g r_L)
            = ENNReal.ofReal (1 / 2) * ENNReal.ofReal (ctx.c₁ / ctx.Cg * ctx.g r_L) := by
              rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
          _ ≤ ENNReal.ofReal (1 / 2) * ctx.μ (Metric.ball c_L (r_L / 2)) := by
              gcongr; exact hB_bounds.1
          _ ≤ ctx.μ U := hU_half
      exact (ENNReal.ofReal_le_iff_le_toReal hU_fin.ne).mp h1
    have hCf_sum : ∑ i ∈ G, ctx.f (ctx.r i) ≤ ctx.Cf * ∑ i ∈ G, ctx.f (ctx.r i / 2) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i hi ↦ ?_
      have hri_ρ : ctx.r i ≤ ctx.ρmax := (hm₁ i (hJI (hGJ hi)).1).2.1
      simpa [show (2 : ℝ) * (ctx.r i / 2) = ctx.r i by ring] using
        ctx.f_mul_le (k := 2) (t := ctx.r i / 2) (by norm_num) (by norm_num)
          (half_pos (ctx.hr i)) (by linarith)
    have hlow : (1 / (2 * ctx.c₂ * ctx.Cg)) * ((ctx.c₁ / (2 * ctx.Cg)) * ctx.g r_L) ≤
        ctx.Cf * ∑ i ∈ G, ctx.f (ctx.r i / 2) :=
      (mul_le_mul_of_nonneg_left hU_toReal hhalf_pos.le).trans (hG_sum_f_ge.trans hCf_sum)
    have halg : ctx.c_round * ctx.g r_L =
        ((1 / (2 * ctx.c₂ * ctx.Cg)) * ((ctx.c₁ / (2 * ctx.Cg)) * ctx.g r_L)) / ctx.Cf := by
      dsimp only [MtpCtx.c_round]; have := ctx.hreg.c₂_pos.ne'; have := ctx.hCg.ne'
      have := ctx.hCf.ne'; field_simp; ring
    rw [halg, div_le_iff₀ ctx.hCf]; linarith
  have hG_sum_upper : ∑ i ∈ G, ENNReal.ofReal (ctx.c₁ * ctx.f (ctx.r i)) ≤
      ctx.μ (Metric.ball c_L (r_L / 2)) := by
    calc ∑ i ∈ G, ENNReal.ofReal (ctx.c₁ * ctx.f (ctx.r i))
        ≤ ∑ i ∈ G, ctx.μ (Metric.closedBall (ctx.x i) (4 * ctx.rf i)) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          obtain ⟨-, -, hrf_η, hle_rf, hgrf, -⟩ := hm₁ i (hJI (hGJ hi)).1
          have hrf_pos : 0 < ctx.rf i := (ctx.hr i).trans_le hle_rf
          have hrf_r0 : ctx.rf i ≤ ctx.r₀ := by
            linarith [hrf_η.trans (hη_le.trans (min_le_left _ _)), ctx.hreg.r₀_pos]
          rw [← hgrf]
          exact (ctx.hreg.le_measure_closedBall (ctx.hx i) hrf_pos hrf_r0).trans
            (measure_mono (Metric.closedBall_subset_closedBall (by linarith)))
      _ = ctx.μ (⋃ i ∈ G, Metric.closedBall (ctx.x i) (4 * ctx.rf i)) :=
          (measure_biUnion_finset (hJ_disj.subset hGJ) fun _ _ ↦ measurableSet_closedBall).symm
      _ ≤ ctx.μ U := measure_mono (iUnion₂_subset fun i hi ↦ (hJI (hGJ hi)).2)
      _ ≤ ctx.μ (Metric.ball c_L (r_L / 2)) := measure_mono hU_sub
  have hG_consume : ctx.μ (⋃ i ∈ G, Metric.closedBall (ctx.x i) (3 * (ctx.r i / 2))) ≤
      ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (s + 2)) * ctx.μ (Metric.ball c_L (r_L / 2)) := by
    have hpiece : ∀ i ∈ G,
        ctx.μ (Metric.closedBall (ctx.x i) (3 * (ctx.r i / 2))) ≤
          ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (s + 2)) * ENNReal.ofReal (ctx.c₁ * ctx.f (ctx.r i)) := by
      intro i hi
      obtain ⟨-, hri_ρ, -, -, -, hrat⟩ := hm₁ i (hJI (hGJ hi)).1
      have h3r_r0 : 3 * ctx.r i ≤ ctx.r₀ := by
        linarith [hri_ρ.trans (min_le_left _ _), ctx.hreg.r₀_pos]
      have h1 : ctx.μ (Metric.closedBall (ctx.x i) (3 * (ctx.r i / 2))) ≤
          ENNReal.ofReal (ctx.c₂ * ctx.Cg * ctx.g (ctx.r i)) :=
        (measure_mono (Metric.closedBall_subset_closedBall (by linarith [ctx.hr i]))).trans <|
          (ctx.hreg.measure_closedBall_le (ctx.hx i) (show 0 < 3 * ctx.r i by linarith [ctx.hr i])
            h3r_r0).trans <|
            ENNReal.ofReal_le_ofReal <| by
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left
                (ctx.g_mul_le (by norm_num : (0 : ℝ) < 3) (by norm_num) (ctx.hr i) hri_ρ)
                ctx.hreg.c₂_pos.le
      have h2 : ctx.c₂ * ctx.Cg * ctx.g (ctx.r i) ≤
          (2 : ℝ)⁻¹ ^ (s + 2) * (ctx.c₁ * ctx.f (ctx.r i)) := by
        have hM : M_rat * ctx.g (ctx.r i) ≤ ctx.f (ctx.r i) :=
          (le_div_iff₀ (hg_dim.pos (ctx.hr i))).mp hrat
        have hmul := mul_le_mul_of_nonneg_left hM
          (show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (s + 2) * ctx.c₁ by have := ctx.hreg.c₁_pos; positivity)
        have hlhs : (2 : ℝ)⁻¹ ^ (s + 2) * ctx.c₁ * (M_rat * ctx.g (ctx.r i)) =
            ctx.c₂ * ctx.Cg * ctx.g (ctx.r i) := by
          dsimp only [M_rat]
          have hc₁ := ctx.hreg.c₁_pos.ne'
          have hpow : ((2 : ℝ) ^ (s + 2)) ≠ 0 := by positivity
          rw [inv_pow]; field_simp [hc₁, hpow]
        linarith
      exact h1.trans ((ENNReal.ofReal_le_ofReal h2).trans_eq
        (ENNReal.ofReal_mul (by positivity)))
    calc ctx.μ (⋃ i ∈ G, Metric.closedBall (ctx.x i) (3 * (ctx.r i / 2)))
        ≤ ∑ i ∈ G, ctx.μ (Metric.closedBall (ctx.x i) (3 * (ctx.r i / 2))) :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ i ∈ G, (ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (s + 2)) *
            ENNReal.ofReal (ctx.c₁ * ctx.f (ctx.r i))) := Finset.sum_le_sum hpiece
      _ = ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (s + 2)) *
            ∑ i ∈ G, ENNReal.ofReal (ctx.c₁ * ctx.f (ctx.r i)) := (Finset.mul_sum _ _ _).symm
      _ ≤ ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (s + 2)) * ctx.μ (Metric.ball c_L (r_L / 2)) := by gcongr
  refine ⟨G, hG_ne, fun i hi ↦ ?_, hJ_disj.subset hGJ, hG_sum_half, hG_consume⟩
  obtain ⟨hi_m, -, hrf_η, hle_rf, hgrf, -⟩ := hm₁ i (hJI (hGJ hi)).1
  exact ⟨hi_m, by linarith [ctx.hr i], hrf_η, hgrf, (hJI (hGJ hi)).2⟩

private lemma sum_inv_two_pow_add_two_le_half (k : ℕ) :
    ∑ s ∈ Finset.range k, (2 : ℝ)⁻¹ ^ (s + 2) ≤ 1 / 2 := by
  have h : ∀ n : ℕ, ∑ s ∈ Finset.range n, (2 : ℝ)⁻¹ ^ (s + 2) = 1 / 2 - (2 : ℝ)⁻¹ ^ (n + 1) := by
    intro n; induction n with
    | zero => norm_num
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  rw [h]; linarith [show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (k + 1) by positivity]

private lemma MtpCtx.exists_rounds (ctx : MtpCtx X) {c_L : X} (hc_L : c_L ∈ ctx.K) {r_L : ℝ}
    (hr_L : 0 < r_L) (hr_L_le : r_L ≤ ctx.ρmax) (m : ℕ) :
    ∀ k : ℕ, ∃ G : Fin k → Finset ℕ,
      (∀ t, (G t).Nonempty) ∧
      (∀ t, ∀ i ∈ G t, m ≤ i ∧ ctx.r i / 2 < ctx.rf i ∧ ctx.rf i ≤ r_L / 4 ∧
        ctx.g (ctx.rf i) = ctx.f (ctx.r i) ∧
        Metric.closedBall (ctx.x i) (4 * ctx.rf i) ⊆ Metric.ball c_L (r_L / 2)) ∧
      (∀ t, (G t : Set ℕ).PairwiseDisjoint (fun i ↦ Metric.closedBall (ctx.x i) (4 * ctx.rf i))) ∧
      (∀ t₁ t₂ : Fin k, t₁ < t₂ → ∀ j ∈ G t₁, ∀ i ∈ G t₂,
        ctx.rf i ≤ (1 / 2) * (ctx.r j / 2) ∧
        Disjoint (Metric.closedBall (ctx.x i) (4 * ctx.rf i))
          (Metric.closedBall (ctx.x j) (3 * (ctx.r j / 2)))) ∧
      (∀ t, ctx.c_round * ctx.g r_L ≤ ∑ i ∈ G t, ctx.f (ctx.r i / 2)) ∧
      ctx.μ (⋃ t : Fin k, ⋃ i ∈ G t, Metric.closedBall (ctx.x i) (3 * (ctx.r i / 2))) ≤
        ENNReal.ofReal (∑ s ∈ Finset.range k, (2 : ℝ)⁻¹ ^ (s + 2)) *
          ctx.μ (Metric.ball c_L (r_L / 2)) := by
  intro k; induction k with
  | zero =>
    refine ⟨Fin.elim0, fun t ↦ t.elim0, fun t ↦ t.elim0, fun t ↦ t.elim0,
      fun t ↦ t.elim0, fun t ↦ t.elim0, ?_⟩
    simp
  | succ k ih =>
    obtain ⟨G, hG_ne, hG_mem, hG_disj, hG_sep, hG_sum, hG_μ⟩ := ih
    let C : Set X := ⋃ t : Fin k, ⋃ i ∈ G t, Metric.closedBall (ctx.x i) (3 * (ctx.r i / 2))
    have hC_closed : IsClosed C := isClosed_iUnion_of_finite fun t ↦
      (G t).finite_toSet.isClosed_biUnion fun _ _ ↦ Metric.isClosed_closedBall
    let U : Set X := Metric.ball c_L (r_L / 2) \ C
    have hU_half : ENNReal.ofReal (1 / 2) * ctx.μ (Metric.ball c_L (r_L / 2)) ≤ ctx.μ U := by
      have hB_fin : ctx.μ (Metric.ball c_L (r_L / 2)) < ⊤ :=
        (ctx.measure_ball_half_bounds hc_L hr_L hr_L_le).2
      have hC_le : ctx.μ C ≤ ENNReal.ofReal (1 / 2) * ctx.μ (Metric.ball c_L (r_L / 2)) :=
        hG_μ.trans (mul_le_mul_of_nonneg_right
          (ENNReal.ofReal_le_ofReal (sum_inv_two_pow_add_two_le_half k)) zero_le)
      have hcov : Metric.ball c_L (r_L / 2) ⊆ U ∪ C := fun y hy ↦ by
        by_cases hyC : y ∈ C <;> [exact Or.inr hyC; exact Or.inl ⟨hy, hyC⟩]
      have hsum : ctx.μ (Metric.ball c_L (r_L / 2)) ≤ ctx.μ U + ctx.μ C :=
        (measure_mono hcov).trans (measure_union_le U C)
      have h2 : ENNReal.ofReal (1 / 2) * ctx.μ (Metric.ball c_L (r_L / 2)) +
          ENNReal.ofReal (1 / 2) * ctx.μ (Metric.ball c_L (r_L / 2)) =
          ctx.μ (Metric.ball c_L (r_L / 2)) := by
        rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num
      have hle' : ENNReal.ofReal (1 / 2) * ctx.μ (Metric.ball c_L (r_L / 2)) +
          ENNReal.ofReal (1 / 2) * ctx.μ (Metric.ball c_L (r_L / 2)) ≤
          ctx.μ U + ENNReal.ofReal (1 / 2) * ctx.μ (Metric.ball c_L (r_L / 2)) :=
        h2.le.trans (hsum.trans (add_le_add_right hC_le _))
      have hfin_half : ENNReal.ofReal (1 / 2) * ctx.μ (Metric.ball c_L (r_L / 2)) ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB_fin.ne
      exact (ENNReal.add_le_add_iff_right hfin_half).mp hle'
    let S_all : Finset ℕ := (Finset.univ : Finset (Fin k)).biUnion G
    let η : ℝ := if hne : S_all.Nonempty
      then min (r_L / 4) (S_all.inf' hne fun j ↦ (1 / 2) * (ctx.r j / 2))
      else r_L / 4
    have hη_pos : 0 < η := by
      dsimp only [η]; split_ifs with hne
      · refine lt_min (by positivity) ((Finset.lt_inf'_iff hne).mpr fun j _ ↦ by
          have := ctx.hr j; positivity)
      · positivity
    have hη_le_q : η ≤ r_L / 4 := by
      dsimp only [η]; split_ifs <;> [exact min_le_left _ _; exact le_rfl]
    have hη_sep : ∀ t : Fin k, ∀ j ∈ G t, η ≤ (1 / 2) * (ctx.r j / 2) := fun t j hj ↦ by
      have hmem : j ∈ S_all := Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, hj⟩
      have hne : S_all.Nonempty := ⟨j, hmem⟩
      simp only [η, hne, ↓reduceDIte]
      exact (min_le_right _ _).trans (Finset.inf'_le (f := fun j ↦ (1 / 2) * (ctx.r j / 2)) hmem)
    obtain ⟨G_new, hGn_ne, hGn_mem, hGn_disj, hGn_sum, hGn_μ⟩ :=
      ctx.exists_vitali_round hc_L hr_L hr_L_le (Metric.isOpen_ball.sdiff hC_closed) sdiff_subset
        hU_half m hη_pos (by linarith) k
    let G' : Fin (k + 1) → Finset ℕ := Fin.snoc G G_new
    refine ⟨G', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t; refine Fin.lastCases ?_ (fun s ↦ ?_) t <;> simp [G', hGn_ne, hG_ne]
    · intro t i
      refine Fin.lastCases (fun hi ↦ ?_) (fun s hi ↦ ?_) t
      · simp only [G', Fin.snoc_last] at hi
        obtain ⟨h1, h2, h3, h4, h5⟩ := hGn_mem i hi
        exact ⟨h1, h2, h3.trans hη_le_q, h4, h5.trans sdiff_subset⟩
      · simp only [G', Fin.snoc_castSucc] at hi; exact hG_mem s i hi
    · intro t; refine Fin.lastCases ?_ (fun s ↦ ?_) t <;> simp [G', hGn_disj, hG_disj]
    · intro t₁ t₂
      refine Fin.lastCases ?_ (fun s₂ ↦ ?_) t₂
      · refine Fin.lastCases (fun h ↦ False.elim (lt_irrefl _ h)) (fun s₁ _ j hj i hi ↦ ?_) t₁
        simp only [G', Fin.snoc_castSucc] at hj
        simp only [G', Fin.snoc_last] at hi
        obtain ⟨-, -, h3, -, h5⟩ := hGn_mem i hi
        refine ⟨h3.trans (hη_sep s₁ j hj), Set.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_⟩
        exact (h5 hw₁).2 (mem_iUnion.mpr ⟨s₁, mem_iUnion₂.mpr ⟨j, hj, hw₂⟩⟩)
      · refine Fin.lastCases (fun h ↦ False.elim ((Fin.castSucc_lt_last s₂).not_gt h))
          (fun s₁ hlt j hj i hi ↦ ?_) t₁
        simp only [G', Fin.snoc_castSucc] at hj hi
        exact hG_sep s₁ s₂ (Fin.castSucc_lt_castSucc_iff.mp hlt) j hj i hi
    · intro t; refine Fin.lastCases ?_ (fun s ↦ ?_) t <;> simp [G', hGn_sum, hG_sum]
    · have hunion : (⋃ t : Fin (k + 1), ⋃ i ∈ G' t,
          Metric.closedBall (ctx.x i) (3 * (ctx.r i / 2))) =
          C ∪ ⋃ i ∈ G_new, Metric.closedBall (ctx.x i) (3 * (ctx.r i / 2)) := by
        ext y; simp only [C, G', mem_union, mem_iUnion]
        constructor
        · rintro ⟨t, i, hi, hy⟩
          revert hi
          refine Fin.lastCases (fun hi ↦ ?_) (fun s hi ↦ ?_) t
          · simp only [Fin.snoc_last] at hi; exact Or.inr ⟨i, hi, hy⟩
          · simp only [Fin.snoc_castSucc] at hi; exact Or.inl ⟨s, i, hi, hy⟩
        · rintro (⟨s, i, hi, hy⟩ | ⟨i, hi, hy⟩)
          · exact ⟨s.castSucc, i, by simpa using hi, hy⟩
          · exact ⟨Fin.last k, i, by simpa using hi, hy⟩
      rw [hunion, Finset.sum_range_succ,
        ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity), add_mul]
      exact (measure_union_le _ _).trans (add_le_add hG_μ hGn_μ)

private lemma MtpCtx.exists_children_step (ctx : MtpCtx X) (L : MtpNode X) (hL_K : L.center ∈ ctx.K)
    (hL_pos : 0 < L.rad) (hL_le : L.rad ≤ ctx.ρmax) (hL_wpos : 0 < L.weight) {A : ℝ} (hA : 0 < A)
    (hL_wle : L.weight ≤ A * ctx.f L.rad) (m : ℕ) :
    ∃ children : List (MtpNode X),
      children ≠ [] ∧
      (∀ c ∈ children, c.center ∈ ctx.K ∧ 0 < c.rad ∧ c.rad ≤ L.rad / 4 ∧
        0 < c.weight ∧ c.weight ≤ A * ctx.f c.rad ∧
        Metric.closedBall c.center c.rad ⊆ Metric.closedBall L.center L.rad ∧
        ∃ i ≥ m, Metric.closedBall c.center c.rad ⊆ Metric.ball (ctx.x i) (ctx.r i)) ∧
      (children.map (·.weight)).sum = L.weight ∧
      children.Pairwise (fun c₁ c₂ ↦
        Disjoint (Metric.closedBall c₁.center (3 * c₁.rad))
          (Metric.closedBall c₂.center (3 * c₂.rad))) ∧
      (∀ (y : X) (ρ : ℝ) (S : List (MtpNode X)), 0 < ρ → ρ < L.rad → S.Sublist children →
        2 ≤ S.length →
        (∀ c ∈ S, (Metric.closedBall c.center c.rad ∩ Metric.ball y ρ).Nonempty) →
        (S.map (·.weight)).sum ≤ A * ctx.C_ball * ctx.f ρ) := by
  classical
  have hg_dim := ctx.hg.isDimensionFunction
  let T : ℕ := Nat.ceil (ctx.f L.rad / (ctx.c_round * ctx.g L.rad))
  have hT_pos : 0 < T := Nat.ceil_pos.mpr
    (div_pos (ctx.hf.pos hL_pos) (mul_pos ctx.c_round_pos (hg_dim.pos hL_pos)))
  have hT_ge : ctx.f L.rad ≤ (T : ℝ) * (ctx.c_round * ctx.g L.rad) :=
    (div_le_iff₀ (mul_pos ctx.c_round_pos (hg_dim.pos hL_pos))).mp (Nat.le_ceil _)
  have hT_le : (T : ℝ) ≤ (ctx.c_round⁻¹ + 1) * (ctx.f L.rad / ctx.g L.rad) := by
    have hlt : (T : ℝ) < ctx.f L.rad / (ctx.c_round * ctx.g L.rad) + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (ctx.hf.pos hL_pos).le
        (mul_pos ctx.c_round_pos (hg_dim.pos hL_pos)).le)
    have hge1 : 1 ≤ ctx.f L.rad / ctx.g L.rad :=
      (one_le_div (hg_dim.pos hL_pos)).mpr (ctx.g_le_f hL_pos hL_le)
    have heq : ctx.f L.rad / (ctx.c_round * ctx.g L.rad) =
        ctx.c_round⁻¹ * (ctx.f L.rad / ctx.g L.rad) := by ring
    linarith
  obtain ⟨G, hG_ne, hG_mem, hG_disj, hG_sep, hG_sum, -⟩ :=
    ctx.exists_rounds hL_K hL_pos hL_le m T
  let S_tot : ℝ := ∑ t : Fin T, ∑ i ∈ G t, ctx.f (ctx.r i / 2)
  have hS_ge : ctx.f L.rad ≤ S_tot := by
    have h1 : (T : ℝ) * (ctx.c_round * ctx.g L.rad) ≤ S_tot := by
      calc (T : ℝ) * (ctx.c_round * ctx.g L.rad)
          = ∑ _t : Fin T, (ctx.c_round * ctx.g L.rad) := by simp
        _ ≤ ∑ t : Fin T, ∑ i ∈ G t, ctx.f (ctx.r i / 2) := Finset.sum_le_sum fun t _ ↦ hG_sum t
    exact hT_ge.trans h1
  have hS_pos : 0 < S_tot := (ctx.hf.pos hL_pos).trans_le hS_ge
  let mkNode : ℕ → MtpNode X := fun i ↦
    ⟨ctx.x i, ctx.r i / 2, (ctx.f (ctx.r i / 2) / S_tot) * L.weight⟩
  let children : List (MtpNode X) :=
    (List.finRange T).flatMap fun t ↦ (G t).toList.map mkNode
  have hmem_ch : ∀ c ∈ children, ∃ t : Fin T, ∃ i ∈ G t, c = mkNode i := by
    intro c hc; simp only [children, List.mem_flatMap, List.mem_map, Finset.mem_toList] at hc
    obtain ⟨t, -, i, hi, rfl⟩ := hc; exact ⟨t, i, hi, rfl⟩
  have hdisj_3 : ∀ t₁ t₂ : Fin T, ∀ i₁ ∈ G t₁, ∀ i₂ ∈ G t₂,
      (t₁ ≠ t₂ ∨ i₁ ≠ i₂) →
      Disjoint (Metric.closedBall (ctx.x i₁) (3 * (ctx.r i₁ / 2)))
        (Metric.closedBall (ctx.x i₂) (3 * (ctx.r i₂ / 2))) := by
    intro t₁ t₂ i₁ hi₁ i₂ hi₂ hne
    have hsub : ∀ t, ∀ i ∈ G t, Metric.closedBall (ctx.x i) (3 * (ctx.r i / 2)) ⊆
        Metric.closedBall (ctx.x i) (4 * ctx.rf i) := fun t i hi ↦
      Metric.closedBall_subset_closedBall (by linarith [(hG_mem t i hi).2.1, ctx.hr i])
    rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
    · exact ((hG_sep t₁ t₂ hlt i₁ hi₁ i₂ hi₂).2.mono_left (hsub t₂ i₂ hi₂)).symm
    · exact (hG_disj t₁ hi₁ hi₂ (hne.resolve_left (not_not.mpr rfl))).mono
        (hsub t₁ i₁ hi₁) (hsub t₁ i₂ hi₂)
    · exact (hG_sep t₂ t₁ hgt i₂ hi₂ i₁ hi₁).2.mono_left (hsub t₁ i₁ hi₁)
  have hpw_ch : children.Pairwise (fun c₁ c₂ ↦
      Disjoint (Metric.closedBall c₁.center (3 * c₁.rad))
        (Metric.closedBall c₂.center (3 * c₂.rad))) := by
    rw [List.pairwise_flatMap]
    refine ⟨fun t _ ↦ ?_, ?_⟩
    · rw [List.pairwise_map]
      exact (G t).nodup_toList.imp_of_mem fun {i₁ i₂} hi₁ hi₂ hne ↦
        hdisj_3 t t i₁ (Finset.mem_toList.mp hi₁) i₂ (Finset.mem_toList.mp hi₂) (Or.inr hne)
    · refine (List.nodup_finRange T).imp fun {t₁ t₂} hne c₁ hc₁ c₂ hc₂ ↦ ?_
      simp only [List.mem_map, Finset.mem_toList] at hc₁ hc₂
      obtain ⟨i₁, hi₁, rfl⟩ := hc₁; obtain ⟨i₂, hi₂, rfl⟩ := hc₂
      exact hdisj_3 t₁ t₂ i₁ hi₁ i₂ hi₂ (Or.inl hne)
  have hprops : ∀ c ∈ children, c.center ∈ ctx.K ∧ 0 < c.rad ∧ c.rad ≤ L.rad / 4 ∧
      0 < c.weight ∧ c.weight ≤ A * ctx.f c.rad ∧
      Metric.closedBall c.center c.rad ⊆ Metric.closedBall L.center L.rad ∧
      ∃ i ≥ m, Metric.closedBall c.center c.rad ⊆ Metric.ball (ctx.x i) (ctx.r i) := by
    intro c hc
    obtain ⟨t, i, hi, rfl⟩ := hmem_ch c hc
    obtain ⟨him, hrf_gt, hrf_le, -, hsubU⟩ := hG_mem t i hi
    have hsubB : Metric.closedBall (ctx.x i) (ctx.r i / 2) ⊆ Metric.closedBall L.center L.rad :=
      (Metric.closedBall_subset_closedBall (by linarith [ctx.hr i])).trans
        (hsubU.trans (Metric.ball_subset_closedBall.trans
          (Metric.closedBall_subset_closedBall (by linarith))))
    have hw_le : (ctx.f (ctx.r i / 2) / S_tot) * L.weight ≤ A * ctx.f (ctx.r i / 2) := by
      have h1 : L.weight / S_tot ≤ A := by
        rw [div_le_iff₀ hS_pos]
        exact hL_wle.trans (mul_le_mul_of_nonneg_left hS_ge hA.le)
      calc (ctx.f (ctx.r i / 2) / S_tot) * L.weight
          = (L.weight / S_tot) * ctx.f (ctx.r i / 2) := by ring
        _ ≤ A * ctx.f (ctx.r i / 2) :=
            mul_le_mul_of_nonneg_right h1 (ctx.hf.pos (half_pos (ctx.hr i))).le
    dsimp only [mkNode]
    exact ⟨ctx.hx i, half_pos (ctx.hr i), by linarith,
      mul_pos (div_pos (ctx.hf.pos (half_pos (ctx.hr i))) hS_pos) hL_wpos, hw_le, hsubB,
      i, him, Metric.closedBall_subset_ball (by linarith [ctx.hr i])⟩
  refine ⟨children, ?_, hprops, ?_, hpw_ch, ?_⟩
  · obtain ⟨i₀, hi₀⟩ := hG_ne ⟨0, hT_pos⟩
    intro hemp
    have hmem : mkNode i₀ ∈ children := by
      simp only [children, List.mem_flatMap, List.mem_map, Finset.mem_toList]
      exact ⟨⟨0, hT_pos⟩, List.mem_finRange _, i₀, hi₀, rfl⟩
    rw [hemp] at hmem; exact List.not_mem_nil hmem
  · have hsum_map : (children.map (·.weight)).sum =
        ∑ t : Fin T, ∑ i ∈ G t, ((ctx.f (ctx.r i / 2) / S_tot) * L.weight) := by
      simp only [children, List.map_flatMap, list_sum_flatMap, List.map_map, Function.comp_def,
        mkNode]
      rw [← Fin.sum_univ_def]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Finset.sum_eq_multiset_sum, ← Finset.coe_toList, Multiset.map_coe, Multiset.sum_coe]
    rw [hsum_map]
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, ← Finset.sum_mul]
    exact mul_div_cancel_left₀ L.weight hS_pos.ne'
  · intro y ρ S hρ hρ_lt hS_sub hS_len hS_meet
    let p : MtpNode X → Bool := fun c ↦
      decide ((Metric.closedBall c.center c.rad ∩ Metric.ball y ρ).Nonempty)
    let filt := children.filter p
    have hS_filt : S.Sublist filt :=
      list_sublist_filter_of_forall hS_sub fun c hc ↦ decide_eq_true (hS_meet c hc)
    have hlen2 : 2 ≤ filt.length := hS_len.trans hS_filt.length_le
    have hS_le_filt : (S.map (·.weight)).sum ≤ (filt.map (·.weight)).sum :=
      list_sum_map_le_of_sublist hS_filt fun c hc ↦
        (hprops c (List.mem_of_mem_filter hc)).2.2.2.1.le
    refine hS_le_filt.trans ?_
    -- Since `filt.length ≥ 2`, every child `(t, i)` meeting `ball y ρ` satisfies `r i / 2 ≤ ρ`.
    have hrad_le_ρ : ∀ t : Fin T, ∀ i ∈ G t,
        (Metric.closedBall (ctx.x i) (ctx.r i / 2) ∩ Metric.ball y ρ).Nonempty →
        ctx.r i / 2 ≤ ρ := by
      intro t i hi ⟨w, hwB, hwV⟩
      by_contra hgt; push Not at hgt
      have hV_sub : Metric.ball y ρ ⊆ Metric.closedBall (ctx.x i) (3 * (ctx.r i / 2)) :=
        fun u hu ↦ Metric.mem_closedBall.mpr <| by
          rw [Metric.mem_ball] at hu hwV; rw [Metric.mem_closedBall] at hwB
          have h1 := dist_triangle u y (ctx.x i)
          have h2 := dist_triangle y w (ctx.x i); rw [dist_comm y w] at h2; linarith
      have h2ex : ∃ t' : Fin T, ∃ i' ∈ G t', (t ≠ t' ∨ i ≠ i') ∧
          (Metric.closedBall (ctx.x i') (ctx.r i' / 2) ∩ Metric.ball y ρ).Nonempty := by
        have hnodup_p : filt.Pairwise (fun c₁ c₂ ↦
            Disjoint (Metric.closedBall c₁.center (3 * c₁.rad))
              (Metric.closedBall c₂.center (3 * c₂.rad))) := List.Pairwise.filter p hpw_ch
        cases hfilt : filt with
        | nil => rw [hfilt] at hlen2; norm_num at hlen2
        | cons c₁ rest =>
          cases rest with
          | nil => rw [hfilt] at hlen2; norm_num at hlen2
          | cons c₂ rest' =>
            have hc₁_mem : c₁ ∈ children.filter p := by
              change c₁ ∈ filt; rw [hfilt]; exact List.mem_cons_self ..
            have hc₂_mem : c₂ ∈ children.filter p := by
              change c₂ ∈ filt; rw [hfilt]; exact List.mem_cons_of_mem c₁ (List.mem_cons_self ..)
            have hc₁_p : (Metric.closedBall c₁.center c₁.rad ∩ Metric.ball y ρ).Nonempty :=
              of_decide_eq_true (List.mem_filter.mp hc₁_mem).2
            have hc₂_p : (Metric.closedBall c₂.center c₂.rad ∩ Metric.ball y ρ).Nonempty :=
              of_decide_eq_true (List.mem_filter.mp hc₂_mem).2
            have hc₁_d : Disjoint (Metric.closedBall c₁.center (3 * c₁.rad))
                (Metric.closedBall c₂.center (3 * c₂.rad)) := by
              rw [hfilt] at hnodup_p
              exact (List.pairwise_cons.mp hnodup_p).1 c₂ (List.mem_cons_self ..)
            obtain ⟨t₁, i₁, hi₁, rfl⟩ := hmem_ch c₁ (List.mem_of_mem_filter hc₁_mem)
            obtain ⟨t₂, i₂, hi₂, rfl⟩ := hmem_ch c₂ (List.mem_of_mem_filter hc₂_mem)
            have hne12 : t₁ ≠ t₂ ∨ i₁ ≠ i₂ := by
              by_contra heq; push Not at heq; rcases heq with ⟨rfl, rfl⟩
              dsimp only [mkNode] at hc₁_d
              exact Set.disjoint_left.mp hc₁_d
                (Metric.mem_closedBall_self (by linarith [ctx.hr i₁]))
                (Metric.mem_closedBall_self (by linarith [ctx.hr i₁]))
            by_cases h1 : t = t₁ ∧ i = i₁
            · exact ⟨t₂, i₂, hi₂, h1.1.symm ▸ h1.2.symm ▸ hne12, hc₂_p⟩
            · exact ⟨t₁, i₁, hi₁, not_and_or.mp h1, hc₁_p⟩
      obtain ⟨t', i', hi', hne', ⟨u, huB, huV⟩⟩ := h2ex
      exact Set.disjoint_left.mp (hdisj_3 t t' i hi i' hi' hne') (hV_sub huV)
        (Metric.closedBall_subset_closedBall (by linarith [ctx.hr i']) huB)
    let St : Fin T → Finset ℕ := fun t ↦
      (G t).filter fun i ↦ (Metric.closedBall (ctx.x i) (ctx.r i / 2) ∩ Metric.ball y ρ).Nonempty
    have hfilt_sum : (filt.map (·.weight)).sum =
        (L.weight / S_tot) * ∑ t : Fin T, ∑ i ∈ St t, ctx.f (ctx.r i / 2) := by
      have h1 : (filt.map (·.weight)).sum =
          ∑ t : Fin T, ∑ i ∈ St t, ((ctx.f (ctx.r i / 2) / S_tot) * L.weight) := by
        simp only [filt, children, List.filter_flatMap, List.map_flatMap, list_sum_flatMap,
          List.filter_map, List.map_map, Function.comp_def]
        rw [← Fin.sum_univ_def]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        have hperm : ((G t).toList.filter (fun i ↦ p (mkNode i))).Perm (St t).toList := by
          refine (List.perm_ext_iff_of_nodup ((G t).nodup_toList.filter _)
            (St t).nodup_toList).mpr fun i ↦ ?_
          simp only [List.mem_filter, Finset.mem_toList, St, Finset.mem_filter, p, mkNode,
            decide_eq_true_eq]
        rw [Finset.sum_eq_multiset_sum, ← Finset.coe_toList, Multiset.map_coe, Multiset.sum_coe]
        exact (hperm.map _).sum_eq
      rw [h1]; simp_rw [show ∀ a : ℝ, a / S_tot * L.weight = (L.weight / S_tot) * a by
        intro a; ring, ← Finset.mul_sum]
    let StBig : Fin T → Finset ℕ := fun t ↦ (St t).filter fun i ↦ ρ < ctx.rf i
    let StSmall : Fin T → Finset ℕ := fun t ↦ (St t).filter fun i ↦ ¬ (ρ < ctx.rf i)
    have hsplit : ∀ t : Fin T, ∑ i ∈ St t, ctx.f (ctx.r i / 2) =
        ∑ i ∈ StBig t, ctx.f (ctx.r i / 2) + ∑ i ∈ StSmall t, ctx.f (ctx.r i / 2) := fun t ↦
      (Finset.sum_filter_add_sum_filter_not (St t) (fun i ↦ ρ < ctx.rf i) _).symm
    have hbig_uniq : ∀ t₁ t₂ : Fin T, ∀ i₁ ∈ StBig t₁, ∀ i₂ ∈ StBig t₂, t₁ = t₂ ∧ i₁ = i₂ := by
      intro t₁ t₂ i₁ hi₁ i₂ hi₂
      simp only [StBig, St, Finset.mem_filter] at hi₁ hi₂
      rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
      · exfalso
        have hsep := (hG_sep t₁ t₂ hlt i₁ hi₁.1.1 i₂ hi₂.1.1).1
        have hle1 := hrad_le_ρ t₁ i₁ hi₁.1.1 hi₁.1.2
        linarith [hi₂.2, ctx.hr i₁]
      · refine ⟨rfl, ?_⟩
        by_contra hne
        obtain ⟨w₁, hw₁B, hw₁V⟩ := hi₁.1.2
        obtain ⟨w₂, hw₂B, hw₂V⟩ := hi₂.1.2
        have hle1 := hrad_le_ρ t₁ i₁ hi₁.1.1 hi₁.1.2
        have hle2 := hrad_le_ρ t₁ i₂ hi₂.1.1 hi₂.1.2
        have hdist : dist (ctx.x i₁) (ctx.x i₂) < 4 * ρ := by
          rw [Metric.mem_closedBall] at hw₁B hw₂B; rw [Metric.mem_ball] at hw₁V hw₂V
          have h1 := dist_triangle (ctx.x i₁) w₁ y
          have h2 := dist_triangle y w₂ (ctx.x i₂)
          have h3 := dist_triangle (ctx.x i₁) y (ctx.x i₂)
          rw [dist_comm (ctx.x i₁) w₁] at h1; rw [dist_comm y w₂] at h2; linarith
        have hdisj_t := hG_disj t₁ hi₁.1.1 hi₂.1.1 hne
        rcases le_total (ctx.rf i₁) (ctx.rf i₂) with hrf_le | hrf_ge
        · exact Set.disjoint_left.mp hdisj_t
            (Metric.mem_closedBall_self (by linarith [hi₁.2]))
            (Metric.mem_closedBall.mpr (by linarith [hi₁.2]))
        · exact Set.disjoint_left.mp hdisj_t
            (Metric.mem_closedBall.mpr (by rw [dist_comm]; linarith [hi₂.2]))
            (Metric.mem_closedBall_self (by linarith [hi₂.2]))
      · exfalso
        have hsep := (hG_sep t₂ t₁ hgt i₂ hi₂.1.1 i₁ hi₁.1.1).1
        have hle2 := hrad_le_ρ t₂ i₂ hi₂.1.1 hi₂.1.2
        linarith [hi₁.2, ctx.hr i₂]
    have hbig_sum : ∑ t : Fin T, ∑ i ∈ StBig t, ctx.f (ctx.r i / 2) ≤ ctx.f ρ := by
      by_cases hex : ∃ t : Fin T, (StBig t).Nonempty
      · obtain ⟨t₀, i₀, hi₀⟩ := hex
        have hsum_eq : ∑ t : Fin T, ∑ i ∈ StBig t, ctx.f (ctx.r i / 2) =
            ctx.f (ctx.r i₀ / 2) := by
          rw [Finset.sum_eq_single t₀]
          · rw [Finset.sum_eq_single i₀]
            · intro i hi hne; exact False.elim (hne (hbig_uniq t₀ t₀ i hi i₀ hi₀).2)
            · intro hnot; exact False.elim (hnot hi₀)
          · intro t _ hne
            refine Finset.sum_eq_zero fun i hi ↦ False.elim (hne (hbig_uniq t t₀ i hi i₀ hi₀).1)
          · intro hnot; exact False.elim (hnot (Finset.mem_univ t₀))
        rw [hsum_eq]
        simp only [StBig, St, Finset.mem_filter] at hi₀
        exact ctx.hf.monotoneOn (mem_Ioi.mpr (half_pos (ctx.hr i₀))) (mem_Ioi.mpr hρ)
          (hrad_le_ρ t₀ i₀ hi₀.1.1 hi₀.1.2)
      · push Not at hex
        have h0 : ∑ t : Fin T, ∑ i ∈ StBig t, ctx.f (ctx.r i / 2) = 0 :=
          Finset.sum_eq_zero fun t _ ↦ by rw [hex t, Finset.sum_empty]
        rw [h0]; exact (ctx.hf.pos hρ).le
    have hsmall_round : ∀ t : Fin T,
        ∑ i ∈ StSmall t, ctx.f (ctx.r i / 2) ≤ (ctx.c₂ * ctx.Cg / ctx.c₁) * ctx.g ρ := by
      intro t
      rcases (StSmall t).eq_empty_or_nonempty with hemp | ⟨i₀, hi₀⟩
      · rw [hemp, Finset.sum_empty]
        have := ctx.hreg.c₁_pos; have := ctx.hreg.c₂_pos; have := ctx.hCg
        have := hg_dim.pos hρ; positivity
      have hi₀_G : i₀ ∈ G t := (Finset.mem_filter.mp (Finset.mem_filter.mp hi₀).1).1
      have hi₀_meet := (Finset.mem_filter.mp (Finset.mem_filter.mp hi₀).1).2
      have hi₀_rad : ctx.r i₀ / 2 ≤ ρ := hrad_le_ρ t i₀ hi₀_G hi₀_meet
      obtain ⟨w₀, hw₀B, hw₀V⟩ := hi₀_meet
      have hsub_5ρ : ∀ i ∈ StSmall t,
          Metric.closedBall (ctx.x i) (ctx.rf i) ⊆ Metric.closedBall (ctx.x i₀) (5 * ρ) := by
        intro i hi u hu
        simp only [StSmall, St, Finset.mem_filter, not_lt] at hi
        obtain ⟨w, hwB, hwV⟩ := hi.1.2
        have hle_i := hrad_le_ρ t i hi.1.1 hi.1.2
        rw [Metric.mem_closedBall] at hu hwB hw₀B ⊢; rw [Metric.mem_ball] at hwV hw₀V
        have h1 := dist_triangle u (ctx.x i) w
        have h2 := dist_triangle u w y
        have h3 := dist_triangle u y w₀
        have h4 := dist_triangle u w₀ (ctx.x i₀)
        rw [dist_comm (ctx.x i) w] at h1; rw [dist_comm y w₀] at h3; linarith
      have hdisj_small : (StSmall t : Set ℕ).PairwiseDisjoint
          (fun i ↦ Metric.closedBall (ctx.x i) (ctx.rf i)) := by
        intro i hi j hj hij
        have hiG : i ∈ G t := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1
        have hjG : j ∈ G t := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1
        exact (hG_disj t hiG hjG hij).mono
          (Metric.closedBall_subset_closedBall (by linarith [(hG_mem t i hiG).2.1, ctx.hr i]))
          (Metric.closedBall_subset_closedBall (by linarith [(hG_mem t j hjG).2.1, ctx.hr j]))
      have h5ρ_r0 : 5 * ρ ≤ ctx.r₀ := by
        linarith [hρ_lt.le.trans (hL_le.trans (min_le_left _ _)), ctx.hreg.r₀_pos]
      have hμ_le : ∑ i ∈ StSmall t, ENNReal.ofReal (ctx.c₁ * ctx.f (ctx.r i / 2)) ≤
          ENNReal.ofReal (ctx.c₂ * ctx.Cg * ctx.g ρ) := by
        calc ∑ i ∈ StSmall t, ENNReal.ofReal (ctx.c₁ * ctx.f (ctx.r i / 2))
            ≤ ∑ i ∈ StSmall t, ENNReal.ofReal (ctx.c₁ * ctx.f (ctx.r i)) :=
              Finset.sum_le_sum fun i _ ↦ ENNReal.ofReal_le_ofReal
                (mul_le_mul_of_nonneg_left (ctx.hf.monotoneOn (mem_Ioi.mpr (half_pos (ctx.hr i)))
                  (mem_Ioi.mpr (ctx.hr i)) (by linarith [ctx.hr i])) ctx.hreg.c₁_pos.le)
          _ ≤ ∑ i ∈ StSmall t, ctx.μ (Metric.closedBall (ctx.x i) (ctx.rf i)) := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              have hiG : i ∈ G t := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1
              obtain ⟨-, hrf_gt, hrf_le, hgrf, -⟩ := hG_mem t i hiG
              have hrf_r0 : ctx.rf i ≤ ctx.r₀ := by
                linarith [hrf_le, hL_le.trans (min_le_left _ _), ctx.hreg.r₀_pos]
              rw [← hgrf]
              exact ctx.hreg.le_measure_closedBall (ctx.hx i) (by linarith [ctx.hr i]) hrf_r0
          _ = ctx.μ (⋃ i ∈ StSmall t, Metric.closedBall (ctx.x i) (ctx.rf i)) :=
              (measure_biUnion_finset hdisj_small fun _ _ ↦ measurableSet_closedBall).symm
          _ ≤ ctx.μ (Metric.closedBall (ctx.x i₀) (5 * ρ)) :=
              measure_mono (iUnion₂_subset hsub_5ρ)
          _ ≤ ENNReal.ofReal (ctx.c₂ * ctx.g (5 * ρ)) :=
              ctx.hreg.measure_closedBall_le (ctx.hx i₀) (by positivity) h5ρ_r0
          _ ≤ ENNReal.ofReal (ctx.c₂ * ctx.Cg * ctx.g ρ) :=
              ENNReal.ofReal_le_ofReal <| by
                rw [mul_assoc]
                exact mul_le_mul_of_nonneg_left
                  (ctx.g_mul_le (by norm_num : (0 : ℝ) < 5) (by norm_num) hρ
                    (hρ_lt.le.trans hL_le)) ctx.hreg.c₂_pos.le
      rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦
        mul_nonneg ctx.hreg.c₁_pos.le (ctx.hf.pos (half_pos (ctx.hr i))).le,
        ← Finset.mul_sum] at hμ_le
      have hreal := (ENNReal.ofReal_le_ofReal_iff (by
        have := ctx.hreg.c₂_pos; have := ctx.hCg; have := hg_dim.pos hρ; positivity)).mp hμ_le
      rw [div_mul_eq_mul_div, le_div_iff₀ ctx.hreg.c₁_pos]; linarith
    have hsmall_sum : ∑ t : Fin T, ∑ i ∈ StSmall t, ctx.f (ctx.r i / 2) ≤
        (ctx.c_round⁻¹ + 1) * (ctx.c₂ * ctx.Cg / ctx.c₁) * ctx.f ρ := by
      have h1 : ∑ t : Fin T, ∑ i ∈ StSmall t, ctx.f (ctx.r i / 2) ≤
          (T : ℝ) * ((ctx.c₂ * ctx.Cg / ctx.c₁) * ctx.g ρ) := by
        calc ∑ t : Fin T, ∑ i ∈ StSmall t, ctx.f (ctx.r i / 2)
            ≤ ∑ _t : Fin T, ((ctx.c₂ * ctx.Cg / ctx.c₁) * ctx.g ρ) :=
              Finset.sum_le_sum fun t _ ↦ hsmall_round t
          _ = (T : ℝ) * ((ctx.c₂ * ctx.Cg / ctx.c₁) * ctx.g ρ) := by simp
      have hanti_step : (ctx.f L.rad / ctx.g L.rad) * ctx.g ρ ≤ ctx.f ρ := by
        have h : ctx.f L.rad / ctx.g L.rad ≤ ctx.f ρ / ctx.g ρ :=
          ctx.hanti (mem_Ioi.mpr hρ) (mem_Ioi.mpr hL_pos) hρ_lt.le
        have hmul := mul_le_mul_of_nonneg_right h (hg_dim.pos hρ).le
        rwa [div_mul_cancel₀ _ (hg_dim.pos hρ).ne'] at hmul
      have hC_nn : 0 ≤ ctx.c₂ * ctx.Cg / ctx.c₁ := by
        have := ctx.hreg.c₁_pos; have := ctx.hreg.c₂_pos; have := ctx.hCg; positivity
      have h2 : (T : ℝ) * ((ctx.c₂ * ctx.Cg / ctx.c₁) * ctx.g ρ) ≤
          (ctx.c_round⁻¹ + 1) * (ctx.c₂ * ctx.Cg / ctx.c₁) * ctx.f ρ := by
        calc (T : ℝ) * ((ctx.c₂ * ctx.Cg / ctx.c₁) * ctx.g ρ)
            ≤ ((ctx.c_round⁻¹ + 1) * (ctx.f L.rad / ctx.g L.rad)) *
                ((ctx.c₂ * ctx.Cg / ctx.c₁) * ctx.g ρ) :=
              mul_le_mul_of_nonneg_right hT_le (mul_nonneg hC_nn (hg_dim.pos hρ).le)
          _ = (ctx.c_round⁻¹ + 1) * (ctx.c₂ * ctx.Cg / ctx.c₁) *
                ((ctx.f L.rad / ctx.g L.rad) * ctx.g ρ) := by ring
          _ ≤ (ctx.c_round⁻¹ + 1) * (ctx.c₂ * ctx.Cg / ctx.c₁) * ctx.f ρ :=
              mul_le_mul_of_nonneg_left hanti_step
                (mul_nonneg (by have := ctx.c_round_pos; positivity) hC_nn)
      exact h1.trans h2
    have htotal : ∑ t : Fin T, ∑ i ∈ St t, ctx.f (ctx.r i / 2) ≤ ctx.C_ball * ctx.f ρ := by
      simp_rw [hsplit, Finset.sum_add_distrib]
      dsimp only [MtpCtx.C_ball]; linarith
    have hratio_le_A : L.weight / S_tot ≤ A := by
      rw [div_le_iff₀ hS_pos]
      exact hL_wle.trans (mul_le_mul_of_nonneg_left hS_ge hA.le)
    rw [hfilt_sum]
    calc (L.weight / S_tot) * ∑ t : Fin T, ∑ i ∈ St t, ctx.f (ctx.r i / 2)
        ≤ (L.weight / S_tot) * (ctx.C_ball * ctx.f ρ) :=
          mul_le_mul_of_nonneg_left htotal (div_pos hL_wpos hS_pos).le
      _ ≤ A * (ctx.C_ball * ctx.f ρ) :=
          mul_le_mul_of_nonneg_right hratio_le_A (mul_pos ctx.C_ball_pos (ctx.hf.pos hρ)).le
      _ = A * ctx.C_ball * ctx.f ρ := by ring

end MtpCtxLemmas

/-- **Beresnevich--Velani weighted ball-branching step (divergent ratio)**.
Under gauge-Ahlfors regularity for a doubling dimension function `g`, an antitone divergent ratio
`f r / g r → ∞` as `r → 0⁺`, and full `μ`-measure of the transformed `limsup` set in every open
ball centered in `K`, there exist a scale threshold `ρmax > 0` and a constant `C_ball ≥ 1` such
that every weighted ball `(c, r, w)` with `c ∈ K`, `0 < r ≤ ρmax`, and `0 < w ≤ A * f r` branches
into a nonempty finite list of well-separated subballs `(c', r', w')` inside `closedBall c r`,
each contained in some `ball (x i) (r i)` with `i ≥ m`, conserving total weight and obeying the
`f`-gauge ball-intersection bound. -/
theorem exists_massTransference_ballBranching {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {μ : Measure X} {g f : ℝ → ℝ} {c₁ c₂ r₀ : ℝ} {K : Set X}
    (hreg : IsGaugeAhlforsRegularUpTo μ g c₁ c₂ r₀ K)
    (hg : IsDoublingDimensionFunction g) (hf : IsDimensionFunction f)
    (hanti : AntitoneOn (fun r : ℝ ↦ f r / g r) (Set.Ioi 0))
    (hdiv : Filter.Tendsto (fun r : ℝ ↦ f r / g r) (𝓝[>] 0) Filter.atTop)
    {x : ℕ → X} {r : ℕ → ℝ} (hx : ∀ i, x i ∈ K) (hr : ∀ i, 0 < r i)
    (hr_tend : Filter.Tendsto r Filter.atTop (𝓝 0))
    (hfull : ∀ z ∈ K, ∀ ρ : ℝ, 0 < ρ →
      μ (Metric.ball z ρ ∩ Filter.limsup (fun i ↦ transformedBall g f (x i) (r i)) Filter.atTop) =
        μ (Metric.ball z ρ)) :
    ∃ ρmax > 0, ∃ C_ball ≥ 1,
      ∀ (c : X) (r_L w A : ℝ) (m : ℕ), c ∈ K → 0 < r_L → r_L ≤ ρmax → 0 < w → 0 < A →
        w ≤ A * f r_L →
        ∃ children : List (X × ℝ × ℝ),
          children ≠ [] ∧
          (∀ b ∈ children, b.1 ∈ K ∧ 0 < b.2.1 ∧ b.2.1 ≤ r_L / 4 ∧
            0 < b.2.2 ∧ b.2.2 ≤ A * f b.2.1 ∧
            Metric.closedBall b.1 b.2.1 ⊆ Metric.closedBall c r_L ∧
            ∃ i ≥ m, Metric.closedBall b.1 b.2.1 ⊆ Metric.ball (x i) (r i)) ∧
          (children.map (fun b ↦ b.2.2)).sum = w ∧
          children.Pairwise (fun b₁ b₂ ↦
            Disjoint (Metric.closedBall b₁.1 (3 * b₁.2.1))
              (Metric.closedBall b₂.1 (3 * b₂.2.1))) ∧
          (∀ (y : X) (ρ : ℝ) (S : List (X × ℝ × ℝ)), 0 < ρ → ρ < r_L → S.Sublist children →
            2 ≤ S.length →
            (∀ b ∈ S, (Metric.closedBall b.1 b.2.1 ∩ Metric.ball y ρ).Nonempty) →
            (S.map (fun b ↦ b.2.2)).sum ≤ A * C_ball * f ρ) := by
  have hf_doub : IsDoublingDimensionFunction f :=
    IsDoublingDimensionFunction.of_antitoneOn_div hf hg hanti
  obtain ⟨Cg, hCg, rg, hrg, hg_scale⟩ := hg.scale_le (k := 20) (by norm_num)
  obtain ⟨Cf, hCf, rf_scale, hrf_scale, hf_scale⟩ := hf_doub.scale_le (k := 4) (by norm_num)
  obtain ⟨r_div, hr_div, hdiv_ge_one⟩ :=
    Metric.eventually_nhds_iff.mp
      (eventually_nhdsWithin_iff.mp (hdiv.eventually (Filter.eventually_ge_atTop (1 : ℝ))))
  let ctx : MtpCtx X :=
    { μ, g, f, c₁, c₂, r₀, K, hreg, hg, hf, hanti, hdiv, x, r, hx, hr, hr_tend, hfull,
      Cg, hCg, rg, hrg, hg_scale, Cf, hCf, rf_scale, hrf_scale, hf_scale,
      r_div := r_div / 2, hr_div := half_pos hr_div,
      hdiv_ge_one := fun t ht hle ↦ hdiv_ge_one (by
        rw [Real.dist_eq, sub_zero, abs_of_pos ht]; linarith) (mem_Ioi.mpr ht) }
  refine ⟨ctx.ρmax, ctx.ρmax_pos, ctx.C_ball, ctx.one_le_C_ball,
    fun c r_L w A m hc hr_L hr_L_le hw hA hw_le ↦ ?_⟩
  obtain ⟨ch, hne, hprops, hsum, hpw, hball⟩ :=
    ctx.exists_children_step ⟨c, r_L, w⟩ hc hr_L hr_L_le hw hA hw_le m
  let toTriple : MtpNode X → X × ℝ × ℝ := fun n ↦ (n.center, n.rad, n.weight)
  refine ⟨ch.map toTriple, by simpa using hne, ?_, ?_, ?_, ?_⟩
  · intro b hb
    rcases List.mem_map.mp hb with ⟨n, hn, rfl⟩
    exact hprops n hn
  · simpa [toTriple, List.map_map, Function.comp_def] using hsum
  · exact List.pairwise_map.mpr hpw
  · intro y ρ S hρ hρ_lt hS_sub hS_len hS_meet
    let ofTriple : X × ℝ × ℝ → MtpNode X := fun b ↦ ⟨b.1, b.2.1, b.2.2⟩
    have hinv : (ch.map toTriple).map ofTriple = ch := by
      rw [List.map_map]; exact List.map_id' _
    have hS'_sub : (S.map ofTriple).Sublist ch := hinv ▸ hS_sub.map ofTriple
    have hS'_len : 2 ≤ (S.map ofTriple).length := by simpa using hS_len
    have hS'_meet : ∀ n ∈ S.map ofTriple,
        (Metric.closedBall n.center n.rad ∩ Metric.ball y ρ).Nonempty := by
      intro n hn; rcases List.mem_map.mp hn with ⟨b, hb, rfl⟩; exact hS_meet b hb
    simpa [ofTriple, List.map_map, Function.comp_def] using
      hball y ρ (S.map ofTriple) hρ hρ_lt hS'_sub hS'_len hS'_meet

end DivergentRatioCantor

end MeasureTheory
