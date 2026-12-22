module

public import PaperLib.Probability.SkorokhodSpace.HalfLine

/-!
# Coordinate Evaluation Measurability on Second-Countable Skorokhod Spaces

This module proves Borel measurability of coordinate evaluations $x \mapsto x(t)$ ($t \ge 0$) on
the half-line Skorokhod space $D([0, \infty), E)$ (`ProbabilityTheory.SkorokhodSpace E`) whenever
$E$ is a second-countable pseudometric Borel space.

## Main declarations

- **Open right-neighborhood approximation sets**:
  `ProbabilityTheory.SkorokhodSpace.isOpen_exists_mem_Ioo_dist_lt`.
- **Closed-ball preimage representation**:
  `ProbabilityTheory.SkorokhodSpace.eval_preimage_closedBall_eq_iInter`,
  `ProbabilityTheory.SkorokhodSpace.measurableSet_eval_preimage_closedBall`.
- **Coordinate evaluation measurability on second-countable spaces**:
  `ProbabilityTheory.SkorokhodSpace.measurable_eval_of_secondCountable`,
  `ProbabilityTheory.SkorokhodSpace.aemeasurable_eval_of_secondCountable`,
  `ProbabilityTheory.SkorokhodSpace.measurable_comp_eval_of_secondCountable`.
- **Witnesses on $\mathbb{R}^2$ (`Fin 2 → ℝ`)**:
  `ProbabilityTheory.SkorokhodSpace.measurable_eval_fin_two_real`,
  `ProbabilityTheory.SkorokhodSpace.isCadlag_indicator_Ici_fin_two`,
  `ProbabilityTheory.SkorokhodSpace.exists_not_continuous_skorokhodSpace_fin_two`,
  `ProbabilityTheory.SkorokhodSpace.not_isCadlag_indicator_Ioi_fin_two`.

## References

* Jean-Yves Le Boudec, *The Stationary Behaviour of Fluid Limits of Reversible Processes is
  Concentrated on Stationary Points*, arXiv:1009.5021 (2010) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set TopologicalSpace
open scoped NNReal Topology

namespace ProbabilityTheory.SkorokhodSpace

section SecondCountableEval

/-- For any pseudometric space $E$, $t \in \mathbb{R}_{\ge 0}$, $z \in E$, $r \in \mathbb{R}$,
and $\delta \in \mathbb{R}_{\ge 0}$ (with the degenerate case $\delta = 0$ yielding the empty
set), the set of càdlàg paths visiting the open ball $B(z, r)$ at some time
$u \in (t, t + \delta)$ is open in `SkorokhodSpace E`. -/
theorem isOpen_exists_mem_Ioo_dist_lt {E : Type*} [PseudoMetricSpace E]
    (t : ℝ≥0) (z : E) (r : ℝ) (δ : ℝ≥0) :
    IsOpen {x : SkorokhodSpace E | ∃ u ∈ Set.Ioo t (t + δ), dist (x u) z < r} := by
  rw [isOpen_iff]
  rintro x ⟨u, ⟨htu, hut⟩, hdist⟩
  let T : ℝ≥0 := t + δ + 1
  let ε₀ : ℝ := min (min ((u : ℝ) - (t : ℝ)) ((t : ℝ) + (δ : ℝ) - (u : ℝ))) (r - dist (x u) z)
  have hε₀_pos : 0 < ε₀ :=
    lt_min (lt_min (sub_pos.mpr (NNReal.coe_lt_coe.mpr htu))
      (sub_pos.mpr (by exact_mod_cast hut))) (sub_pos.mpr hdist)
  let ε : ℝ := min ε₀ 1 / 2
  have hε_pos : 0 < ε := by positivity
  refine ⟨T, ε, hε_pos, fun y ⟨γ, hγ⟩ ↦ ?_⟩
  have hε_half : ε ≤ 1 / 2 := by
    dsimp only [ε]
    linarith [min_le_right ε₀ (1 : ℝ)]
  have hε_lt_ε₀ : ε < ε₀ := by
    dsimp only [ε]
    linarith [min_le_left ε₀ (1 : ℝ)]
  have hγT : |(γ T : ℝ) - (T : ℝ)| < ε :=
    (abs_coe_sub_le_timeDistortion γ le_rfl).trans_lt
      ((timeDistortion_le_skorokhodCostAt x y T γ).trans_lt hγ)
  have hu_lt_γT : u < γ T := by
    have hT_coe : (T : ℝ) = (t : ℝ) + (δ : ℝ) + 1 := by simp [T]
    have h1 : (T : ℝ) - ε < (γ T : ℝ) := by linarith [(abs_lt.mp hγT).1]
    have huδ_coe : (u : ℝ) < (t : ℝ) + (δ : ℝ) := by exact_mod_cast hut
    rw [← NNReal.coe_lt_coe]
    linarith
  let v : ℝ≥0 := γ.symm u
  have hv_lt_T : v < T := (γ.symm.strictMono hu_lt_γT).trans_eq (γ.symm_apply_apply T)
  have hvT : v ≤ T := hv_lt_T.le
  have hdv : |(u : ℝ) - (v : ℝ)| < ε := by
    have h := (abs_coe_sub_le_timeDistortion γ hvT).trans_lt
      ((timeDistortion_le_skorokhodCostAt x y T γ).trans_lt hγ)
    simpa [v] using h
  have hε_lt_ut : ε < (u : ℝ) - (t : ℝ) :=
    hε_lt_ε₀.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hε_lt_tu : ε < (t : ℝ) + (δ : ℝ) - (u : ℝ) :=
    hε_lt_ε₀.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hε_lt_r : ε < r - dist (x u) z :=
    hε_lt_ε₀.trans_le (min_le_right _ _)
  have htv : t < v := by
    rw [← NNReal.coe_lt_coe]
    linarith [(abs_lt.mp hdv).2]
  have hvδ : v < t + δ := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_add]
    linarith [(abs_lt.mp hdv).1]
  have hdist_xy : dist (x u) (y v) < ε := by
    have h := (dist_le_distSupAt x y γ hvT).trans_lt
      ((distSupAt_le_skorokhodCostAt x y T γ).trans_lt hγ)
    simpa [v] using h
  refine ⟨v, ⟨htv, hvδ⟩, ?_⟩
  calc dist (y v) z
    _ ≤ dist (y v) (x u) + dist (x u) z := dist_triangle _ _ _
    _ = dist (x u) (y v) + dist (x u) z := by rw [dist_comm]
    _ < r := by linarith

/-- Closed-ball evaluation preimage representation on `SkorokhodSpace E`: `x t ∈ closedBall z r`
if and only if for every $k \in \mathbb{N}$ there exists $u \in (t, t + (k + 1)^{-1})$ with
$\mathrm{dist}(x(u), z) < r + (k + 1)^{-1}$. -/
lemma eval_preimage_closedBall_eq_iInter {E : Type*} [PseudoMetricSpace E]
    (t : ℝ≥0) (z : E) (r : ℝ) :
    {x : SkorokhodSpace E | x t ∈ Metric.closedBall z r} =
      ⋂ k : ℕ, {x : SkorokhodSpace E |
        ∃ u ∈ Set.Ioo t (t + 1 / ((k : ℝ≥0) + 1)), dist (x u) z < r + 1 / ((k : ℝ) + 1)} := by
  ext x
  simp only [mem_ofPred_eq, Metric.mem_closedBall, mem_iInter]
  constructor
  · intro hxt k
    have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.tendsto_nhdsWithin_nhds.mp (x.isRightContinuous t) (1 / ((k : ℝ) + 1)) hk_pos
    let η : ℝ := min (1 / ((k : ℝ) + 1)) δ
    have hη_pos : 0 < η := lt_min hk_pos hδ_pos
    let u : ℝ≥0 := t + Real.toNNReal (η / 2)
    have hu_coe : (u : ℝ) = (t : ℝ) + η / 2 := by
      simp [u, Real.coe_toNNReal _ (half_pos hη_pos).le]
    have htu : t < u := by
      rw [← NNReal.coe_lt_coe, hu_coe]
      linarith
    have hu_lt : u < t + 1 / ((k : ℝ≥0) + 1) := by
      rw [← NNReal.coe_lt_coe, hu_coe, NNReal.coe_add, NNReal.coe_div, NNReal.coe_one,
        NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one]
      linarith [min_le_left (1 / ((k : ℝ) + 1)) δ]
    have hdu : dist u t < δ := by
      rw [NNReal.dist_eq, hu_coe, add_sub_cancel_left, abs_of_pos (half_pos hη_pos)]
      linarith [min_le_right (1 / ((k : ℝ) + 1)) δ]
    refine ⟨u, ⟨htu, hu_lt⟩, ?_⟩
    calc dist (x u) z
      _ ≤ dist (x u) (x t) + dist (x t) z := dist_triangle _ _ _
      _ < 1 / ((k : ℝ) + 1) + r := add_lt_add_of_lt_of_le (hδ htu hdu) hxt
      _ = r + 1 / ((k : ℝ) + 1) := add_comm _ _
  · intro hx
    choose u hu_mem hu_dist using hx
    have hu_tendsto_t : Tendsto u atTop (𝓝 t) := by
      refine tendsto_iff_dist_tendsto_zero.mpr <|
        squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_)
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      rw [NNReal.dist_eq, abs_of_pos (sub_pos.mpr (NNReal.coe_lt_coe.mpr (hu_mem k).1))]
      have hle : (u k : ℝ) ≤ (t : ℝ) + 1 / ((k : ℝ) + 1) := by
        have hlt := NNReal.coe_lt_coe.mpr (hu_mem k).2
        push_cast at hlt
        exact hlt.le
      linarith
    have hu_nhdsGT : Tendsto u atTop (𝓝[>] t) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_tendsto_t
        (Eventually.of_forall fun k ↦ (hu_mem k).1)
    have hdist_tendsto : Tendsto (fun k ↦ dist (x (u k)) z) atTop (𝓝 (dist (x t) z)) :=
      (continuous_id.dist continuous_const).continuousAt.tendsto.comp
        ((x.isRightContinuous t).tendsto.comp hu_nhdsGT)
    have hr_tendsto : Tendsto (fun k : ℕ ↦ r + 1 / ((k : ℝ) + 1)) atTop (𝓝 r) := by
      simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact le_of_tendsto_of_tendsto hdist_tendsto hr_tendsto
      (Eventually.of_forall fun k ↦ (hu_dist k).le)

/-- For any pseudometric space $E$, $t \in \mathbb{R}_{\ge 0}$, $z \in E$, and $r \in \mathbb{R}$,
the preimage `(fun x : SkorokhodSpace E ↦ x t) ⁻¹' Metric.closedBall z r` is Borel measurable in
`SkorokhodSpace E`. -/
theorem measurableSet_eval_preimage_closedBall {E : Type*} [PseudoMetricSpace E]
    (t : ℝ≥0) (z : E) (r : ℝ) :
    MeasurableSet ((fun x : SkorokhodSpace E ↦ x t) ⁻¹' Metric.closedBall z r) := by
  change MeasurableSet {x : SkorokhodSpace E | x t ∈ Metric.closedBall z r}
  rw [eval_preimage_closedBall_eq_iInter]
  exact MeasurableSet.iInter fun k ↦
    (isOpen_exists_mem_Ioo_dist_lt t z (r + 1 / ((k : ℝ) + 1))
      (1 / ((k : ℝ≥0) + 1))).measurableSet

/-- On a second-countable pseudometric Borel space $E$, every coordinate evaluation map
`fun x : SkorokhodSpace E ↦ x t` ($t \in \mathbb{R}_{\ge 0}$) is Borel measurable. -/
@[fun_prop]
theorem measurable_eval_of_secondCountable {E : Type*} [PseudoMetricSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] (t : ℝ≥0) :
    Measurable (fun x : SkorokhodSpace E ↦ x t) := by
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense E
  have : Countable D := hD_count.to_subtype
  refine measurable_of_isOpen fun V hV ↦ ?_
  have hV_eq : V = ⋃ (z : D) (q : {q : ℚ // 0 < q}) (_ : Metric.closedBall z.val (q.val : ℝ) ⊆ V),
      Metric.closedBall z.val (q.val : ℝ) := by
    refine Subset.antisymm (fun y hy ↦ ?_) (iUnion₂_subset fun _ _ ↦ iUnion_subset fun hsub ↦ hsub)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV y hy
    obtain ⟨q, hq_pos, hq_lt⟩ := exists_rat_btwn (half_pos hε)
    obtain ⟨z, hzD, hzy⟩ := Metric.mem_closure_iff.mp (hD_dense y) (q : ℝ) hq_pos
    refine mem_iUnion.mpr ⟨⟨z, hzD⟩, mem_iUnion.mpr ⟨⟨q, by exact_mod_cast hq_pos⟩,
      mem_iUnion.mpr ⟨fun w hw ↦ hball ?_, ?_⟩⟩⟩
    · rw [Metric.mem_ball]
      rw [Metric.mem_closedBall] at hw
      calc dist w y ≤ dist w z + dist z y := dist_triangle w z y
        _ = dist w z + dist y z := by rw [dist_comm z y]
        _ < (q : ℝ) + (q : ℝ) := add_lt_add_of_le_of_lt hw hzy
        _ < ε := by linarith
    · rw [Metric.mem_closedBall]
      change dist y z ≤ (q : ℝ)
      exact hzy.le
  rw [hV_eq, preimage_iUnion]
  refine MeasurableSet.iUnion fun z ↦ ?_
  rw [preimage_iUnion]
  refine MeasurableSet.iUnion fun q ↦ ?_
  rw [preimage_iUnion]
  exact MeasurableSet.iUnion fun _ ↦ measurableSet_eval_preimage_closedBall t z.val (q.val : ℝ)

/-- Composition of an almost-everywhere measurable path-valued map `f : Ω → SkorokhodSpace E` into
a second-countable pseudometric Borel space with coordinate evaluation at $t \in \mathbb{R}_{\ge 0}$
is almost-everywhere measurable. -/
@[fun_prop]
theorem aemeasurable_eval_of_secondCountable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [PseudoMetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {f : Ω → SkorokhodSpace E} (hf : AEMeasurable f μ) (t : ℝ≥0) :
    AEMeasurable (fun ω ↦ f ω t) μ :=
  (measurable_eval_of_secondCountable t).comp_aemeasurable hf

/-- Composition of a measurable path-valued map `f : Ω → SkorokhodSpace E` into a second-countable
pseudometric Borel space with coordinate evaluation at $t \in \mathbb{R}_{\ge 0}$ is measurable. -/
@[fun_prop]
theorem measurable_comp_eval_of_secondCountable {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {f : Ω → SkorokhodSpace E} (hf : Measurable f) (t : ℝ≥0) :
    Measurable (fun ω ↦ f ω t) :=
  (measurable_eval_of_secondCountable t).comp hf

end SecondCountableEval

section Witnesses

/-- Positive witness on $\mathbb{R}^2$ (`Fin 2 → ℝ`): coordinate evaluation at any
$t \in \mathbb{R}_{\ge 0}$ is Borel measurable on `SkorokhodSpace (Fin 2 → ℝ)`. -/
theorem measurable_eval_fin_two_real (t : ℝ≥0) :
    Measurable (fun x : SkorokhodSpace (Fin 2 → ℝ) ↦ x t) :=
  measurable_eval_of_secondCountable t

/-- Positive càdlàg witness on `Fin 2 → ℝ`: the step path
$t \mapsto (\mathbf{1}_{[1, \infty)}(t), 0)$ is càdlàg. -/
theorem isCadlag_indicator_Ici_fin_two :
    IsCadlag (fun t : ℝ≥0 ↦ ![if (1 : ℝ≥0) ≤ t then (1 : ℝ) else 0, (0 : ℝ)]) := by
  have hcont : Continuous (fun r : ℝ ↦ ![r, (0 : ℝ)]) :=
    continuous_pi fun i ↦ by fin_cases i <;> dsimp <;> fun_prop
  exact isCadlag_indicator_Ici_one.continuous_comp hcont

/-- Non-continuity witness on `Fin 2 → ℝ`: the step path
$t \mapsto (\mathbf{1}_{[1, \infty)}(t), 0)$ lies in `SkorokhodSpace (Fin 2 → ℝ)` and is not
continuous. -/
theorem exists_not_continuous_skorokhodSpace_fin_two :
    ∃ x : SkorokhodSpace (Fin 2 → ℝ), ¬ Continuous x := by
  refine ⟨⟨fun t ↦ ![if (1 : ℝ≥0) ≤ t then (1 : ℝ) else 0, (0 : ℝ)],
    isCadlag_indicator_Ici_fin_two⟩, fun hc ↦ ?_⟩
  have hc0 : Continuous (fun t : ℝ≥0 ↦ if (1 : ℝ≥0) ≤ t then (1 : ℝ) else 0) :=
    (continuous_apply (0 : Fin 2)).comp hc
  let seq : ℕ → ℝ≥0 := fun n ↦ (n : ℝ≥0) / ((n : ℝ≥0) + 1)
  have hlt : ∀ n, seq n < 1 := fun n ↦ (div_lt_one (by positivity)).mpr (lt_add_one (n : ℝ≥0))
  have hseq : Tendsto seq atTop (𝓝 (1 : ℝ≥0)) := by
    rw [← NNReal.tendsto_coe]
    have hsub : (fun n : ℕ ↦ (seq n : ℝ)) = fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 1) := by
      ext n
      simp only [seq, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_add, NNReal.coe_one]
      have hne : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hne]
      ring
    rw [hsub]
    simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hlim := (hc0.continuousAt (x := 1)).tendsto.comp hseq
  have hval : (fun n ↦ if (1 : ℝ≥0) ≤ seq n then (1 : ℝ) else 0) = fun _ ↦ 0 :=
    funext fun n ↦ by simp [not_le.mpr (hlt n)]
  simp only [Function.comp_def, hval, le_refl, ↓reduceIte] at hlim
  exact one_ne_zero (tendsto_nhds_unique hlim tendsto_const_nhds)

/-- Negative witness on `Fin 2 → ℝ`: the path $t \mapsto (\mathbf{1}_{(1, \infty)}(t), 0)$ fails
to be càdlàg because its first coordinate fails right-continuity at $t = 1$. -/
theorem not_isCadlag_indicator_Ioi_fin_two :
    ¬ IsCadlag (fun t : ℝ≥0 ↦ ![if (1 : ℝ≥0) < t then (1 : ℝ) else 0, (0 : ℝ)]) :=
  fun h ↦ not_isCadlag_indicator_Ioi_one (h.continuous_comp (continuous_apply (0 : Fin 2)))

end Witnesses

end ProbabilityTheory.SkorokhodSpace
