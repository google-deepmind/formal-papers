module

public import PaperLib.Probability.BrownianMotion.BridgeSupremum
public import PaperLib.Probability.EmpiricalProcess.MultivariateDonsker

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Probability.Copula.Measure
import PaperLib.Probability.FunctionalLimit.ContinuousMapping
import PaperLib.Probability.FunctionalLimit.PathConvergence
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Measure.Tight.ContinuousMap
import TauCeti.Probability.Independence.InfinitePi

/-!
# Triangular-Array Multivariate Empirical Functional Central Limit Theorem

Proves the complete triangular-array multivariate empirical functional central limit theorem in any
Polish Davydov–Zitikis space `DavydovZitikisSpace l D` on `Cube01 l := Fin l → unitInterval` via
row-wise Sklar–PIT coupling (Rüschendorf's distributional transform), Rosenthal-tight continuous
multilinear grid approximation, and finite-dimensional Prokhorov convergence to
`pinnedBridgeLaw μ hcont`.

## Main declarations

- **General Davydov–Zitikis and supremum-norm functional CLTs**:
  `ProbabilityTheory.tendstoInDistribution_cubeEmpiricalProcessD`,
  `ProbabilityTheory.tendstoInDistribution_davydovZitikis_of_sSup_sub_tendsto`,
  `ProbabilityTheory.tendstoInDistribution_cubeEmpiricalProcessD_limitCdf`,
  `ProbabilityTheory.tendstoInDistribution_davydovZitikis_of_randomCdf`,
  `ProbabilityTheory.tendstoInDistribution_supNormD_cubeEmpiricalProcessD`,
  `ProbabilityTheory.tendstoInDistribution_sSup_abs_cubeEmpiricalProcess`.
- **Positive `[Nontrivial]` witness and discontinuity counterexample**:
  `ProbabilityTheory.exists_tendstoInDistribution_cubeEmpiricalProcessD_stdBrownianBridge`,
  `ProbabilityTheory.not_tendstoInDistribution_atomic_twoPoint`.

## References

* Youri Davydov, Arkady Tempelman, *Randomized limit theorems for stationary ergodic random
  processes and fields*, arXiv:2201.08981 (2022) (source licensed under CC0 1.0).
-/

@[expose] public section

noncomputable section

universe u

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal NNReal ProbabilityTheory unitInterval

namespace ProbabilityTheory

/-! ### 1. Measurability of Uniform Empirical Supremum -/

section MeasurableSupremum

private def ratOneCubeSet (l : ℕ) : Set (Cube01 l) :=
  {x | ∀ r : Fin l, (x r : ℝ) ∈ Set.range ((↑) : ℚ → ℝ) ∪ {(1 : ℝ)}}

private lemma countable_ratOneCubeSet (l : ℕ) : (ratOneCubeSet l).Countable := by
  let T : Set ℝ := Set.range ((↑) : ℚ → ℝ) ∪ {(1 : ℝ)}
  have : Countable {y : ℝ // y ∈ T} :=
    ((Set.countable_range _).union (Set.countable_singleton _)).to_subtype
  exact Function.Injective.countable
    (f := fun x : ratOneCubeSet l ↦ fun r ↦ (⟨(x.val r : ℝ), x.property r⟩ : {y : ℝ // y ∈ T}))
    fun _ _ h ↦ Subtype.ext (funext fun r ↦ Subtype.ext
      (congrArg (Subtype.val : {y : ℝ // y ∈ T} → ℝ) (congrFun h r)))

private lemma exists_antitone_ratOneCubeSet_tendsto {l : ℕ} (x : Cube01 l) :
    ∃ q : ℕ → Cube01 l, (∀ m, q m ∈ ratOneCubeSet l) ∧ (∀ m, x ≤ q m) ∧ Antitone q ∧
      ∀ r : Fin l, Tendsto (fun m ↦ (q m r : ℝ)) atTop (𝓝 (x r : ℝ)) := by
  have hcoord (r : Fin l) : ∃ s : ℕ → I,
      (∀ m, (s m : ℝ) ∈ Set.range ((↑) : ℚ → ℝ) ∪ {(1 : ℝ)}) ∧ (∀ m, x r ≤ s m) ∧
      Antitone s ∧ Tendsto (fun m ↦ (s m : ℝ)) atTop (𝓝 (x r : ℝ)) := by
    rcases eq_or_lt_of_le (x r).property.2 with hx1 | hx1
    · exact ⟨fun _ ↦ 1, fun _ ↦ Or.inr rfl, fun _ ↦ unitInterval.le_one',
        fun _ _ _ ↦ le_rfl, by simp [hx1]⟩
    · choose q₀ hgt hlt using fun m : ℕ ↦ exists_rat_btwn (lt_min hx1
        (lt_add_of_pos_right (x r : ℝ) (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1))))
      let sℚ (m : ℕ) : ℚ :=
        Finset.inf' (Finset.range (m + 1)) ⟨0, Finset.mem_range.mpr (Nat.succ_pos m)⟩ q₀
      have hb (m : ℕ) : (x r : ℝ) ≤ sℚ m ∧ (sℚ m : ℝ) ≤ 1 := by
        obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf'
          ⟨0, Finset.mem_range.mpr (Nat.succ_pos m)⟩ q₀
        change sℚ m = q₀ j at hj; exact ⟨hj ▸ (hgt j).le, hj ▸ (hlt j).le.trans (min_le_left _ _)⟩
      refine ⟨fun m ↦ ⟨sℚ m, (x r).property.1.trans (hb m).1, (hb m).2⟩, fun m ↦ Or.inl ⟨sℚ m, rfl⟩,
        fun m ↦ (hb m).1, fun _ _ h ↦ Rat.cast_le.mpr
          (Finset.inf'_mono q₀ (Finset.range_mono (Nat.succ_le_succ h)) _),
        tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using
          ((tendsto_const_nhds (x := (x r : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat))
          (Eventually.of_forall fun m ↦ (hb m).1) (Eventually.of_forall fun m ↦ (Rat.cast_le.mpr
            (Finset.inf'_le q₀ (Finset.mem_range.mpr (Nat.lt_succ_self m)))).trans
            ((hlt m).le.trans (min_le_right _ _)))⟩
  choose s hm hg ha ht using hcoord
  exact ⟨fun m r ↦ s r m, fun m r ↦ hm r m, fun m r ↦ hg r m, fun _ _ h r ↦ ha r h, ht⟩

private lemma bddAbove_range_abs_cubeEmpiricalProcess_sub {l : ℕ} {Ω : Type*} (k : ℕ)
    (Y : ℕ → Ω → Cube01 l) (ν : Measure (Cube01 l)) [IsFiniteMeasure ν] (ω : Ω)
    (f : Cube01 l → ℝ) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    BddAbove (Set.range fun x : Cube01 l ↦ |cubeEmpiricalProcess k Y (cubeCdf ν) ω x - f x|) := by
  refine ⟨√(k : ℝ) * (1 + ν.real Set.univ) + B, fun _ ⟨x, hx⟩ ↦ hx ▸ ?_⟩
  have h1 : |cubeEmpiricalProcess k Y (cubeCdf ν) ω x| ≤ √(k : ℝ) * (1 + ν.real Set.univ) := by
    rw [cubeEmpiricalProcess_def, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), cubeCdf_def]
    refine mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_, ?_⟩) (Real.sqrt_nonneg _)
    · linarith [cubeEmpiricalCdf_nonneg k Y ω x,
        measureReal_mono (μ := ν) (Set.subset_univ (cubeQuadrant x))]
    · linarith [cubeEmpiricalCdf_le_one k Y ω x, measureReal_nonneg (μ := ν) (s := cubeQuadrant x),
        measureReal_nonneg (μ := ν) (s := Set.univ)]
  linarith [abs_sub (cubeEmpiricalProcess k Y (cubeCdf ν) ω x) (f x), hB x]

private lemma bddAbove_range_abs_cubeEmpiricalProcess {l : ℕ} {Ω : Type*} (k : ℕ)
    (Y : ℕ → Ω → Cube01 l) (ν : Measure (Cube01 l)) [IsFiniteMeasure ν] (ω : Ω) :
    BddAbove (Set.range fun x : Cube01 l ↦ |cubeEmpiricalProcess k Y (cubeCdf ν) ω x|) := by
  simpa using bddAbove_range_abs_cubeEmpiricalProcess_sub k Y ν ω 0 (B := 0) (fun _ ↦ by simp)

private lemma sSup_abs_cubeEmpiricalProcess_eq_ratOne {l : ℕ} {Ω : Type*} (k : ℕ)
    (Y : ℕ → Ω → Cube01 l) (ν : Measure (Cube01 l)) [IsFiniteMeasure ν] (ω : Ω) :
    sSup (Set.range fun x : Cube01 l ↦ |cubeEmpiricalProcess k Y (cubeCdf ν) ω x|) =
      sSup (Set.range fun q : ratOneCubeSet l ↦ |cubeEmpiricalProcess k Y
          (cubeCdf ν) ω q.val|) := by
  obtain ⟨B, hB⟩ := bddAbove_range_abs_cubeEmpiricalProcess k Y ν ω
  have hbddS : BddAbove (Set.range fun q : ratOneCubeSet l ↦
      |cubeEmpiricalProcess k Y (cubeCdf ν) ω q.val|) :=
    ⟨B, by rintro _ ⟨q, rfl⟩; exact hB ⟨q.val, rfl⟩⟩
  refine le_antisymm (csSup_le (Set.range_nonempty _) ?_)
    (csSup_le ⟨_, ⟨⟨1, fun _ ↦ Or.inr rfl⟩, rfl⟩⟩ fun _ ⟨q, hq⟩ ↦ hq ▸ le_csSup ⟨B, hB⟩ ⟨q.val,
        rfl⟩)
  rintro _ ⟨x, rfl⟩; dsimp only
  obtain ⟨q, hq_mem, hq_ge, hq_anti, hq_tend⟩ := exists_antitone_ratOneCubeSet_tendsto x
  have hInter : (⋂ m : ℕ, cubeQuadrant (q m)) = cubeQuadrant x := by
    ext z; simp only [Set.mem_iInter, mem_cubeQuadrant]
    exact ⟨fun hz r ↦ Subtype.coe_le_coe.mp (le_of_tendsto_of_tendsto'
        (tendsto_const_nhds (x := (z r : ℝ))) (hq_tend r) fun m ↦ Subtype.coe_le_coe.mpr (hz m r)),
      fun hz m r ↦ (hz r).trans (hq_ge m r)⟩
  have hind (i : ℕ) : Tendsto (fun m ↦ cubeQuadrantIndicator (q m) (Y i ω)) atTop
      (𝓝 (cubeQuadrantIndicator x (Y i ω))) := by
    by_cases hz : Y i ω ∈ cubeQuadrant x
    · exact tendsto_const_nhds.congr fun m ↦ by simp [hz, cubeQuadrant_mono (hq_ge m) hz]
    · obtain ⟨M, hM⟩ := by
        have := hInter.symm ▸ hz; simpa only [Set.mem_iInter, not_forall] using this
      exact tendsto_const_nhds.congr' ((eventually_ge_atTop M).mono fun m hm ↦ by
        simp [hz, show Y i ω ∉ cubeQuadrant (q m) from
          fun hm' ↦ hM (cubeQuadrant_mono (hq_anti hm) hm')])
  have hsum : ∀ j, Tendsto (fun m ↦ ∑ i ∈ Finset.range j, cubeQuadrantIndicator (q m) (Y i ω))
      atTop (𝓝 (∑ i ∈ Finset.range j, cubeQuadrantIndicator x (Y i ω))) :=
    Nat.rec tendsto_const_nhds fun i ih ↦ by simpa [Finset.sum_range_succ] using ih.add (hind i)
  have hcdf : Tendsto (fun m ↦ cubeCdf ν (q m)) atTop (𝓝 (cubeCdf ν x)) := by
    have ht := tendsto_measure_iInter_atTop
      (fun m ↦ (measurableSet_cubeQuadrant _).nullMeasurableSet)
      (fun _ _ h ↦ cubeQuadrant_mono (hq_anti h)) ⟨0, measure_ne_top ν _⟩
    rw [hInter] at ht
    simpa only [Function.comp_def, ← measureReal_def, ← cubeCdf_def] using
      (ENNReal.tendsto_toReal (measure_ne_top ν _)).comp ht
  have hV : Tendsto (fun m ↦ |cubeEmpiricalProcess k Y (cubeCdf ν) ω (q m)|) atTop
      (𝓝 |cubeEmpiricalProcess k Y (cubeCdf ν) ω x|) := by
    refine (Continuous.tendsto continuous_abs _).comp ?_
    simp_rw [cubeEmpiricalProcess_def, cubeEmpiricalCdf_def]
    exact tendsto_const_nhds.mul ((tendsto_const_nhds.mul (hsum k)).sub hcdf)
  exact le_of_tendsto hV (Eventually.of_forall fun m ↦ le_csSup hbddS ⟨⟨q m, hq_mem m⟩, rfl⟩)

private lemma measurable_sSup_abs_cubeEmpiricalProcess {l : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (k : ℕ) {Y : ℕ → Ω → Cube01 l} (hY : ∀ i < k, Measurable (Y i))
    (ν : Measure (Cube01 l)) [IsFiniteMeasure ν] :
    Measurable (fun ω ↦ sSup (Set.range fun x : Cube01 l ↦
      |cubeEmpiricalProcess k Y (cubeCdf ν) ω x|)) := by
  have : Countable (ratOneCubeSet l) := (countable_ratOneCubeSet l).to_subtype
  have heq : (fun ω ↦ sSup (Set.range fun x : Cube01 l ↦
        |cubeEmpiricalProcess k Y (cubeCdf ν) ω x|)) = fun ω ↦ (⨆ q : ratOneCubeSet l,
        ENNReal.ofReal |cubeEmpiricalProcess k Y (cubeCdf ν) ω q.val|).toReal := by
    ext ω; rw [sSup_abs_cubeEmpiricalProcess_eq_ratOne]
    obtain ⟨B, hB⟩ := bddAbove_range_abs_cubeEmpiricalProcess k Y ν ω
    have hbdd : BddAbove (Set.range fun q : ratOneCubeSet l ↦
        |cubeEmpiricalProcess k Y (cubeCdf ν) ω q.val|) :=
      ⟨B, by rintro _ ⟨q, rfl⟩; exact hB ⟨q.val, rfl⟩⟩
    have htop : (⨆ q : ratOneCubeSet l,
        ENNReal.ofReal |cubeEmpiricalProcess k Y (cubeCdf ν) ω q.val|) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        (iSup_le fun q ↦ ENNReal.ofReal_le_ofReal (le_csSup hbdd ⟨q, rfl⟩))
    have hen : ENNReal.ofReal (sSup (Set.range fun q : ratOneCubeSet l ↦
          |cubeEmpiricalProcess k Y (cubeCdf ν) ω q.val|)) =
        ⨆ q : ratOneCubeSet l, ENNReal.ofReal |cubeEmpiricalProcess k Y (cubeCdf ν) ω q.val| :=
      le_antisymm ((ENNReal.ofReal_le_iff_le_toReal htop).mpr <| csSup_le ⟨_, ⟨⟨1,
        fun _ ↦ Or.inr rfl⟩, rfl⟩⟩ fun _ ⟨q, hq⟩ ↦ hq ▸ (ENNReal.ofReal_le_iff_le_toReal htop).mp
        (le_iSup (fun y : ratOneCubeSet l ↦
          ENNReal.ofReal |cubeEmpiricalProcess k Y (cubeCdf ν) ω y.val|) q))
        (iSup_le fun q ↦ ENNReal.ofReal_le_ofReal (le_csSup hbdd ⟨q, rfl⟩))
    rw [← hen, ENNReal.toReal_ofReal
      (le_csSup_of_le hbdd ⟨⟨1, fun _ ↦ Or.inr rfl⟩, rfl⟩ (abs_nonneg _))]
  rw [heq]; refine ENNReal.measurable_toReal.comp <| Measurable.iSup fun q ↦
    ENNReal.measurable_ofReal.comp <| continuous_abs.measurable.comp ?_
  simp_rw [cubeEmpiricalProcess_def, cubeEmpiricalCdf_def]
  exact measurable_const.mul ((measurable_const.mul (Finset.measurable_sum _ fun i hi ↦
    (measurable_cubeQuadrantIndicator q.val).comp (hY i (Finset.mem_range.mp hi)))).sub
      measurable_const)

end MeasurableSupremum

/-! ### 2. Product-Space Sklar–PIT Coupling and Tight Continuous Approximation -/

section ContinuousApproximation

private abbrev empV {l : ℕ} {Ω : Type*} (k : ℕ) (Y : ℕ → Ω → Cube01 l) (ν : Measure (Cube01 l)) :=
  cubeEmpiricalProcess k Y (cubeCdf ν)

private lemma tendstoInDistribution_of_measurePreserving {Ω Ω' : ℕ → Type*} {Ω₀ D : Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (Ω' n)] [MeasurableSpace Ω₀]
    [TopologicalSpace D] [MeasurableSpace D] [OpensMeasurableSpace D]
    {P : (n : ℕ) → Measure (Ω n)} {P' : (n : ℕ) → Measure (Ω' n)} {μ : Measure Ω₀}
    [∀ n, IsProbabilityMeasure (P n)] [∀ n, IsProbabilityMeasure (P' n)] [IsProbabilityMeasure μ]
    {π : (n : ℕ) → Ω' n → Ω n} (hmp : ∀ n, MeasurePreserving (π n) (P' n) (P n))
    {Φ : (n : ℕ) → Ω n → D} (hΦ : ∀ n, Measurable (Φ n)) {Z : Ω₀ → D}
    (hbig : TendstoInDistribution (fun n p ↦ Φ n (π n p)) atTop Z P' μ) :
    TendstoInDistribution Φ atTop Z P μ :=
  ⟨fun n ↦ (hΦ n).aemeasurable, hbig.aemeasurable_limit, hbig.tendsto.congr fun n ↦
    ProbabilityMeasure.toMeasure_injective (by
      simp only [Measure.coe_toProbabilityMeasure]
      change (P' n).map (Φ n ∘ π n) = (P n).map (Φ n)
      rw [← Measure.map_map (hΦ n) (hmp n).measurable, (hmp n).map_eq])⟩

private lemma iIndepFun_prod_pi {Ω β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    [MeasurableSpace γ] {P : Measure Ω} {ν₀ : Measure γ}
    [IsProbabilityMeasure ν₀] {m : ℕ} {Y : Fin m → Ω → β} (hY_meas : ∀ i, Measurable (Y i))
    (hY_ind : iIndepFun Y P) :
    iIndepFun (fun i : Fin m ↦ fun p : Ω × (Fin m → γ) ↦ (Y i p.1, p.2 i))
      (P.prod (Measure.pi fun _ : Fin m ↦ ν₀)) := by
  let ν : Measure (Fin m → γ) := Measure.pi fun _ : Fin m ↦ ν₀
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets hsets
  let sets' : Fin m → Set (β × γ) := fun i ↦ if i ∈ S then sets i else Set.univ
  have hsets' (i : Fin m) : MeasurableSet (sets' i) := by
    by_cases hi : i ∈ S <;> simp [sets', hi, hsets]
  have hinter_eq : (⋂ i ∈ S, (fun p : Ω × (Fin m → γ) ↦ (Y i p.1, p.2 i)) ⁻¹' sets i) =
      ⋂ i ∈ S, (fun p : Ω × (Fin m → γ) ↦ (Y i p.1, p.2 i)) ⁻¹' sets' i :=
    Set.iInter₂_congr fun i hi ↦ by simp [sets', hi]
  let f (i : Fin m) (p : Ω × (Fin m → γ)) : ℝ≥0∞ :=
    (sets' i).indicator (fun _ ↦ (1 : ℝ≥0∞)) (Y i p.1, p.2 i)
  have hm_pair (i : Fin m) : Measurable (fun p : Ω × (Fin m → γ) ↦ (Y i p.1, p.2 i)) :=
    ((hY_meas i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)
  have hf_meas (i : Fin m) : Measurable (f i) :=
    (measurable_const.indicator (hsets' i)).comp (hm_pair i)
  have hlhs_ind : (⋂ i ∈ S, (fun p : Ω × (Fin m → γ) ↦ (Y i p.1, p.2 i)) ⁻¹' sets' i).indicator 1 =
      fun p ↦ ∏ i ∈ S, f i p := by
    ext p; by_cases hp : p ∈ ⋂ i ∈ S, (fun p : Ω × (Fin m → γ) ↦ (Y i p.1, p.2 i)) ⁻¹' sets' i
    · rw [Set.indicator_of_mem hp]; simp only [Set.mem_iInter, Set.mem_preimage] at hp
      exact (Finset.prod_eq_one fun i hi ↦ Set.indicator_of_mem (hp i hi) _).symm
    · rw [Set.indicator_of_notMem hp]
      simp only [Set.mem_iInter, Set.mem_preimage, not_forall] at hp
      obtain ⟨i, hi, hn⟩ := hp; exact (Finset.prod_eq_zero hi (Set.indicator_of_notMem hn _)).symm
  have hθ_ind (ω : Ω) : iIndepFun (fun i : Fin m ↦ fun θ : Fin m → γ ↦ f i (ω, θ)) ν :=
    (iIndepFun_pi (μ := fun _ : Fin m ↦ ν₀) fun _ ↦ measurable_id.aemeasurable).comp
      (fun i c ↦ (sets' i).indicator (fun _ ↦ (1 : ℝ≥0∞)) (Y i ω, c))
      fun i ↦ (measurable_const.indicator (hsets' i)).comp (measurable_const.prodMk measurable_id)
  let φ (i : Fin m) (z : β) : ℝ≥0∞ :=
    ∫⁻ θ : Fin m → γ, (sets' i).indicator (fun _ ↦ (1 : ℝ≥0∞)) (z, θ i) ∂ν
  have hφ_meas (i : Fin m) : Measurable (φ i) := Measurable.lintegral_prod_right' (ν := ν)
    ((measurable_const.indicator (hsets' i)).comp
      (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)))
  rw [hinter_eq, ← lintegral_indicator_one
      (Finset.measurableSet_biInter S fun i _ ↦ (hsets' i).preimage (hm_pair i)),
    hlhs_ind, lintegral_prod _ (Finset.measurable_prod S fun i _ ↦ hf_meas i).aemeasurable,
    lintegral_congr fun ω ↦ lintegral_prod_eq_prod_lintegral_of_indepFun S
      (fun i θ ↦ f i (ω, θ)) (hθ_ind ω) fun i ↦ (measurable_const.indicator (hsets' i)).comp
        ((measurable_const (a := Y i ω)).prodMk (measurable_pi_apply i)),
    lintegral_prod_eq_prod_lintegral_of_indepFun S (fun i ω ↦ φ i (Y i ω))
      (hY_ind.comp φ hφ_meas) fun i ↦ (hφ_meas i).comp (hY_meas i)]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [show sets i = sets' i from by simp [sets', hi],
    ← lintegral_indicator_one ((hsets' i).preimage (hm_pair i)),
    show ((fun p : Ω × (Fin m → γ) ↦ (Y i p.1, p.2 i)) ⁻¹' sets' i).indicator 1 = f i from rfl,
    lintegral_prod _ (hf_meas i).aemeasurable]

private lemma exists_row_sklar_pit_coupling {l : ℕ} {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (k : ℕ) {Y : ℕ → Ω → Cube01 l}
    (hY_meas : ∀ i < k, Measurable (Y i)) (hindep : iIndepFun ((Finset.range k).restrict Y) P)
    (hiid : ∀ i < k, P.map (Y i) = P.map (Y 0)) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P')
      (π : Ω' → Ω) (U : ℕ → Ω' → Cube01 l),
      MeasurePreserving π P' P ∧ (∀ i < k, Measurable (U i)) ∧ Measurable (U 0) ∧
      iIndepFun ((Finset.range k).restrict U) P' ∧ (∀ i < k, P'.map (U i) = P'.map (U 0)) ∧
      HasLipschitzCubeMarginals (P'.map (U 0)) ∧
      (1 ≤ k → (∀ᵐ p ∂P', ∀ i < k, ∀ x : Cube01 l,
        cubeQuadrantIndicator x (Y i (π p)) =
          cubeQuadrantIndicator (cubeMarginalMap (P.map (Y 0)) x) (U i p)) ∧
        (∀ x : Cube01 l, cubeCdf (P.map (Y 0)) x =
          cubeCdf (P'.map (U 0)) (cubeMarginalMap (P.map (Y 0)) x))) := by
  let ν_coord : Measure (Fin l → ℝ) := Measure.pi fun _ : Fin l ↦ unitUniformMeasure
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · let P' : Measure (Ω × (Fin l → ℝ)) := P.prod ν_coord
    let U : ℕ → Ω × (Fin l → ℝ) → Cube01 l := fun _ p r ↦ Set.projIcc 0 1 zero_le_one (p.2 r)
    have hU0_meas : Measurable (U 0) := measurable_pi_iff.mpr fun r ↦
      continuous_projIcc.measurable.comp ((measurable_pi_apply r).comp measurable_snd)
    have hθ_law (r : Fin l) : P'.map (fun p : Ω × (Fin l → ℝ) ↦ p.2 r) = unitUniformMeasure := by
      rw [show (fun p : Ω × (Fin l → ℝ) ↦ p.2 r) = (fun θ : Fin l → ℝ ↦ θ r) ∘ Prod.snd from rfl,
        ← Measure.map_map (measurable_pi_apply r) measurable_snd, measurePreserving_snd.map_eq,
        (measurePreserving_eval (fun _ : Fin l ↦ unitUniformMeasure) r).map_eq]
    have hU_ind : iIndepFun ((Finset.range 0).restrict U) P' := by
      rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S _ _
      have hS : S = ∅ := Finset.eq_empty_of_forall_notMem fun x _ ↦
        (Nat.not_lt_zero x.val (Finset.mem_range.mp x.property)).elim
      rw [hS, Finset.prod_empty]; simp
    have hU_lip : HasLipschitzCubeMarginals (P'.map (U 0)) := by
      have : IsProbabilityMeasure (P'.map (U 0)) :=
        (Measure.isProbabilityMeasure_map_iff hU0_meas.aemeasurable).mpr inferInstance
      refine hasLipschitzCubeMarginals_of_uniform_marginals fun r t ↦ ?_
      have hm_θ : Measurable (fun p : Ω × (Fin l → ℝ) ↦ p.2 r) :=
        (measurable_pi_apply r).comp measurable_snd
      have hset_eq : (U 0) ⁻¹' {z : Cube01 l | z r ≤ t} =ᵐ[P']
          {p : Ω × (Fin l → ℝ) | p.2 r ≤ (t : ℝ)} :=
        ((ae_map_iff hm_θ.aemeasurable measurableSet_Icc).mp
          (hθ_law r ▸ ae_mem_Icc_unitUniformMeasure)).mono fun p hp ↦ by
            change (Set.projIcc 0 1 zero_le_one (p.2 r) : ℝ) ≤ (t : ℝ) ↔ p.2 r ≤ (t : ℝ)
            rw [congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hp)]
      rw [cubeMarginalCdf_eq_measureReal, map_measureReal_apply hU0_meas
        (isClosed_le (continuous_apply r) continuous_const).measurableSet]
      change P'.real ((U 0) ⁻¹' {z : Cube01 l | z r ≤ t}) = _
      rw [measureReal_congr hset_eq, show {p : Ω × (Fin l → ℝ) | p.2 r ≤ (t : ℝ)} =
        (fun p ↦ p.2 r) ⁻¹' Set.Iic (t : ℝ) from rfl, ← map_measureReal_apply hm_θ
        measurableSet_Iic, hθ_law r, measureReal_Iic_unitUniformMeasure_of_mem_Icc t.property]
    exact ⟨Ω × (Fin l → ℝ), inferInstance, P', inferInstance, Prod.fst, U, measurePreserving_fst,
      fun _ hi ↦ absurd hi (Nat.not_lt_zero _), hU0_meas, hU_ind,
      fun _ hi ↦ absurd hi (Nat.not_lt_zero _), hU_lip, fun h1 ↦ absurd h1 (by omega)⟩
  · let ν : Measure (Fin k → Fin l → ℝ) := Measure.pi fun _ : Fin k ↦ ν_coord
    let P' : Measure (Ω × (Fin k → Fin l → ℝ)) := P.prod ν
    have : IsProbabilityMeasure (P.map (Y 0)) :=
      (Measure.isProbabilityMeasure_map_iff (hY_meas 0 hk_pos).aemeasurable).mpr inferInstance
    let F : Fin l → ℝ → ℝ := cubeMarginalUnitCdf (P.map (Y 0))
    have hF (r : Fin l) : IsUnitCdf (F r) := isUnitCdf_cubeMarginalUnitCdf (P.map (Y 0)) r
    let pitMap : Cube01 l × (Fin l → ℝ) → Cube01 l := fun q r ↦
      Set.projIcc 0 1 zero_le_one (distributionalTransform (F r) (q.1 r : ℝ) (q.2 r))
    have hpit_meas : Measurable pitMap := measurable_pi_iff.mpr fun r ↦
      continuous_projIcc.measurable.comp <| (measurable_distributionalTransform (hF r)).comp <|
        ((measurable_cubeCoordReal r).comp measurable_fst).prodMk
          ((measurable_pi_apply r).comp measurable_snd)
    let U : ℕ → Ω × (Fin k → Fin l → ℝ) → Cube01 l := fun i p ↦
      if hi : i < k then pitMap (Y i p.1, p.2 ⟨i, hi⟩) else 0
    have hU_meas (i : ℕ) (hi : i < k) : Measurable (U i) := by
      rw [show U i = fun p ↦ pitMap (Y i p.1, p.2 ⟨i, hi⟩) from funext fun p ↦ by simp [U, hi]]
      exact hpit_meas.comp
        (((hY_meas i hi).comp measurable_fst).prodMk ((measurable_pi_apply _).comp measurable_snd))
    have hU_ind : iIndepFun ((Finset.range k).restrict U) P' := by
      rw [show (Finset.range k).restrict U = fun r : Finset.range k ↦ fun p ↦
          pitMap (Y r.val p.1, p.2 ⟨r.val, Finset.mem_range.mp r.property⟩) from
        funext fun r ↦ funext fun p ↦ by simp [U, Finset.mem_range.mp r.property]]
      exact ((iIndepFun_prod_pi (ν₀ := ν_coord) (fun j : Fin k ↦ hY_meas j.val j.isLt)
        (hindep.precomp (g :=
            fun j : Fin k ↦ (⟨j.val, Finset.mem_range.mpr j.isLt⟩ : Finset.range k))
          fun _ _ h ↦ Fin.ext (congrArg Subtype.val h))).comp
        (fun _ ↦ pitMap) (fun _ ↦ hpit_meas)).precomp
        (g := fun r : Finset.range k ↦ (⟨r.val, Finset.mem_range.mp r.property⟩ : Fin k))
        fun _ _ h ↦ Subtype.ext (congrArg Fin.val h)
    have hU_iid (i : ℕ) (hi : i < k) : P'.map (U i) = P'.map (U 0) := by
      let pairMap (j : ℕ) (hj : j < k) (p : Ω × (Fin k → Fin l → ℝ)) := (Y j p.1, p.2 ⟨j, hj⟩)
      have hp_meas (j : ℕ) (hj : j < k) : Measurable (pairMap j hj) :=
        ((hY_meas j hj).comp measurable_fst).prodMk ((measurable_pi_apply _).comp measurable_snd)
      have hp_eq (j : ℕ) (hj : j < k) : P'.map (pairMap j hj) = (P.map (Y 0)).prod ν_coord := by
        change P'.map (Prod.map (Y j) (fun θ : Fin k → Fin l → ℝ ↦ θ ⟨j, hj⟩)) = _
        rw [← Measure.map_prod_map P ν (hY_meas j hj) (measurable_pi_apply _), hiid j hj,
          (measurePreserving_eval (fun _ : Fin k ↦ ν_coord) ⟨j, hj⟩).map_eq]
      rw [show U i = pitMap ∘ pairMap i hi from funext fun p ↦ by simp [U, pairMap, hi],
        show U 0 = pitMap ∘ pairMap 0 hk_pos from funext fun p ↦ by simp [U, pairMap, hk_pos],
        ← Measure.map_map hpit_meas (hp_meas i hi),
        ← Measure.map_map hpit_meas (hp_meas 0 hk_pos), hp_eq i hi, hp_eq 0 hk_pos]
    have hθ_law (j : Fin k) (r : Fin l) :
        P'.map (fun p : Ω × (Fin k → Fin l → ℝ) ↦ p.2 j r) = unitUniformMeasure := by
      rw [show (fun p : Ω × (Fin k → Fin l → ℝ) ↦ p.2 j r) =
          (fun θ : Fin l → ℝ ↦ θ r) ∘ ((fun θ : Fin k → Fin l → ℝ ↦ θ j) ∘ Prod.snd) from rfl,
        ← Measure.map_map (measurable_pi_apply r) ((measurable_pi_apply j).comp measurable_snd),
        ← Measure.map_map (measurable_pi_apply j) measurable_snd, measurePreserving_snd.map_eq,
        (measurePreserving_eval (fun _ : Fin k ↦ ν_coord) j).map_eq,
        (measurePreserving_eval (fun _ : Fin l ↦ unitUniformMeasure) r).map_eq]
    have hae_θ (j : Fin k) : ∀ᵐ p ∂P', ∀ r : Fin l, p.2 j r ∈ Set.Icc (0 : ℝ) 1 :=
      ae_all_iff.mpr fun r ↦ (ae_map_iff ((measurable_pi_apply r).comp
        ((measurable_pi_apply j).comp measurable_snd)).aemeasurable measurableSet_Icc).mp
        (hθ_law j r ▸ ae_mem_Icc_unitUniformMeasure)
    have hY_cdf (j : Fin k) (r : Fin l) (y : ℝ) :
        P'.real {p : Ω × (Fin k → Fin l → ℝ) | (Y j.val p.1 r : ℝ) ≤ y} = F r y := by
      have hm_yr := (measurable_cubeCoordReal r).comp (hY_meas j.val j.isLt)
      change P'.real (Prod.fst ⁻¹' (((fun z : Cube01 l ↦ (z r : ℝ)) ∘ Y j.val) ⁻¹' Set.Iic y)) = _
      rw [← map_measureReal_apply measurable_fst (hm_yr measurableSet_Iic),
        measurePreserving_fst.map_eq, Set.preimage_comp,
        ← map_measureReal_apply (hY_meas j.val j.isLt)
            ((measurable_cubeCoordReal r) measurableSet_Iic),
        hiid j.val j.isLt]; simp only [F, cubeMarginalUnitCdf_def, cdf_eq_real]
      rw [map_measureReal_apply (measurable_cubeCoordReal r) measurableSet_Iic]
    have hU_lip : HasLipschitzCubeMarginals (P'.map (U 0)) := by
      have : IsProbabilityMeasure (P'.map (U 0)) :=
        (Measure.isProbabilityMeasure_map_iff (hU_meas 0 hk_pos).aemeasurable).mpr inferInstance
      refine hasLipschitzCubeMarginals_of_uniform_marginals fun r t ↦ ?_
      let j0 : Fin k := ⟨0, hk_pos⟩
      have hset_eq : (U 0) ⁻¹' {z : Cube01 l | z r ≤ t} =ᵐ[P']
          {p : Ω × (Fin k → Fin l → ℝ) |
            distributionalTransform (F r) (Y 0 p.1 r : ℝ) (p.2 j0 r) ≤ (t : ℝ)} :=
        (hae_θ j0).mono fun p hp ↦ by
          change (U 0 p r : ℝ) ≤ (t : ℝ) ↔
            distributionalTransform (F r) (Y 0 p.1 r : ℝ) (p.2 j0 r) ≤ (t : ℝ)
          simp only [U, hk_pos, ↓reduceDIte, pitMap, j0]
          rw [congrArg Subtype.val (Set.projIcc_of_mem zero_le_one
            (distributionalTransform_mem_Icc (hF r) _ (hp r)))]
      rw [cubeMarginalCdf_eq_measureReal, map_measureReal_apply (hU_meas 0 hk_pos)
        (isClosed_le (continuous_apply r) continuous_const).measurableSet]
      change P'.real ((U 0) ⁻¹' {z : Cube01 l | z r ≤ t}) = _
      rw [measureReal_congr hset_eq]
      exact distributionalTransform_measureReal_le (hF r)
        ((measurable_cubeCoordReal r).comp ((hY_meas 0 hk_pos).comp measurable_fst))
        ((measurable_pi_apply r).comp ((measurable_pi_apply j0).comp measurable_snd))
        (fun y ↦ by simpa only [Function.comp_def, j0] using hY_cdf j0 r y) (hθ_law j0 r)
        (indepFun_prod (μ := P) (ν := ν) ((measurable_cubeCoordReal r).comp (hY_meas 0 hk_pos))
          ((measurable_pi_apply r).comp (measurable_pi_apply j0))) t.property
    have hae_all : ∀ᵐ p ∂P', ∀ i < k, ∀ x : Cube01 l, cubeQuadrantIndicator x (Y i p.1) =
        cubeQuadrantIndicator (cubeMarginalMap (P.map (Y 0)) x) (U i p) := by
      have hae_i (j : Fin k) : ∀ᵐ p ∂P', ∀ x : Cube01 l, cubeQuadrantIndicator x (Y j.val p.1) =
          cubeQuadrantIndicator (cubeMarginalMap (P.map (Y 0)) x) (U j.val p) := by
        have hae_rec (r : Fin l) : ∀ᵐ p ∂P', unitQuantile (F r)
            (distributionalTransform (F r) (Y j.val p.1 r : ℝ) (p.2 j r)) = (Y j.val p.1 r : ℝ) :=
          ae_unitQuantile_distributionalTransform_eq (hF r)
            ((measurable_cubeCoordReal r).comp ((hY_meas j.val j.isLt).comp measurable_fst))
            ((measurable_pi_apply r).comp ((measurable_pi_apply j).comp measurable_snd))
            (hY_cdf j r) (hθ_law j r)
        filter_upwards [hae_θ j, ae_all_iff.mpr hae_rec] with p hpθ hprec x
        have hiff : Y j.val p.1 ∈ cubeQuadrant x ↔
            U j.val p ∈ cubeQuadrant (cubeMarginalMap (P.map (Y 0)) x) := forall_congr' fun r ↦ by
          have hpU : (U j.val p r : ℝ) =
              distributionalTransform (F r) (Y j.val p.1 r : ℝ) (p.2 j r) := by
            simp only [U, j.isLt, ↓reduceDIte, pitMap]
            exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one
              (distributionalTransform_mem_Icc (hF r) _ (hpθ r)))
          change (Y j.val p.1 r : ℝ) ≤ (x r : ℝ) ↔
            (U j.val p r : ℝ) ≤ cubeMarginalCdf (P.map (Y 0)) r (x r)
          rw [← hprec r, ← hpU, unitQuantile_le_iff (hF r) (U j.val p r).property.2 (x r).property]
          dsimp only [F]; rw [cubeMarginalUnitCdf_coe]
        by_cases hx : Y j.val p.1 ∈ cubeQuadrant x
        · rw [cubeQuadrantIndicator_of_mem hx, cubeQuadrantIndicator_of_mem (hiff.mp hx)]
        · rw [cubeQuadrantIndicator_of_notMem hx, cubeQuadrantIndicator_of_notMem (mt hiff.mpr hx)]
      filter_upwards [ae_all_iff.mpr hae_i] with p hp i hi x; exact hp ⟨i, hi⟩ x
    refine ⟨Ω × (Fin k → Fin l → ℝ), inferInstance, P', inferInstance, Prod.fst, U,
      measurePreserving_fst, hU_meas, hU_meas 0 hk_pos, hU_ind, hU_iid, hU_lip,
      fun _ ↦ ⟨hae_all, fun x ↦ ?_⟩⟩
    have hlhs : ∫ p, cubeQuadrantIndicator x (Y 0 p.1) ∂P' = cubeCdf (P.map (Y 0)) x := by
      change ∫ p, (cubeQuadrantIndicator x ∘ Y 0) (Prod.fst p) ∂P' = _
      rw [← integral_map measurable_fst.aemeasurable
          ((measurable_cubeQuadrantIndicator x).comp (hY_meas 0 hk_pos)).aestronglyMeasurable,
        (measurePreserving_fst (μ := P) (ν := ν)).map_eq]
      dsimp only [Function.comp_def]
      rw [← integral_cubeQuadrantIndicator (P.map (Y 0)) x,
        integral_map (hY_meas 0 hk_pos).aemeasurable
          (measurable_cubeQuadrantIndicator x).aestronglyMeasurable]
    rw [← hlhs, ← integral_cubeQuadrantIndicator, integral_map (hU_meas 0 hk_pos).aemeasurable
      (measurable_cubeQuadrantIndicator _).aestronglyMeasurable]
    exact integral_congr_ae (hae_all.mono fun p hp ↦ hp 0 hk_pos x)

private lemma exists_coupled_continuous_approx {l : ℕ}
    {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    {Y : (n : ℕ) → ℕ → Ω n → Cube01 l} (hY_meas : ∀ n, ∀ i < k n, Measurable (Y n i))
    (hindep : ∀ n, iIndepFun ((Finset.range (k n)).restrict (Y n)) (P n))
    (hiid : ∀ n, ∀ i < k n, (P n).map (Y n i) = (P n).map (Y n 0))
    {μ : Measure (Cube01 l)} [IsProbabilityMeasure μ] (hcont : Continuous (cubeCdf μ))
    (hJ : TendstoUniformly (fun n ↦ cubeCdf ((P n).map (Y n 0))) (cubeCdf μ) atTop) :
    ∃ (Ω_big : ℕ → Type u) (_ : ∀ n, MeasurableSpace (Ω_big n))
      (P_big : (n : ℕ) → Measure (Ω_big n)) (_ : ∀ n, IsProbabilityMeasure (P_big n))
      (π : (n : ℕ) → Ω_big n → Ω n) (W_hat : (n : ℕ) → Ω_big n → C(Cube01 l, ℝ)),
      (∀ n, MeasurePreserving (π n) (P_big n) (P n)) ∧
      TendstoInDistribution W_hat atTop id P_big
        (pinnedBridgeLaw μ hcont : Measure C(Cube01 l, ℝ)) ∧
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P_big n).real {p | ε ≤ sSup (Set.range fun x ↦
        |empV (k n) (Y n) ((P n).map (Y n 0)) (π n p) x - W_hat n p x|)}) atTop (𝓝 0) := by
  choose Ω_big _ P_big _ π U hrow using fun n ↦
    exists_row_sklar_pit_coupling (P n) (k n) (hY_meas n) (hindep n) (hiid n)
  let V_tilde (n : ℕ) (p : Ω_big n) : C(Cube01 l, ℝ) :=
    cubeMultilinearInterp (k n) (empV (k n) (U n) ((P_big n).map (U n 0)) p)
  have hV_meas (n : ℕ) : Measurable (V_tilde n) :=
    (ContinuousMap.measurable_iff_eval_of_dense dense_univ).mpr fun x _ ↦
      Finset.measurable_sum _ fun _ _ ↦ measurable_const.mul <| measurable_const.mul
        ((measurable_const.mul (Finset.measurable_sum _ fun i hi ↦
          (measurable_cubeQuadrantIndicator _).comp
            ((hrow n).2.1 i (Finset.mem_range.mp hi)))).sub measurable_const)
  let ψ : C(Cube01 l, Cube01 l) := ⟨cubeMarginalMap μ, continuous_cubeMarginalMap hcont⟩
  let Ψ : C(Cube01 l, ℝ) → C(Cube01 l, ℝ) := fun g ↦ g.comp ψ
  have hΨ_cont : Continuous Ψ := ContinuousMap.continuous_precomp ψ
  let W_hat (n : ℕ) (p : Ω_big n) : C(Cube01 l, ℝ) := Ψ (V_tilde n p)
  have hW_meas (n : ℕ) : Measurable (W_hat n) := hΨ_cont.measurable.comp (hV_meas n)
  have hTight_V : IsTightMeasureSet (Set.range fun n ↦ (P_big n).map (V_tilde n)) :=
    isTightMeasureSet_range_map_cubeMultilinearInterp k (fun n ↦ (hrow n).2.1)
      (fun n ↦ (hrow n).2.2.2.1) (fun n ↦ (hrow n).2.2.2.2.1) (fun n ↦ (hrow n).2.2.2.2.2.1)
  have hTight_W : IsTightMeasureSet (Set.range fun n ↦ (P_big n).map (W_hat n)) := by
    rw [show (Set.range fun n ↦ (P_big n).map (W_hat n)) = (fun Q : Measure C(Cube01 l, ℝ) ↦
        Q.map Ψ) '' Set.range fun n ↦ (P_big n).map (V_tilde n) from by
      ext Q; simp only [Set.mem_range, Set.mem_image, W_hat]
      exact ⟨fun ⟨n, h⟩ ↦ ⟨_, ⟨n, rfl⟩, h ▸ Measure.map_map hΨ_cont.measurable (hV_meas n)⟩,
        fun ⟨_, ⟨n, rfl⟩, h⟩ ↦ ⟨n, h ▸ (Measure.map_map hΨ_cont.measurable (hV_meas n)).symm⟩⟩]
    exact hTight_V.map hΨ_cont
  have hdisc : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P_big n).real {p | ε ≤ sSup (Set.range fun x ↦
      |empV (k n) (Y n) ((P n).map (Y n 0)) (π n p) x - W_hat n p x|)}) atTop (𝓝 0) := by
    intro ε hε; rw [Metric.tendsto_nhds]; intro η hη
    obtain ⟨δ, hδ, hmod⟩ := hTight_V.exists_measure_continuity_modulus_le (ε / 3) (by positivity)
      (ENNReal.ofReal (η / 2)) (ENNReal.ofReal_pos.mpr (by positivity))
    obtain ⟨N₁, hN₁⟩ := (Metric.tendstoUniformly_iff.mp hJ δ hδ).exists_forall_of_atTop
    have hinterp := tendsto_measureReal_sSup_abs_cubeEmpiricalProcess_sub_interp_ge hk
      (fun n ↦ (hrow n).2.1) (fun n ↦ (hrow n).2.2.2.1) (fun n ↦ (hrow n).2.2.2.2.1)
      (fun n ↦ (hrow n).2.2.2.2.2.1) (ε := ε / 3) (by positivity)
    filter_upwards [hk.eventually (eventually_ge_atTop 1), eventually_ge_atTop N₁,
      hinterp.eventually (gt_mem_nhds (half_pos hη))] with n hk1 hn1 hi_lt
    have : IsProbabilityMeasure ((P n).map (Y n 0)) :=
      (Measure.isProbabilityMeasure_map_iff (hY_meas n 0 hk1).aemeasurable).mpr inferInstance
    let ψ_n : Cube01 l → Cube01 l := cubeMarginalMap ((P n).map (Y n 0))
    have hψ_dist (x : Cube01 l) : dist (ψ_n x) (ψ x) < δ := (dist_pi_lt_iff hδ).mpr fun r ↦ by
      change dist (cubeMarginalCdf ((P n).map (Y n 0)) r (x r)) (cubeMarginalCdf μ r (x r)) < δ
      simpa [cubeMarginalCdf_def, dist_comm] using hN₁ n hn1 (Function.update 1 r (x r))
    obtain ⟨hae_ind, hsklar⟩ := (hrow n).2.2.2.2.2.2 hk1
    let E_null : Set (Ω_big n) := {p | ¬ (∀ i < k n, ∀ x : Cube01 l,
      cubeQuadrantIndicator x (Y n i (π n p)) = cubeQuadrantIndicator (ψ_n x) (U n i p))}
    let E_int : Set (Ω_big n) := {p | ε / 3 ≤ sSup (Set.range fun u : Cube01 l ↦
      |empV (k n) (U n) ((P_big n).map (U n 0)) p u - V_tilde n p u|)}
    let M_set : Set C(Cube01 l, ℝ) := {γ | ∃ s t, dist s t < δ ∧ ε / 3 ≤ dist (γ s) (γ t)}
    let E_mod : Set (Ω_big n) := V_tilde n ⁻¹' M_set
    have hsub : {p : Ω_big n | ε ≤ sSup (Set.range fun x : Cube01 l ↦
        |empV (k n) (Y n) ((P n).map (Y n 0)) (π n p) x - W_hat n p x|)} ⊆
        E_null ∪ E_int ∪ E_mod := by
      intro p hp
      by_cases hpE : p ∈ E_null
      · exact Or.inl (Or.inl hpE)
      · have hp_good : ∀ i < k n, ∀ x : Cube01 l,
            cubeQuadrantIndicator x (Y n i (π n p)) = cubeQuadrantIndicator (ψ_n x) (U n i p) := by
          simpa [E_null] using hpE
        have hV_eq (x : Cube01 l) : empV (k n) (Y n) ((P n).map (Y n 0)) (π n p) x =
            empV (k n) (U n) ((P_big n).map (U n 0)) p (ψ_n x) := by
          simp only [empV, cubeEmpiricalProcess_def, cubeEmpiricalCdf_def]
          rw [Finset.sum_congr rfl fun i hi ↦ hp_good i (Finset.mem_range.mp hi) x, ← hsklar x]
        have hbdd_int := bddAbove_range_abs_cubeEmpiricalProcess_sub (k n) (U n)
          ((P_big n).map (U n 0)) p (V_tilde n p) (ContinuousMap.norm_coe_le_norm (V_tilde n p))
        obtain ⟨_, ⟨x, rfl⟩, hx_gt⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _)
          ((show (2 * ε / 3 : ℝ) < ε by linarith).trans_le hp)
        dsimp only at hx_gt; have hW : W_hat n p x = V_tilde n p (ψ x) := rfl
        rw [hV_eq x, hW] at hx_gt
        have htri : 2 * ε / 3 < |empV (k n) (U n) ((P_big n).map (U n 0)) p (ψ_n x) -
            V_tilde n p (ψ_n x)| + |V_tilde n p (ψ_n x) - V_tilde n p (ψ x)| := by
          linarith [abs_sub_le (empV (k n) (U n) ((P_big n).map (U n 0)) p (ψ_n x))
            (V_tilde n p (ψ_n x)) (V_tilde n p (ψ x))]
        by_cases h1 : ε / 3 ≤ |empV (k n) (U n) ((P_big n).map (U n 0)) p (ψ_n x) -
            V_tilde n p (ψ_n x)|
        · exact Or.inl (Or.inr (h1.trans (le_csSup hbdd_int ⟨ψ_n x, rfl⟩)))
        · exact Or.inr ⟨ψ_n x, ψ x, hψ_dist x, by rw [Real.dist_eq]; linarith⟩
    have hE_null : (P_big n).real E_null = 0 := by
      rw [measureReal_def, ae_iff.mp hae_ind, ENNReal.toReal_zero]
    have hE_mod : (P_big n).real E_mod ≤ η / 2 := by
      rw [measureReal_def]; exact ENNReal.toReal_le_of_le_ofReal (by positivity)
        ((Measure.le_map_apply (μ := P_big n) (hV_meas n).aemeasurable M_set).trans
          (hmod ((P_big n).map (V_tilde n)) ⟨n, rfl⟩))
    have hle_enn : P_big n {p : Ω_big n | ε ≤ sSup (Set.range fun x : Cube01 l ↦
        |empV (k n) (Y n) ((P n).map (Y n 0)) (π n p) x - W_hat n p x|)} ≤
        P_big n E_null + P_big n E_int + P_big n E_mod :=
      (measure_mono hsub).trans
        ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
    have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
      ⟨measure_ne_top _ _, measure_ne_top _ _⟩, measure_ne_top _ _⟩) hle_enn
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
      (measure_ne_top _ _), ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h1
    change (P_big n).real _ ≤ (P_big n).real E_null + (P_big n).real E_int +
      (P_big n).real E_mod at h1
    have hbound : (P_big n).real {p : Ω_big n | ε ≤ sSup (Set.range fun x : Cube01 l ↦
        |empV (k n) (Y n) ((P n).map (Y n 0)) (π n p) x - W_hat n p x|)} < η := by linarith
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hFDD_W (T : Finset (Cube01 l)) :
      TendstoInDistribution (fun n ↦ ContinuousMap.evalFinset T ∘ W_hat n) atTop
        (ContinuousMap.evalFinset T) P_big (pinnedBridgeLaw μ hcont : Measure C(Cube01 l, ℝ)) := by
    have hFDD_Y := tendstoInDistribution_evalFinset_cubeEmpiricalProcess hk hY_meas hindep hiid
      hcont (fun x ↦ hJ.tendsto_at x) T
    let V_eval (n : ℕ) (p : Ω_big n) (x : T) : ℝ :=
      empV (k n) (Y n) ((P n).map (Y n 0)) (π n p) x.val
    have hFDD_V : TendstoInDistribution V_eval atTop (ContinuousMap.evalFinset T) P_big
        (pinnedBridgeLaw μ hcont : Measure C(Cube01 l, ℝ)) := by
      have hm_base (n : ℕ) : Measurable (fun ω (x : T) ↦
          empV (k n) (Y n) ((P n).map (Y n 0)) ω x.val) := measurable_pi_iff.mpr fun x ↦ by
        simp only [empV, cubeEmpiricalProcess_def, cubeEmpiricalCdf_def]
        exact measurable_const.mul ((measurable_const.mul (Finset.measurable_sum _ fun i hi ↦
          (measurable_cubeQuadrantIndicator x.val).comp
            (hY_meas n i (Finset.mem_range.mp hi)))).sub measurable_const)
      refine ⟨fun n ↦ ((hm_base n).comp (hrow n).1.measurable).aemeasurable,
        hFDD_Y.aemeasurable_limit, hFDD_Y.tendsto.congr fun n ↦
          ProbabilityMeasure.toMeasure_injective ?_⟩
      simp only [Measure.coe_toProbabilityMeasure]
      change _ = (P_big n).map ((fun ω (x : T) ↦
        empV (k n) (Y n) ((P n).map (Y n 0)) ω x.val) ∘ π n)
      rw [← Measure.map_map (hm_base n) (hrow n).1.measurable, (hrow n).1.map_eq]
    refine tendstoInDistribution_of_tendsto_measure_dist_ge hFDD_V
      (fun n ↦ ((ContinuousMap.measurable_evalFinset T).comp (hW_meas n)).aemeasurable)
      fun ε hε ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hdisc ε hε)
        (Eventually.of_forall fun _ ↦ measureReal_nonneg) (Eventually.of_forall fun n ↦
          measureReal_mono (fun p hp ↦ ?_) (measure_ne_top _ _))
    have hbdd := bddAbove_range_abs_cubeEmpiricalProcess_sub (k n) (Y n) ((P n).map (Y n 0))
      (π n p) (W_hat n p) (ContinuousMap.norm_coe_le_norm (W_hat n p))
    exact hp.trans ((dist_pi_le_iff (le_csSup_of_le hbdd ⟨0, rfl⟩ (abs_nonneg _))).mpr fun a ↦ by
      simpa [Real.dist_eq, abs_sub_comm, ContinuousMap.evalFinset_apply, V_eval] using
        le_csSup hbdd ⟨a.val, rfl⟩)
  exact ⟨Ω_big, inferInstance, P_big, inferInstance, π, W_hat, fun n ↦ (hrow n).1,
    tendstoInDistribution_continuousMap_iff_isTightMeasureSet_and_forall_finset.mpr
      ⟨hTight_W, hFDD_W⟩, hdisc⟩

end ContinuousApproximation

/-! ### 3. Multivariate Empirical Functional CLTs in Davydov–Zitikis Spaces -/

section MultivariateFunctionalCLT

private lemma tendstoInDistribution_of_dist_le_sSup {l : ℕ} {D : Type*}
    [MetricSpace D] [MeasurableSpace D] [BorelSpace D] [DavydovZitikisSpace l D]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'}
    [IsProbabilityMeasure μ'] {Z : Ω' → D} {G H : (n : ℕ) → Ω n → D}
    (hH : TendstoInDistribution H atTop Z P μ') (hG_ae : ∀ n, AEMeasurable (G n) (P n))
    (hpert : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real {ω | ε ≤ sSup (Set.range
      fun x : Cube01 l ↦ |DavydovZitikisSpace.eval (G n ω) x -
        DavydovZitikisSpace.eval (H n ω) x|)}) atTop (𝓝 0)) :
    TendstoInDistribution G atTop Z P μ' := by
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hH hG_ae fun ε hε ↦ ?_
  let C : ℝ := DavydovZitikisSpace.distBoundConst (l := l) (D := D)
  rcases eq_or_lt_of_le (DavydovZitikisSpace.distBoundConst_nonneg (l := l) (D := D)) with hC0 | hC
  · refine tendsto_const_nhds.congr fun n ↦ ?_
    have hemp : {ω : Ω n | ε ≤ dist (G n ω) (H n ω)} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hω ↦ by
        have hle := DavydovZitikisSpace.dist_le_const_mul_sSup (G n ω) (H n ω)
        rw [show DavydovZitikisSpace.distBoundConst (l := l) (D := D) = 0 from hC0.symm,
          zero_mul] at hle; linarith [hω.trans hle]
    rw [hemp, measureReal_empty]
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hpert (ε / C) (div_pos hε hC)) (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (Eventually.of_forall fun n ↦ measureReal_mono (fun ω hω ↦ (div_le_iff₀' hC).mpr
        (hω.trans (DavydovZitikisSpace.dist_le_const_mul_sSup (G n ω) (H n ω))))
        (measure_ne_top _ _))

/-- **Triangular-array multivariate empirical functional central limit theorem**: in any Polish
Davydov–Zitikis space `D` on `Cube01 l`, if `k n → ∞` and the row cube CDFs
`cubeCdf ((P n).map (Y n 0))` converge uniformly on `Cube01 l` to the continuous CDF `cubeCdf μ`,
then `cubeEmpiricalProcessD D (k n) (Y n) ((P n).map (Y n 0))` converges in distribution under
`P n` to `DavydovZitikisSpace.ofContinuous` pushed forward from `pinnedBridgeLaw μ hcont`. -/
theorem tendstoInDistribution_cubeEmpiricalProcessD {l : ℕ} (D : Type*)
    [MetricSpace D] [MeasurableSpace D] [BorelSpace D] [DavydovZitikisSpace l D]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    {Y : (n : ℕ) → ℕ → Ω n → Cube01 l} (hY_meas : ∀ n, ∀ i < k n, Measurable (Y n i))
    (hindep : ∀ n, iIndepFun ((Finset.range (k n)).restrict (Y n)) (P n))
    (hiid : ∀ n, ∀ i < k n, (P n).map (Y n i) = (P n).map (Y n 0))
    {μ : Measure (Cube01 l)} [IsProbabilityMeasure μ] (hcont : Continuous (cubeCdf μ))
    (hJ : TendstoUniformly (fun n ↦ cubeCdf ((P n).map (Y n 0))) (cubeCdf μ) atTop) :
    TendstoInDistribution
      (fun n ω ↦ cubeEmpiricalProcessD D (k n) (Y n) ((P n).map (Y n 0)) ω)
      atTop (DavydovZitikisSpace.ofContinuous : C(Cube01 l, ℝ) → D) P
      (pinnedBridgeLaw μ hcont : Measure C(Cube01 l, ℝ)) := by
  obtain ⟨Ω_big, _, P_big, _, π, W_hat, hmp, hW_conv, hdisc⟩ :=
    exists_coupled_continuous_approx hk hY_meas hindep hiid hcont hJ
  let Φ : (n : ℕ) → Ω n → D :=
    fun n ω ↦ cubeEmpiricalProcessD D (k n) (Y n) ((P n).map (Y n 0)) ω
  have hΦ_meas (n : ℕ) : Measurable (Φ n) :=
    measurable_cubeEmpiricalProcessD D (k n) (hY_meas n) ((P n).map (Y n 0))
  exact tendstoInDistribution_of_measurePreserving hmp hΦ_meas <|
    tendstoInDistribution_of_dist_le_sSup
      (hW_conv.continuous_comp (DavydovZitikisSpace.continuous_ofContinuous (l := l) (D := D)))
      (fun n ↦ ((hΦ_meas n).comp (hmp n).measurable).aemeasurable)
      fun ε hε ↦ by simpa [Φ, eval_cubeEmpiricalProcessD,
        DavydovZitikisSpace.eval_ofContinuous] using hdisc ε hε

/-- **Metric Slutsky perturbation in any Davydov–Zitikis space**: any a.e.-measurable sequence
`G n : Ω n → D` satisfying `sup_x |eval (G n ω) x - V_n(ω, x)| → 0` in `P n`-probability
converges in distribution to `ofContinuous` under `pinnedBridgeLaw μ hcont`. -/
theorem tendstoInDistribution_davydovZitikis_of_sSup_sub_tendsto {l : ℕ} (D : Type*)
    [MetricSpace D] [MeasurableSpace D] [BorelSpace D] [DavydovZitikisSpace l D]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    {Y : (n : ℕ) → ℕ → Ω n → Cube01 l} (hY_meas : ∀ n, ∀ i < k n, Measurable (Y n i))
    (hindep : ∀ n, iIndepFun ((Finset.range (k n)).restrict (Y n)) (P n))
    (hiid : ∀ n, ∀ i < k n, (P n).map (Y n i) = (P n).map (Y n 0))
    {μ : Measure (Cube01 l)} [IsProbabilityMeasure μ] (hcont : Continuous (cubeCdf μ))
    (hJ : TendstoUniformly (fun n ↦ cubeCdf ((P n).map (Y n 0))) (cubeCdf μ) atTop)
    {G : (n : ℕ) → Ω n → D} (hG_ae : ∀ n, AEMeasurable (G n) (P n))
    (hG_pert : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real {ω | ε ≤
      sSup (Set.range fun x : Cube01 l ↦ |DavydovZitikisSpace.eval (G n ω) x -
        cubeEmpiricalProcess (k n) (Y n) (cubeCdf ((P n).map (Y n 0))) ω x|)})
      atTop (𝓝 0)) :
    TendstoInDistribution G atTop (DavydovZitikisSpace.ofContinuous : C(Cube01 l, ℝ) → D) P
      (pinnedBridgeLaw μ hcont : Measure C(Cube01 l, ℝ)) :=
  tendstoInDistribution_of_dist_le_sSup
    (tendstoInDistribution_cubeEmpiricalProcessD D hk hY_meas hindep hiid hcont hJ) hG_ae
    fun ε hε ↦ by simpa only [eval_cubeEmpiricalProcessD] using hG_pert ε hε

/-- **Centering replacement with a random distribution function `M_n`**: if `G_n` has point
evaluations `√(k n) * (H_{k_n, Y_n}(ω, x) - M_n(ω, x))` and
`√(k n) * sup_x |M_n(ω, x) - J_n(x)| → 0` in `P n`-probability, then `G_n →ᵈ ofContinuous`
under `pinnedBridgeLaw μ hcont`. -/
theorem tendstoInDistribution_davydovZitikis_of_randomCdf {l : ℕ} (D : Type*)
    [MetricSpace D] [MeasurableSpace D] [BorelSpace D] [DavydovZitikisSpace l D]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    {Y : (n : ℕ) → ℕ → Ω n → Cube01 l} (hY_meas : ∀ n, ∀ i < k n, Measurable (Y n i))
    (hindep : ∀ n, iIndepFun ((Finset.range (k n)).restrict (Y n)) (P n))
    (hiid : ∀ n, ∀ i < k n, (P n).map (Y n i) = (P n).map (Y n 0))
    {μ : Measure (Cube01 l)} [IsProbabilityMeasure μ] (hcont : Continuous (cubeCdf μ))
    (hJ : TendstoUniformly (fun n ↦ cubeCdf ((P n).map (Y n 0))) (cubeCdf μ) atTop)
    {G : (n : ℕ) → Ω n → D} (hG_ae : ∀ n, AEMeasurable (G n) (P n))
    {M : (n : ℕ) → Ω n → Cube01 l → ℝ}
    (hG_eval : ∀ n ω x, DavydovZitikisSpace.eval (G n ω) x =
      √(k n : ℝ) * (cubeEmpiricalCdf (k n) (Y n) ω x - M n ω x))
    (hM_rate : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real {ω | ε ≤
      √(k n : ℝ) * sSup (Set.range fun x : Cube01 l ↦
        |M n ω x - cubeCdf ((P n).map (Y n 0)) x|)}) atTop (𝓝 0)) :
    TendstoInDistribution G atTop (DavydovZitikisSpace.ofContinuous : C(Cube01 l, ℝ) → D) P
      (pinnedBridgeLaw μ hcont : Measure C(Cube01 l, ℝ)) := by
  refine tendstoInDistribution_davydovZitikis_of_sSup_sub_tendsto D hk hY_meas hindep hiid
    hcont hJ hG_ae fun ε hε ↦ (hM_rate ε hε).congr fun n ↦ congrArg (P n).real (Set.ext fun ω ↦ ?_)
  have heq : (Set.range fun x : Cube01 l ↦ |DavydovZitikisSpace.eval (G n ω) x -
      cubeEmpiricalProcess (k n) (Y n) (cubeCdf ((P n).map (Y n 0))) ω x|) =
      ((fun t ↦ √(k n : ℝ) * t) '' Set.range fun x : Cube01 l ↦
        |M n ω x - cubeCdf ((P n).map (Y n 0)) x|) := by
    ext r; simp only [Set.mem_range, Set.mem_image]
    have hpt (x : Cube01 l) : |DavydovZitikisSpace.eval (G n ω) x -
        cubeEmpiricalProcess (k n) (Y n) (cubeCdf ((P n).map (Y n 0))) ω x| =
        √(k n : ℝ) * |M n ω x - cubeCdf ((P n).map (Y n 0)) x| := by
      rw [hG_eval, cubeEmpiricalProcess_def, ← mul_sub,
        show cubeEmpiricalCdf (k n) (Y n) ω x - M n ω x -
          (cubeEmpiricalCdf (k n) (Y n) ω x - cubeCdf ((P n).map (Y n 0)) x) =
          -(M n ω x - cubeCdf ((P n).map (Y n 0)) x) by ring,
        abs_mul, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨_, ⟨x, rfl⟩, hx ▸ (hpt x).symm⟩, fun ⟨_, ⟨x, rfl⟩, hx⟩ ↦ ⟨x, hx ▸ hpt x⟩⟩
  have hsmul := Real.sSup_smul_of_nonneg (Real.sqrt_nonneg (k n : ℝ))
    (Set.range fun x : Cube01 l ↦ |M n ω x - cubeCdf ((P n).map (Y n 0)) x|)
  rw [smul_eq_mul] at hsmul; simp only [Set.mem_ofPred_eq]; rw [heq, ← hsmul]; rfl

/-- **Centering replacement with the limiting CDF `cubeCdf μ`**: if
`√(k n) * sup_x |J_n x - F_μ x| → 0`, then recentering at `μ` preserves convergence in
distribution to `ofContinuous` under `pinnedBridgeLaw μ hcont`. -/
theorem tendstoInDistribution_cubeEmpiricalProcessD_limitCdf {l : ℕ} (D : Type*)
    [MetricSpace D] [MeasurableSpace D] [BorelSpace D] [DavydovZitikisSpace l D]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    {Y : (n : ℕ) → ℕ → Ω n → Cube01 l} (hY_meas : ∀ n, ∀ i < k n, Measurable (Y n i))
    (hindep : ∀ n, iIndepFun ((Finset.range (k n)).restrict (Y n)) (P n))
    (hiid : ∀ n, ∀ i < k n, (P n).map (Y n i) = (P n).map (Y n 0))
    {μ : Measure (Cube01 l)} [IsProbabilityMeasure μ] (hcont : Continuous (cubeCdf μ))
    (hRate : Tendsto (fun n ↦ √(k n : ℝ) * sSup (Set.range fun x : Cube01 l ↦
      |cubeCdf ((P n).map (Y n 0)) x - cubeCdf μ x|)) atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω ↦ cubeEmpiricalProcessD D (k n) (Y n) μ ω)
      atTop (DavydovZitikisSpace.ofContinuous : C(Cube01 l, ℝ) → D) P
      (pinnedBridgeLaw μ hcont : Measure C(Cube01 l, ℝ)) := by
  have hJ : TendstoUniformly (fun n ↦ cubeCdf ((P n).map (Y n 0))) (cubeCdf μ) atTop := by
    rw [Metric.tendstoUniformly_iff]; intro ε hε
    have hsup0 : Tendsto (fun n ↦ sSup (Set.range fun x : Cube01 l ↦
        |cubeCdf ((P n).map (Y n 0)) x - cubeCdf μ x|)) atTop (𝓝 0) := by
      have hinv := tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hk))
      simpa only [zero_mul] using (hinv.mul hRate).congr'
        ((hk.eventually (eventually_ge_atTop 1)).mono fun n _ ↦
          inv_mul_cancel_left₀ (by positivity : √(k n : ℝ) ≠ 0) _)
    filter_upwards [hsup0.eventually (gt_mem_nhds hε)] with n hn x
    have hbdd : BddAbove (Set.range fun z : Cube01 l ↦
        |cubeCdf ((P n).map (Y n 0)) z - cubeCdf μ z|) := by
      refine ⟨((P n).map (Y n 0)).real Set.univ + 1, fun _ ⟨z, hz⟩ ↦ hz ▸ ?_⟩
      have h1a := cubeCdf_nonneg ((P n).map (Y n 0)) z
      have h1b : cubeCdf ((P n).map (Y n 0)) z ≤ ((P n).map (Y n 0)).real Set.univ := by
        rw [cubeCdf_def]; exact measureReal_mono (Set.subset_univ _)
      exact abs_le.mpr ⟨by linarith [cubeCdf_le_one μ z], by linarith [cubeCdf_nonneg μ z]⟩
    rw [dist_comm, Real.dist_eq]; exact (le_csSup hbdd ⟨x, rfl⟩).trans_lt hn
  refine tendstoInDistribution_davydovZitikis_of_randomCdf D hk hY_meas hindep hiid hcont hJ
    (fun n ↦ (measurable_cubeEmpiricalProcessD D (k n) (hY_meas n) μ).aemeasurable)
    (M := fun _ _ ↦ cubeCdf μ)
    (fun n ω x ↦ by rw [eval_cubeEmpiricalProcessD, cubeEmpiricalProcess_def])
    fun ε hε ↦ tendsto_const_nhds.congr' ((hRate.eventually (gt_mem_nhds hε)).mono fun n hn ↦ by
      have hemp : {ω : Ω n | ε ≤ √(k n : ℝ) * sSup (Set.range fun x : Cube01 l ↦
          |cubeCdf μ x - cubeCdf ((P n).map (Y n 0)) x|)} = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ hω ↦ by
          simp_rw [abs_sub_comm (cubeCdf μ _) _] at hω; exact hn.not_ge hω
      dsimp only; rw [hemp, measureReal_empty])

/-- **Supremum-norm convergence in distribution in any Davydov–Zitikis space**:
`supNormD (cubeEmpiricalProcessD D (k n) (Y n) ((P n).map (Y n 0)) ω)` converges in distribution
to `‖·‖` under `pinnedBridgeLaw μ hcont`. -/
theorem tendstoInDistribution_supNormD_cubeEmpiricalProcessD {l : ℕ} (D : Type*)
    [MetricSpace D] [MeasurableSpace D] [BorelSpace D] [DavydovZitikisSpace l D]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    {Y : (n : ℕ) → ℕ → Ω n → Cube01 l} (hY_meas : ∀ n, ∀ i < k n, Measurable (Y n i))
    (hindep : ∀ n, iIndepFun ((Finset.range (k n)).restrict (Y n)) (P n))
    (hiid : ∀ n, ∀ i < k n, (P n).map (Y n i) = (P n).map (Y n 0))
    {μ : Measure (Cube01 l)} [IsProbabilityMeasure μ] (hcont : Continuous (cubeCdf μ))
    (hJ : TendstoUniformly (fun n ↦ cubeCdf ((P n).map (Y n 0))) (cubeCdf μ) atTop) :
    TendstoInDistribution
      (fun n ω ↦ DavydovZitikisSpace.supNormD
        (cubeEmpiricalProcessD D (k n) (Y n) ((P n).map (Y n 0)) ω))
      atTop (fun f : C(Cube01 l, ℝ) ↦ ‖f‖) P
      (pinnedBridgeLaw μ hcont : Measure C(Cube01 l, ℝ)) := by
  simpa only [Function.comp_def, DavydovZitikisSpace.supNormD_ofContinuous] using
    (tendstoInDistribution_cubeEmpiricalProcessD D hk hY_meas hindep hiid hcont
      hJ).comp_of_ae_continuousAt_eval
      (DavydovZitikisSpace.measurable_supNormD (l := l) (D := D))
      (Eventually.of_forall fun f ↦
        DavydovZitikisSpace.continuousAt_supNormD_ofContinuous (l := l) (D := D) f)

/-- **Uniform empirical supremum convergence in distribution (model-free)**: on `ℝ`,
`sup_x |cubeEmpiricalProcess (k n) (Y n) (cubeCdf ((P n).map (Y n 0))) ω x|` converges in
distribution under `P n` to `‖·‖` under `pinnedBridgeLaw μ hcont`. -/
theorem tendstoInDistribution_sSup_abs_cubeEmpiricalProcess {l : ℕ}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    {Y : (n : ℕ) → ℕ → Ω n → Cube01 l} (hY_meas : ∀ n, ∀ i < k n, Measurable (Y n i))
    (hindep : ∀ n, iIndepFun ((Finset.range (k n)).restrict (Y n)) (P n))
    (hiid : ∀ n, ∀ i < k n, (P n).map (Y n i) = (P n).map (Y n 0))
    {μ : Measure (Cube01 l)} [IsProbabilityMeasure μ] (hcont : Continuous (cubeCdf μ))
    (hJ : TendstoUniformly (fun n ↦ cubeCdf ((P n).map (Y n 0))) (cubeCdf μ) atTop) :
    TendstoInDistribution
      (fun n ω ↦ sSup (Set.range fun x : Cube01 l ↦
        |cubeEmpiricalProcess (k n) (Y n) (cubeCdf ((P n).map (Y n 0))) ω x|))
      atTop (fun f : C(Cube01 l, ℝ) ↦ ‖f‖) P
      (pinnedBridgeLaw μ hcont : Measure C(Cube01 l, ℝ)) := by
  obtain ⟨Ω_big, _, P_big, _, π, W_hat, hmp, hW_conv, hdisc⟩ :=
    exists_coupled_continuous_approx hk hY_meas hindep hiid hcont hJ
  let S : (n : ℕ) → Ω n → ℝ := fun n ω ↦ sSup (Set.range fun x : Cube01 l ↦
    |cubeEmpiricalProcess (k n) (Y n) (cubeCdf ((P n).map (Y n 0))) ω x|)
  have hS_meas (n : ℕ) : Measurable (S n) :=
    measurable_sSup_abs_cubeEmpiricalProcess (k n) (hY_meas n) ((P n).map (Y n 0))
  refine tendstoInDistribution_of_measurePreserving hmp hS_meas <|
    tendstoInDistribution_of_tendsto_measure_dist_ge (hW_conv.continuous_comp continuous_norm)
      (fun n ↦ ((hS_meas n).comp (hmp n).measurable).aemeasurable) fun ε hε ↦
        tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hdisc ε hε)
          (Eventually.of_forall fun _ ↦ measureReal_nonneg)
          (Eventually.of_forall fun n ↦ measureReal_mono (fun p hp ↦ ?_) (measure_ne_top _ _))
  have hbdd_V := bddAbove_range_abs_cubeEmpiricalProcess (k n) (Y n) ((P n).map (Y n 0)) (π n p)
  have hbdd_diff := bddAbove_range_abs_cubeEmpiricalProcess_sub (k n) (Y n)
    ((P n).map (Y n 0)) (π n p) (W_hat n p) (ContinuousMap.norm_coe_le_norm (W_hat n p))
  have hle1 : S n (π n p) ≤ sSup (Set.range fun x : Cube01 l ↦
        |empV (k n) (Y n) ((P n).map (Y n 0)) (π n p) x - W_hat n p x|) + ‖W_hat n p‖ :=
    csSup_le (Set.range_nonempty _) fun _ ⟨x, hx⟩ ↦ hx ▸ by
      have h1 := (abs_abs_sub_abs_le (empV (k n) (Y n) ((P n).map (Y n 0)) (π n p) x)
        (W_hat n p x)).trans' (le_abs_self _)
      have h2 := Real.norm_eq_abs ((W_hat n p) x) ▸ ContinuousMap.norm_coe_le_norm (W_hat n p) x
      linarith [le_csSup hbdd_diff ⟨x, rfl⟩]
  have hle2 : ‖W_hat n p‖ ≤ sSup (Set.range fun x : Cube01 l ↦
        |empV (k n) (Y n) ((P n).map (Y n 0)) (π n p) x - W_hat n p x|) + S n (π n p) :=
    (ContinuousMap.norm_le _ (add_nonneg (le_csSup_of_le hbdd_diff ⟨0, rfl⟩ (abs_nonneg _))
      (le_csSup_of_le hbdd_V ⟨0, rfl⟩ (abs_nonneg _)))).mpr fun x ↦ by
      rw [Real.norm_eq_abs]
      have h1 : |W_hat n p x| - |empV (k n) (Y n) ((P n).map (Y n 0)) (π n p) x| ≤
          |empV (k n) (Y n) ((P n).map (Y n 0)) (π n p) x - W_hat n p x| := by
        rw [abs_sub_comm]; exact (abs_abs_sub_abs_le _ _).trans' (le_abs_self _)
      linarith [le_csSup hbdd_diff ⟨x, rfl⟩, le_csSup hbdd_V ⟨x, rfl⟩]
  change ε ≤ dist (S n (π n p)) ‖W_hat n p‖ at hp; rw [Real.dist_eq] at hp
  exact hp.trans (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩)

end MultivariateFunctionalCLT

/-! ### 4. Positive Brownian Bridge Witness and Discontinuity Counterexample -/

section Witnesses

private def cubeOneUnifSeqMeasure : Measure (ℕ → Cube01 1) :=
  Measure.infinitePi fun _ ↦ (volume : Measure (Cube01 1))

private instance : IsProbabilityMeasure cubeOneUnifSeqMeasure :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi fun _ ↦ (volume : Measure (Cube01 1))))

/-- **Positive `[Nontrivial]` witness in `SkorokhodD01`**: i.i.d. uniform draws on `[0, 1]^ℕ`
converge in distribution in `SkorokhodD01` to the `stdBrownianBridgeMeasure`, and their uniform
supremum discrepancy converges in distribution to `‖·‖` under `stdBrownianBridgeMeasure` and
pointwise in CDF to `kolmogorovSmirnovCdf`. -/
theorem exists_tendstoInDistribution_cubeEmpiricalProcessD_stdBrownianBridge :
    Nontrivial (ℕ → Cube01 1) ∧ Nontrivial SkorokhodD01 ∧
      ∃ (P₀ : Measure (ℕ → Cube01 1)) (_ : IsProbabilityMeasure P₀),
        let Y₀ : ℕ → (ℕ → Cube01 1) → Cube01 1 := fun i ω ↦ ω i
        ∃ (_ : IsFiniteMeasure (P₀.map (Y₀ 0))),
        TendstoInDistribution
          (fun n ω ↦ cubeEmpiricalProcessD SkorokhodD01 (n + 1) Y₀ (P₀.map (Y₀ 0)) ω)
          atTop (DavydovZitikisSpace.ofContinuous ∘ continuousMapCube01OneEquiv.symm)
          (fun _ ↦ P₀) (stdBrownianBridgeMeasure : Measure C(I, ℝ)) ∧
        TendstoInDistribution
          (fun n ω ↦ sSup (Set.range fun x : Cube01 1 ↦
            |cubeEmpiricalProcess (n + 1) Y₀ (cubeCdf (P₀.map (Y₀ 0))) ω x|))
          atTop (fun γ : C(I, ℝ) ↦ ‖γ‖) (fun _ ↦ P₀)
          (stdBrownianBridgeMeasure : Measure C(I, ℝ)) ∧
        ∀ x : ℝ, Tendsto (fun n ↦ P₀.real {ω | sSup (Set.range fun t : Cube01 1 ↦
          |cubeEmpiricalProcess (n + 1) Y₀ (cubeCdf (P₀.map (Y₀ 0))) ω t|) ≤ x})
          atTop (𝓝 (kolmogorovSmirnovCdf x)) := by
  have hnt_pi : Nontrivial (ℕ → Cube01 1) := ⟨⟨fun _ _ ↦ 0, fun _ _ ↦ 1, fun h ↦ by
    have h0 := congrArg (fun ω : ℕ → Cube01 1 ↦ (ω 0 0 : ℝ)) h; norm_num at h0⟩⟩
  let P₀ : Measure (ℕ → Cube01 1) := cubeOneUnifSeqMeasure
  let Y₀ : ℕ → (ℕ → Cube01 1) → Cube01 1 := fun i ω ↦ ω i
  have : IsProbabilityMeasure (P₀.map (Y₀ 0)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply 0).aemeasurable).mpr inferInstance
  have hY_meas (n i : ℕ) (_ : i < n + 1) : Measurable (Y₀ i) := measurable_pi_apply i
  have hY_ind (n : ℕ) : iIndepFun ((Finset.range (n + 1)).restrict Y₀) P₀ :=
    (TauCeti.Probability.iIndepFun_eval_infinitePi
      (fun _ : ℕ ↦ (volume : Measure (Cube01 1)))).precomp
      (g := (Subtype.val : Finset.range (n + 1) → ℕ)) Subtype.val_injective
  have hY0_law : P₀.map (Y₀ 0) = (volume : Measure (Cube01 1)) :=
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ (volume : Measure (Cube01 1))) 0
  have hY_iid (n i : ℕ) (_ : i < n + 1) : P₀.map (Y₀ i) = P₀.map (Y₀ 0) := by
    dsimp only [P₀, cubeOneUnifSeqMeasure, Y₀]
    rw [Measure.infinitePi_map_eval _ i, Measure.infinitePi_map_eval _ 0]
  have hJ : TendstoUniformly (fun _ : ℕ ↦ cubeCdf (P₀.map (Y₀ 0)))
      (cubeCdf (volume : Measure (Cube01 1))) (atTop : Filter ℕ) :=
    Metric.tendstoUniformly_iff.mpr fun ε hε ↦ Eventually.of_forall fun _ x ↦ by
      simpa [hY0_law] using hε
  have hk : Tendsto (fun n : ℕ ↦ n + 1) atTop atTop := tendsto_add_atTop_nat 1
  have hD := tendstoInDistribution_cubeEmpiricalProcessD SkorokhodD01 hk hY_meas hY_ind hY_iid
    (μ := (volume : Measure (Cube01 1))) continuous_cubeCdf_volume hJ
  have hS := tendstoInDistribution_sSup_abs_cubeEmpiricalProcess hk hY_meas hY_ind hY_iid
    (μ := (volume : Measure (Cube01 1))) continuous_cubeCdf_volume hJ
  have hmap_bridge : (pinnedBridgeLaw (volume : Measure (Cube01 1)) continuous_cubeCdf_volume :
      Measure C(Cube01 1, ℝ)) =
      (stdBrownianBridgeMeasure : Measure C(I, ℝ)).map continuousMapCube01OneEquiv.symm := by
    have h1 := map_continuousMapCube01OneEquiv_pinnedBridgeLaw_volume_eq_stdWienerChord
    have h2 : (fun w : C(I, ℝ) ↦ (⟨fun t : I ↦ w t - (t : ℝ) * w 1,
        w.continuous.sub (continuous_subtypeVal.mul continuous_const)⟩ : C(I, ℝ))) =
        ⇑bridgeProjCLM := by ext w t; rfl
    rw [h2, ← coe_stdBrownianBridgeMeasure] at h1
    rw [← h1, Measure.map_map continuousMapCube01OneEquiv.symm.continuous.measurable
      continuousMapCube01OneEquiv.continuous.measurable]; simp [Function.comp_def]
  have hD_lim_meas : Continuous (DavydovZitikisSpace.ofContinuous (l := 1) (D := SkorokhodD01) ∘
      continuousMapCube01OneEquiv.symm) :=
    (DavydovZitikisSpace.continuous_ofContinuous (l := 1) (D := SkorokhodD01)).comp
      continuousMapCube01OneEquiv.symm.continuous
  have hD_bb : TendstoInDistribution
      (fun n ω ↦ cubeEmpiricalProcessD SkorokhodD01 (n + 1) Y₀ (P₀.map (Y₀ 0)) ω)
      atTop (DavydovZitikisSpace.ofContinuous ∘ continuousMapCube01OneEquiv.symm)
      (fun _ ↦ P₀) (stdBrownianBridgeMeasure : Measure C(I, ℝ)) :=
    ⟨hD.forall_aemeasurable, hD_lim_meas.measurable.aemeasurable, by
      convert hD.tendsto using 2
      refine ((Measure.toProbabilityMeasure_inj _ _).mpr ?_).symm
      rw [hmap_bridge, Measure.map_map DavydovZitikisSpace.continuous_ofContinuous.measurable
        continuousMapCube01OneEquiv.symm.continuous.measurable]⟩
  have hS_bb : TendstoInDistribution
      (fun n ω ↦ sSup (Set.range fun x : Cube01 1 ↦
        |cubeEmpiricalProcess (n + 1) Y₀ (cubeCdf (P₀.map (Y₀ 0))) ω x|))
      atTop (fun γ : C(I, ℝ) ↦ ‖γ‖) (fun _ ↦ P₀) (stdBrownianBridgeMeasure : Measure C(I, ℝ)) :=
    ⟨hS.forall_aemeasurable, continuous_norm.measurable.aemeasurable, by
      convert hS.tendsto using 2
      refine ((Measure.toProbabilityMeasure_inj _ _).mpr ?_).symm
      rw [hmap_bridge, Measure.map_map continuous_norm.measurable
        continuousMapCube01OneEquiv.symm.continuous.measurable]
      congr 1; ext γ; exact continuousMapCube01OneEquiv.symm.norm_map γ⟩
  exact ⟨hnt_pi, inferInstance, cubeOneUnifSeqMeasure, inferInstance, inferInstance,
    hD_bb, hS_bb, tendsto_measureReal_le_of_tendstoInDistribution_bridge_norm hS_bb⟩

private def atomicTwoPointBase : Cube01 1 := fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩

private def atomicTwoPointMeasure : Measure (Cube01 1) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac atomicTwoPointBase

private instance : IsProbabilityMeasure atomicTwoPointMeasure := ⟨by
  simp only [atomicTwoPointMeasure, add_apply, smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one, one_div]
  exact ENNReal.inv_two_add_inv_two⟩

private def atomicTwoPointSeqMeasure : Measure (ℕ → Cube01 1) :=
  Measure.infinitePi fun _ ↦ atomicTwoPointMeasure

private instance : IsProbabilityMeasure atomicTwoPointSeqMeasure :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi fun _ ↦ atomicTwoPointMeasure))

/-- **Discontinuity counterexample**: for i.i.d. draws from the atomic two-point measure
`μ_atom = 1/2 δ_0 + 1/2 δ_{1/2}` on `Cube01 1` (whose CDF jumps at `1/2`), the empirical process
`cubeEmpiricalProcessD SkorokhodD01 (n + 1) Y_atom μ_atom` converges in distribution to NO
continuous limit law `ofContinuous_* Q` on `C(Cube01 1, ℝ)`. -/
theorem not_tendstoInDistribution_atomic_twoPoint :
    ∃ (μ_atom : Measure (Cube01 1)) (_ : IsProbabilityMeasure μ_atom)
      (P_atom : Measure (ℕ → Cube01 1)) (_ : IsProbabilityMeasure P_atom),
      ¬ Continuous (cubeCdf μ_atom) ∧
      let Y_atom : ℕ → (ℕ → Cube01 1) → Cube01 1 := fun i ω ↦ ω i
      (∀ i, Measurable (Y_atom i)) ∧ iIndepFun Y_atom P_atom ∧
      (∀ i, P_atom.map (Y_atom i) = μ_atom) ∧
      ∀ (Q : Measure C(Cube01 1, ℝ)) [IsProbabilityMeasure Q],
        ¬ TendstoInDistribution
          (fun n ω ↦ cubeEmpiricalProcessD SkorokhodD01 (n + 1) Y_atom μ_atom ω)
          atTop (DavydovZitikisSpace.ofContinuous : C(Cube01 1, ℝ) → SkorokhodD01)
          (fun _ ↦ P_atom) Q := by
  let x0 : Cube01 1 := 0; let xh : Cube01 1 := atomicTwoPointBase
  let μ_atom : Measure (Cube01 1) := atomicTwoPointMeasure
  let P_atom : Measure (ℕ → Cube01 1) := atomicTwoPointSeqMeasure
  let Y_atom : ℕ → (ℕ → Cube01 1) → Cube01 1 := fun i ω ↦ ω i
  have hx0_ne_xh : x0 ≠ xh := fun h ↦ by
    have h0 := congrArg (fun x : Cube01 1 ↦ (x 0 : ℝ)) h
    norm_num [x0, xh, atomicTwoPointBase] at h0
  have hcdf_lt {t : Cube01 1} (ht : (t 0 : ℝ) < 1 / 2) : cubeCdf μ_atom t = 1 / 2 := by
    have h0 : (0 : Cube01 1) ∈ cubeQuadrant t := fun r ↦ (t r).property.1
    have hh : atomicTwoPointBase ∉ cubeQuadrant t :=
      fun hm ↦ by linarith [show (1 / 2 : ℝ) ≤ t 0 from hm 0]
    rw [cubeCdf_def, measureReal_def, show μ_atom = atomicTwoPointMeasure from rfl,
      atomicTwoPointMeasure, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ (measurableSet_cubeQuadrant t),
      Measure.dirac_apply' _ (measurableSet_cubeQuadrant t),
      Set.indicator_of_mem h0, Set.indicator_of_notMem hh, Pi.one_apply]; norm_num
  have hcdf_xh : cubeCdf μ_atom xh = 1 := by
    rw [cubeCdf_def, measureReal_def, show μ_atom = atomicTwoPointMeasure from rfl,
      atomicTwoPointMeasure, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply_of_mem (fun r ↦ (xh r).property.1), Measure.dirac_apply_of_mem
          (fun _ ↦ le_rfl)]
    simp only [smul_eq_mul, mul_one, one_div, ENNReal.inv_two_add_inv_two, ENNReal.toReal_one]
  let xm : ℕ → Cube01 1 := fun m _ ↦ ⟨1 / 2 - 1 / ((m : ℝ) + 4),
    by have : (0 : ℝ) < (m : ℝ) + 4 := by positivity
       rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by positivity)]; linarith,
    by have hpos : (0 : ℝ) ≤ 1 / ((m : ℝ) + 4) := by positivity
       linarith⟩
  have hxm_tend : Tendsto xm atTop (𝓝 xh) := tendsto_pi_nhds.mpr fun i ↦ by
    rw [Fin.eq_zero i]; refine tendsto_subtype_rng.mpr ?_
    change Tendsto (fun m : ℕ ↦ 1 / 2 - 1 / ((m : ℝ) + 4)) atTop (𝓝 (1 / 2 : ℝ))
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_atTop_add_const_right atTop (4 : ℝ) tendsto_natCast_atTop_atTop))
  have hnot_cont : ¬ Continuous (cubeCdf μ_atom) := fun hc ↦ by
    have heq := tendsto_nhds_unique (tendsto_const_nhds.congr fun m ↦ (hcdf_lt (by
      change (1 / 2 - 1 / ((m : ℝ) + 4) : ℝ) < 1 / 2
      linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 4) by positivity])).symm)
      ((hc.continuousAt (x := xh)).tendsto.comp hxm_tend)
    rw [hcdf_xh] at heq; norm_num at heq
  have hmap_i (i : ℕ) : P_atom.map (Y_atom i) = μ_atom := Measure.infinitePi_map_eval _ i
  refine ⟨μ_atom, inferInstance, P_atom, inferInstance, hnot_cont, fun i ↦ measurable_pi_apply i,
    TauCeti.Probability.iIndepFun_eval_infinitePi _, hmap_i, fun Q _ hconv ↦ ?_⟩
  let V : ℕ → (ℕ → Cube01 1) → SkorokhodD01 := fun n ω ↦
    cubeEmpiricalProcessD SkorokhodD01 (n + 1) Y_atom μ_atom ω
  let g0 : Cube01 1 → ℝ := fun z ↦ cubeQuadrantIndicator x0 z - 1 / 2
  have hg0_meas : Measurable g0 := (measurable_cubeQuadrantIndicator x0).sub measurable_const
  let X : ℕ → (ℕ → Cube01 1) → ℝ := fun i ω ↦ g0 (Y_atom i ω)
  have hmean_μ : ∫ z, g0 z ∂μ_atom = 0 := by
    rw [integral_sub ((memLp_cubeQuadrantIndicator μ_atom x0 1).integrable le_rfl)
        (integrable_const _), integral_cubeQuadrantIndicator, integral_const, probReal_univ,
      one_smul, hcdf_lt (by norm_num [x0]), sub_self]
  have hmean_P : ∫ ω, X 0 ω ∂P_atom = 0 := by
    change ∫ ω, g0 (ω 0) ∂P_atom = 0
    rw [← integral_map (measurable_pi_apply 0).aemeasurable hg0_meas.aestronglyMeasurable,
      hmap_i 0, hmean_μ]
  have hX_var : Var[X 0; P_atom] = 1 / 4 := by
    rw [show X 0 = g0 ∘ (fun ω : ℕ → Cube01 1 ↦ ω 0) from rfl,
      ← variance_map hg0_meas.aemeasurable (measurable_pi_apply 0).aemeasurable, hmap_i 0,
      variance_eq_integral hg0_meas.aemeasurable, hmean_μ]; simp_rw [sub_zero]
    have hx0_in : x0 ∈ cubeQuadrant x0 := fun _ ↦ le_rfl
    have hxh_out : xh ∉ cubeQuadrant x0 := fun hmem ↦ hx0_ne_xh (funext fun r ↦ le_antisymm
      (by change (0 : ℝ) ≤ (xh r : ℝ); exact (xh r).property.1) (hmem r))
    have hi0 : Integrable (fun z ↦ g0 z ^ 2) ((1 / 2 : ℝ≥0∞) • Measure.dirac x0) :=
      (integrable_dirac (f := fun z ↦ g0 z ^ 2) (by simp)).smul_measure (by simp)
    have hih : Integrable (fun z ↦ g0 z ^ 2) ((1 / 2 : ℝ≥0∞) • Measure.dirac xh) :=
      (integrable_dirac (f := fun z ↦ g0 z ^ 2) (by simp)).smul_measure (by simp)
    rw [show μ_atom = (1 / 2 : ℝ≥0∞) • Measure.dirac x0 +
        (1 / 2 : ℝ≥0∞) • Measure.dirac xh from rfl, integral_add_measure hi0 hih,
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    dsimp only [g0]
    rw [cubeQuadrantIndicator_of_mem hx0_in, cubeQuadrantIndicator_of_notMem hxh_out]; norm_num
  have hX_Lp : MemLp (X 0) 2 P_atom := MemLp.of_bound
    (hg0_meas.comp (measurable_pi_apply 0)).aestronglyMeasurable 2 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs]; change |cubeQuadrantIndicator x0 (Y_atom 0 ω) - 1 / 2| ≤ 2
      exact abs_le.mpr ⟨by linarith [cubeQuadrantIndicator_nonneg x0 (Y_atom 0 ω)],
        by linarith [cubeQuadrantIndicator_le_one x0 (Y_atom 0 ω)]⟩)
  let v₀ : ℝ≥0 := ⟨1 / 4, by norm_num⟩
  have hG_law : HasLaw (id : ℝ → ℝ) (gaussianReal 0 Var[X 0; P_atom].toNNReal)
      (gaussianReal 0 v₀) := by
    rw [hX_var, show Real.toNNReal (1 / 4 : ℝ) = v₀ from Real.toNNReal_of_nonneg (by norm_num)]
    exact HasLaw.id
  have hclt_base := tendstoInDistribution_inv_sqrt_mul_sum_sub hG_law hX_Lp
    ((TauCeti.Probability.iIndepFun_eval_infinitePi _).comp (fun _ ↦ g0) fun _ ↦ hg0_meas)
    fun i ↦ (Measure.identDistrib_eval_infinitePi μ_atom i 0).comp hg0_meas
  simp only [hmean_P, mul_zero, sub_zero] at hclt_base
  have hclt_abs : TendstoInDistribution
      (fun n ω ↦ |(√((n + 1 : ℕ) : ℝ))⁻¹ * ∑ i ∈ Finset.range (n + 1), X i ω|)
      atTop (fun z : ℝ ↦ |z|) (fun _ ↦ P_atom) (gaussianReal 0 v₀) :=
    (⟨fun n ↦ hclt_base.forall_aemeasurable (n + 1), hclt_base.aemeasurable_limit,
      hclt_base.tendsto.comp (tendsto_add_atTop_nat 1)⟩ : TendstoInDistribution
      (fun n ω ↦ (√((n + 1 : ℕ) : ℝ))⁻¹ * ∑ i ∈ Finset.range (n + 1), X i ω)
      atTop (id : ℝ → ℝ) (fun _ ↦ P_atom) (gaussianReal 0 v₀)).continuous_comp continuous_abs
  have hae_supp : ∀ᵐ ω ∂P_atom, ∀ i : ℕ, ω i = x0 ∨ ω i = xh := ae_all_iff.mpr fun i ↦
    ae_iff.mpr <| by
      rw [show {ω : ℕ → Cube01 1 | ¬ (ω i = x0 ∨ ω i = xh)} = Y_atom i ⁻¹' ({x0, xh}ᶜ) from rfl,
        ← Measure.map_apply (measurable_pi_apply i)
          ((measurableSet_singleton x0).union (measurableSet_singleton xh)).compl, hmap_i i]
      simp [μ_atom, atomicTwoPointMeasure, Measure.dirac_apply', x0, xh]
  have h_eq_abs (m : ℕ) : ((gaussianReal 0 v₀).map fun z : ℝ ↦ |z|) =
      Q.map (fun f : C(Cube01 1, ℝ) ↦ |f xh - f (xm m)|) := by
    let g_m : SkorokhodD01 → ℝ := fun u ↦
      |DavydovZitikisSpace.eval u xh - DavydovZitikisSpace.eval u (xm m)|
    have hg_meas : Measurable g_m := continuous_abs.measurable.comp <|
      (((DavydovZitikisSpace.measurable_iff_eval (l := 1) (D := SkorokhodD01) id).mp
        measurable_id xh).sub
        ((DavydovZitikisSpace.measurable_iff_eval (l := 1) (D := SkorokhodD01) id).mp
          measurable_id (xm m)))
    have hg_cont (f : C(Cube01 1, ℝ)) : ContinuousAt g_m (DavydovZitikisSpace.ofContinuous f) :=
      tendsto_iff_seq_tendsto.mpr fun u hu ↦ by
        have hunif := Metric.tendstoUniformly_iff.mp
          (DavydovZitikisSpace.tendstoUniformly_of_tendsto_ofContinuous
            (l := 1) (D := SkorokhodD01) hu)
        have hev (z : Cube01 1) :
            Tendsto (fun n ↦ DavydovZitikisSpace.eval (u n) z) atTop (𝓝 (f z)) :=
          Metric.tendsto_atTop.mpr fun δ hδ ↦ ((hunif δ hδ).exists_forall_of_atTop).imp
            fun N hN n hn ↦ by simpa [Real.dist_eq, dist_comm] using hN n hn z
        dsimp only [Function.comp_def, g_m]
        simpa [DavydovZitikisSpace.eval_ofContinuous] using ((hev xh).sub (hev (xm m))).abs
    have hcomp_Q := hconv.comp_of_ae_continuousAt_eval hg_meas (Eventually.of_forall hg_cont)
    change TendstoInDistribution (fun n ω ↦ g_m (V n ω)) atTop
      (fun f : C(Cube01 1, ℝ) ↦ g_m (DavydovZitikisSpace.ofContinuous f))
      (fun _ ↦ P_atom) Q at hcomp_Q
    have hae_n (n : ℕ) : (fun ω ↦ g_m (V n ω)) =ᵐ[P_atom]
        (fun ω ↦ |(√((n + 1 : ℕ) : ℝ))⁻¹ * ∑ i ∈ Finset.range (n + 1), X i ω|) := by
      filter_upwards [hae_supp] with ω hω
      simp only [g_m, V, eval_cubeEmpiricalProcessD, cubeEmpiricalProcess_eq_inv_sqrt_mul_sum,
        hcdf_xh, hcdf_lt (t := xm m) (by
          change (1 / 2 - 1 / ((m : ℝ) + 4) : ℝ) < 1 / 2
          linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 4) by positivity])]
      have hsum_xh : ∑ i ∈ Finset.range (n + 1),
          (cubeQuadrantIndicator xh (Y_atom i ω) - 1) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          have hxhi : Y_atom i ω ∈ cubeQuadrant xh := (hω i).elim
            (fun h0 ↦ by simp only [Y_atom, h0]; exact fun r ↦ (xh r).property.1)
            (fun hh ↦ by simp only [Y_atom, hh]; exact fun _ ↦ le_rfl)
          simp [hxhi]
      have hsum_xm : ∑ i ∈ Finset.range (n + 1),
          (cubeQuadrantIndicator (xm m) (Y_atom i ω) - 1 / 2) =
          ∑ i ∈ Finset.range (n + 1), X i ω := Finset.sum_congr rfl fun i _ ↦ by
        have hxm_lt : (xm m 0 : ℝ) < 1 / 2 := by
          change 1 / 2 - 1 / ((m : ℝ) + 4) < 1 / 2
          linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 4) by positivity]
        rcases hω i with h0 | hh
        · have h1 : Y_atom i ω ∈ cubeQuadrant (xm m) := by
            simp only [Y_atom, h0]; exact fun r ↦ (xm m r).property.1
          have h2 : Y_atom i ω ∈ cubeQuadrant x0 := by simp only [Y_atom, h0]; exact fun _ ↦ le_rfl
          simp [X, g0, h1, h2]
        · have h1 : Y_atom i ω ∉ cubeQuadrant (xm m) := fun hm ↦ by
            simp only [Y_atom, hh] at hm; exact hxm_lt.not_ge (hm 0)
          have h2 : Y_atom i ω ∉ cubeQuadrant x0 := fun hm ↦ hx0_ne_xh (funext fun r ↦ le_antisymm
            (by change (0 : ℝ) ≤ (xh r : ℝ); exact (xh r).property.1)
            (by simp only [Y_atom, hh] at hm; exact hm r))
          simp [X, g0, h1, h2]
      rw [hsum_xh, mul_zero, zero_sub, abs_neg, hsum_xm]
    have hclt_gm : TendstoInDistribution (fun n ω ↦ g_m (V n ω)) atTop (fun z : ℝ ↦ |z|)
        (fun _ ↦ P_atom) (gaussianReal 0 v₀) :=
      ⟨fun n ↦ hcomp_Q.forall_aemeasurable n, hclt_abs.aemeasurable_limit,
        hclt_abs.tendsto.congr fun n ↦ ProbabilityMeasure.toMeasure_injective (by
          simp only [Measure.coe_toProbabilityMeasure]; exact (Measure.map_congr (hae_n n)).symm)⟩
    simpa [g_m, DavydovZitikisSpace.eval_ofContinuous] using
      congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique hclt_gm.tendsto hcomp_Q.tendsto)
  let φ : ℝ → ℝ := fun t ↦ min 1 (max 0 t)
  have hφ_cont : Continuous φ := continuous_const.min (continuous_const.max continuous_id)
  have hφ_bdd (t : ℝ) : ‖φ t‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (le_min zero_le_one (le_max_left 0 t))]; exact min_le_left 1 _
  have hint_eq (m : ℕ) :
      ∫ z, φ |z| ∂gaussianReal 0 v₀ = ∫ f : C(Cube01 1, ℝ), φ |f xh - f (xm m)| ∂Q := by
    rw [← integral_map continuous_abs.aemeasurable hφ_cont.aestronglyMeasurable, h_eq_abs m,
      integral_map (by fun_prop : Measurable fun f : C(Cube01 1, ℝ) ↦
        |f xh - f (xm m)|).aemeasurable hφ_cont.aestronglyMeasurable]
  have hlim_zero : Tendsto (fun m ↦ ∫ f : C(Cube01 1, ℝ), φ |f xh - f (xm m)| ∂Q) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _ : C(Cube01 1, ℝ), (0 : ℝ) ∂Q by simp]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun m ↦ (by fun_prop : Continuous fun f : C(Cube01 1, ℝ) ↦
        φ |f xh - f (xm m)|).aestronglyMeasurable)
      (integrable_const 1) (fun _ ↦ ae_of_all _ fun _ ↦ hφ_bdd _) (ae_of_all _ fun f ↦ ?_)
    have hsub : Tendsto (fun m ↦ |f xh - f (xm m)|) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := f xh)).sub
        (f.continuous.continuousAt.tendsto.comp hxm_tend)).abs
    have h0 : Tendsto (fun m ↦ φ |f xh - f (xm m)|) atTop (𝓝 (φ 0)) :=
      hφ_cont.continuousAt.tendsto.comp hsub
    simpa [φ] using h0
  have hae_zero : (id : ℝ → ℝ) =ᵐ[gaussianReal 0 v₀] (fun _ ↦ (0 : ℝ)) := by
    have h0 := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun z ↦
      le_min zero_le_one (le_max_left 0 |z|)) (Integrable.of_bound
      (hφ_cont.comp continuous_abs).aestronglyMeasurable 1 (ae_of_all _ fun z ↦ hφ_bdd _))).mp
      (tendsto_nhds_unique (tendsto_const_nhds.congr fun m ↦ hint_eq m) hlim_zero)
    filter_upwards [h0] with z hz
    rcases min_eq_iff.mp hz with ⟨h1, _⟩ | ⟨h1, _⟩
    · norm_num at h1
    · exact abs_eq_zero.mp (le_antisymm ((le_max_right 0 |z|).trans h1.le) (abs_nonneg _))
  have hvar0 : Var[(id : ℝ → ℝ); gaussianReal 0 v₀] = 0 := by
    rw [variance_congr hae_zero,
      variance_eq_integral (by fun_prop : AEMeasurable (fun _ : ℝ ↦ (0 : ℝ)) _)]; simp
  rw [variance_id_gaussianReal] at hvar0; change (1 / 4 : ℝ) = 0 at hvar0; norm_num at hvar0

end Witnesses

end ProbabilityTheory
