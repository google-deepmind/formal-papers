module

public import PaperLib.Probability.PointProcess.ContinuumGibbs.GNZ

import PaperLib.Probability.PointProcess.ContinuumGibbs.LocalCompactness

/-!
# Ruelle–Georgii Existence of Continuum Gibbs Measures

Existence of continuum Gibbs (equivalently Georgii–Nguyen–Zessin) measures for nonnegative
symmetric pair potentials `φ : S → S → ℝ≥0∞` on `ProbabilityTheory.PointConfig S` over a proper
metric Borel space `S` with locally finite atomless reference measure `ν`, together with sharp
non-existence when Mayer integrability fails.

## Main declarations

- `IsContinuumGibbsMeasure.map_window_le_exp_mul_windowPoisson`: universal exponential Poisson
  domination of bounded-window marginals of any continuum Gibbs measure.
- `exists_satisfiesGNZ_of_ae_lintegral_lt_top`: Ruelle–Georgii existence of a GNZ measure under
  `ν`-a.e. Mayer integrability `∀ᵐ x ∂ν, ∫⁻ y, mayerFun φ β x y ∂ν < ⊤`.
- `exists_isContinuumGibbsMeasure_of_ae_lintegral_lt_top`: Ruelle–Georgii existence of a continuum
  Gibbs (DLR) measure under `ν`-a.e. Mayer integrability.
- `exists_isContinuumGibbsMeasure_of_forall_lintegral_lt_top`,
  `exists_isContinuumGibbsMeasure_of_local_lintegral_lt_top`,
  `exists_isContinuumGibbsMeasure_of_isFiniteRangePotential`,
  `exists_isContinuumGibbsMeasure_of_translationInvariant`: specializations to pointwise Mayer
  integrability, local Mayer integrability, finite-range potentials, and translation-invariant
  potentials.
- `not_satisfiesGNZ_const_top`, `not_isContinuumGibbsMeasure_const_top`: sharpness non-existence
  theorems for the constant-`⊤` potential on an infinite-mass space when `z ≠ 0` and `β ≠ 0`.
- `exists_isContinuumGibbsMeasure_hardCore_real`, `not_isContinuumGibbsMeasure_const_top_real`:
  concrete nontrivial positive and sharpness witnesses on `ℝ` with Lebesgue measure.
-/
noncomputable section

open Bornology Filter Function MeasureTheory Set TopologicalSpace TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Private analytic and configuration helpers -/

section PrivateHelpers

private lemma measure_ne_top_of_isBounded {S : Type*} [MetricSpace S] [ProperSpace S]
    [MeasurableSpace S] {ν : Measure S} [IsLocallyFiniteMeasure ν] {Λ : Set S}
    (hΛb : IsBounded Λ) : ν Λ ≠ ⊤ := by
  by_cases hne : Nonempty S
  · obtain ⟨x₀⟩ := hne; obtain ⟨r, hr⟩ := hΛb.subset_closedBall x₀
    exact ((measure_mono hr).trans_lt (isCompact_closedBall x₀ r).measure_lt_top).ne
  · have : IsEmpty S := not_nonempty_iff.mp hne
    rw [eq_empty_of_isEmpty Λ, measure_empty]; exact ENNReal.zero_ne_top

private lemma tsum_set_congr {S : Type*} {A B : Set S} (h : A = B) (f : S → ℝ≥0∞) :
    (∑' x : A, f x.val) = ∑' x : B, f x.val := by subst h; rfl

private lemma tsum_iSup_of_monotone {ι : Type*} {f : ℕ → ι → ℝ≥0∞}
    (hf : ∀ i, Monotone (fun n ↦ f n i)) : (∑' i, ⨆ n, f n i) = ⨆ n, ∑' i, f n i := by
  refine le_antisymm ?_ (iSup_le fun n ↦ tsum_le_tsum fun i ↦ le_iSup (fun k ↦ f k i) n)
  rw [tsum_eq_iSup_sum]; refine iSup_le fun s ↦ ?_
  have hfin : ∑ i ∈ s, ⨆ n, f n i = ⨆ n, ∑ i ∈ s, f n i := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, ih]
      refine le_antisymm ?_ (iSup_le fun n ↦ by
        rw [Finset.sum_insert ha]
        exact add_le_add (le_iSup (fun k ↦ f k a) n) (le_iSup (fun k ↦ ∑ i ∈ s, f k i) n))
      rw [ENNReal.iSup_add]; refine iSup_le fun m ↦ ?_; rw [ENNReal.add_iSup]
      refine iSup_le fun n ↦ le_iSup_of_le (max m n) ?_; rw [Finset.sum_insert ha]
      exact add_le_add (hf a (le_max_left m n))
        (Finset.sum_le_sum fun i _ ↦ hf i (le_max_right m n))
  rw [hfin]; exact iSup_mono fun n ↦ sum_le_tsum s

private lemma measurable_tsum_window_erasePt {S : Type*} [MetricSpace S] [ProperSpace S]
    [MeasurableSpace S] [BorelSpace S] {Λ : Set S} (hΛb : IsBounded Λ) (hΛm : MeasurableSet Λ)
    {F : S × PointConfig S → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun ω : PointConfig S ↦ ∑' x : ↑(ω.pts ∩ Λ), F (x.val, ω.erasePt x.val) :=
  (measurable_tsum_window_prod hΛb hΛm (hF.comp
    (measurable_snd.prodMk (measurable_erasePt_pair.comp measurable_swap)))).comp
    (measurable_id.prodMk measurable_id)

private lemma measurable_mul_bf_snd {S : Type*} [MetricSpace S] [MeasurableSpace S]
    [BorelSpace S] {φ : S → S → ℝ≥0∞} (hφ_meas : Measurable (Function.uncurry φ)) (β : ℝ≥0)
    {G : S × PointConfig S → ℝ≥0∞} (hG : Measurable G) (x : S) :
    Measurable fun ω : PointConfig S ↦ G (x, ω) * insertionBoltzmannFactor φ β x ω :=
  (hG.comp (measurable_const.prodMk measurable_id)).mul
    ((measurable_insertionBoltzmannFactor hφ_meas β).comp (measurable_const.prodMk measurable_id))

private lemma measurable_lintegral_mul_bf {S : Type*} [MetricSpace S]
    [MeasurableSpace S] [BorelSpace S] {φ : S → S → ℝ≥0∞}
    (hφ_meas : Measurable (Function.uncurry φ)) (β : ℝ≥0) {P : Measure (PointConfig S)}
    [SigmaFinite P] {G : S × PointConfig S → ℝ≥0∞} (hG : Measurable G) :
    Measurable fun x : S ↦ ∫⁻ ω, G (x, ω) * insertionBoltzmannFactor φ β x ω ∂P :=
  (hG.mul (measurable_insertionBoltzmannFactor hφ_meas β)).lintegral_prod_right'

private lemma measurable_setLIntegral_mayer {S : Type*} [MeasurableSpace S] {ν : Measure S}
    [SigmaFinite ν] {φ : S → S → ℝ≥0∞} (hφ_meas : Measurable (Function.uncurry φ)) {β : ℝ≥0}
    {B : Set S} (hB : MeasurableSet B) :
    Measurable fun x : S ↦ ∫⁻ y in B, mayerFun φ β x y ∂ν := by
  rw [show (fun x : S ↦ ∫⁻ y in B, mayerFun φ β x y ∂ν) =
      fun x ↦ ∫⁻ y, (univ ×ˢ B).indicator (Function.uncurry (mayerFun φ β)) (x, y) ∂ν from
    funext fun x ↦ (lintegral_indicator hB _).symm.trans <|
      lintegral_congr fun y ↦ by by_cases hy : y ∈ B <;> simp [hy]]
  exact ((measurable_mayerFun hφ_meas β).indicator
    (MeasurableSet.univ.prod hB)).lintegral_prod_right'

private lemma tendsto_ennreal_of_sandwich {a : ℕ → ℝ≥0∞} {a_lim : ℝ≥0∞}
    {aK : ℕ → ℕ → ℝ≥0∞} {bK : ℕ → ℝ≥0∞} {tail : ℕ → ℝ≥0∞}
    (hlim_K : ∀ K, Tendsto (fun j ↦ aK K j) atTop (𝓝 (bK K)))
    (ha_lo : ∀ K, ∀ᶠ j in atTop, aK K j ≤ a j)
    (ha_hi : ∀ K, ∀ᶠ j in atTop, a j ≤ aK K j + tail K)
    (hb_lo : ∀ K, bK K ≤ a_lim) (hb_hi : ∀ K, a_lim ≤ bK K + tail K)
    (htail : Tendsto tail atTop (𝓝 0))
    (ha_fin : ∀ᶠ j in atTop, a j ≠ ⊤) (halim_fin : a_lim ≠ ⊤) :
    Tendsto a atTop (𝓝 a_lim) := by
  have hreal : Tendsto (fun j ↦ (a j).toReal) atTop (𝓝 a_lim.toReal) := by
    rw [Metric.tendsto_atTop]; intro δ hδ
    have htr : Tendsto (fun K ↦ (tail K).toReal) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htail
    obtain ⟨K, hK_lt, hK_ne⟩ : ∃ K, (tail K).toReal < δ / 3 ∧ tail K ≠ ⊤ :=
      ((htr.eventually (Iio_mem_nhds (by positivity))).and
        ((htail.eventually (Iio_mem_nhds ENNReal.zero_lt_top)).mono fun _ h ↦ h.ne)).exists
    have hbK_ne : bK K ≠ ⊤ := ne_top_of_le_ne_top halim_fin (hb_lo K)
    have hlimK_ev : ∀ᶠ j in atTop, |(aK K j).toReal - (bK K).toReal| < δ / 3 :=
      eventually_atTop.mpr <| by
        simpa [Real.dist_eq] using Metric.tendsto_atTop.mp
          ((ENNReal.tendsto_toReal hbK_ne).comp (hlim_K K)) (δ / 3) (by positivity)
    obtain ⟨J, hJ⟩ := eventually_atTop.mp <| (ha_lo K).and <| (ha_hi K).and <| ha_fin.and hlimK_ev
    refine ⟨J, fun j hj ↦ ?_⟩; obtain ⟨h1, h2, h3, h4⟩ := hJ j hj
    have haK_ne : aK K j ≠ ⊤ := ne_top_of_le_ne_top h3 h1
    have h1r := ENNReal.toReal_mono h3 h1; have hb1r := ENNReal.toReal_mono halim_fin (hb_lo K)
    have h2r := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨haK_ne, hK_ne⟩) h2
    have hb2r := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hbK_ne, hK_ne⟩) (hb_hi K)
    rw [ENNReal.toReal_add haK_ne hK_ne] at h2r; rw [ENNReal.toReal_add hbK_ne hK_ne] at hb2r
    rw [Real.dist_eq, abs_lt]; rw [abs_lt] at h4
    constructor <;> linarith [ENNReal.toReal_nonneg (a := tail K)]
  have hof := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
  rw [ENNReal.ofReal_toReal halim_fin] at hof
  exact hof.congr' (ha_fin.mono fun j hj ↦ ENNReal.ofReal_toReal hj)

private lemma tendsto_lintegral_of_bounded_local {S : Type*} [MetricSpace S] [MeasurableSpace S]
    {μ : ℕ → Measure (PointConfig S)} {P : Measure (PointConfig S)}
    [∀ j, IsProbabilityMeasure (μ j)] [IsProbabilityMeasure P] {Λ : Set S}
    (hlocal_int : ∀ (f : PointConfig S → ℝ), Measurable f → (∃ M, ∀ ω, |f ω| ≤ M) →
      (∀ ω, f (ω.window Λ) = f ω) →
      Tendsto (fun j ↦ ∫ ω, f ω ∂μ j) atTop (𝓝 (∫ ω, f ω ∂P)))
    {f : PointConfig S → ℝ≥0∞} (hf : Measurable f) {M : ℝ≥0} (hM : ∀ ω, f ω ≤ (M : ℝ≥0∞))
    (hloc : ∀ ω, f (ω.window Λ) = f ω) :
    Tendsto (fun j ↦ ∫⁻ ω, f ω ∂μ j) atTop (𝓝 (∫⁻ ω, f ω ∂P)) := by
  let g (ω : PointConfig S) : ℝ := (f ω).toReal
  have hQ (Q : Measure (PointConfig S)) [IsProbabilityMeasure Q] :
      ENNReal.ofReal (∫ ω, g ω ∂Q) = ∫⁻ ω, f ω ∂Q := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
      hf.ennreal_toReal.aestronglyMeasurable,
      show (fun ω ↦ ENNReal.ofReal (g ω)) = f from funext fun ω ↦
        ENNReal.ofReal_toReal (ne_top_of_le_ne_top (ENNReal.coe_ne_top (r := M)) (hM ω)),
      ENNReal.ofReal_toReal (ne_top_of_le_ne_top (ENNReal.coe_ne_top (r := M))
        ((lintegral_mono hM).trans_eq (by simp)))]
  simpa [Function.comp_def, hQ] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (hlocal_int g hf.ennreal_toReal ⟨M, fun ω ↦ by
      rw [abs_of_nonneg ENNReal.toReal_nonneg]
      simpa using ENNReal.toReal_mono (ENNReal.coe_ne_top (r := M)) (hM ω)⟩
      fun ω ↦ congrArg ENNReal.toReal (hloc ω))

private lemma lintegral_local_le_of_map_window_le {S : Type*} [MetricSpace S] [MeasurableSpace S]
    {Q ρ : Measure (PointConfig S)} {Λ : Set S} (hΛm : MeasurableSet Λ) {c : ℝ≥0∞}
    (hdom : Q.map (PointConfig.window Λ) ≤ c • ρ)
    {f : PointConfig S → ℝ≥0∞} (hf : Measurable f) (hloc : ∀ ω, f (ω.window Λ) = f ω) :
    ∫⁻ ω, f ω ∂Q ≤ c * ∫⁻ ω, f ω ∂ρ :=
  calc ∫⁻ ω, f ω ∂Q = ∫⁻ ω, f (ω.window Λ) ∂Q := lintegral_congr fun ω ↦ (hloc ω).symm
    _ = ∫⁻ ω, f ω ∂(Q.map (PointConfig.window Λ)) :=
        (lintegral_map hf (measurable_window_of_measurableSet hΛm)).symm
    _ ≤ ∫⁻ ω, f ω ∂(c • ρ) := lintegral_mono' hdom le_rfl
    _ = c * ∫⁻ ω, f ω ∂ρ := by simp

private lemma generateFrom_local_prod_eq {S : Type*} [MetricSpace S] [MeasurableSpace S] (x₀ : S) :
    let 𝒞 : Set (Set (S × PointConfig S)) :=
      {U | ∃ (A : Set S) (E : Set (PointConfig S)) (m : ℕ), MeasurableSet A ∧ MeasurableSet E ∧
        (∀ ω, ω.window (shellBall x₀ m) ∈ E ↔ ω ∈ E) ∧ U = A ×ˢ E}
    (inferInstance : MeasurableSpace (S × PointConfig S)) = MeasurableSpace.generateFrom 𝒞 ∧
      IsPiSystem 𝒞 := by
  intro 𝒞
  have hpi : IsPiSystem 𝒞 := by
    rintro _ ⟨A₁, E₁, m₁, hA₁, hE₁, hloc₁, rfl⟩ _ ⟨A₂, E₂, m₂, hA₂, hE₂, hloc₂, rfl⟩ _
    have hlift {E : Set (PointConfig S)} {m n : ℕ} (hmn : m ≤ n)
        (hloc : ∀ ω, ω.window (shellBall x₀ m) ∈ E ↔ ω ∈ E) (ω : PointConfig S) :
        ω.window (shellBall x₀ n) ∈ E ↔ ω ∈ E := by
      rw [← hloc (ω.window (shellBall x₀ n)), PointConfig.window_window,
        inter_eq_right.mpr (shellBall_mono x₀ hmn), hloc ω]
    exact ⟨A₁ ∩ A₂, E₁ ∩ E₂, max m₁ m₂, hA₁.inter hA₂, hE₁.inter hE₂, fun ω ↦
      and_congr (hlift (le_max_left m₁ m₂) hloc₁ ω) (hlift (le_max_right m₁ m₂) hloc₂ ω),
      Set.prod_inter_prod⟩
  refine ⟨le_antisymm ?_ (MeasurableSpace.generateFrom_le fun _ ⟨_, _, _, hA, hE, _, h⟩ ↦
    h ▸ hA.prod hE), hpi⟩
  let 𝒞_loc : Set (Set (PointConfig S)) :=
    {E | MeasurableSet E ∧ ∃ m : ℕ, ∀ ω, ω.window (shellBall x₀ m) ∈ E ↔ ω ∈ E}
  have hloc_gen : (inferInstance : MeasurableSpace (PointConfig S)) ≤
      MeasurableSpace.generateFrom 𝒞_loc := by
    simpa [MeasurableSpace.comap_id] using measurable_iff_comap_le.mp <|
      (@measurable_pointConfig_iff (PointConfig S) S
        (MeasurableSpace.generateFrom 𝒞_loc) _ _ id).mpr fun Λ hΛb hΛm T hT ↦ by
          obtain ⟨m, hm⟩ := exists_subset_shellBall x₀ hΛb
          refine MeasurableSpace.measurableSet_generateFrom
            ⟨@measurable_ncard_inter_of_isBounded S _ _ _ hΛb hΛm T hT, m, fun ω ↦ ?_⟩
          change ((ω.window (shellBall x₀ m)).pts ∩ Λ).ncard ∈ T ↔ (ω.pts ∩ Λ).ncard ∈ T
          rw [PointConfig.pts_window, inter_assoc, inter_eq_right.mpr hm]
  refine sup_le (fun _ ⟨A, hA, h⟩ ↦ h ▸ MeasurableSpace.measurableSet_generateFrom
      ⟨A, univ, 0, hA, MeasurableSet.univ, fun _ ↦ Iff.rfl, by ext ⟨x, ω⟩; simp⟩) <|
    (MeasurableSpace.comap_mono hloc_gen).trans <| by
      rw [MeasurableSpace.comap_generateFrom]
      exact MeasurableSpace.generateFrom_le fun _ ⟨E, ⟨hE, m, hloc⟩, h⟩ ↦ h ▸
        MeasurableSpace.measurableSet_generateFrom
          ⟨univ, E, m, MeasurableSet.univ, hE, hloc, by ext ⟨x, ω⟩; simp⟩

private lemma tendsto_mayer_tail_zero {S : Type*} [MetricSpace S] [ProperSpace S]
    [MeasurableSpace S] [BorelSpace S] {ν : Measure S} [IsLocallyFiniteMeasure ν]
    {φ : S → S → ℝ≥0∞} (hφ_meas : Measurable (Function.uncurry φ)) {β : ℝ≥0} (x₀ : S)
    {Λ : Set S} (hΛ_mayer : ∫⁻ x in Λ, ∫⁻ y, mayerFun φ β x y ∂ν ∂ν < ⊤) :
    Tendsto (fun R : ℕ ↦ ∫⁻ x in Λ, ∫⁻ y in (shellBall x₀ R)ᶜ, mayerFun φ β x y ∂ν ∂ν)
      atTop (𝓝 0) := by
  rw [show (0 : ℝ≥0∞) = ∫⁻ _ in Λ, 0 ∂ν by simp]
  refine tendsto_lintegral_of_dominated_convergence (fun x ↦ ∫⁻ y, mayerFun φ β x y ∂ν)
    (fun R ↦ measurable_setLIntegral_mayer hφ_meas (measurableSet_shellBall x₀ R).compl)
    (fun _ ↦ Eventually.of_forall fun _ ↦ setLIntegral_le_lintegral _ _) hΛ_mayer.ne <|
    (ae_lt_top (measurable_mayerFun hφ_meas β).lintegral_prod_right' hΛ_mayer.ne).mono fun x hx ↦ ?_
  have hmx : Measurable (mayerFun φ β x) :=
    (measurable_mayerFun hφ_meas β).comp ((measurable_const (a := x)).prodMk measurable_id)
  simp_rw [← lintegral_indicator (measurableSet_shellBall x₀ _).compl]
  rw [show (0 : ℝ≥0∞) = ∫⁻ _ : S, 0 ∂ν by simp]
  refine tendsto_lintegral_of_dominated_convergence (mayerFun φ β x)
    (fun R ↦ hmx.indicator (measurableSet_shellBall x₀ R).compl)
    (fun _ ↦ Eventually.of_forall fun _ ↦ indicator_le_self _ _ _) hx.ne
    (Eventually.of_forall fun y ↦ ?_)
  obtain ⟨R₀, hR₀⟩ := exists_subset_shellBall x₀ (isBounded_singleton (x := y))
  exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨R₀, fun R hR ↦
    (indicator_of_notMem (not_not.mpr (shellBall_mono x₀ hR (hR₀ (mem_singleton y)))) _).symm⟩)

private lemma boltzmann_cutoff_sandwich {S : Type*} [MetricSpace S] [ProperSpace S]
    [MeasurableSpace S] [BorelSpace S] {ν : Measure S} [IsLocallyFiniteMeasure ν]
    {φ : S → S → ℝ≥0∞} (hφ_meas : Measurable (Function.uncurry φ)) {z β : ℝ≥0} (x₀ : S)
    {Λ : Set S} {R : ℕ} {M : ℝ≥0} {F : S × PointConfig S → ℝ≥0∞} (hF : Measurable F)
    (hF_le : ∀ x ω, F (x, ω) ≤ (M : ℝ≥0∞)) {Q : Measure (PointConfig S)} [IsProbabilityMeasure Q]
    (hQ_tail : ∀ x, ∫⁻ ω, (1 - insertionBoltzmannFactor φ β x (ω.window (shellBall x₀ R)ᶜ)) ∂Q ≤
      (z : ℝ≥0∞) * ∫⁻ y in (shellBall x₀ R)ᶜ, mayerFun φ β x y ∂ν) :
    ((z : ℝ≥0∞) * ∫⁻ x in Λ, ∫⁻ ω, F (x, ω) * insertionBoltzmannFactor φ β x ω ∂Q ∂ν ≤
      (z : ℝ≥0∞) * ∫⁻ x in Λ, ∫⁻ ω,
        F (x, ω) * insertionBoltzmannFactor φ β x (ω.window (shellBall x₀ R)) ∂Q ∂ν) ∧
    ((z : ℝ≥0∞) * ∫⁻ x in Λ, ∫⁻ ω,
        F (x, ω) * insertionBoltzmannFactor φ β x (ω.window (shellBall x₀ R)) ∂Q ∂ν ≤
      (z : ℝ≥0∞) * ∫⁻ x in Λ, ∫⁻ ω, F (x, ω) * insertionBoltzmannFactor φ β x ω ∂Q ∂ν +
        (z : ℝ≥0∞) * ((M : ℝ≥0∞) * ((z : ℝ≥0∞) *
          ∫⁻ x in Λ, ∫⁻ y in (shellBall x₀ R)ᶜ, mayerFun φ β x y ∂ν ∂ν))) := by
  have hBRm := measurableSet_shellBall x₀ R
  have hfac (x : S) (ω : PointConfig S) : insertionBoltzmannFactor φ β x ω =
      insertionBoltzmannFactor φ β x (ω.window (shellBall x₀ R)) *
        insertionBoltzmannFactor φ β x (ω.window (shellBall x₀ R)ᶜ) := by
    conv_lhs => rw [← PointConfig.concat_self (shellBall x₀ R) ω]
    exact insertionBoltzmannFactor_concat φ β (shellBall x₀ R) x ω ω
  refine ⟨mul_le_mul' le_rfl (lintegral_mono fun x ↦ lintegral_mono fun ω ↦ mul_le_mul' le_rfl (by
      rw [hfac x ω]; exact mul_le_of_le_one_right' (insertionBoltzmannFactor_le_one φ β x _))), ?_⟩
  have hbf_hi (x : S) (ω : PointConfig S) :
      insertionBoltzmannFactor φ β x (ω.window (shellBall x₀ R)) ≤
        insertionBoltzmannFactor φ β x ω +
          (1 - insertionBoltzmannFactor φ β x (ω.window (shellBall x₀ R)ᶜ)) := by
    rw [hfac x ω]
    calc _ = insertionBoltzmannFactor φ β x (ω.window (shellBall x₀ R)) *
            (insertionBoltzmannFactor φ β x (ω.window (shellBall x₀ R)ᶜ) +
              (1 - insertionBoltzmannFactor φ β x (ω.window (shellBall x₀ R)ᶜ))) := by
            rw [add_tsub_cancel_of_le (insertionBoltzmannFactor_le_one φ β x _), mul_one]
      _ ≤ _ := (mul_add _ _ _).trans_le
          (add_le_add le_rfl (mul_le_of_le_one_left' (insertionBoltzmannFactor_le_one φ β x _)))
  have hm_may := measurable_setLIntegral_mayer hφ_meas (β := β) (ν := ν) hBRm.compl
  refine (mul_le_mul' le_rfl ?_).trans_eq (mul_add _ _ _)
  rw [← lintegral_const_mul _ hm_may, ← lintegral_const_mul _ (hm_may.const_mul _),
    ← lintegral_add_left (measurable_lintegral_mul_bf hφ_meas β hF)]
  refine lintegral_mono fun x ↦ ?_
  have hm_sub : Measurable fun ω : PointConfig S ↦
      1 - insertionBoltzmannFactor φ β x (ω.window (shellBall x₀ R)ᶜ) := measurable_const.sub
    ((measurable_insertionBoltzmannFactor hφ_meas β).comp
      (measurable_const.prodMk (measurable_window_of_measurableSet hBRm.compl)))
  refine (lintegral_mono fun ω ↦ (mul_le_mul' le_rfl (hbf_hi x ω)).trans <|
    (mul_add _ _ _).trans_le <| add_le_add le_rfl (mul_le_mul' (hF_le x ω) le_rfl)).trans ?_
  rw [lintegral_add_left (measurable_mul_bf_snd hφ_meas β hF x), lintegral_const_mul _ hm_sub]
  exact add_le_add le_rfl (mul_le_mul' le_rfl (hQ_tail x))

private lemma lintegral_indicator_window_concat_gibbsSpecMeasure_le {S : Type*} [MetricSpace S]
    [ProperSpace S] [MeasurableSpace S] [BorelSpace S] {ν : Measure S} [IsLocallyFiniteMeasure ν]
    [NullSingletonClass ν] {φ : S → S → ℝ≥0∞} {z β : ℝ≥0} {Λ : Set S} (hΛb : IsBounded Λ)
    (hΛm : MeasurableSet Λ) {E : Set (PointConfig S)} (hE : MeasurableSet E) (γ : PointConfig S) :
    ∫⁻ ω, E.indicator 1 ((PointConfig.concat Λ ω γ).window Λ) ∂gibbsSpecMeasure ν φ z β Λ γ ≤
      ENNReal.ofReal (Real.exp ((z : ℝ) * (ν Λ).toReal)) *
        windowPoissonConfigMeasure z ν Λ E := by
  simp_rw [PointConfig.window_concat_self]
  rw [lintegral_congr_ae <| (ae_window_eq_self_gibbsSpecMeasure ν φ z β hΛm γ).mono
    fun ω hω ↦ by rw [hω], lintegral_indicator_one hE]
  exact gibbsSpecMeasure_le_exp_mul_windowPoisson ν φ z β hΛm (measure_ne_top_of_isBounded hΛb) γ E

end PrivateHelpers

/-! ### Window Poisson domination for continuum Gibbs measures -/

section WindowDomination

variable {S : Type*} [MetricSpace S] [ProperSpace S] [MeasurableSpace S] [BorelSpace S]

/-- Every continuum Gibbs measure for a nonnegative pair potential has every bounded measurable
window marginal exponentially dominated by `windowPoissonConfigMeasure z ν Λ`. -/
public theorem IsContinuumGibbsMeasure.map_window_le_exp_mul_windowPoisson
    {ν : Measure S} [IsLocallyFiniteMeasure ν] [NullSingletonClass ν]
    {φ : S → S → ℝ≥0∞} {z β : ℝ≥0} {P : Measure (PointConfig S)}
    (hP : IsContinuumGibbsMeasure ν φ z β P) {Λ : Set S} (hΛb : IsBounded Λ)
    (hΛm : MeasurableSet Λ) :
    P.map (PointConfig.window Λ) ≤
      ENNReal.ofReal (Real.exp ((z : ℝ) * (ν Λ).toReal)) • windowPoissonConfigMeasure z ν Λ := by
  have : IsProbabilityMeasure P := hP.isProbabilityMeasure
  have hw := measurable_window_of_measurableSet hΛm
  refine Measure.le_iff.mpr fun E hE ↦ ?_
  have hf : Measurable fun ω : PointConfig S ↦
      E.indicator (1 : PointConfig S → ℝ≥0∞) (ω.window Λ) := (measurable_one.indicator hE).comp hw
  rw [Measure.map_apply hw hE, ← lintegral_indicator_one (hw hE),
    show (PointConfig.window Λ ⁻¹' E).indicator (1 : PointConfig S → ℝ≥0∞) =
      fun ω ↦ E.indicator (1 : PointConfig S → ℝ≥0∞) (ω.window Λ) from
      funext fun ω ↦ by by_cases hω : ω.window Λ ∈ E <;> simp [hω], hP.lintegral_eq hΛb hΛm hf]
  simp only [_root_.smul_apply, smul_eq_mul]
  exact (lintegral_mono fun γ ↦
    lintegral_indicator_window_concat_gibbsSpecMeasure_le hΛb hΛm hE γ).trans_eq (by simp)

end WindowDomination

/-! ### Finite-volume tightness and limit GNZ verification -/

section ExistenceProof

variable {S : Type*} [MetricSpace S] [ProperSpace S] [MeasurableSpace S] [BorelSpace S]
variable {ν : Measure S} [IsLocallyFiniteMeasure ν] [NullSingletonClass ν]
variable {φ : S → S → ℝ≥0∞} {z β : ℝ≥0}

private lemma isProb_freeGibbs (hφ_meas : Measurable (Function.uncurry φ)) (x₀ : S) (n : ℕ) :
    IsProbabilityMeasure (gibbsSpecMeasure ν φ z β (shellBall x₀ n) PointConfig.empty) :=
  isProbabilityMeasure_gibbsSpecMeasure ν hφ_meas z β (measurableSet_shellBall x₀ n)
    (measure_ne_top_of_isBounded (isBounded_shellBall x₀ n)) PointConfig.empty

private lemma lintegral_ncard_windowPoisson (x₀ : S) (k : ℕ) :
    ∫⁻ ω, ((ω.pts ∩ shellBall x₀ k).ncard : ℝ≥0∞)
      ∂windowPoissonConfigMeasure z ν (shellBall x₀ k) = (z : ℝ≥0∞) * ν (shellBall x₀ k) := by
  have hBk := measurableSet_shellBall x₀ k; have hBkb := isBounded_shellBall x₀ k
  have : NullSingletonClass (ν.restrict (shellBall x₀ k)) :=
    ⟨fun x ↦ le_antisymm ((Measure.restrict_apply_le _ _).trans (measure_singleton x).le) bot_le⟩
  rw [windowPoissonConfigMeasure_eq_poissonConfigMeasure_restrict z ν hBk]
  have heq (ω : PointConfig S) : ((ω.pts ∩ shellBall x₀ k).ncard : ℝ≥0∞) =
      ∑' x : ω.pts, (shellBall x₀ k).indicator (1 : S → ℝ≥0∞) x.val := by
    rw [tsum_subtype ω.pts ((shellBall x₀ k).indicator (1 : S → ℝ≥0∞)),
      show (fun x : S ↦ ω.pts.indicator ((shellBall x₀ k).indicator (1 : S → ℝ≥0∞)) x) =
        (ω.pts ∩ shellBall x₀ k).indicator (fun _ ↦ (1 : ℝ≥0∞)) from funext fun x ↦ by
      by_cases h1 : x ∈ ω.pts <;> by_cases h2 : x ∈ shellBall x₀ k <;> simp [h1, h2],
      ← tsum_subtype (ω.pts ∩ shellBall x₀ k) (fun _ ↦ (1 : ℝ≥0∞)), ENNReal.tsum_set_one,
      ← (ω.finite_inter hBkb).cast_ncard_eq, ENat.toENNReal_coe]
  simp_rw [heq]
  rw [lintegral_tsum_poissonConfigMeasure z (ν.restrict (shellBall x₀ k))
    (F := fun p : S × PointConfig S ↦ (shellBall x₀ k).indicator (1 : S → ℝ≥0∞) p.1)
    ((measurable_one.indicator hBk).comp measurable_fst)]
  simp [lintegral_indicator_one hBk]

private lemma gibbsSpecMeasure_map_window_le_of_le (hφ : IsSymmetricPairPotential φ)
    (hφ_meas : Measurable (Function.uncurry φ)) (x₀ : S) {k n : ℕ} (hkn : k ≤ n) :
    (gibbsSpecMeasure ν φ z β (shellBall x₀ n) PointConfig.empty).map
        (PointConfig.window (shellBall x₀ k)) ≤
      ENNReal.ofReal (Real.exp ((z : ℝ) * (ν (shellBall x₀ k)).toReal)) •
        windowPoissonConfigMeasure z ν (shellBall x₀ k) := by
  have hBk := measurableSet_shellBall x₀ k; have hBn := measurableSet_shellBall x₀ n
  have hsub := shellBall_mono x₀ hkn; have hwk := measurable_window_of_measurableSet hBk
  have := isProb_freeGibbs (ν := ν) (z := z) (β := β) hφ_meas x₀ n
  refine Measure.le_iff.mpr fun E hE ↦ ?_
  have hf : Measurable fun ω : PointConfig S ↦
      E.indicator (1 : PointConfig S → ℝ≥0∞) (ω.window (shellBall x₀ k)) :=
    (measurable_one.indicator hE).comp hwk
  rw [Measure.map_apply hwk hE, ← lintegral_indicator_one (hwk hE),
    show (PointConfig.window (shellBall x₀ k) ⁻¹' E).indicator (1 : PointConfig S → ℝ≥0∞) =
      fun η ↦ E.indicator (1 : PointConfig S → ℝ≥0∞)
        ((PointConfig.concat (shellBall x₀ n) η PointConfig.empty).window (shellBall x₀ k)) from
      funext fun η ↦ by
        rw [show (PointConfig.concat (shellBall x₀ n) η PointConfig.empty).window (shellBall x₀ k) =
            η.window (shellBall x₀ k) by
          ext x; simp only [PointConfig.pts_window, PointConfig.pts_concat, PointConfig.pts_empty,
            empty_inter, union_empty, mem_inter_iff]
          exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, hsub h2⟩, h2⟩⟩]
        by_cases hη : η.window (shellBall x₀ k) ∈ E <;> simp [hη],
    ← lintegral_gibbsSpecMeasure_consistency ν hφ hφ_meas z β hBk hBn hsub
      (measure_ne_top_of_isBounded (isBounded_shellBall x₀ n)) PointConfig.empty hf]
  simp only [_root_.smul_apply, smul_eq_mul]
  exact (lintegral_mono fun η ↦ lintegral_indicator_window_concat_gibbsSpecMeasure_le
    (isBounded_shellBall x₀ k) hBk hE _).trans_eq (by simp)

section FixedLimit

variable (hφ : IsSymmetricPairPotential φ) (hφ_meas : Measurable (Function.uncurry φ)) (x₀ : S)
variable (sub : ℕ → ℕ) {P : Measure (PointConfig S)} [IsProbabilityMeasure P]
variable (hlocal_int : ∀ (Λ : Set S), IsBounded Λ → ∀ (f : PointConfig S → ℝ), Measurable f →
    (∃ M, ∀ ω, |f ω| ≤ M) → (∀ ω, f (ω.window Λ) = f ω) →
    Tendsto (fun j : ℕ ↦
      ∫ ω, f ω ∂gibbsSpecMeasure ν φ z β (shellBall x₀ (sub j)) PointConfig.empty)
      atTop (𝓝 (∫ ω, f ω ∂P)))

include hφ hφ_meas sub hlocal_int in
private lemma lintegral_one_sub_insertionBoltzmannFactor_compl_le (R : ℕ) (x : S) :
    ∫⁻ ω, (1 - insertionBoltzmannFactor φ β x (ω.window (shellBall x₀ R)ᶜ)) ∂P ≤
      (z : ℝ≥0∞) * ∫⁻ y in (shellBall x₀ R)ᶜ, mayerFun φ β x y ∂ν := by
  have : ∀ j, IsProbabilityMeasure
      (gibbsSpecMeasure ν φ z β (shellBall x₀ (sub j)) PointConfig.empty) :=
    fun j ↦ isProb_freeGibbs hφ_meas x₀ (sub j)
  let D (M : ℕ) : Set S := shellBall x₀ M \ shellBall x₀ R
  let f (M : ℕ) (ω : PointConfig S) : ℝ≥0∞ := 1 - insertionBoltzmannFactor φ β x (ω.window (D M))
  have hDm (M : ℕ) := (measurableSet_shellBall x₀ M).diff (measurableSet_shellBall x₀ R)
  have hf_meas (M : ℕ) : Measurable (f M) := measurable_const.sub
    ((measurable_insertionBoltzmannFactor hφ_meas β).comp
      (measurable_const.prodMk (measurable_window_of_measurableSet (hDm M))))
  have hE_mono (ω : PointConfig S) : Monotone fun M ↦ insertionPairEnergy φ x (ω.window (D M)) :=
    fun _ _ hM ↦ by
      simp only [insertionPairEnergy_def, tsum_subtype, PointConfig.pts_window]
      exact tsum_le_tsum fun y ↦ indicator_le_indicator_of_subset
        (inter_subset_inter_right _ (Set.sdiff_subset_sdiff_left (shellBall_mono x₀ hM)))
        (fun _ ↦ bot_le) y
  have hf_mono : Monotone f := fun _ _ hM ω ↦ by
    dsimp only [f]; simp_rw [insertionBoltzmannFactor_def]
    exact tsub_le_tsub_left (expNegENNReal_antitone (mul_le_mul' le_rfl (hE_mono ω hM))) 1
  have hsup (ω : PointConfig S) :
      ⨆ M, f M ω = 1 - insertionBoltzmannFactor φ β x (ω.window (shellBall x₀ R)ᶜ) := by
    have hE_sup : (⨆ M, insertionPairEnergy φ x (ω.window (D M))) =
        insertionPairEnergy φ x (ω.window (shellBall x₀ R)ᶜ) := by
      simp_rw [insertionPairEnergy_def, tsum_subtype, PointConfig.pts_window]
      rw [← tsum_iSup_of_monotone fun y _ _ hM ↦ indicator_le_indicator_of_subset
        (inter_subset_inter_right _ (Set.sdiff_subset_sdiff_left (shellBall_mono x₀ hM)))
        (fun _ ↦ bot_le) y]
      refine tsum_congr fun y ↦ ?_
      by_cases hy : y ∈ ω.pts ∩ (shellBall x₀ R)ᶜ
      · obtain ⟨M₀, hM₀⟩ := exists_subset_shellBall x₀ (isBounded_singleton (x := y))
        rw [indicator_of_mem hy]
        exact le_antisymm (iSup_le fun _ ↦ indicator_le_self _ _ _) (le_iSup_of_le M₀ <| by
          rw [indicator_of_mem (⟨hy.1, hM₀ (mem_singleton y), hy.2⟩ : y ∈ ω.pts ∩ D M₀)])
      · rw [indicator_of_notMem hy]
        exact le_antisymm (iSup_le fun M ↦ by
          rw [indicator_of_notMem (fun h : y ∈ ω.pts ∩ D M ↦ hy ⟨h.1, h.2.2⟩)]) bot_le
    have hcont : Continuous fun t : ℝ≥0∞ ↦ 1 - expNegENNReal ((β : ℝ≥0∞) * t) :=
      (ENNReal.continuous_sub_left ENNReal.one_ne_top).comp
        (continuous_expNegENNReal.comp (ENNReal.continuous_const_mul ENNReal.coe_ne_top))
    exact tendsto_nhds_unique (tendsto_atTop_iSup fun _ _ hM ↦ hf_mono hM ω) <| by
      simpa [f, Function.comp_def, insertionBoltzmannFactor_def] using
        hcont.continuousAt.tendsto.comp (hE_sup ▸ tendsto_atTop_iSup (hE_mono ω))
  calc ∫⁻ ω, (1 - insertionBoltzmannFactor φ β x (ω.window (shellBall x₀ R)ᶜ)) ∂P
      = ∫⁻ ω, (⨆ M, f M ω) ∂P := lintegral_congr fun ω ↦ (hsup ω).symm
    _ = ⨆ M, ∫⁻ ω, f M ω ∂P := lintegral_iSup hf_meas hf_mono
    _ ≤ (z : ℝ≥0∞) * ∫⁻ y in (shellBall x₀ R)ᶜ, mayerFun φ β x y ∂ν := iSup_le fun M ↦
        le_of_tendsto (tendsto_lintegral_of_bounded_local
          (hlocal_int (shellBall x₀ M) (isBounded_shellBall x₀ M)) (hf_meas M) (M := 1)
          (fun _ ↦ tsub_le_self) fun ω ↦ by
            dsimp only [f]; rw [PointConfig.window_window, Set.inter_eq_right.mpr Set.sdiff_subset])
          (Eventually.of_forall fun j ↦
            (lintegral_one_sub_insertionBoltzmannFactor_window_gibbsSpecMeasure_le ν hφ hφ_meas z β
              (measurableSet_shellBall x₀ (sub j))
              (measure_ne_top_of_isBounded (isBounded_shellBall x₀ (sub j)))
              PointConfig.empty (hDm M) x).trans (mul_le_mul' le_rfl
                (lintegral_mono_set (t := (shellBall x₀ R)ᶜ) fun _ h ↦ h.1.2)))

variable (hsub : StrictMono sub)
variable (hP_dom : ∀ k : ℕ, P.map (PointConfig.window (shellBall x₀ k)) ≤
    ENNReal.ofReal (Real.exp ((z : ℝ) * (ν (shellBall x₀ k)).toReal)) •
      windowPoissonConfigMeasure z ν (shellBall x₀ k))

include hφ hφ_meas sub hsub hP_dom hlocal_int

private lemma tendsto_lhs_local_of_limit {k : ℕ} {Λ : Set S} (hΛm : MeasurableSet Λ)
    (hΛ_sub : Λ ⊆ shellBall x₀ k) {M : ℝ≥0} {F : S × PointConfig S → ℝ≥0∞} (hF : Measurable F)
    (hF_le : ∀ x ω, F (x, ω) ≤ (M : ℝ≥0∞))
    (hF_loc : ∀ x ω, F (x, ω.window (shellBall x₀ k)) = F (x, ω)) :
    Tendsto (fun j ↦ ∫⁻ ω, (∑' x : ↑(ω.pts ∩ Λ), F (x.val, ω.erasePt x.val))
        ∂gibbsSpecMeasure ν φ z β (shellBall x₀ (sub j)) PointConfig.empty)
      atTop (𝓝 (∫⁻ ω, (∑' x : ↑(ω.pts ∩ Λ), F (x.val, ω.erasePt x.val)) ∂P)) := by
  let μ (j : ℕ) := gibbsSpecMeasure ν φ z β (shellBall x₀ (sub j)) PointConfig.empty
  have : ∀ j, IsProbabilityMeasure (μ j) := fun j ↦ isProb_freeGibbs hφ_meas x₀ (sub j)
  have hBk := measurableSet_shellBall x₀ k; have hBkb := isBounded_shellBall x₀ k
  have hΛb := hBkb.subset hΛ_sub; let πk := windowPoissonConfigMeasure z ν (shellBall x₀ k)
  let ck : ℝ≥0∞ := ENNReal.ofReal (Real.exp ((z : ℝ) * (ν (shellBall x₀ k)).toReal))
  let L (ω : PointConfig S) : ℝ≥0∞ := ∑' x : ↑(ω.pts ∩ Λ), F (x.val, ω.erasePt x.val)
  have hL_meas : Measurable L := measurable_tsum_window_erasePt hΛb hΛm hF
  have hL_loc (ω : PointConfig S) : L (ω.window (shellBall x₀ k)) = L ω := by
    dsimp only [L]
    rw [tsum_set_congr (by rw [PointConfig.pts_window, inter_assoc, inter_eq_right.mpr hΛ_sub])
      (fun x ↦ F (x, (ω.window (shellBall x₀ k)).erasePt x))]
    refine tsum_congr fun x ↦ ?_
    have her : ((ω.window (shellBall x₀ k)).erasePt x.val).window (shellBall x₀ k) =
        (ω.erasePt x.val).window (shellBall x₀ k) := by
      ext y; simp only [PointConfig.pts_window, PointConfig.pts_erasePt, mem_inter_iff,
        Set.mem_sdiff, mem_singleton_iff]; tauto
    rw [← hF_loc x.val ((ω.window (shellBall x₀ k)).erasePt x.val), her, hF_loc]
  let H (ω : PointConfig S) : ℝ≥0∞ := (M : ℝ≥0∞) * ((ω.pts ∩ shellBall x₀ k).ncard : ℝ≥0∞)
  have hncard_m : Measurable fun ω : PointConfig S ↦ ((ω.pts ∩ shellBall x₀ k).ncard : ℝ≥0∞) :=
    measurable_from_top.comp (measurable_ncard_inter_of_isBounded hBkb hBk)
  have hH_meas : Measurable H := measurable_const.mul hncard_m
  have hH_loc (ω : PointConfig S) : H (ω.window (shellBall x₀ k)) = H ω := by
    dsimp only [H]; rw [PointConfig.pts_window, inter_assoc, inter_self]
  have hL_le_H (ω : PointConfig S) : L ω ≤ H ω :=
    calc ∑' x : ↑(ω.pts ∩ Λ), F (x.val, ω.erasePt x.val)
        ≤ ∑' _ : ↑(ω.pts ∩ Λ), (M : ℝ≥0∞) * 1 :=
          tsum_le_tsum fun x ↦ (hF_le x.val _).trans_eq (mul_one _).symm
      _ = (M : ℝ≥0∞) * ∑' _ : ↑(ω.pts ∩ Λ), (1 : ℝ≥0∞) := ENNReal.tsum_mul_left
      _ ≤ (M : ℝ≥0∞) * ∑' _ : ↑(ω.pts ∩ shellBall x₀ k), (1 : ℝ≥0∞) := by
          rw [ENNReal.tsum_set_one, ENNReal.tsum_set_one]; gcongr
      _ = H ω := by
          rw [ENNReal.tsum_set_one, ← (ω.finite_inter hBkb).cast_ncard_eq, ENat.toENNReal_coe]
  have hH_int_fin : ∫⁻ ω, H ω ∂πk ≠ ⊤ := by
    dsimp only [H]; rw [lintegral_const_mul _ hncard_m, lintegral_ncard_windowPoisson x₀ k]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top_of_isBounded hBkb))
  let tailFun (K : ℕ) (ω : PointConfig S) : ℝ≥0∞ := {η | (K : ℝ≥0∞) < H η}.indicator H ω
  have htailFun_m (K : ℕ) : Measurable (tailFun K) :=
    hH_meas.indicator (measurableSet_lt measurable_const hH_meas)
  have htailFun_loc (K : ℕ) (ω : PointConfig S) :
      tailFun K (ω.window (shellBall x₀ k)) = tailFun K ω := by
    dsimp only [tailFun]; by_cases h : (K : ℝ≥0∞) < H ω <;> simp [hH_loc ω, h]
  have hL_le_LK (K : ℕ) (ω : PointConfig S) : L ω ≤ min (L ω) (K : ℝ≥0∞) + tailFun K ω := by
    by_cases h : L ω ≤ (K : ℝ≥0∞)
    · exact (min_eq_left h).symm.trans_le le_self_add
    · exact (hL_le_H ω).trans
        ((indicator_of_mem ((lt_of_not_ge h).trans_le (hL_le_H ω)) H).symm.trans_le le_add_self)
  have htail_tend : Tendsto (fun K ↦ ck * ∫⁻ ω, tailFun K ω ∂πk) atTop (𝓝 0) := by
    have hdom_tend : Tendsto (fun K ↦ ∫⁻ ω, tailFun K ω ∂πk) atTop (𝓝 0) := by
      rw [show (0 : ℝ≥0∞) = ∫⁻ _ : PointConfig S, 0 ∂πk by simp]
      refine tendsto_lintegral_of_dominated_convergence H htailFun_m
        (fun _ ↦ Eventually.of_forall fun _ ↦ indicator_le_self _ _ _) hH_int_fin
        (Eventually.of_forall fun ω ↦ ?_)
      obtain ⟨K₀, hK₀⟩ := ENNReal.exists_nat_gt
        (ENNReal.mul_ne_top (ENNReal.coe_ne_top (r := M)) (ENNReal.natCast_ne_top _) : H ω ≠ ⊤)
      exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨K₀, fun K hK ↦
        (indicator_of_notMem (not_lt.mpr (hK₀.le.trans (Nat.cast_le.mpr hK))) _).symm⟩)
    simpa [ck, Function.comp_def] using
      ((ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).continuousAt.tendsto.comp hdom_tend)
  have hev_k : ∀ᶠ j in atTop, k ≤ sub j := hsub.tendsto_atTop.eventually (eventually_ge_atTop k)
  have hdom_bd {Q : Measure (PointConfig S)} (hQ : Q.map (PointConfig.window (shellBall x₀ k)) ≤
      ck • πk) (K : ℕ) : ∫⁻ ω, L ω ∂Q ≤ (∫⁻ ω, min (L ω) (K : ℝ≥0∞) ∂Q) +
      ck * ∫⁻ ω, tailFun K ω ∂πk := (lintegral_mono (hL_le_LK K)).trans <| by
    rw [lintegral_add_left (hL_meas.min measurable_const)]
    exact add_le_add le_rfl (lintegral_local_le_of_map_window_le hBk hQ (htailFun_m K)
      (htailFun_loc K))
  have hfin_bd {Q : Measure (PointConfig S)} (hQ : Q.map (PointConfig.window (shellBall x₀ k)) ≤
      ck • πk) : ∫⁻ ω, L ω ∂Q ≠ ⊤ := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hH_int_fin)
    ((lintegral_mono hL_le_H).trans (lintegral_local_le_of_map_window_le hBk hQ hH_meas hH_loc))
  exact tendsto_ennreal_of_sandwich (aK := fun K j ↦ ∫⁻ ω, min (L ω) (K : ℝ≥0∞) ∂μ j)
    (bK := fun K ↦ ∫⁻ ω, min (L ω) (K : ℝ≥0∞) ∂P) (tail := fun K ↦ ck * ∫⁻ ω, tailFun K ω ∂πk)
    (fun K ↦ tendsto_lintegral_of_bounded_local (hlocal_int (shellBall x₀ k) hBkb)
      (hL_meas.min measurable_const) (M := (K : ℝ≥0))
      (fun _ ↦ min_le_right _ _) (fun ω ↦ congrArg (min · (K : ℝ≥0∞)) (hL_loc ω)))
    (fun _ ↦ Eventually.of_forall fun _ ↦ lintegral_mono fun _ ↦ min_le_left _ _)
    (fun K ↦ hev_k.mono fun _ hj ↦
      hdom_bd (gibbsSpecMeasure_map_window_le_of_le hφ hφ_meas x₀ hj) K)
    (fun _ ↦ lintegral_mono fun _ ↦ min_le_left _ _) (hdom_bd (hP_dom k)) htail_tend
    (hev_k.mono fun _ hj ↦ hfin_bd (gibbsSpecMeasure_map_window_le_of_le hφ hφ_meas x₀ hj))
    (hfin_bd (hP_dom k))

private lemma gnz_bounded_local_of_limit {k : ℕ} {Λ : Set S} (hΛm : MeasurableSet Λ)
    (hΛ_sub : Λ ⊆ shellBall x₀ k) (hΛ_mayer : ∫⁻ x in Λ, ∫⁻ y, mayerFun φ β x y ∂ν ∂ν < ⊤)
    {M : ℝ≥0} {F : S × PointConfig S → ℝ≥0∞} (hF : Measurable F)
    (hF_le : ∀ x ω, F (x, ω) ≤ (M : ℝ≥0∞))
    (hF_loc : ∀ x ω, F (x, ω.window (shellBall x₀ k)) = F (x, ω)) :
    ∫⁻ ω, (∑' x : ↑(ω.pts ∩ Λ), F (x.val, ω.erasePt x.val)) ∂P =
      (z : ℝ≥0∞) * ∫⁻ x in Λ, ∫⁻ ω, F (x, ω) * insertionBoltzmannFactor φ β x ω ∂P ∂ν := by
  let μ (j : ℕ) := gibbsSpecMeasure ν φ z β (shellBall x₀ (sub j)) PointConfig.empty
  have : ∀ j, IsProbabilityMeasure (μ j) := fun j ↦ isProb_freeGibbs hφ_meas x₀ (sub j)
  have hΛb := (isBounded_shellBall x₀ k).subset hΛ_sub
  let L (ω : PointConfig S) : ℝ≥0∞ := ∑' x : ↑(ω.pts ∩ Λ), F (x.val, ω.erasePt x.val)
  let R_int (Q : Measure (PointConfig S)) : ℝ≥0∞ :=
    (z : ℝ≥0∞) * ∫⁻ x in Λ, ∫⁻ ω, F (x, ω) * insertionBoltzmannFactor φ β x ω ∂Q ∂ν
  have hLHS_tend := tendsto_lhs_local_of_limit hφ hφ_meas x₀ sub hlocal_int hsub hP_dom
    hΛm hΛ_sub hF hF_le hF_loc
  have hfv_gnz : ∀ᶠ j in atTop, ∫⁻ ω, L ω ∂μ j = R_int (μ j) :=
    (hsub.tendsto_atTop.eventually (eventually_ge_atTop k)).mono fun j hj ↦ by
      rw [(satisfiesGNZ_gibbsSpecMeasure ν hφ hφ_meas z β (measurableSet_shellBall x₀ (sub j))
        (measure_ne_top_of_isBounded (isBounded_shellBall x₀ (sub j)))
        PointConfig.empty).lintegral_tsum_window_eq hΛm hF]
      have hdens : (ν.restrict (shellBall x₀ (sub j))).withDensity (fun x ↦
          insertionBoltzmannFactor φ β x (PointConfig.empty.window (shellBall x₀ (sub j))ᶜ)) =
          ν.restrict (shellBall x₀ (sub j)) := by
        simp_rw [PointConfig.empty_window, insertionBoltzmannFactor_empty]; simp
      rw [hdens, Measure.restrict_restrict hΛm,
        inter_eq_left.mpr (hΛ_sub.trans (shellBall_mono x₀ hj))]
  let Δ (R : ℕ) : ℝ≥0∞ := (z : ℝ≥0∞) * ((M : ℝ≥0∞) * ((z : ℝ≥0∞) *
    ∫⁻ x in Λ, ∫⁻ y in (shellBall x₀ R)ᶜ, mayerFun φ β x y ∂ν ∂ν))
  have hgap (R : ℕ) (hRk : k ≤ R) :
      ∫⁻ ω, L ω ∂P ≤ R_int P + Δ R ∧ R_int P ≤ (∫⁻ ω, L ω ∂P) + Δ R := by
    have hBRm := measurableSet_shellBall x₀ R; have hBRb := isBounded_shellBall x₀ R
    let gR (ω : PointConfig S) : ℝ≥0∞ := (z : ℝ≥0∞) *
      ∫⁻ x in Λ, F (x, ω) * insertionBoltzmannFactor φ β x (ω.window (shellBall x₀ R)) ∂ν
    have hFbf_m : Measurable fun p : S × PointConfig S ↦
        F p * insertionBoltzmannFactor φ β p.1 (p.2.window (shellBall x₀ R)) :=
      hF.mul ((measurable_insertionBoltzmannFactor hφ_meas β).comp
        (measurable_fst.prodMk ((measurable_window_of_measurableSet hBRm).comp measurable_snd)))
    have hgR_tend : Tendsto (fun j ↦ ∫⁻ ω, gR ω ∂μ j) atTop (𝓝 (∫⁻ ω, gR ω ∂P)) :=
      tendsto_lintegral_of_bounded_local (hlocal_int (shellBall x₀ R) hBRb)
        (measurable_const.mul hFbf_m.lintegral_prod_left') (M := z * M * (ν Λ).toNNReal)
        (fun ω ↦ (mul_le_mul' le_rfl (lintegral_mono fun x ↦
          mul_le_mul' (hF_le x ω) (insertionBoltzmannFactor_le_one φ β x _))).trans_eq <| by
            simp [ENNReal.coe_mul, ENNReal.coe_toNNReal (measure_ne_top_of_isBounded hΛb),
              mul_assoc]) fun ω ↦ by
        dsimp only [gR]; congr 1; refine lintegral_congr fun x ↦ ?_
        rw [PointConfig.window_window, inter_self, ← hF_loc x (ω.window (shellBall x₀ R)),
          PointConfig.window_window, inter_eq_right.mpr (shellBall_mono x₀ hRk), hF_loc]
    have hG_eq (Q : Measure (PointConfig S)) [IsProbabilityMeasure Q] :
        ∫⁻ ω, gR ω ∂Q = (z : ℝ≥0∞) * ∫⁻ x in Λ, ∫⁻ ω,
          F (x, ω) * insertionBoltzmannFactor φ β x (ω.window (shellBall x₀ R)) ∂Q ∂ν := by
      dsimp only [gR]
      rw [lintegral_const_mul _ hFbf_m.lintegral_prod_left',
        lintegral_lintegral_swap (show AEMeasurable (uncurry fun ω x ↦
          F (x, ω) * insertionBoltzmannFactor φ β x (ω.window (shellBall x₀ R)))
          (Q.prod (ν.restrict Λ)) from (hFbf_m.comp measurable_swap).aemeasurable)]
    have hP_sand := boltzmann_cutoff_sandwich hφ_meas x₀ hF hF_le (Λ := Λ) (R := R) (Q := P)
      (lintegral_one_sub_insertionBoltzmannFactor_compl_le hφ hφ_meas x₀ sub hlocal_int R)
    have hμ_sand (j : ℕ) := boltzmann_cutoff_sandwich hφ_meas x₀ hF hF_le (Λ := Λ) (R := R)
      (Q := μ j) fun x ↦ (lintegral_one_sub_insertionBoltzmannFactor_window_gibbsSpecMeasure_le
        ν hφ hφ_meas z β (measurableSet_shellBall x₀ (sub j))
        (measure_ne_top_of_isBounded (isBounded_shellBall x₀ (sub j)))
        PointConfig.empty hBRm.compl x).trans (mul_le_mul' le_rfl (lintegral_mono_set
          inter_subset_left))
    rw [← hG_eq P] at hP_sand
    refine ⟨(le_of_tendsto_of_tendsto hLHS_tend hgR_tend
        (hfv_gnz.mono fun j hj ↦ by dsimp only; rw [hj, hG_eq (μ j)]; exact (hμ_sand j).1)).trans
        hP_sand.2,
      hP_sand.1.trans (le_of_tendsto_of_tendsto hgR_tend (hLHS_tend.add tendsto_const_nhds)
        (hfv_gnz.mono fun j hj ↦ by dsimp only; rw [hj, hG_eq (μ j)]; exact (hμ_sand j).2))⟩
  have hΔ_tend : Tendsto Δ atTop (𝓝 0) := by
    have hmul (c : ℝ≥0) {f : ℕ → ℝ≥0∞} (hf : Tendsto f atTop (𝓝 0)) :
        Tendsto (fun R ↦ (c : ℝ≥0∞) * f R) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        (ENNReal.continuous_const_mul ENNReal.coe_ne_top (a := (c : ℝ≥0∞))).continuousAt.tendsto
          |>.comp hf
    exact hmul z (hmul M (hmul z (tendsto_mayer_tail_zero hφ_meas x₀ hΛ_mayer)))
  exact le_antisymm
    (ge_of_tendsto (by simpa using tendsto_const_nhds.add hΔ_tend)
      (eventually_atTop.mpr ⟨k, fun R hR ↦ (hgap R hR).1⟩))
    (ge_of_tendsto (by simpa using tendsto_const_nhds.add hΔ_tend)
      (eventually_atTop.mpr ⟨k, fun R hR ↦ (hgap R hR).2⟩))

private lemma gnz_window_of_limit {k : ℕ} {Λ : Set S} (hΛm : MeasurableSet Λ)
    (hΛ_sub : Λ ⊆ shellBall x₀ k) (hΛ_mayer : ∫⁻ x in Λ, ∫⁻ y, mayerFun φ β x y ∂ν ∂ν < ⊤)
    {F : S × PointConfig S → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, (∑' x : ↑(ω.pts ∩ Λ), F (x.val, ω.erasePt x.val)) ∂P =
      (z : ℝ≥0∞) * ∫⁻ x in Λ, ∫⁻ ω, F (x, ω) * insertionBoltzmannFactor φ β x ω ∂P ∂ν := by
  have hΛb := (isBounded_shellBall x₀ k).subset hΛ_sub
  let Φ₁ (G : S × PointConfig S → ℝ≥0∞) : ℝ≥0∞ :=
    ∫⁻ ω, (∑' x : ↑(ω.pts ∩ Λ), G (x.val, ω.erasePt x.val)) ∂P
  let Φ₂ (G : S × PointConfig S → ℝ≥0∞) : ℝ≥0∞ :=
    (z : ℝ≥0∞) * ∫⁻ x in Λ, ∫⁻ ω, G (x, ω) * insertionBoltzmannFactor φ β x ω ∂P ∂ν
  have hΦ₁_add {G₁ G₂ : S × PointConfig S → ℝ≥0∞} (hG₁ : Measurable G₁) :
      Φ₁ (G₁ + G₂) = Φ₁ G₁ + Φ₁ G₂ := by
    dsimp only [Φ₁]; simp_rw [Pi.add_apply, tsum_add]
    exact lintegral_add_left (measurable_tsum_window_erasePt hΛb hΛm hG₁) _
  have hΦ₂_add {G₁ G₂ : S × PointConfig S → ℝ≥0∞} (hG₁ : Measurable G₁) :
      Φ₂ (G₁ + G₂) = Φ₂ G₁ + Φ₂ G₂ := by
    dsimp only [Φ₂]
    simp_rw [Pi.add_apply, add_mul, lintegral_add_left (measurable_mul_bf_snd hφ_meas β hG₁ _)]
    rw [lintegral_add_left (measurable_lintegral_mul_bf hφ_meas β hG₁), mul_add]
  have hset : ∀ U : Set (S × PointConfig S), MeasurableSet U →
      Φ₁ (U.indicator 1) = Φ₂ (U.indicator 1) := by
    obtain ⟨hgen, hpi⟩ := generateFrom_local_prod_eq x₀
    have huniv : Φ₁ (univ.indicator 1) = Φ₂ (univ.indicator 1) :=
      gnz_bounded_local_of_limit hφ hφ_meas x₀ sub hlocal_int hsub hP_dom hΛm hΛ_sub hΛ_mayer
        (M := 1) (F := univ.indicator 1) (measurable_one.indicator MeasurableSet.univ)
        (fun _ _ ↦ indicator_le_self _ _ _) (fun _ _ ↦ rfl)
    have huniv_ne : Φ₂ (univ.indicator 1) ≠ ⊤ := ne_top_of_le_ne_top (b := (z : ℝ≥0∞) * ν Λ)
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top_of_isBounded (ν := ν) hΛb)) <| by
        dsimp only [Φ₂]; gcongr
        calc ∫⁻ x in Λ, ∫⁻ ω, univ.indicator (1 : S × PointConfig S → ℝ≥0∞) (x, ω) *
                insertionBoltzmannFactor φ β x ω ∂P ∂ν
            ≤ ∫⁻ _ in Λ, ∫⁻ _ : PointConfig S, (1 : ℝ≥0∞) ∂P ∂ν := lintegral_mono fun x ↦
              lintegral_mono fun ω ↦ by simpa using insertionBoltzmannFactor_le_one φ β x ω
          _ = ν Λ := by simp
    refine MeasurableSpace.induction_on_inter hgen hpi (by dsimp only [Φ₁, Φ₂]; simp) ?_ ?_ ?_
    · rintro U ⟨A, E, m, hA, hE, hloc, rfl⟩
      refine gnz_bounded_local_of_limit hφ hφ_meas x₀ sub hlocal_int hsub hP_dom hΛm
        (hΛ_sub.trans (shellBall_mono x₀ (le_max_left k m))) hΛ_mayer
        (M := 1) (measurable_one.indicator (hA.prod hE))
        (fun x ω ↦ by by_cases h : (x, ω) ∈ A ×ˢ E <;> simp [h]) fun x ω ↦ ?_
      have hE_r : ω.window (shellBall x₀ (max k m)) ∈ E ↔ ω ∈ E := by
        rw [← hloc (ω.window (shellBall x₀ (max k m))), PointConfig.window_window,
          inter_eq_right.mpr (shellBall_mono x₀ (le_max_right k m)), hloc ω]
      by_cases hx : x ∈ A <;> by_cases hω : ω ∈ E <;> simp [hx, hω, hE_r]
    · intro U hU ih
      have h1 := hΦ₁_add (G₂ := Uᶜ.indicator 1) (measurable_one.indicator hU)
      have h2 := hΦ₂_add (G₂ := Uᶜ.indicator 1) (measurable_one.indicator hU)
      rw [show U.indicator (1 : S × PointConfig S → ℝ≥0∞) + Uᶜ.indicator 1 = univ.indicator 1 from
        funext fun p ↦ by by_cases hp : p ∈ U <;> simp [hp]] at h1 h2
      have hfin : Φ₂ (U.indicator 1) ≠ ⊤ := ne_top_of_le_ne_top huniv_ne <| by
        dsimp only [Φ₂]; gcongr with x ω; by_cases h : (x, ω) ∈ U <;> simp
      rw [ih] at h1; exact (ENNReal.add_right_inj hfin).mp (h1.symm.trans (huniv.trans h2))
    · intro f hdisj hfm ih
      have hind (p : S × PointConfig S) : (⋃ n, f n).indicator (1 : S × PointConfig S → ℝ≥0∞) p =
          ∑' n, (f n).indicator 1 p := by
        by_cases hp : p ∈ ⋃ n, f n
        · obtain ⟨n, hn⟩ := mem_iUnion.mp hp
          rw [indicator_of_mem hp, tsum_eq_single n fun m hm ↦ indicator_of_notMem
            (fun h ↦ (hdisj hm).le_bot ⟨h, hn⟩) _, indicator_of_mem hn]
        · rw [indicator_of_notMem hp, tsum_eq_zero_iff.mpr fun n ↦ indicator_of_notMem
            (fun h ↦ hp (mem_iUnion.mpr ⟨n, h⟩)) _]
      have hlhs : Φ₁ ((⋃ n, f n).indicator 1) = ∑' n, Φ₁ ((f n).indicator 1) := by
        dsimp only [Φ₁]; simp_rw [hind]
        have hsw (ω : PointConfig S) : (∑' x : ↑(ω.pts ∩ Λ), ∑' n, (f n).indicator
            (1 : S × PointConfig S → ℝ≥0∞) (x.val, ω.erasePt x.val)) =
            ∑' n, ∑' x : ↑(ω.pts ∩ Λ), (f n).indicator 1 (x.val, ω.erasePt x.val) := tsum_comm
        simp_rw [hsw]; exact lintegral_tsum fun n ↦
          (measurable_tsum_window_erasePt hΛb hΛm (measurable_one.indicator (hfm n))).aemeasurable
      have hrhs : Φ₂ ((⋃ n, f n).indicator 1) = ∑' n, Φ₂ ((f n).indicator 1) := by
        dsimp only [Φ₂]; simp_rw [hind, ← ENNReal.tsum_mul_right]
        have hinner (x : S) : ∫⁻ ω, (∑' n : ℕ, (f n).indicator (1 : S × PointConfig S → ℝ≥0∞)
              (x, ω) * insertionBoltzmannFactor φ β x ω) ∂P =
            ∑' n : ℕ, ∫⁻ ω, (f n).indicator 1 (x, ω) * insertionBoltzmannFactor φ β x ω ∂P :=
          lintegral_tsum fun n ↦
            (measurable_mul_bf_snd hφ_meas β (measurable_one.indicator (hfm n)) x).aemeasurable
        simp_rw [hinner]
        rw [lintegral_tsum fun n ↦
          (measurable_lintegral_mul_bf hφ_meas β (measurable_one.indicator (hfm n))).aemeasurable,
          ENNReal.tsum_mul_left]
      rw [hlhs, hrhs]; exact tsum_congr ih
  change Φ₁ F = Φ₂ F
  refine Measurable.ennreal_induction (motive := fun G ↦ Φ₁ G = Φ₂ G) ?_ ?_ ?_ hF
  · intro c U hU
    rw [show U.indicator (fun _ ↦ c) = fun p ↦ c * U.indicator 1 p from
      funext fun p ↦ by by_cases hp : p ∈ U <;> simp [hp]]
    dsimp only [Φ₁, Φ₂]; simp_rw [ENNReal.tsum_mul_left, mul_assoc,
      lintegral_const_mul c (measurable_mul_bf_snd hφ_meas β (measurable_one.indicator hU) _)]
    rw [lintegral_const_mul c
        (measurable_tsum_window_erasePt hΛb hΛm (measurable_one.indicator hU)),
      lintegral_const_mul c
        (measurable_lintegral_mul_bf hφ_meas β (measurable_one.indicator hU)),
      mul_left_comm]
    exact congrArg (c * ·) (hset U hU)
  · intro f g _ hf _ ihf ihg; rw [hΦ₁_add hf, hΦ₂_add hf, ihf, ihg]
  · intro f hf hmono ih
    have hlhs : Φ₁ (fun p ↦ ⨆ n, f n p) = ⨆ n, Φ₁ (f n) := by
      dsimp only [Φ₁]
      have hts (ω : PointConfig S) : (∑' x : ↑(ω.pts ∩ Λ), ⨆ n, f n (x.val, ω.erasePt x.val)) =
          ⨆ n, ∑' x : ↑(ω.pts ∩ Λ), f n (x.val, ω.erasePt x.val) :=
        tsum_iSup_of_monotone fun x _ _ hn ↦ hmono hn (x.val, ω.erasePt x.val)
      simp_rw [hts]; exact lintegral_iSup (fun n ↦ measurable_tsum_window_erasePt hΛb hΛm (hf n))
        (fun _ _ hn _ ↦ tsum_le_tsum fun _ ↦ hmono hn _)
    have hrhs : Φ₂ (fun p ↦ ⨆ n, f n p) = ⨆ n, Φ₂ (f n) := by
      dsimp only [Φ₂]
      simp_rw [ENNReal.iSup_mul, lintegral_iSup (fun n ↦ measurable_mul_bf_snd hφ_meas β (hf n) _)
        (fun _ _ hn _ ↦ mul_le_mul' (hmono hn _) le_rfl)]
      rw [lintegral_iSup (fun n ↦ measurable_lintegral_mul_bf hφ_meas β (hf n))
        (fun _ _ hn _ ↦ lintegral_mono fun _ ↦ mul_le_mul' (hmono hn _) le_rfl), ENNReal.mul_iSup]
    rw [hlhs, hrhs]; exact iSup_congr ih

end FixedLimit

private lemma ae_pts_inter_eq_empty_of_measure_zero (x₀ : S) {P : Measure (PointConfig S)}
    (hP_dom : ∀ k : ℕ, P.map (PointConfig.window (shellBall x₀ k)) ≤
      ENNReal.ofReal (Real.exp ((z : ℝ) * (ν (shellBall x₀ k)).toReal)) •
        windowPoissonConfigMeasure z ν (shellBall x₀ k))
    {E : Set S} (hEm : MeasurableSet E) (hE0 : ν E = 0) : ∀ᵐ ω ∂P, ω.pts ∩ E = ∅ := by
  have hall (k : ℕ) : ∀ᵐ ω ∂P, ω.pts ∩ (E ∩ shellBall x₀ k) = ∅ := by
    have hBk := measurableSet_shellBall x₀ k; have hEBk := hEm.inter hBk
    let S_k : Set (PointConfig S) := {ω | ω.pts ∩ (E ∩ shellBall x₀ k) ≠ ∅}
    have hSk_m : MeasurableSet S_k := (measurableSet_pts_inter_eq_empty hEBk).compl
    have hP_le : P S_k ≤ ENNReal.ofReal (Real.exp ((z : ℝ) * (ν (shellBall x₀ k)).toReal)) *
        windowPoissonConfigMeasure z ν (shellBall x₀ k) S_k := by
      have hmap := hP_dom k S_k
      rw [Measure.map_apply (measurable_window_of_measurableSet hBk) hSk_m,
        show PointConfig.window (shellBall x₀ k) ⁻¹' S_k = S_k by
          ext ω; simp only [mem_preimage, S_k, mem_ofPred_eq, PointConfig.pts_window, ne_eq]
          rw [show ω.pts ∩ shellBall x₀ k ∩ (E ∩ shellBall x₀ k) = ω.pts ∩ (E ∩ shellBall x₀ k) by
            ext x; simp only [mem_inter_iff]; tauto]] at hmap
      simpa using hmap
    have hπ_zero : windowPoissonConfigMeasure z ν (shellBall x₀ k) S_k = 0 := by
      have : NullSingletonClass (ν.restrict (shellBall x₀ k)) :=
        ⟨fun x ↦ le_antisymm
          ((Measure.restrict_apply_le _ _).trans (measure_singleton x).le) bot_le⟩
      rw [windowPoissonConfigMeasure_eq_poissonConfigMeasure_restrict z ν hBk]
      refine (prob_compl_eq_one_iff hSk_m).mp ?_
      rw [show S_kᶜ = {ω : PointConfig S | ω.pts ∩ (E ∩ shellBall x₀ k) = ∅} by
          ext ω; simp only [mem_compl_iff, S_k, mem_ofPred_eq, not_not],
        poissonConfigMeasure_inter_eq_empty z (ν.restrict (shellBall x₀ k)) hEBk,
        show (ν.restrict (shellBall x₀ k)) (E ∩ shellBall x₀ k) = 0 from le_antisymm
          (((Measure.restrict_apply_le _ _).trans (measure_mono inter_subset_left)).trans hE0.le)
          bot_le]
      simp
    rw [ae_iff]; exact le_antisymm (hP_le.trans (by rw [hπ_zero, mul_zero])) bot_le
  filter_upwards [ae_all_iff.mpr hall] with ω hω
  ext x; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
  intro hxω hxE; obtain ⟨k, hk⟩ := exists_subset_shellBall x₀ (isBounded_singleton (x := x))
  have hx_mem : x ∈ ω.pts ∩ (E ∩ shellBall x₀ k) := ⟨hxω, hxE, hk (mem_singleton x)⟩
  rwa [hω k] at hx_mem

/-- **Ruelle–Georgii existence of a Georgii–Nguyen–Zessin (GNZ) measure**: on a proper metric Borel
space `S` with locally finite atomless reference measure `ν`, symmetric jointly measurable pair
potential `φ : S → S → ℝ≥0∞`, activity `z : ℝ≥0`, and inverse temperature `β : ℝ≥0`, if the Mayer
function is integrable for `ν`-almost every `x`, then there exists a probability measure `P` on
`PointConfig S` satisfying `SatisfiesGNZ ν φ z β P`. -/
public theorem exists_satisfiesGNZ_of_ae_lintegral_lt_top (hφ : IsSymmetricPairPotential φ)
    (hφ_meas : Measurable (Function.uncurry φ)) (z β : ℝ≥0)
    (hmayer : ∀ᵐ x ∂ν, ∫⁻ y, mayerFun φ β x y ∂ν < ⊤) :
    ∃ P : Measure (PointConfig S), SatisfiesGNZ ν φ z β P := by
  by_cases hne : Nonempty S
  · obtain ⟨x₀⟩ := hne
    let μ (n : ℕ) := gibbsSpecMeasure ν φ z β (shellBall x₀ n) PointConfig.empty
    have : ∀ n, IsProbabilityMeasure (μ n) := fun n ↦ isProb_freeGibbs hφ_meas x₀ n
    let C (k : ℕ) : ℝ≥0 := ⟨Real.exp ((z : ℝ) * (ν (shellBall x₀ k)).toReal), (Real.exp_pos _).le⟩
    have hC_coe (k : ℕ) :
        (C k : ℝ≥0∞) = ENNReal.ofReal (Real.exp ((z : ℝ) * (ν (shellBall x₀ k)).toReal)) :=
      ENNReal.ofReal_coe_nnreal.symm
    obtain ⟨sub, P, hsub, hP_prob, hP_dom', hlocal_int, _⟩ :=
      exists_subseq_tendsto_setwise_of_eventually_le_windowPoisson x₀ z ν C μ fun k ↦
        eventually_atTop.mpr ⟨k, fun n hn ↦ by
          rw [hC_coe]; exact gibbsSpecMeasure_map_window_le_of_le hφ hφ_meas x₀ hn⟩
    have hP_dom (k : ℕ) : P.map (PointConfig.window (shellBall x₀ k)) ≤
        ENNReal.ofReal (Real.exp ((z : ℝ) * (ν (shellBall x₀ k)).toReal)) •
          windowPoissonConfigMeasure z ν (shellBall x₀ k) := by simpa only [hC_coe] using hP_dom' k
    refine ⟨P, satisfiesGNZ_iff.mpr ⟨hP_prob, fun F hF ↦ ?_⟩⟩
    let I (x : S) : ℝ≥0∞ := ∫⁻ y, mayerFun φ β x y ∂ν
    let G (n : ℕ) : Set S := shellBall x₀ n ∩ {x : S | I x ≤ (n : ℝ≥0∞)}
    have hGm (n : ℕ) : MeasurableSet (G n) := (measurableSet_shellBall x₀ n).inter
      (measurableSet_le ((measurable_mayerFun hφ_meas β).lintegral_prod_right' (ν := ν))
        measurable_const)
    let D := disjointed G; have hDm (n : ℕ) := MeasurableSet.disjointed hGm n
    have hD_sub (n : ℕ) : D n ⊆ shellBall x₀ n := (disjointed_subset G n).trans inter_subset_left
    have hstep (n : ℕ) := gnz_window_of_limit hφ hφ_meas x₀ sub hlocal_int hsub hP_dom (hDm n)
      (hD_sub n) (calc ∫⁻ x in D n, I x ∂ν ≤ ∫⁻ x in G n, I x ∂ν :=
          lintegral_mono_set (disjointed_subset G n)
        _ ≤ ∫⁻ _ in G n, (n : ℝ≥0∞) ∂ν := setLIntegral_mono' (hGm n) fun _ hx ↦ hx.2
        _ = (n : ℝ≥0∞) * ν (G n) := by simp
        _ ≤ (n : ℝ≥0∞) * ν (shellBall x₀ n) := by gcongr; exact inter_subset_left
        _ < ⊤ := ENNReal.mul_lt_top (ENNReal.natCast_lt_top n)
            (measure_ne_top_of_isBounded (ν := ν) (isBounded_shellBall x₀ n)).lt_top) hF
    let G_inf : Set S := ⋃ n : ℕ, G n
    have hcompl0 : ν G_infᶜ = 0 := by
      rw [show G_inf = {x : S | I x < ⊤} by
        ext x; simp only [G_inf, mem_iUnion, G, mem_inter_iff, mem_ofPred_eq]
        refine ⟨fun ⟨n, _, hle⟩ ↦ hle.trans_lt (ENNReal.natCast_lt_top n), fun hx ↦ ?_⟩
        obtain ⟨n₁, hn₁⟩ := exists_subset_shellBall x₀ (isBounded_singleton (x := x))
        obtain ⟨n₂, hn₂⟩ := ENNReal.exists_nat_gt hx.ne
        exact ⟨max n₁ n₂, shellBall_mono x₀ (le_max_left n₁ n₂) (hn₁ (mem_singleton x)),
          hn₂.le.trans (Nat.cast_le.mpr (le_max_right n₁ n₂))⟩]
      exact ae_iff.mp hmayer
    have hae_pts : ∀ᵐ ω ∂P, ω.pts ∩ G_inf = ω.pts := by
      filter_upwards [ae_pts_inter_eq_empty_of_measure_zero x₀ hP_dom
        (MeasurableSet.iUnion hGm).compl hcompl0] with ω hω
      ext x; simp only [mem_inter_iff, and_iff_left_iff_imp]
      intro hxω; by_contra hnot; have : x ∈ ω.pts ∩ G_infᶜ := ⟨hxω, hnot⟩; rwa [hω] at this
    have hlhs : ∫⁻ ω, (∑' x : ω.pts, F (x.val, ω.erasePt x.val)) ∂P =
        ∑' n : ℕ, ∫⁻ ω, (∑' x : ↑(ω.pts ∩ D n), F (x.val, ω.erasePt x.val)) ∂P := by
      rw [← lintegral_tsum fun n ↦
        (measurable_tsum_window_erasePt ((isBounded_shellBall x₀ n).subset (hD_sub n))
          (hDm n) hF).aemeasurable]
      refine lintegral_congr_ae (hae_pts.mono fun ω hω ↦ ?_)
      dsimp only; rw [tsum_subtype ω.pts (fun x ↦ F (x, ω.erasePt x))]
      simp_rw [tsum_subtype (ω.pts ∩ D _) (fun x ↦ F (x, ω.erasePt x))]
      rw [tsum_comm]; refine tsum_congr fun x ↦ ?_
      by_cases hx : x ∈ ω.pts
      · have hxG : x ∈ ⋃ n : ℕ, D n := by rw [iUnion_disjointed]; exact (hω.symm ▸ hx).2
        obtain ⟨n, hxn⟩ := mem_iUnion.mp hxG
        rw [indicator_of_mem hx, tsum_eq_single n fun m hm ↦ indicator_of_notMem
          (fun h : x ∈ ω.pts ∩ D m ↦ (disjoint_disjointed G hm).le_bot ⟨h.2, hxn⟩) _,
          indicator_of_mem (⟨hx, hxn⟩ : x ∈ ω.pts ∩ D n)]
      · rw [indicator_of_notMem hx, tsum_eq_zero_iff.mpr fun n ↦ indicator_of_notMem
          (fun h : x ∈ ω.pts ∩ D n ↦ hx h.1) _]
    rw [hlhs, tsum_congr hstep, ENNReal.tsum_mul_left,
      ← lintegral_iUnion hDm (disjoint_disjointed G), iUnion_disjointed,
      Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hcompl0)]
  · have : IsEmpty S := not_nonempty_iff.mp hne
    refine ⟨Measure.dirac PointConfig.empty, satisfiesGNZ_iff.mpr ⟨inferInstance, fun F _ ↦ ?_⟩⟩
    simp_rw [tsum_empty]; rw [lintegral_zero, lintegral_of_isEmpty, mul_zero]

/-- **Ruelle–Georgii existence of a continuum Gibbs (DLR) measure** under `ν`-a.e. Mayer
integrability. -/
public theorem exists_isContinuumGibbsMeasure_of_ae_lintegral_lt_top
    (hφ : IsSymmetricPairPotential φ) (hφ_meas : Measurable (Function.uncurry φ)) (z β : ℝ≥0)
    (hmayer : ∀ᵐ x ∂ν, ∫⁻ y, mayerFun φ β x y ∂ν < ⊤) :
    ∃ P : Measure (PointConfig S), IsContinuumGibbsMeasure ν φ z β P := by
  obtain ⟨P, hP⟩ := exists_satisfiesGNZ_of_ae_lintegral_lt_top hφ hφ_meas z β hmayer
  exact ⟨P, hP.isContinuumGibbsMeasure hφ hφ_meas⟩

/-- **Ruelle–Georgii existence of a continuum Gibbs measure** under pointwise Mayer
integrability `∀ x, ∫⁻ y, mayerFun φ β x y ∂ν < ⊤`. -/
public theorem exists_isContinuumGibbsMeasure_of_forall_lintegral_lt_top
    (hφ : IsSymmetricPairPotential φ) (hφ_meas : Measurable (Function.uncurry φ)) (z β : ℝ≥0)
    (hmayer : ∀ x, ∫⁻ y, mayerFun φ β x y ∂ν < ⊤) :
    ∃ P : Measure (PointConfig S), IsContinuumGibbsMeasure ν φ z β P :=
  exists_isContinuumGibbsMeasure_of_ae_lintegral_lt_top hφ hφ_meas z β
    (Eventually.of_forall hmayer)

/-- **Ruelle–Georgii existence of a continuum Gibbs measure** under local Mayer integrability:
for every bounded measurable `Λ`, `∫⁻ x in Λ, ∫⁻ y, mayerFun φ β x y ∂ν ∂ν < ⊤`. -/
public theorem exists_isContinuumGibbsMeasure_of_local_lintegral_lt_top
    (hφ : IsSymmetricPairPotential φ) (hφ_meas : Measurable (Function.uncurry φ)) (z β : ℝ≥0)
    (hlocal : ∀ Λ : Set S, IsBounded Λ → MeasurableSet Λ →
      ∫⁻ x in Λ, ∫⁻ y, mayerFun φ β x y ∂ν ∂ν < ⊤) :
    ∃ P : Measure (PointConfig S), IsContinuumGibbsMeasure ν φ z β P := by
  refine exists_isContinuumGibbsMeasure_of_ae_lintegral_lt_top hφ hφ_meas z β ?_
  by_cases hne : Nonempty S
  · obtain ⟨x₀⟩ := hne
    have hI_m := (measurable_mayerFun hφ_meas β).lintegral_prod_right' (ν := ν)
    rw [ae_iff, show {x : S | ¬ ∫⁻ y, mayerFun φ β x y ∂ν < ⊤} =
        ⋃ k : ℕ, {x : S | ¬ ∫⁻ y, mayerFun φ β x y ∂ν < ⊤} ∩ shellBall x₀ k by
      ext x; simp only [mem_iUnion, mem_inter_iff]
      refine ⟨fun hx ↦ ?_, fun ⟨_, hx, _⟩ ↦ hx⟩
      obtain ⟨k, hk⟩ := exists_subset_shellBall x₀ (isBounded_singleton (x := x))
      exact ⟨k, hx, hk (mem_singleton x)⟩]
    refine measure_iUnion_null fun k ↦ ?_
    have hae := ae_lt_top hI_m
      (hlocal (shellBall x₀ k) (isBounded_shellBall x₀ k) (measurableSet_shellBall x₀ k)).ne
    rwa [ae_iff, Measure.restrict_apply' (measurableSet_shellBall x₀ k)] at hae
  · have : IsEmpty S := not_nonempty_iff.mp hne
    exact Eventually.of_forall fun x ↦ IsEmpty.elim ‹_› x

/-- **Existence of a continuum Gibbs measure for finite-range potentials**: every symmetric jointly
measurable finite-range pair potential on a proper metric Borel space admits a continuum Gibbs
measure for every locally finite atomless `ν` and `z, β : ℝ≥0`. -/
public theorem exists_isContinuumGibbsMeasure_of_isFiniteRangePotential
    (hφ : IsSymmetricPairPotential φ) (hφ_meas : Measurable (Function.uncurry φ)) {r : ℝ}
    (hr : IsFiniteRangePotential φ r) (z β : ℝ≥0) :
    ∃ P : Measure (PointConfig S), IsContinuumGibbsMeasure ν φ z β P := by
  refine exists_isContinuumGibbsMeasure_of_forall_lintegral_lt_top hφ hφ_meas z β fun x ↦ ?_
  let B : Set S := Metric.closedBall x (max r 0)
  calc ∫⁻ y, mayerFun φ β x y ∂ν ≤ ∫⁻ y, B.indicator (1 : S → ℝ≥0∞) y ∂ν :=
      lintegral_mono fun y ↦ by
        by_cases hy : y ∈ B
        · rw [indicator_of_mem hy, Pi.one_apply]; exact mayerFun_le_one φ β x y
        · rw [indicator_of_notMem hy]; rw [Metric.mem_closedBall, not_le, dist_comm] at hy
          rw [mayerFun_of_eq_zero
            (isFiniteRangePotential_iff.mp hr x y ((le_max_left r 0).trans_lt hy)) β]
    _ = ν B := lintegral_indicator_one measurableSet_closedBall
    _ < ⊤ := (isCompact_closedBall x (max r 0)).measure_lt_top

end ExistenceProof

/-! ### Translation-invariant existence and sharpness witnesses -/

section TranslationAndSharpness

/-- **Existence of a continuum Gibbs measure for translation-invariant potentials**: on a proper
normed additive commutative group `E` with locally finite atomless translation-invariant measure
`ν`, any even measurable `ψ : E → ℝ≥0∞` with `∫⁻ u, (1 - exp(-β ψ(u))) ∂ν < ⊤` admits a continuum
Gibbs measure for `φ(x, y) = ψ(x - y)`. -/
public theorem exists_isContinuumGibbsMeasure_of_translationInvariant {E : Type*}
    [NormedAddCommGroup E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E] {ν : Measure E}
    [IsLocallyFiniteMeasure ν] [NullSingletonClass ν] [ν.IsAddRightInvariant] {ψ : E → ℝ≥0∞}
    (hψ_even : ∀ u, ψ (-u) = ψ u) (hψ_meas : Measurable ψ) (z β : ℝ≥0)
    (hψ_int : ∫⁻ u, (1 - expNegENNReal ((β : ℝ≥0∞) * ψ u)) ∂ν < ⊤) :
    ∃ P : Measure (PointConfig E), IsContinuumGibbsMeasure ν (fun x y ↦ ψ (x - y)) z β P := by
  have hsymm : IsSymmetricPairPotential (fun x y ↦ ψ (x - y)) :=
    isSymmetricPairPotential_iff.mpr fun x y ↦ by rw [← hψ_even (x - y), neg_sub]
  refine exists_isContinuumGibbsMeasure_of_forall_lintegral_lt_top hsymm
    (hψ_meas.comp measurable_sub) z β fun x ↦ ?_
  have heq : (fun y ↦ mayerFun (fun a b ↦ ψ (a - b)) β x y) =
      fun y ↦ 1 - expNegENNReal ((β : ℝ≥0∞) * ψ (y - x)) := funext fun y ↦ by
    rw [mayerFun_def, ← hψ_even (x - y), neg_sub]
  rwa [heq, lintegral_sub_right_eq_self (fun u ↦ 1 - expNegENNReal ((β : ℝ≥0∞) * ψ u)) x]

variable {S : Type*} [MetricSpace S] [ProperSpace S] [MeasurableSpace S] [BorelSpace S]

/-- **Sharpness of Mayer integrability (GNZ non-existence)**: for the constant-`⊤` pair potential
on an infinite-mass space (`ν univ = ⊤`) with positive activity `z ≠ 0` and positive inverse
temperature `β ≠ 0`, no probability measure on `PointConfig S` satisfies the GNZ equation. -/
public theorem not_satisfiesGNZ_const_top {ν : Measure S} (hν : ν univ = ⊤) {z β : ℝ≥0}
    (hz : z ≠ 0) (hβ : β ≠ 0) (P : Measure (PointConfig S)) :
    ¬ SatisfiesGNZ ν (fun _ _ ↦ ⊤) z β P := by
  intro hP; have : IsProbabilityMeasure P := hP.isProbabilityMeasure
  have hauth := hP.ae_isAuthorizedPairConfig hβ MeasurableSet.univ (fun _ _ _ ↦ rfl)
  have hbf (x : S) (ω : PointConfig S) : insertionBoltzmannFactor (fun _ _ ↦ ⊤) β x ω =
      ({PointConfig.empty} : Set (PointConfig S)).indicator 1 ω := by
    by_cases hω : ω = PointConfig.empty
    · rw [hω, insertionBoltzmannFactor_empty, indicator_of_mem (mem_singleton _), Pi.one_apply]
    · rw [indicator_of_notMem (mem_singleton_iff.not.mpr hω)]
      obtain ⟨y, hy⟩ : ω.pts.Nonempty := Set.ne_empty_iff_nonempty.mp fun hemp ↦
        hω (PointConfig.ext (hemp.trans PointConfig.pts_empty.symm))
      have htop : insertionPairEnergy (fun _ _ ↦ ⊤) x ω = ⊤ := top_unique <| by
        rw [insertionPairEnergy_def]; exact le_tsum (fun _ : ω.pts ↦ (⊤ : ℝ≥0∞)) ⟨y, hy⟩
      rw [insertionBoltzmannFactor_def, htop, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hβ),
        expNegENNReal_top]
  have hgnz := hP.lintegral_tsum_eq (F := fun _ ↦ (1 : ℝ≥0∞)) measurable_const
  simp_rw [one_mul, hbf, lintegral_indicator_one (measurableSet_singleton PointConfig.empty),
    lintegral_const] at hgnz
  have hlhs_le : ∫⁻ ω, (∑' _ : ω.pts, (1 : ℝ≥0∞)) ∂P ≤ 1 :=
    (lintegral_mono_ae <| hauth.mono fun ω hω ↦ by
      by_cases hne : ω.pts.Nonempty
      · obtain ⟨x, hx⟩ := hne
        rw [tsum_eq_single ⟨x, hx⟩ fun y hy ↦ False.elim (hy (Subtype.ext <| by
          by_contra hneq
          exact isAuthorizedPairConfig_iff.mp hω y.val y.property x hx hneq (mem_univ _)))]
      · rw [not_nonempty_iff_eq_empty.mp hne]
        have : IsEmpty (∅ : Set S) := inferInstance
        rw [tsum_empty]; exact bot_le).trans_eq (by simp)
  have hempty_zero : P {PointConfig.empty} = 0 := by
    by_contra hne0
    rw [hν, ENNReal.mul_top hne0, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hz)] at hgnz
    exact ENNReal.top_ne_one (le_antisymm (hgnz.symm.trans_le hlhs_le) le_top)
  rw [hempty_zero, zero_mul, mul_zero] at hgnz
  have hlhs_ge : (1 : ℝ≥0∞) ≤ ∫⁻ ω, (∑' _ : ω.pts, (1 : ℝ≥0∞)) ∂P := by
    have hae_ne : ∀ᵐ ω ∂P, ω ≠ PointConfig.empty := by rw [ae_iff]; simpa using hempty_zero
    calc (1 : ℝ≥0∞) = ∫⁻ _, (1 : ℝ≥0∞) ∂P := by simp
      _ ≤ ∫⁻ ω, (∑' _ : ω.pts, (1 : ℝ≥0∞)) ∂P := lintegral_mono_ae <| hae_ne.mono fun ω hω ↦ by
          obtain ⟨y, hy⟩ : ω.pts.Nonempty := Set.ne_empty_iff_nonempty.mp fun hemp ↦
            hω (PointConfig.ext (hemp.trans PointConfig.pts_empty.symm))
          exact le_tsum (fun _ : ω.pts ↦ (1 : ℝ≥0∞)) ⟨y, hy⟩
  rw [hgnz] at hlhs_ge; exact one_ne_zero (le_antisymm hlhs_ge bot_le)

/-- **Sharpness of Mayer integrability (DLR non-existence)**: for the constant-`⊤` pair potential
on an infinite-mass proper metric Borel space (`ν univ = ⊤`) with locally finite atomless `ν` and
`z ≠ 0`, `β ≠ 0`, no continuum Gibbs measure exists. -/
public theorem not_isContinuumGibbsMeasure_const_top {ν : Measure S} [IsLocallyFiniteMeasure ν]
    [NullSingletonClass ν] (hν : ν univ = ⊤) {z β : ℝ≥0} (hz : z ≠ 0) (hβ : β ≠ 0)
    (P : Measure (PointConfig S)) :
    ¬ IsContinuumGibbsMeasure ν (fun _ _ ↦ ⊤) z β P := fun hP ↦
  not_satisfiesGNZ_const_top hν hz hβ P
    (hP.satisfiesGNZ ν (isSymmetricPairPotential_const ⊤) measurable_const)

/-- Concrete positive witness on `ℝ` with Lebesgue measure: the unit hard-core pair potential
`φ(x, y) = ⊤` for `dist x y < 1` and `0` otherwise admits a continuum Gibbs measure at `z = 1`,
`β = 1`. -/
public theorem exists_isContinuumGibbsMeasure_hardCore_real :
    ∃ P : Measure (PointConfig ℝ),
      IsContinuumGibbsMeasure (volume : Measure ℝ)
        (fun x y ↦ if dist x y < 1 then (⊤ : ℝ≥0∞) else 0) 1 1 P :=
  exists_isContinuumGibbsMeasure_of_isFiniteRangePotential (ν := (volume : Measure ℝ))
    (isSymmetricPairPotential_iff.mpr fun _ _ ↦ by simp [dist_comm])
    (Measurable.ite (measurableSet_lt continuous_dist.measurable measurable_const)
      measurable_const measurable_const)
    (isFiniteRangePotential_iff.mpr fun _ _ hxy ↦
      ite_eq_right_iff.mpr fun h ↦ False.elim (lt_asymm hxy h)) 1 1

/-- Concrete sharpness witness on `ℝ` with Lebesgue measure: the constant-`⊤` pair potential admits
no continuum Gibbs measure at `z = 1`, `β = 1`. -/
public theorem not_isContinuumGibbsMeasure_const_top_real (P : Measure (PointConfig ℝ)) :
    ¬ IsContinuumGibbsMeasure (volume : Measure ℝ) (fun _ _ ↦ ⊤) 1 1 P :=
  not_isContinuumGibbsMeasure_const_top (by simp) one_ne_zero one_ne_zero P

end TranslationAndSharpness

end ProbabilityTheory
