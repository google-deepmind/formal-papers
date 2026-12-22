module

public import PaperLib.Probability.SetValuedMartingale.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable

import PaperLib.MeasureTheory.Constructions.MeasurableProjection
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Hiai–Umegaki Decomposability–Selection Theorem and Castaing $L^p$ Representations

This module proves Hiai and Umegaki's decomposability characterization of nonempty norm-closed
subsets of $L^p(\Omega, \mathcal{A}, P; E)$ ($1 \le p < \infty$), Castaing's $L^p$ representation
theorem (giving everywhere $\mathcal{A}$-strongly measurable $L^p$-selections dense in each fiber
and generating $S_F^p(\mathcal{A})$ by $\mathcal{A}$-decomposable closure), the convex-valued
refinement producing $F(\omega) \in \mathcal{K}_{\mathrm{c}}(E)$ for convex decomposable closed
sets, and almost-everywhere uniqueness of random closed sets determined by their $L^p$-selections.

## Main declarations

- `MeasureTheory.exists_isRandomSet_lpSelections_self_eq_iff`: Hiai–Umegaki theorem over the
  ambient $\sigma$-algebra $m_\Omega$.
- `MeasureTheory.exists_isRandomSet_lpSelections_eq_iff`: Hiai–Umegaki theorem over an arbitrary
  sub-$\sigma$-algebra $\mathcal{A} \le m_\Omega$.
- `MeasureTheory.exists_lp_castaing_seq`: Castaing's $L^p$ representation theorem for random closed
  sets with nonempty $S_F^p(\mathcal{A})$.
- `MeasureTheory.exists_isRandomSet_convex_lpSelections_eq`: convex-valued Hiai–Umegaki selection
  theorem producing $F(\omega) \in \mathcal{K}_{\mathrm{c}}(E)$ everywhere.
- `MeasureTheory.lpSelections_eq_iff_ae_eq`: almost-everywhere uniqueness of random closed sets
  with equal nonempty $L^p$-selection sets.

## References

* Luc Tri Tuyen, Vu Thai Luan, *A representation theorem for set-valued submartingales*,
  arXiv:2312.04006 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace MeasureTheory

section HiaiUmegakiAndCastaing

variable {Ω E : Type*} [NormedAddCommGroup E]

/-- Finite-step measurable gluing of `φ : ℕ → Lp E p P` along events `B : ℕ → Set Ω` with
fallback `φ₀ : Lp E p P`. -/
private noncomputable def glueFirstHitLp [MeasurableSpace Ω] (P : Measure Ω) (p : ℝ≥0∞)
    (B : ℕ → Set Ω) (φ : ℕ → Lp E p P) (φ₀ : Lp E p P) : ℕ → Lp E p P
  | 0 => piecewiseLp P p (B 0) (φ 0) φ₀
  | n + 1 => piecewiseLp P p (⋃ j ≤ n, B j) (glueFirstHitLp P p B φ φ₀ n)
      (piecewiseLp P p (B (n + 1)) (φ (n + 1)) φ₀)

private lemma glueFirstHitLp_mem {𝒜 : MeasurableSpace Ω} [MeasurableSpace Ω] {P : Measure Ω}
    {p : ℝ≥0∞} {M : Set (Lp E p P)} (hM : IsDecomposable 𝒜 M) {B : ℕ → Set Ω}
    (hB : ∀ n, MeasurableSet[𝒜] (B n)) {φ : ℕ → Lp E p P} (hφ : ∀ n, φ n ∈ M)
    {φ₀ : Lp E p P} (hφ₀ : φ₀ ∈ M) (N : ℕ) :
    glueFirstHitLp P p B φ φ₀ N ∈ M := by
  induction N with
  | zero => exact hM (hφ 0) hφ₀ (hB 0)
  | succ n ih =>
    exact hM ih (hM (hφ (n + 1)) hφ₀ (hB (n + 1)))
      (MeasurableSet.biUnion (Set.to_countable _) fun j _ ↦ hB j)

private lemma glueFirstHitLp_ae_spec {𝒜 mΩ : MeasurableSpace Ω} (h𝒜 : 𝒜 ≤ mΩ)
    {P : Measure Ω} {p : ℝ≥0∞} {B : ℕ → Set Ω} (hB : ∀ n, MeasurableSet[𝒜] (B n))
    (φ : ℕ → Lp E p P) (φ₀ : Lp E p P) (N : ℕ) :
    ∀ᵐ ω ∂P,
      ((∃ k ≤ N, ω ∈ B k) → ∃ k ≤ N, ω ∈ B k ∧ glueFirstHitLp P p B φ φ₀ N ω = φ k ω) ∧
      ((¬ ∃ k ≤ N, ω ∈ B k) → glueFirstHitLp P p B φ φ₀ N ω = φ₀ ω) := by
  induction N with
  | zero =>
    filter_upwards [piecewiseLp_ae_eq (h𝒜 _ (hB 0)).nullMeasurableSet (φ 0) φ₀] with ω ⟨h1, h2⟩
    refine ⟨fun ⟨k, hk, hωk⟩ ↦ ?_, fun hnot ↦ h2 fun hω0 ↦ hnot ⟨0, le_rfl, hω0⟩⟩
    obtain rfl : k = 0 := Nat.le_zero.mp hk
    exact ⟨0, le_rfl, hωk, h1 hωk⟩
  | succ n ih =>
    have hU_meas : MeasurableSet[𝒜] (⋃ j ≤ n, B j) :=
      MeasurableSet.biUnion (Set.to_countable _) fun j _ ↦ hB j
    let u_n := glueFirstHitLp P p B φ φ₀ n
    let v_n := piecewiseLp P p (B (n + 1)) (φ (n + 1)) φ₀
    filter_upwards [ih, piecewiseLp_ae_eq (h𝒜 _ hU_meas).nullMeasurableSet u_n v_n,
      piecewiseLp_ae_eq (h𝒜 _ (hB (n + 1))).nullMeasurableSet (φ (n + 1)) φ₀] with
      ω ⟨hih1, _⟩ ⟨hu1, hu2⟩ ⟨hv1, hv2⟩
    change ((∃ k ≤ n + 1, ω ∈ B k) →
        ∃ k ≤ n + 1, ω ∈ B k ∧ piecewiseLp P p (⋃ j ≤ n, B j) u_n v_n ω = φ k ω) ∧
      ((¬ ∃ k ≤ n + 1, ω ∈ B k) → piecewiseLp P p (⋃ j ≤ n, B j) u_n v_n ω = φ₀ ω)
    refine ⟨fun hex ↦ ?_, fun hnot ↦ ?_⟩
    · by_cases hωU : ω ∈ ⋃ j ≤ n, B j
      · obtain ⟨k, hk, hωk, heq⟩ := hih1 (by simpa only [mem_iUnion, exists_prop] using hωU)
        exact ⟨k, hk.trans (Nat.le_succ n), hωk, (hu1 hωU).trans heq⟩
      · have hex_n : ¬ ∃ j ≤ n, ω ∈ B j := by simpa only [mem_iUnion, exists_prop] using hωU
        rcases hex with ⟨k, hk, hωk⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hk) with hkn | rfl
        · exact absurd ⟨k, Nat.le_of_lt_succ hkn, hωk⟩ hex_n
        · exact ⟨n + 1, le_rfl, hωk, (hu2 hωU).trans (hv1 hωk)⟩
    · have hωU : ω ∉ ⋃ j ≤ n, B j := by
        simp only [mem_iUnion, exists_prop]
        exact fun ⟨j, hj, hωj⟩ ↦ hnot ⟨j, hj.trans (Nat.le_succ n), hωj⟩
      exact (hu2 hωU).trans (hv2 fun h ↦ hnot ⟨n + 1, le_rfl, h⟩)

/-- Finite-partition $L^p$ approximation on a finite measure space for $1 \le p < \infty$. -/
private lemma mem_closure_of_ae_mem_closure_range
    {𝒜 mΩ : MeasurableSpace Ω} (h𝒜 : 𝒜 ≤ mΩ) {P : Measure Ω} [IsFiniteMeasure P]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) {M : Set (Lp E p P)} (hM : IsDecomposable 𝒜 M)
    {φ : ℕ → Lp E p P} (hφM : ∀ n, φ n ∈ M) {ψ : ℕ → Ω → E}
    (hψ_sm : ∀ n, StronglyMeasurable[𝒜] (ψ n)) (hψ_ae : ∀ n, (φ n : Ω → E) =ᵐ[P] ψ n)
    {g : Lp E p P} (hg_meas : AEStronglyMeasurable[𝒜] g P)
    (hg_mem : ∀ᵐ ω ∂P, g ω ∈ closure (Set.range fun n ↦ ψ n ω)) :
    g ∈ closure M := by
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p))
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨g₀, hg₀_sm, hg₀_ae⟩ := hg_meas
  have hε_pow_pos : 0 < (ε / 2) ^ p.toReal := Real.rpow_pos_of_pos (half_pos hε) p.toReal
  let δ : ℝ := (ε / 2) ^ p.toReal / 2
  have hδ_pos : 0 < δ := half_pos hε_pow_pos
  let η : ℝ := (δ / (P.real Set.univ + 1)) ^ (1 / p.toReal)
  have hη_pos : 0 < η := Real.rpow_pos_of_pos (div_pos hδ_pos (by positivity)) _
  have hη_pow : η ^ p.toReal * P.real Set.univ ≤ δ := by
    have hbase_nn : 0 ≤ δ / (P.real Set.univ + 1) := le_of_lt (div_pos hδ_pos (by positivity))
    have hpow : η ^ p.toReal = δ / (P.real Set.univ + 1) := by
      dsimp only [η]
      rw [← Real.rpow_mul hbase_nn, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
    rw [hpow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have hP_nn : 0 ≤ P.real Set.univ := measureReal_nonneg
    nlinarith
  let B : ℕ → Set Ω := fun n ↦ {ω : Ω | ‖g₀ ω - ψ n ω‖ < η}
  have hB_meas : ∀ n, MeasurableSet[𝒜] (B n) := fun n ↦ by
    let _ : MeasurableSpace Ω := 𝒜
    exact measurableSet_lt (hg₀_sm.sub (hψ_sm n)).norm.measurable measurable_const
  let G : ℕ → Set Ω := fun N ↦ ⋃ n ≤ N, B n
  have hG_meas : ∀ N, MeasurableSet (G N) := fun N ↦
    h𝒜 _ (MeasurableSet.biUnion (Set.to_countable _) fun n _ ↦ hB_meas n)
  have hG_full : ∀ᵐ ω ∂P, ω ∈ ⋃ N : ℕ, G N := by
    filter_upwards [hg₀_ae, hg_mem] with ω hgg₀ hcl
    have hcl' : g₀ ω ∈ closure (Set.range fun n ↦ ψ n ω) := hgg₀ ▸ hcl
    obtain ⟨_, ⟨n, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp hcl' η hη_pos
    rw [dist_eq_norm] at hdist
    exact mem_iUnion.mpr ⟨n, mem_iUnion₂.mpr ⟨n, le_rfl, hdist⟩⟩
  let tailFn : ℕ → Ω → ℝ≥0∞ :=
    fun N ω ↦ (G N)ᶜ.indicator (fun x ↦ ‖(g - φ 0) x‖ₑ ^ p.toReal) ω
  have h_bound_fin : ∫⁻ ω, ‖(g - φ 0) ω‖ₑ ^ p.toReal ∂P ≠ ∞ :=
    (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp0 hp_top (Lp.eLpNorm_lt_top (g - φ 0))).ne
  have h_tail_tendsto :
      Tendsto (fun N ↦ ∫⁻ ω, tailFn N ω ∂P) atTop (𝓝 (∫⁻ _ : Ω, (0 : ℝ≥0∞) ∂P)) := by
    refine tendsto_lintegral_of_dominated_convergence'
      (fun ω ↦ ‖(g - φ 0) ω‖ₑ ^ p.toReal) ?_ ?_ h_bound_fin ?_
    · exact fun N ↦ ((Lp.aestronglyMeasurable (g - φ 0)).eNorm.pow_const p.toReal).indicator
        (hG_meas N).compl
    · exact fun N ↦ Eventually.of_forall fun ω ↦ by
        dsimp only [tailFn]; by_cases hω : ω ∈ (G N)ᶜ <;> simp [hω]
    · filter_upwards [hG_full] with ω hω
      obtain ⟨N₀, hN₀⟩ := mem_iUnion.mp hω
      refine tendsto_atTop_of_eventually_const (i₀ := N₀) fun N hN ↦ ?_
      rcases mem_iUnion₂.mp hN₀ with ⟨n, hn, hBn⟩
      have hωG : ω ∈ G N := mem_iUnion₂.mpr ⟨n, hn.trans hN, hBn⟩
      simp [tailFn, hωG]
  simp only [lintegral_const, zero_mul] at h_tail_tendsto
  obtain ⟨N, hN_lt⟩ :=
    (h_tail_tendsto.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hδ_pos))).exists
  let u : Lp E p P := glueFirstHitLp P p B φ (φ 0) N
  refine ⟨u, glueFirstHitLp_mem hM hB_meas hφM (hφM 0) N, ?_⟩
  have h_pt_bound : ∀ᵐ ω ∂P,
      ‖(g - u) ω‖ₑ ^ p.toReal ≤ ENNReal.ofReal (η ^ p.toReal) + tailFn N ω := by
    filter_upwards [Lp.coeFn_sub g u, Lp.coeFn_sub g (φ 0), hg₀_ae, ae_all_iff.mpr hψ_ae,
      glueFirstHitLp_ae_spec h𝒜 hB_meas φ (φ 0) N] with
      ω hgu hgφ0 hgg₀ hφψ ⟨hglue_in, hglue_out⟩
    by_cases hωG : ω ∈ G N
    · obtain ⟨k, _, hωBk, hu_eq⟩ := hglue_in (by simpa only [G, mem_iUnion, exists_prop] using hωG)
      have hnorm_lt : ‖(g - u) ω‖ ≤ η := by
        rw [hgu, Pi.sub_apply, hgg₀, hu_eq, hφψ k]
        exact (hωBk : ‖g₀ ω - ψ k ω‖ < η).le
      have henorm : ‖(g - u) ω‖ₑ ^ p.toReal ≤ ENNReal.ofReal (η ^ p.toReal) := by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) hnorm_lt hp_pos.le)
      exact henorm.trans (le_add_right le_rfl)
    · have hu_eq : u ω = φ 0 ω := hglue_out (by simpa only [G, mem_iUnion, exists_prop] using hωG)
      have heq_norm : ‖(g - u) ω‖ₑ = ‖(g - φ 0) ω‖ₑ := by
        rw [hgu, hgφ0, Pi.sub_apply, Pi.sub_apply, hu_eq]
      rw [heq_norm, show tailFn N ω = ‖(g - φ 0) ω‖ₑ ^ p.toReal by simp [tailFn, hωG]]
      exact le_add_left le_rfl
  have h_lint_le : ∫⁻ ω, ‖(g - u) ω‖ₑ ^ p.toReal ∂P < ENNReal.ofReal ((ε / 2) ^ p.toReal) := by
    calc
      ∫⁻ ω, ‖(g - u) ω‖ₑ ^ p.toReal ∂P
        ≤ ∫⁻ ω, (ENNReal.ofReal (η ^ p.toReal) + tailFn N ω) ∂P := lintegral_mono_ae h_pt_bound
      _ = (∫⁻ _ : Ω, ENNReal.ofReal (η ^ p.toReal) ∂P) + ∫⁻ ω, tailFn N ω ∂P :=
          lintegral_add_left measurable_const _
      _ = ENNReal.ofReal (η ^ p.toReal * P.real Set.univ) + ∫⁻ ω, tailFn N ω ∂P := by
          rw [lintegral_const, ENNReal.ofReal_mul (Real.rpow_nonneg hη_pos.le _),
            measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P Set.univ)]
      _ < ENNReal.ofReal δ + ENNReal.ofReal δ :=
          ENNReal.add_lt_add_of_le_of_lt ENNReal.ofReal_ne_top
            (ENNReal.ofReal_le_ofReal hη_pow) hN_lt
      _ = ENNReal.ofReal ((ε / 2) ^ p.toReal) := by
          rw [← ENNReal.ofReal_add hδ_pos.le hδ_pos.le]; dsimp only [δ]; ring_nf
  have heLp_lt : eLpNorm (g - u) p P < ENNReal.ofReal (ε / 2) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top (Lp.aestronglyMeasurable (g - u))]
    have h1div_pos : 0 < 1 / p.toReal := one_div_pos.mpr hp_pos
    calc
      (∫⁻ ω, ‖(g - u) ω‖ₑ ^ p.toReal ∂P) ^ (1 / p.toReal)
        < ENNReal.ofReal ((ε / 2) ^ p.toReal) ^ (1 / p.toReal) :=
          ENNReal.rpow_lt_rpow h_lint_le h1div_pos
      _ = ENNReal.ofReal (ε / 2) := by
          rw [ENNReal.ofReal_rpow_of_nonneg hε_pow_pos.le h1div_pos.le,
            ← Real.rpow_mul (half_pos hε).le, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  rw [dist_eq_norm, Lp.norm_def]
  have htoReal_le : (eLpNorm (g - u) p P).toReal ≤ ε / 2 := by
    rw [← ENNReal.toReal_ofReal (half_pos hε).le]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top heLp_lt.le
  linarith

/-- Core Hiai–Umegaki construction on $(\Omega, m_\Omega, \mu)$ when $\mathcal{A} = m_\Omega$. -/
private theorem exists_isRandomSet_lpSelections_self_of_isDecomposable [CompleteSpace E]
    [SeparableSpace E] [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) {M : Set (Lp E p μ)} (hne : M.Nonempty)
    (hclosed : IsClosed M) (hdec : IsDecomposable mΩ M) :
    ∃ F : Ω → Set E, IsRandomSet mΩ F ∧ M = lpSelections mΩ μ p F := by
  rcases isEmpty_or_nonempty Ω with _ | ⟨⟨ω₀⟩⟩
  · refine ⟨fun ω ↦ isEmptyElim ω, ⟨fun ω ↦ isEmptyElim ω, fun U _ ↦ ?_⟩, ?_⟩
    · convert MeasurableSet.empty
      exact eq_empty_of_forall_notMem fun ω _ ↦ isEmptyElim ω
    · have huniq : ∀ f g : Lp E p μ, f = g := fun f g ↦ by
        ext1; exact Eventually.of_forall fun ω ↦ isEmptyElim ω
      obtain ⟨f₀, hf₀⟩ := hne
      ext f
      exact ⟨fun _ ↦ ⟨Lp.aestronglyMeasurable f, Eventually.of_forall fun ω ↦ isEmptyElim ω⟩,
        fun _ ↦ huniq f f₀ ▸ hf₀⟩
  · obtain ⟨f_base, hf_base⟩ := hne
    have hM_ne : M.Nonempty := ⟨f_base, hf_base⟩
    have : Nonempty E := ⟨f_base ω₀⟩
    let mE : MeasurableSpace E := borel E
    have hBE : @BorelSpace E _ mE := ⟨rfl⟩
    let _ : MeasurableSpace E := mE
    obtain ⟨x_seq, hx_dense⟩ := exists_dense_seq E
    have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le (Fact.out : 1 ≤ p))
    have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
    let dFn : ℕ → (Ω → E) → Ω → ℝ := fun k u ω ↦ (min 1 (dist (u ω) (x_seq k))) ^ p.toReal
    have hdFn_int : ∀ (k : ℕ) (u : Lp E p μ), Integrable (dFn k u) μ := fun k u ↦ by
      refine Integrable.mono' (integrable_const (1 : ℝ)) ?_ (Eventually.of_forall fun ω ↦ ?_)
      · have hcont : Continuous (fun y : E ↦ (min 1 (dist y (x_seq k))) ^ p.toReal) :=
          ((continuous_const.min (continuous_id.dist continuous_const)).rpow_const
            fun _ ↦ Or.inr hp_pos.le)
        exact hcont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)
      · have h0 : 0 ≤ min 1 (dist (u ω) (x_seq k)) := le_min zero_le_one dist_nonneg
        rw [Real.norm_of_nonneg (Real.rpow_nonneg h0 _)]
        exact (Real.rpow_le_rpow h0 (min_le_left _ _) hp_pos.le).trans_eq (Real.one_rpow _)
    let Φ : ℕ → Lp E p μ → ℝ := fun k u ↦ ∫ ω, dFn k u ω ∂μ
    let α : ℕ → ℝ := fun k ↦ sInf (Φ k '' M)
    have hα_bdd : ∀ k, BddBelow (Φ k '' M) := fun k ↦ ⟨0, by
      rintro _ ⟨u, _, rfl⟩
      exact integral_nonneg fun ω ↦ Real.rpow_nonneg (le_min zero_le_one dist_nonneg) _⟩
    have hex_g : ∀ k m : ℕ, ∃ u ∈ M, Φ k u < α k + ((m : ℝ) + 1)⁻¹ := fun k m ↦ by
      have hlt : α k < α k + ((m : ℝ) + 1)⁻¹ := lt_add_of_pos_right _ (by positivity)
      obtain ⟨_, ⟨u, huM, rfl⟩, hult⟩ := exists_lt_of_csInf_lt (hM_ne.image (Φ k)) hlt
      exact ⟨u, huM, hult⟩
    choose g hgM hg_lt using hex_g
    let mkRep : Lp E p μ → Ω → E := fun u ↦ (Lp.aestronglyMeasurable u).mk u
    have hmk_sm : ∀ u : Lp E p μ, StronglyMeasurable (mkRep u) :=
      fun u ↦ (Lp.aestronglyMeasurable u).stronglyMeasurable_mk
    have hmk_ae : ∀ u : Lp E p μ, (u : Ω → E) =ᵐ[μ] mkRep u :=
      fun u ↦ (Lp.aestronglyMeasurable u).ae_eq_mk
    let hSeq : ℕ → ℕ → Lp E p μ := fun k m ↦
      Nat.rec (g k 0) (fun m hm ↦
        piecewiseLp μ p
          {ω : Ω | dist (mkRep hm ω) (x_seq k) ≤ dist (mkRep (g k (m + 1)) ω) (x_seq k)}
          hm (g k (m + 1))) m
    have hh_mem : ∀ k m, hSeq k m ∈ M := fun k m ↦ by
      induction m with
      | zero => exact hgM k 0
      | succ m ih =>
        exact hdec ih (hgM k (m + 1))
          (measurableSet_le ((hmk_sm _).dist stronglyMeasurable_const).measurable
            ((hmk_sm _).dist stronglyMeasurable_const).measurable)
    have hh_le_g : ∀ k m, dFn k (hSeq k m) ≤ᵐ[μ] dFn k (g k m) := fun k m ↦ by
      cases m with
      | zero => exact EventuallyEq.le EventuallyEq.rfl
      | succ m =>
        let A := {ω : Ω | dist (mkRep (hSeq k m) ω) (x_seq k) ≤
          dist (mkRep (g k (m + 1)) ω) (x_seq k)}
        have hA : MeasurableSet A :=
          measurableSet_le ((hmk_sm _).dist stronglyMeasurable_const).measurable
            ((hmk_sm _).dist stronglyMeasurable_const).measurable
        filter_upwards [piecewiseLp_ae_eq hA.nullMeasurableSet (hSeq k m) (g k (m + 1)),
          hmk_ae (hSeq k m), hmk_ae (g k (m + 1))] with ω ⟨hp1, hp2⟩ hrep1 hrep2
        change dFn k (piecewiseLp μ p A (hSeq k m) (g k (m + 1))) ω ≤ dFn k (g k (m + 1)) ω
        by_cases hω : ω ∈ A
        · have hd_le : dist (hSeq k m ω) (x_seq k) ≤ dist (g k (m + 1) ω) (x_seq k) := by
            rw [hrep1, hrep2]; exact hω
          dsimp only [dFn]; rw [hp1 hω]
          exact Real.rpow_le_rpow (le_min zero_le_one dist_nonneg)
            (min_le_min_left 1 hd_le) hp_pos.le
        · dsimp only [dFn]; rw [hp2 hω]
    have hΦ_h_lt : ∀ k m, Φ k (hSeq k m) < α k + ((m : ℝ) + 1)⁻¹ := fun k m ↦
      (integral_mono_ae (hdFn_int k (hSeq k m)) (hdFn_int k (g k m)) (hh_le_g k m)).trans_lt
        (hg_lt k m)
    let φ : ℕ → Lp E p μ := fun n ↦ hSeq n.unpair.1 n.unpair.2
    have hφM : ∀ n, φ n ∈ M := fun n ↦ hh_mem n.unpair.1 n.unpair.2
    let ψ : ℕ → Ω → E := fun n ↦ mkRep (φ n)
    have hψ_sm : ∀ n, StronglyMeasurable (ψ n) := fun n ↦ hmk_sm (φ n)
    have hψ_ae : ∀ n, (φ n : Ω → E) =ᵐ[μ] ψ n := fun n ↦ hmk_ae (φ n)
    let F : Ω → Set E := fun ω ↦ closure (Set.range fun n ↦ ψ n ω)
    have hF_ne : ∀ ω, (F ω).Nonempty := fun ω ↦ ⟨ψ 0 ω, subset_closure ⟨0, rfl⟩⟩
    have hF_rand : IsRandomSet mΩ F :=
      ⟨fun ω ↦ ⟨hF_ne ω, isClosed_closure⟩,
        (isEffrosMeasurable_iff_exists_castaing_seq hF_ne (fun _ ↦ isClosed_closure)).mpr
          ⟨ψ, fun n ↦ (hψ_sm n).measurable, fun n ω ↦ subset_closure ⟨n, rfl⟩, fun _ ↦ rfl⟩⟩
    refine ⟨F, hF_rand, Subset.antisymm ?_ ?_⟩
    · intro f hfM
      refine ⟨Lp.aestronglyMeasurable f, ?_⟩
      suffices h_mk_mem : ∀ᵐ ω ∂μ, mkRep f ω ∈ F ω by
        filter_upwards [hmk_ae f, h_mk_mem] with ω h1 h2; rwa [h1]
      rw [eventually_iff_exists_mem]
      refine ⟨{ω : Ω | mkRep f ω ∈ F ω}, ?_, fun _ h ↦ h⟩
      rw [mem_ae_iff]
      by_contra hμ_pos
      let badEvent : ℕ × ℚ → Set Ω := fun ⟨k, q⟩ ↦
        if (0 : ℝ) < q ∧ (q : ℝ) < 1 / 3 then
          {ω : Ω | dist (mkRep f ω) (x_seq k) < (q : ℝ)} ∩
            ⋂ n : ℕ, {ω : Ω | 2 * (q : ℝ) < dist (ψ n ω) (x_seq k)}
        else ∅
      have hsub_union : {ω : Ω | mkRep f ω ∈ F ω}ᶜ ⊆ ⋃ p_idx : ℕ × ℚ, badEvent p_idx := by
        intro ω hnotF
        have hd_pos : 0 < Metric.infDist (mkRep f ω) (F ω) :=
          (isClosed_closure.notMem_iff_infDist_pos (hF_ne ω)).mp hnotF
        have hmin_pos : 0 < min 1 (Metric.infDist (mkRep f ω) (F ω)) / 3 := by positivity
        obtain ⟨q, hq0, hq_lt⟩ := exists_rat_btwn hmin_pos
        have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq0
        have hq_third : (q : ℝ) < 1 / 3 := by
          have h1 : min 1 (Metric.infDist (mkRep f ω) (F ω)) ≤ 1 := min_le_left _ _
          linarith
        have h3q_lt : 3 * (q : ℝ) < Metric.infDist (mkRep f ω) (F ω) := by
          have h2 : min 1 (Metric.infDist (mkRep f ω) (F ω)) ≤ Metric.infDist (mkRep f ω) (F ω) :=
            min_le_right _ _
          linarith
        obtain ⟨k, hk_dist⟩ := Metric.mem_closure_range_iff.mp (hx_dense (mkRep f ω)) q hq_pos
        refine mem_iUnion.mpr ⟨(k, q), ?_⟩
        dsimp only [badEvent]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hq_pos, hq_third⟩ h]
        refine ⟨hk_dist, mem_iInter.mpr fun n ↦ ?_⟩
        have h_inf_le : Metric.infDist (mkRep f ω) (F ω) ≤ dist (mkRep f ω) (ψ n ω) :=
          Metric.infDist_le_dist_of_mem (subset_closure ⟨n, rfl⟩)
        have h_tri : dist (mkRep f ω) (ψ n ω) ≤
            dist (mkRep f ω) (x_seq k) + dist (ψ n ω) (x_seq k) := by
          simpa [dist_comm] using dist_triangle (mkRep f ω) (x_seq k) (ψ n ω)
        change 2 * (q : ℝ) < dist (ψ n ω) (x_seq k)
        linarith
      have h_union_pos : μ (⋃ p_idx : ℕ × ℚ, badEvent p_idx) ≠ 0 := fun h0 ↦
        hμ_pos (measure_mono_null hsub_union h0)
      obtain ⟨⟨k, q⟩, hkq_pos⟩ : ∃ p_idx : ℕ × ℚ, μ (badEvent p_idx) ≠ 0 := by
        by_contra hall; push Not at hall; exact h_union_pos (measure_iUnion_null hall)
      by_cases hq_cond : (0 : ℝ) < q ∧ (q : ℝ) < 1 / 3
      · obtain ⟨hq_pos, hq_third⟩ := hq_cond
        let B : Set Ω := {ω : Ω | dist (mkRep f ω) (x_seq k) < (q : ℝ)} ∩
          ⋂ n : ℕ, {ω : Ω | 2 * (q : ℝ) < dist (ψ n ω) (x_seq k)}
        have hB_eq : badEvent (k, q) = B := by
          dsimp only [badEvent]
          exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hq_pos, hq_third⟩ h
        rw [hB_eq] at hkq_pos
        have hB_meas : MeasurableSet B :=
          (measurableSet_lt ((hmk_sm f).dist stronglyMeasurable_const).measurable
            measurable_const).inter
            (MeasurableSet.iInter fun n ↦ measurableSet_lt measurable_const
              ((hψ_sm n).dist stronglyMeasurable_const).measurable)
        have hμB_real_pos : 0 < μ.real B := ENNReal.toReal_pos hkq_pos (measure_ne_top μ B)
        have h2q_lt_one : 2 * (q : ℝ) < 1 := by linarith
        have hqp_lt : (q : ℝ) ^ p.toReal < (2 * (q : ℝ)) ^ p.toReal :=
          Real.rpow_lt_rpow hq_pos.le (by linarith) hp_pos
        let gap : ℝ := ((2 * (q : ℝ)) ^ p.toReal - (q : ℝ) ^ p.toReal) * μ.real B
        have hgap_pos : 0 < gap := mul_pos (sub_pos.mpr hqp_lt) hμB_real_pos
        obtain ⟨m, hm_gt⟩ := exists_nat_gt gap⁻¹
        have hinv_le : ((m : ℝ) + 1)⁻¹ < gap :=
          (inv_lt_comm₀ hgap_pos (by positivity)).mp (hm_gt.trans (by linarith))
        let w : Lp E p μ := piecewiseLp μ p B f (hSeq k m)
        have hα_le_w : α k ≤ Φ k w := csInf_le (hα_bdd k) ⟨w, hdec hfM (hh_mem k m) hB_meas, rfl⟩
        let n_km := Nat.pair k m
        have hφ_km : φ n_km = hSeq k m := by simp [φ, n_km]
        let indFn : Ω → ℝ := B.indicator fun _ ↦ (2 * (q : ℝ)) ^ p.toReal - (q : ℝ) ^ p.toReal
        have h_ae_diff : ∀ᵐ ω ∂μ, dFn k w ω + indFn ω ≤ dFn k (hSeq k m) ω := by
          filter_upwards [piecewiseLp_ae_eq hB_meas.nullMeasurableSet f (hSeq k m),
            hmk_ae f, hψ_ae n_km] with ω ⟨hp1, hp2⟩ hrep_f hrep_h
          rw [hφ_km] at hrep_h
          dsimp only [indFn]
          by_cases hωB : ω ∈ B
          · rw [Set.indicator_of_mem hωB]
            have hdf : dFn k w ω ≤ (q : ℝ) ^ p.toReal := by
              dsimp only [dFn]; rw [hp1 hωB, hrep_f]
              exact Real.rpow_le_rpow (le_min zero_le_one dist_nonneg)
                ((min_le_right _ _).trans (le_of_lt hωB.1)) hp_pos.le
            have hdh : (2 * (q : ℝ)) ^ p.toReal ≤ dFn k (hSeq k m) ω := by
              dsimp only [dFn]; rw [hrep_h]
              have hψ_gt : 2 * (q : ℝ) ≤ dist (ψ n_km ω) (x_seq k) :=
                le_of_lt (mem_iInter.mp hωB.2 n_km)
              exact Real.rpow_le_rpow (by positivity) (le_min h2q_lt_one.le hψ_gt) hp_pos.le
            linarith
          · rw [Set.indicator_of_notMem hωB, add_zero]
            dsimp only [dFn]; rw [hp2 hωB]
        have hind_int : Integrable indFn μ :=
          Integrable.indicator (integrable_const _) hB_meas
        have hint_le : Φ k w + gap ≤ Φ k (hSeq k m) := by
          have h1 : ∫ ω, (dFn k w ω + indFn ω) ∂μ ≤ Φ k (hSeq k m) :=
            integral_mono_ae ((hdFn_int k w).add hind_int) (hdFn_int k (hSeq k m)) h_ae_diff
          have hadd_int : ∫ ω, (dFn k w ω + indFn ω) ∂μ = Φ k w + ∫ ω, indFn ω ∂μ :=
            integral_add (hdFn_int k w) hind_int
          have hind_val : ∫ ω, indFn ω ∂μ = gap := by
            dsimp only [indFn, gap]
            rw [integral_indicator_const _ hB_meas, smul_eq_mul, mul_comm]
          linarith
        have hlt_h := hΦ_h_lt k m
        linarith
      · have hB_empty : badEvent (k, q) = ∅ := by
          dsimp only [badEvent]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hq_cond
        rw [hB_empty, measure_empty] at hkq_pos
        exact hkq_pos rfl
    · intro g ⟨hg_meas, hg_mem⟩
      exact hclosed.closure_subset (mem_closure_of_ae_mem_closure_range le_rfl hp_top hdec
        hφM hψ_sm hψ_ae hg_meas hg_mem)

/-- **Hiai–Umegaki decomposability–selection theorem (ambient $\sigma$-algebra form)**: let
$(\Omega, m_\Omega, P)$ be a finite measure space, let $E$ be a separable real Banach space, let
$1 \le p < \infty$, and let $M \subseteq L^p(\Omega, P; E)$ be nonempty and norm-closed. Then $M$
is $m_\Omega$-decomposable if and only if there exists an $m_\Omega$-random closed set
$F : \Omega \to \mathcal{K}(E)$ such that $M = S_F^p(m_\Omega)$. -/
theorem exists_isRandomSet_lpSelections_self_eq_iff [CompleteSpace E]
    [SeparableSpace E] [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) {M : Set (Lp E p P)} (hne : M.Nonempty)
    (hclosed : IsClosed M) :
    IsDecomposable mΩ M ↔ ∃ F : Ω → Set E, IsRandomSet mΩ F ∧ M = lpSelections mΩ P p F :=
  ⟨exists_isRandomSet_lpSelections_self_of_isDecomposable hp_top hne hclosed,
    fun ⟨F, _, hM⟩ ↦ hM ▸ isDecomposable_lpSelections le_rfl F⟩

/-- **Hiai–Umegaki decomposability–selection theorem**: let $(\Omega, m_\Omega, P)$ be a finite
measure space, let $\mathcal{A} \le m_\Omega$ be a sub-$\sigma$-algebra, let $E$ be a separable
real Banach space, let $1 \le p < \infty$, and let $M \subseteq L^p(\Omega, P; E)$ be a nonempty
norm-closed subset of `lpMeas E ℝ 𝒜 p P` (consisting of $P$-almost everywhere
$\mathcal{A}$-strongly measurable elements). Then $M$ is $\mathcal{A}$-decomposable if and only if
there exists an $\mathcal{A}$-random closed set $F : \Omega \to \mathcal{K}(E)$ such that
$M = S_F^p(\mathcal{A})$. -/
theorem exists_isRandomSet_lpSelections_eq_iff [NormedSpace ℝ E] [CompleteSpace E]
    [SeparableSpace E] {𝒜 mΩ : MeasurableSpace Ω} (h𝒜 : 𝒜 ≤ mΩ) {P : Measure Ω}
    [IsFiniteMeasure P] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) {M : Set (Lp E p P)}
    (hne : M.Nonempty) (hclosed : IsClosed M)
    (hmeas : M ⊆ (lpMeas E ℝ 𝒜 p P : Set (Lp E p P))) :
    IsDecomposable 𝒜 M ↔ ∃ F : Ω → Set E, IsRandomSet 𝒜 F ∧ M = lpSelections 𝒜 P p F := by
  refine ⟨fun hdec ↦ ?_, fun ⟨F, _, hM⟩ ↦ hM ▸ isDecomposable_lpSelections h𝒜 F⟩
  let e := lpMeasToLpTrimLie E ℝ p P h𝒜
  let M_sub : Set (lpMeas E ℝ 𝒜 p P) := Subtype.val ⁻¹' M
  let M' : Set (Lp E p (P.trim h𝒜)) := e '' M_sub
  obtain ⟨f₀, hf₀M⟩ := hne
  have hM'_ne : M'.Nonempty := ⟨e ⟨f₀, hmeas hf₀M⟩, ⟨⟨f₀, hmeas hf₀M⟩, hf₀M, rfl⟩⟩
  have hM'_closed : IsClosed M' :=
    e.toHomeomorph.isClosedMap _ (hclosed.preimage continuous_subtypeVal)
  have hM'_dec : @IsDecomposable Ω E _ 𝒜 𝒜 (P.trim h𝒜) p M' := by
    rintro _ ⟨u₁, hu₁M, rfl⟩ _ ⟨u₂, hu₂M, rfl⟩ A hA
    let w_val : Lp E p P := piecewiseLp P p A u₁.val u₂.val
    have hw_in_M : w_val ∈ M := hdec hu₁M hu₂M hA
    let w : lpMeas E ℝ 𝒜 p P := ⟨w_val, hmeas hw_in_M⟩
    have he_eq : @piecewiseLp Ω E _ 𝒜 (P.trim h𝒜) p A (e u₁) (e u₂) = e w := by
      ext1
      have hAnull_trim : @NullMeasurableSet Ω 𝒜 A (P.trim h𝒜) := by
        let _ : MeasurableSpace Ω := 𝒜; exact hA.nullMeasurableSet
      have hAnull : NullMeasurableSet A P := (h𝒜 A hA).nullMeasurableSet
      refine (Lp.stronglyMeasurable _).ae_eq_trim_of_stronglyMeasurable h𝒜
        (Lp.stronglyMeasurable _) ?_
      filter_upwards [ae_of_ae_trim h𝒜
          (@piecewiseLp_ae_eq Ω E _ 𝒜 (P.trim h𝒜) p A hAnull_trim (e u₁) (e u₂)),
        piecewiseLp_ae_eq hAnull u₁.val u₂.val, lpMeasSubgroupToLpTrim_ae_eq h𝒜 u₁,
        lpMeasSubgroupToLpTrim_ae_eq h𝒜 u₂, lpMeasSubgroupToLpTrim_ae_eq h𝒜 w] with
        ω ⟨ht1, ht2⟩ ⟨hp1, hp2⟩ he1 he2 hew
      change (@piecewiseLp Ω E _ 𝒜 (P.trim h𝒜) p A (e u₁) (e u₂) : Ω → E) ω =
        (lpMeasToLpTrim E ℝ p P h𝒜 w : Ω → E) ω
      have he1' : (e u₁ : Ω → E) ω = (u₁.val : Ω → E) ω := he1
      have he2' : (e u₂ : Ω → E) ω = (u₂.val : Ω → E) ω := he2
      have hew' : (lpMeasToLpTrim E ℝ p P h𝒜 w : Ω → E) ω = w_val ω := hew
      by_cases hω : ω ∈ A
      · rw [ht1 hω, he1', hew', hp1 hω]
      · rw [ht2 hω, he2', hew', hp2 hω]
    rw [he_eq]
    exact ⟨w, hw_in_M, rfl⟩
  obtain ⟨F, hF_rand, hM'_eq⟩ :=
    @exists_isRandomSet_lpSelections_self_of_isDecomposable Ω E _ _ _ 𝒜 (P.trim h𝒜) _ p _
      hp_top M' hM'_ne hM'_closed hM'_dec
  refine ⟨F, hF_rand, Subset.antisymm ?_ ?_⟩
  · intro f hfM
    let u : lpMeas E ℝ 𝒜 p P := ⟨f, hmeas hfM⟩
    have heu : e u ∈ @lpSelections Ω E _ 𝒜 𝒜 (P.trim h𝒜) p F := hM'_eq ▸ ⟨u, hfM, rfl⟩
    refine ⟨mem_lpMeas_iff_aestronglyMeasurable.mp (hmeas hfM), ?_⟩
    filter_upwards [ae_of_ae_trim h𝒜 heu.2, lpMeasSubgroupToLpTrim_ae_eq h𝒜 u] with ω hmem heq
    have heq' : (e u : Ω → E) ω = f ω := heq
    rwa [← heq']
  · intro f ⟨hf_aem, hf_memF⟩
    let u : lpMeas E ℝ 𝒜 p P := ⟨f, mem_lpMeas_iff_aestronglyMeasurable.mpr hf_aem⟩
    let mE : MeasurableSpace E := borel E
    have hBE : @BorelSpace E _ mE := ⟨rfl⟩
    have hG_meas : @MeasurableSet (Ω × E) (@Prod.instMeasurableSpace Ω E 𝒜 mE)
        (SetValuedMap.graph F) := by
      let _ : MeasurableSpace Ω := 𝒜; let _ : MeasurableSpace E := mE
      exact hF_rand.2.measurableSet_graph fun ω ↦ (hF_rand.1 ω).2
    have heu_sm : StronglyMeasurable[𝒜] (e u : Ω → E) := Lp.stronglyMeasurable (e u)
    have hmem_meas : MeasurableSet[𝒜] {ω : Ω | (e u : Ω → E) ω ∈ F ω} := by
      let _ : MeasurableSpace Ω := 𝒜; let _ : MeasurableSpace E := mE
      exact measurable_id.prodMk heu_sm.measurable hG_meas
    have heu_mem_P : ∀ᵐ ω ∂P, (e u : Ω → E) ω ∈ F ω := by
      filter_upwards [hf_memF, lpMeasSubgroupToLpTrim_ae_eq h𝒜 u] with ω hm heq
      have heq' : (e u : Ω → E) ω = f ω := heq
      rwa [heq']
    have heu_mem_trim : ∀ᵐ ω ∂(P.trim h𝒜), (e u : Ω → E) ω ∈ F ω := by
      rw [eventually_iff, mem_ae_iff] at heu_mem_P ⊢
      rw [trim_measurableSet_eq h𝒜 hmem_meas.compl]
      exact heu_mem_P
    have heu_in_M' : e u ∈ M' := hM'_eq ▸ ⟨Lp.aestronglyMeasurable (e u), heu_mem_trim⟩
    rcases heu_in_M' with ⟨v, hvM, hv_eq⟩
    have huv : v = u := e.injective hv_eq
    rw [huv] at hvM
    exact hvM

/-- **Castaing $L^p$ representation theorem**: let $(\Omega, m_\Omega, P)$ be a finite measure
space, let $\mathcal{A} \le m_\Omega$ be a sub-$\sigma$-algebra, let $E$ be a separable real Banach
space, let $1 \le p < \infty$, and let $F : \Omega \to \mathcal{K}(E)$ be an $\mathcal{A}$-random
closed set with $S_F^p(\mathcal{A}) \neq \emptyset$. Then there exists a sequence
$f : \mathbb{N} \to \Omega \to E$ of everywhere $\mathcal{A}$-strongly measurable selections of $F$
with `hLp i : MemLp (f i) p P` such that
$F(\omega) = \overline{\{f_i(\omega) \mid i \in \mathbb{N}\}}$ for every $\omega \in \Omega$ and
$S_F^p(\mathcal{A}) = \overline{\mathrm{dec}}_{\mathcal{A}}\{[(f_i)] \mid i \in \mathbb{N}\}$. -/
theorem exists_lp_castaing_seq [CompleteSpace E] [SeparableSpace E]
    {𝒜 mΩ : MeasurableSpace Ω} (h𝒜 : 𝒜 ≤ mΩ) {P : Measure Ω} [IsFiniteMeasure P]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) {F : Ω → Set E} (hF : IsRandomSet 𝒜 F)
    (hne : (lpSelections 𝒜 P p F).Nonempty) :
    ∃ (f : ℕ → Ω → E) (hLp : ∀ i, MemLp (f i) p P),
      (∀ i, StronglyMeasurable[𝒜] (f i)) ∧
      (∀ i ω, f i ω ∈ F ω) ∧
      (∀ ω, F ω = closure (Set.range fun i ↦ f i ω)) ∧
      lpSelections 𝒜 P p F = decomposableClosure 𝒜 (Set.range fun i ↦ (hLp i).toLp (f i)) := by
  obtain ⟨g, ⟨g_rep, hg_rep_sm, hg_rep_ae⟩, hg_mem⟩ := hne
  let mE : MeasurableSpace E := borel E
  have hBE : @BorelSpace E _ mE := ⟨rfl⟩
  let σ_star : Ω → E :=
    @measurableSelection Ω E 𝒜 _ _ mE hBE F (fun ω ↦ (hF.1 ω).1) (fun ω ↦ (hF.1 ω).2) hF.2
  have hσ_star_sm : StronglyMeasurable[𝒜] σ_star := by
    let _ : MeasurableSpace Ω := 𝒜; let _ : MeasurableSpace E := mE
    exact (@measurable_measurableSelection Ω E 𝒜 _ _ mE hBE F
      (fun ω ↦ (hF.1 ω).1) (fun ω ↦ (hF.1 ω).2) hF.2).stronglyMeasurable
  have hσ_star_mem : ∀ ω, σ_star ω ∈ F ω :=
    @measurableSelection_mem Ω E 𝒜 _ _ mE hBE F (fun ω ↦ (hF.1 ω).1) (fun ω ↦ (hF.1 ω).2) hF.2
  have hG_meas : @MeasurableSet (Ω × E) (@Prod.instMeasurableSpace Ω E 𝒜 mE)
      (SetValuedMap.graph F) := by
    let _ : MeasurableSpace Ω := 𝒜; let _ : MeasurableSpace E := mE
    exact hF.2.measurableSet_graph fun ω ↦ (hF.1 ω).2
  let G₀ : Set Ω := {ω : Ω | g_rep ω ∈ F ω}
  have hG₀_meas : MeasurableSet[𝒜] G₀ := by
    let _ : MeasurableSpace Ω := 𝒜; let _ : MeasurableSpace E := mE
    exact measurable_id.prodMk hg_rep_sm.measurable hG_meas
  classical
  let g₀ : Ω → E := G₀.piecewise g_rep σ_star
  have hg₀_sm : StronglyMeasurable[𝒜] g₀ := hg_rep_sm.piecewise hG₀_meas hσ_star_sm
  have hg₀_mem : ∀ ω, g₀ ω ∈ F ω := fun ω ↦ by
    dsimp only [g₀]
    by_cases hω : ω ∈ G₀
    · rw [piecewise_eq_of_mem _ _ _ hω]; exact hω
    · rw [piecewise_eq_of_notMem _ _ _ hω]; exact hσ_star_mem ω
  have hg₀_ae : (g : Ω → E) =ᵐ[P] g₀ := by
    filter_upwards [hg_rep_ae, hg_mem] with ω h1 h2
    have hωG₀ : ω ∈ G₀ := by change g_rep ω ∈ F ω; rwa [← h1]
    have hg₀_eq : g₀ ω = g_rep ω := piecewise_eq_of_mem _ _ _ hωG₀
    rw [h1, hg₀_eq]
  have hg₀_lp : MemLp g₀ p P := (Lp.memLp g).ae_eq hg₀_ae
  let σ : ℕ → Ω → E :=
    @castaingSeq Ω E 𝒜 _ _ mE hBE F (fun ω ↦ (hF.1 ω).1) (fun ω ↦ (hF.1 ω).2) hF.2
  have hσ_sm : ∀ k, StronglyMeasurable[𝒜] (σ k) := fun k ↦ by
    let _ : MeasurableSpace Ω := 𝒜; let _ : MeasurableSpace E := mE
    exact (@measurable_castaingSeq Ω E 𝒜 _ _ mE hBE F
      (fun ω ↦ (hF.1 ω).1) (fun ω ↦ (hF.1 ω).2) hF.2 k).stronglyMeasurable
  have hσ_mem : ∀ k ω, σ k ω ∈ F ω :=
    @castaingSeq_mem Ω E 𝒜 _ _ mE hBE F (fun ω ↦ (hF.1 ω).1) (fun ω ↦ (hF.1 ω).2) hF.2
  have hσ_dense : ∀ ω, closure (Set.range fun k ↦ σ k ω) = F ω :=
    @closure_range_castaingSeq_eq Ω E 𝒜 _ _ mE hBE F (fun ω ↦ (hF.1 ω).1) (fun ω ↦ (hF.1 ω).2) hF.2
  let A_trunc : ℕ → Set Ω := fun i ↦ {ω : Ω | ‖σ i.unpair.1 ω - g₀ ω‖ ≤ (i.unpair.2 : ℝ)}
  have hA_trunc_meas : ∀ i, MeasurableSet[𝒜] (A_trunc i) := fun i ↦ by
    let _ : MeasurableSpace Ω := 𝒜
    exact measurableSet_le ((hσ_sm i.unpair.1).sub hg₀_sm).norm.measurable measurable_const
  let f : ℕ → Ω → E := fun i ↦ (A_trunc i).piecewise (σ i.unpair.1) g₀
  have hf_sm : ∀ i, StronglyMeasurable[𝒜] (f i) :=
    fun i ↦ (hσ_sm i.unpair.1).piecewise (hA_trunc_meas i) hg₀_sm
  have hf_mem : ∀ i ω, f i ω ∈ F ω := fun i ω ↦ by
    by_cases hω : ω ∈ A_trunc i <;> simp [f, hω, hσ_mem, hg₀_mem]
  have hf_lp : ∀ i, MemLp (f i) p P := fun i ↦ by
    have hdiff_lp : MemLp (fun ω ↦ f i ω - g₀ ω) p P := by
      refine (memLp_const (i.unpair.2 : ℝ)).of_le_mul (c := 1)
        (((hf_sm i).sub hg₀_sm).mono h𝒜).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
      rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
      dsimp only [f]
      by_cases hω : ω ∈ A_trunc i
      · rw [piecewise_eq_of_mem _ _ _ hω]; exact hω
      · rw [piecewise_eq_of_notMem _ _ _ hω, sub_self, norm_zero]; exact Nat.cast_nonneg _
    have hsum : (fun ω ↦ f i ω - g₀ ω) + g₀ = f i := funext fun ω ↦ sub_add_cancel _ _
    exact hsum ▸ hdiff_lp.add hg₀_lp
  have hf_dense : ∀ ω, F ω = closure (Set.range fun i ↦ f i ω) := fun ω ↦ by
    refine Subset.antisymm ?_
      ((hF.1 ω).2.closure_subset_iff.mpr (range_subset_iff.mpr fun i ↦ hf_mem i ω))
    rw [← hσ_dense ω]
    refine closure_mono ?_
    rintro _ ⟨k, rfl⟩
    obtain ⟨m, hm⟩ := exists_nat_ge ‖σ k ω - g₀ ω‖
    let i := Nat.pair k m
    have hωA : ω ∈ A_trunc i := by simpa [A_trunc, i] using hm
    exact ⟨i, by simp [f, i, hωA]⟩
  refine ⟨f, hf_lp, hf_sm, hf_mem, hf_dense, Subset.antisymm ?_ ?_⟩
  · let S0 : Set (Lp E p P) := Set.range fun i ↦ (hf_lp i).toLp (f i)
    intro h ⟨hh_aem, hh_mem⟩
    have hφD : ∀ i, (hf_lp i).toLp (f i) ∈ decomposableHull 𝒜 S0 :=
      fun i ↦ subset_decomposableHull S0 ⟨i, rfl⟩
    have h_cl_eq : ∀ᵐ ω ∂P, h ω ∈ closure (Set.range fun i ↦ f i ω) := by
      filter_upwards [hh_mem] with ω hω; rwa [← hf_dense ω]
    exact mem_closure_of_ae_mem_closure_range h𝒜 hp_top (isDecomposable_decomposableHull S0)
      hφD hf_sm (fun i ↦ (hf_lp i).coeFn_toLp) hh_aem h_cl_eq
  · refine decomposableClosure_min ?_
      (isClosed_lpSelections h𝒜 (Eventually.of_forall fun ω ↦ (hF.1 ω).2))
      (isDecomposable_lpSelections h𝒜 F)
    rintro _ ⟨i, rfl⟩
    refine ⟨(hf_sm i).aestronglyMeasurable.congr (hf_lp i).coeFn_toLp.symm, ?_⟩
    filter_upwards [(hf_lp i).coeFn_toLp] with ω hω
    rw [hω]; exact hf_mem i ω

private lemma closed_convex_of_midpoint [NormedSpace ℝ E] {S : Set E} (hS : IsClosed S)
    (hmid : ∀ x ∈ S, ∀ y ∈ S, (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ S) :
    Convex ℝ S := by
  have hdyadic : ∀ (n : ℕ) (k : ℕ), k ≤ 2 ^ n → ∀ x ∈ S, ∀ y ∈ S,
      ((k : ℝ) / (2 : ℝ) ^ n) • x + ((1 - (k : ℝ) / (2 : ℝ) ^ n)) • y ∈ S := by
    intro n
    induction n with
    | zero =>
      intro k hk x hx y hy
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by simpa using hk) with rfl | rfl
      · simpa using hy
      · simpa using hx
    | succ n ih =>
      intro k hk x hx y hy
      have h2n_ne : (2 : ℝ) ^ n ≠ 0 := by positivity
      by_cases hle : k ≤ 2 ^ n
      · have h1 := ih k hle x hx y hy
        have hc1 : (k : ℝ) / (2 : ℝ) ^ (n + 1) = (1 / 2 : ℝ) * ((k : ℝ) / (2 : ℝ) ^ n) := by
          rw [pow_succ]; ring
        have h_id : ((k : ℝ) / (2 : ℝ) ^ (n + 1)) • x + (1 - (k : ℝ) / (2 : ℝ) ^ (n + 1)) • y =
            (1 / 2 : ℝ) • (((k : ℝ) / (2 : ℝ) ^ n) • x + (1 - (k : ℝ) / (2 : ℝ) ^ n) • y) +
              (1 / 2 : ℝ) • y := by
          rw [hc1]; module
        rw [h_id]
        exact hmid _ h1 y hy
      · have hk' : k - 2 ^ n ≤ 2 ^ n := by omega
        have hk_cast : (k : ℝ) = (k - 2 ^ n : ℕ) + (2 : ℝ) ^ n := by
          have hge : 2 ^ n ≤ k := Nat.le_of_not_le hle
          exact_mod_cast (Nat.sub_add_cancel hge).symm
        have h1 := ih (k - 2 ^ n) hk' x hx y hy
        have hc1 : (k : ℝ) / (2 : ℝ) ^ (n + 1) =
            1 / 2 + (1 / 2 : ℝ) * ((k - 2 ^ n : ℕ) / (2 : ℝ) ^ n) := by
          rw [hk_cast, pow_succ]; field_simp [h2n_ne]; ring
        have h_id : ((k : ℝ) / (2 : ℝ) ^ (n + 1)) • x + (1 - (k : ℝ) / (2 : ℝ) ^ (n + 1)) • y =
            (1 / 2 : ℝ) • x + (1 / 2 : ℝ) •
              (((k - 2 ^ n : ℕ) / (2 : ℝ) ^ n) • x +
                (1 - (k - 2 ^ n : ℕ) / (2 : ℝ) ^ n) • y) := by
          rw [hc1]; module
        rw [h_id]
        exact hmid x hx _ h1
  intro x hx y hy a b ha hb hab
  have hb_eq : b = 1 - a := by linarith
  subst hb_eq
  have ha1 : a ≤ 1 := by linarith
  rw [← hS.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  have hden_pos : 0 < ‖x - y‖ + 1 := by positivity
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hε hden_pos) one_half_lt_one
  let k : ℕ := min (2 ^ n) ⌊a * (2 : ℝ) ^ n⌋₊
  have hk_le : k ≤ 2 ^ n := min_le_left _ _
  refine ⟨((k : ℝ) / (2 : ℝ) ^ n) • x + (1 - (k : ℝ) / (2 : ℝ) ^ n) • y,
    hdyadic n k hk_le x hx y hy, ?_⟩
  have hk_eq : k = ⌊a * (2 : ℝ) ^ n⌋₊ := by
    refine min_eq_right (Nat.floor_le_of_le ?_)
    have h2n_nn : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
    simpa [Nat.cast_pow] using mul_le_of_le_one_left h2n_nn ha1
  have habs_le : |a - (k : ℝ) / (2 : ℝ) ^ n| ≤ (1 / 2 : ℝ) ^ n := by
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hfl1 : (k : ℝ) ≤ a * (2 : ℝ) ^ n := by
      rw [hk_eq]; exact Nat.floor_le (by positivity)
    have hfl2 : a * (2 : ℝ) ^ n < (k : ℝ) + 1 := by
      rw [hk_eq]; exact Nat.lt_floor_add_one _
    rw [one_div, inv_pow, abs_le]
    constructor
    · have h_sub : -((2 : ℝ) ^ n)⁻¹ ≤ a - (k : ℝ) / (2 : ℝ) ^ n := by
        have h_div : (k : ℝ) / (2 : ℝ) ^ n ≤ a := (div_le_iff₀ h2n_pos).mpr hfl1
        have h_inv_nn : (0 : ℝ) ≤ ((2 : ℝ) ^ n)⁻¹ := by positivity
        linarith
      exact h_sub
    · have h_upper : a - (k : ℝ) / (2 : ℝ) ^ n ≤ ((2 : ℝ) ^ n)⁻¹ := by
        have h_div : a ≤ ((k : ℝ) + 1) / (2 : ℝ) ^ n := (le_div_iff₀ h2n_pos).mpr hfl2.le
        rw [add_div, one_div] at h_div
        linarith
      exact h_upper
  have hdiff : (a • x + (1 - a) • y) -
      (((k : ℝ) / (2 : ℝ) ^ n) • x + (1 - (k : ℝ) / (2 : ℝ) ^ n) • y) =
      (a - (k : ℝ) / (2 : ℝ) ^ n) • (x - y) := by module
  rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs]
  calc
    |a - (k : ℝ) / (2 : ℝ) ^ n| * ‖x - y‖
      ≤ (1 / 2 : ℝ) ^ n * (‖x - y‖ + 1) := by
        nlinarith [norm_nonneg (x - y), abs_nonneg (a - (k : ℝ) / (2 : ℝ) ^ n)]
    _ < (ε / (‖x - y‖ + 1)) * (‖x - y‖ + 1) :=
        mul_lt_mul_of_pos_right hn hden_pos
    _ = ε := div_mul_cancel₀ ε hden_pos.ne'

private noncomputable def dyadicStageFn (f : ℕ → Ω → E) [NormedSpace ℝ E] : ℕ → ℕ → Ω → E
  | 0, i => f i
  | s + 1, i =>
      if i % 2 = 0 then dyadicStageFn f s (i / 2)
      else fun ω ↦ (1 / 2 : ℝ) • dyadicStageFn f s (i / 2).unpair.1 ω +
        (1 / 2 : ℝ) • dyadicStageFn f s (i / 2).unpair.2 ω

/-- **Convex-valued Hiai–Umegaki selection theorem**: if $M \subseteq L^p(\Omega, P; E)$
($1 \le p < \infty$) is nonempty, norm-closed, convex, $\mathcal{A}$-decomposable, and contained in
`lpMeas E ℝ 𝒜 p P`, then there exists an $\mathcal{A}$-random closed set $F$ with convex fibers
$F(\omega) \in \mathcal{K}_{\mathrm{c}}(E)$ for every $\omega \in \Omega$ such that
$M = S_F^p(\mathcal{A})$. -/
theorem exists_isRandomSet_convex_lpSelections_eq [NormedSpace ℝ E] [CompleteSpace E]
    [SeparableSpace E] {𝒜 mΩ : MeasurableSpace Ω} (h𝒜 : 𝒜 ≤ mΩ) {P : Measure Ω}
    [IsFiniteMeasure P] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) {M : Set (Lp E p P)}
    (hne : M.Nonempty) (hclosed : IsClosed M) (hconv : Convex ℝ M)
    (hmeas : M ⊆ (lpMeas E ℝ 𝒜 p P : Set (Lp E p P))) (hdec : IsDecomposable 𝒜 M) :
    ∃ F : Ω → Set E, IsRandomSet 𝒜 F ∧
      (∀ ω, SetValuedMap.IsClosedConvexNonempty (F ω)) ∧ M = lpSelections 𝒜 P p F := by
  obtain ⟨F₀, hF₀_rand, rfl⟩ :=
    (exists_isRandomSet_lpSelections_eq_iff h𝒜 hp_top hne hclosed hmeas).mp hdec
  obtain ⟨f, hf_lp, hf_sm, hf_mem, hf_dense, _⟩ :=
    exists_lp_castaing_seq h𝒜 hp_top hF₀_rand hne
  have hgStage_sm : ∀ s i, StronglyMeasurable[𝒜] (dyadicStageFn f s i) := by
    intro s; induction s with
    | zero => exact hf_sm
    | succ s ih =>
      intro i; dsimp only [dyadicStageFn]; split_ifs
      · exact ih (i / 2)
      · exact ((ih _).const_smul _).add ((ih _).const_smul _)
  have hgStage_lp : ∀ s i,
      ∃ u ∈ lpSelections 𝒜 P p F₀, (u : Ω → E) =ᵐ[P] dyadicStageFn f s i := by
    intro s; induction s with
    | zero =>
      intro i
      refine ⟨(hf_lp i).toLp (f i),
        ⟨(hf_sm i).aestronglyMeasurable.congr (hf_lp i).coeFn_toLp.symm, ?_⟩,
        (hf_lp i).coeFn_toLp⟩
      filter_upwards [(hf_lp i).coeFn_toLp] with ω hω; rw [hω]; exact hf_mem i ω
    | succ s ih =>
      intro i; dsimp only [dyadicStageFn]; split_ifs
      · exact ih (i / 2)
      · obtain ⟨u₁, hu₁, hae₁⟩ := ih (i / 2).unpair.1
        obtain ⟨u₂, hu₂, hae₂⟩ := ih (i / 2).unpair.2
        refine ⟨(1 / 2 : ℝ) • u₁ + (1 / 2 : ℝ) • u₂,
          hconv hu₁ hu₂ (by norm_num) (by norm_num) (by norm_num), ?_⟩
        filter_upwards [Lp.coeFn_add ((1 / 2 : ℝ) • u₁) ((1 / 2 : ℝ) • u₂),
          Lp.coeFn_smul (1 / 2 : ℝ) u₁, Lp.coeFn_smul (1 / 2 : ℝ) u₂, hae₁, hae₂] with
          ω hadd hsm1 hsm2 h1 h2
        rw [hadd, Pi.add_apply, hsm1, hsm2, Pi.smul_apply, Pi.smul_apply, h1, h2]
  let hEnum : ℕ → Ω → E := fun n ↦ dyadicStageFn f n.unpair.1 n.unpair.2
  have hhEnum_sm : ∀ n, StronglyMeasurable[𝒜] (hEnum n) :=
    fun n ↦ hgStage_sm n.unpair.1 n.unpair.2
  let F : Ω → Set E := fun ω ↦ closure (Set.range fun n ↦ hEnum n ω)
  have hF_midpoint : ∀ ω, ∀ x ∈ F ω, ∀ y ∈ F ω, (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ F ω := by
    intro ω x hx y hy
    rw [Metric.mem_closure_iff] at hx hy ⊢
    intro ε hε
    obtain ⟨_, ⟨n₁, rfl⟩, hd₁⟩ := hx ε hε
    obtain ⟨_, ⟨n₂, rfl⟩, hd₂⟩ := hy ε hε
    have hlift : ∀ (s d i : ℕ), dyadicStageFn f (s + d) (2 ^ d * i) = dyadicStageFn f s i := by
      intro s d i; induction d with
      | zero => simp
      | succ d ihd =>
        have h_even : (2 ^ (d + 1) * i) % 2 = 0 := by
          rw [pow_succ', mul_assoc]; exact Nat.mul_mod_right 2 _
        have h_div : (2 ^ (d + 1) * i) / 2 = 2 ^ d * i := by
          rw [pow_succ', mul_assoc]; exact Nat.mul_div_right _ (by decide)
        rw [Nat.add_succ]
        dsimp only [dyadicStageFn]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd h_even h, h_div, ihd]
    let s := max n₁.unpair.1 n₂.unpair.1
    let j₁ := 2 ^ (s - n₁.unpair.1) * n₁.unpair.2
    let j₂ := 2 ^ (s - n₂.unpair.1) * n₂.unpair.2
    have heq₁ : dyadicStageFn f s j₁ = hEnum n₁ := by
      have hs : n₁.unpair.1 + (s - n₁.unpair.1) = s := Nat.add_sub_of_le (le_max_left _ _)
      simpa [hEnum, j₁, hs] using hlift n₁.unpair.1 (s - n₁.unpair.1) n₁.unpair.2
    have heq₂ : dyadicStageFn f s j₂ = hEnum n₂ := by
      have hs : n₂.unpair.1 + (s - n₂.unpair.1) = s := Nat.add_sub_of_le (le_max_right _ _)
      simpa [hEnum, j₂, hs] using hlift n₂.unpair.1 (s - n₂.unpair.1) n₂.unpair.2
    let m_idx := 2 * Nat.pair j₁ j₂ + 1
    have hm_odd : ¬ m_idx % 2 = 0 := by omega
    have hm_div : m_idx / 2 = Nat.pair j₁ j₂ := by omega
    have hmid_eq : dyadicStageFn f (s + 1) m_idx ω =
        (1 / 2 : ℝ) • hEnum n₁ ω + (1 / 2 : ℝ) • hEnum n₂ ω := by
      dsimp only [dyadicStageFn]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm_odd, hm_div, Nat.unpair_pair, heq₁, heq₂]
    refine ⟨hEnum (Nat.pair (s + 1) m_idx) ω, ⟨Nat.pair (s + 1) m_idx, rfl⟩, ?_⟩
    have hp_unp : hEnum (Nat.pair (s + 1) m_idx) ω = dyadicStageFn f (s + 1) m_idx ω := by
      simp [hEnum]
    rw [hp_unp, hmid_eq, dist_eq_norm]
    rw [dist_eq_norm] at hd₁ hd₂
    have hsub : ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) -
        ((1 / 2 : ℝ) • hEnum n₁ ω + (1 / 2 : ℝ) • hEnum n₂ ω) =
        (1 / 2 : ℝ) • (x - hEnum n₁ ω) + (1 / 2 : ℝ) • (y - hEnum n₂ ω) := by module
    rw [hsub]
    calc
      ‖(1 / 2 : ℝ) • (x - hEnum n₁ ω) + (1 / 2 : ℝ) • (y - hEnum n₂ ω)‖
        ≤ ‖(1 / 2 : ℝ) • (x - hEnum n₁ ω)‖ + ‖(1 / 2 : ℝ) • (y - hEnum n₂ ω)‖ := norm_add_le _ _
      _ = (1 / 2 : ℝ) * ‖x - hEnum n₁ ω‖ + (1 / 2 : ℝ) * ‖y - hEnum n₂ ω‖ := by simp [norm_smul]
      _ < (1 / 2 : ℝ) * ε + (1 / 2 : ℝ) * ε := by linarith
      _ = ε := by ring
  have hF_conv : ∀ ω, Convex ℝ (F ω) := fun ω ↦
    closed_convex_of_midpoint isClosed_closure (hF_midpoint ω)
  have hF_ne : ∀ ω, (F ω).Nonempty := fun ω ↦ ⟨hEnum 0 ω, subset_closure ⟨0, rfl⟩⟩
  have hF_rand : IsRandomSet 𝒜 F := by
    let mE : MeasurableSpace E := borel E
    have hBE : @BorelSpace E _ mE := ⟨rfl⟩
    let _ : MeasurableSpace Ω := 𝒜; let _ : MeasurableSpace E := mE
    exact ⟨fun ω ↦ ⟨hF_ne ω, isClosed_closure⟩,
      (isEffrosMeasurable_iff_exists_castaing_seq hF_ne (fun _ ↦ isClosed_closure)).mpr
        ⟨hEnum, fun n ↦ (hhEnum_sm n).measurable, fun n ω ↦ subset_closure ⟨n, rfl⟩, fun _ ↦ rfl⟩⟩
  have hF₀_sub_F : ∀ ω, F₀ ω ⊆ F ω := fun ω ↦ by
    rw [hf_dense ω]
    refine closure_mono ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨Nat.pair 0 i, by simp [hEnum, dyadicStageFn]⟩
  have hF_sub_F₀_ae : ∀ᵐ ω ∂P, F ω ⊆ F₀ ω := by
    have hall : ∀ᵐ ω ∂P, ∀ n : ℕ, hEnum n ω ∈ F₀ ω := by
      rw [ae_all_iff]; intro n
      obtain ⟨u, hu_mem, hu_ae⟩ := hgStage_lp n.unpair.1 n.unpair.2
      filter_upwards [hu_mem.2, hu_ae] with ω h1 h2
      dsimp only [hEnum]; rwa [← h2]
    filter_upwards [hall] with ω hω
    exact (hF₀_rand.1 ω).2.closure_subset_iff.mpr (range_subset_iff.mpr hω)
  have hF_ae_eq : F₀ =ᵐ[P] F := by
    filter_upwards [hF_sub_F₀_ae] with ω hsub; exact Subset.antisymm (hF₀_sub_F ω) hsub
  exact ⟨F, hF_rand, fun ω ↦ ⟨hF_ne ω, isClosed_closure, hF_conv ω⟩, lpSelections_congr_ae hF_ae_eq⟩

/-- **Almost-everywhere uniqueness of random closed sets from $L^p$ selections**: let
$(\Omega, m_\Omega, P)$ be a finite measure space, let $\mathcal{A} \le m_\Omega$ be a
sub-$\sigma$-algebra, let $E$ be a separable real Banach space, let $1 \le p < \infty$, and let
$F_1, F_2 : \Omega \to \mathcal{K}(E)$ be $\mathcal{A}$-random closed sets with
$S_{F_1}^p(\mathcal{A}) \neq \emptyset$ and $S_{F_2}^p(\mathcal{A}) \neq \emptyset$. Then
$S_{F_1}^p(\mathcal{A}) = S_{F_2}^p(\mathcal{A})$ if and only if $F_1 = F_2$ $P$-almost
everywhere. -/
theorem lpSelections_eq_iff_ae_eq [CompleteSpace E] [SeparableSpace E]
    {𝒜 mΩ : MeasurableSpace Ω} (h𝒜 : 𝒜 ≤ mΩ) {P : Measure Ω} [IsFiniteMeasure P]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) {F₁ F₂ : Ω → Set E}
    (hF₁ : IsRandomSet 𝒜 F₁) (hF₂ : IsRandomSet 𝒜 F₂)
    (hne₁ : (lpSelections 𝒜 P p F₁).Nonempty) (hne₂ : (lpSelections 𝒜 P p F₂).Nonempty) :
    lpSelections 𝒜 P p F₁ = lpSelections 𝒜 P p F₂ ↔ F₁ =ᵐ[P] F₂ := by
  refine ⟨fun heq ↦ ?_, lpSelections_congr_ae⟩
  have hsub : ∀ {G₁ G₂ : Ω → Set E}, IsRandomSet 𝒜 G₁ → IsRandomSet 𝒜 G₂ →
      (lpSelections 𝒜 P p G₁).Nonempty →
      lpSelections 𝒜 P p G₁ ⊆ lpSelections 𝒜 P p G₂ → ∀ᵐ ω ∂P, G₁ ω ⊆ G₂ ω := by
    intro G₁ G₂ hG₁ hG₂ hG₁_ne h12
    obtain ⟨f, hf_lp, hf_sm, hf_mem, hf_dense, _⟩ :=
      exists_lp_castaing_seq h𝒜 hp_top hG₁ hG₁_ne
    have hall : ∀ᵐ ω ∂P, ∀ i : ℕ, f i ω ∈ G₂ ω := by
      rw [ae_all_iff]; intro i
      have h_in₁ : (hf_lp i).toLp (f i) ∈ lpSelections 𝒜 P p G₁ := by
        refine ⟨(hf_sm i).aestronglyMeasurable.congr (hf_lp i).coeFn_toLp.symm, ?_⟩
        filter_upwards [(hf_lp i).coeFn_toLp] with ω hω; rw [hω]; exact hf_mem i ω
      have h_in₂ := h12 h_in₁
      filter_upwards [(hf_lp i).coeFn_toLp, h_in₂.2] with ω hω hm; rwa [← hω]
    filter_upwards [hall] with ω hω
    rw [hf_dense ω]
    exact (hG₂.1 ω).2.closure_subset_iff.mpr (range_subset_iff.mpr hω)
  filter_upwards [hsub hF₁ hF₂ hne₁ heq.subset, hsub hF₂ hF₁ hne₂ heq.symm.subset] with ω h12 h21
  exact Subset.antisymm h12 h21

end HiaiUmegakiAndCastaing

end MeasureTheory
