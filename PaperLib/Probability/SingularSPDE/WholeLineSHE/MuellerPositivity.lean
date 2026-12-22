module

public import PaperLib.Probability.SingularSPDE.WholeLineSHE.Defs
public import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshIntegral

import PaperLib.Probability.SingularSPDE.WholeLineSHE.HeatEstimates
import PaperLib.Probability.SingularSPDE.WholeLineSHE.HeatSpreading
import PaperLib.Probability.SingularSPDE.WholeLineSHE.MildComparison
import PaperLib.Probability.SingularSPDE.WholeLineSHE.MildExistence
import PaperLib.Probability.SingularSPDE.WholeLineSHE.MildSemiflow
import PaperLib.Probability.SingularSPDE.WholeLineSHE.MildToMartingale
import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshShift
import PaperLib.Probability.SingularSPDE.WholeLineSHE.WholeLineMartingale

/-!
# Mueller's Strict Positivity Theorem for Whole-Line SHE

This module proves Mueller's (1991) strict positivity theorem for the 1D whole-line multiplicative
stochastic heat equation with continuous, sub-exponential, nonnegative, nontrivial initial datum
$z_0 \ge 0$, $z_0 \not\equiv 0$:
* `measurableSet_isStrictPositivePath`: measurability of the set of strictly positive paths in
  $C((0, T], C(\mathbb{R}))$ (reused by narrow-wedge positivity).
* `wholeLineMildShe_strict_positivity`: every mild Itô–Walsh solution $Z$ on $[0, T]$ satisfies
  $Z_t(x) > 0$ simultaneously for all $(t, x) \in (0, T] \times \mathbb{R}$, almost surely.
* `wholeLineSheMartingale_strict_positivity`: transfer to arbitrary solutions of the
  Bertini–Giacomin martingale problem via path-law uniqueness.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Measurability of the Strictly Positive Path Set -/

section Measurability

/-- The set of everywhere strictly positive paths $F \in C((0, T], C(\mathbb{R}))$ is Borel
measurable. -/
public lemma measurableSet_isStrictPositivePath {T : ℝ} (hT : 0 < T) :
    MeasurableSet {F : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) | IsStrictPositivePath F} := by
  have heq_set : {F : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) | IsStrictPositivePath F} =
      {F : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) | ∀ (t : Ioc (0 : ℝ) T) (x : ℝ), 0 < F t x} := by
    ext F; exact isStrictPositivePath_iff_forall_pos F
  rw [heq_set]
  let A : ℕ → Set (Ioc (0 : ℝ) T) := fun k ↦
    Set.range (fun s : Icc (T / (k + 1 : ℝ)) T ↦
      (⟨s.val, ⟨(div_pos hT (by positivity)).trans_le s.property.1, s.property.2⟩⟩ : Ioc (0 : ℝ) T))
  have hA_cpt : ∀ k, IsCompact (A k) := fun k ↦ isCompact_range (by fun_prop)
  have hA_cov : ⋃ k, A k = univ := by
    refine eq_univ_iff_forall.mpr fun t ↦ mem_iUnion.mpr ?_
    obtain ⟨k, hk⟩ := exists_nat_gt (T / t.val)
    refine ⟨k, ⟨t.val, ?_, t.property.2⟩, Subtype.ext rfl⟩
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
    have h1 := (div_lt_iff₀ t.property.1).mp (hk.trans (lt_add_one (k : ℝ)))
    linarith
  let K : ℕ × ℕ → Set (Ioc (0 : ℝ) T × ℝ) := fun kj ↦
    A kj.1 ×ˢ Icc (-(kj.2 + 1 : ℝ)) (kj.2 + 1)
  have hK_meas : ∀ kj,
      MeasurableSet {F : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) | ∀ p ∈ K kj, 0 < F p.1 p.2} := fun kj ↦ by
    rcases (K kj).eq_empty_or_nonempty with h_emp | h_ne
    · simp [h_emp]
    · obtain ⟨Q, hQ_cnt, hQ_dense⟩ := TopologicalSpace.exists_countable_dense (K kj)
      have heq : {F : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) | ∀ p ∈ K kj, 0 < F p.1 p.2} =
          ⋃ m : ℕ, ⋂ q ∈ Q, {F : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) |
            ((m : ℝ) + 1)⁻¹ ≤ F q.val.1 q.val.2} := by
        ext F; simp only [mem_ofPred, mem_iUnion, mem_iInter]; constructor
        · intro hF
          obtain ⟨p₀, hp₀, hmin⟩ := ((hA_cpt kj.1).prod isCompact_Icc).exists_isMinOn
            h_ne F.uncurry.continuous.continuousOn
          obtain ⟨m, hm⟩ := exists_nat_gt (F p₀.1 p₀.2)⁻¹
          exact ⟨m, fun q _ ↦ ((inv_le_comm₀ (by positivity) (hF p₀ hp₀)).mpr
            (hm.le.trans (by linarith))).trans (hmin q.property)⟩
        · rintro ⟨m, hm⟩ p hp
          have hcl : IsClosed {q : K kj | ((m : ℝ) + 1)⁻¹ ≤ F q.val.1 q.val.2} :=
            isClosed_le continuous_const (F.uncurry.continuous.comp continuous_subtypeVal)
          have hall : (⟨p, hp⟩ : K kj) ∈ closure Q := by rw [hQ_dense.closure_eq]; trivial
          exact (show 0 < ((m : ℝ) + 1)⁻¹ by positivity).trans_le
            (hcl.closure_subset_iff.mpr (fun q hq ↦ hm q hq) hall)
      rw [heq]; refine MeasurableSet.iUnion fun m ↦ MeasurableSet.biInter hQ_cnt fun q _ ↦ ?_
      exact (isClosed_le continuous_const
        ((continuous_eval_const q.val.2).comp (continuous_eval_const q.val.1))).measurableSet
  have hcov : {F : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) | ∀ (t : Ioc (0 : ℝ) T) (x : ℝ), 0 < F t x} =
      ⋂ kj : ℕ × ℕ, {F : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) | ∀ p ∈ K kj, 0 < F p.1 p.2} := by
    ext F; simp only [mem_ofPred_eq, mem_iInter]
    refine ⟨fun hF _ p _ ↦ hF p.1 p.2, fun hF t x ↦ ?_⟩
    obtain ⟨k, hk⟩ := mem_iUnion.mp (hA_cov ▸ mem_univ t)
    obtain ⟨j, hj⟩ := exists_nat_gt |x|
    exact hF (k, j) (t, x) ⟨hk, abs_le.mp (hj.le.trans (by linarith))⟩
  rw [hcov]; exact MeasurableSet.iInter hK_meas

end Measurability

/-! ### 2. Single-Step Propagation Lemma -/

section SingleStep

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

private lemma mueller_single_step {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {α lam Δ B x₀ R m : ℝ} (hα : 0 < α) (hΔ : 0 < Δ) (hB : 0 ≤ B)
    (hR : √(α * Δ) ≤ R) (hm : 0 < m)
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ Δ W J)
    (hB_ex : ∀ {z₀ : C(ℝ, ℝ)}, (∀ x : ℝ, |z₀ x| ≤ 1) →
      ∃ U : Ω → C(Icc (0 : ℝ) Δ, C(ℝ, ℝ)),
        IsWholeLineMildSheSolution μ ℱ Δ J α lam z₀ U ∧
        ∀ (t : Icc (0 : ℝ) Δ) (x : ℝ),
          MemLp (fun om ↦ U om t x) ((2 * 7 : ℕ) : ℝ≥0∞) μ ∧
            ∫ om, (U om t x) ^ (2 * 7) ∂μ ≤ B)
    {Z : Ω → C(Icc (0 : ℝ) Δ, C(ℝ, ℝ))}
    (hZ : IsRandomInitMildSheSolution μ ℱ Δ J α lam Z)
    (hZ_nn : ∀ᵐ om ∂μ, ∀ (s : Icc (0 : ℝ) Δ) (x : ℝ), 0 ≤ Z om s x) :
    let δ := √(α * Δ)
    let c := muellerSpreadConst
    let F_in : Set Ω := {om | ∀ x : ℝ, m * trapFun x₀ R δ x ≤ Z om ⟨0, ⟨le_rfl, hΔ.le⟩⟩ x}
    let F_out : Set Ω :=
      {om | ∀ x : ℝ, (m * (c / 2)) * trapFun x₀ (R + δ) δ x ≤ Z om ⟨Δ, ⟨hΔ.le, le_rfl⟩⟩ x}
    let Pos : Set Ω :=
      {om | ∀ (s : Icc (0 : ℝ) Δ), ∀ x ∈ Icc (x₀ - R) (x₀ + R), 0 < Z om s x}
    μ (F_in \ (F_out ∩ Pos)) ≤
      ENNReal.ofReal ((2 * (R + 2 * δ) + 3) * (1 / Δ + 1) *
        muellerBoxConst α lam B (c / 2) * (√Δ * Δ ^ 3)) := by
  intro δ c F_in F_out Pos
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (mul_pos hα hΔ)
  have hc_pos : 0 < c := muellerSpreadConst_pos
  have hc2_pos : 0 < c / 2 := half_pos hc_pos
  have hS_nn : 0 ≤ R + 2 * δ := by linarith
  let ψ : C(ℝ, ℝ) := trapFun x₀ R δ
  -- Construct an ℱ 0-measurable version E of F_in via dense rationals
  have had : ∀ q : ℚ, ∃ Y : Ω → ℝ, Measurable[ℱ 0] Y ∧
      (fun om ↦ Z om ⟨0, ⟨le_rfl, hΔ.le⟩⟩ (q : ℝ)) =ᵐ[μ] Y :=
    fun q ↦ hZ.adapted ⟨0, ⟨le_rfl, hΔ.le⟩⟩ (q : ℝ)
  choose Yq hYq_m hYq_ae using had
  let E : Set Ω := ⋂ q : ℚ, {om | m * ψ (q : ℝ) ≤ Yq q om}
  have hE_meas : MeasurableSet[ℱ 0] E :=
    MeasurableSet.iInter fun q ↦ measurableSet_le measurable_const (hYq_m q)
  have hQ_ae : ∀ᵐ om ∂μ, ∀ q : ℚ, Z om ⟨0, ⟨le_rfl, hΔ.le⟩⟩ (q : ℝ) = Yq q om :=
    ae_all_iff.mpr hYq_ae
  have hE_iff_ae : ∀ᵐ om ∂μ, om ∈ E ↔ om ∈ F_in := by
    filter_upwards [hQ_ae] with om hom
    constructor
    · intro hE x
      have hcl : IsClosed {y : ℝ | m * ψ y ≤ Z om ⟨0, ⟨le_rfl, hΔ.le⟩⟩ y} :=
        isClosed_le (continuous_const.mul ψ.continuous) (Z om ⟨0, ⟨le_rfl, hΔ.le⟩⟩).continuous
      have hsub : range ((↑) : ℚ → ℝ) ⊆ {y : ℝ | m * ψ y ≤ Z om ⟨0, ⟨le_rfl, hΔ.le⟩⟩ y} := by
        rintro _ ⟨q, rfl⟩
        have h1 : m * ψ (q : ℝ) ≤ Yq q om := mem_iInter.mp hE q
        rwa [← hom q] at h1
      have hx : x ∈ closure (range ((↑) : ℚ → ℝ)) := by
        rw [Rat.denseRange_cast.closure_eq]; trivial
      exact hcl.closure_subset_iff.mpr hsub hx
    · intro hFin
      exact mem_iInter.mpr fun q ↦ by
        change m * ψ (q : ℝ) ≤ Yq q om
        rw [← hom q]; exact hFin (q : ℝ)
  -- Construct comparison solution U from trapezoid ψ with uniform L¹⁴ bound B
  obtain ⟨U, hU, hU14⟩ := hB_ex (z₀ := ψ) (abs_trapFun_le_one x₀ R δ)
  have hU_nn : ∀ᵐ om ∂μ, ∀ (s : Icc (0 : ℝ) Δ) (x : ℝ), 0 ≤ U om s x :=
    wholeLineMildShe_nonneg hα hΔ hJ (trapFun_nonneg x₀ R δ) hU
  -- Multiply U by the bounded ℱ 0-measurable indicator Y = m * 1_E
  let Yind : Ω → ℝ := E.indicator (fun _ ↦ m)
  have hYind_m : Measurable[ℱ 0] Yind := measurable_const.indicator hE_meas
  have hYind_bd : ∀ om, |Yind om| ≤ m := fun om ↦ by
    by_cases h : om ∈ E
    · rw [show Yind om = m from indicator_of_mem h _, abs_of_pos hm]
    · rw [show Yind om = 0 from indicator_of_notMem h _, abs_zero]; exact hm.le
  have hYU := hU.toRandomInit.mul_bdd_F0 hJ hYind_m hYind_bd
  have hinit_le : ∀ y : ℝ, ∀ᵐ om ∂μ,
      (Yind om • U om) ⟨0, ⟨le_rfl, hΔ.le⟩⟩ y ≤ Z om ⟨0, ⟨le_rfl, hΔ.le⟩⟩ y := fun y ↦ by
    filter_upwards [hE_iff_ae, hZ_nn] with om hiff hnn
    change Yind om * U om ⟨0, ⟨le_rfl, hΔ.le⟩⟩ y ≤ Z om ⟨0, ⟨le_rfl, hΔ.le⟩⟩ y
    rw [hU.init ⟨le_rfl, hΔ.le⟩ om y]
    by_cases hE : om ∈ E
    · rw [show Yind om = m from indicator_of_mem hE _]
      exact (hiff.mp hE) y
    · rw [show Yind om = 0 from indicator_of_notMem hE _, zero_mul]
      exact hnn ⟨0, ⟨le_rfl, hΔ.le⟩⟩ y
  have hcomp : ∀ᵐ om ∂μ, ∀ (s : Icc (0 : ℝ) Δ) (x : ℝ),
      Yind om * U om s x ≤ Z om s x :=
    randomInitMildShe_comparison hα hΔ hJ hYU hZ hinit_le
  -- Bound the bad fluctuation event for U over [0, Δ] × [x₀ - (R + 2δ), x₀ + (R + 2δ)]
  let Bad : Set Ω :=
    {om | ∃ (s : Icc (0 : ℝ) Δ), ∃ x ∈ Icc (x₀ - (R + 2 * δ)) (x₀ + (R + 2 * δ)),
      c / 2 ≤ |U om s x - lineHeatPropagatorPath α Δ ψ s x|}
  have hBad_le : μ Bad ≤ ENNReal.ofReal ((2 * (R + 2 * δ) + 3) * (1 / Δ + 1) *
      muellerBoxConst α lam B (c / 2) * (√Δ * Δ ^ 3)) :=
    stochConv_interval_bad_measure_le hα hΔ hB hc2_pos hJ (hasSubexpGrowth_trapFun x₀ R δ)
      hU hU14 x₀ hS_nn
  -- Show F_in \ (F_out ∩ Pos) is a.e. contained in Bad
  have hsub_ae : ∀ᵐ om ∂μ, om ∉ (F_in \ (F_out ∩ Pos)) \ Bad := by
    filter_upwards [hE_iff_ae, hcomp, hU_nn, hZ_nn] with om hiff hle _ hZnn hmem
    rcases hmem with ⟨⟨hFin, hnot⟩, hnotBad⟩
    have hE : om ∈ E := hiff.mpr hFin
    have hYeq : Yind om = m := indicator_of_mem hE _
    have hgood : ∀ (s : Icc (0 : ℝ) Δ), ∀ x ∈ Icc (x₀ - (R + 2 * δ)) (x₀ + (R + 2 * δ)),
        |U om s x - lineHeatPropagatorPath α Δ ψ s x| < c / 2 := by
      intro s x hx
      by_contra hge
      exact hnotBad ⟨s, x, hx, le_of_not_gt hge⟩
    have hPos : om ∈ Pos := by
      intro s x hx
      have hx' : |x - x₀| ≤ R := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hx_big : x ∈ Icc (x₀ - (R + 2 * δ)) (x₀ + (R + 2 * δ)) :=
        ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hP := lineHeatPropagatorPath_trapFun_ge_interior hα hδ_pos hR s hx'
      have hfl := hgood s x hx_big
      have hU_gt : c / 2 < U om s x := by
        linarith [(abs_lt.mp hfl).1]
      have hZ_ge : m * U om s x ≤ Z om s x := by
        have := hle s x; rwa [hYeq] at this
      have : 0 < m * (c / 2) := mul_pos hm hc2_pos
      have : m * (c / 2) < m * U om s x := mul_lt_mul_of_pos_left hU_gt hm
      linarith
    have hOut : om ∈ F_out := by
      intro x
      by_cases hx : |x - x₀| ≤ R + 2 * δ
      · have hx_big : x ∈ Icc (x₀ - (R + 2 * δ)) (x₀ + (R + 2 * δ)) :=
          ⟨by linarith [(abs_le.mp hx).1], by linarith [(abs_le.mp hx).2]⟩
        have hP := lineHeatPropagatorPath_trapFun_ge_end hα hΔ hδ_pos hR hx
        have hfl := hgood ⟨Δ, ⟨hΔ.le, le_rfl⟩⟩ x hx_big
        have hU_ge : c / 2 ≤ U om ⟨Δ, ⟨hΔ.le, le_rfl⟩⟩ x := by
          linarith [(abs_lt.mp hfl).1]
        have hZ_ge : m * U om ⟨Δ, ⟨hΔ.le, le_rfl⟩⟩ x ≤ Z om ⟨Δ, ⟨hΔ.le, le_rfl⟩⟩ x := by
          have := hle ⟨Δ, ⟨hΔ.le, le_rfl⟩⟩ x; rwa [hYeq] at this
        calc (m * (c / 2)) * trapFun x₀ (R + δ) δ x
            ≤ (m * (c / 2)) * 1 := mul_le_mul_of_nonneg_left (trapFun_le_one _ _ _ _)
              (mul_nonneg hm.le hc2_pos.le)
          _ = m * (c / 2) := mul_one _
          _ ≤ m * U om ⟨Δ, ⟨hΔ.le, le_rfl⟩⟩ x := mul_le_mul_of_nonneg_left hU_ge hm.le
          _ ≤ Z om ⟨Δ, ⟨hΔ.le, le_rfl⟩⟩ x := hZ_ge
      · have hgt : R + δ + δ ≤ |x - x₀| := by linarith [not_le.mp hx]
        rw [trapFun_eq_zero hδ_pos hgt, mul_zero]
        exact hZnn ⟨Δ, ⟨hΔ.le, le_rfl⟩⟩ x
    exact hnot ⟨hOut, hPos⟩
  have hnull : μ ((F_in \ (F_out ∩ Pos)) \ Bad) = 0 := by
    rw [ae_iff] at hsub_ae
    have hset : {a : Ω | ¬ a ∉ (F_in \ (F_out ∩ Pos)) \ Bad} = (F_in \ (F_out ∩ Pos)) \ Bad := by
      ext om; simp only [mem_ofPred_eq, not_not]
    rwa [hset] at hsub_ae
  calc μ (F_in \ (F_out ∩ Pos))
      ≤ μ (((F_in \ (F_out ∩ Pos)) \ Bad) ∪ Bad) := measure_mono fun om h ↦ by
        by_cases h2 : om ∈ Bad
        · exact Or.inr h2
        · exact Or.inl ⟨h, h2⟩
    _ ≤ μ ((F_in \ (F_out ∩ Pos)) \ Bad) + μ Bad := measure_union_le _ _
    _ = μ Bad := by rw [hnull, zero_add]
    _ ≤ _ := hBad_le

end SingleStep

/-! ### 3. Multi-Step Induction and Mueller's Whole-Line Strict Positivity Theorem -/

section StrictPositivity

private lemma union_step_induction {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    (F Pos : ℕ → Set Ω) (b : ℕ → ℝ≥0∞)
    (hF0 : F 0 = univ)
    (hstep : ∀ k, k < n → μ (F k \ (F (k + 1) ∩ Pos k)) ≤ b k) :
    ∀ j ≤ n, μ (univ \ (F j ∩ ⋂ k ∈ Finset.range j, Pos k)) ≤ ∑ k ∈ Finset.range j, b k := by
  intro j hj
  induction j with
  | zero =>
    simp [hF0]
  | succ j ih =>
    have hj_lt : j < n := Nat.lt_of_succ_le hj
    let Gj : Set Ω := F j ∩ ⋂ k ∈ Finset.range j, Pos k
    let Gj1 : Set Ω := F (j + 1) ∩ ⋂ k ∈ Finset.range (j + 1), Pos k
    have hsub : univ \ Gj1 ⊆ (univ \ Gj) ∪ (F j \ (F (j + 1) ∩ Pos j)) := by
      intro om hom
      by_cases hG : om ∈ Gj
      · refine Or.inr ⟨hG.1, fun ⟨hFj1, hPj⟩ ↦ hom.2 ⟨hFj1, ?_⟩⟩
        refine mem_iInter₂.mpr fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
        · exact mem_iInter₂.mp hG.2 k (Finset.mem_range.mpr hlt)
        · exact hPj
      · exact Or.inl ⟨trivial, hG⟩
    calc μ (univ \ Gj1)
        ≤ μ ((univ \ Gj) ∪ (F j \ (F (j + 1) ∩ Pos j))) := measure_mono hsub
      _ ≤ μ (univ \ Gj) + μ (F j \ (F (j + 1) ∩ Pos j)) := measure_union_le _ _
      _ ≤ (∑ k ∈ Finset.range j, b k) + b j :=
          add_le_add (ih hj_lt.le) (hstep j hj_lt)
      _ = ∑ k ∈ Finset.range (j + 1), b k := (Finset.sum_range_succ b j).symm

/-- On any compact box $[t_0, T] \times [-L, L]$ with $0 < t_0 \le T$ and $L > 0$, a whole-line
mild SHE solution from nontrivial nonnegative sub-exponential initial data is almost surely
strictly positive. -/
private lemma wholeLineMildShe_pos_on_box.{u} {Ω : Type u} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T α lam : ℝ} (hα : 0 < α) (hT : 0 < T)
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {z₀ : C(ℝ, ℝ)} (hz₀_nn : ∀ x : ℝ, 0 ≤ z₀ x) {x₀ : ℝ} (hx₀ : 0 < z₀ x₀)
    {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ : IsWholeLineMildSheSolution μ ℱ T J α lam z₀ Z)
    {t₀ L : ℝ} (ht₀ : 0 < t₀) (hL : 0 < L) :
    μ {om | ∃ t : Icc (0 : ℝ) T, t₀ ≤ t.val ∧ ∃ x ∈ Icc (-L) L, Z om t x ≤ 0} = 0 := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  -- From continuity of z₀ at x₀, find a > 0, r > 0 with z₀ ≥ a on [x₀ - r, x₀ + r]
  let a : ℝ := z₀ x₀ / 2
  have ha_pos : 0 < a := half_pos hx₀
  obtain ⟨r, hr_pos, hr_bd⟩ := Metric.continuousAt_iff.mp z₀.continuous.continuousAt a ha_pos
  have hz₀_ge_a : ∀ x : ℝ, |x - x₀| ≤ r / 2 → a ≤ z₀ x := fun x hx ↦ by
    have hlt : dist x x₀ < r := by
      rw [Real.dist_eq]; linarith
    have h1 := hr_bd hlt
    rw [Real.dist_eq] at h1
    have ha_eq : a = z₀ x₀ / 2 := rfl
    linarith [(abs_lt.mp h1).1, ha_eq]
  let r₀ : ℝ := r / 2
  have hr₀_pos : 0 < r₀ := half_pos hr_pos
  -- Uniform L¹⁴ bound constant B independent of Δ ≤ T
  obtain ⟨B, hB, hB_all⟩ := exists_wholeLineMildShe_bdd_const.{u} (lam := lam) hα hT
  have hZ_nn : ∀ᵐ om ∂μ, ∀ (t : Icc (0 : ℝ) T) (x : ℝ), 0 ≤ Z om t x :=
    wholeLineMildShe_nonneg hα hT hJ hz₀_nn hZ
  let c : ℝ := muellerSpreadConst
  have hc2_pos : 0 < c / 2 := half_pos muellerSpreadConst_pos
  let Cbox : ℝ := muellerBoxConst α lam B (c / 2)
  have hCbox_nn : 0 ≤ Cbox := muellerBoxConst_nonneg hα hB hc2_pos
  let Ctot : ℝ := (r₀ + 6 * √(α * T) + 3) * (1 / T + 1) * Cbox * (√T * T ^ 3)
  have hCtot_nn : 0 ≤ Ctot := by positivity
  let BadBox : Set Ω :=
    {om | ∃ t : Icc (0 : ℝ) T, t₀ ≤ t.val ∧ ∃ x ∈ Icc (-L) L, Z om t x ≤ 0}
  -- Show μ BadBox ≤ ENNReal.ofReal (Ctot / n) for all sufficiently large n
  have hbound_n : ∀ n : ℕ, 1 ≤ n →
      4 * α * T / r₀ ^ 2 ≤ (n : ℝ) →
      2 * T / t₀ ≤ (n : ℝ) →
      (2 * (|x₀| + L) / t₀) ^ 2 * T / α ≤ (n : ℝ) →
      μ BadBox ≤ ENNReal.ofReal (Ctot / (n : ℝ)) := by
    intro n hn1 hn_r hn_t hn_L
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    let Δ : ℝ := T / (n : ℝ)
    have hΔ_pos : 0 < Δ := div_pos hT hn_pos
    have hΔ_le : Δ ≤ T := div_le_self hT.le (by exact_mod_cast hn1)
    let δ : ℝ := √(α * Δ)
    have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (mul_pos hα hΔ_pos)
    have hδ_le_r₀ : δ ≤ r₀ / 2 := by
      have hsq : α * Δ ≤ (r₀ / 2) ^ 2 := by
        dsimp only [Δ]
        have h1 : 4 * α * T ≤ (n : ℝ) * r₀ ^ 2 := (div_le_iff₀ (sq_pos_of_pos hr₀_pos)).mp hn_r
        rw [show α * (T / (n : ℝ)) = α * T / (n : ℝ) by ring, div_le_iff₀ hn_pos]
        linarith
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
    have hΔ_le_t₀ : Δ ≤ t₀ / 2 := by
      dsimp only [Δ]
      rw [div_le_iff₀ hn_pos]
      have h1 : 2 * T ≤ (n : ℝ) * t₀ := (div_le_iff₀ ht₀).mp hn_t
      linarith
    -- Grid times, radii, and amplitudes for k ≤ n
    let tk : ℕ → ℝ := fun k ↦ (k : ℝ) * Δ
    let Rk : ℕ → ℝ := fun k ↦ r₀ / 2 + (k : ℝ) * δ
    let mk : ℕ → ℝ := fun k ↦ a * (c / 2) ^ k
    have htk_le : ∀ {k : ℕ}, k ≤ n → tk k ≤ T := fun {k} hk ↦ by
      dsimp only [tk, Δ]
      have hkn : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk
      calc (k : ℝ) * (T / (n : ℝ)) ≤ (n : ℝ) * (T / (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hkn hΔ_pos.le
        _ = T := mul_div_cancel₀ T hn_pos.ne'
    let tidx : ∀ k : ℕ, k ≤ n → Icc (0 : ℝ) T := fun k hk ↦
      ⟨tk k, mul_nonneg (Nat.cast_nonneg k) hΔ_pos.le, htk_le hk⟩
    let F : ℕ → Set Ω := fun k ↦
      if hk : k ≤ n then
        {om | ∀ x : ℝ, mk k * trapFun x₀ (Rk k) δ x ≤ Z om (tidx k hk) x}
      else univ
    let Pos : ℕ → Set Ω := fun k ↦
      if hk : k < n then
        {om | ∀ (s : Icc (0 : ℝ) Δ), ∀ x ∈ Icc (x₀ - Rk k) (x₀ + Rk k),
          0 < Z om ⟨tk k + s.val,
            by linarith [mul_nonneg (Nat.cast_nonneg k) hΔ_pos.le, s.property.1],
            by have h1 : tk k + s.val ≤ tk (k + 1) := by
                 dsimp only [tk]; push_cast; linarith [s.property.2]
               exact h1.trans (htk_le hk)⟩ x}
      else univ
    have hF0 : F 0 = univ := by
      ext om
      simp only [F, dite_eq_left (Nat.zero_le n), mem_ofPred_eq, mem_univ, iff_true]
      intro x
      have ht0 : tidx 0 (Nat.zero_le n) = ⟨0, ⟨le_rfl, hT.le⟩⟩ :=
        Subtype.ext (by simp [tidx, tk])
      rw [ht0, hZ.init ⟨le_rfl, hT.le⟩ om x]
      dsimp only [mk, Rk]
      rw [pow_zero, mul_one, Nat.cast_zero, zero_mul, add_zero]
      by_cases hx : |x - x₀| ≤ r₀ / 2 + δ
      · have hxr : |x - x₀| ≤ r₀ := by linarith
        calc a * trapFun x₀ (r₀ / 2) δ x ≤ a * 1 :=
              mul_le_mul_of_nonneg_left (trapFun_le_one _ _ _ _) ha_pos.le
          _ = a := mul_one a
          _ ≤ z₀ x := hz₀_ge_a x hxr
      · rw [trapFun_eq_zero hδ_pos (le_of_not_ge hx), mul_zero]
        exact hz₀_nn x
    have hstep_bd : ∀ k < n,
        (2 * (Rk k + 2 * δ) + 3) * (1 / Δ + 1) * Cbox * (√Δ * Δ ^ 3) ≤
          Ctot / (n : ℝ) / (n : ℝ) := by
      intro k hk
      have hkn : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk.le
      have hsqn_ge1 : (1 : ℝ) ≤ √(n : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn1)
      have hδ_eq : δ = √(α * T) / √(n : ℝ) := by
        dsimp only [δ, Δ]
        rw [show α * (T / (n : ℝ)) = (α * T) / (n : ℝ) by ring, Real.sqrt_div (by positivity)]
      have hRk_le : 2 * (Rk k + 2 * δ) + 3 ≤ (r₀ + 6 * √(α * T) + 3) * √(n : ℝ) := by
        have hkδ : (k : ℝ) * δ ≤ √(α * T) * √(n : ℝ) := by
          rw [hδ_eq]
          calc (k : ℝ) * (√(α * T) / √(n : ℝ))
              ≤ (n : ℝ) * (√(α * T) / √(n : ℝ)) := mul_le_mul_of_nonneg_right hkn (by positivity)
            _ = √(α * T) * ((n : ℝ) / √(n : ℝ)) := by ring
            _ = √(α * T) * √(n : ℝ) := by
                congr 1; field_simp [(Real.sqrt_pos.mpr hn_pos).ne']
                exact (Real.sq_sqrt hn_pos.le).symm
        have hδ_le : δ ≤ √(α * T) * √(n : ℝ) := by
          rw [hδ_eq]
          have h1 : √(α * T) / √(n : ℝ) ≤ √(α * T) := div_le_self (Real.sqrt_nonneg _) hsqn_ge1
          exact h1.trans (le_mul_of_one_le_right (Real.sqrt_nonneg _) hsqn_ge1)
        have hr_le : r₀ + 3 ≤ (r₀ + 3) * √(n : ℝ) :=
          le_mul_of_one_le_right (by linarith) hsqn_ge1
        dsimp only [Rk]; linarith
      have hinvΔ_le : 1 / Δ + 1 ≤ (1 / T + 1) * (n : ℝ) := by
        dsimp only [Δ]
        rw [one_div_div]
        have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        have heq : (n : ℝ) / T = (1 / T) * (n : ℝ) := by ring
        linarith
      have hΔpow : √Δ * Δ ^ 3 = (√T * T ^ 3) / (√(n : ℝ) * (n : ℝ) ^ 3) := by
        dsimp only [Δ]
        rw [Real.sqrt_div hT.le, div_pow]
        ring
      have hprod_le : (2 * (Rk k + 2 * δ) + 3) * (1 / Δ + 1) ≤
          (r₀ + 6 * √(α * T) + 3) * (1 / T + 1) * (√(n : ℝ) * (n : ℝ)) := by
        calc (2 * (Rk k + 2 * δ) + 3) * (1 / Δ + 1)
            ≤ ((r₀ + 6 * √(α * T) + 3) * √(n : ℝ)) * ((1 / T + 1) * (n : ℝ)) :=
              mul_le_mul hRk_le hinvΔ_le (by positivity) (by positivity)
          _ = (r₀ + 6 * √(α * T) + 3) * (1 / T + 1) * (√(n : ℝ) * (n : ℝ)) := by ring
      calc (2 * (Rk k + 2 * δ) + 3) * (1 / Δ + 1) * Cbox * (√Δ * Δ ^ 3)
          ≤ ((r₀ + 6 * √(α * T) + 3) * (1 / T + 1) * (√(n : ℝ) * (n : ℝ))) * Cbox *
              (√Δ * Δ ^ 3) := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hprod_le hCbox_nn) (by positivity)
        _ = Ctot / (n : ℝ) / (n : ℝ) := by
            rw [hΔpow]; dsimp only [Ctot]
            have hsn : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
            field_simp [hn_pos.ne', hsn]
    have hstep : ∀ k < n,
        μ (F k \ (F (k + 1) ∩ Pos k)) ≤ ENNReal.ofReal (Ctot / (n : ℝ) / (n : ℝ)) := by
      intro k hk
      have hR_ge : √(α * Δ) ≤ Rk k := by
        dsimp only [Rk]
        have : 0 ≤ (k : ℝ) * δ := mul_nonneg (Nat.cast_nonneg k) hδ_pos.le
        linarith
      have hmk_pos : 0 < mk k := by dsimp only [mk]; positivity
      have hmk_succ : mk k * (c / 2) = mk (k + 1) := by dsimp only [mk]; ring
      have hRk_succ : Rk k + δ = Rk (k + 1) := by dsimp only [Rk]; push_cast; ring
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · -- Case k = 0: restrict Z directly to [0, Δ]
        have hJr : IsLineWalshIntegralFor μ ℱ Δ W J := hJ.restrict hΔ_le
        have hZr := hZ.toRandomInit.restrict hα hΔ_le hJ
        have hZr_nn : ∀ᵐ om ∂μ, ∀ (s : Icc (0 : ℝ) Δ) (x : ℝ),
            0 ≤ restrictPathIcc hΔ_le (Z om) s x :=
          hZ_nn.mono fun om hom s x ↦ hom ⟨s.val, s.property.1, s.property.2.trans hΔ_le⟩ x
        have hms := mueller_single_step (x₀ := x₀) hα hΔ_pos hB hR_ge hmk_pos hJr
          (fun {z} hz ↦ hB_all hΔ_pos hΔ_le hJr hz) hZr hZr_nn
        have hEq_in : F 0 = {om | ∀ x : ℝ, mk 0 * trapFun x₀ (Rk 0) δ x ≤
            restrictPathIcc hΔ_le (Z om) ⟨0, ⟨le_rfl, hΔ_pos.le⟩⟩ x} := by
          ext om; simp only [F, dite_eq_left (Nat.zero_le n), mem_ofPred_eq]
          refine forall_congr' fun x ↦ ?_
          have ht0 : tidx 0 (Nat.zero_le n) = ⟨0, ⟨le_rfl, hT.le⟩⟩ :=
            Subtype.ext (by simp [tidx, tk])
          rw [ht0]; rfl
        have hEq_out : F 1 = {om | ∀ x : ℝ, (mk 0 * (c / 2)) * trapFun x₀ (Rk 0 + δ) δ x ≤
            restrictPathIcc hΔ_le (Z om) ⟨Δ, ⟨hΔ_pos.le, le_rfl⟩⟩ x} := by
          have hk1 : 1 ≤ n := hk
          ext om; simp only [F, dite_eq_left hk1, mem_ofPred_eq, hmk_succ, hRk_succ]
          refine forall_congr' fun x ↦ ?_
          have ht1 : tidx 1 hk1 = ⟨Δ, ⟨hΔ_pos.le, hΔ_le⟩⟩ :=
            Subtype.ext (by simp [tidx, tk])
          rw [ht1]; rfl
        have hEq_pos : Pos 0 = {om | ∀ (s : Icc (0 : ℝ) Δ), ∀ x ∈ Icc (x₀ - Rk 0) (x₀ + Rk 0),
            0 < restrictPathIcc hΔ_le (Z om) s x} := by
          ext om; simp only [Pos, dite_eq_left hk, mem_ofPred_eq]
          refine forall_congr' fun s ↦ forall_congr' fun x ↦ imp_congr_right fun _ ↦ ?_
          have ht : (⟨tk 0 + s.val,
              by linarith [mul_nonneg (Nat.cast_nonneg 0) hΔ_pos.le, s.property.1],
              by have h1 : tk 0 + s.val ≤ tk 1 := by
                   dsimp only [tk]; push_cast; linarith [s.property.2]
                 exact h1.trans (htk_le hk)⟩ : Icc (0 : ℝ) T) =
              ⟨s.val, s.property.1, s.property.2.trans hΔ_le⟩ := Subtype.ext (by simp [tk])
          rw [ht]; rfl
        rw [hEq_in, hEq_out, hEq_pos]
        exact hms.trans (ENNReal.ofReal_le_ofReal (hstep_bd 0 hk))
      · -- Case 0 < k < n: shift Z forward by t_k ∈ (0, T) and restrict to [0, Δ]
        have htk_pos : 0 < tk k := mul_pos (Nat.cast_pos.mpr hk_pos) hΔ_pos
        have htk_lt : tk k < T := by
          have h1 : tk k + Δ = tk (k + 1) := by dsimp only [tk]; push_cast; ring
          linarith [htk_le hk]
        have htk_Ioo : tk k ∈ Ioo (0 : ℝ) T := ⟨htk_pos, htk_lt⟩
        have hΔ_le_sub : Δ ≤ T - tk k := by
          have h1 : tk k + Δ = tk (k + 1) := by dsimp only [tk]; push_cast; ring
          linarith [htk_le hk]
        have hJs : IsLineWalshIntegralFor μ (shiftFiltration ℱ (tk k)) (T - tk k)
            (shiftWhiteNoise (tk k) W) (shiftWalshIntegral (tk k) J) := hJ.shift_sub htk_pos.le
        have hJr : IsLineWalshIntegralFor μ (shiftFiltration ℱ (tk k)) Δ
            (shiftWhiteNoise (tk k) W) (shiftWalshIntegral (tk k) J) :=
          hJ.shift htk_pos.le (by linarith)
        have hZshift := hZ.toRandomInit.shift hα hT hJ htk_Ioo
        have hZr := hZshift.restrict hα hΔ_le_sub hJs
        let Zk : Ω → C(Icc (0 : ℝ) Δ, C(ℝ, ℝ)) :=
          fun om ↦ restrictPathIcc hΔ_le_sub (shiftPathIcc htk_pos.le (Z om))
        have hZk_app : ∀ (om : Ω) (s : Icc (0 : ℝ) Δ) (x : ℝ),
            Zk om s x = Z om ⟨tk k + s.val, by linarith [htk_pos, s.property.1],
              by linarith [s.property.2]⟩ x := fun om s x ↦ rfl
        have hZr_nn : ∀ᵐ om ∂μ, ∀ (s : Icc (0 : ℝ) Δ) (x : ℝ), 0 ≤ Zk om s x :=
          hZ_nn.mono fun om hom s x ↦ hom _ x
        have hms := mueller_single_step (x₀ := x₀) hα hΔ_pos hB hR_ge hmk_pos hJr
          (fun {z} hz ↦ hB_all hΔ_pos hΔ_le hJr hz) hZr hZr_nn
        have hEq_in : F k = {om | ∀ x : ℝ, mk k * trapFun x₀ (Rk k) δ x ≤
            Zk om ⟨0, ⟨le_rfl, hΔ_pos.le⟩⟩ x} := by
          ext om; simp only [F, dite_eq_left hk.le, mem_ofPred_eq]
          refine forall_congr' fun x ↦ ?_
          rw [hZk_app]
          have hsub : (⟨tk k + 0, by linarith, by linarith⟩ : Icc (0 : ℝ) T) = tidx k hk.le :=
            Subtype.ext (add_zero _)
          rw [hsub]
        have hEq_out : F (k + 1) = {om | ∀ x : ℝ, (mk k * (c / 2)) * trapFun x₀ (Rk k + δ) δ x ≤
            Zk om ⟨Δ, ⟨hΔ_pos.le, le_rfl⟩⟩ x} := by
          have hk1 : k + 1 ≤ n := hk
          ext om; simp only [F, dite_eq_left hk1, mem_ofPred_eq, hmk_succ, hRk_succ]
          refine forall_congr' fun x ↦ ?_
          rw [hZk_app]
          have hsub : (⟨tk k + Δ, by linarith, by linarith⟩ : Icc (0 : ℝ) T) = tidx (k + 1) hk1 :=
            Subtype.ext (by dsimp only [tidx, tk]; push_cast; ring)
          rw [hsub]
        have hEq_pos : Pos k = {om | ∀ (s : Icc (0 : ℝ) Δ), ∀ x ∈ Icc (x₀ - Rk k) (x₀ + Rk k),
            0 < Zk om s x} := by
          ext om; simp only [Pos, dite_eq_left hk, mem_ofPred_eq]
          refine forall_congr' fun s ↦ forall_congr' fun x ↦ imp_congr_right fun _ ↦ ?_
          rw [hZk_app]
        rw [hEq_in, hEq_out, hEq_pos]
        exact hms.trans (ENNReal.ofReal_le_ofReal (hstep_bd k hk))
    have hind := union_step_induction F Pos (fun _ ↦ ENNReal.ofReal (Ctot / (n : ℝ) / (n : ℝ)))
      hF0 hstep n le_rfl
    have hBad_sub : BadBox ⊆ univ \ (F n ∩ ⋂ k ∈ Finset.range n, Pos k) := by
      rintro om ⟨t, ht_ge, x, hx_in, hle0⟩
      refine ⟨trivial, fun hgood ↦ ?_⟩
      -- Choose k < n with t ∈ [tk k, tk (k + 1)]
      let k : ℕ := min (n - 1) ⌊t.val / Δ⌋₊
      have hk_lt : k < n := by
        have : k ≤ n - 1 := min_le_left _ _
        omega
      have hk_lo : tk k ≤ t.val := by
        dsimp only [tk]
        have h1 : (k : ℝ) ≤ t.val / Δ := by
          have : (k : ℝ) ≤ (⌊t.val / Δ⌋₊ : ℝ) := by exact_mod_cast min_le_right (n - 1) ⌊t.val / Δ⌋₊
          exact this.trans (Nat.floor_le (div_nonneg t.property.1 hΔ_pos.le))
        exact (le_div_iff₀ hΔ_pos).mp h1
      have hk_hi : t.val ≤ tk k + Δ := by
        by_cases hfl : ⌊t.val / Δ⌋₊ ≤ n - 1
        · have hk_eq : k = ⌊t.val / Δ⌋₊ := min_eq_right hfl
          rw [hk_eq]
          dsimp only [tk]
          have h1 : t.val / Δ < (⌊t.val / Δ⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (t.val / Δ)
          have h2 := (div_lt_iff₀ hΔ_pos).mp h1
          linarith
        · have hk_eq : k = n - 1 := min_eq_left (by omega)
          have hsum : tk (n - 1) + Δ = T := by
            dsimp only [tk, Δ]
            have h1 : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
              rw [Nat.cast_sub hn1, Nat.cast_one]; ring
            calc ((n - 1 : ℕ) : ℝ) * (T / (n : ℝ)) + T / (n : ℝ)
                = (((n - 1 : ℕ) : ℝ) + 1) * (T / (n : ℝ)) := by ring
              _ = (n : ℝ) * (T / (n : ℝ)) := by rw [h1]
              _ = T := mul_div_cancel₀ T hn_pos.ne'
          rw [hk_eq, hsum]; exact t.property.2
      -- Verify k is large enough that Rk k ≥ |x₀| + L, so x ∈ [x₀ - Rk k, x₀ + Rk k]
      have htk_ge : t₀ / 2 ≤ tk k := by linarith
      have hRk_big : |x₀| + L ≤ Rk k := by
        have h1 : (2 * (|x₀| + L) / t₀) ^ 2 ≤ α / Δ := by
          dsimp only [Δ]
          rw [le_div_iff₀ (div_pos hT hn_pos)]
          have hmul := (div_le_iff₀ hα).mp hn_L
          have hmul2 : (2 * (|x₀| + L) / t₀) ^ 2 * T / (n : ℝ) ≤ α := by
            rw [div_le_iff₀ hn_pos]; linarith
          linarith [show (2 * (|x₀| + L) / t₀) ^ 2 * (T / (n : ℝ)) =
            (2 * (|x₀| + L) / t₀) ^ 2 * T / (n : ℝ) by ring]
        have hsq : 2 * (|x₀| + L) / t₀ ≤ √(α / Δ) := by
          have := Real.sqrt_le_sqrt h1
          rwa [Real.sqrt_sq (by positivity)] at this
        have hkd_eq : (k : ℝ) * δ = tk k * √(α / Δ) := by
          dsimp only [tk, δ]
          have h1 : √(α * Δ) = Δ * √(α / Δ) := by
            rw [Real.sqrt_div hα.le, Real.sqrt_mul hα.le]
            have hsd : √Δ ≠ 0 := (Real.sqrt_pos.mpr hΔ_pos).ne'
            field_simp [hsd]
            rw [Real.sq_sqrt hΔ_pos.le]
          rw [h1]; ring
        have hprod : |x₀| + L ≤ (k : ℝ) * δ := by
          rw [hkd_eq]
          calc |x₀| + L = (t₀ / 2) * (2 * (|x₀| + L) / t₀) := by field_simp [ht₀.ne']
            _ ≤ tk k * √(α / Δ) := mul_le_mul htk_ge hsq (by positivity) (by linarith)
        dsimp only [Rk]; linarith
      have hx_in_Rk : x ∈ Icc (x₀ - Rk k) (x₀ + Rk k) := by
        have hxa : |x| ≤ L := abs_le.mpr hx_in
        have h1 := (abs_le.mp hxa).1
        have h2 := (abs_le.mp hxa).2
        have h3 := le_abs_self x₀
        have h4 := neg_le_abs x₀
        exact ⟨by linarith, by linarith⟩
      have hPos_k := mem_iInter₂.mp hgood.2 k (Finset.mem_range.mpr hk_lt)
      simp only [Pos, dite_eq_left hk_lt, mem_ofPred_eq] at hPos_k
      let s : Icc (0 : ℝ) Δ := ⟨t.val - tk k, sub_nonneg.mpr hk_lo, by linarith⟩
      have hgt0 := hPos_k s x hx_in_Rk
      have hts : (⟨tk k + s.val,
          by linarith [mul_nonneg (Nat.cast_nonneg k) hΔ_pos.le, s.property.1],
          by have h1 : tk k + s.val ≤ tk (k + 1) := by
               dsimp only [tk]; push_cast; linarith [s.property.2]
             exact h1.trans (htk_le hk_lt)⟩ : Icc (0 : ℝ) T) = t :=
        Subtype.ext (by dsimp only [s]; ring)
      rw [hts] at hgt0
      linarith
    calc μ BadBox
        ≤ μ (univ \ (F n ∩ ⋂ k ∈ Finset.range n, Pos k)) := measure_mono hBad_sub
      _ ≤ ∑ _ ∈ Finset.range n, ENNReal.ofReal (Ctot / (n : ℝ) / (n : ℝ)) := hind
      _ = (n : ℝ≥0∞) * ENNReal.ofReal (Ctot / (n : ℝ) / (n : ℝ)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = ENNReal.ofReal ((n : ℝ) * (Ctot / (n : ℝ) / (n : ℝ))) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
      _ = ENNReal.ofReal (Ctot / (n : ℝ)) := by
          congr 1; field_simp [hn_pos.ne']
  -- Send n → ∞ to conclude μ BadBox = 0
  refine le_antisymm ?_ zero_le
  have hzero : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (Ctot / (n : ℝ))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine (ENNReal.continuous_ofReal.tendsto 0).comp ?_
    exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine ge_of_tendsto hzero ?_
  let N₀ : ℕ := max 1 (max ⌈4 * α * T / r₀ ^ 2⌉₊
    (max ⌈2 * T / t₀⌉₊ ⌈(2 * (|x₀| + L) / t₀) ^ 2 * T / α⌉₊))
  rw [eventually_atTop]
  refine ⟨N₀, fun n hn ↦ hbound_n n ?_ ?_ ?_ ?_⟩
  · exact le_trans (le_max_left _ _) hn
  · exact (Nat.le_ceil _).trans (by
      exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn)
  · exact (Nat.le_ceil _).trans (by
      exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
        (le_max_right _ _))) hn)
  · exact (Nat.le_ceil _).trans (by
      exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_max_right _ _))) hn)

/-- **Mueller's strict positivity theorem for whole-line mild SHE solutions**: for any continuous
nonnegative nontrivial initial datum $z_0 \ge 0$ with $z_0(x_0) > 0$, any mild Itô–Walsh solution
$Z$ on $[0, T]$ satisfies $Z_t(x) > 0$ for all $(t, x) \in (0, T] \times \mathbb{R}$, almost surely.
-/
public theorem wholeLineMildShe_strict_positivity.{u} {Ω : Type u} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T α lam : ℝ} (hα : 0 < α) (hT : 0 < T)
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {z₀ : C(ℝ, ℝ)} (hz₀_nn : ∀ x : ℝ, 0 ≤ z₀ x) (hz₀_pos : ∃ x₀ : ℝ, 0 < z₀ x₀)
    {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ : IsWholeLineMildSheSolution μ ℱ T J α lam z₀ Z) :
    ∀ᵐ om ∂μ, IsStrictPositivePath (restrictContinuousToPos T (Z om)) := by
  obtain ⟨x₀, hx₀⟩ := hz₀_pos
  let Bad : ℕ × ℕ → Set Ω := fun kj ↦
    {om | ∃ t : Icc (0 : ℝ) T, T / (kj.1 + 1 : ℝ) ≤ t.val ∧
      ∃ x ∈ Icc (-(kj.2 + 1 : ℝ)) (kj.2 + 1 : ℝ), Z om t x ≤ 0}
  have hBad_null : ∀ kj : ℕ × ℕ, μ (Bad kj) = 0 := fun kj ↦
    wholeLineMildShe_pos_on_box hα hT hJ hz₀_nn hx₀ hZ
      (div_pos hT (by positivity)) (by positivity)
  have hall_null : μ (⋃ kj : ℕ × ℕ, Bad kj) = 0 := measure_iUnion_null hBad_null
  have hae : ∀ᵐ om ∂μ, om ∉ ⋃ kj : ℕ × ℕ, Bad kj := by
    rw [ae_iff]
    have hset : {om : Ω | ¬ om ∉ ⋃ kj : ℕ × ℕ, Bad kj} = ⋃ kj : ℕ × ℕ, Bad kj := by
      ext; simp only [mem_ofPred_eq, not_not]
    rwa [hset]
  filter_upwards [hae] with om hom
  rw [isStrictPositivePath_iff_forall_pos]
  intro t x
  change 0 < Z om ⟨t.val, ⟨t.property.1.le, t.property.2⟩⟩ x
  by_contra hle
  have hle' : Z om ⟨t.val, ⟨t.property.1.le, t.property.2⟩⟩ x ≤ 0 := le_of_not_gt hle
  obtain ⟨k, hk⟩ := exists_nat_gt (T / t.val)
  obtain ⟨j, hj⟩ := exists_nat_gt |x|
  refine hom (mem_iUnion.mpr ⟨(k, j), ⟨t.val, ⟨t.property.1.le, t.property.2⟩⟩, ?_, x, ?_, hle'⟩)
  · rw [div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
    have h1 := (div_lt_iff₀ t.property.1).mp (hk.trans (lt_add_one (k : ℝ)))
    linarith
  · exact abs_le.mp (hj.le.trans (by linarith))

/-- **Mueller's strict positivity theorem for whole-line SHE martingale solutions**: transferred
from `wholeLineMildShe_strict_positivity` via `wholeLineSheMartingale_law_unique`. -/
public theorem wholeLineSheMartingale_strict_positivity.{u} {α lam T : ℝ}
    (hα : 0 < α) (hT : 0 < T) {z₀ : C(ℝ, ℝ)} (hz₀ : HasSubexpGrowth z₀)
    (hz₀_nn : ∀ x : ℝ, 0 ≤ z₀ x) (hz₀_pos : ∃ x₀ : ℝ, 0 < z₀ x₀)
    {Ω : Type u} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) (ℱ : Filtration ℝ mΩ)
    (Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ)))
    (hZ : IsWholeLineSheMartingaleSolution μ ℱ T α lam z₀ Z) :
    ∀ᵐ om ∂μ, IsStrictPositivePath (restrictContinuousToPos T (Z om)) := by
  obtain ⟨Ω₀, mΩ₀, μ₀, _, ℱ₀, W₀, J₀, Z₀, hJ₀, hZ₀⟩ :=
    exists_wholeLineMildShe.{u} (lam := lam) hα hT hz₀
  have hlaw : μ.map Z = μ₀.map Z₀ :=
    wholeLineSheMartingale_law_unique hα hT hz₀ hZ (hZ₀.toMartingaleSolution hα hT hJ₀ hz₀)
  let S : Set C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) := {F | IsStrictPositivePath F}
  have hS_meas : MeasurableSet S := measurableSet_isStrictPositivePath hT
  have hpre_meas : MeasurableSet (restrictContinuousToPos T ⁻¹' Sᶜ) :=
    hS_meas.compl.preimage (measurable_restrictContinuousToPos T)
  have h0_ae : ∀ᵐ om ∂μ₀, IsStrictPositivePath (restrictContinuousToPos T (Z₀ om)) :=
    wholeLineMildShe_strict_positivity hα hT hJ₀ hz₀_nn hz₀_pos hZ₀
  have h0_null : μ₀ (Z₀ ⁻¹' (restrictContinuousToPos T ⁻¹' Sᶜ)) = 0 := by
    rw [ae_iff] at h0_ae
    exact h0_ae
  have hZ_null : μ (Z ⁻¹' (restrictContinuousToPos T ⁻¹' Sᶜ)) = 0 := by
    rw [← Measure.map_apply hZ.measurable hpre_meas, hlaw,
      Measure.map_apply hZ₀.measurable hpre_meas, h0_null]
  rw [ae_iff]
  exact hZ_null

end StrictPositivity

end ProbabilityTheory
