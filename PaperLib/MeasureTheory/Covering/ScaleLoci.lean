module

public import PaperLib.MeasureTheory.Geometric.PointwiseDimension
public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.Semicontinuity.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Semicontinuity of Ball Measures and Borel Complexity of Volume-Growth Loci

Joint semicontinuity of open-ball and closed-ball measures on pseudometric spaces, closedness of
the local doubling locus `localDoublingLocus`, `$G_\delta$` / closed / Borel complexity of the
upper and lower power-growth loci (`upperPowerLocusLt`, `upperPowerLocusLe`, `lowerPowerLocusLe`,
`lowerPowerLocusLt`), and the `$F_\sigma$` characterization of the asymptotic lower-density locus
`{x | c < liminf_{r → 0⁺} μ (closedBall x r) / r ^ s}`.

## Main declarations

- **Semicontinuity**: `MeasureTheory.lowerSemicontinuous_measure_ball_prod`,
  `MeasureTheory.tendsto_measure_closedBall_nhdsGT`,
  `MeasureTheory.upperSemicontinuous_measure_closedBall_prod`,
  `MeasureTheory.upperSemicontinuous_measure_closedBall`,
  `MeasureTheory.measurable_measure_closedBall` (building on
  `MeasureTheory.lowerSemicontinuous_measure_ball` and `MeasureTheory.measurable_measure_ball`
  from `PaperLib.MeasureTheory.Geometric.PointwiseDimension`).
- **Local doubling locus**: `MeasureTheory.localDoublingLocus` (`_def`, `mem_`, `isClosed_`,
  `measurableSet_`).
- **Upper and lower power-growth loci**: `MeasureTheory.upperPowerLocusLt` (`_def`, `mem_`,
  `isGδ_`, `measurableSet_`), `MeasureTheory.upperPowerLocusLe` (`_def`, `mem_`, `isGδ_`,
  `measurableSet_`), `MeasureTheory.lowerPowerLocusLe` (`_def`, `mem_`, `isClosed_`,
  `measurableSet_`), `MeasureTheory.lowerPowerLocusLt` (`_def`, `mem_`,
  `measurableSet_lowerPowerLocusLt_of_nonpos`, `isGδ_lowerPowerLocusLt_of_measure_sphere_eq_zero`,
  `measurableSet_lowerPowerLocusLt_of_measure_sphere_eq_zero`),
  `MeasureTheory.isGδ_setOf_forall_lt_measure_ball`.
- **Asymptotic lower-density `$F_\sigma$` locus**:
  `MeasureTheory.exists_closed_iUnion_eq_setOf_lt_liminf_closedBall_div`,
  `MeasureTheory.isGδ_compl_setOf_lt_liminf_closedBall_div`,
  `MeasureTheory.measurableSet_setOf_lt_liminf_closedBall_div`.

## References

* David Bate, *Characterising rectifiable metric spaces using tangent spaces*, arXiv:2109.12371
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace MeasureTheory

section SemicontinuityAndMeasurability

variable {X : Type*} [PseudoMetricSpace X]

private lemma isGδ_forall_Ioo_of_isOpen_prod {R : ℝ} {U : Set (X × ℝ)} (hU : IsOpen U)
    (hR : 0 < R) : IsGδ {x : X | ∀ r ∈ Ioo (0 : ℝ) R, (x, r) ∈ U} := by
  let a : ℕ → ℝ := fun n ↦ R / ((n : ℝ) + 3)
  let b : ℕ → ℝ := fun n ↦ R * ((n : ℝ) + 2) / ((n : ℝ) + 3)
  have hIoo_eq : Ioo (0 : ℝ) R = ⋃ n : ℕ, Icc (a n) (b n) := by
    ext r; simp only [mem_Ioo, mem_iUnion, mem_Icc]; constructor
    · rintro ⟨hr0, hrR⟩
      obtain ⟨n₁, hn₁⟩ := exists_nat_one_div_lt (div_pos hr0 hR)
      obtain ⟨n₂, hn₂⟩ := exists_nat_one_div_lt (div_pos (sub_pos.mpr hrR) hR)
      let n := max n₁ n₂
      have haux : ∀ {k : ℕ} {t : ℝ}, k ≤ n → 1 / ((k : ℝ) + 1) < t / R → R / ((n : ℝ) + 3) < t :=
        fun {k t} hk hkt ↦ by
          have h1 : ((n : ℝ) + 3)⁻¹ < ((k : ℝ) + 1)⁻¹ := inv_strictAnti₀ (by positivity)
            (by exact_mod_cast (show k + 1 < n + 3 by omega))
          have h2 := mul_lt_mul_of_pos_left (h1.trans (by simpa [one_div] using hkt)) hR
          rwa [mul_div_cancel₀ _ hR.ne', ← div_eq_mul_inv] at h2
      have hsub1 := haux (le_max_left n₁ n₂) hn₁; have hsub2 := haux (le_max_right n₁ n₂) hn₂
      have hb_eq : b n = R - R / ((n : ℝ) + 3) := by
        dsimp [b]
        have hn3 : ((n : ℝ) + 3) ≠ 0 := by positivity
        field_simp [hn3]; ring
      exact ⟨n, hsub1.le, by linarith⟩
    · rintro ⟨n, hna, hnb⟩
      have hb_lt : b n < R := by dsimp [b]; rw [div_lt_iff₀ (by positivity)]; nlinarith
      exact ⟨(by dsimp [a]; positivity : 0 < a n).trans_le hna, hnb.trans_lt hb_lt⟩
  have hset_eq : {x : X | ∀ r ∈ Ioo (0 : ℝ) R, (x, r) ∈ U} =
      ⋂ n : ℕ, {x : X | ∀ r ∈ Icc (a n) (b n), (x, r) ∈ U} := by
    ext x; simp only [mem_ofPred_eq, mem_iInter, hIoo_eq, mem_iUnion]
    exact ⟨fun h n r hr ↦ h r ⟨n, hr⟩, fun h r ⟨n, hr⟩ ↦ h n r hr⟩
  rw [hset_eq]
  refine IsGδ.iInter_of_isOpen fun n ↦ isOpen_iff_forall_mem_open.mpr fun x hx ↦ ?_
  have hrect : ∀ r : Icc (a n) (b n), ∃ p : Set X × Set ℝ,
      IsOpen p.1 ∧ IsOpen p.2 ∧ x ∈ p.1 ∧ r.val ∈ p.2 ∧ p.1 ×ˢ p.2 ⊆ U := fun r ↦ by
    obtain ⟨V, W, hVo, hxV, hWo, hrW, hsub⟩ :=
      mem_nhds_prod_iff'.mp (hU.mem_nhds (hx r.val r.property))
    exact ⟨(V, W), hVo, hWo, hxV, hrW, hsub⟩
  choose p hp1 hp2 hxp hrp hsub using hrect
  obtain ⟨F, hF⟩ := isCompact_Icc.elim_finite_subcover (fun r : Icc (a n) (b n) ↦ (p r).2)
    (fun r ↦ hp2 r) fun r hr ↦ mem_iUnion.mpr ⟨⟨r, hr⟩, hrp ⟨r, hr⟩⟩
  refine ⟨⋂ r ∈ F, (p r).1, fun y hy r hr ↦ ?_, isOpen_biInter_finset fun r _ ↦ hp1 r,
    mem_iInter₂.mpr fun r _ ↦ hxp r⟩
  obtain ⟨r₀, hr₀F, hrW₀⟩ := mem_iUnion₂.mp (hF hr)
  exact hsub r₀ ⟨mem_iInter₂.mp hy r₀ hr₀F, hrW₀⟩

private lemma continuousOn_ofReal_mul_rpow (M s : ℝ) :
    ContinuousOn (fun t : ℝ ↦ ENNReal.ofReal (M * t ^ s)) (Ioi 0) :=
  ENNReal.continuous_ofReal.comp_continuousOn <|
    continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun _ ht ↦ Or.inl ht.ne')

variable [MeasurableSpace X]

/-- Joint lower semicontinuity of open-ball measure `(x, r) ↦ μ (ball x r)` on `X × ℝ`. -/
theorem lowerSemicontinuous_measure_ball_prod (μ : Measure X) :
    LowerSemicontinuous fun p : X × ℝ ↦ μ (ball p.1 p.2) := by
  intro ⟨x, r⟩ c hc; dsimp only at hc
  by_cases hr : r ≤ 0
  · rw [ball_eq_empty.mpr hr, measure_empty] at hc; exact absurd hc (not_lt_of_ge zero_le)
  push Not at hr
  have hUnion : ball x r = ⋃ n : ℕ, ball x (r - r / (n + 3 : ℝ)) := by
    ext y; simp only [mem_ball, mem_iUnion]
    refine ⟨fun hy ↦ ?_, fun ⟨n, hn⟩ ↦ by linarith [show 0 < r / ((n : ℝ) + 3) by positivity]⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos (sub_pos.mpr hy) hr)
    have h1 : ((n : ℝ) + 3)⁻¹ < ((n : ℝ) + 1)⁻¹ := inv_strictAnti₀ (by positivity) (by linarith)
    have h4 := mul_lt_mul_of_pos_left (h1.trans (by simpa [one_div] using hn)) hr
    rw [mul_div_cancel₀ _ hr.ne', ← div_eq_mul_inv] at h4; exact ⟨n, by linarith⟩
  have hmono : Monotone fun n : ℕ ↦ ball x (r - r / (n + 3 : ℝ)) := fun i j hij ↦
    ball_subset_ball (sub_le_sub_left (div_le_div_of_nonneg_left hr.le (by positivity)
      (by exact_mod_cast add_le_add_left hij 3)) r)
  rw [hUnion, hmono.measure_iUnion] at hc; obtain ⟨n, hn⟩ := lt_iSup_iff.mp hc
  let δ : ℝ := r / (2 * ((n : ℝ) + 3)); have hδ : 0 < δ := by positivity
  filter_upwards [prod_mem_nhds (ball_mem_nhds x hδ) (ball_mem_nhds r hδ)] with ⟨y, t⟩ ⟨hy, ht⟩
  refine hn.trans_le (measure_mono fun z hz ↦ ?_)
  rw [mem_ball] at hy ht hz ⊢; rw [Real.dist_eq, abs_lt] at ht
  have htri := dist_triangle z x y; rw [dist_comm x y] at htri
  have h2δ : 2 * δ = r / ((n : ℝ) + 3) := by
    have hn3 : ((n : ℝ) + 3) ≠ 0 := by positivity
    dsimp [δ]; field_simp [hn3]
  linarith

/-- Right-continuity of closed-ball measure `t ↦ μ (closedBall x t)` at `r`. -/
theorem tendsto_measure_closedBall_nhdsGT (μ : Measure X)
    (hfin : ∀ (y : X) (t : ℝ), μ (closedBall y t) < ⊤)
    (hmeas : ∀ (y : X) (t : ℝ), MeasurableSet (closedBall y t)) (x : X) (r : ℝ) :
    Filter.Tendsto (fun t : ℝ ↦ μ (closedBall x t)) (𝓝[>] r) (𝓝 (μ (closedBall x r))) := by
  let E : ℕ → Set X := fun n ↦ closedBall x (r + ((n : ℝ) + 1)⁻¹)
  have hE_anti : Antitone E := fun i j hij ↦ closedBall_subset_closedBall <|
    add_le_add_right (inv_anti₀ (by positivity : (0 : ℝ) < (i : ℝ) + 1)
      (add_le_add_left (Nat.cast_le.mpr hij) (1 : ℝ))) r
  have hE_inter : (⋂ n : ℕ, E n) = closedBall x r := by
    ext y; simp only [mem_iInter, mem_closedBall, E]
    refine ⟨fun hy ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_, fun hy n ↦
      hy.trans (by linarith [show (0 : ℝ) < ((n : ℝ) + 1)⁻¹ by positivity])⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    exact (hy n).trans (add_le_add_right (by simpa [one_div] using hn.le) r)
  have htend_seq : Filter.Tendsto (fun n : ℕ ↦ μ (E n)) atTop (𝓝 (μ (closedBall x r))) := by
    rw [← hE_inter]
    exact MeasureTheory.tendsto_measure_iInter_atTop
      (fun n ↦ (hmeas x _).nullMeasurableSet) hE_anti ⟨0, (hfin x _).ne⟩
  rw [tendsto_order]; constructor
  · intro a ha; filter_upwards [self_mem_nhdsWithin] with t (ht : r < t)
    exact ha.trans_le (measure_mono (closedBall_subset_closedBall ht.le))
  · intro b hb; obtain ⟨n, hn⟩ := ((tendsto_order.mp htend_seq).2 b hb).exists
    filter_upwards [Ioo_mem_nhdsGT (by linarith [show (0 : ℝ) < ((n : ℝ) + 1)⁻¹ by positivity] :
      r < r + ((n : ℝ) + 1)⁻¹)] with t ht
    exact (measure_mono (closedBall_subset_closedBall ht.2.le)).trans_lt hn

/-- Joint upper semicontinuity of closed-ball measure `(x, r) ↦ μ (closedBall x r)` on `X × ℝ`. -/
theorem upperSemicontinuous_measure_closedBall_prod (μ : Measure X)
    (hfin : ∀ (y : X) (t : ℝ), μ (closedBall y t) < ⊤)
    (hmeas : ∀ (y : X) (t : ℝ), MeasurableSet (closedBall y t)) :
    UpperSemicontinuous fun p : X × ℝ ↦ μ (closedBall p.1 p.2) := by
  intro ⟨x, r⟩ c hc; dsimp only at hc
  obtain ⟨u, hru, hIoo⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' (u' := r + 1) (by linarith)).mp
    ((tendsto_measure_closedBall_nhdsGT μ hfin hmeas x r) (gt_mem_nhds hc))
  have hru' : r < u := hru; let δ : ℝ := (u - r) / 3; have hδ : 0 < δ := by dsimp [δ]; linarith
  have hlt_c : μ (closedBall x (r + 2 * δ)) < c := hIoo ⟨by linarith, by dsimp [δ]; linarith⟩
  filter_upwards [prod_mem_nhds (ball_mem_nhds x hδ) (ball_mem_nhds r hδ)] with ⟨y, t⟩ ⟨hy, ht⟩
  refine (measure_mono fun z hz ↦ ?_).trans_lt hlt_c
  rw [mem_closedBall] at hz ⊢; rw [mem_ball] at hy ht; rw [Real.dist_eq, abs_lt] at ht
  linarith [dist_triangle z y x]

/-- Upper semicontinuity of fixed-radius closed-ball measure `x ↦ μ (closedBall x r)` on `X`. -/
theorem upperSemicontinuous_measure_closedBall (μ : Measure X)
    (hfin : ∀ (y : X) (t : ℝ), μ (closedBall y t) < ⊤)
    (hmeas : ∀ (y : X) (t : ℝ), MeasurableSet (closedBall y t)) (r : ℝ) :
    UpperSemicontinuous fun x : X ↦ μ (closedBall x r) :=
  (upperSemicontinuous_measure_closedBall_prod μ hfin hmeas).comp
    (continuous_id.prodMk continuous_const)

/-- Borel measurability of `x ↦ μ (closedBall x r)` when open sets are measurable. -/
theorem measurable_measure_closedBall [OpensMeasurableSpace X] (μ : Measure X)
    (hfin : ∀ (y : X) (t : ℝ), μ (closedBall y t) < ⊤) (r : ℝ) :
    Measurable fun x : X ↦ μ (closedBall x r) :=
  (upperSemicontinuous_measure_closedBall μ hfin (fun _ _ ↦ measurableSet_closedBall) r).measurable

/-- The local doubling locus `A_{M, R}`. -/
def localDoublingLocus (μ : Measure X) (M : ℝ≥0) (R : ℝ) : Set X :=
  {x : X | ∀ r ∈ Ioo (0 : ℝ) R, μ (closedBall x (2 * r)) ≤ (M : ℝ≥0∞) * μ (closedBall x r)}

/-- Definitional unfolding of `MeasureTheory.localDoublingLocus`. -/
theorem localDoublingLocus_def (μ : Measure X) (M : ℝ≥0) (R : ℝ) :
    localDoublingLocus μ M R = {x : X | ∀ r ∈ Ioo (0 : ℝ) R,
      μ (closedBall x (2 * r)) ≤ (M : ℝ≥0∞) * μ (closedBall x r)} := rfl

/-- Membership characterization for `MeasureTheory.localDoublingLocus`. -/
@[simp, grind =]
theorem mem_localDoublingLocus {μ : Measure X} {M : ℝ≥0} {R : ℝ} {x : X} :
    x ∈ localDoublingLocus μ M R ↔
      ∀ r ∈ Ioo (0 : ℝ) R, μ (closedBall x (2 * r)) ≤ (M : ℝ≥0∞) * μ (closedBall x r) := Iff.rfl

/-- Closedness of the local doubling locus `localDoublingLocus μ M R`. -/
theorem isClosed_localDoublingLocus (μ : Measure X)
    (hfin : ∀ (y : X) (t : ℝ), μ (closedBall y t) < ⊤)
    (hmeas : ∀ (y : X) (t : ℝ), MeasurableSet (closedBall y t)) (M : ℝ≥0) (R : ℝ) :
    IsClosed (localDoublingLocus μ M R) := by
  rw [← closure_subset_iff_isClosed]; intro x hx r ⟨hr0, hrR⟩
  let t : ℕ → ℝ := fun m ↦ r + (R - r) / ((m : ℝ) + 2); let s : ℕ → ℝ := fun m ↦ (r + t m) / 2
  have ht_gt : ∀ m : ℕ, r < t m := fun m ↦ by
    dsimp [t]; linarith [div_pos (sub_pos.mpr hrR) (by positivity : (0 : ℝ) < (m : ℝ) + 2)]
  have hs_mem : ∀ m : ℕ, s m ∈ Ioo (0 : ℝ) R := fun m ↦ by
    have htm_lt : t m < R := by
      dsimp [t]; linarith [div_lt_self (sub_pos.mpr hrR) (by linarith : (1 : ℝ) < (m : ℝ) + 2)]
    dsimp [s]; exact ⟨by linarith [ht_gt m], by linarith [ht_gt m]⟩
  have hstep : ∀ m : ℕ, μ (closedBall x (2 * r)) ≤ (M : ℝ≥0∞) * μ (closedBall x (t m)) := fun m ↦ by
    let δ : ℝ := (t m - r) / 2
    obtain ⟨y, hyA, hyd⟩ := Metric.mem_closure_iff.mp hx δ (half_pos (sub_pos.mpr (ht_gt m)))
    have hsub1 : closedBall x (2 * r) ⊆ closedBall y (2 * s m) := fun z hz ↦ by
      rw [mem_closedBall] at hz ⊢; have := dist_triangle z x y; have hgt := ht_gt m
      dsimp [s, δ] at *; linarith
    have hsub2 : closedBall y (s m) ⊆ closedBall x (t m) := fun z hz ↦ by
      rw [mem_closedBall] at hz ⊢; rw [dist_comm] at hyd; have := dist_triangle z y x
      dsimp [s, δ] at *; linarith
    exact ((measure_mono hsub1).trans (hyA (s m) (hs_mem m))).trans
      (mul_le_mul_right (measure_mono hsub2) _)
  have ht_tend : Filter.Tendsto t atTop (𝓝[>] r) := tendsto_nhdsWithin_iff.mpr ⟨by
    have hdiv : Filter.Tendsto (fun m : ℕ ↦ (R - r) / ((m : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [t] using tendsto_const_nhds.add hdiv, Eventually.of_forall ht_gt⟩
  exact ge_of_tendsto (ENNReal.Tendsto.const_mul
    ((tendsto_measure_closedBall_nhdsGT μ hfin hmeas x r).comp ht_tend) (Or.inr ENNReal.coe_ne_top))
    (Eventually.of_forall hstep)

/-- Borel measurability of `localDoublingLocus μ M R` when open sets are measurable. -/
theorem measurableSet_localDoublingLocus [OpensMeasurableSpace X] (μ : Measure X)
    (hfin : ∀ (y : X) (t : ℝ), μ (closedBall y t) < ⊤) (M : ℝ≥0) (R : ℝ) :
    MeasurableSet (localDoublingLocus μ M R) :=
  (isClosed_localDoublingLocus μ hfin (fun _ _ ↦ measurableSet_closedBall) M R).measurableSet

/-- Strict upper power-growth locus `B_{M, R, s}`. -/
def upperPowerLocusLt (μ : Measure X) (M R s : ℝ) : Set X :=
  {x : X | ∀ r ∈ Ioo (0 : ℝ) R, μ (closedBall x r) < ENNReal.ofReal (M * r ^ s)}

/-- Definitional unfolding of `MeasureTheory.upperPowerLocusLt`. -/
theorem upperPowerLocusLt_def (μ : Measure X) (M R s : ℝ) :
    upperPowerLocusLt μ M R s =
      {x : X | ∀ r ∈ Ioo (0 : ℝ) R, μ (closedBall x r) < ENNReal.ofReal (M * r ^ s)} := rfl

/-- Membership characterization for `MeasureTheory.upperPowerLocusLt`. -/
@[simp, grind =]
theorem mem_upperPowerLocusLt {μ : Measure X} {M R s : ℝ} {x : X} :
    x ∈ upperPowerLocusLt μ M R s ↔
      ∀ r ∈ Ioo (0 : ℝ) R, μ (closedBall x r) < ENNReal.ofReal (M * r ^ s) := Iff.rfl

/-- Non-strict upper power-growth locus `\tilde B_{M, R, s}`. -/
def upperPowerLocusLe (μ : Measure X) (M R s : ℝ) : Set X :=
  {x : X | ∀ r ∈ Ioo (0 : ℝ) R, μ (closedBall x r) ≤ ENNReal.ofReal (M * r ^ s)}

/-- Definitional unfolding of `MeasureTheory.upperPowerLocusLe`. -/
theorem upperPowerLocusLe_def (μ : Measure X) (M R s : ℝ) :
    upperPowerLocusLe μ M R s =
      {x : X | ∀ r ∈ Ioo (0 : ℝ) R, μ (closedBall x r) ≤ ENNReal.ofReal (M * r ^ s)} := rfl

/-- Membership characterization for `MeasureTheory.upperPowerLocusLe`. -/
@[simp, grind =]
theorem mem_upperPowerLocusLe {μ : Measure X} {M R s : ℝ} {x : X} :
    x ∈ upperPowerLocusLe μ M R s ↔
      ∀ r ∈ Ioo (0 : ℝ) R, μ (closedBall x r) ≤ ENNReal.ofReal (M * r ^ s) := Iff.rfl

/-- Non-strict lower power-growth locus `C^{≤}_{M, R, s}`. -/
def lowerPowerLocusLe (μ : Measure X) (M R s : ℝ) : Set X :=
  {x : X | ∀ r ∈ Ioo (0 : ℝ) R, ENNReal.ofReal (M * r ^ s) ≤ μ (closedBall x r)}

/-- Definitional unfolding of `MeasureTheory.lowerPowerLocusLe`. -/
theorem lowerPowerLocusLe_def (μ : Measure X) (M R s : ℝ) :
    lowerPowerLocusLe μ M R s =
      {x : X | ∀ r ∈ Ioo (0 : ℝ) R, ENNReal.ofReal (M * r ^ s) ≤ μ (closedBall x r)} := rfl

/-- Membership characterization for `MeasureTheory.lowerPowerLocusLe`. -/
@[simp, grind =]
theorem mem_lowerPowerLocusLe {μ : Measure X} {M R s : ℝ} {x : X} :
    x ∈ lowerPowerLocusLe μ M R s ↔
      ∀ r ∈ Ioo (0 : ℝ) R, ENNReal.ofReal (M * r ^ s) ≤ μ (closedBall x r) := Iff.rfl

/-- Strict lower power-growth locus `C^{<}_{M, R, s}`. -/
def lowerPowerLocusLt (μ : Measure X) (M R s : ℝ) : Set X :=
  {x : X | ∀ r ∈ Ioo (0 : ℝ) R, ENNReal.ofReal (M * r ^ s) < μ (closedBall x r)}

/-- Definitional unfolding of `MeasureTheory.lowerPowerLocusLt`. -/
theorem lowerPowerLocusLt_def (μ : Measure X) (M R s : ℝ) :
    lowerPowerLocusLt μ M R s =
      {x : X | ∀ r ∈ Ioo (0 : ℝ) R, ENNReal.ofReal (M * r ^ s) < μ (closedBall x r)} := rfl

/-- Membership characterization for `MeasureTheory.lowerPowerLocusLt`. -/
@[simp, grind =]
theorem mem_lowerPowerLocusLt {μ : Measure X} {M R s : ℝ} {x : X} :
    x ∈ lowerPowerLocusLt μ M R s ↔
      ∀ r ∈ Ioo (0 : ℝ) R, ENNReal.ofReal (M * r ^ s) < μ (closedBall x r) := Iff.rfl

/-- `upperPowerLocusLt μ M R s` (`B_{M, R, s}`) is a `Gδ` set. -/
theorem isGδ_upperPowerLocusLt (μ : Measure X)
    (hfin : ∀ (y : X) (t : ℝ), μ (closedBall y t) < ⊤)
    (hmeas : ∀ (y : X) (t : ℝ), MeasurableSet (closedBall y t)) (M R s : ℝ) :
    IsGδ (upperPowerLocusLt μ M R s) := by
  by_cases hR : R ≤ 0
  · have heq : upperPowerLocusLt μ M R s = univ :=
      eq_univ_iff_forall.mpr fun _ r hr ↦ absurd (hr.1.trans hr.2) (not_lt_of_ge hR)
    rw [heq]; exact IsGδ.univ
  push Not at hR
  by_cases hM : M ≤ 0
  · have heq : upperPowerLocusLt μ M R s = ∅ := by
      ext x; simp only [mem_upperPowerLocusLt, mem_empty_iff_false, iff_false, not_forall]
      refine ⟨R / 2, ⟨half_pos hR, half_lt_self hR⟩, ?_⟩
      rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hM
        (Real.rpow_nonneg (half_pos hR).le s))]; exact not_lt_of_ge zero_le
    rw [heq]; exact IsGδ.empty
  let U : Set (X × ℝ) :=
    {p : X × ℝ | 0 < p.2 ∧ μ (closedBall p.1 p.2) < ENNReal.ofReal (M * p.2 ^ s)}
  have hU_open : IsOpen U := isOpen_iff_forall_mem_open.mpr fun ⟨x, r⟩ ⟨hr0, hlt⟩ ↦ by
    obtain ⟨c, hμc, hc_lt⟩ := exists_between hlt
    have hV1 := (upperSemicontinuous_measure_closedBall_prod μ hfin hmeas).isOpen_preimage c
    have hW : IsOpen (Ioi (0 : ℝ) ∩ (fun t : ℝ ↦ ENNReal.ofReal (M * t ^ s)) ⁻¹' Ioi c) :=
      (continuousOn_ofReal_mul_rpow M s).isOpen_inter_preimage isOpen_Ioi isOpen_Ioi
    exact ⟨{p : X × ℝ | μ (closedBall p.1 p.2) < c} ∩
      Prod.snd ⁻¹' (Ioi 0 ∩ (fun t : ℝ ↦ ENNReal.ofReal (M * t ^ s)) ⁻¹' Ioi c),
      fun ⟨y, t⟩ ⟨hy1, ht0, ht2⟩ ↦ ⟨ht0, hy1.trans ht2⟩,
      hV1.inter (hW.preimage continuous_snd), ⟨hμc, hr0, hc_lt⟩⟩
  have heq : upperPowerLocusLt μ M R s = {x : X | ∀ r ∈ Ioo (0 : ℝ) R, (x, r) ∈ U} := by
    ext x; simp only [mem_upperPowerLocusLt, mem_ofPred_eq, U]
    exact forall₂_congr fun r hr ↦ ⟨fun h ↦ ⟨hr.1, h⟩, fun h ↦ h.2⟩
  rw [heq]; exact isGδ_forall_Ioo_of_isOpen_prod hU_open hR

/-- Borel measurability of `upperPowerLocusLt μ M R s` when open sets are measurable. -/
theorem measurableSet_upperPowerLocusLt [OpensMeasurableSpace X] (μ : Measure X)
    (hfin : ∀ (y : X) (t : ℝ), μ (closedBall y t) < ⊤) (M R s : ℝ) :
    MeasurableSet (upperPowerLocusLt μ M R s) :=
  (isGδ_upperPowerLocusLt μ hfin (fun _ _ ↦ measurableSet_closedBall) M R s).measurableSet

/-- `upperPowerLocusLe μ M R s` (`\tilde B_{M, R, s}`) is a `Gδ` set. -/
theorem isGδ_upperPowerLocusLe (μ : Measure X)
    (hfin : ∀ (y : X) (t : ℝ), μ (closedBall y t) < ⊤)
    (hmeas : ∀ (y : X) (t : ℝ), MeasurableSet (closedBall y t)) (M R s : ℝ) :
    IsGδ (upperPowerLocusLe μ M R s) := by
  by_cases hR : R ≤ 0
  · have heq : upperPowerLocusLe μ M R s = univ :=
      eq_univ_iff_forall.mpr fun _ r hr ↦ absurd (hr.1.trans hr.2) (not_lt_of_ge hR)
    rw [heq]; exact IsGδ.univ
  have heq : upperPowerLocusLe μ M R s =
      ⋂ k : ℕ, upperPowerLocusLt μ (max M 0 + ((k : ℝ) + 1)⁻¹) R s := by
    ext x; simp only [mem_upperPowerLocusLe, mem_iInter, mem_upperPowerLocusLt]; constructor
    · intro hx k r hr; have hrs : 0 < r ^ s := Real.rpow_pos_of_pos hr.1 s
      have hmax : ENNReal.ofReal (M * r ^ s) = ENNReal.ofReal (max M 0 * r ^ s) := by
        rcases le_total M 0 with hM | hM
        · rw [max_eq_right hM, zero_mul, ENNReal.ofReal_zero,
            ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hM hrs.le)]
        · rw [max_eq_left hM]
      have hpos_rhs : 0 < (max M 0 + ((k : ℝ) + 1)⁻¹) * r ^ s :=
        mul_pos (add_pos_of_nonneg_of_pos (le_max_right M 0) (by positivity)) hrs
      refine (hx r hr).trans_lt (hmax ▸ (ENNReal.ofReal_lt_ofReal_iff hpos_rhs).mpr ?_)
      have hk : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
      nlinarith
    · intro hx r hr; have hrs : 0 < r ^ s := Real.rpow_pos_of_pos hr.1 s
      have hinv : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h1 : Filter.Tendsto (fun k : ℕ ↦ max M 0 + ((k : ℝ) + 1)⁻¹) atTop (𝓝 (max M 0)) := by
        simpa [one_div] using tendsto_const_nhds.add hinv
      have hle : μ (closedBall x r) ≤ ENNReal.ofReal (max M 0 * r ^ s) :=
        ge_of_tendsto (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (h1.mul_const (r ^ s)))
          (Eventually.of_forall fun k ↦ (hx k r hr).le)
      rcases le_total M 0 with hM | hM
      · simpa [max_eq_right hM, ENNReal.ofReal_of_nonpos
          (mul_nonpos_of_nonpos_of_nonneg hM hrs.le)] using hle
      · simpa [max_eq_left hM] using hle
  rw [heq]; exact IsGδ.iInter fun k ↦ isGδ_upperPowerLocusLt μ hfin hmeas _ R s

/-- Borel measurability of `upperPowerLocusLe μ M R s` when open sets are measurable. -/
theorem measurableSet_upperPowerLocusLe [OpensMeasurableSpace X] (μ : Measure X)
    (hfin : ∀ (y : X) (t : ℝ), μ (closedBall y t) < ⊤) (M R s : ℝ) :
    MeasurableSet (upperPowerLocusLe μ M R s) :=
  (isGδ_upperPowerLocusLe μ hfin (fun _ _ ↦ measurableSet_closedBall) M R s).measurableSet

/-- Closedness of the non-strict lower power-growth locus `lowerPowerLocusLe μ M R s`. -/
theorem isClosed_lowerPowerLocusLe (μ : Measure X)
    (hfin : ∀ (y : X) (t : ℝ), μ (closedBall y t) < ⊤)
    (hmeas : ∀ (y : X) (t : ℝ), MeasurableSet (closedBall y t)) (M R s : ℝ) :
    IsClosed (lowerPowerLocusLe μ M R s) := by
  have heq : lowerPowerLocusLe μ M R s =
      ⋂ r : Ioo (0 : ℝ) R, {x : X | ENNReal.ofReal (M * r.val ^ s) ≤ μ (closedBall x r.val)} := by
    ext x; simp
  rw [heq]; exact isClosed_iInter fun r ↦
    (upperSemicontinuous_measure_closedBall μ hfin hmeas r.val).isClosed_preimage _

/-- Borel measurability of `lowerPowerLocusLe μ M R s` when open sets are measurable. -/
theorem measurableSet_lowerPowerLocusLe [OpensMeasurableSpace X] (μ : Measure X)
    (hfin : ∀ (y : X) (t : ℝ), μ (closedBall y t) < ⊤) (M R s : ℝ) :
    MeasurableSet (lowerPowerLocusLe μ M R s) :=
  (isClosed_lowerPowerLocusLe μ hfin (fun _ _ ↦ measurableSet_closedBall) M R s).measurableSet

/-- Borel measurability of `lowerPowerLocusLt μ M R s` whenever `s ≤ 0` or `M ≤ 0`. -/
theorem measurableSet_lowerPowerLocusLt_of_nonpos [OpensMeasurableSpace X] (μ : Measure X)
    (hfin : ∀ (y : X) (t : ℝ), μ (closedBall y t) < ⊤) {M R s : ℝ} (hnonpos : s ≤ 0 ∨ M ≤ 0) :
    MeasurableSet (lowerPowerLocusLt μ M R s) := by
  have h_anti : ∀ {q r : ℝ}, 0 < q → q ≤ r →
      ENNReal.ofReal (M * r ^ s) ≤ ENNReal.ofReal (M * q ^ s) := fun hq hqr ↦ by
    rcases le_or_gt M 0 with hM | hM
    · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hM
          (Real.rpow_nonneg (hq.trans_le hqr).le s)),
        ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hM (Real.rpow_nonneg hq.le s))]
    · have hs : s ≤ 0 := hnonpos.resolve_right (not_le.mpr hM)
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hM.le)
      rw [← neg_neg s, Real.rpow_neg hq.le, Real.rpow_neg (hq.trans_le hqr).le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hq (-s))
        (Real.rpow_le_rpow hq.le hqr (neg_nonneg.mpr hs))
  have heq : lowerPowerLocusLt μ M R s =
      ⋂ q : {q : ℚ // (q : ℝ) ∈ Ioo (0 : ℝ) R},
        {x : X | ENNReal.ofReal (M * (q.val : ℝ) ^ s) < μ (closedBall x (q.val : ℝ))} := by
    ext x; simp only [mem_lowerPowerLocusLt, mem_iInter, mem_ofPred_eq]
    refine ⟨fun hx q ↦ hx (q.val : ℝ) q.property, fun hx r hr ↦ ?_⟩
    obtain ⟨q, hq0, hqr⟩ := exists_rat_btwn hr.1
    exact (h_anti hq0 hqr.le).trans_lt ((hx ⟨q, ⟨hq0, hqr.trans hr.2⟩⟩).trans_le
      (measure_mono (closedBall_subset_closedBall hqr.le)))
  rw [heq]; exact MeasurableSet.iInter fun q ↦
    measurableSet_lt measurable_const (measurable_measure_closedBall μ hfin (q.val : ℝ))

/-- Unconditional `Gδ` property of the open-ball strict lower power-growth locus. -/
theorem isGδ_setOf_forall_lt_measure_ball (μ : Measure X) (M R s : ℝ) :
    IsGδ {x : X | ∀ r ∈ Ioo (0 : ℝ) R, ENNReal.ofReal (M * r ^ s) < μ (ball x r)} := by
  by_cases hR : R ≤ 0
  · have heq : {x : X | ∀ r ∈ Ioo (0 : ℝ) R, ENNReal.ofReal (M * r ^ s) < μ (ball x r)} = univ :=
      eq_univ_iff_forall.mpr fun _ r hr ↦ absurd (hr.1.trans hr.2) (not_lt_of_ge hR)
    rw [heq]; exact IsGδ.univ
  push Not at hR
  let U : Set (X × ℝ) :=
    {p : X × ℝ | 0 < p.2 ∧ ENNReal.ofReal (M * p.2 ^ s) < μ (ball p.1 p.2)}
  have hU_open : IsOpen U := isOpen_iff_forall_mem_open.mpr fun ⟨x, r⟩ ⟨hr0, hlt⟩ ↦ by
    obtain ⟨c, hlt_c, hc_μ⟩ := exists_between hlt
    have hV1 := (lowerSemicontinuous_measure_ball_prod μ).isOpen_preimage c
    have hW : IsOpen (Ioi (0 : ℝ) ∩ (fun t : ℝ ↦ ENNReal.ofReal (M * t ^ s)) ⁻¹' Iio c) :=
      (continuousOn_ofReal_mul_rpow M s).isOpen_inter_preimage isOpen_Ioi isOpen_Iio
    exact ⟨{p : X × ℝ | c < μ (ball p.1 p.2)} ∩
      Prod.snd ⁻¹' (Ioi 0 ∩ (fun t : ℝ ↦ ENNReal.ofReal (M * t ^ s)) ⁻¹' Iio c),
      fun ⟨y, t⟩ ⟨hy1, ht0, ht2⟩ ↦ ⟨ht0, ht2.trans hy1⟩,
      hV1.inter (hW.preimage continuous_snd), ⟨hc_μ, hr0, hlt_c⟩⟩
  have heq : {x : X | ∀ r ∈ Ioo (0 : ℝ) R, ENNReal.ofReal (M * r ^ s) < μ (ball x r)} =
      {x : X | ∀ r ∈ Ioo (0 : ℝ) R, (x, r) ∈ U} := by
    ext x; simp only [mem_ofPred_eq, U]
    exact forall₂_congr fun r hr ↦ ⟨fun h ↦ ⟨hr.1, h⟩, fun h ↦ h.2⟩
  rw [heq]; exact isGδ_forall_Ioo_of_isOpen_prod hU_open hR

/-- `Gδ` property of `lowerPowerLocusLt μ M R s` when metric spheres in `(0, R)` are `μ`-null. -/
theorem isGδ_lowerPowerLocusLt_of_measure_sphere_eq_zero (μ : Measure X) {M R s : ℝ}
    (hsph : ∀ (x : X), ∀ r ∈ Ioo (0 : ℝ) R, μ (sphere x r) = 0) :
    IsGδ (lowerPowerLocusLt μ M R s) := by
  have heq : lowerPowerLocusLt μ M R s =
      {x : X | ∀ r ∈ Ioo (0 : ℝ) R, ENNReal.ofReal (M * r ^ s) < μ (ball x r)} := by
    ext x; simp only [mem_lowerPowerLocusLt, mem_ofPred_eq]
    refine forall₂_congr fun r hr ↦ ?_
    have hμ_eq : μ (closedBall x r) = μ (ball x r) := by
      rw [← ball_union_sphere]
      exact le_antisymm ((measure_union_le _ _).trans (by rw [hsph x r hr, add_zero]))
        (measure_mono subset_union_left)
    rw [hμ_eq]
  rw [heq]; exact isGδ_setOf_forall_lt_measure_ball μ M R s

/-- Borel measurability of `lowerPowerLocusLt μ M R s` when metric spheres in `(0, R)` are
`μ`-null. -/
theorem measurableSet_lowerPowerLocusLt_of_measure_sphere_eq_zero [OpensMeasurableSpace X]
    (μ : Measure X) {M R s : ℝ} (hsph : ∀ (x : X), ∀ r ∈ Ioo (0 : ℝ) R, μ (sphere x r) = 0) :
    MeasurableSet (lowerPowerLocusLt μ M R s) :=
  (isGδ_lowerPowerLocusLt_of_measure_sphere_eq_zero μ hsph).measurableSet

/-- `{x | c < liminf_{r → 0⁺} μ (closedBall x r) / r ^ s}` is an `Fσ` set. -/
theorem exists_closed_iUnion_eq_setOf_lt_liminf_closedBall_div (μ : Measure X)
    (hfin : ∀ (y : X) (t : ℝ), μ (closedBall y t) < ⊤)
    (hmeas : ∀ (y : X) (t : ℝ), MeasurableSet (closedBall y t)) (c : ℝ≥0∞) (s : ℝ) :
    ∃ F : ℕ → Set X, (∀ n, IsClosed (F n)) ∧
      {x : X | c < Filter.liminf (fun r : ℝ ↦ μ (closedBall x r) / ENNReal.ofReal (r ^ s))
        (𝓝[>] (0 : ℝ))} = ⋃ n : ℕ, F n := by
  rcases eq_or_ne c ⊤ with rfl | hc
  · exact ⟨fun _ ↦ ∅, fun _ ↦ isClosed_empty, by ext x; simp⟩
  let q : ℕ → ℝ := fun k ↦ c.toReal + ((k : ℝ) + 1)⁻¹
  have hq_pos : ∀ k : ℕ, 0 < q k := fun k ↦
    add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg (by positivity)
  have hq_gt : ∀ k : ℕ, c < ENNReal.ofReal (q k) := fun k ↦ by
    rw [← ENNReal.ofReal_toReal hc]
    exact (ENNReal.ofReal_lt_ofReal_iff (hq_pos k)).mpr (lt_add_of_pos_right _ (by positivity))
  have heq : {x : X | c < Filter.liminf (fun r : ℝ ↦ μ (closedBall x r) / ENNReal.ofReal (r ^ s))
        (𝓝[>] (0 : ℝ))} = ⋃ p : ℕ × ℕ, lowerPowerLocusLe μ (q p.1) ((p.2 : ℝ) + 1)⁻¹ s := by
    ext x; simp only [mem_ofPred_eq, mem_iUnion, mem_lowerPowerLocusLe]; constructor
    · intro hx; rw [Filter.liminf_eq] at hx; obtain ⟨a, ha_ev, hca⟩ := lt_sSup_iff.mp hx
      let b : ℝ := if a = ⊤ then c.toReal + 1 else a.toReal
      have hcb : c.toReal < b := by
        dsimp [b]; split_ifs with hatop
        · exact lt_add_one _
        · exact ENNReal.toReal_strict_mono hatop hca
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hcb)
      have hqk_lt : ENNReal.ofReal (q k) < a := by
        have h1 : q k < b := by simpa [q, one_div] using add_lt_of_lt_sub_left hk
        rcases eq_or_ne a ⊤ with rfl | hatop; · exact ENNReal.ofReal_lt_top
        rw [← ENNReal.ofReal_toReal hatop]
        exact (ENNReal.ofReal_lt_ofReal_iff
          (ENNReal.toReal_pos (zero_le.trans_lt hca).ne' hatop)).mpr (by simpa [b, hatop] using h1)
      obtain ⟨R, hR, hIoo⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' zero_lt_one).mp
        (ha_ev.mono fun _ hr ↦ hqk_lt.le.trans hr)
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hR; refine ⟨(k, m), fun r hr ↦ ?_⟩
      have hrs0 : ENNReal.ofReal (r ^ s) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hr.1 s)).ne'
      have hmul := (ENNReal.le_div_iff_mul_le (Or.inl hrs0) (Or.inl ENNReal.ofReal_ne_top)).mp
        (hIoo ⟨hr.1, hr.2.trans (by simpa [one_div] using hm)⟩)
      rwa [← ENNReal.ofReal_mul (hq_pos k).le] at hmul
    · rintro ⟨⟨k, m⟩, hx⟩
      have hev_le : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
          ENNReal.ofReal (q k) ≤ μ (closedBall x r) / ENNReal.ofReal (r ^ s) := by
        filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < ((m : ℝ) + 1)⁻¹)] with r hr
        have hrs0 : ENNReal.ofReal (r ^ s) ≠ 0 :=
          (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hr.1 s)).ne'
        refine (ENNReal.le_div_iff_mul_le (Or.inl hrs0) (Or.inl ENNReal.ofReal_ne_top)).mpr ?_
        rw [← ENNReal.ofReal_mul (hq_pos k).le]; exact hx r hr
      exact (hq_gt k).trans_le (Filter.le_liminf_of_le (by isBoundedDefault) hev_le)
  refine ⟨fun n ↦ lowerPowerLocusLe μ (q (Nat.unpair n).1) (((Nat.unpair n).2 : ℝ) + 1)⁻¹ s,
    fun n ↦ isClosed_lowerPowerLocusLe μ hfin hmeas _ _ s, ?_⟩
  rw [heq]; ext x; simp only [mem_iUnion, Prod.exists]
  exact ⟨fun ⟨k, m, hx⟩ ↦ ⟨Nat.pair k m, by simpa [Nat.unpair_pair] using hx⟩,
    fun ⟨n, hx⟩ ↦ ⟨(Nat.unpair n).1, (Nat.unpair n).2, hx⟩⟩

/-- The complement of `{x | c < liminf_{r → 0⁺} μ (closedBall x r) / r ^ s}` is a `Gδ` set. -/
theorem isGδ_compl_setOf_lt_liminf_closedBall_div (μ : Measure X)
    (hfin : ∀ (y : X) (t : ℝ), μ (closedBall y t) < ⊤)
    (hmeas : ∀ (y : X) (t : ℝ), MeasurableSet (closedBall y t)) (c : ℝ≥0∞) (s : ℝ) :
    IsGδ ({x : X | c < Filter.liminf (fun r : ℝ ↦ μ (closedBall x r) / ENNReal.ofReal (r ^ s))
      (𝓝[>] (0 : ℝ))}ᶜ) := by
  obtain ⟨F, hF_closed, hF_eq⟩ :=
    exists_closed_iUnion_eq_setOf_lt_liminf_closedBall_div μ hfin hmeas c s
  rw [hF_eq, compl_iUnion]; exact IsGδ.iInter_of_isOpen fun n ↦ (hF_closed n).isOpen_compl

/-- Borel measurability of `{x | c < liminf_{r → 0⁺} μ (closedBall x r) / r ^ s}` when open sets are
measurable. -/
theorem measurableSet_setOf_lt_liminf_closedBall_div [OpensMeasurableSpace X] (μ : Measure X)
    (hfin : ∀ (y : X) (t : ℝ), μ (closedBall y t) < ⊤) (c : ℝ≥0∞) (s : ℝ) :
    MeasurableSet {x : X | c < Filter.liminf
      (fun r : ℝ ↦ μ (closedBall x r) / ENNReal.ofReal (r ^ s)) (𝓝[>] (0 : ℝ))} := by
  obtain ⟨F, hF_closed, hF_eq⟩ := exists_closed_iUnion_eq_setOf_lt_liminf_closedBall_div μ hfin
    (fun _ _ ↦ measurableSet_closedBall) c s
  rw [hF_eq]; exact MeasurableSet.iUnion fun n ↦ (hF_closed n).measurableSet

end SemicontinuityAndMeasurability

end MeasureTheory
