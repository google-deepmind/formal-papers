module

public import PaperLib.NumberTheory.Discrepancy.Basic
public import TauCeti.Probability.Independence.InfinitePi

import PaperLib.Probability.EmpiricalProcess.Chaining
import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Uniform-Cube Empirical Discrepancy: Measure, Rational Reductions, and Expected Bounds

Canonical i.i.d. uniform sequence measure `ProbabilityTheory.uniformCubeSeqMeasure d` on
$\mathbb{N} \to [0, 1]^d$, countable rational endpoint reductions and Borel measurability for
`linfStarDiscrepancy` and `linfExtremeDiscrepancy`, and $O_d(\sqrt{N})$ expected discrepancy bounds
via empirical $L^2$ covering and Dudley chaining.

## Main declarations

- `ProbabilityTheory.uniformCubeMeasure`, `ProbabilityTheory.uniformCubeSeqMeasure`:
  uniform probability measure on $[0, 1]^d$ and its i.i.d. sequence product measure.
- `ProbabilityTheory.RatUnitBoxPt`, `ProbabilityTheory.RatAxisBoxIdx`,
  `ProbabilityTheory.ratVecCast`, `ProbabilityTheory.ratAxisBoxIdx_mem_Icc`:
  countable rational box index types, real coercion, and unit-cube endpoint bounds.
- `ProbabilityTheory.linfStarDiscrepancy_eq_iSup_rat`,
  `ProbabilityTheory.linfExtremeDiscrepancy_eq_iSup_rat`,
  `ProbabilityTheory.measurable_localDiscrepancy`,
  `ProbabilityTheory.measurable_linfStarDiscrepancy`,
  `ProbabilityTheory.measurable_linfExtremeDiscrepancy`,
  `ProbabilityTheory.measurable_window_linfStarDiscrepancy`,
  `ProbabilityTheory.measurable_window_linfExtremeDiscrepancy`,
  `ProbabilityTheory.integrable_window_linfExtremeDiscrepancy`:
  countable rational box reductions, Borel measurability, and shifted-window integrability.
- `ProbabilityTheory.exists_integral_linfStarDiscrepancy_le_sqrt`,
  `ProbabilityTheory.exists_integral_linfExtremeDiscrepancy_le_sqrt`:
  $O_d(\sqrt{N})$ expected $L_\infty$ star and extreme discrepancy bounds.

## References

* Youssou Ciss, El hadji Deme, Hamza Dhaker, *Some improvement on non-parametric estimation of
  income distribution and poverty index*, arXiv:1909.06476 (2019) (source licensed under CC0
  1.0).
-/

@[expose] public section

open Filter MeasureTheory NumberTheory.Discrepancy Set
open PaperLib.MeasureTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Canonical i.i.d. Uniform Cube Sequence Measure -/

/-- Uniform probability measure on $[0, 1]^d$, defined as
$\bigotimes_{i : \mathrm{Fin}\,d} \lambda|_{[0, 1]}$. -/
noncomputable def uniformCubeMeasure (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi fun _ : Fin d ↦ volume.restrict (Set.Icc (0 : ℝ) 1)

theorem uniformCubeMeasure_def (d : ℕ) :
    uniformCubeMeasure d = Measure.pi fun _ : Fin d ↦ volume.restrict (Set.Icc (0 : ℝ) 1) := rfl

private instance instIsProbRestrictIccZeroOne :
    IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩

instance instIsProbabilityMeasureUniformCubeMeasure (d : ℕ) :
    IsProbabilityMeasure (uniformCubeMeasure d) := by
  rw [uniformCubeMeasure_def]; infer_instance

/-- Infinite product measure $\bigotimes_{n : \mathbb{N}} \mu_{[0, 1]^d}$ realizing an i.i.d.
sequence of uniform random points in $[0, 1]^d$. -/
noncomputable def uniformCubeSeqMeasure (d : ℕ) : Measure (ℕ → Fin d → ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ uniformCubeMeasure d

theorem uniformCubeSeqMeasure_def (d : ℕ) :
    uniformCubeSeqMeasure d = Measure.infinitePi fun _ : ℕ ↦ uniformCubeMeasure d := rfl

instance instIsProbabilityMeasureUniformCubeSeqMeasure (d : ℕ) :
    IsProbabilityMeasure (uniformCubeSeqMeasure d) := by
  rw [uniformCubeSeqMeasure_def]; infer_instance

/-- Coordinate projections `ω ↦ ω j` under `uniformCubeSeqMeasure d` are mutually independent. -/
theorem iIndepFun_eval_uniformCubeSeqMeasure (d : ℕ) :
    iIndepFun (fun (j : ℕ) (ω : ℕ → Fin d → ℝ) ↦ ω j) (uniformCubeSeqMeasure d) := by
  simpa [uniformCubeSeqMeasure_def] using
    TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ uniformCubeMeasure d)

/-- Each coordinate projection `ω ↦ ω j` is measure-preserving from `uniformCubeSeqMeasure d` to
`uniformCubeMeasure d`. -/
theorem measurePreserving_eval_uniformCubeSeqMeasure (d j : ℕ) :
    MeasurePreserving (fun ω : ℕ → Fin d → ℝ ↦ ω j)
      (uniformCubeSeqMeasure d) (uniformCubeMeasure d) :=
  ⟨measurable_pi_apply j, by rw [uniformCubeSeqMeasure_def, Measure.infinitePi_map_eval]⟩

/-- Any injective selection `φ : ι → ℕ` of coordinates from `uniformCubeSeqMeasure d` is
measure-preserving onto `Measure.pi (fun _ : ι ↦ uniformCubeMeasure d)` when `ι` is `Fintype`. -/
theorem measurePreserving_comp_uniformCubeSeqMeasure {ι : Type*} [Fintype ι] (d : ℕ)
    {φ : ι → ℕ} (hφ : Function.Injective φ) :
    MeasurePreserving (fun (ω : ℕ → Fin d → ℝ) (k : ι) ↦ ω (φ k))
      (uniformCubeSeqMeasure d) (Measure.pi fun _ : ι ↦ uniformCubeMeasure d) := by
  refine ⟨measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (φ k), ?_⟩
  rw [uniformCubeSeqMeasure_def, Measure.map_infinitePi_infinitePi_of_inj hφ,
    Measure.infinitePi_eq_pi]

/-- Almost every point under `uniformCubeMeasure d` belongs to $[0, 1]^d$. -/
theorem ae_mem_Icc_uniformCubeMeasure (d : ℕ) :
    ∀ᵐ u ∂uniformCubeMeasure d, u ∈ Set.Icc (0 : Fin d → ℝ) 1 := by
  have heq : Set.Icc (0 : Fin d → ℝ) 1 = Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1 := by
    ext u; simp [Set.mem_Icc, Pi.le_def]
  refine (mem_ae_iff_prob_eq_one isClosed_Icc.measurableSet).mpr ?_
  rw [heq, uniformCubeMeasure_def, Measure.pi_pi]
  refine Finset.prod_eq_one fun _ _ ↦ ?_
  rw [Measure.restrict_apply measurableSet_Icc, Set.inter_self, Real.volume_Icc]; norm_num

/-- Almost every point under `uniformCubeMeasure d` belongs to
`PaperLib.MeasureTheory.unitCube d`. -/
theorem ae_mem_unitCube_uniformCubeMeasure (d : ℕ) :
    ∀ᵐ u ∂uniformCubeMeasure d, u ∈ PaperLib.MeasureTheory.unitCube d := by
  refine (mem_ae_iff_prob_eq_one (PaperLib.MeasureTheory.measurableSet_unitCube d)).mpr ?_
  rw [PaperLib.MeasureTheory.unitCube_def, uniformCubeMeasure_def, Measure.pi_pi]
  refine Finset.prod_eq_one fun _ _ ↦ ?_
  rw [Measure.restrict_apply measurableSet_Ico,
    Set.inter_eq_self_of_subset_left Set.Ico_subset_Icc_self, Real.volume_Ico]; norm_num

/-- Under `uniformCubeSeqMeasure d`, almost surely every coordinate `ω j` belongs to $[0, 1]^d$. -/
theorem ae_forall_mem_Icc_uniformCubeSeqMeasure (d : ℕ) :
    ∀ᵐ ω ∂uniformCubeSeqMeasure d, ∀ j : ℕ, ω j ∈ Set.Icc (0 : Fin d → ℝ) 1 :=
  ae_all_iff.mpr fun j ↦
    (measurePreserving_eval_uniformCubeSeqMeasure d j).quasiMeasurePreserving.ae
      (ae_mem_Icc_uniformCubeMeasure d)

/-- Under `uniformCubeSeqMeasure d`, almost surely every coordinate `ω j` belongs to `[0, 1)^d`. -/
theorem ae_forall_mem_unitCube_uniformCubeSeqMeasure (d : ℕ) :
    ∀ᵐ ω ∂uniformCubeSeqMeasure d, ∀ j : ℕ, ω j ∈ PaperLib.MeasureTheory.unitCube d :=
  ae_all_iff.mpr fun j ↦
    (measurePreserving_eval_uniformCubeSeqMeasure d j).quasiMeasurePreserving.ae
      (ae_mem_unitCube_uniformCubeMeasure d)

/-- Exact volume formula `(uniformCubeMeasure d).real (axisBox x y) = ∏ i, (y i - x i)` for
$x, y \in [0, 1]^d$ with $x \le y$. -/
theorem uniformCubeMeasure_real_axisBox {d : ℕ} {x y : Fin d → ℝ}
    (hx : x ∈ Set.Icc (0 : Fin d → ℝ) 1) (hy : y ∈ Set.Icc (0 : Fin d → ℝ) 1)
    (hxy : ∀ i, x i ≤ y i) :
    (uniformCubeMeasure d).real (axisBox x y) = ∏ i : Fin d, (y i - x i) := by
  rw [measureReal_def, uniformCubeMeasure_def, axisBox_def, Measure.pi_pi, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Measure.restrict_apply measurableSet_Ico,
    Set.inter_eq_self_of_subset_left (show Set.Ico (x i) (y i) ⊆ Set.Icc 0 1 from
      fun _ hz ↦ ⟨(hx.1 i).trans hz.1, hz.2.le.trans (hy.2 i)⟩),
    Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr (hxy i))]

/-- Anchored box specialization `(uniformCubeMeasure d).real (axisBox 0 t) = ∏ i, t i`. -/
theorem uniformCubeMeasure_real_axisBox_zero {d : ℕ} {t : Fin d → ℝ}
    (ht : t ∈ Set.Icc (0 : Fin d → ℝ) 1) :
    (uniformCubeMeasure d).real (axisBox 0 t) = ∏ i : Fin d, t i := by
  simpa using uniformCubeMeasure_real_axisBox ⟨le_rfl, fun _ ↦ zero_le_one⟩ ht fun i ↦ ht.1 i

/-- `uniformCubeMeasure d` coincides with Lebesgue measure `volume` restricted to $[0, 1]^d$. -/
theorem uniformCubeMeasure_eq_restrict_Icc (d : ℕ) :
    uniformCubeMeasure d = volume.restrict (Set.Icc (0 : Fin d → ℝ) 1) := by
  have heq : Set.Icc (0 : Fin d → ℝ) 1 = Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1 := by
    ext u; simp [Set.mem_Icc, Pi.le_def]
  rw [heq, uniformCubeMeasure_def]
  exact (Measure.restrict_pi_pi (fun _ : Fin d ↦ (volume : Measure ℝ))
    (fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1)).symm

/-- On any subset $B \subseteq [0, 1]^d$, `(uniformCubeMeasure d).real B = volume.real B`. -/
theorem uniformCubeMeasure_real_eq_volume_real_of_subset_Icc {d : ℕ} {B : Set (Fin d → ℝ)}
    (hB : B ⊆ Set.Icc (0 : Fin d → ℝ) 1) :
    (uniformCubeMeasure d).real B = volume.real B := by
  rw [measureReal_def, measureReal_def, uniformCubeMeasure_eq_restrict_Icc,
    Measure.restrict_apply' isClosed_Icc.measurableSet, Set.inter_eq_self_of_subset_left hB]

/-! ### 2. Countable Rational Box Reduction, Measurability, and $O_d(\sqrt{N})$ Expectation -/

/-- Index subtype of rational points $q \in \mathbb{Q}^d \cap [0, 1]^d$. -/
abbrev RatUnitBoxPt (d : ℕ) : Type := {q : Fin d → ℚ // ∀ i, 0 ≤ q i ∧ q i ≤ 1}

instance instInhabitedRatUnitBoxPt (d : ℕ) : Inhabited (RatUnitBoxPt d) :=
  ⟨⟨0, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩⟩

instance instCountableRatUnitBoxPt (d : ℕ) : Countable (RatUnitBoxPt d) := Subtype.countable

/-- Index subtype of ordered pairs of rational points $(q_1, q_2)$ with
$0 \le q_1 \le q_2 \le 1$. -/
abbrev RatAxisBoxIdx (d : ℕ) : Type :=
  {p : (Fin d → ℚ) × (Fin d → ℚ) // ∀ i, 0 ≤ p.1 i ∧ p.1 i ≤ p.2 i ∧ p.2 i ≤ 1}

instance instInhabitedRatAxisBoxIdx (d : ℕ) : Inhabited (RatAxisBoxIdx d) :=
  ⟨⟨(0, 0), fun _ ↦ ⟨le_rfl, le_rfl, zero_le_one⟩⟩⟩

instance instCountableRatAxisBoxIdx (d : ℕ) : Countable (RatAxisBoxIdx d) := Subtype.countable

/-- Coercion of a rational vector $q : \mathrm{Fin}\,d \to \mathbb{Q}$ to $\mathbb{R}^d$. -/
def ratVecCast {d : ℕ} (q : Fin d → ℚ) : Fin d → ℝ := fun i ↦ (q i : ℝ)

@[simp] theorem ratVecCast_apply {d : ℕ} (q : Fin d → ℚ) (i : Fin d) :
    ratVecCast q i = (q i : ℝ) := rfl

@[simp] theorem ratVecCast_zero (d : ℕ) : ratVecCast (0 : Fin d → ℚ) = 0 := by ext i; simp

theorem ratVecCast_mem_Icc {d : ℕ} (q : RatUnitBoxPt d) :
    ratVecCast q.val ∈ Set.Icc (0 : Fin d → ℝ) 1 :=
  ⟨fun i ↦ by simpa [ratVecCast] using (show (0 : ℝ) ≤
      (q.val i : ℝ) by exact_mod_cast (q.property i).1),
   fun i ↦ by simpa [ratVecCast] using (show (q.val i : ℝ) ≤ 1 by exact_mod_cast (q.property i).2)⟩

/-- Real-cast $[0, 1]^d$ membership and coordinatewise ordering for `p : RatAxisBoxIdx d`. -/
theorem ratAxisBoxIdx_mem_Icc {d : ℕ} (p : RatAxisBoxIdx d) :
    ratVecCast p.val.1 ∈ Set.Icc (0 : Fin d → ℝ) 1 ∧
      ratVecCast p.val.2 ∈ Set.Icc (0 : Fin d → ℝ) 1 ∧
      ∀ i, ratVecCast p.val.1 i ≤ ratVecCast p.val.2 i :=
  ⟨⟨fun i ↦ by simpa using (show (0 : ℝ) ≤ p.val.1 i by exact_mod_cast (p.property i).1),
    fun i ↦ by simpa using
      (show (p.val.1 i : ℝ) ≤ 1 by exact_mod_cast ((p.property i).2.1.trans (p.property i).2.2))⟩,
   ⟨fun i ↦ by simpa using
      (show (0 : ℝ) ≤ p.val.2 i by exact_mod_cast ((p.property i).1.trans (p.property i).2.1)),
    fun i ↦ by simpa using (show (p.val.2 i : ℝ) ≤ 1 by exact_mod_cast (p.property i).2.2)⟩,
   fun i ↦ by simpa using (show (p.val.1 i : ℝ) ≤ p.val.2 i by exact_mod_cast (p.property i).2.1)⟩

private lemma exists_rat_approx_left {N : ℕ} (u : Fin N → ℝ) {c δ : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hδ : 0 < δ) :
    ∃ q : ℚ, 0 ≤ q ∧ q ≤ 1 ∧ (q : ℝ) ≤ c ∧ c - δ < (q : ℝ) ∧
      ∀ k : Fin N, u k < (q : ℝ) ↔ u k < c := by
  rcases eq_or_lt_of_le hc0 with rfl | hc_pos
  · exact ⟨0, le_rfl, zero_le_one, by simp, by simpa using hδ, fun _ ↦ by simp⟩
  · classical
    let S : Finset ℝ := (Finset.univ.image u).filter (· < c)
    let L : ℝ := if hS : S.Nonempty then max (c - δ) (max 0 (S.sup' hS id)) else max (c - δ) 0
    have hL_lt : L < c := by
      dsimp only [L]; split_ifs with hS
      · exact max_lt (by linarith)
          (max_lt hc_pos ((Finset.sup'_lt_iff hS).mpr fun _ hz ↦ (Finset.mem_filter.mp hz).2))
      · exact max_lt (by linarith) hc_pos
    have hL_ge0 : 0 ≤ L := by
      dsimp only [L]; split_ifs <;>
        [exact (le_max_left 0 _).trans (le_max_right _ _); exact le_max_right _ _]
    have hL_gt : c - δ ≤ L := by dsimp only [L]; split_ifs <;> exact le_max_left _ _
    obtain ⟨q, hLq, hqc⟩ := exists_rat_btwn hL_lt
    refine ⟨q, by exact_mod_cast (hL_ge0.trans_lt hLq).le, by exact_mod_cast hqc.le.trans hc1,
      hqc.le, hL_gt.trans_lt hLq, fun k ↦ ⟨fun h ↦ h.trans hqc, fun hkc ↦ ?_⟩⟩
    have hkS : u k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem u (Finset.mem_univ k), hkc⟩
    have hleL : u k ≤ L := by
      dsimp only [L]; rw [dite_eq_left ⟨u k, hkS⟩]
      exact (Finset.le_sup' id hkS).trans ((le_max_right 0 _).trans (le_max_right _ _))
    exact hleL.trans_lt hLq

private lemma exists_ratAxisBox_approx {d N : ℕ} (P : Fin N → Fin d → ℝ)
    {x y : Fin d → ℝ} (hx : x ∈ Set.Icc (0 : Fin d → ℝ) 1) (hy : y ∈ Set.Icc (0 : Fin d → ℝ) 1)
    (hxy : ∀ i, x i ≤ y i) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : RatAxisBoxIdx d, (x = 0 → p.val.1 = 0) ∧
      |localDiscrepancy P (axisBox x y) -
        localDiscrepancy P (axisBox (ratVecCast p.val.1) (ratVecCast p.val.2))| ≤ (N : ℝ) * ε := by
  have hcont : Continuous fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ ∏ i : Fin d, (p.2 i - p.1 i) :=
    continuous_finsetProd Finset.univ fun i _ ↦
      ((continuous_apply i).comp continuous_snd).sub ((continuous_apply i).comp continuous_fst)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := (x, y))) ε hε
  have hex_pair : ∀ i : Fin d, ∃ q₁ q₂ : ℚ, 0 ≤ q₁ ∧ q₁ ≤ q₂ ∧ q₂ ≤ 1 ∧ (x i = 0 → q₁ = 0) ∧
      x i - δ < (q₁ : ℝ) ∧ (q₁ : ℝ) ≤ x i ∧ y i - δ < (q₂ : ℝ) ∧ (q₂ : ℝ) ≤ y i ∧
      (∀ k : Fin N, P k i < (q₁ : ℝ) ↔ P k i < x i) ∧
      (∀ k : Fin N, P k i < (q₂ : ℝ) ↔ P k i < y i) := fun i ↦ by
    obtain ⟨q₁, hq₁0, hq₁1, hq₁x, hq₁δ, hq₁P⟩ :=
      exists_rat_approx_left (fun k ↦ P k i) (hx.1 i) (hx.2 i) hδ_pos
    have hq₁z : x i = 0 → q₁ = 0 := fun hx0 ↦
      le_antisymm (by exact_mod_cast (hq₁x.trans_eq hx0)) hq₁0
    rcases eq_or_lt_of_le (hxy i) with hxy_eq | hxy_lt
    · exact ⟨q₁, q₁, hq₁0, le_rfl, hq₁1, hq₁z, hq₁δ, hq₁x, by linarith, by linarith,
        hq₁P, by simpa [hxy_eq] using hq₁P⟩
    · obtain ⟨q₂, _, hq₂1, hq₂y, hq₂δ, hq₂P⟩ := exists_rat_approx_left (fun k ↦ P k i)
        (hy.1 i) (hy.2 i) (lt_min hδ_pos (sub_pos.mpr hxy_lt))
      have hxq₂ : x i < (q₂ : ℝ) := by linarith [min_le_right δ (y i - x i)]
      exact ⟨q₁, q₂, hq₁0, by exact_mod_cast (hq₁x.trans hxq₂.le), hq₂1, hq₁z, hq₁δ, hq₁x,
        by linarith [min_le_left δ (y i - x i)], hq₂y, hq₁P, hq₂P⟩
  choose q₁ q₂ h0q₁ hq₁q₂ hq₂1 hq₁z hq₁δ hq₁x hq₂δ hq₂y hq₁P hq₂P using hex_pair
  let pIdx : RatAxisBoxIdx d := ⟨(q₁, q₂), fun i ↦ ⟨h0q₁ i, hq₁q₂ i, hq₂1 i⟩⟩
  refine ⟨pIdx, fun hx0 ↦ funext fun i ↦ hq₁z i (congrFun hx0 i), ?_⟩
  have hdist : dist (ratVecCast pIdx.val.1, ratVecCast pIdx.val.2) (x, y) < δ := by
    rw [Prod.dist_eq, max_lt_iff]; constructor <;> rw [dist_pi_lt_iff hδ_pos] <;> intro i <;>
      simp only [Real.dist_eq, ratVecCast_apply, abs_sub_lt_iff] <;> constructor <;>
      linarith [hq₁x i, hq₁δ i, hq₂y i, hq₂δ i]
  have hprod_lt : |(∏ i, (ratVecCast pIdx.val.2 i - ratVecCast pIdx.val.1 i)) -
      ∏ i, (y i - x i)| < ε := by simpa [Real.dist_eq] using hδ hdist
  obtain ⟨_, _, hp_le⟩ := ratAxisBoxIdx_mem_Icc pIdx
  have hpc : pointCount P (axisBox (ratVecCast pIdx.val.1) (ratVecCast pIdx.val.2)) =
      pointCount P (axisBox x y) := by
    classical simp only [pointCount_eq_card_filter]; congr 1; ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_axisBox, Set.mem_Ico]
    exact forall_congr' fun i ↦ and_congr (by rw [← not_lt, ← not_lt]; exact not_congr (hq₁P i k))
      (hq₂P i k)
  rw [localDiscrepancy_def, localDiscrepancy_def, hpc,
    volume_real_axisBox hxy, volume_real_axisBox hp_le]
  calc |((pointCount P (axisBox x y) : ℝ) - (N : ℝ) * ∏ i, (y i - x i)) -
        ((pointCount P (axisBox x y) : ℝ) -
          (N : ℝ) * ∏ i, (ratVecCast pIdx.val.2 i - ratVecCast pIdx.val.1 i))|
      = (N : ℝ) * |(∏ i, (ratVecCast pIdx.val.2 i - ratVecCast pIdx.val.1 i)) - ∏ i, (y i -
          x i)| := by
        rw [show ((pointCount P (axisBox x y) : ℝ) - (N : ℝ) * ∏ i, (y i - x i)) -
            ((pointCount P (axisBox x y) : ℝ) -
              (N : ℝ) * ∏ i, (ratVecCast pIdx.val.2 i - ratVecCast pIdx.val.1 i)) = (N : ℝ) *
            ((∏ i, (ratVecCast pIdx.val.2 i - ratVecCast pIdx.val.1 i)) - ∏ i, (y i - x i)) by ring,
          abs_mul, abs_of_nonneg (Nat.cast_nonneg N)]
    _ ≤ (N : ℝ) * ε := mul_le_mul_of_nonneg_left hprod_lt.le (Nat.cast_nonneg N)

/-- **Deterministic rational endpoint reduction for `linfStarDiscrepancy`**. -/
theorem linfStarDiscrepancy_eq_iSup_rat {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    linfStarDiscrepancy P =
      ⨆ q : RatUnitBoxPt d, |localDiscrepancy P (axisBox 0 (ratVecCast q.val))| := by
  have hb : BddAbove (range fun q : RatUnitBoxPt d ↦
      |localDiscrepancy P (axisBox 0 (ratVecCast q.val))|) := ⟨linfStarDiscrepancy P, by
    rintro _ ⟨q, rfl⟩; exact abs_localDiscrepancy_le_linfStarDiscrepancy P (ratVecCast_mem_Icc q)⟩
  refine le_antisymm ?_ (ciSup_le fun q ↦
    abs_localDiscrepancy_le_linfStarDiscrepancy P (ratVecCast_mem_Icc q))
  rw [linfStarDiscrepancy_def]
  refine csSup_le ⟨|localDiscrepancy P (axisBox 0 0)|, 0, ⟨le_rfl, fun _ ↦ zero_le_one⟩, rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩; by_contra! hlt
  set S : ℝ := ⨆ q : RatUnitBoxPt d, |localDiscrepancy P (axisBox 0 (ratVecCast q.val))|
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · simp [localDiscrepancy_def, pointCount_def] at hlt
    linarith [(abs_nonneg _).trans (le_ciSup hb default)]
  let ε : ℝ := (|localDiscrepancy P (axisBox 0 t)| - S) / (2 * (N : ℝ))
  obtain ⟨p, hp0, hdiff⟩ := exists_ratAxisBox_approx P ⟨le_rfl, fun _ ↦ zero_le_one⟩ ht
    (fun i ↦ ht.1 i) (show 0 < ε from div_pos (sub_pos.mpr hlt) (by positivity))
  let qPt : RatUnitBoxPt d :=
      ⟨p.val.2, fun i ↦ ⟨(p.property i).1.trans (p.property i).2.1, (p.property i).2.2⟩⟩
  rw [hp0 rfl, ratVecCast_zero] at hdiff
  have hNε : (N : ℝ) * ε = (|localDiscrepancy P (axisBox 0 t)| - S) / 2 := by
    dsimp only [ε]; field_simp [(Nat.cast_ne_zero.mpr hN_pos.ne' : (N : ℝ) ≠ 0)]
  linarith [abs_sub_abs_le_abs_sub (localDiscrepancy P (axisBox 0 t))
    (localDiscrepancy P (axisBox 0 (ratVecCast qPt.val))), le_ciSup hb qPt]

/-- **Deterministic rational endpoint reduction for `linfExtremeDiscrepancy`**. -/
theorem linfExtremeDiscrepancy_eq_iSup_rat {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    linfExtremeDiscrepancy P =
      ⨆ p : RatAxisBoxIdx d,
        |localDiscrepancy P (axisBox (ratVecCast p.val.1) (ratVecCast p.val.2))| := by
  have hb : BddAbove (range fun p : RatAxisBoxIdx d ↦
      |localDiscrepancy P (axisBox (ratVecCast p.val.1) (ratVecCast p.val.2))|) :=
    ⟨linfExtremeDiscrepancy P, by
      rintro _ ⟨p, rfl⟩; obtain ⟨hx', hy', hxy'⟩ := ratAxisBoxIdx_mem_Icc p
      exact abs_localDiscrepancy_le_linfExtremeDiscrepancy P hx' hy' hxy'⟩
  refine le_antisymm ?_ (ciSup_le fun p ↦ by
    obtain ⟨hx', hy', hxy'⟩ := ratAxisBoxIdx_mem_Icc p
    exact abs_localDiscrepancy_le_linfExtremeDiscrepancy P hx' hy' hxy')
  rw [linfExtremeDiscrepancy_def]
  refine csSup_le ⟨|localDiscrepancy P (axisBox 0 0)|, 0, ⟨le_rfl, fun _ ↦ zero_le_one⟩, 0,
    ⟨le_rfl, fun _ ↦ zero_le_one⟩, fun _ ↦ le_rfl, rfl⟩ ?_
  rintro _ ⟨x, hx, y, hy, hxy, rfl⟩; by_contra! hlt
  set S : ℝ := ⨆ p : RatAxisBoxIdx d,
    |localDiscrepancy P (axisBox (ratVecCast p.val.1) (ratVecCast p.val.2))|
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · simp [localDiscrepancy_def, pointCount_def] at hlt
    linarith [(abs_nonneg _).trans (le_ciSup hb default)]
  let ε : ℝ := (|localDiscrepancy P (axisBox x y)| - S) / (2 * (N : ℝ))
  obtain ⟨p, _, hdiff⟩ := exists_ratAxisBox_approx P hx hy hxy
    (show 0 < ε from div_pos (sub_pos.mpr hlt) (by positivity))
  have hNε : (N : ℝ) * ε = (|localDiscrepancy P (axisBox x y)| - S) / 2 := by
    dsimp only [ε]; field_simp [(Nat.cast_ne_zero.mpr hN_pos.ne' : (N : ℝ) ≠ 0)]
  linarith [abs_sub_abs_le_abs_sub (localDiscrepancy P (axisBox x y))
    (localDiscrepancy P (axisBox (ratVecCast p.val.1) (ratVecCast p.val.2))), le_ciSup hb p]

/-- Borel measurability of `P ↦ localDiscrepancy P B` for any measurable set `B`. -/
theorem measurable_localDiscrepancy {d N : ℕ} {B : Set (Fin d → ℝ)} (hB : MeasurableSet B) :
    Measurable fun P : Fin N → Fin d → ℝ ↦ localDiscrepancy P B := by
  have heq : (fun P : Fin N → Fin d → ℝ ↦ localDiscrepancy P B) =
      fun P ↦ (∑ k : Fin N, B.indicator (1 : (Fin d → ℝ) → ℝ) (P k)) -
        (N : ℝ) * volume.real B := by
    ext P; rw [localDiscrepancy_def, cast_pointCount_eq_sum_indicator]
  rw [heq]; exact (Finset.measurable_sum Finset.univ fun k _ ↦
    (measurable_const.indicator hB).comp (measurable_pi_apply k)).sub measurable_const

/-- Borel measurability of `linfStarDiscrepancy` on `(Fin N → Fin d → ℝ)`. -/
@[fun_prop] theorem measurable_linfStarDiscrepancy (d N : ℕ) :
    Measurable (linfStarDiscrepancy : (Fin N → Fin d → ℝ) → ℝ) := by
  simp_rw [funext (fun P : Fin N → Fin d → ℝ ↦ linfStarDiscrepancy_eq_iSup_rat P)]
  exact Measurable.iSup fun q ↦ continuous_abs.measurable.comp
    (measurable_localDiscrepancy (measurableSet_axisBox 0 (ratVecCast q.val)))

/-- Borel measurability of `linfExtremeDiscrepancy` on `(Fin N → Fin d → ℝ)`. -/
@[fun_prop] theorem measurable_linfExtremeDiscrepancy (d N : ℕ) :
    Measurable (linfExtremeDiscrepancy : (Fin N → Fin d → ℝ) → ℝ) := by
  simp_rw [funext (fun P : Fin N → Fin d → ℝ ↦ linfExtremeDiscrepancy_eq_iSup_rat P)]
  exact Measurable.iSup fun p ↦ continuous_abs.measurable.comp
    (measurable_localDiscrepancy (measurableSet_axisBox (ratVecCast p.val.1) (ratVecCast p.val.2)))

/-- Borel measurability of shifted window `linfStarDiscrepancy` on `ℕ → Fin d → ℝ`. -/
theorem measurable_window_linfStarDiscrepancy (d a N : ℕ) :
    Measurable fun ω : ℕ → Fin d → ℝ ↦
      linfStarDiscrepancy (fun k : Fin N ↦ ω (a + k.val + 1)) :=
  (measurable_linfStarDiscrepancy d N).comp
    (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (a + k.val + 1))

/-- Borel measurability of shifted window `linfExtremeDiscrepancy` on `ℕ → Fin d → ℝ`. -/
theorem measurable_window_linfExtremeDiscrepancy (d a N : ℕ) :
    Measurable fun ω : ℕ → Fin d → ℝ ↦
      linfExtremeDiscrepancy (fun k : Fin N ↦ ω (a + k.val + 1)) :=
  (measurable_linfExtremeDiscrepancy d N).comp
    (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (a + k.val + 1))

private noncomputable def starBoxRatClass (d : ℕ) : Set ((Fin d → ℝ) → ℝ) :=
  range fun q : RatUnitBoxPt d ↦ (axisBox 0 (ratVecCast q.val)).indicator (1 : (Fin d → ℝ) → ℝ)

private lemma countable_starBoxRatClass (d : ℕ) : (starBoxRatClass d).Countable := countable_range _

private lemma measurable_of_mem_starBoxRatClass {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : f ∈ starBoxRatClass d) : Measurable f := by
  obtain ⟨q, rfl⟩ :=
      hf; exact measurable_const.indicator (measurableSet_axisBox 0 (ratVecCast q.val))

private lemma abs_le_one_of_mem_starBoxRatClass {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : f ∈ starBoxRatClass d) (z : Fin d → ℝ) : |f z| ≤ 1 := by
  obtain ⟨q, rfl⟩ := hf; by_cases hz : z ∈ axisBox 0 (ratVecCast q.val) <;> simp [hz]

private lemma card_mul_empiricalSupDiscrepancy_starBoxRatClass {d N : ℕ}
    (P : Fin N → Fin d → ℝ) :
    (N : ℝ) * empiricalSupDiscrepancy (uniformCubeMeasure d) (starBoxRatClass d) P =
      linfStarDiscrepancy P := by
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · simp [linfStarDiscrepancy_eq_iSup_rat, localDiscrepancy_def, pointCount_def]
  · have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
    have hterm : ∀ q : RatUnitBoxPt d,
        let f := (axisBox 0 (ratVecCast q.val)).indicator (1 : (Fin d → ℝ) → ℝ)
        (N : ℝ) * |empiricalExpectation P f - ∫ z, f z ∂uniformCubeMeasure d| =
          |localDiscrepancy P (axisBox 0 (ratVecCast q.val))| := fun q ↦ by
      intro f
      have hint : ∫ z, f z ∂uniformCubeMeasure d = volume.real (axisBox 0 (ratVecCast q.val)) := by
        rw [integral_indicator_one (measurableSet_axisBox 0 (ratVecCast q.val)),
          uniformCubeMeasure_real_axisBox_zero (ratVecCast_mem_Icc q),
          volume_real_axisBox_zero (fun i ↦ (ratVecCast_mem_Icc q).1 i)]
      rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N), ← abs_mul]; congr 1
      rw [empiricalExpectation_def, Fintype.card_fin, hint, mul_sub,
        mul_inv_cancel_left₀ hN_ne, localDiscrepancy_def, cast_pointCount_eq_sum_indicator]
    rw [empiricalSupDiscrepancy_def, sSup_image', linfStarDiscrepancy_eq_iSup_rat]
    have hb : BddAbove (range fun q : RatUnitBoxPt d ↦
        |localDiscrepancy P (axisBox 0 (ratVecCast q.val))|) := ⟨linfStarDiscrepancy P, by
      rintro _ ⟨q, rfl⟩; exact abs_localDiscrepancy_le_linfStarDiscrepancy P (ratVecCast_mem_Icc q)⟩
    have hb_emp : BddAbove (range fun f : starBoxRatClass d ↦
        |empiricalExpectation P f.val - ∫ z, f.val z ∂uniformCubeMeasure d|) := ⟨2, by
      rintro _ ⟨⟨f, hf⟩, rfl⟩
      have hf_int : Integrable f (uniformCubeMeasure d) := Integrable.of_bound
        (measurable_of_mem_starBoxRatClass hf).aestronglyMeasurable 1 (ae_of_all _ fun z ↦ by
          simpa [Real.norm_eq_abs] using abs_le_one_of_mem_starBoxRatClass hf z)
      have h1 : |empiricalExpectation P f| ≤ 1 := by
        rw [empiricalExpectation_def, Fintype.card_fin, abs_mul,
          abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))]
        exact (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum fun j _ ↦ abs_le_one_of_mem_starBoxRatClass hf (P j)).trans_eq
            (by simp))) (inv_nonneg.mpr (Nat.cast_nonneg N))).trans_eq (inv_mul_cancel₀ hN_ne)
      have h2 : |∫ z, f z ∂uniformCubeMeasure d| ≤ 1 := (abs_integral_le_integral_abs).trans
        ((integral_mono hf_int.abs (integrable_const 1)
          (fun z ↦ abs_le_one_of_mem_starBoxRatClass hf z)).trans_eq
          (by rw [integral_const, probReal_univ, one_smul]))
      linarith [abs_sub (empiricalExpectation P f) (∫ z, f z ∂uniformCubeMeasure d)]⟩
    have : Nonempty (starBoxRatClass d) := ⟨⟨_, default, rfl⟩⟩
    refine le_antisymm ?_ ?_
    · rw [mul_comm, ← le_div_iff₀ (Nat.cast_pos.mpr hN_pos)]
      refine ciSup_le fun ⟨_, q, rfl⟩ ↦ (le_div_iff₀ (Nat.cast_pos.mpr hN_pos)).mpr ?_
      rw [mul_comm, hterm q]; exact le_ciSup hb q
    · exact ciSup_le fun q ↦ (hterm q).symm.trans_le
        (mul_le_mul_of_nonneg_left (le_ciSup hb_emp ⟨_, q, rfl⟩) (Nat.cast_nonneg N))

private lemma sum_dyadic_Icc_le_kiefer (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, (1 / 2 : ℝ) ^ k ≤ 1 ∧
      ∑ k ∈ Finset.Icc 1 K, (k : ℝ) * (1 / 2 : ℝ) ^ k ≤ 2 := by
  have h : ∀ m : ℕ, ∑ k ∈ Finset.Icc 1 m, (1 / 2 : ℝ) ^ k = 1 - (1 / 2 : ℝ) ^ m ∧
      ∑ k ∈ Finset.Icc 1 m, (k : ℝ) * (1 / 2 : ℝ) ^ k = 2 - ((m : ℝ) + 2) * (1 / 2 : ℝ) ^ m := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      have hins : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hins, Finset.sum_insert (by simp), Finset.sum_insert (by simp), ih.1, ih.2, pow_succ]
      push_cast; constructor <;> ring
  exact ⟨by linarith [(h K).1, (by positivity : 0 ≤ (1 / 2 : ℝ) ^ K)],
    by linarith [(h K).2, (by positivity : 0 ≤ ((K : ℝ) + 2) * (1 / 2 : ℝ) ^ K)]⟩

private lemma empiricalL2_covering_starBox_finset_le {d N : ℕ} (hN : 1 ≤ N)
    (P : Fin N → Fin d → ℝ) (F : Finset (RatUnitBoxPt d)) {S : Set (EmpiricalL2 P)}
    (h0S : (0 : EmpiricalL2 P) ∈ S)
    (hS_sub : S ⊆ insert (0 : EmpiricalL2 P) ((fun q : RatUnitBoxPt d ↦
      toEmpiricalL2 P ((axisBox 0 (ratVecCast q.val)).indicator 1)) '' (F : Set _)))
    (hF_sub : ∀ q ∈ F, toEmpiricalL2 P ((axisBox 0 (ratVecCast q.val)).indicator 1) ∈ S)
    (k : ℕ) (hk : 1 ≤ k) :
    √(Real.log (2 * ((Metric.coveringNumber (Real.toNNReal ((1 : ℝ) / 2 ^ k)) S).toNat : ℝ))) ≤
      √(Real.log 4 + (d : ℝ) * Real.log (2 * ((d : ℝ) + 1))) +
        √(2 * (d : ℝ) * Real.log 2) * (k : ℝ) := by
  classical
  let M : ℕ := d * 4 ^ k + 1
  let qCode : RatUnitBoxPt d → Fin d → Fin M := fun q i ↦
    ⟨((Finset.univ.filter fun j : Fin N ↦ 0 ≤ P j i ∧ P j i < q.val i).card * (M - 1)) / N, by
      have hc : (Finset.univ.filter fun j : Fin N ↦ 0 ≤ P j i ∧ P j i < q.val i).card ≤ N :=
        (Finset.card_le_univ _).trans_eq (by simp)
      have := Nat.div_le_of_le_mul (Nat.mul_le_mul_right (M - 1) hc); omega⟩
  let codeRep : (Fin d → Fin M) → ((Fin d → ℝ) → ℝ) := fun m ↦ if h : ∃ q ∈ F, qCode q = m then
    (axisBox 0 (ratVecCast (Classical.choose h).val)).indicator 1 else 0
  let C : Finset (EmpiricalL2 P) :=
    insert 0 ((F.image qCode).image fun m ↦ toEmpiricalL2 P (codeRep m))
  have hCS : (C : Set (EmpiricalL2 P)) ⊆ S := by
    rintro u hu; rcases Finset.mem_insert.mp (Finset.mem_coe.mp hu) with rfl | hu'
    · exact h0S
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hu'; obtain ⟨q, hqF, rfl⟩ := Finset.mem_image.mp hm
      have hex : ∃ q' ∈ F, qCode q' = qCode q := ⟨q, hqF, rfl⟩
      dsimp only [codeRep]; rw [dite_eq_left hex]; exact hF_sub _ (Classical.choose_spec hex).1
  have hdist_same_code : ∀ q₁ q₂ : RatUnitBoxPt d, qCode q₁ = qCode q₂ →
      empiricalL2Dist P ((axisBox 0 (ratVecCast q₁.val)).indicator 1)
        ((axisBox 0 (ratVecCast q₂.val)).indicator 1) ≤ (1 : ℝ) / 2 ^ k := fun q₁ q₂ hcode ↦ by
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · simp [empiricalL2Dist_def, empiricalExpectation_def]
    · have hM1_pos : 0 < M - 1 := by dsimp [M]; positivity
      have hcoord_diff : ∀ i : Fin d, ((Finset.univ.filter fun j : Fin N ↦
          (0 ≤ P j i ∧ P j i < q₁.val i) ≠ (0 ≤ P j i ∧ P j i < q₂.val i)).card : ℝ) ≤
          (N : ℝ) / (M - 1 : ℕ) := fun i ↦ by
        have hci := congrArg (fun f : Fin d → Fin M ↦ (f i).val) hcode; dsimp only [qCode] at hci
        let s : RatUnitBoxPt d → Finset (Fin N) := fun q ↦
          Finset.univ.filter fun j : Fin N ↦ 0 ≤ P j i ∧ P j i < q.val i
        have h_one : ∀ a b : RatUnitBoxPt d, a.val i ≤ b.val i → (s a).card * (M - 1) / N =
            (s b).card * (M - 1) / N → (Finset.univ.filter fun j : Fin N ↦
              (0 ≤ P j i ∧ P j i < a.val i) ≠ (0 ≤ P j i ∧ P j i < b.val i)).card * (M - 1) ≤ N :=
          fun a b hle hab ↦ by
            have hsub : s a ⊆ s b := fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j,
              (Finset.mem_filter.mp hj).2.1,
              (Finset.mem_filter.mp hj).2.2.trans_le (by exact_mod_cast hle)⟩
            have hcard : (Finset.univ.filter fun j : Fin N ↦ (0 ≤ P j i ∧ P j i < a.val i) ≠
                (0 ≤ P j i ∧ P j i < b.val i)).card ≤ (s b \ s a).card := Finset.card_le_card
              fun j hj ↦ by
                have hj' := (Finset.mem_filter.mp hj).2; rw [Finset.mem_sdiff]
                by_cases ha : j ∈ s a
                · exact absurd (propext ⟨fun _ ↦ hsub ha, fun _ ↦ ha⟩) (by simpa [s] using hj')
                · refine ⟨?_, ha⟩; by_contra hb
                  simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
                  exact hj' (propext ⟨fun h ↦ absurd h ha, fun h ↦ absurd h hb⟩)
            have hsdiff : (s b \ s a).card * (M - 1) ≤ N := by
              rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Nat.sub_mul]
              have hd1 := Nat.div_add_mod ((s b).card * (M - 1)) N
              have hd2 := Nat.div_add_mod ((s a).card * (M - 1)) N
              have hmod : ((s b).card * (M - 1)) % N < N := Nat.mod_lt _ (by omega)
              rw [← hab] at hd1; omega
            exact (Nat.mul_le_mul_right _ hcard).trans hsdiff
        rw [le_div_iff₀ (Nat.cast_pos.mpr hM1_pos)]; exact_mod_cast (by
          rcases le_total (q₁.val i) (q₂.val i) with hle | hle
          · exact h_one q₁ q₂ hle hci
          · simpa only [ne_comm] using h_one q₂ q₁ hle hci.symm)
      rw [← sq_le_sq₀ (empiricalL2Dist_nonneg _ _ _) (by positivity), empiricalL2Dist_sq,
        empiricalExpectation_def, Fintype.card_fin]
      let bad : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦
        (P j ∈ axisBox 0 (ratVecCast q₁.val)) ≠ (P j ∈ axisBox 0 (ratVecCast q₂.val))
      have hbad_sub : bad ⊆ Finset.univ.biUnion fun i : Fin d ↦ Finset.univ.filter fun j : Fin N ↦
          (0 ≤ P j i ∧ P j i < q₁.val i) ≠ (0 ≤ P j i ∧ P j i < q₂.val i) := fun j hj ↦ by
        by_contra hnot; refine (Finset.mem_filter.mp hj).2 ?_
        have hcoord : ∀ i : Fin d, (0 ≤ P j i ∧ P j i < q₁.val i) =
            (0 ≤ P j i ∧ P j i < q₂.val i) := fun i ↦ by_contra fun hne ↦ hnot <|
          Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
            Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩⟩
        simp only [mem_axisBox, Set.mem_Ico, Pi.zero_apply, ratVecCast_apply, hcoord]
      have hsum_le_bad : ∑ j : Fin N, (((axisBox 0 (ratVecCast q₁.val)).indicator
          (1 : (Fin d → ℝ) → ℝ) (P j)) - (axisBox 0 (ratVecCast q₂.val)).indicator
            (1 : (Fin d → ℝ) → ℝ) (P j)) ^ 2 ≤ (bad.card : ℝ) := by
        rw [← (by simp : ∑ j : Fin N, (if j ∈ bad then (1 : ℝ) else 0) = (bad.card : ℝ))]
        refine Finset.sum_le_sum fun j _ ↦ ?_; by_cases hb : j ∈ bad
        · have h01 : ∀ T : Set (Fin d → ℝ), 0 ≤ T.indicator (1 : (Fin d → ℝ) → ℝ) (P j) ∧
              T.indicator (1 : (Fin d → ℝ) → ℝ) (P j) ≤ 1 := fun T ↦ by
            by_cases hT : P j ∈ T <;> simp [hT]
          simp only [hb, ↓reduceIte]
          nlinarith [h01 (axisBox 0 (ratVecCast q₁.val)), h01 (axisBox 0 (ratVecCast q₂.val))]
        · have heq : (P j ∈ axisBox 0 (ratVecCast q₁.val)) =
            (P j ∈ axisBox 0 (ratVecCast q₂.val)) :=
            not_not.mp fun h ↦ hb (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
          simp [hb, Set.indicator, heq]
      have hbad_card : (bad.card : ℝ) ≤ (d : ℝ) * ((N : ℝ) / (M - 1 : ℕ)) :=
        ((Nat.cast_le.mpr ((Finset.card_le_card hbad_sub).trans Finset.card_biUnion_le)).trans
          (by simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
            hcoord_diff i)).trans_eq (by simp)
      have hM1_eq : ((M - 1 : ℕ) : ℝ) = (d : ℝ) * (4 : ℝ) ^ k := by
        rw [show M - 1 = d * 4 ^ k from rfl]; push_cast; ring
      refine (mul_le_mul_of_nonneg_left (hsum_le_bad.trans hbad_card) (by positivity)).trans_eq ?_
      rw [hM1_eq]; field_simp [(Nat.cast_pos.mpr hN : (0 : ℝ) < N).ne',
        (Nat.cast_ne_zero.mpr hd_pos.ne' : (d : ℝ) ≠ 0)]
      rw [show ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
  have hCcov : Metric.IsCover (Real.toNNReal ((1 : ℝ) / 2 ^ k)) S (C : Set (EmpiricalL2 P)) := by
    rw [Metric.isCover_iff_subset_iUnion_closedBall]; intro u hu
    rcases hS_sub hu with rfl | ⟨q, hqF, rfl⟩
    · exact mem_iUnion.mpr ⟨0, mem_iUnion.mpr
        ⟨Finset.mem_coe.mpr (Finset.mem_insert_self _ _), by simp [Metric.mem_closedBall]⟩⟩
    · have hex : ∃ q' ∈ F, qCode q' = qCode q := ⟨q, hqF, rfl⟩
      refine mem_iUnion.mpr ⟨toEmpiricalL2 P (codeRep (qCode q)), mem_iUnion.mpr
        ⟨Finset.mem_coe.mpr (Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨qCode q, Finset.mem_image.mpr ⟨q, hqF, rfl⟩, rfl⟩)), ?_⟩⟩
      rw [Metric.mem_closedBall, dist_toEmpiricalL2, Real.coe_toNNReal _ (by positivity)]
      dsimp only [codeRep]; rw [dite_eq_left hex]
      exact hdist_same_code q (Classical.choose hex) (Classical.choose_spec hex).2.symm
  have hcov_le : Metric.coveringNumber (Real.toNNReal ((1 : ℝ) / 2 ^ k)) S ≤ (C.card : ℕ∞) := by
    simpa only [Set.encard_coe_eq_coe_finsetCard] using hCcov.coveringNumber_le_encard hCS
  have htoNat : ((Metric.coveringNumber (Real.toNNReal ((1 : ℝ) / 2 ^ k)) S).toNat : ℝ) ≤
      2 * (M : ℝ) ^ d := by
    have hnat : C.card ≤ M ^ d + 1 := (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
      (Finset.card_image_le.trans ((Finset.card_le_univ (F.image qCode)).trans_eq (by simp))) 1)
    have hle_c : (Metric.coveringNumber (Real.toNNReal ((1 : ℝ) / 2 ^ k)) S).toNat ≤ C.card := by
      simpa using ENat.toNat_le_toNat hcov_le (ENat.natCast_ne_top C.card)
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (Nat.succ_pos _ : 0 < M)
    linarith [one_le_pow₀ (n := d) hM1, (Nat.cast_le.mpr hle_c :
      ((Metric.coveringNumber (Real.toNNReal ((1 : ℝ) / 2 ^ k)) S).toNat : ℝ) ≤ C.card),
      (by exact_mod_cast hnat : (C.card : ℝ) ≤ (M : ℝ) ^ d + 1)]
  have hpos : 0 < ((Metric.coveringNumber (Real.toNNReal ((1 : ℝ) / 2 ^ k)) S).toNat : ℝ) := by
    have hpos' : 0 < Metric.coveringNumber (Real.toNNReal ((1 : ℝ) / 2 ^ k)) S :=
      Metric.coveringNumber_pos_iff.mpr ⟨0, h0S⟩
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h0 ↦ hpos'.ne' ((ENat.natCast_toNat
      (ne_top_of_le_ne_top (ENat.natCast_ne_top C.card) hcov_le)).symm.trans (by rw [h0]; rfl)))
  have hM_le : (M : ℝ) ≤ 2 * ((d : ℝ) + 1) * (4 : ℝ) ^ k := by
    have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    rw [show (M : ℝ) = (d : ℝ) * (4 : ℝ) ^ k + 1 by dsimp [M]; push_cast; ring]
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  let a : ℝ := Real.log 4 + (d : ℝ) * Real.log (2 * ((d : ℝ) + 1))
  let b : ℝ := 2 * (d : ℝ) * Real.log 2
  have ha_nn : 0 ≤ a := add_nonneg (Real.log_nonneg (by norm_num))
    (mul_nonneg (Nat.cast_nonneg d) (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) d])))
  have hb_nn : 0 ≤ b := by dsimp [b]; positivity
  have hlog_le : Real.log (2 * ((Metric.coveringNumber (Real.toNNReal ((1 : ℝ) / 2 ^ k))
      S).toNat : ℝ)) ≤ a + b * (k : ℝ) := calc
    _ ≤ Real.log (4 * (2 * ((d : ℝ) + 1) * (4 : ℝ) ^ k) ^ d) :=
        Real.log_le_log (by positivity) (by linarith [pow_le_pow_left₀ (by positivity) hM_le d])
    _ = a + b * (k : ℝ) := by
        rcases Nat.eq_zero_or_pos d with rfl | _
        · simp [a, b]
        · have hl4 : Real.log 4 = 2 * Real.log 2 := by
            rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_mul
            (by positivity) (by positivity), Real.log_pow, hl4]; dsimp only [a, b]; rw [hl4]; ring
  have hk_le : √(b * (k : ℝ)) ≤ √b * (k : ℝ) := by
    rw [Real.sqrt_mul hb_nn]; refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg b)
    rw [← sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity), Real.sq_sqrt (by positivity)]
    nlinarith [(by exact_mod_cast hk : (1 : ℝ) ≤ k)]
  have hsqrt_add : √(a + b * (k : ℝ)) ≤ √a + √(b * (k : ℝ)) := by
    rw [← sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity),
      Real.sq_sqrt (add_nonneg ha_nn (mul_nonneg hb_nn (Nat.cast_nonneg k)))]
    nlinarith [Real.sq_sqrt ha_nn, Real.sq_sqrt (mul_nonneg hb_nn (Nat.cast_nonneg k)),
      Real.sqrt_nonneg a, Real.sqrt_nonneg (b * (k : ℝ))]
  exact (Real.sqrt_le_sqrt hlog_le).trans (hsqrt_add.trans (by linarith))

private lemma absEmpiricalRademacherComplexity_starBoxRatClass_le {d N : ℕ} (hN : 1 ≤ N)
    (P : Fin N → Fin d → ℝ) :
    absEmpiricalRademacherComplexity (starBoxRatClass d) P ≤ (12 / √(N : ℝ)) *
      (√(Real.log 4 + (d : ℝ) * Real.log (2 * ((d : ℝ) + 1))) +
        2 * √(2 * (d : ℝ) * Real.log 2)) := by
  classical
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let B : ℝ := √(Real.log 4 + (d : ℝ) * Real.log (2 * ((d : ℝ) + 1))) +
    2 * √(2 * (d : ℝ) * Real.log 2)
  let indQ : RatUnitBoxPt d → Fin N → ℝ := fun q j ↦
    (axisBox 0 (ratVecCast q.val)).indicator (1 : (Fin d → ℝ) → ℝ) (P j)
  let pickQ : (Fin N → ℝ) → RatUnitBoxPt d := fun v ↦
    if h : ∃ q : RatUnitBoxPt d, indQ q = v then Classical.choose h else default
  let FP : Finset (RatUnitBoxPt d) := ((Fintype.piFinset fun _ : Fin N ↦
    ({0, 1} : Finset ℝ)).filter fun v ↦ ∃ q : RatUnitBoxPt d, indQ q = v).image pickQ
  let ℱP : Finset ((Fin d → ℝ) → ℝ) :=
    insert 0 (FP.image fun q ↦ (axisBox 0 (ratVecCast q.val)).indicator (1 : (Fin d → ℝ) → ℝ))
  have h0 : (0 : (Fin d → ℝ) → ℝ) ∈ ℱP := Finset.mem_insert_self 0 _
  have hle_FP : absEmpiricalRademacherComplexity (starBoxRatClass d) P ≤
      absEmpiricalRademacherComplexity (ℱP : Set ((Fin d → ℝ) → ℝ)) P := by
    rw [absEmpiricalRademacherComplexity_def, absEmpiricalRademacherComplexity_def]
    refine Finset.expect_le_expect fun ε _ ↦ ?_; rw [← Finset.sup'_eq_csSup_image ℱP ⟨0, h0⟩]
    refine csSup_le ⟨_, ⟨(axisBox 0 (ratVecCast (default : RatUnitBoxPt d).val)).indicator 1,
      ⟨default, rfl⟩, rfl⟩⟩ ?_; rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
    have hv_bin : indQ q ∈ Fintype.piFinset fun _ : Fin N ↦ ({0, 1} : Finset ℝ) :=
      Fintype.mem_piFinset.mpr fun j ↦ by
        dsimp only [indQ]; by_cases hj : P j ∈ axisBox 0 (ratVecCast q.val) <;> simp [hj]
    have hex : ∃ q' : RatUnitBoxPt d, indQ q' = indQ q := ⟨q, rfl⟩
    have hf'_ℱP : (axisBox 0 (ratVecCast (pickQ (indQ q)).val)).indicator 1 ∈ ℱP :=
      Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨pickQ (indQ q),
        Finset.mem_image_of_mem pickQ (Finset.mem_filter.mpr ⟨hv_bin, hex⟩), rfl⟩)
    have hv_eq : ∀ j : Fin N, indQ (pickQ (indQ q)) j = indQ q j := fun j ↦ by
      dsimp only [pickQ]; rw [dite_eq_left hex]; exact congrFun (Classical.choose_spec hex) j
    simpa only [indQ, hv_eq] using Finset.le_sup' (s := ℱP) (fun g : (Fin d → ℝ) → ℝ ↦
      |((Fintype.card (Fin N) : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * g (P i))|) hf'_ℱP
  refine hle_FP.trans ?_
  have hdiam : ∀ f ∈ ℱP, ∀ g ∈ ℱP, empiricalL2Dist P f g ≤ 1 := fun f hf g hg ↦ by
    have h01 : ∀ h ∈ ℱP, ∀ z, 0 ≤ h z ∧ h z ≤ 1 := fun h hh z ↦ by
      rcases Finset.mem_insert.mp hh with rfl | hh'
      · exact ⟨le_rfl, zero_le_one⟩
      · obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hh'
        by_cases hz : z ∈ axisBox 0 (ratVecCast q.val) <;> simp [hz]
    rw [← sq_le_sq₀ (empiricalL2Dist_nonneg _ _ _) zero_le_one, empiricalL2Dist_sq, one_pow]
    exact (empiricalExpectation_mono (g := fun _ ↦ (1 : ℝ)) fun j ↦
      by nlinarith [h01 f hf (P j), h01 g hg (P j)]).trans_eq (empiricalExpectation_const P 1)
  let Z : EmpiricalL2 P → (Fin N → ℝ) → ℝ :=
    fun u ↦ normalizedRademacherProcess P ((toEmpiricalL2 P).symm u)
  let S : Finset (EmpiricalL2 P) := ℱP.map (toEmpiricalL2 P).toEmbedding
  have h0S : (0 : EmpiricalL2 P) ∈ S := Finset.mem_map.mpr ⟨0, h0, rfl⟩
  have hS : S.Nonempty := ⟨0, h0S⟩
  have hS_sub : (S : Set (EmpiricalL2 P)) ⊆ insert (0 : EmpiricalL2 P) ((fun q : RatUnitBoxPt d ↦
      toEmpiricalL2 P ((axisBox 0 (ratVecCast q.val)).indicator 1)) '' (FP : Set _)) := by
    rintro _ hu; obtain ⟨f, hf, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hu)
    rcases Finset.mem_insert.mp hf with rfl | hf'
    · exact mem_insert 0 _
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hf'; exact mem_insert_of_mem _ ⟨q, hq, rfl⟩
  have hFP_sub : ∀ q ∈ FP,
      toEmpiricalL2 P ((axisBox 0 (ratVecCast q.val)).indicator 1) ∈ (S : Set (EmpiricalL2 P)) :=
    fun q hq ↦ Finset.mem_coe.mpr (Finset.mem_map.mpr
      ⟨_, Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨q, hq, rfl⟩), rfl⟩)
  have hstep : ∀ K : ℕ, ∫ ω, S.sup' hS (fun u ↦ |Z u ω - Z 0 ω|)
      ∂(Measure.pi fun _ : Fin N ↦ TauCeti.Probability.rademacherMeasure) ≤
      6 * B + √(2 * Real.log (2 * S.card)) * (1 / 2 : ℝ) ^ K := fun K ↦ by
    have hdy := (isSubgaussianIncrementProcess_normalizedRademacherProcess
      P).integral_sup'_abs_sub_le_dyadicSum hS h0S zero_lt_one (fun u hu v hv ↦ by
        obtain ⟨f, hf, rfl⟩ := Finset.mem_map.mp hu; obtain ⟨g, hg, rfl⟩ := Finset.mem_map.mp hv
        exact hdiam f hf g hg) K
    rw [NNReal.coe_one, mul_one, one_mul] at hdy
    have hsum_le : ∑ k ∈ Finset.Icc 1 K, ((1 : ℝ) / 2 ^ k) * √(Real.log (2 *
        ((Metric.coveringNumber (Real.toNNReal ((1 : ℝ) / 2 ^ k))
          (S : Set (EmpiricalL2 P))).toNat : ℝ))) ≤ B := calc
      _ ≤ ∑ k ∈ Finset.Icc 1 K, ((1 : ℝ) / 2 ^ k) *
            (√(Real.log 4 + (d : ℝ) * Real.log (2 * ((d : ℝ) + 1))) +
              √(2 * (d : ℝ) * Real.log 2) * (k : ℝ)) :=
          Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
            (empiricalL2_covering_starBox_finset_le hN P FP h0S hS_sub hFP_sub k
              (Finset.mem_Icc.mp hk).1) (by positivity)
      _ = √(Real.log 4 + (d : ℝ) * Real.log (2 * ((d : ℝ) + 1))) *
            (∑ k ∈ Finset.Icc 1 K, (1 / 2 : ℝ) ^ k) +
          √(2 * (d : ℝ) * Real.log 2) * (∑ k ∈ Finset.Icc 1 K, (k : ℝ) * (1 / 2 : ℝ) ^ k) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [one_div_pow]; ring
      _ ≤ √(Real.log 4 + (d : ℝ) * Real.log (2 * ((d : ℝ) + 1))) * 1 +
            √(2 * (d : ℝ) * Real.log 2) * 2 := by
          gcongr; exacts [(sum_dyadic_Icc_le_kiefer K).1, (sum_dyadic_Icc_le_kiefer K).2]
      _ = B := by dsimp [B]; ring
    refine hdy.trans (le_of_le_of_eq
      (add_le_add (mul_le_mul_of_nonneg_left hsum_le (by norm_num)) le_rfl) ?_)
    rw [one_div_pow]; ring
  have hlim : ∫ ω, S.sup' hS (fun u ↦ |Z u ω - Z 0 ω|)
      ∂(Measure.pi fun _ : Fin N ↦ TauCeti.Probability.rademacherMeasure) ≤ 6 * B :=
    ge_of_tendsto (f := fun K : ℕ ↦ 6 * B + √(2 * Real.log (2 * S.card)) * (1 / 2 : ℝ) ^ K)
      (by simpa using tendsto_const_nhds.add ((tendsto_pow_atTop_nhds_zero_of_lt_one
        (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul _)) (Eventually.of_forall hstep)
  have hbr := integral_pi_rademacherMeasure_eq_expect (κ := Fin N)
    (fun ω ↦ S.sup' hS (fun u ↦ |Z u ω - Z 0 ω|))
  dsimp only at hbr; rw [hbr] at hlim
  have hc : 0 ≤ (√(N : ℝ))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hinv_eq : ((N : ℕ) : ℝ)⁻¹ = (√(N : ℝ))⁻¹ * (√(N : ℝ))⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg N)]
  rw [absEmpiricalRademacherComplexity_def, Fintype.card_fin]
  have h1 : ∀ ε : Fin N → ℤˣ, sSup ((fun f : (Fin d → ℝ) → ℝ ↦ |((N : ℕ) : ℝ)⁻¹ *
      ∑ i, ((ε i : ℤ) : ℝ) * f (P i)|) '' (ℱP : Set _)) ≤ (√(N : ℝ))⁻¹ * S.sup' hS
        (fun u ↦ |Z u (fun i ↦ ((ε i : ℤ) : ℝ)) - Z 0 (fun i ↦ ((ε i : ℤ) : ℝ))|) := fun ε ↦ by
    rw [← Finset.sup'_eq_csSup_image ℱP ⟨0, h0⟩]; refine Finset.sup'_le ⟨0, h0⟩ _ fun f hf ↦ ?_
    have heq_f : |((N : ℕ) : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * f (P i)| = (√(N : ℝ))⁻¹ *
        |Z (toEmpiricalL2 P f) (fun i ↦ ((ε i : ℤ) : ℝ)) -
          Z 0 (fun i ↦ ((ε i : ℤ) : ℝ))| := by
      have hZ0 : Z 0 (fun i ↦ ((ε i : ℤ) : ℝ)) = 0 := by simp [Z, normalizedRademacherProcess_def]
      rw [hZ0, sub_zero]; simp only [Z, Equiv.symm_apply_apply, normalizedRademacherProcess_def,
        Fintype.card_fin]; rw [hinv_eq, mul_assoc, abs_mul, abs_of_nonneg hc]
    rw [heq_f]; exact mul_le_mul_of_nonneg_left (Finset.le_sup' (s := S) (fun u ↦
      |Z u (fun i ↦ ((ε i : ℤ) : ℝ)) - Z 0 (fun i ↦ ((ε i : ℤ) : ℝ))|)
      (Finset.mem_map.mpr ⟨f, hf, rfl⟩)) hc
  have hB_nn : 0 ≤ B := by dsimp [B]; positivity
  exact ((Finset.expect_le_expect fun ε _ ↦ h1 ε).trans_eq (Finset.mul_expect _ _ _).symm).trans
    ((mul_le_mul_of_nonneg_left hlim hc).trans (by rw [div_eq_mul_inv]; nlinarith))

/-- **$O_d(\sqrt{N})$ expected $L_\infty$ star discrepancy** for any shifted window of length $N$
under `uniformCubeSeqMeasure d`. -/
theorem exists_integral_linfStarDiscrepancy_le_sqrt (d : ℕ) :
    ∃ C > 0, ∀ (a N : ℕ),
      ∫ ω, linfStarDiscrepancy (fun k : Fin N ↦ ω (a + k.val + 1)) ∂(uniformCubeSeqMeasure d) ≤
        C * Real.sqrt (N : ℝ) := by
  let B : ℝ := √(Real.log 4 + (d : ℝ) * Real.log (2 * ((d : ℝ) + 1))) +
    2 * √(2 * (d : ℝ) * Real.log 2)
  refine ⟨24 * B + 1, by dsimp [B]; positivity, fun a N ↦ ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · simp [linfStarDiscrepancy_eq_iSup_rat, localDiscrepancy_def, pointCount_def]
  · have : Nonempty (Fin N) := ⟨⟨0, hN_pos⟩⟩
    have hmp := measurePreserving_comp_uniformCubeSeqMeasure d
      (fun k₁ k₂ (h : a + k₁.val + 1 = a + k₂.val + 1) ↦ Fin.ext (by omega) :
        Function.Injective fun k : Fin N ↦ a + k.val + 1)
    rw [show ∫ ω, linfStarDiscrepancy (fun k : Fin N ↦ ω (a + k.val + 1))
        ∂(uniformCubeSeqMeasure d) = ∫ P : Fin N → Fin d → ℝ, linfStarDiscrepancy P
        ∂(Measure.pi fun _ : Fin N ↦ uniformCubeMeasure d) by
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
        (measurable_linfStarDiscrepancy d N).aestronglyMeasurable]]
    simp_rw [← card_mul_empiricalSupDiscrepancy_starBoxRatClass, integral_const_mul]
    have hsym := integral_empiricalSupDiscrepancy_le_two_mul_of_bdd (κ := Fin N)
      (uniformCubeMeasure d) (countable_starBoxRatClass d)
      (fun _ hf ↦ measurable_of_mem_starBoxRatClass hf) zero_le_one
      (fun _ hf z ↦ abs_le_one_of_mem_starBoxRatClass hf z)
    have hrad : absPopulationRademacherComplexity (Fin N) (uniformCubeMeasure d)
        (starBoxRatClass d) ≤ (12 / √(N : ℝ)) * B := by
      rw [absPopulationRademacherComplexity_def]
      refine (integral_mono (integrable_absEmpiricalRademacherComplexity_of_bdd
        (uniformCubeMeasure d) (countable_starBoxRatClass d)
        (fun _ hf ↦ measurable_of_mem_starBoxRatClass hf) zero_le_one
        (fun _ hf z ↦ abs_le_one_of_mem_starBoxRatClass hf z)) (integrable_const _)
        (fun P ↦ absEmpiricalRademacherComplexity_starBoxRatClass_le hN_pos P)).trans_eq
        (by rw [integral_const, probReal_univ, one_smul])
    have hN_pos_r : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
    have hdiv : (N : ℝ) / √(N : ℝ) = √(N : ℝ) := by
      rw [div_eq_iff (Real.sqrt_pos.mpr hN_pos_r).ne', Real.mul_self_sqrt hN_pos_r.le]
    have hmul_eq : (N : ℝ) * (2 * ((12 / √(N : ℝ)) * B)) = 24 * B * √(N : ℝ) := by
      calc (N : ℝ) * (2 * ((12 / √(N : ℝ)) * B)) = 24 * B * ((N : ℝ) / √(N : ℝ)) := by ring
        _ = 24 * B * √(N : ℝ) := by rw [hdiv]
    exact (mul_le_mul_of_nonneg_left (hsym.trans (mul_le_mul_of_nonneg_left hrad zero_le_two))
      hN_pos_r.le).trans (hmul_eq.trans_le (by nlinarith [Real.sqrt_nonneg (N : ℝ)]))

/-- Integrability of the shifted window `linfExtremeDiscrepancy` under
`uniformCubeSeqMeasure d`. -/
theorem integrable_window_linfExtremeDiscrepancy (d a N : ℕ) :
    Integrable (fun ω : ℕ → Fin d → ℝ ↦
      linfExtremeDiscrepancy (fun k : Fin N ↦ ω (a + k.val + 1))) (uniformCubeSeqMeasure d) := by
  refine Integrable.of_bound (measurable_window_linfExtremeDiscrepancy d a N).aestronglyMeasurable
    (N : ℝ) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (linfExtremeDiscrepancy_nonneg _),
    linfExtremeDiscrepancy_eq_iSup_rat]
  refine ciSup_le fun p ↦ abs_localDiscrepancy_le _ ?_
  obtain ⟨hx, hy, hxy⟩ := ratAxisBoxIdx_mem_Icc p; rw [volume_real_axisBox hxy]
  exact Finset.prod_le_one₀ (fun i _ ↦ sub_nonneg.mpr (hxy i)) fun i _ ↦ by
    have h1 : 0 ≤ ratVecCast p.val.1 i := hx.1 i; have h2 : ratVecCast p.val.2 i ≤ 1 :=
        hy.2 i; linarith

/-- **$O_d(\sqrt{N})$ expected $L_\infty$ extreme discrepancy** for any shifted window of length
$N$ under `uniformCubeSeqMeasure d`. -/
theorem exists_integral_linfExtremeDiscrepancy_le_sqrt (d : ℕ) :
    ∃ C > 0, ∀ (a N : ℕ),
      ∫ ω, linfExtremeDiscrepancy (fun k : Fin N ↦ ω (a + k.val + 1)) ∂(uniformCubeSeqMeasure d) ≤
        C * Real.sqrt (N : ℝ) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_integral_linfStarDiscrepancy_le_sqrt d
  refine ⟨(2 : ℝ) ^ d * C₀, by positivity, fun a N ↦ ?_⟩
  have hint_star : Integrable (fun ω : ℕ → Fin d → ℝ ↦
      (2 : ℝ) ^ d * linfStarDiscrepancy (fun k : Fin N ↦ ω (a + k.val + 1)))
      (uniformCubeSeqMeasure d) := Integrable.const_mul (Integrable.of_bound
    (measurable_window_linfStarDiscrepancy d a N).aestronglyMeasurable (N : ℝ)
    (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (linfStarDiscrepancy_nonneg _),
        linfStarDiscrepancy_eq_iSup_rat]
      refine ciSup_le fun q ↦ abs_localDiscrepancy_le _ ?_
      rw [volume_real_axisBox_zero fun i ↦ (ratVecCast_mem_Icc q).1 i]
      exact Finset.prod_le_one₀ (fun i _ ↦ (ratVecCast_mem_Icc q).1 i)
        (fun i _ ↦ (ratVecCast_mem_Icc q).2 i))) _
  exact (integral_mono (integrable_window_linfExtremeDiscrepancy d a N) hint_star fun _ ↦
      linfExtremeDiscrepancy_le_two_pow_mul_star _).trans
    ((integral_const_mul _ _).trans_le ((mul_le_mul_of_nonneg_left (hC₀ a N)
      (by positivity)).trans_eq (by ring)))

end ProbabilityTheory
