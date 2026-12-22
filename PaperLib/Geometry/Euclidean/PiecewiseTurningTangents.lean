module

public import PaperLib.Geometry.Euclidean.PlanarAngleLift
public import PaperLib.Geometry.Euclidean.PlanarCurvatureIsometry

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Piecewise-C² Turning-Tangents Theorem (Piecewise Hopf Umlaufsatz)

Defines piecewise-`C²` simple closed regular planar loops (both in `ℂ` via `PiecewiseC2Loop` and
in `EuclideanSpace ℝ (Fin 2)` via `EuclideanPiecewiseC2Loop`, allowing both general corners in
`(-π, π)` and `±π` cusps) and proves the Piecewise-`C²` Turning-Tangents Theorem under standard
Lean axioms: the sum of integrated smooth signed curvature and exterior turning angles equals
`±2π`. As consequences, any piecewise-`C²` loop with zero total smooth curvature has at least `2`
sharp corners (and at least `3` when cusp-free).

## Main declarations

* `EuclideanGeometry.cyclicPrevFin`: cyclic predecessor on `Fin n`.
* `EuclideanGeometry.PiecewiseC2Loop`: simple closed piecewise-`C²` regular planar loop in `ℂ`
  with exterior turning angles in `[-π, π]` (including `±π` cusps), together with
  `arcCurvatureIntegral`, `totalSmoothCurvature`, `totalExteriorTurning`, `totalTurning`, and
  `sharpCornerCount`.
* `EuclideanGeometry.EuclideanPiecewiseC2Loop`: simple closed piecewise-`C²` regular planar loop
  in `EuclideanSpace ℝ (Fin 2)` converting to `PiecewiseC2Loop` via `toComplexLoop` with
  `toComplexLoop_totalSmoothCurvature`.
* `EuclideanGeometry.piecewise_turning_tangents`: `L.totalTurning = 2π ∨ L.totalTurning = -2π`.
* `EuclideanGeometry.abs_totalTurning_eq_two_pi`: `|L.totalTurning| = 2π`.
* `EuclideanGeometry.two_le_sharpCornerCount_of_totalSmoothCurvature_eq_zero`: `2 ≤ v⋆` when
  `L.totalSmoothCurvature = 0`.
* `EuclideanGeometry.three_le_sharpCornerCount_of_totalSmoothCurvature_eq_zero_of_no_cusp`:
  `3 ≤ v⋆` when `L.totalSmoothCurvature = 0` and no cusps occur.
* `EuclideanGeometry.unitCircleLoop`, `EuclideanGeometry.unitCircleLoop_totalTurning`: concrete
  benchmark witness.

## References

* Gábor Domokos, Ákos G. Horváth, Krisztina Regős, *A two-vertex theorem for normal tilings*,
  arXiv:2110.02323 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped Real InnerProductSpace EuclideanSpace

namespace EuclideanGeometry

/-! ### Section 1: Piecewise-`C²` Loops in `ℂ` and `EuclideanSpace ℝ (Fin 2)` -/

section PiecewiseLoop

/-- Cyclic predecessor `i - 1 mod n` on `Fin n`. -/
def cyclicPrevFin {n : ℕ} (i : Fin n) : Fin n :=
  ⟨if i.val = 0 then n - 1 else i.val - 1, by split_ifs <;> omega⟩

theorem cyclicPrevFin_def {n : ℕ} (i : Fin n) :
    cyclicPrevFin i = ⟨if i.val = 0 then n - 1 else i.val - 1, by split_ifs <;> omega⟩ := by rfl

private lemma cyclicPrevFin_succ_of_zero {n : ℕ} {i : Fin n} (hi : i.val = 0) :
    (cyclicPrevFin i).succ = Fin.last n := Fin.ext (by simp [cyclicPrevFin_def, hi]; omega)

private lemma cyclicPrevFin_succ_of_pos {n : ℕ} {i : Fin n} (hi : 0 < i.val) :
    (cyclicPrevFin i).succ = i.castSucc :=
  Fin.ext (by simp [cyclicPrevFin_def, Nat.ne_of_gt hi]; omega)

private lemma ev_lt {c : ℝ} (hc : 0 < c) : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < c :=
  nhdsWithin_le_nhds (Iio_mem_nhds hc)

private lemma mul_smul_im (a b : ℂ) (r : ℝ) : (a * (r • b)).im = r * (a * b).im := by
  rw [Complex.real_smul, mul_left_comm, Complex.mul_im]; simp

/-- A `period`-periodic simple closed piecewise-`C²` regular planar curve in `ℂ`, partitioned at
strictly increasing nodes `0 = t₀ < t₁ < ⋯ < t_n = period` into `C²` regular arcs with exterior
turning angles in `[-π, π]` (principal argument at non-cusp corners, and `±π` matching the local
secant semicircle at cusps). -/
structure PiecewiseC2Loop where
  /-- Positive period `T > 0` of the closed curve. -/
  period : ℝ
  /-- Positivity of the period. -/
  period_pos : 0 < period
  /-- Number `n ≥ 1` of smooth `C²` boundary arcs. -/
  numArcs : ℕ
  /-- At least one smooth arc. -/
  numArcs_pos : 0 < numArcs
  /-- Partition nodes `0 = t₀ < t₁ < ⋯ < t_n = period`. -/
  nodes : Fin (numArcs + 1) → ℝ
  /-- First node is `0`. -/
  nodes_zero : nodes 0 = 0
  /-- Last node equals `period`. -/
  nodes_last : nodes (Fin.last numArcs) = period
  /-- Nodes are strictly increasing. -/
  nodes_strictMono : StrictMono nodes
  /-- Periodic simple closed curve `ℝ → ℂ`. -/
  curve : ℝ → ℂ
  /-- Periodicity `curve (t + period) = curve t`. -/
  periodic : Function.Periodic curve period
  /-- Global continuity of `curve`. -/
  continuous : Continuous curve
  /-- Simplicity: `curve` is injective on `[0, period)`. -/
  injOn : InjOn curve (Ico 0 period)
  /-- Smooth `C²` extensions of the individual arcs. -/
  arc : Fin numArcs → ℝ → ℂ
  /-- Each arc extension is `C²`. -/
  arc_contDiff : ∀ i, ContDiff ℝ 2 (arc i)
  /-- `curve` coincides with `arc i` on `[t_i, t_{i+1}]`. -/
  arc_eq : ∀ i, EqOn curve (arc i) (Icc (nodes i.castSucc) (nodes i.succ))
  /-- Regularity: nonvanishing velocity along each closed arc interval. -/
  arc_regular : ∀ i, ∀ t ∈ Icc (nodes i.castSucc) (nodes i.succ), deriv (arc i) t ≠ 0
  /-- Exterior turning angle at node `i` in `[-π, π]`. -/
  turningAngle : Fin numArcs → ℝ
  /-- Exterior turning angles lie in `[-π, π]`. -/
  turningAngle_mem : ∀ i, turningAngle i ∈ Icc (-Real.pi) Real.pi
  /-- Principal argument formula at every non-cusp corner. -/
  turningAngle_noncusp : ∀ i,
    complexUnitDir (deriv (arc i) (nodes i.castSucc)) ≠
      -complexUnitDir (deriv (arc (cyclicPrevFin i)) (nodes (cyclicPrevFin i).succ)) →
    turningAngle i = Complex.arg (starRingEnd ℂ (complexUnitDir
      (deriv (arc (cyclicPrevFin i)) (nodes (cyclicPrevFin i).succ))) *
      complexUnitDir (deriv (arc i) (nodes i.castSucc)))
  /-- Slit-plane secant sign condition at every `±π` cusp corner (covering both keratoid and
  rhamphoid cusps): whenever a local corner secant is orthogonal to the incoming tangent, its
  cross-product with the incoming tangent has the sign of `turningAngle i`. -/
  turningAngle_cusp : ∀ i,
    complexUnitDir (deriv (arc i) (nodes i.castSucc)) =
      -complexUnitDir (deriv (arc (cyclicPrevFin i)) (nodes (cyclicPrevFin i).succ)) →
    (turningAngle i = Real.pi ∨ turningAngle i = -Real.pi) ∧
      ∃ δ > 0, ∀ s ∈ Ico (nodes i.castSucc - δ) (nodes i.castSucc),
        ∀ t ∈ Ioc (nodes i.castSucc) (nodes i.castSucc + δ),
        (starRingEnd ℂ (complexUnitDir
          (deriv (arc (cyclicPrevFin i)) (nodes (cyclicPrevFin i).succ))) *
          (curve t - curve s)).re = 0 →
        0 < turningAngle i * (starRingEnd ℂ (complexUnitDir
          (deriv (arc (cyclicPrevFin i)) (nodes (cyclicPrevFin i).succ))) *
          (curve t - curve s)).im

namespace PiecewiseC2Loop

/-- Outgoing unit tangent vector at node `i`. -/
noncomputable def outUnitTangent (L : PiecewiseC2Loop) (i : Fin L.numArcs) : ℂ :=
  complexUnitDir (deriv (L.arc i) (L.nodes i.castSucc))

theorem outUnitTangent_def (L : PiecewiseC2Loop) (i : Fin L.numArcs) :
    L.outUnitTangent i = complexUnitDir (deriv (L.arc i) (L.nodes i.castSucc)) := by rfl

/-- Incoming unit tangent vector at node `i`. -/
noncomputable def inUnitTangent (L : PiecewiseC2Loop) (i : Fin L.numArcs) : ℂ :=
  complexUnitDir (deriv (L.arc (cyclicPrevFin i)) (L.nodes (cyclicPrevFin i).succ))

theorem inUnitTangent_def (L : PiecewiseC2Loop) (i : Fin L.numArcs) :
    L.inUnitTangent i =
      complexUnitDir (deriv (L.arc (cyclicPrevFin i)) (L.nodes (cyclicPrevFin i).succ)) := by rfl

/-- Integrated turning along the `i`-th smooth arc. -/
noncomputable def arcCurvatureIntegral (L : PiecewiseC2Loop) (i : Fin L.numArcs) : ℝ :=
  TauCeti.turningIntegral (L.arc i) (L.nodes i.castSucc) (L.nodes i.succ)

theorem arcCurvatureIntegral_def (L : PiecewiseC2Loop) (i : Fin L.numArcs) :
    L.arcCurvatureIntegral i =
      TauCeti.turningIntegral (L.arc i) (L.nodes i.castSucc) (L.nodes i.succ) := by rfl

/-- Sum of smooth integrated curvatures over all arcs of `L`. -/
noncomputable def totalSmoothCurvature (L : PiecewiseC2Loop) : ℝ :=
  ∑ i : Fin L.numArcs, L.arcCurvatureIntegral i

theorem totalSmoothCurvature_def (L : PiecewiseC2Loop) :
    L.totalSmoothCurvature = ∑ i : Fin L.numArcs, L.arcCurvatureIntegral i := by rfl

/-- Sum of exterior turning angles over all nodes of `L`. -/
def totalExteriorTurning (L : PiecewiseC2Loop) : ℝ := ∑ i : Fin L.numArcs, L.turningAngle i

theorem totalExteriorTurning_def (L : PiecewiseC2Loop) :
    L.totalExteriorTurning = ∑ i : Fin L.numArcs, L.turningAngle i := by rfl

/-- Total turning `totalSmoothCurvature + totalExteriorTurning` of `L`. -/
noncomputable def totalTurning (L : PiecewiseC2Loop) : ℝ :=
  L.totalSmoothCurvature + L.totalExteriorTurning

theorem totalTurning_def (L : PiecewiseC2Loop) :
    L.totalTurning = L.totalSmoothCurvature + L.totalExteriorTurning := by rfl

/-- Number of nodes of `L` with nonzero exterior turning angle. -/
noncomputable def sharpCornerCount (L : PiecewiseC2Loop) : ℕ :=
  (@Finset.filter (Fin L.numArcs) (fun i ↦ L.turningAngle i ≠ 0) (Classical.decPred _)
    Finset.univ).card

theorem sharpCornerCount_def (L : PiecewiseC2Loop) :
    L.sharpCornerCount = (@Finset.filter (Fin L.numArcs) (fun i ↦ L.turningAngle i ≠ 0)
      (Classical.decPred _) Finset.univ).card := by rfl

private def IsDiagLift (L : PiecewiseC2Loop) (ε a b : ℝ) (φ : ℝ → ℝ) : Prop :=
  ContinuousOn φ (Icc a b) ∧
    ∀ t ∈ Icc a b, Complex.exp (Complex.I * (φ t : ℂ)) =
      complexUnitDir (L.curve (t + ε) - L.curve t)

private lemma IsDiagLift.mono {L : PiecewiseC2Loop} {ε a b a' b' : ℝ} {φ : ℝ → ℝ}
    (h : L.IsDiagLift ε a b φ) (ha : a ≤ a') (hb : b' ≤ b) : L.IsDiagLift ε a' b' φ :=
  ⟨h.1.mono (Icc_subset_Icc ha hb), fun t ht ↦ h.2 t ⟨ha.trans ht.1, ht.2.trans hb⟩⟩

private lemma IsDiagLift.shift_period {L : PiecewiseC2Loop} {ε a b : ℝ} {φ : ℝ → ℝ}
    (h : L.IsDiagLift ε (a + L.period) (b + L.period) φ) :
    L.IsDiagLift ε a b (fun t ↦ φ (t + L.period)) :=
  ⟨h.1.comp (continuous_id.add continuous_const).continuousOn
      fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩, fun t ht ↦ by
    rw [h.2 _ ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      show t + L.period + ε = (t + ε) + L.period by ring, L.periodic, L.periodic]⟩

private lemma IsDiagLift.toCorner {L : PiecewiseC2Loop} {ε p : ℝ} {φ : ℝ → ℝ} {γ₁ γ₂ : ℝ → ℂ}
    (hφ : L.IsDiagLift ε (p - ε) p φ)
    (hm : ∀ s ∈ Icc 0 ε, L.curve (p + s) - L.curve (p - (ε - s)) =
      γ₂ (p + s) - γ₁ (p - (ε - s))) :
    ContinuousOn (fun s ↦ φ (p - ε + s)) (Icc 0 ε) ∧
      ∀ s ∈ Icc 0 ε, Complex.exp (Complex.I * (φ (p - ε + s) : ℂ)) =
        complexUnitDir (γ₂ (p + s) - γ₁ (p - (ε - s))) :=
  ⟨hφ.1.comp (continuous_const.add continuous_id).continuousOn
      fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩, fun s hs ↦ by
    rw [hφ.2 (p - ε + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩,
      show p - ε + s + ε = p + s by ring, show p - ε + s = p - (ε - s) by ring, hm s hs]⟩

private lemma curve_sub_ne_zero (L : PiecewiseC2Loop) {x y : ℝ}
    (h1 : x < y) (h2 : y - x < L.period) : L.curve y - L.curve x ≠ 0 := by
  intro h0; set q₁ : ℤ := ⌊x / L.period⌋; set q₂ : ℤ := ⌊y / L.period⌋
  have hmem : ∀ z : ℝ, z + ((-⌊z / L.period⌋ : ℤ) : ℝ) * L.period ∈ Ico 0 L.period := fun z ↦ by
    have := (le_div_iff₀ L.period_pos).mp (Int.floor_le (z / L.period))
    have := (div_lt_iff₀ L.period_pos).mp (Int.lt_floor_add_one (z / L.period))
    push_cast; exact ⟨by linarith, by linarith⟩
  have hxy' := L.injOn (hmem x) (hmem y) (by
    rw [L.periodic.int_mul (-q₁) x, L.periodic.int_mul (-q₂) y, sub_eq_zero.mp h0])
  have hdiff : y - x = ((q₂ - q₁ : ℤ) : ℝ) * L.period := by push_cast at hxy' ⊢; linarith
  have : (0 : ℤ) < q₂ - q₁ := by
    exact_mod_cast (by nlinarith [L.period_pos] : (0 : ℝ) < (q₂ - q₁ : ℤ))
  have : q₂ - q₁ < (1 : ℤ) := by
    exact_mod_cast (by nlinarith [L.period_pos] : ((q₂ - q₁ : ℤ) : ℝ) < 1)
  omega

private lemma eventually_arc_sub_bound (L : PiecewiseC2Loop) (i : Fin L.numArcs) {a b η : ℝ}
    (hab : a < b) (ha : L.nodes i.castSucc ≤ a) (hb : b ≤ L.nodes i.succ) (hη : 0 < η) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < b - a ∧ ∀ φ : ℝ → ℝ, L.IsDiagLift ε a (b - ε) φ →
      |(φ (b - ε) - φ a) - TauCeti.turningIntegral (L.arc i) a b| < η := by
  filter_upwards [self_mem_nhdsWithin, eventually_arc_secant_angle_bound hab (L.arc_contDiff i)
    (fun t ht ↦ L.arc_regular i t ⟨ha.trans ht.1, ht.2.trans hb⟩) hη]
    with ε (hε : 0 < ε) ⟨hε_lt, _, hbound⟩
  refine ⟨hε_lt, fun φ hφ ↦ hbound φ hφ.1 fun t ht ↦ ?_⟩
  rw [hφ.2 t ht, L.arc_eq i ⟨by linarith [ht.1], by linarith [ht.2]⟩,
    L.arc_eq i ⟨by linarith [ht.1], by linarith [ht.2]⟩]

private lemma eventually_node_bound (L : PiecewiseC2Loop) (i : Fin L.numArcs) {η : ℝ}
    (hη : 0 < η) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ φ : ℝ → ℝ, L.IsDiagLift ε (L.nodes i.castSucc - ε)
        (L.nodes i.castSucc) φ →
      |(φ (L.nodes i.castSucc) - φ (L.nodes i.castSucc - ε)) - L.turningAngle i| < η := by
  set p := L.nodes i.castSucc; set j := cyclicPrevFin i
  set c : ℝ := if i.val = 0 then L.period else 0
  have hj_lt := L.nodes_strictMono (Fin.castSucc_lt_succ (i := j))
  have hi_lt := L.nodes_strictMono (Fin.castSucc_lt_succ (i := i))
  have hp_prev : p + c = L.nodes j.succ := by
    by_cases hi0 : i.val = 0
    · rw [cyclicPrevFin_succ_of_zero hi0, L.nodes_last]
      dsimp only [p, c]; rw [ite_eq_left_iff.mpr fun h ↦ (h hi0).elim,
        show i.castSucc = 0 from Fin.ext (by simpa using hi0), L.nodes_zero, zero_add]
    · rw [cyclicPrevFin_succ_of_pos (Nat.pos_of_ne_zero hi0)]
      dsimp only [p, c]; rw [ite_eq_right_iff.mpr fun h ↦ (hi0 h).elim, add_zero]
  let γ₁ : ℝ → ℂ := fun t ↦ L.arc j (t + c)
  have hγj1 : ContDiff ℝ 1 (L.arc j) := (L.arc_contDiff j).of_le (by norm_num)
  have hγ₁ : ContDiff ℝ 1 γ₁ := hγj1.comp (contDiff_id.add contDiff_const)
  have hγ₂ : ContDiff ℝ 1 (L.arc i) := (L.arc_contDiff i).of_le (by norm_num)
  have hcur1 : ∀ t ∈ Icc (p - (L.nodes j.succ - L.nodes j.castSucc)) p, L.curve t = γ₁ t :=
    fun t ht ↦ by
      rw [show L.curve t = L.curve (t + c) by
        dsimp only [c]; split_ifs <;> [exact (L.periodic t).symm; rw [add_zero]]]
      exact L.arc_eq j ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hjoin : γ₁ p = L.arc i p :=
    (hcur1 p ⟨by linarith, le_rfl⟩).symm.trans (L.arc_eq i ⟨le_rfl, hi_lt.le⟩)
  have hd1 : deriv γ₁ p = deriv (L.arc j) (L.nodes j.succ) := by
    rw [← hp_prev]; simpa [Function.comp_def, γ₁] using
      ((hγj1.differentiable one_ne_zero (p + c)).hasDerivAt.scomp p
        ((hasDerivAt_id' p).add_const c)).deriv
  have hv₁ : deriv γ₁ p ≠ 0 := hd1 ▸ L.arc_regular j _ (right_mem_Icc.mpr hj_lt.le)
  have hv₂ := L.arc_regular i _ (left_mem_Icc.mpr hi_lt.le)
  set d_arc := min (L.nodes j.succ - L.nodes j.castSucc) (L.nodes i.succ - p)
  have hd_arc := lt_min (sub_pos.mpr hj_lt) (sub_pos.mpr hi_lt)
  have hmatch : ∀ {ε s : ℝ}, 0 < ε → ε < d_arc → s ∈ Icc 0 ε →
      L.curve (p + s) - L.curve (p - (ε - s)) = L.arc i (p + s) - γ₁ (p - (ε - s)) :=
    fun {ε s} _ hεd hs ↦ by
      have := hεd.trans_le (min_le_right _ _); have := hεd.trans_le (min_le_left _ _)
      rw [L.arc_eq i ⟨by linarith [hs.1], by linarith [hs.2]⟩,
        hcur1 _ ⟨by linarith [hs.1], by linarith [hs.2]⟩]
  by_cases hcusp : L.outUnitTangent i = -L.inUnitTangent i
  · obtain ⟨hθ, δ, hδ, hside⟩ := L.turningAngle_cusp i hcusp
    set δ' := min δ d_arc
    have hside' : ∀ s ∈ Ico (p - δ') p, ∀ t ∈ Ioc p (p + δ'),
        (starRingEnd ℂ (complexUnitDir (deriv γ₁ p)) * (L.arc i t - γ₁ s)).re = 0 →
        0 < L.turningAngle i * (starRingEnd ℂ (complexUnitDir (deriv γ₁ p)) *
          (L.arc i t - γ₁ s)).im := fun s hs t ht hre ↦ by
      have : δ' ≤ δ := min_le_left _ _
      have : δ' ≤ L.nodes i.succ - p := (min_le_right _ _).trans (min_le_right _ _)
      have : δ' ≤ L.nodes j.succ - L.nodes j.castSucc := (min_le_right _ _).trans (min_le_left _ _)
      rw [hd1, ← L.arc_eq i ⟨by linarith [ht.1], by linarith [ht.2]⟩,
        ← hcur1 s ⟨by linarith [hs.1], by linarith [hs.2]⟩] at hre ⊢
      exact hside s ⟨by linarith [hs.1], hs.2⟩ t ⟨ht.1, by linarith [ht.2]⟩ hre
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hd_arc),
      nhdsWithin_le_nhds (Iio_mem_nhds L.period_pos), eventually_cusp_corner_angle_bound hγ₁ hγ₂
        hjoin hv₁ hv₂ (by rw [hd1]; exact hcusp) hθ (lt_min hδ hd_arc) hside' hη]
      with ε (hε_pos : 0 < ε) (hε_d : ε < d_arc) (hε_T : ε < L.period) hbound φ hφ
    have hok := hφ.toCorner fun s hs ↦ hmatch hε_pos hε_d hs
    simpa [sub_add_cancel, add_zero] using hbound (fun s hs ↦ by
      rw [← hmatch hε_pos hε_d hs]; exact L.curve_sub_ne_zero (by linarith) (by linarith))
      _ hok.1 hok.2
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hd_arc),
      eventually_noncusp_corner_angle_bound hγ₁ hγ₂ hjoin hv₁ hv₂ (by rw [hd1]; exact hcusp) hη]
      with ε (hε_pos : 0 < ε) (hε_d : ε < d_arc) ⟨_, hbound⟩ φ hφ
    have hok := hφ.toCorner fun s hs ↦ hmatch hε_pos hε_d hs
    rw [show L.turningAngle i = Complex.arg (starRingEnd ℂ (complexUnitDir (deriv γ₁ p)) *
        complexUnitDir (deriv (L.arc i) p)) by rw [hd1]; exact L.turningAngle_noncusp i hcusp]
    simpa [sub_add_cancel, add_zero] using hbound _ hok.1 hok.2

private lemma eventually_smooth_corner_bound (L : PiecewiseC2Loop) (i : Fin L.numArcs) {t₀ η : ℝ}
    (h1 : L.nodes i.castSucc < t₀) (h2 : t₀ < L.nodes i.succ) (hη : 0 < η) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ φ : ℝ → ℝ, L.IsDiagLift ε (t₀ - ε) t₀ φ →
      |(φ t₀ - φ (t₀ - ε)) - 0| < η := by
  have hγ : ContDiff ℝ 1 (L.arc i) := (L.arc_contDiff i).of_le (by norm_num)
  have hv := L.arc_regular i t₀ ⟨h1.le, h2.le⟩
  have hnc : complexUnitDir (deriv (L.arc i) t₀) ≠ -complexUnitDir (deriv (L.arc i) t₀) :=
    fun h ↦ by
      have := norm_complexUnitDir hv
      rw [(mul_eq_zero.mp (show (2 : ℂ) * complexUnitDir (deriv (L.arc i) t₀) = 0 by
        linear_combination h)).resolve_left two_ne_zero, norm_zero] at this; norm_num at this
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (lt_min (sub_pos.mpr h1) (sub_pos.mpr h2))),
    eventually_noncusp_corner_angle_bound hγ hγ rfl hv hv hnc hη]
    with ε (hε_pos : 0 < ε) (hε_d : ε < min (t₀ - L.nodes i.castSucc) (L.nodes i.succ - t₀))
      ⟨_, hbound⟩ φ hφ
  have := hε_d.trans_le (min_le_left _ _); have := hε_d.trans_le (min_le_right _ _)
  have hok := hφ.toCorner (γ₁ := L.arc i) (γ₂ := L.arc i) fun s hs ↦ by
    rw [L.arc_eq i ⟨by linarith [hs.1], by linarith [hs.2]⟩,
      L.arc_eq i ⟨by linarith [hs.1], by linarith [hs.2]⟩]
  rw [← show Complex.arg (starRingEnd ℂ (complexUnitDir (deriv (L.arc i) t₀)) *
      complexUnitDir (deriv (L.arc i) t₀)) = 0 by
    rw [complexUnitDir_mul_conj_self hv, Complex.arg_one]]
  simpa [sub_add_cancel, add_zero] using hbound _ hok.1 hok.2

private lemma eventually_step_segment_bound (L : PiecewiseC2Loop) (a b : Fin (L.numArcs + 1))
    (hab : a ≤ b) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ φ : ℝ → ℝ, L.IsDiagLift ε (L.nodes a - ε) (L.nodes b - ε) φ →
      |(φ (L.nodes b - ε) - φ (L.nodes a - ε)) -
        ∑ j ∈ Finset.univ.filter fun j : Fin L.numArcs ↦ a.val ≤ j.val ∧ j.val < b.val,
          (L.arcCurvatureIntegral j + L.turningAngle j)| < η := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hab)
  induction d generalizing b η with
  | zero =>
    have hba : b = a := Fin.ext (by omega)
    exact Eventually.of_forall fun ε φ _ ↦ by
      rw [hba, show (Finset.univ.filter fun j : Fin L.numArcs ↦ a.val ≤ j.val ∧ j.val < a.val) = ∅
        by ext j; simp]; simp [hη]
  | succ d ih =>
    let jb : Fin L.numArcs := ⟨a.val + d, by omega⟩
    have hba : b = jb.succ := Fin.ext (by simp [jb]; omega)
    have hab' : a ≤ jb.castSucc := Nat.le_add_right a.val d
    have hjb_lt := L.nodes_strictMono (Fin.castSucc_lt_succ (i := jb))
    have hle_ab := L.nodes_strictMono.monotone hab'
    have hf : (Finset.univ.filter fun j : Fin L.numArcs ↦ a.val ≤ j.val ∧ j.val < jb.succ.val) =
        insert jb (Finset.univ.filter fun j : Fin L.numArcs ↦
          a.val ≤ j.val ∧ j.val < jb.castSucc.val) := by
      ext j; simp [jb, Fin.ext_iff]; omega
    filter_upwards [self_mem_nhdsWithin, ih jb.castSucc hab' (by positivity : 0 < η / 3) rfl,
      L.eventually_node_bound jb (by positivity : 0 < η / 3),
      L.eventually_arc_sub_bound jb hjb_lt le_rfl le_rfl (by positivity : 0 < η / 3)]
      with ε (hε_pos : 0 < ε) hih hnode ⟨hε_b, harc⟩ φ hφ
    rw [hba] at hφ ⊢
    have h1 := hih φ (hφ.mono le_rfl (by linarith))
    have h2 := hnode φ (hφ.mono (by linarith) (by linarith))
    have h3 := harc φ (hφ.mono (by linarith) (by linarith))
    rw [hf, Finset.sum_insert (by simp [jb]), arcCurvatureIntegral_def]
    rw [abs_lt] at h1 h2 h3 ⊢; constructor <;> linarith

private lemma turning_eq_of_min_data (L : PiecewiseC2Loop) {t₀ : ℝ}
    (ht₀_min : ∀ t : ℝ, (L.curve t₀).im ≤ (L.curve t).im) {u_out u_in : ℂ} {θ₀ : ℝ}
    (hu_out : ‖u_out‖ = 1) (hu_in : ‖u_in‖ = 1)
    (hlim_out : Tendsto (fun ε : ℝ ↦ complexUnitDir (L.curve (t₀ + ε) - L.curve t₀))
      (𝓝[>] 0) (𝓝 u_out))
    (hlim_in : Tendsto (fun ε : ℝ ↦ complexUnitDir (L.curve (t₀ + L.period - ε) - L.curve t₀))
      (𝓝[>] 0) (𝓝 (-u_in)))
    (hθ₀_nc : u_out ≠ -u_in → θ₀ = Complex.arg (starRingEnd ℂ u_in * u_out))
    (hθ₀_c : u_out = -u_in → θ₀ = Real.pi ∨ θ₀ = -Real.pi)
    (hcorner : ∀ {η : ℝ}, 0 < η → ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ ψ : ℝ → ℝ, L.IsDiagLift ε (t₀ - ε) t₀ ψ → |(ψ t₀ - ψ (t₀ - ε)) - θ₀| < η)
    (hdiag : ∀ {η : ℝ}, 0 < η → ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ φ : ℝ → ℝ, L.IsDiagLift ε t₀ (t₀ + L.period - ε) φ →
        |(φ (t₀ + L.period - ε) - φ t₀) - (L.totalTurning - θ₀)| < η) :
    L.totalTurning = 2 * Real.pi ∨ L.totalTurning = -(2 * Real.pi) := by
  have him_dir : ∀ t : ℝ, 0 ≤ (complexUnitDir (L.curve t - L.curve t₀)).im := fun t ↦ by
    rw [complexUnitDir_def, ← one_mul (_ • _), mul_smul_im, one_mul, Complex.sub_im]
    exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (sub_nonneg.mpr (ht₀_min t))
  have hneg_in : ‖-u_in‖ = 1 := by simpa using hu_in
  set θ_out := Complex.arg u_out; set θ_in := Complex.arg (-u_in)
  have hmem : ∀ {f : ℝ → ℝ} {u : ℂ}, Tendsto (fun ε ↦ complexUnitDir (L.curve (f ε) - L.curve t₀))
      (𝓝[>] 0) (𝓝 u) → Complex.arg u ∈ Icc 0 Real.pi := fun hl ↦ ⟨Complex.arg_nonneg_iff.mpr
    (ge_of_tendsto' (Complex.continuous_im.continuousAt.tendsto.comp hl) fun _ ↦ him_dir _),
    Complex.arg_le_pi _⟩
  have hθ_out_mem := hmem hlim_out; have hθ_in_mem := hmem hlim_in
  have hexp_prod : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → Complex.exp (Complex.I *
      ((θ_out - θ_in + σ * Real.pi : ℝ) : ℂ)) = starRingEnd ℂ u_in * u_out := fun σ hσ ↦ by
    have hσpi : Complex.exp (Complex.I * ((σ : ℂ) * (Real.pi : ℂ))) = -1 := by
      rcases hσ with rfl | rfl <;> simp [Complex.exp_neg, mul_comm Complex.I]
    push_cast; rw [mul_add, Complex.exp_add, hσpi, ← Complex.ofReal_sub,
      exp_I_mul_sub_arg hneg_in (exp_I_mul_arg_of_norm_eq_one hu_out), map_neg]; ring
  obtain ⟨σ, hσ, hθ₀_eq⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ θ₀ = θ_out - θ_in + σ * Real.pi := by
    rcases lt_trichotomy θ_out θ_in with hlt | heq | hgt
    · exact ⟨1, Or.inl rfl, by
        rw [hθ₀_nc fun h ↦ hlt.ne (by simp [θ_out, θ_in, h]), ← hexp_prod 1 (Or.inl rfl),
          mul_comm Complex.I, Complex.exp_mul_I,
          Complex.arg_cos_add_sin_mul_I ⟨by linarith [hθ_out_mem.1, hθ_in_mem.2], by linarith⟩]⟩
    · rcases hθ₀_c (by
        change Complex.arg u_out = Complex.arg (-u_in) at heq
        rw [← exp_I_mul_arg_of_norm_eq_one hu_out, ← exp_I_mul_arg_of_norm_eq_one hneg_in, heq])
        with h | h <;> [exact ⟨1, Or.inl rfl, by linarith⟩; exact ⟨-1, Or.inr rfl, by linarith⟩]
    · exact ⟨-1, Or.inr rfl, by
        rw [hθ₀_nc fun h ↦ hgt.ne' (by simp [θ_out, θ_in, h]), ← hexp_prod (-1) (Or.inr rfl),
          mul_comm Complex.I, Complex.exp_mul_I,
          Complex.arg_cos_add_sin_mul_I ⟨by linarith, by linarith [hθ_out_mem.2, hθ_in_mem.1]⟩]⟩
  suffices L.totalTurning = 2 * σ * Real.pi by
    rcases hσ with rfl | rfl <;> [exact Or.inl (by linarith); exact Or.inr (by linarith)]
  by_contra hne
  set η := |L.totalTurning - 2 * σ * Real.pi|; have hη := abs_pos.mpr (sub_ne_zero.mpr hne)
  have harc_lim : ∀ {f : ℝ → ℂ} {u : ℂ}, ‖u‖ = 1 → Complex.arg u ∈ Icc 0 Real.pi →
      Tendsto f (𝓝[>] 0) (𝓝 u) →
      Tendsto (fun ε ↦ Real.arccos (f ε).re) (𝓝[>] 0) (𝓝 (Complex.arg u)) := fun {f u} hu hm hl ↦ by
    rw [← show Real.arccos u.re = Complex.arg u by
      conv_lhs => rw [← exp_I_mul_arg_of_norm_eq_one hu, mul_comm, Complex.exp_ofReal_mul_I_re]
      exact Real.arccos_cos hm.1 hm.2]
    exact (Real.continuous_arccos.comp Complex.continuous_re).continuousAt.tendsto.comp hl
  obtain ⟨ε, ⟨⟨⟨⟨⟨hε_half, hε_pos⟩, hout_b⟩, hin_b⟩, hcorn_b⟩, hdiag_b⟩⟩ :=
    Filter.Eventually.exists (f := 𝓝[>] (0 : ℝ)) <|
      (((((ev_lt (half_pos L.period_pos)).and self_mem_nhdsWithin).and
        ((harc_lim hu_out hθ_out_mem hlim_out).eventually
          (Metric.ball_mem_nhds _ (by positivity : 0 < η / 8)))).and
        ((harc_lim hneg_in hθ_in_mem hlim_in).eventually
          (Metric.ball_mem_nhds _ (by positivity : 0 < η / 8)))).and
        (hcorner (by positivity : 0 < η / 4))).and (hdiag (by positivity : 0 < η / 4))
  change 0 < ε at hε_pos; rw [Real.dist_eq] at hout_b hin_b
  let Δ : Set (ℝ × ℝ) :=
    {p | t₀ ≤ p.1 ∧ p.1 + ε ≤ p.2 ∧ p.2 ≤ t₀ + L.period ∧ p.2 - p.1 ≤ L.period - ε}
  have hΔ_comp : IsCompact Δ := ((isCompact_Icc (a := t₀) (b := t₀ + L.period)).prod
    (isCompact_Icc (a := t₀) (b := t₀ + L.period))).of_isClosed_subset
    ((isClosed_le continuous_const continuous_fst).inter <|
      (isClosed_le (continuous_fst.add continuous_const) continuous_snd).inter <|
        (isClosed_le continuous_snd continuous_const).inter
          (isClosed_le (continuous_snd.sub continuous_fst) continuous_const))
    fun p hp ↦ ⟨⟨hp.1, by linarith [hp.2.1, hp.2.2.1]⟩, ⟨by linarith [hp.1, hp.2.1], hp.2.2.1⟩⟩
  have hΔ_conv : Convex ℝ Δ := fun p hp q hq a b ha hb hab ↦ by
    have hlin : ∀ c : ℝ, a * c + b * c = c := fun c ↦ by rw [← add_mul, hab, one_mul]
    exact ⟨by dsimp; nlinarith [hp.1, hq.1, hlin t₀], by dsimp; nlinarith [hp.2.1, hq.2.1, hlin ε],
      by dsimp; nlinarith [hp.2.2.1, hq.2.2.1, hlin (t₀ + L.period)],
      by dsimp; nlinarith [hp.2.2.2, hq.2.2.2, hlin (L.period - ε)]⟩
  let g : ℝ × ℝ → ℂ := fun p ↦ complexUnitDir (L.curve p.2 - L.curve p.1)
  have hg_ne : ∀ p ∈ Δ, L.curve p.2 - L.curve p.1 ≠ 0 := fun p hp ↦
    L.curve_sub_ne_zero (by linarith [hp.2.1]) (by linarith [hp.2.2.2])
  have hg_unit : ∀ p ∈ Δ, ‖g p‖ = 1 := fun p hp ↦ norm_complexUnitDir (hg_ne p hp)
  have hp₀ : (t₀, t₀ + ε) ∈ Δ := ⟨le_rfl, le_rfl, by linarith, by linarith⟩
  obtain ⟨α, hα_cont, _, hα_exp⟩ := exists_angleLift_convex hΔ_comp hΔ_conv hp₀ (g := g)
    (continuousOn_complexUnitDir ((L.continuous.comp continuous_snd).sub
      (L.continuous.comp continuous_fst)).continuousOn hg_ne)
    hg_unit (exp_I_mul_arg_of_norm_eq_one (hg_unit _ hp₀))
  have hleft_mem : ∀ t ∈ Icc (t₀ + ε) (t₀ + L.period - ε), (t₀, t) ∈ Δ := fun t ht ↦
    ⟨le_rfl, ht.1, by linarith [ht.2], by linarith [ht.2]⟩
  have htop_mem : ∀ s ∈ Icc (t₀ + ε) (t₀ + L.period - ε), (s, t₀ + L.period) ∈ Δ := fun s hs ↦
    ⟨by linarith [hs.1], by linarith [hs.2], le_rfl, by linarith [hs.1]⟩
  have hleft_eq : α (t₀, t₀ + L.period - ε) - α (t₀, t₀ + ε) =
      Real.arccos (g (t₀, t₀ + L.period - ε)).re - Real.arccos (g (t₀, t₀ + ε)).re := by
    simpa only [map_one, one_mul] using angleLift_sub_eq_arccos_sub_of_im_nonneg (u₀ := 1)
      (φ := fun t ↦ α (t₀, t)) (u := fun t ↦ g (t₀, t)) (by linarith) norm_one
      (hα_cont.comp (continuous_const.prodMk continuous_id).continuousOn hleft_mem)
      (fun t ht ↦ hα_exp _ (hleft_mem t ht)) (fun t _ ↦ by simpa using him_dir t)
  have hsym := eq_of_continuousOn_exp_I_mul_eq_one (f := fun s ↦ α (s, t₀ + L.period) -
      α (t₀, s) - Real.pi) (by linarith : t₀ + ε ≤ t₀ + L.period - ε)
    (((hα_cont.comp (continuous_id.prodMk continuous_const).continuousOn htop_mem).sub
      (hα_cont.comp (continuous_const.prodMk continuous_id).continuousOn hleft_mem)).sub
      continuousOn_const) fun s hs ↦ by
        push_cast; rw [mul_sub, mul_sub, Complex.exp_sub, Complex.exp_sub, hα_exp _ (htop_mem s hs),
          hα_exp _ (hleft_mem s hs), mul_comm Complex.I, Complex.exp_pi_mul_I,
          show g (s, t₀ + L.period) = -g (t₀, s) by
            dsimp only [g]; rw [L.periodic t₀, ← neg_sub, complexUnitDir_neg],
          neg_div, div_self (norm_ne_zero_iff.mp (by rw [hg_unit _ (hleft_mem s hs)]; norm_num)),
          div_neg, div_one, neg_neg]
  have hcorn' : |(α (t₀ + ε, t₀ + L.period) - α (t₀, t₀ + L.period - ε)) - θ₀| < η / 4 := by
    simpa [sub_add_cancel, show t₀ - ε + L.period = t₀ + L.period - ε by ring] using
      hcorn_b (fun t ↦ α (t + ε, t + L.period) - Real.pi)
        ⟨(hα_cont.comp (((continuous_id.add continuous_const).prodMk
            (continuous_id.add continuous_const)).continuousOn) fun t ht ↦ by
              dsimp only [Pi.add_apply, id_eq]
              exact ⟨by linarith [ht.1], by linarith, by linarith [ht.2], by linarith⟩).sub
          continuousOn_const, fun t ht ↦ by
          push_cast; rw [mul_sub, Complex.exp_sub,
            hα_exp _ ⟨by linarith [ht.1], by linarith, by linarith [ht.2], by linarith⟩,
            mul_comm Complex.I, Complex.exp_pi_mul_I, div_neg, div_one]
          dsimp only [g]; rw [L.periodic t, ← complexUnitDir_neg, neg_sub]⟩
  have hdiag' : |(α (t₀ + L.period - ε, t₀ + L.period) - α (t₀, t₀ + ε)) -
      (L.totalTurning - θ₀)| < η / 4 := by
    simpa [sub_add_cancel] using hdiag_b (fun t ↦ α (t, t + ε))
      ⟨hα_cont.comp ((continuous_id.prodMk (continuous_id.add continuous_const)).continuousOn)
        fun t ht ↦ ⟨ht.1, le_rfl, by linarith [ht.2], by linarith⟩,
       fun t ht ↦ hα_exp _ ⟨ht.1, le_rfl, by linarith [ht.2], by linarith⟩⟩
  rw [abs_lt] at hout_b hin_b hcorn' hdiag'
  exact lt_irrefl η
    (abs_lt.mpr ⟨by linarith, by linarith⟩ : |L.totalTurning - 2 * σ * Real.pi| < η)

private lemma eventually_diagonal_bound (L : PiecewiseC2Loop) (k : Fin L.numArcs) {t₀ η : ℝ}
    (hk_le : L.nodes k.castSucc ≤ t₀) (hk_lt : t₀ < L.nodes k.succ) (hη : 0 < η) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ φ : ℝ → ℝ, L.IsDiagLift ε t₀ (t₀ + L.period - ε) φ →
      |(φ (t₀ + L.period - ε) - φ t₀) -
        (L.totalTurning - if t₀ = L.nodes k.castSucc then L.turningAngle k else 0)| < η := by
  have hk0 : 0 ≤ L.nodes k.castSucc := L.nodes_zero ▸ L.nodes_strictMono.monotone (Fin.zero_le _)
  have hle_last : L.nodes k.succ ≤ L.period :=
    (L.nodes_strictMono.monotone (Fin.le_last k.succ)).trans L.nodes_last.le
  have ht₀_lt_T := hk_lt.trans_le hle_last
  have hsum_step : (∑ j ∈ Finset.univ.filter fun j : Fin L.numArcs ↦
        k.succ.val ≤ j.val ∧ j.val < (Fin.last L.numArcs).val,
      (L.arcCurvatureIntegral j + L.turningAngle j)) +
      (∑ j ∈ Finset.univ.filter fun j : Fin L.numArcs ↦
        (0 : Fin (L.numArcs + 1)).val ≤ j.val ∧ j.val < k.castSucc.val,
      (L.arcCurvatureIntegral j + L.turningAngle j)) =
      L.totalTurning - (L.arcCurvatureIntegral k + L.turningAngle k) := by
    rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun j _ h1 h2 ↦ by
          simp only [Fin.val_succ, Fin.val_castSucc] at h1 h2; omega),
      show (Finset.univ.filter fun j : Fin L.numArcs ↦
          k.succ.val ≤ j.val ∧ j.val < (Fin.last L.numArcs).val) ∪
        (Finset.univ.filter fun j : Fin L.numArcs ↦
          (0 : Fin (L.numArcs + 1)).val ≤ j.val ∧ j.val < k.castSucc.val) =
        Finset.univ.erase k by ext j; simp [Fin.ext_iff]; omega,
      Finset.sum_erase_eq_sub (Finset.mem_univ k), Finset.sum_add_distrib,
      ← totalSmoothCurvature_def, ← totalExteriorTurning_def, totalTurning_def]
  have hmain3 : ∀ {δ : ℝ}, 0 < δ → ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ φ : ℝ → ℝ, L.IsDiagLift ε t₀ (t₀ + L.period - ε) φ →
        |(φ (L.nodes k.castSucc + L.period - ε) - φ t₀) -
          (TauCeti.turningIntegral (L.arc k) t₀ (L.nodes k.succ) +
            (L.totalTurning - (L.arcCurvatureIntegral k + L.turningAngle k)))| < δ :=
    fun {δ} hδ ↦ by
      filter_upwards [self_mem_nhdsWithin, ev_lt (sub_pos.mpr ht₀_lt_T),
        L.eventually_arc_sub_bound k hk_lt hk_le le_rfl (by positivity : 0 < δ / 3),
        L.eventually_step_segment_bound k.succ (Fin.last L.numArcs) (Fin.le_last _)
          (by positivity : 0 < δ / 3),
        L.eventually_step_segment_bound 0 k.castSucc (Fin.zero_le _) (by positivity : 0 < δ / 3)]
        with ε (hε_pos : 0 < ε) hε_T ⟨hε1, ha1⟩ hs1 hs2 φ hφ
      have h1 := ha1 φ (hφ.mono le_rfl (by linarith))
      have h2 := hs1 φ (hφ.mono (by linarith) (by linarith [L.nodes_last]))
      have h3 := hs2 _ (hφ.mono (by linarith [L.nodes_zero]) (by linarith)).shift_period
      rw [L.nodes_last] at h2; rw [L.nodes_zero, show 0 - ε + L.period = L.period - ε by ring,
        show L.nodes k.castSucc - ε + L.period = L.nodes k.castSucc + L.period - ε by ring] at h3
      rw [abs_lt] at h1 h2 h3 ⊢; constructor <;> linarith [hsum_step]
  rcases eq_or_lt_of_le hk_le with hnode | hinter
  · filter_upwards [hmain3 hη] with ε hm φ hφ
    have h1 := hm φ hφ; rw [← hnode, ← arcCurvatureIntegral_def] at h1; rw [hnode] at h1
    rw [ite_eq_left_iff.mpr fun h ↦ (h hnode.symm).elim, abs_lt]
    rw [abs_lt] at h1; constructor <;> linarith
  · have hsplit_k : TauCeti.turningIntegral (L.arc k) (L.nodes k.castSucc) t₀ +
        TauCeti.turningIntegral (L.arc k) t₀ (L.nodes k.succ) = L.arcCurvatureIntegral k := by
      have hc := continuousOn_angleDeriv_of_contDiff (L.arc_contDiff k) (L.arc_regular k)
      simpa only [arcCurvatureIntegral_def, TauCeti.turningIntegral_def] using
        intervalIntegral.integral_add_adjacent_intervals
          ((hc.mono (Icc_subset_Icc le_rfl hk_lt.le)).intervalIntegrable_of_Icc hinter.le)
          ((hc.mono (Icc_subset_Icc hinter.le le_rfl)).intervalIntegrable_of_Icc hk_lt.le)
    filter_upwards [self_mem_nhdsWithin, ev_lt (sub_pos.mpr ht₀_lt_T),
      hmain3 (by positivity : 0 < η / 3), L.eventually_node_bound k (by positivity : 0 < η / 3),
      L.eventually_arc_sub_bound k hinter le_rfl hk_lt.le (by positivity : 0 < η / 3)]
      with ε (hε_pos : 0 < ε) hε_T hm hnodek ⟨hε2, ha2⟩ φ hφ
    have h1 := hm φ hφ
    have h2 := hnodek _ (hφ.mono (by linarith) (by linarith)).shift_period
    have h3 := ha2 _ (hφ.mono (by linarith) (by linarith)).shift_period
    rw [show L.nodes k.castSucc - ε + L.period = L.nodes k.castSucc + L.period - ε by ring] at h2
    rw [show t₀ - ε + L.period = t₀ + L.period - ε by ring] at h3
    rw [ite_eq_right_iff.mpr fun h ↦ (hinter.ne' h).elim, sub_zero, abs_lt]
    rw [abs_lt] at h1 h2 h3; constructor <;> linarith [hsplit_k]

end PiecewiseC2Loop

/-- A simple closed piecewise-`C²` regular planar loop directly in `EuclideanSpace ℝ (Fin 2)`,
bundled for ergonomic conversion into `PiecewiseC2Loop` via `planarToComplex`. -/
structure EuclideanPiecewiseC2Loop where
  /-- Positive period `T > 0`. -/
  period : ℝ
  /-- Positivity of the period. -/
  period_pos : 0 < period
  /-- Number `n ≥ 1` of smooth `C²` boundary arcs. -/
  numArcs : ℕ
  /-- At least one smooth arc. -/
  numArcs_pos : 0 < numArcs
  /-- Partition nodes `0 = t₀ < t₁ < ⋯ < t_n = period`. -/
  nodes : Fin (numArcs + 1) → ℝ
  /-- First node is `0`. -/
  nodes_zero : nodes 0 = 0
  /-- Last node equals `period`. -/
  nodes_last : nodes (Fin.last numArcs) = period
  /-- Nodes are strictly increasing. -/
  nodes_strictMono : StrictMono nodes
  /-- Periodic simple closed curve `ℝ → EuclideanSpace ℝ (Fin 2)`. -/
  curve : ℝ → EuclideanSpace ℝ (Fin 2)
  /-- Periodicity `curve (t + period) = curve t`. -/
  periodic : Function.Periodic curve period
  /-- Global continuity of `curve`. -/
  continuous : Continuous curve
  /-- Simplicity on `[0, period)`. -/
  injOn : InjOn curve (Ico 0 period)
  /-- Smooth `C²` arc extensions. -/
  arc : Fin numArcs → ℝ → EuclideanSpace ℝ (Fin 2)
  /-- Each arc extension is `C²`. -/
  arc_contDiff : ∀ i, ContDiff ℝ 2 (arc i)
  /-- `curve` coincides with `arc i` on `[t_i, t_{i+1}]`. -/
  arc_eq : ∀ i, EqOn curve (arc i) (Icc (nodes i.castSucc) (nodes i.succ))
  /-- Nonvanishing velocity on each closed arc interval. -/
  arc_regular : ∀ i, ∀ t ∈ Icc (nodes i.castSucc) (nodes i.succ), deriv (arc i) t ≠ 0
  /-- Exterior turning angle at node `i` in `[-π, π]`. -/
  turningAngle : Fin numArcs → ℝ
  /-- Exterior turning angles lie in `[-π, π]`. -/
  turningAngle_mem : ∀ i, turningAngle i ∈ Icc (-Real.pi) Real.pi
  /-- Principal argument formula at every non-cusp corner. -/
  turningAngle_noncusp : ∀ i, planarUnitTangent (arc i) (nodes i.castSucc) ≠
      -planarUnitTangent (arc (cyclicPrevFin i)) (nodes (cyclicPrevFin i).succ) →
    turningAngle i = Complex.arg ⟨⟪planarUnitTangent (arc (cyclicPrevFin i))
        (nodes (cyclicPrevFin i).succ), planarUnitTangent (arc i) (nodes i.castSucc)⟫_ℝ,
      planarCross (planarUnitTangent (arc (cyclicPrevFin i)) (nodes (cyclicPrevFin i).succ))
        (planarUnitTangent (arc i) (nodes i.castSucc))⟩
  /-- Slit-plane secant sign condition at every `±π` cusp corner (covering both keratoid and
  rhamphoid cusps): whenever a local corner secant is orthogonal to the incoming unit tangent, its
  cross product with the incoming tangent has the sign of `turningAngle i`. -/
  turningAngle_cusp : ∀ i, planarUnitTangent (arc i) (nodes i.castSucc) =
      -planarUnitTangent (arc (cyclicPrevFin i)) (nodes (cyclicPrevFin i).succ) →
    (turningAngle i = Real.pi ∨ turningAngle i = -Real.pi) ∧
      ∃ δ > 0, ∀ s ∈ Ico (nodes i.castSucc - δ) (nodes i.castSucc),
        ∀ t ∈ Ioc (nodes i.castSucc) (nodes i.castSucc + δ),
        ⟪planarUnitTangent (arc (cyclicPrevFin i)) (nodes (cyclicPrevFin i).succ),
          curve t - curve s⟫_ℝ = 0 →
        0 < turningAngle i *
          planarCross (planarUnitTangent (arc (cyclicPrevFin i)) (nodes (cyclicPrevFin i).succ))
            (curve t - curve s)

namespace EuclideanPiecewiseC2Loop

private lemma planarToComplex_planarUnitTangent (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    planarToComplex (planarUnitTangent γ t) = complexUnitDir (deriv (planarToComplex ∘ γ) t) := by
  rw [planarUnitTangent_def, map_smul, complexUnitDir_def, deriv_planarToComplex_comp,
    LinearIsometryEquiv.norm_map]

/-- Convert a Euclidean piecewise-`C²` loop into a complex `PiecewiseC2Loop` via `planarToComplex`.
-/
noncomputable def toComplexLoop (E : EuclideanPiecewiseC2Loop) : PiecewiseC2Loop where
  period := E.period
  period_pos := E.period_pos
  numArcs := E.numArcs
  numArcs_pos := E.numArcs_pos
  nodes := E.nodes
  nodes_zero := E.nodes_zero
  nodes_last := E.nodes_last
  nodes_strictMono := E.nodes_strictMono
  turningAngle := E.turningAngle
  turningAngle_mem := E.turningAngle_mem
  curve := planarToComplex ∘ E.curve
  periodic t := by simp only [Function.comp_apply, E.periodic t]
  continuous := planarToComplex.continuous.comp E.continuous
  injOn _ hx _ hy h := E.injOn hx hy (planarToComplex.injective h)
  arc i := planarToComplex ∘ E.arc i
  arc_contDiff i :=
    planarToComplex.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp (E.arc_contDiff i)
  arc_eq i t ht := by simp only [Function.comp_apply, E.arc_eq i ht]
  arc_regular i t ht h := by
    rw [deriv_planarToComplex_comp] at h
    exact E.arc_regular i t ht (planarToComplex.injective (by simpa using h))
  turningAngle_noncusp i hnc := by
    simp only [← planarToComplex_planarUnitTangent] at hnc ⊢
    rw [E.turningAngle_noncusp i fun heq ↦ hnc (by rw [heq, map_neg])]
    congr 1; exact Complex.ext (inner_eq_conj_mul_re _ _) (planarCross_eq_conj_mul_im _ _)
  turningAngle_cusp i hcusp := by
    simp only [← planarToComplex_planarUnitTangent] at hcusp ⊢
    obtain ⟨hpm, δ, hδ, hside⟩ :=
      E.turningAngle_cusp i (planarToComplex.injective (by rwa [map_neg]))
    exact ⟨hpm, δ, hδ, fun s hs t ht hre ↦ by
      have hre' : ⟪planarUnitTangent (E.arc (cyclicPrevFin i)) (E.nodes (cyclicPrevFin i).succ),
          E.curve t - E.curve s⟫_ℝ = 0 := by
        simpa only [Function.comp_apply, ← map_sub, ← inner_eq_conj_mul_re] using hre
      simpa only [Function.comp_apply, ← map_sub, ← planarCross_eq_conj_mul_im] using
        hside s hs t ht hre'⟩

@[simp] theorem toComplexLoop_period (E : EuclideanPiecewiseC2Loop) :
    E.toComplexLoop.period = E.period := by rfl

@[simp] theorem toComplexLoop_numArcs (E : EuclideanPiecewiseC2Loop) :
    E.toComplexLoop.numArcs = E.numArcs := by rfl

@[simp] theorem toComplexLoop_curve (E : EuclideanPiecewiseC2Loop) (t : ℝ) :
    E.toComplexLoop.curve t = planarToComplex (E.curve t) := by rfl

/-- Integrated signed curvature along the `i`-th smooth Euclidean arc of `E`. -/
noncomputable def arcCurvature (E : EuclideanPiecewiseC2Loop) (i : Fin E.numArcs) : ℝ :=
  ∫ t in E.nodes i.castSucc..E.nodes i.succ,
    planarSignedCurvature (E.arc i) t * ‖deriv (E.arc i) t‖

theorem arcCurvature_def (E : EuclideanPiecewiseC2Loop) (i : Fin E.numArcs) :
    E.arcCurvature i =
      ∫ t in E.nodes i.castSucc..E.nodes i.succ,
        planarSignedCurvature (E.arc i) t * ‖deriv (E.arc i) t‖ := by rfl

/-- Total smooth curvature of `E.toComplexLoop` equals the sum of integrated Euclidean signed
curvatures along all arcs. -/
theorem toComplexLoop_totalSmoothCurvature (E : EuclideanPiecewiseC2Loop) :
    E.toComplexLoop.totalSmoothCurvature = ∑ i : Fin E.numArcs, E.arcCurvature i := by
  change (∑ i : Fin E.numArcs,
      TauCeti.turningIntegral (planarToComplex ∘ E.arc i) (E.nodes i.castSucc) (E.nodes i.succ)) =
    ∑ i : Fin E.numArcs, E.arcCurvature i
  exact Finset.sum_congr rfl fun i _ ↦
    turningIntegral_planarToComplex_comp (E.arc i) (E.nodes i.castSucc) (E.nodes i.succ)

/-- The total exterior turning of `E.toComplexLoop` equals `∑ i, E.turningAngle i`. -/
@[simp] theorem toComplexLoop_totalExteriorTurning (E : EuclideanPiecewiseC2Loop) :
    E.toComplexLoop.totalExteriorTurning = ∑ i : Fin E.numArcs, E.turningAngle i := by rfl

/-- The sharp corner count of `E.toComplexLoop` counts nodes with nonzero turning angle. -/
theorem toComplexLoop_sharpCornerCount (E : EuclideanPiecewiseC2Loop) :
    E.toComplexLoop.sharpCornerCount =
      (@Finset.filter (Fin E.numArcs) (fun i ↦ E.turningAngle i ≠ 0) (Classical.decPred _)
        Finset.univ).card := by rfl

end EuclideanPiecewiseC2Loop

end PiecewiseLoop

/-! ### Section 2: Piecewise-`C²` Turning-Tangents Theorem and Sharp-Corner Bounds -/

section TurningTangents

/-- **Piecewise-`C²` Turning-Tangents Theorem (Piecewise Hopf Umlaufsatz)**: for any simple closed
piecewise-`C²` regular planar loop `L` (allowing both general corners in `(-π, π)` and `±π`
cusps), the total turning `L.totalSmoothCurvature + L.totalExteriorTurning` equals `2π` or `-2π`. -/
theorem piecewise_turning_tangents (L : PiecewiseC2Loop) :
    L.totalTurning = 2 * Real.pi ∨ L.totalTurning = -(2 * Real.pi) := by
  obtain ⟨t_m, ht_m, hmin_Icc⟩ := isCompact_Icc.exists_isMinOn
    ⟨0, left_mem_Icc.mpr L.period_pos.le⟩ (Complex.continuous_im.comp L.continuous).continuousOn
  set t₀ := if t_m = L.period then 0 else t_m
  have ht₀_Ico : t₀ ∈ Ico 0 L.period := by
    by_cases h : t_m = L.period
    · simp [t₀, h, L.period_pos]
    · simp only [t₀, ite_eq_right_iff.mpr fun hc ↦ (h hc).elim]
      exact ⟨ht_m.1, lt_of_le_of_ne ht_m.2 h⟩
  have ht₀_min : ∀ t : ℝ, (L.curve t₀).im ≤ (L.curve t).im := fun t ↦ by
    have hcm : L.curve t₀ = L.curve t_m := by
      by_cases h : t_m = L.period
      · simpa [t₀, h] using (L.periodic 0).symm
      · simp [t₀, h]
    set q : ℤ := ⌊t / L.period⌋
    have := (le_div_iff₀ L.period_pos).mp (Int.floor_le (t / L.period))
    have := (div_lt_iff₀ L.period_pos).mp (Int.lt_floor_add_one (t / L.period))
    rw [hcm, ← L.periodic.int_mul (-q) t]
    exact hmin_Icc (by push_cast; exact ⟨by linarith, by linarith⟩)
  let S : Finset (Fin L.numArcs) := Finset.univ.filter fun j ↦ L.nodes j.castSucc ≤ t₀
  have hS_ne : S.Nonempty := ⟨⟨0, L.numArcs_pos⟩, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by change L.nodes 0 ≤ t₀; rw [L.nodes_zero]; exact ht₀_Ico.1⟩⟩
  set k := S.max' hS_ne
  have hk_le : L.nodes k.castSucc ≤ t₀ := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
  have hk_lt : t₀ < L.nodes k.succ := by
    by_contra hge; push Not at hge
    by_cases hlast : k.val + 1 = L.numArcs
    · rw [show k.succ = Fin.last L.numArcs from Fin.ext (by simp [hlast]), L.nodes_last] at hge
      linarith [ht₀_Ico.2]
    · exact Nat.not_lt.mpr (Finset.le_max' S ⟨k.val + 1, by omega⟩ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by rwa [show (⟨k.val + 1, by omega⟩ : Fin L.numArcs).castSucc =
          k.succ from Fin.ext rfl]⟩)) (Nat.lt_succ_self k.val)
  have hvk := L.arc_regular k t₀ ⟨hk_le, hk_lt.le⟩
  have hlim_out : Tendsto (fun ε : ℝ ↦ complexUnitDir (L.curve (t₀ + ε) - L.curve t₀))
      (𝓝[>] 0) (𝓝 (complexUnitDir (deriv (L.arc k) t₀))) := by
    refine (tendsto_complexUnitDir_sub_right
      (((L.arc_contDiff k).of_le (by norm_num)).differentiable one_ne_zero t₀) hvk).congr' ?_
    filter_upwards [self_mem_nhdsWithin, ev_lt (sub_pos.mpr hk_lt)] with ε (hε : 0 < ε) hε_lt
    rw [L.arc_eq k ⟨by linarith, by linarith⟩, L.arc_eq k ⟨hk_le, hk_lt.le⟩]
  rcases eq_or_lt_of_le hk_le with hnode | hinter
  · set j := cyclicPrevFin k; have hj_arc := L.nodes_strictMono (Fin.castSucc_lt_succ (i := j))
    have hlim_in : Tendsto (fun ε : ℝ ↦ complexUnitDir (L.curve (t₀ + L.period - ε) - L.curve t₀))
        (𝓝[>] 0) (𝓝 (-L.inUnitTangent k)) := by
      refine ((tendsto_complexUnitDir_sub_left
        (((L.arc_contDiff j).of_le (by norm_num)).differentiable one_ne_zero _)
        (L.arc_regular j _ (right_mem_Icc.mpr hj_arc.le))).neg).congr' ?_
      filter_upwards [self_mem_nhdsWithin, ev_lt (sub_pos.mpr hj_arc)] with ε (hε : 0 < ε) hε_lt
      rw [← complexUnitDir_neg, neg_sub]
      by_cases hk0 : k.val = 0
      · have hjs : L.nodes j.succ = L.period := by rw [cyclicPrevFin_succ_of_zero hk0, L.nodes_last]
        have ht₀0 : t₀ = 0 := by
          rw [← hnode, show k.castSucc = 0 from Fin.ext (by simpa using hk0), L.nodes_zero]
        rw [ht₀0, zero_add, ← hjs, L.arc_eq j ⟨by linarith, by linarith⟩,
          show L.curve 0 = L.curve (L.nodes j.succ) by simpa [hjs] using (L.periodic 0).symm,
          L.arc_eq j (right_mem_Icc.mpr hj_arc.le)]
      · rw [← hnode, ← cyclicPrevFin_succ_of_pos (Nat.pos_of_ne_zero hk0),
          show L.nodes j.succ + L.period - ε = (L.nodes j.succ - ε) + L.period by ring,
          L.periodic, L.arc_eq j ⟨by linarith, by linarith⟩,
          L.arc_eq j (right_mem_Icc.mpr hj_arc.le)]
    exact L.turning_eq_of_min_data ht₀_min (norm_complexUnitDir hvk)
      (norm_complexUnitDir (L.arc_regular j _ (right_mem_Icc.mpr hj_arc.le)))
      hlim_out hlim_in (by simpa [hnode] using L.turningAngle_noncusp k)
      (by simpa [hnode] using fun h ↦ (L.turningAngle_cusp k h).1)
      (fun hη ↦ by simpa [hnode] using L.eventually_node_bound k hη)
      (fun hη ↦ by simpa [ite_eq_left_iff.mpr fun h ↦ (h hnode.symm).elim] using
        L.eventually_diagonal_bound k hk_le hk_lt hη)
  · have hu := norm_complexUnitDir hvk
    have hlim_in : Tendsto (fun ε : ℝ ↦ complexUnitDir (L.curve (t₀ + L.period - ε) - L.curve t₀))
        (𝓝[>] 0) (𝓝 (-complexUnitDir (deriv (L.arc k) t₀))) := by
      refine ((tendsto_complexUnitDir_sub_left
        (((L.arc_contDiff k).of_le (by norm_num)).differentiable one_ne_zero t₀) hvk).neg).congr' ?_
      filter_upwards [self_mem_nhdsWithin, ev_lt (sub_pos.mpr hinter)] with ε (hε : 0 < ε) hε_lt
      rw [← complexUnitDir_neg, neg_sub, show t₀ + L.period - ε = (t₀ - ε) + L.period by ring,
        L.periodic, L.arc_eq k ⟨by linarith, by linarith⟩, L.arc_eq k ⟨hinter.le, hk_lt.le⟩]
    exact L.turning_eq_of_min_data ht₀_min hu hu hlim_out hlim_in
      (fun _ ↦ by rw [complexUnitDir_mul_conj_self hvk, Complex.arg_one])
      (fun h ↦ by
        rw [(mul_eq_zero.mp (show (2 : ℂ) * complexUnitDir (deriv (L.arc k) t₀) = 0 by
          linear_combination h)).resolve_left two_ne_zero, norm_zero] at hu; norm_num at hu)
      (fun hη ↦ L.eventually_smooth_corner_bound k hinter hk_lt hη)
      (fun hη ↦ by simpa [ite_eq_right_iff.mpr fun h ↦ (hinter.ne' h).elim] using
        L.eventually_diagonal_bound k hk_le hk_lt hη)

/-- The absolute value of the total turning of any `PiecewiseC2Loop` equals `2π`. -/
theorem abs_totalTurning_eq_two_pi (L : PiecewiseC2Loop) : |L.totalTurning| = 2 * Real.pi := by
  rcases piecewise_turning_tangents L with h | h <;>
    simp [h, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]

private lemma totalTurning_eq_sum_sharp (L : PiecewiseC2Loop) (h0 : L.totalSmoothCurvature = 0) :
    L.totalTurning = ∑ i ∈ @Finset.filter (Fin L.numArcs) (fun i ↦ L.turningAngle i ≠ 0)
      (Classical.decPred _) Finset.univ, L.turningAngle i := by
  rw [PiecewiseC2Loop.totalTurning_def, h0, zero_add, PiecewiseC2Loop.totalExteriorTurning_def,
    Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ ↦ by by_cases h : L.turningAngle i = 0 <;> simp [h]

/-- Any simple closed piecewise-`C²` loop with zero total smooth curvature has at least `2` sharp
corners (sharp for a biangle with two `±π` cusps). -/
theorem two_le_sharpCornerCount_of_totalSmoothCurvature_eq_zero (L : PiecewiseC2Loop)
    (h0 : L.totalSmoothCurvature = 0) : 2 ≤ L.sharpCornerCount := by
  set S := @Finset.filter (Fin L.numArcs) (fun i ↦ L.turningAngle i ≠ 0) (Classical.decPred _)
    Finset.univ
  have hle : 2 * Real.pi ≤ (S.card : ℝ) * Real.pi := by
    rw [← abs_totalTurning_eq_two_pi L, totalTurning_eq_sum_sharp L h0]
    exact (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum fun i _ ↦ abs_le.mpr (L.turningAngle_mem i)).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul])
  rw [PiecewiseC2Loop.sharpCornerCount_def]; change 2 ≤ S.card
  exact_mod_cast (by nlinarith [Real.pi_pos] : (2 : ℝ) ≤ S.card)

/-- Any simple closed piecewise-`C²` loop with zero total smooth curvature and no cusps has at least
`3` sharp corners (sharp for triangles). -/
theorem three_le_sharpCornerCount_of_totalSmoothCurvature_eq_zero_of_no_cusp (L : PiecewiseC2Loop)
    (h0 : L.totalSmoothCurvature = 0) (hnc : ∀ i, L.outUnitTangent i ≠ -L.inUnitTangent i) :
    3 ≤ L.sharpCornerCount := by
  set S := @Finset.filter (Fin L.numArcs) (fun i ↦ L.turningAngle i ≠ 0) (Classical.decPred _)
    Finset.univ
  have hcard2 : 2 ≤ S.card := by
    change 2 ≤ L.sharpCornerCount
    exact two_le_sharpCornerCount_of_totalSmoothCurvature_eq_zero L h0
  have hlt_pi : ∀ i : Fin L.numArcs, |L.turningAngle i| < Real.pi := fun i ↦ by
    rw [L.turningAngle_noncusp i (hnc i), ← PiecewiseC2Loop.inUnitTangent_def,
      ← PiecewiseC2Loop.outUnitTangent_def]
    set z := starRingEnd ℂ (L.inUnitTangent i) * L.outUnitTangent i
    have hin_reg := L.arc_regular (cyclicPrevFin i) _ (right_mem_Icc.mpr
      (L.nodes_strictMono (Fin.castSucc_lt_succ (i := cyclicPrevFin i))).le)
    have hz_unit : ‖z‖ = 1 := by
      rw [norm_mul, RCLike.norm_conj, PiecewiseC2Loop.inUnitTangent_def,
        PiecewiseC2Loop.outUnitTangent_def, norm_complexUnitDir hin_reg,
        norm_complexUnitDir (L.arc_regular i _ (left_mem_Icc.mpr
          (L.nodes_strictMono (Fin.castSucc_lt_succ (i := i))).le)), mul_one]
    exact abs_lt.mpr ⟨Complex.neg_pi_lt_arg z, lt_of_le_of_ne (Complex.arg_le_pi z) fun hpi ↦
      hnc i <| by
        have := congrArg (L.inUnitTangent i * ·) (show z = -1 by
          rw [← exp_I_mul_arg_of_norm_eq_one hz_unit, hpi, mul_comm Complex.I,
            Complex.exp_pi_mul_I])
        dsimp only [z] at this
        rwa [← mul_assoc, mul_comm (L.inUnitTangent i), PiecewiseC2Loop.inUnitTangent_def,
          complexUnitDir_mul_conj_self hin_reg, one_mul, mul_neg_one] at this⟩
  have hlt : 2 * Real.pi < (S.card : ℝ) * Real.pi := by
    rw [← abs_totalTurning_eq_two_pi L, totalTurning_eq_sum_sharp L h0]
    exact (Finset.abs_sum_le_sum_abs _ _).trans_lt <|
      (Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (Nat.lt_of_lt_of_le two_pos hcard2))
        fun i _ ↦ hlt_pi i).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
  rw [PiecewiseC2Loop.sharpCornerCount_def]; change 3 ≤ S.card
  exact Nat.succ_le_of_lt (by exact_mod_cast (by nlinarith [Real.pi_pos] : (2 : ℝ) < S.card))

end TurningTangents

/-! ### Section 3: Concrete Benchmark Witness -/

section Witnesses

private lemma deriv_exp_I_mul (t : ℝ) :
    deriv (fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ))) t =
      Complex.exp (Complex.I * (t : ℂ)) * Complex.I :=
  ((by simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I :
    HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ)) Complex.I t).cexp).deriv

private lemma exp_I_mul_two_pi : Complex.exp (Complex.I * (2 * (Real.pi : ℂ))) = 1 := by
  rw [show Complex.I * (2 * (Real.pi : ℂ)) = 2 * Real.pi * Complex.I by ring,
    Complex.exp_two_pi_mul_I]

/-- The counterclockwise unit circle `t ↦ exp (I * t)` on `[0, 2π]` as a `PiecewiseC2Loop`. -/
noncomputable def unitCircleLoop : PiecewiseC2Loop where
  period := 2 * Real.pi
  period_pos := by positivity
  numArcs := 1
  numArcs_pos := Nat.one_pos
  nodes := ![0, 2 * Real.pi]
  nodes_zero := rfl
  nodes_last := rfl
  nodes_strictMono := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
    fin_cases i
    simp only [Fin.zero_eta, Fin.isValue, Fin.castSucc_zero, Matrix.cons_val_zero,
      Fin.succ_zero_eq_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    positivity
  curve t := Complex.exp (Complex.I * (t : ℂ))
  periodic t := by push_cast; rw [mul_add, Complex.exp_add, exp_I_mul_two_pi, mul_one]
  continuous := Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  injOn x hx y hy hxy := by
    dsimp only at hxy
    obtain ⟨k, hk⟩ := exists_int_mul_two_pi_of_exp_I_mul_eq_one (x := x - y) (by
      push_cast; rw [mul_sub, Complex.exp_sub, hxy, div_self (Complex.exp_ne_zero _)])
    have : k < 1 := by exact_mod_cast (by nlinarith [hx.1, hx.2, hy.1, hy.2, Real.pi_pos] :
      (k : ℝ) < 1)
    have : -1 < k := by exact_mod_cast (by nlinarith [hx.1, hx.2, hy.1, hy.2, Real.pi_pos] :
      (-1 : ℝ) < k)
    have : k = 0 := by omega
    rw [this, Int.cast_zero, zero_mul] at hk; linarith
  arc _ t := Complex.exp (Complex.I * (t : ℂ))
  arc_contDiff _ := Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
  arc_eq _ _ _ := rfl
  arc_regular _ t _ := by
    rw [deriv_exp_I_mul]; exact mul_ne_zero (Complex.exp_ne_zero _) Complex.I_ne_zero
  turningAngle _ := 0
  turningAngle_mem _ := ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩
  turningAngle_noncusp i _ := by
    fin_cases i; simp [cyclicPrevFin_def, deriv_exp_I_mul, exp_I_mul_two_pi, complexUnitDir_def]
  turningAngle_cusp i h := by
    fin_cases i
    change complexUnitDir (deriv (fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ))) 0) =
      -complexUnitDir (deriv (fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ))) (2 * Real.pi)) at h
    simp only [deriv_exp_I_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
      Complex.ofReal_mul, Complex.ofReal_ofNat, exp_I_mul_two_pi, complexUnitDir_def,
      Complex.norm_I, inv_one, one_smul] at h
    exact (Complex.I_ne_zero ((mul_eq_zero.mp (show (2 : ℂ) * Complex.I = 0 by
      linear_combination h)).resolve_left two_ne_zero)).elim

/-- The unit circle loop has total smooth curvature `2π`, total turning `2π`, and `0` corners. -/
theorem unitCircleLoop_totalTurning :
    unitCircleLoop.totalSmoothCurvature = 2 * Real.pi ∧
      unitCircleLoop.totalTurning = 2 * Real.pi ∧ unitCircleLoop.sharpCornerCount = 0 := by
  have h1 : ∀ t : ℝ,
      TauCeti.angleDeriv (deriv fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ))) t = 1 := fun t ↦ by
    have hdd : deriv (deriv fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ))) t =
        -Complex.exp (Complex.I * (t : ℂ)) := by
      rw [show deriv (fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ))) =
          fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ)) * Complex.I from funext deriv_exp_I_mul,
        deriv_mul_const (by fun_prop), deriv_exp_I_mul, mul_assoc, Complex.I_mul_I, mul_neg_one]
    rw [TauCeti.angleDeriv_apply, deriv_exp_I_mul, hdd, norm_mul, mul_comm Complex.I,
      Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one, one_pow, div_one, map_mul,
      Complex.conj_I, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
      show Complex.exp ((t : ℂ) * -Complex.I) * -Complex.I * -Complex.exp ((t : ℂ) * Complex.I) =
        Complex.exp ((t : ℂ) * -Complex.I + (t : ℂ) * Complex.I) * Complex.I by
        rw [Complex.exp_add]; ring]
    ring_nf; simp
  have hsmooth : unitCircleLoop.totalSmoothCurvature = 2 * Real.pi := by
    rw [PiecewiseC2Loop.totalSmoothCurvature_def,
      Finset.sum_eq_single (⟨0, unitCircleLoop.numArcs_pos⟩ : Fin unitCircleLoop.numArcs)
        (fun j _ hj ↦ (hj (Fin.ext (by have := j.isLt; simp [unitCircleLoop] at this; omega))).elim)
        (fun h ↦ (h (Finset.mem_univ _)).elim),
      PiecewiseC2Loop.arcCurvatureIntegral_def, TauCeti.turningIntegral_def]
    simp [unitCircleLoop, h1]
  exact ⟨hsmooth, by rw [PiecewiseC2Loop.totalTurning_def, hsmooth,
      PiecewiseC2Loop.totalExteriorTurning_def]; simp [unitCircleLoop],
    by rw [PiecewiseC2Loop.sharpCornerCount_def]; simp [unitCircleLoop]⟩

end Witnesses

end EuclideanGeometry
