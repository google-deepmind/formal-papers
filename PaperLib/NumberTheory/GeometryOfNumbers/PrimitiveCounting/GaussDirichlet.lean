module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import TauCeti.Algebra.Module.ZLattice.Covolume

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Real-Dilation Gauss--Dirichlet Counting for Full Lattices

This module establishes the Gauss--Dirichlet asymptotic lattice-point count for real dilations
`R • P` (`R → +∞`) of a bounded null-frontier region `P` in `Fin d → ℝ` and in an arbitrary
finite-dimensional real normed space `E` equipped with a full discrete `ℤ`-lattice
`L : Submodule ℤ E` and an additive Haar measure `μ`.

## Main declarations

- **Euclidean `R⁻¹`-cubes & counting (`MeasureTheory`)**: `MeasureTheory.realScaledLatticeSet`,
  `MeasureTheory.realScaledCube`, `MeasureTheory.finite_realScaledLatticeSet_of_isBounded`,
  `MeasureTheory.volume_biUnion_realScaledCube`, `MeasureTheory.volume_real_biUnion_realScaledCube`,
  `MeasureTheory.tendsto_ncard_realScaledLatticeSet_div_pow`,
  `MeasureTheory.measure_frontier_continuousLinearEquiv_eq_zero`,
  `MeasureTheory.volume_frontier_continuousLinearEquiv_eq_zero`.
- **Full `ZLattice` finiteness & asymptotics (`ZLattice`)**:
  `ZLattice.finite_closedBall_inter_lattice`, `ZLattice.finite_inter_smul_of_isBounded`,
  `ZLattice.tendsto_ncard_inter_smul_div_pow`,
  `ZLattice.tendsto_ncard_diff_zero_inter_smul_div_pow`.

## References

* Jayadev S. Athreya, David Aulicino, Harry Richman, *Counting Tripods on the Torus*,
  arXiv:2111.01891 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace MeasureTheory

open Filter
open scoped ENNReal Pointwise Topology

section RealScaledLatticeSet

/-- The integer lattice points `u : Fin d → ℤ` whose `R⁻¹`-rescaling `fun i ↦ (u i : ℝ) / R`
belongs to `P`. Intended for `0 < R`; at `R = 0`, Lean's totalized division maps to `0`. -/
def realScaledLatticeSet {d : ℕ} (P : Set (Fin d → ℝ)) (R : ℝ) : Set (Fin d → ℤ) :=
  {u : Fin d → ℤ | (fun i ↦ (u i : ℝ) / R) ∈ P}

/-- Definitional formula for `MeasureTheory.realScaledLatticeSet`. -/
lemma realScaledLatticeSet_def {d : ℕ} (P : Set (Fin d → ℝ)) (R : ℝ) :
    realScaledLatticeSet P R = {u : Fin d → ℤ | (fun i ↦ (u i : ℝ) / R) ∈ P} := rfl

/-- Membership characterization for `MeasureTheory.realScaledLatticeSet`. -/
@[simp, grind =]
lemma mem_realScaledLatticeSet_iff {d : ℕ} {P : Set (Fin d → ℝ)} {R : ℝ} {u : Fin d → ℤ} :
    u ∈ realScaledLatticeSet P R ↔ (fun i ↦ (u i : ℝ) / R) ∈ P := Iff.rfl

/-- `realScaledLatticeSet` is monotone in the target region `P`. -/
theorem realScaledLatticeSet_mono {d : ℕ} {P Q : Set (Fin d → ℝ)} (h : P ⊆ Q) (R : ℝ) :
    realScaledLatticeSet P R ⊆ realScaledLatticeSet Q R := fun _ hu ↦ h hu

/-- The real-scaled lattice set of the empty set is empty. -/
@[simp]
lemma realScaledLatticeSet_empty {d : ℕ} (R : ℝ) :
    realScaledLatticeSet (∅ : Set (Fin d → ℝ)) R = ∅ := by ext u; simp

/-- `realScaledLatticeSet` commutes with binary intersection. -/
lemma realScaledLatticeSet_inter {d : ℕ} (P Q : Set (Fin d → ℝ)) (R : ℝ) :
    realScaledLatticeSet (P ∩ Q) R = realScaledLatticeSet P R ∩ realScaledLatticeSet Q R := rfl

/-- `realScaledLatticeSet` commutes with binary union. -/
lemma realScaledLatticeSet_union {d : ℕ} (P Q : Set (Fin d → ℝ)) (R : ℝ) :
    realScaledLatticeSet (P ∪ Q) R = realScaledLatticeSet P R ∪ realScaledLatticeSet Q R := rfl

/-- `realScaledLatticeSet` commutes with set difference. -/
lemma realScaledLatticeSet_sdiff {d : ℕ} (P Q : Set (Fin d → ℝ)) (R : ℝ) :
    realScaledLatticeSet (P \ Q) R = realScaledLatticeSet P R \ realScaledLatticeSet Q R := rfl

/-- A bounded subset `P` of `Fin d → ℝ` contains only finitely many `R⁻¹`-rescaled integer
lattice points whenever `0 < R`. -/
theorem finite_realScaledLatticeSet_of_isBounded {d : ℕ} {P : Set (Fin d → ℝ)}
    (hB : Bornology.IsBounded P) {R : ℝ} (hR : 0 < R) :
    (realScaledLatticeSet P R).Finite := by
  obtain ⟨B₀, hB₀⟩ := hB.subset_closedBall (0 : Fin d → ℝ)
  let M : ℤ := ⌈max B₀ 0 * R⌉
  refine (Set.Finite.pi fun _ : Fin d ↦ Set.finite_Icc (-M) M).subset fun u hu i _ ↦ ?_
  have hmem := (norm_le_pi_norm (fun j ↦ (u j : ℝ) / R) i).trans
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hB₀ hu)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hR, div_le_iff₀ hR] at hmem
  have hi : |(u i : ℝ)| ≤ (M : ℝ) :=
    hmem.trans ((mul_le_mul_of_nonneg_right (le_max_left B₀ 0) hR.le).trans (Int.le_ceil _))
  rw [abs_le] at hi
  exact ⟨by exact_mod_cast hi.1, by exact_mod_cast hi.2⟩

end RealScaledLatticeSet

section RealScaledCube

/-- The half-open cube of side length `R⁻¹` anchored at `R⁻¹ • u` in `Fin d → ℝ`. -/
def realScaledCube {d : ℕ} (R : ℝ) (u : Fin d → ℤ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun i ↦ Set.Ico ((u i : ℝ) / R) (((u i : ℝ) + 1) / R)

/-- Definitional formula for `MeasureTheory.realScaledCube`. -/
lemma realScaledCube_def {d : ℕ} (R : ℝ) (u : Fin d → ℤ) :
    realScaledCube R u = Set.univ.pi fun i ↦ Set.Ico ((u i : ℝ) / R) (((u i : ℝ) + 1) / R) := rfl

/-- Coordinatewise membership characterization for `MeasureTheory.realScaledCube`. -/
@[simp, grind =]
lemma mem_realScaledCube_iff {d : ℕ} {R : ℝ} {u : Fin d → ℤ} {x : Fin d → ℝ} :
    x ∈ realScaledCube R u ↔ ∀ i : Fin d, (u i : ℝ) / R ≤ x i ∧ x i < ((u i : ℝ) + 1) / R := by
  simp [realScaledCube_def]

/-- When `0 < R`, the corner point `fun i ↦ (u i : ℝ) / R` belongs to `realScaledCube R u`. -/
lemma left_mem_realScaledCube {d : ℕ} {R : ℝ} (hR : 0 < R) (u : Fin d → ℤ) :
    (fun i ↦ (u i : ℝ) / R) ∈ realScaledCube R u :=
  mem_realScaledCube_iff.mpr fun _ ↦ ⟨le_rfl, div_lt_div_of_pos_right (lt_add_one _) hR⟩

/-- Every `realScaledCube R u` is Borel measurable. -/
theorem measurableSet_realScaledCube {d : ℕ} (R : ℝ) (u : Fin d → ℤ) :
    MeasurableSet (realScaledCube R u) := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico

/-- When `0 < R`, each `realScaledCube R u` has Lebesgue measure `ENNReal.ofReal ((1 / R) ^ d)`. -/
theorem volume_realScaledCube {d : ℕ} {R : ℝ} (hR : 0 < R) (u : Fin d → ℤ) :
    volume (realScaledCube R u) = ENNReal.ofReal ((1 / R) ^ d) := by
  rw [realScaledCube_def, volume_pi_pi]
  simp only [Real.volume_Ico]
  have hdiff : ∀ i : Fin d, ((u i : ℝ) + 1) / R - (u i : ℝ) / R = 1 / R :=
    fun i ↦ by rw [← sub_div, add_sub_cancel_left]
  simp_rw [hdiff, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ 1 / R)]

/-- When `0 < R`, each `realScaledCube R u` has real Lebesgue volume `1 / R ^ d`. -/
theorem volume_real_realScaledCube {d : ℕ} {R : ℝ} (hR : 0 < R) (u : Fin d → ℤ) :
    volume.real (realScaledCube R u) = 1 / R ^ d := by
  rw [Measure.real, volume_realScaledCube hR u, ENNReal.toReal_ofReal (by positivity), one_div_pow]

/-- When `0 < R`, the cubes `realScaledCube R u` for distinct `u : Fin d → ℤ` are disjoint. -/
theorem pairwiseDisjoint_realScaledCube {d : ℕ} {R : ℝ} (hR : 0 < R) :
    Pairwise (Function.onFun Disjoint (realScaledCube (d := d) R)) := by
  intro u v huv; rw [Function.onFun, Set.disjoint_left]; intro x hxu hxv; apply huv; ext i
  rw [mem_realScaledCube_iff] at hxu hxv
  have h1 : u i < v i + 1 := by
    exact_mod_cast ((div_le_iff₀ hR).mp (hxu i).1).trans_lt ((lt_div_iff₀ hR).mp (hxv i).2)
  have h2 : v i < u i + 1 := by
    exact_mod_cast ((div_le_iff₀ hR).mp (hxv i).1).trans_lt ((lt_div_iff₀ hR).mp (hxu i).2)
  omega

/-- If `0 < R` and `x ∈ realScaledCube R u`, then `u = fun i ↦ ⌊R * x i⌋`. -/
theorem eq_floor_of_mem_realScaledCube {d : ℕ} {R : ℝ} (hR : 0 < R) {u : Fin d → ℤ}
    {x : Fin d → ℝ} (hx : x ∈ realScaledCube R u) : u = fun i ↦ ⌊R * x i⌋ := by
  rw [mem_realScaledCube_iff] at hx; ext i; symm; rw [Int.floor_eq_iff]
  exact ⟨by linarith [(div_le_iff₀ hR).mp (hx i).1],
    by linarith [(lt_div_iff₀ hR).mp (hx i).2]⟩

/-- For every `0 < R` and `x : Fin d → ℝ`, `x` belongs to `realScaledCube R (fun i ↦ ⌊R * x i⌋)`. -/
theorem mem_realScaledCube_floor {d : ℕ} {R : ℝ} (hR : 0 < R) (x : Fin d → ℝ) :
    x ∈ realScaledCube R (fun i ↦ ⌊R * x i⌋) := by
  rw [mem_realScaledCube_iff]; intro i
  rw [div_le_iff₀ hR, lt_div_iff₀ hR, mul_comm (x i) R]
  exact ⟨Int.floor_le (R * x i), Int.lt_floor_add_one (R * x i)⟩

/-- Every point `x ∈ realScaledCube R u` lies within `L∞`-distance `1 / R` of its corner. -/
theorem dist_le_of_mem_realScaledCube {d : ℕ} {R : ℝ} (hR : 0 < R) {u : Fin d → ℤ}
    {x : Fin d → ℝ} (hx : x ∈ realScaledCube R u) :
    dist x (fun i ↦ (u i : ℝ) / R) ≤ 1 / R := by
  rw [dist_pi_le_iff (by positivity : (0 : ℝ) ≤ 1 / R)]; intro i
  rw [mem_realScaledCube_iff] at hx; rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hx i).1)]
  exact ((sub_lt_sub_right (hx i).2 _).trans_eq (by rw [← sub_div, add_sub_cancel_left])).le

/-- Membership in `⋃ u ∈ S, realScaledCube R u` holds iff `(fun i ↦ ⌊R * x i⌋) ∈ S` (`0 < R`). -/
theorem mem_biUnion_realScaledCube_iff {d : ℕ} {R : ℝ} (hR : 0 < R) (S : Set (Fin d → ℤ))
    (x : Fin d → ℝ) : x ∈ (⋃ u ∈ S, realScaledCube R u) ↔ (fun i ↦ ⌊R * x i⌋) ∈ S := by
  refine ⟨fun hx ↦ ?_, fun hm ↦ Set.mem_biUnion hm (mem_realScaledCube_floor hR x)⟩
  obtain ⟨u, huS, hxu⟩ := Set.mem_iUnion₂.mp hx
  rwa [← eq_floor_of_mem_realScaledCube hR hxu]

/-- For `0 < R` and finite `S : Set (Fin d → ℤ)`, the Lebesgue measure of
`⋃ u ∈ S, realScaledCube R u` equals `(S.ncard : ℝ≥0∞) * ENNReal.ofReal ((1 / R) ^ d)`. -/
theorem volume_biUnion_realScaledCube {d : ℕ} {R : ℝ} (hR : 0 < R) {S : Set (Fin d → ℤ)}
    (hS : S.Finite) :
    volume (⋃ u ∈ S, realScaledCube R u) = (S.ncard : ℝ≥0∞) * ENNReal.ofReal ((1 / R) ^ d) := by
  rw [show (⋃ u ∈ S, realScaledCube R u) = ⋃ u ∈ hS.toFinset, realScaledCube R u by ext x; simp]
  rw [measure_biUnion_finset ((pairwiseDisjoint_realScaledCube hR).set_pairwise _)
    fun u _ ↦ measurableSet_realScaledCube R u]
  simp_rw [volume_realScaledCube hR]
  rw [Finset.sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card S hS]

/-- For `0 < R` and finite `S : Set (Fin d → ℤ)`, the real Lebesgue volume of
`⋃ u ∈ S, realScaledCube R u` equals `(S.ncard : ℝ) / R ^ d`. -/
theorem volume_real_biUnion_realScaledCube {d : ℕ} {R : ℝ} (hR : 0 < R) {S : Set (Fin d → ℤ)}
    (hS : S.Finite) :
    volume.real (⋃ u ∈ S, realScaledCube R u) = (S.ncard : ℝ) / R ^ d := by
  rw [Measure.real, volume_biUnion_realScaledCube hR hS, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity), one_div_pow, mul_one_div]

end RealScaledCube

section RealLatticeCounting

private lemma eventually_real_floor_mem_ball {d : ℕ} (x : Fin d → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, (fun i ↦ (⌊R * x i⌋ : ℝ) / R) ∈ Metric.ball x ε := by
  refine eventually_atTop.mpr ⟨max (1 / ε + 1) 1, fun R hR ↦ ?_⟩
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one (le_of_max_le_right hR)
  have hRgt : 1 / ε < R := lt_of_lt_of_le (lt_add_one (1 / ε)) (le_of_max_le_left hR)
  rw [Metric.mem_ball, dist_comm]
  refine (dist_le_of_mem_realScaledCube hRpos (mem_realScaledCube_floor hRpos x)).trans_lt ?_
  rw [div_lt_iff₀ hRpos]
  calc (1 : ℝ) = (1 / ε) * ε := by field_simp
    _ < R * ε := mul_lt_mul_of_pos_right hRgt hε
    _ = ε * R := mul_comm R ε

/-- **Real-dilation Gauss--Dirichlet lattice-point counting theorem**: for any bounded set
`P : Set (Fin d → ℝ)` with `volume (frontier P) = 0`, the normalized lattice-point counts
`((realScaledLatticeSet P R).ncard : ℝ) / R ^ d` converge to `volume.real P` as `R → +∞`. -/
theorem tendsto_ncard_realScaledLatticeSet_div_pow {d : ℕ} {P : Set (Fin d → ℝ)}
    (hB : Bornology.IsBounded P) (hF : volume (frontier P) = 0) :
    Tendsto (fun R : ℝ ↦ ((realScaledLatticeSet P R).ncard : ℝ) / R ^ d)
      atTop (𝓝 (volume.real P)) := by
  let U : ℝ → Set (Fin d → ℝ) := fun R ↦ ⋃ u ∈ realScaledLatticeSet P R, realScaledCube R u
  let F : ℝ → (Fin d → ℝ) → ℝ := fun R ↦ (U R).indicator (1 : (Fin d → ℝ) → ℝ)
  let f : (Fin d → ℝ) → ℝ := (interior P).indicator (1 : (Fin d → ℝ) → ℝ)
  obtain ⟨B₀, hB₀⟩ := hB.subset_closedBall (0 : Fin d → ℝ)
  let bound : (Fin d → ℝ) → ℝ :=
    (Metric.closedBall (0 : Fin d → ℝ) (max B₀ 0 + 1)).indicator (1 : (Fin d → ℝ) → ℝ)
  have hU_meas : ∀ R : ℝ, 0 < R → MeasurableSet (U R) := fun R hR ↦
    MeasurableSet.biUnion (finite_realScaledLatticeSet_of_isBounded hB hR).countable
      fun u _ ↦ measurableSet_realScaledCube R u
  have hF_meas : ∀ᶠ R : ℝ in atTop, AEStronglyMeasurable (F R) volume :=
    eventually_atTop.mpr ⟨1, fun R hR ↦
      aestronglyMeasurable_const.indicator (hU_meas R (lt_of_lt_of_le zero_lt_one hR))⟩
  have h_bound : ∀ᶠ R : ℝ in atTop, ∀ᵐ x ∂volume, ‖F R x‖ ≤ bound x := by
    refine eventually_atTop.mpr ⟨1, fun R hR ↦ Eventually.of_forall fun x ↦ ?_⟩
    by_cases hx : x ∈ U R
    · obtain ⟨u, huP, hxu⟩ := Set.mem_iUnion₂.mp hx
      have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
      have hd1 := (dist_le_of_mem_realScaledCube hRpos hxu).trans (div_le_one_of_le₀ hR hRpos.le)
      have hd2 := (Metric.mem_closedBall.mp (hB₀ huP)).trans (le_max_left B₀ 0)
      have hxK : x ∈ Metric.closedBall (0 : Fin d → ℝ) (max B₀ 0 + 1) := by
        rw [Metric.mem_closedBall]; linarith [dist_triangle x (fun i ↦ (u i : ℝ) / R) 0]
      simp [F, bound, hx, hxK]
    · simp only [F, Set.indicator_of_notMem hx, norm_zero]
      exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
  have h_int_bound : Integrable bound volume := by
    rw [integrable_indicator_iff measurableSet_closedBall]
    exact integrableOn_const (by simp [Metric.isBounded_closedBall.measure_lt_top.ne])
  have h_lim : ∀ᵐ x ∂volume, Tendsto (fun R : ℝ ↦ F R x) atTop (𝓝 (f x)) := by
    have hae : ∀ᵐ x ∂volume, x ∉ frontier P := by rw [ae_iff]; simpa using hF
    filter_upwards [hae] with x hx
    have hmem : x ∈ interior P ∪ interior Pᶜ := by rwa [← compl_frontier_eq_union_interior]
    rcases hmem with hxint | hxext
    · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hxint
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_real_floor_mem_ball x hε]
        with R hR hbq
      have hxU : x ∈ U R := (mem_biUnion_realScaledCube_iff (lt_of_lt_of_le zero_lt_one hR)
        (realScaledLatticeSet P R) x).mpr (mem_realScaledLatticeSet_iff.mpr
        (interior_subset (hball hbq)))
      simp [F, f, hxU, hxint]
    · have hxnot : x ∉ interior P := fun h ↦ interior_subset hxext (interior_subset h)
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hxext
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_real_floor_mem_ball x hε]
        with R hR hbq
      have hxU : x ∉ U R := by
        rw [mem_biUnion_realScaledCube_iff (lt_of_lt_of_le zero_lt_one hR),
          mem_realScaledLatticeSet_iff]
        exact interior_subset (hball hbq)
      simp [F, f, hxU, hxnot]
  have hdct :=
    tendsto_integral_filter_of_dominated_convergence bound hF_meas h_bound h_int_bound h_lim
  have hf_int : ∫ x, f x ∂volume = volume.real P := by
    dsimp only [f]
    rw [integral_indicator_one isOpen_interior.measurableSet, Measure.real_def, Measure.real_def,
      measure_interior_of_null_frontier hF]
  rw [hf_int] at hdct
  refine hdct.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  dsimp only [F]
  rw [integral_indicator_one (hU_meas R hRpos)]
  exact volume_real_biUnion_realScaledCube hRpos (finite_realScaledLatticeSet_of_isBounded hB hRpos)

/-- Continuous linear equivalences preserve Haar-null frontiers: if `μ (frontier P) = 0` for an
additive Haar measure `μ` on `E`, then `ν (frontier (e '' P)) = 0` for every additive Haar
measure `ν` on `F`. -/
theorem measure_frontier_continuousLinearEquiv_eq_zero
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (μ : Measure E) [μ.IsAddHaarMeasure] (ν : Measure F) [ν.IsAddHaarMeasure]
    (e : E ≃L[ℝ] F) {P : Set E} (hP : μ (frontier P) = 0) :
    ν (frontier (e '' P)) = 0 := by
  have hfr : frontier (e '' P) = e '' frontier P := (e.toHomeomorph.image_frontier P).symm
  have hHaar : (Measure.map e μ).IsAddHaarMeasure := e.isAddHaarMeasure_map μ
  have hEq : ν = Measure.addHaarScalarFactor ν (Measure.map e μ) • Measure.map e μ :=
    Measure.isAddLeftInvariant_eq_smul ν (Measure.map e μ)
  have hmeas : MeasurableSet (e '' frontier P) := hfr ▸ isClosed_frontier.measurableSet
  rw [hfr, hEq, smul_apply, Measure.map_apply e.continuous.measurable hmeas,
    e.injective.preimage_image, hP, smul_zero]

/-- Volume specialization of `MeasureTheory.measure_frontier_continuousLinearEquiv_eq_zero`. -/
theorem volume_frontier_continuousLinearEquiv_eq_zero
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasureSpace F] [BorelSpace F]
    [Measure.IsAddHaarMeasure (volume : Measure F)]
    (μ : Measure E) [μ.IsAddHaarMeasure] (e : E ≃L[ℝ] F) {P : Set E} (hP : μ (frontier P) = 0) :
    volume (frontier (e '' P)) = 0 :=
  measure_frontier_continuousLinearEquiv_eq_zero μ volume e hP

end RealLatticeCounting

end MeasureTheory

namespace ZLattice

open Filter MeasureTheory
open scoped Pointwise Topology

section FullLatticeAsymptotics

/-- A closed ball intersects any discrete `ℤ`-submodule of a finite-dimensional real normed space
in a finite set. -/
theorem finite_closedBall_inter_lattice {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L]
    (R : ℝ) : (Metric.closedBall (0 : E) R ∩ (L : Set E)).Finite :=
  let hL : DiscreteTopology L.toAddSubgroup := (inferInstance : DiscreteTopology L)
  Metric.finite_isBounded_inter_isClosed hL.isDiscrete Metric.isBounded_closedBall
    (AddSubgroup.isClosed_of_discreteTopology : IsClosed (L.toAddSubgroup : Set E))

/-- Any dilated bounded set `R • P` intersects a discrete `ℤ`-submodule of a finite-dimensional
real normed space in a finite set. -/
theorem finite_inter_smul_of_isBounded {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L]
    {P : Set E} (hB : Bornology.IsBounded P) (R : ℝ) : ((L : Set E) ∩ R • P).Finite := by
  obtain ⟨B₀, hB₀⟩ := hB.subset_closedBall (0 : E)
  refine (finite_closedBall_inter_lattice L (|R| * max B₀ 0)).subset ?_
  rintro _ ⟨hxL, ⟨p, hp, rfl⟩⟩
  refine ⟨?_, hxL⟩
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs]
  have hpB : ‖p‖ ≤ B₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hB₀ hp
  exact mul_le_mul_of_nonneg_left (hpB.trans (le_max_left B₀ 0)) (abs_nonneg R)

/-- **Full-lattice real-dilation Gauss--Dirichlet counting theorem**: for any full `ℤ`-lattice
`L : Submodule ℤ E` in a finite-dimensional real normed space `E`, any additive Haar measure `μ`,
and any bounded set `P : Set E` with `μ (frontier P) = 0`,
`(((L : Set E) ∩ R • P).ncard : ℝ) / R ^ (Module.finrank ℝ E) → μ.real P / ZLattice.covolume L μ`
as `R → +∞`. Holds for all dimensions `Module.finrank ℝ E ≥ 0`, including `Subsingleton E`. -/
theorem tendsto_ncard_inter_smul_div_pow
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (μ : Measure E := by volume_tac) [μ.IsAddHaarMeasure]
    {P : Set E} (hB : Bornology.IsBounded P) (hF : μ (frontier P) = 0) :
    Tendsto (fun R : ℝ ↦ (((L : Set E) ∩ R • P).ncard : ℝ) / R ^ Module.finrank ℝ E)
      atTop (𝓝 (μ.real P / ZLattice.covolume L μ)) := by
  have hfin : Module.Finite ℤ L := ZLattice.module_finite ℝ L
  have hfree : Module.Free ℤ L := ZLattice.module_free ℝ L
  let eIdx : Module.Free.ChooseBasisIndex ℤ L ≃ Fin (Module.finrank ℝ E) :=
    Fintype.equivOfCardEq (by
      rw [← Module.finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ L, Fintype.card_fin])
  let b : Module.Basis (Fin (Module.finrank ℝ E)) ℤ L := (Module.Free.chooseBasis ℤ L).reindex eIdx
  let bR : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E := b.ofZLatticeBasis ℝ L
  let φ : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) := bR.equivFunL
  have hlimQ := MeasureTheory.tendsto_ncard_realScaledLatticeSet_div_pow
    (φ.lipschitzWith.isBounded_image hB)
    (MeasureTheory.volume_frontier_continuousLinearEquiv_eq_zero μ φ hF)
  have hvolQ : volume.real (φ '' P) = μ.real P / ZLattice.covolume L μ := by
    have him : φ '' P = bR.equivFun '' P := rfl
    rw [him, Measure.real, Measure.real, ZLattice.volume_image_eq_measure_div_covolume L b μ P,
      ENNReal.toReal_div, ENNReal.toReal_ofReal (ZLattice.covolume_pos L μ).le]
  rw [hvolQ] at hlimQ
  refine hlimQ.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  congr 2
  refine Set.ncard_congr (fun u _ ↦ φ.symm (fun i ↦ (u i : ℝ))) ?_ ?_ ?_
  · intro u hu
    obtain ⟨p, hpP, hpφ⟩ := (mem_realScaledLatticeSet_iff).mp hu
    have hvec : φ.symm (fun i ↦ (u i : ℝ)) = ((∑ i, u i • b i : L) : E) := by
      apply φ.injective; ext i; rw [φ.apply_symm_apply]; symm
      change (bR.repr ((∑ j, u j • b j : L) : E)) i = (u i : ℝ)
      have hi : b.repr (∑ j, u j • b j) i = u i := congrFun (b.repr_sum_self u) i
      rw [b.ofZLatticeBasis_repr_apply ℝ L (∑ j, u j • b j) i, hi]
    refine ⟨hvec ▸ (∑ i, u i • b i).property, ⟨p, hpP, φ.injective ?_⟩⟩
    ext i; rw [φ.apply_symm_apply, map_smul, Pi.smul_apply, smul_eq_mul, hpφ,
      mul_div_cancel₀ _ hR.ne']
  · intro u₁ _ u₂ _ heq
    ext i
    have heq' := congrArg (fun x ↦ (φ x) i) heq
    rw [φ.apply_symm_apply, φ.apply_symm_apply] at heq'
    exact_mod_cast heq'
  · intro x ⟨hxL, p, hpP, hpx⟩
    let u : Fin (Module.finrank ℝ E) → ℤ := fun i ↦ b.repr ⟨x, hxL⟩ i
    have hφx : φ x = fun i ↦ (u i : ℝ) := by
      ext i; change (bR.repr ((⟨x, hxL⟩ : L) : E)) i = (u i : ℝ)
      rw [b.ofZLatticeBasis_repr_apply ℝ L ⟨x, hxL⟩ i]
    refine ⟨u, (mem_realScaledLatticeSet_iff).mpr ⟨p, hpP, ?_⟩,
      φ.injective (by rw [φ.apply_symm_apply, hφx])⟩
    ext i; have hpxi := congrArg (fun y ↦ (φ y) i) hpx
    rw [map_smul, Pi.smul_apply, smul_eq_mul, hφx] at hpxi
    exact eq_div_of_mul_eq hR.ne' (mul_comm R (φ p i) ▸ hpxi)

/-- Variant of `ZLattice.tendsto_ncard_inter_smul_div_pow` excluding `{0}` when
`1 ≤ Module.finrank ℝ E`. -/
theorem tendsto_ncard_diff_zero_inter_smul_div_pow
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (hd : 1 ≤ Module.finrank ℝ E) (μ : Measure E := by volume_tac) [μ.IsAddHaarMeasure]
    {P : Set E} (hB : Bornology.IsBounded P) (hF : μ (frontier P) = 0) :
    Tendsto (fun R : ℝ ↦ ((((L : Set E) \ {0}) ∩ R • P).ncard : ℝ) / R ^ Module.finrank ℝ E)
      atTop (𝓝 (μ.real P / ZLattice.covolume L μ)) := by
  have hall := tendsto_ncard_inter_smul_div_pow L μ hB hF
  have hlo : Tendsto (fun R : ℝ ↦ (((L : Set E) ∩ R • P).ncard : ℝ) / R ^ Module.finrank ℝ E -
      1 / R ^ Module.finrank ℝ E) atTop (𝓝 (μ.real P / ZLattice.covolume L μ)) := by
    simpa using hall.sub ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (Filter.tendsto_pow_atTop (Nat.ne_of_gt hd)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hall ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have hfin := finite_inter_smul_of_isBounded L hB R
    have hdiff : ((L : Set E) \ {0}) ∩ R • P = ((L : Set E) ∩ R • P) \ {0} := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff, SetLike.mem_coe]
      tauto
    rw [hdiff, ← sub_div]
    refine div_le_div_of_nonneg_right ?_ (pow_pos hR _).le
    by_cases h0 : (0 : E) ∈ (L : Set E) ∩ R • P
    · have hcast : ((((L : Set E) ∩ R • P) \ {0}).ncard : ℝ) + 1 =
          (((L : Set E) ∩ R • P).ncard : ℝ) := by
        exact_mod_cast Set.ncard_sdiff_singleton_add_one h0 hfin
      linarith
    · rw [Set.sdiff_singleton_eq_self h0]; linarith
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have hcard_le : ((((L : Set E) \ {0}) ∩ R • P).ncard : ℝ) ≤
        (((L : Set E) ∩ R • P).ncard : ℝ) := by
      exact_mod_cast Set.ncard_le_ncard (Set.inter_subset_inter_left _ Set.sdiff_subset)
        (finite_inter_smul_of_isBounded L hB R)
    exact div_le_div_of_nonneg_right hcard_le (pow_pos hR _).le

end FullLatticeAsymptotics

end ZLattice

end
