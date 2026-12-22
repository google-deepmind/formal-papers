module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Unit Hypercube Measure and Shortest Closed Euclidean Tour Length

This module introduces the $d$-dimensional unit hypercube $[0, 1]^d \subset
\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,d)$ with its uniform probability measure
`EuclideanSpace.unitCubeMeasure`, together with the shortest closed tour length
`ProbabilityTheory.euclideanTourLength` through $n$ points in a pseudometric space.

## Main declarations

* **Unit hypercube and uniform probability measure** (`namespace EuclideanSpace`):
  - `EuclideanSpace.unitCube`, `EuclideanSpace.unitCube_def`, `EuclideanSpace.mem_unitCube_iff`,
    `EuclideanSpace.isClosed_unitCube`, `EuclideanSpace.isCompact_unitCube`,
    `EuclideanSpace.measurableSet_unitCube`, `EuclideanSpace.dist_le_sqrt_of_mem_unitCube`.
  - `EuclideanSpace.volume_unitCube`, `EuclideanSpace.unitCubeMeasure`,
    `EuclideanSpace.unitCubeMeasure_def`, `EuclideanSpace.instIsProbabilityMeasureUnitCubeMeasure`,
    `EuclideanSpace.unitCubeMeasure_unitCube`, `EuclideanSpace.ae_mem_unitCube`,
    `EuclideanSpace.ae_mem_unitCube_pi`, `EuclideanSpace.unitCubeMeasure_singleton`.
  - `EuclideanSpace.unitCubeMeasure_ball_ge`, `EuclideanSpace.unitCubeMeasure_real_ball_ge`:
    inward-box volume lower bound for Euclidean balls centered in $[0, 1]^d$.
  - `EuclideanSpace.exists_ne_dist_le_of_mem_unitCube`: deterministic pigeonhole closest-pair
    bound on $[0, 1]^d$.
* **Shortest closed Euclidean tour length** (`namespace ProbabilityTheory`):
  - `ProbabilityTheory.cycleTourLength`, `ProbabilityTheory.euclideanTourLength`,
    `ProbabilityTheory.euclideanTourLength_le_cycleTourLength`,
    `ProbabilityTheory.exists_perm_euclideanTourLength_eq`,
    `ProbabilityTheory.euclideanTourLength_nonneg`,
    `ProbabilityTheory.euclideanTourLength_comp_perm`.
  - Small-configuration identities: `ProbabilityTheory.euclideanTourLength_zero`,
    `ProbabilityTheory.euclideanTourLength_one`, `ProbabilityTheory.euclideanTourLength_two`,
    `ProbabilityTheory.euclideanTourLength_three`.
  - Steele's triangle-inequality bounds:
    `ProbabilityTheory.euclideanTourLength_comp_succAbove_le` (deletion monotonicity),
    `ProbabilityTheory.euclideanTourLength_le_comp_succAbove_add_two_mul_dist` (insertion bound),
    `ProbabilityTheory.euclideanTourLength_le_comp_succAbove_add_two_mul_inf'` (nearest-neighbor
    insertion bound), `ProbabilityTheory.euclideanTourLength_sub_comp_succAbove_le_two_mul_inf'`,
    `ProbabilityTheory.abs_euclideanTourLength_sub_le_two_mul_dist` (single-point replacement),
    `ProbabilityTheory.lipschitzWith_euclideanTourLength`,
    `ProbabilityTheory.continuous_euclideanTourLength`,
    `ProbabilityTheory.measurable_euclideanTourLength`,
    `ProbabilityTheory.euclideanTourLength_le_of_mem_unitCube`.
  - `[Nontrivial]` witness: `ProbabilityTheory.unitSquareCorners` and
    `ProbabilityTheory.euclideanTourLength_unitSquareCorners`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace EuclideanSpace

/-! ### 1. Unit hypercube carrier and uniform probability measure -/

section UnitCube

/-- The standard $d$-dimensional unit hypercube $[0, 1]^d \subset \mathbb{R}^d$. -/
def unitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ j, x j ∈ Icc (0 : ℝ) 1}

/-- Definitional expansion of `EuclideanSpace.unitCube`. -/
theorem unitCube_def (d : ℕ) :
    unitCube d = {x : EuclideanSpace ℝ (Fin d) | ∀ j, x j ∈ Icc (0 : ℝ) 1} := rfl

@[simp, grind =]
theorem mem_unitCube_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitCube d ↔ ∀ j, x j ∈ Icc (0 : ℝ) 1 := Iff.rfl

/-- The origin belongs to `EuclideanSpace.unitCube d`. -/
theorem zero_mem_unitCube (d : ℕ) : (0 : EuclideanSpace ℝ (Fin d)) ∈ unitCube d :=
  fun _ ↦ ⟨le_rfl, zero_le_one⟩

/-- The unit hypercube $[0, 1]^d$ is closed. -/
theorem isClosed_unitCube (d : ℕ) : IsClosed (unitCube d) := by
  rw [unitCube_def]
  have heq : {x : EuclideanSpace ℝ (Fin d) | ∀ j, x j ∈ Icc (0 : ℝ) 1} =
      ⋂ j : Fin d, (EuclideanSpace.proj j) ⁻¹' Icc (0 : ℝ) 1 := by
    ext x; simp
  rw [heq]
  exact isClosed_iInter fun j ↦ isClosed_Icc.preimage (EuclideanSpace.proj j).continuous

/-- The unit hypercube $[0, 1]^d$ is Borel measurable. -/
theorem measurableSet_unitCube (d : ℕ) : MeasurableSet (unitCube d) :=
  (isClosed_unitCube d).measurableSet

/-- Any two points in `[0, 1]^d` lie at Euclidean distance at most $\sqrt{d}$. -/
theorem dist_le_sqrt_of_mem_unitCube {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ unitCube d) (hy : y ∈ unitCube d) : dist x y ≤ Real.sqrt d := by
  rw [EuclideanSpace.dist_eq]
  refine Real.sqrt_le_sqrt ?_
  calc
    ∑ j : Fin d, dist (x j) (y j) ^ 2 ≤ ∑ _j : Fin d, (1 : ℝ) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hxj := hx j
      have hyj := hy j
      rw [Real.dist_eq, sq_abs]
      have hab : |x j - y j| ≤ 1 :=
        abs_le.mpr ⟨by linarith [hxj.1, hyj.2], by linarith [hxj.2, hyj.1]⟩
      nlinarith [sq_abs (x j - y j), abs_nonneg (x j - y j)]
    _ = (d : ℝ) := by simp

/-- The unit hypercube $[0, 1]^d$ is compact. -/
theorem isCompact_unitCube (d : ℕ) : IsCompact (unitCube d) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_unitCube d) ?_
  rw [Metric.isBounded_iff]
  exact ⟨Real.sqrt d, fun x hx y hy ↦ dist_le_sqrt_of_mem_unitCube hx hy⟩

private lemma volume_box_pi {d : ℕ} (a b : Fin d → ℝ) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))) {x | ∀ j, x j ∈ Icc (a j) (b j)} =
      ∏ j : Fin d, ENNReal.ofReal (b j - a j) := by
  let rect : Set (Fin d → ℝ) := Set.univ.pi fun j ↦ Icc (a j) (b j)
  have hpre : (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹' rect =
      {x : EuclideanSpace ℝ (Fin d) | ∀ j, x j ∈ Icc (a j) (b j)} := by
    ext x; simp [rect, Pi.le_def, forall_and]
  have hm : MeasurableSet rect := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  rw [← hpre, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).measure_preimage
    hm.nullMeasurableSet]
  change (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) rect = _
  rw [Measure.pi_pi]
  simp [Real.volume_Icc]

/-- The $d$-dimensional Lebesgue volume of `EuclideanSpace.unitCube d` is `1`. -/
@[simp]
theorem volume_unitCube (d : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))) (unitCube d) = 1 := by
  rw [unitCube_def, volume_box_pi]
  simp

/-- The uniform Borel probability measure on `[0, 1]^d ⊂ EuclideanSpace ℝ (Fin d)`. -/
noncomputable def unitCubeMeasure (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (unitCube d)

/-- Definitional expansion of `EuclideanSpace.unitCubeMeasure`. -/
theorem unitCubeMeasure_def (d : ℕ) :
    unitCubeMeasure d = (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (unitCube d) := rfl

/-- `EuclideanSpace.unitCubeMeasure d` is a Borel probability measure. -/
instance instIsProbabilityMeasureUnitCubeMeasure (d : ℕ) :
    IsProbabilityMeasure (unitCubeMeasure d) :=
  ⟨by rw [unitCubeMeasure_def, Measure.restrict_apply_univ, volume_unitCube]⟩

@[simp]
theorem unitCubeMeasure_unitCube (d : ℕ) : unitCubeMeasure d (unitCube d) = 1 := by
  rw [unitCubeMeasure_def, Measure.restrict_apply (measurableSet_unitCube d), inter_self,
    volume_unitCube]

/-- A sample from `EuclideanSpace.unitCubeMeasure d` lies in `EuclideanSpace.unitCube d`
almost surely. -/
theorem ae_mem_unitCube (d : ℕ) :
    ∀ᵐ x ∂unitCubeMeasure d, x ∈ unitCube d := by
  rw [ae_iff]
  change (unitCubeMeasure d) (unitCube d)ᶜ = 0
  rw [prob_compl_eq_zero_iff (measurableSet_unitCube d), unitCubeMeasure_unitCube]

/-- Under the $n$-fold product of `EuclideanSpace.unitCubeMeasure d`, every coordinate belongs to
`EuclideanSpace.unitCube d` almost surely. -/
theorem ae_mem_unitCube_pi (d n : ℕ) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ unitCubeMeasure d), ∀ i : Fin n, x i ∈ unitCube d :=
  ae_all_iff.mpr fun i ↦
    (measurePreserving_eval (fun _ : Fin n ↦ unitCubeMeasure d) i).quasiMeasurePreserving.ae
      (ae_mem_unitCube d)

/-- For `1 ≤ d`, `EuclideanSpace.unitCubeMeasure d` assigns measure zero to every singleton. -/
theorem unitCubeMeasure_singleton {d : ℕ} (hd : 1 ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    unitCubeMeasure d {x} = 0 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    refine ⟨0, EuclideanSpace.single ⟨0, hd⟩ 1, fun h ↦ ?_⟩
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hd⟩) h
    simp at h0
  rw [unitCubeMeasure_def, Measure.restrict_apply (MeasurableSet.singleton x)]
  exact measure_mono_null inter_subset_left (measure_singleton x)

/-- **Inward-box volume lower bound**: for `1 ≤ d`, `p ∈ unitCube d`, and `0 < r ≤ √d`, the open
Euclidean ball of radius `r` centered at `p` has `unitCubeMeasure d`-measure at least
`(r / (2 √d))^d`. -/
theorem unitCubeMeasure_ball_ge {d : ℕ} (hd : 1 ≤ d) {p : EuclideanSpace ℝ (Fin d)}
    (hp : p ∈ unitCube d) {r : ℝ} (hr0 : 0 < r) (hr : r ≤ Real.sqrt d) :
    ENNReal.ofReal ((r / (2 * Real.sqrt d)) ^ d) ≤ unitCubeMeasure d (Metric.ball p r) := by
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  let s : ℝ := r / (2 * Real.sqrt d)
  have hs0 : 0 < s := by positivity
  have hs_half : s ≤ 1 / 2 := by
    rw [show s = r / (2 * Real.sqrt d) from rfl, div_le_div_iff₀ (by positivity) two_pos]
    linarith
  let a : Fin d → ℝ := fun j ↦ if p j ≤ 1 / 2 then p j else p j - s
  let b : Fin d → ℝ := fun j ↦ if p j ≤ 1 / 2 then p j + s else p j
  let box : Set (EuclideanSpace ℝ (Fin d)) := {y | ∀ j, y j ∈ Icc (a j) (b j)}
  have hbox_cube : box ⊆ unitCube d := fun y hy j ↦ by
    have h1 := hy j
    have hpj := hp j
    dsimp only [a, b] at h1
    split_ifs at h1 with hle
    · exact ⟨hpj.1.trans h1.1, h1.2.trans (by linarith)⟩
    · exact ⟨by linarith [h1.1], h1.2.trans hpj.2⟩
  have hbox_ball : box ⊆ Metric.ball p r := fun y hy ↦ by
    rw [Metric.mem_ball, EuclideanSpace.dist_eq]
    have hsum : ∑ j : Fin d, dist (y j) (p j) ^ 2 ≤ (d : ℝ) * s ^ 2 := by
      calc
        ∑ j : Fin d, dist (y j) (p j) ^ 2 ≤ ∑ _j : Fin d, s ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have h1 := hy j
          dsimp only [a, b] at h1
          rw [Real.dist_eq, sq_abs]
          have hab : |y j - p j| ≤ s := by
            split_ifs at h1 <;> exact abs_le.mpr ⟨by linarith [h1.1], by linarith [h1.2]⟩
          nlinarith [sq_abs (y j - p j), abs_nonneg (y j - p j)]
        _ = (d : ℝ) * s ^ 2 := by simp
    calc
      Real.sqrt (∑ j : Fin d, dist (y j) (p j) ^ 2)
          ≤ Real.sqrt ((d : ℝ) * s ^ 2) := Real.sqrt_le_sqrt hsum
      _ = Real.sqrt d * s := by
          rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hs0.le]
      _ = r / 2 := by
          dsimp only [s]
          field_simp [hsd.ne']
      _ < r := half_lt_self hr0
  have hba : ∀ j : Fin d, b j - a j = s := fun j ↦ by
    dsimp only [a, b]; split_ifs <;> ring
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin d))) box = ENNReal.ofReal (s ^ d) := by
    rw [volume_box_pi]
    simp_rw [hba, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← ENNReal.ofReal_pow hs0.le]
  rw [unitCubeMeasure_def, Measure.restrict_apply Metric.isOpen_ball.measurableSet, ← hvol]
  exact measure_mono (subset_inter hbox_ball hbox_cube)

/-- Real-valued inward-box volume lower bound for `EuclideanSpace.unitCubeMeasure`. -/
theorem unitCubeMeasure_real_ball_ge {d : ℕ} (hd : 1 ≤ d) {p : EuclideanSpace ℝ (Fin d)}
    (hp : p ∈ unitCube d) {r : ℝ} (hr0 : 0 < r) (hr : r ≤ Real.sqrt d) :
    (r / (2 * Real.sqrt d)) ^ d ≤ (unitCubeMeasure d).real (Metric.ball p r) := by
  rw [measureReal_def]
  have hnonneg : 0 ≤ (r / (2 * Real.sqrt d)) ^ d := by positivity
  exact (ENNReal.toReal_ofReal hnonneg).symm.trans_le
    (ENNReal.toReal_mono (measure_ne_top _ _) (unitCubeMeasure_ball_ge hd hp hr0 hr))

/-- **Pigeonhole closest-pair bound on `[0, 1]^d`**: whenever `k ≥ 1` and `k ^ d < m`, any `m`
points in `unitCube d` contain two distinct points at Euclidean distance at most `√d / k`. -/
theorem exists_ne_dist_le_of_mem_unitCube {d k m : ℕ} (hk : 1 ≤ k) (hkm : k ^ d < m)
    {x : Fin m → EuclideanSpace ℝ (Fin d)} (hx : ∀ i, x i ∈ unitCube d) :
    ∃ i j : Fin m, i ≠ j ∧ dist (x i) (x j) ≤ Real.sqrt d / k := by
  let cell : Fin m → (Fin d → Fin k) := fun i c ↦
    ⟨min (Nat.floor ((k : ℝ) * x i c)) (k - 1), by omega⟩
  have hcard : Fintype.card (Fin d → Fin k) < Fintype.card (Fin m) := by
    simpa [Fintype.card_pi, Fintype.card_fin] using hkm
  obtain ⟨i, j, hij, hcell⟩ := Fintype.exists_ne_map_eq_of_card_lt cell hcard
  refine ⟨i, j, hij, ?_⟩
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hcoord : ∀ c : Fin d, |x i c - x j c| ≤ 1 / (k : ℝ) := by
    intro c
    have heq : min (Nat.floor ((k : ℝ) * x i c)) (k - 1) =
        min (Nat.floor ((k : ℝ) * x j c)) (k - 1) := by
      have := congr_fun hcell c
      exact congr_arg Fin.val this
    let q : ℕ := min (Nat.floor ((k : ℝ) * x i c)) (k - 1)
    have hmem : ∀ l : Fin m, min (Nat.floor ((k : ℝ) * x l c)) (k - 1) = q →
        (q : ℝ) ≤ (k : ℝ) * x l c ∧ (k : ℝ) * x l c ≤ (q : ℝ) + 1 := by
      intro l hql
      have hxl := hx l c
      have hnn : 0 ≤ (k : ℝ) * x l c := mul_nonneg hk_pos.le hxl.1
      have hle_k : (k : ℝ) * x l c ≤ (k : ℝ) := by nlinarith [hxl.2]
      by_cases hlt : Nat.floor ((k : ℝ) * x l c) ≤ k - 1
      · have hfq : Nat.floor ((k : ℝ) * x l c) = q := by
          rw [← hql, min_eq_left hlt]
        rw [← hfq]
        exact ⟨Nat.floor_le hnn, (Nat.lt_floor_add_one _).le⟩
      · have hfq : k - 1 = q := by
          rw [← hql, min_eq_right (Nat.le_of_not_ge hlt)]
        have hfl_ge : k - 1 ≤ Nat.floor ((k : ℝ) * x l c) := by omega
        have hq_cast : (q : ℝ) + 1 = (k : ℝ) := by
          rw [← hfq, Nat.cast_sub hk, Nat.cast_one]; ring
        refine ⟨?_, hq_cast.symm ▸ hle_k⟩
        exact (Nat.cast_le.mpr (hfq ▸ hfl_ge)).trans (Nat.floor_le hnn)
    have hi := hmem i rfl
    have hj := hmem j heq.symm
    have hmul : |(k : ℝ) * (x i c - x j c)| ≤ 1 := by
      rw [mul_sub, abs_le]
      exact ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_of_pos hk_pos] at hmul
    exact (le_div_iff₀' hk_pos).mpr (by linarith)
  rw [EuclideanSpace.dist_eq]
  have hsum : ∑ c : Fin d, dist (x i c) (x j c) ^ 2 ≤ (d : ℝ) / (k : ℝ) ^ 2 := by
    calc
      ∑ c : Fin d, dist (x i c) (x j c) ^ 2 ≤ ∑ _c : Fin d, (1 / (k : ℝ)) ^ 2 := by
        refine Finset.sum_le_sum fun c _ ↦ ?_
        rw [Real.dist_eq, sq_abs]
        have hc := hcoord c
        nlinarith [sq_abs (x i c - x j c), abs_nonneg (x i c - x j c)]
      _ = (d : ℝ) / (k : ℝ) ^ 2 := by simp [div_eq_mul_inv]
  calc
    Real.sqrt (∑ c : Fin d, dist (x i c) (x j c) ^ 2)
        ≤ Real.sqrt ((d : ℝ) / (k : ℝ) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt d / k := by
        rw [Real.sqrt_div (Nat.cast_nonneg d), Real.sqrt_sq hk_pos.le]

end UnitCube

end EuclideanSpace

namespace ProbabilityTheory

/-! ### 2. Shortest closed Euclidean tour length and geometric bounds -/

section CycleAndTour

variable {X : Type*} [PseudoMetricSpace X]

private def cyclicNext {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

private def cyclicShift {n : ℕ} (s : ℕ) : Equiv.Perm (Fin n) where
  toFun i := ⟨(i.val + s) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩
  invFun i := ⟨(i.val + (n - s % n)) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩
  left_inv i := by
    ext
    have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
    have hsm : s % n < n := Nat.mod_lt s hn
    have hdiv : n * (s / n) + s % n = s := Nat.div_add_mod s n
    have hmul : s + (n - s % n) = n * (s / n + 1) := by rw [Nat.mul_add, mul_one]; omega
    dsimp only
    calc
      ((i.val + s) % n + (n - s % n)) % n
          = (i.val + s + (n - s % n)) % n := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      _ = (i.val + n * (s / n + 1)) % n := by rw [Nat.add_assoc, hmul]
      _ = i.val := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
  right_inv i := by
    ext
    have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
    have hsm : s % n < n := Nat.mod_lt s hn
    have hdiv : n * (s / n) + s % n = s := Nat.div_add_mod s n
    have hmul : (n - s % n) + s = n * (s / n + 1) := by rw [Nat.mul_add, mul_one]; omega
    dsimp only
    calc
      ((i.val + (n - s % n)) % n + s) % n
          = (i.val + (n - s % n) + s) % n := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      _ = (i.val + n * (s / n + 1)) % n := by rw [Nat.add_assoc, hmul]
      _ = i.val := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]

private lemma cyclicNext_cyclicShift {n : ℕ} (s : ℕ) (i : Fin n) :
    cyclicNext (cyclicShift s i) = cyclicShift s (cyclicNext i) := by
  ext
  simp only [cyclicNext, cyclicShift, Equiv.coe_fn_mk]
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_mod ((i.val + 1) % n), Nat.mod_mod,
    ← Nat.add_mod]
  congr 1
  omega

/-- The total length of the closed cyclic tour visiting `x (σ 0), x (σ 1), ..., x (σ (n - 1))`
and returning to `x (σ 0)`. -/
def cycleTourLength {n : ℕ} (x : Fin n → X) (σ : Equiv.Perm (Fin n)) : ℝ :=
  ∑ i : Fin n, dist (x (σ i)) (x (σ ⟨(i.val + 1) % n,
    Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩))

/-- Definitional expansion of `ProbabilityTheory.cycleTourLength`. -/
theorem cycleTourLength_def {n : ℕ} (x : Fin n → X) (σ : Equiv.Perm (Fin n)) :
    cycleTourLength x σ =
      ∑ i : Fin n, dist (x (σ i)) (x (σ ⟨(i.val + 1) % n,
        Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩)) := rfl

private lemma cycleTourLength_eq_sum_cyclicNext {n : ℕ} (x : Fin n → X) (σ : Equiv.Perm (Fin n)) :
    cycleTourLength x σ = ∑ i : Fin n, dist (x (σ i)) (x (σ (cyclicNext i))) := rfl

/-- Every closed cyclic tour has nonnegative length. -/
theorem cycleTourLength_nonneg {n : ℕ} (x : Fin n → X) (σ : Equiv.Perm (Fin n)) :
    0 ≤ cycleTourLength x σ :=
  Finset.sum_nonneg fun _ _ ↦ dist_nonneg

/-- Reindexing points by a permutation `τ` shifts the tour permutation on the left. -/
theorem cycleTourLength_comp_perm {n : ℕ} (x : Fin n → X) (τ σ : Equiv.Perm (Fin n)) :
    cycleTourLength (x ∘ τ) σ = cycleTourLength x (τ * σ) := rfl

private lemma cycleTourLength_mul_cyclicShift {n : ℕ} (x : Fin n → X) (σ : Equiv.Perm (Fin n))
    (s : ℕ) : cycleTourLength x (σ * cyclicShift s) = cycleTourLength x σ := by
  rw [cycleTourLength_eq_sum_cyclicNext, cycleTourLength_eq_sum_cyclicNext]
  refine Fintype.sum_equiv (cyclicShift s) _ _ fun i ↦ ?_
  change dist (x (σ (cyclicShift s i))) (x (σ (cyclicShift s (cyclicNext i)))) =
    dist (x (σ (cyclicShift s i))) (x (σ (cyclicNext (cyclicShift s i))))
  rw [cyclicNext_cyclicShift]

/-- The shortest closed Euclidean (or pseudometric) tour length through `n` points `x : Fin n → X`,
defined as the minimum of `cycleTourLength x σ` over all permutations `σ : Equiv.Perm (Fin n)`. -/
noncomputable def euclideanTourLength {n : ℕ} (x : Fin n → X) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (cycleTourLength x)

/-- Definitional expansion of `ProbabilityTheory.euclideanTourLength`. -/
theorem euclideanTourLength_def {n : ℕ} (x : Fin n → X) :
    euclideanTourLength x = Finset.univ.inf' Finset.univ_nonempty (cycleTourLength x) := rfl

/-- The shortest closed tour length is bounded above by the length of any cyclic permutation. -/
theorem euclideanTourLength_le_cycleTourLength {n : ℕ} (x : Fin n → X) (σ : Equiv.Perm (Fin n)) :
    euclideanTourLength x ≤ cycleTourLength x σ :=
  Finset.inf'_le (cycleTourLength x) (Finset.mem_univ σ)

/-- Lower bound characterization of `ProbabilityTheory.euclideanTourLength`. -/
theorem le_euclideanTourLength_iff {n : ℕ} {x : Fin n → X} {a : ℝ} :
    a ≤ euclideanTourLength x ↔ ∀ σ : Equiv.Perm (Fin n), a ≤ cycleTourLength x σ := by
  simp [euclideanTourLength_def]

/-- Every finite point configuration attains its shortest closed tour length at some permutation. -/
theorem exists_perm_euclideanTourLength_eq {n : ℕ} (x : Fin n → X) :
    ∃ σ : Equiv.Perm (Fin n), cycleTourLength x σ = euclideanTourLength x := by
  obtain ⟨σ, _, hσ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (cycleTourLength x)
  exact ⟨σ, hσ.symm⟩

/-- The shortest closed tour length is always nonnegative. -/
theorem euclideanTourLength_nonneg {n : ℕ} (x : Fin n → X) : 0 ≤ euclideanTourLength x :=
  le_euclideanTourLength_iff.mpr fun σ ↦ cycleTourLength_nonneg x σ

/-- Relabeling the input points by a permutation preserves
`ProbabilityTheory.euclideanTourLength`. -/
theorem euclideanTourLength_comp_perm {n : ℕ} (x : Fin n → X) (τ : Equiv.Perm (Fin n)) :
    euclideanTourLength (x ∘ τ) = euclideanTourLength x := by
  refine le_antisymm ?_ ?_
  · obtain ⟨σ, hσ⟩ := exists_perm_euclideanTourLength_eq x
    rw [← hσ]
    calc
      euclideanTourLength (x ∘ τ) ≤ cycleTourLength (x ∘ τ) (τ⁻¹ * σ) :=
        euclideanTourLength_le_cycleTourLength _ _
      _ = cycleTourLength x σ := by rw [cycleTourLength_comp_perm, mul_inv_cancel_left]
  · obtain ⟨σ, hσ⟩ := exists_perm_euclideanTourLength_eq (x ∘ τ)
    rw [← hσ, cycleTourLength_comp_perm]
    exact euclideanTourLength_le_cycleTourLength x (τ * σ)

@[simp, grind =]
theorem euclideanTourLength_zero (x : Fin 0 → X) : euclideanTourLength x = 0 := by
  refine le_antisymm ?_ (euclideanTourLength_nonneg x)
  exact (euclideanTourLength_le_cycleTourLength x 1).trans_eq (by simp [cycleTourLength_def])

@[simp, grind =]
theorem euclideanTourLength_one (x : Fin 1 → X) : euclideanTourLength x = 0 := by
  refine le_antisymm ?_ (euclideanTourLength_nonneg x)
  exact (euclideanTourLength_le_cycleTourLength x 1).trans_eq (by simp [cycleTourLength_def])

/-- For two points `x : Fin 2 → X`, the shortest closed tour length is `2 * dist (x 0) (x 1)`. -/
theorem euclideanTourLength_two (x : Fin 2 → X) :
    euclideanTourLength x = 2 * dist (x 0) (x 1) := by
  have hcycle : ∀ σ : Equiv.Perm (Fin 2), cycleTourLength x σ = 2 * dist (x 0) (x 1) := by
    intro σ
    rw [cycleTourLength_def, Fin.sum_univ_two]
    change dist (x (σ 0)) (x (σ 1)) + dist (x (σ 1)) (x (σ 0)) = 2 * dist (x 0) (x 1)
    have hne : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
    generalize σ 0 = a at hne ⊢
    generalize σ 1 = b at hne ⊢
    fin_cases a <;> fin_cases b
    · exact absurd rfl hne
    · change dist (x 0) (x 1) + dist (x 1) (x 0) = _; rw [dist_comm (x 1) (x 0)]; ring
    · change dist (x 1) (x 0) + dist (x 0) (x 1) = _; rw [dist_comm (x 1) (x 0)]; ring
    · exact absurd rfl hne
  refine le_antisymm ?_ ?_
  · exact (euclideanTourLength_le_cycleTourLength x 1).trans_eq (hcycle 1)
  · exact le_euclideanTourLength_iff.mpr fun σ ↦ (hcycle σ).ge

/-- For three points `x : Fin 3 → X`, the shortest closed tour length is the perimeter
`dist (x 0) (x 1) + dist (x 1) (x 2) + dist (x 2) (x 0)`. -/
theorem euclideanTourLength_three (x : Fin 3 → X) :
    euclideanTourLength x = dist (x 0) (x 1) + dist (x 1) (x 2) + dist (x 2) (x 0) := by
  have hcycle : ∀ σ : Equiv.Perm (Fin 3),
      cycleTourLength x σ = dist (x 0) (x 1) + dist (x 1) (x 2) + dist (x 2) (x 0) := by
    intro σ
    rw [cycleTourLength_def, Fin.sum_univ_three]
    change dist (x (σ 0)) (x (σ 1)) + dist (x (σ 1)) (x (σ 2)) + dist (x (σ 2)) (x (σ 0)) =
      dist (x 0) (x 1) + dist (x 1) (x 2) + dist (x 2) (x 0)
    have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
    have h02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
    have h12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
    generalize σ 0 = a at h01 h02 ⊢
    generalize σ 1 = b at h01 h12 ⊢
    generalize σ 2 = c at h02 h12 ⊢
    have hc01 := dist_comm (x 0) (x 1)
    have hc12 := dist_comm (x 1) (x 2)
    have hc20 := dist_comm (x 2) (x 0)
    have h2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      first
      | exact absurd rfl h01
      | exact absurd rfl h02
      | exact absurd rfl h12
      | (dsimp only [Fin.zero_eta, Fin.mk_one]; rw [h2]; done)
      | (dsimp only [Fin.zero_eta, Fin.mk_one]; rw [h2]; linarith)
  refine le_antisymm ?_ ?_
  · exact (euclideanTourLength_le_cycleTourLength x 1).trans_eq (hcycle 1)
  · exact le_euclideanTourLength_iff.mpr fun σ ↦ (hcycle σ).ge

private lemma cyclicNext_castSucc {m : ℕ} (i : Fin m) :
    cyclicNext (i.castSucc : Fin (m + 1)) = i.succ := by
  ext
  simp only [cyclicNext, Fin.val_castSucc, Fin.val_succ]
  exact Nat.mod_eq_of_lt (by omega)

private lemma cyclicNext_last (m : ℕ) :
    cyclicNext (Fin.last m) = (0 : Fin (m + 1)) := by
  ext
  simp [cyclicNext]

/-- **Deletion monotonicity**: deleting any point `k` from a finite configuration cannot increase
the shortest closed tour length. -/
theorem euclideanTourLength_comp_succAbove_le {n : ℕ} (x : Fin (n + 1) → X) (k : Fin (n + 1)) :
    euclideanTourLength (x ∘ k.succAbove) ≤ euclideanTourLength x := by
  cases n with
  | zero =>
    rw [euclideanTourLength_zero]
    exact euclideanTourLength_nonneg x
  | succ m =>
    obtain ⟨σ₀, hσ₀⟩ := exists_perm_euclideanTourLength_eq x
    let pos : Fin (m + 2) := σ₀⁻¹ k
    let s : ℕ := (pos.val + 1) % (m + 2)
    let σ : Equiv.Perm (Fin (m + 2)) := σ₀ * cyclicShift s
    have hσ_len : cycleTourLength x σ = euclideanTourLength x := by
      rw [← hσ₀]; exact cycleTourLength_mul_cyclicShift x σ₀ s
    have hσ_last : σ (Fin.last (m + 1)) = k := by
      have hidx : cyclicShift s (Fin.last (m + 1)) = pos := by
        ext
        simp only [cyclicShift, Equiv.coe_fn_mk, Fin.val_last, s]
        calc
          (m + 1 + (pos.val + 1) % (m + 2)) % (m + 2)
              = (m + 1 + (pos.val + 1)) % (m + 2) := by
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          _ = (pos.val + (m + 2)) % (m + 2) := by congr 1; omega
          _ = pos.val := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt pos.isLt]
      change σ₀ (cyclicShift s (Fin.last (m + 1))) = k
      rw [hidx]; exact σ₀.apply_symm_apply k
    have hne_k : ∀ i : Fin (m + 1), σ i.castSucc ≠ k := fun i h ↦ by
      have := σ.injective (h.trans hσ_last.symm)
      exact Fin.castSucc_ne_last i this
    have hpre : ∀ i : Fin (m + 1), ∃ j : Fin (m + 1), k.succAbove j = σ i.castSucc := fun i ↦
      Fin.exists_succAbove_eq (hne_k i)
    classical
    let τf : Fin (m + 1) → Fin (m + 1) := fun i ↦ Classical.choose (hpre i)
    have hτf_spec : ∀ i : Fin (m + 1), k.succAbove (τf i) = σ i.castSucc := fun i ↦
      Classical.choose_spec (hpre i)
    have hτf_inj : Function.Injective τf := fun i₁ i₂ h ↦ by
      have h1 : σ i₁.castSucc = σ i₂.castSucc := by rw [← hτf_spec i₁, ← hτf_spec i₂, h]
      exact Fin.castSucc_injective (m + 1) (σ.injective h1)
    let τ : Equiv.Perm (Fin (m + 1)) :=
      Equiv.ofBijective τf (Finite.injective_iff_bijective.mp hτf_inj)
    have hτ_spec : ∀ i : Fin (m + 1), k.succAbove (τ i) = σ i.castSucc := hτf_spec
    calc
      euclideanTourLength (x ∘ k.succAbove) ≤ cycleTourLength (x ∘ k.succAbove) τ :=
        euclideanTourLength_le_cycleTourLength _ τ
      _ ≤ cycleTourLength x σ := by
        rw [cycleTourLength_eq_sum_cyclicNext, cycleTourLength_eq_sum_cyclicNext,
          Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
        have hhead : ∑ i : Fin m, dist ((x ∘ k.succAbove) (τ i.castSucc))
              ((x ∘ k.succAbove) (τ (cyclicNext i.castSucc))) =
            ∑ i : Fin m, dist (x (σ i.castSucc.castSucc))
              (x (σ (cyclicNext i.castSucc.castSucc))) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [cyclicNext_castSucc, cyclicNext_castSucc]
          have hsuc : i.castSucc.succ = i.succ.castSucc := rfl
          simp only [Function.comp_apply, hsuc, hτ_spec]
        have htail : dist ((x ∘ k.succAbove) (τ (Fin.last m)))
              ((x ∘ k.succAbove) (τ (cyclicNext (Fin.last m)))) ≤
            dist (x (σ (Fin.last m).castSucc)) (x (σ (cyclicNext (Fin.last m).castSucc))) +
            dist (x (σ (Fin.last (m + 1)))) (x (σ (cyclicNext (Fin.last (m + 1))))) := by
          rw [cyclicNext_last, cyclicNext_castSucc, cyclicNext_last]
          have hlast : (Fin.last m).succ = Fin.last (m + 1) := rfl
          have hzero : (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc := rfl
          simp only [Function.comp_apply, hlast, hzero, hτ_spec]
          exact dist_triangle _ _ _
        linarith [hhead, htail]
      _ = euclideanTourLength x := hσ_len

/-- **Insertion upper bound**: inserting point `k` into an optimal tour of the remaining `n`
points adds at most `2 * dist (x k) (x (k.succAbove j))` for every `j : Fin n`. -/
theorem euclideanTourLength_le_comp_succAbove_add_two_mul_dist {n : ℕ} (x : Fin (n + 1) → X)
    (k : Fin (n + 1)) (j : Fin n) :
    euclideanTourLength x ≤
      euclideanTourLength (x ∘ k.succAbove) + 2 * dist (x k) (x (k.succAbove j)) := by
  cases n with
  | zero => exact j.elim0
  | succ m =>
    obtain ⟨τ₀, hτ₀⟩ := exists_perm_euclideanTourLength_eq (x ∘ k.succAbove)
    let pos : Fin (m + 1) := τ₀⁻¹ j
    let τ : Equiv.Perm (Fin (m + 1)) := τ₀ * cyclicShift pos.val
    have hτ_len : cycleTourLength (x ∘ k.succAbove) τ = euclideanTourLength (x ∘ k.succAbove) := by
      rw [← hτ₀]; exact cycleTourLength_mul_cyclicShift (x ∘ k.succAbove) τ₀ pos.val
    have hτ_zero : τ 0 = j := by
      have hidx : cyclicShift pos.val (0 : Fin (m + 1)) = pos := by
        ext
        simp only [cyclicShift, Equiv.coe_fn_mk, Fin.val_zero, zero_add]
        exact Nat.mod_eq_of_lt pos.isLt
      change τ₀ (cyclicShift pos.val 0) = j
      rw [hidx]; exact τ₀.apply_symm_apply j
    let σf : Fin (m + 2) → Fin (m + 2) :=
      Fin.lastCases k (fun i ↦ k.succAbove (τ i))
    have hσf_inj : Function.Injective σf := by
      intro a b hab
      cases a using Fin.lastCases with
      | last =>
        cases b using Fin.lastCases with
        | last => rfl
        | cast b' =>
          simp only [σf, Fin.lastCases_last, Fin.lastCases_castSucc] at hab
          exact absurd hab.symm (Fin.succAbove_ne k (τ b'))
      | cast a' =>
        cases b using Fin.lastCases with
        | last =>
          simp only [σf, Fin.lastCases_last, Fin.lastCases_castSucc] at hab
          exact absurd hab (Fin.succAbove_ne k (τ a'))
        | cast b' =>
          simp only [σf, Fin.lastCases_castSucc] at hab
          exact congrArg Fin.castSucc (τ.injective (Fin.succAbove_right_injective hab))
    let σ : Equiv.Perm (Fin (m + 2)) :=
      Equiv.ofBijective σf (Finite.injective_iff_bijective.mp hσf_inj)
    have hσ_last : σ (Fin.last (m + 1)) = k := by
      change σf (Fin.last (m + 1)) = k; simp [σf]
    have hσ_cast : ∀ i : Fin (m + 1), σ i.castSucc = k.succAbove (τ i) := fun i ↦ by
      change σf i.castSucc = k.succAbove (τ i); simp [σf]
    calc
      euclideanTourLength x ≤ cycleTourLength x σ := euclideanTourLength_le_cycleTourLength x σ
      _ ≤ cycleTourLength (x ∘ k.succAbove) τ + 2 * dist (x k) (x (k.succAbove j)) := by
        rw [cycleTourLength_eq_sum_cyclicNext, cycleTourLength_eq_sum_cyclicNext,
          Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
        have hhead : ∑ i : Fin m, dist (x (σ i.castSucc.castSucc))
              (x (σ (cyclicNext i.castSucc.castSucc))) =
            ∑ i : Fin m, dist ((x ∘ k.succAbove) (τ i.castSucc))
              ((x ∘ k.succAbove) (τ (cyclicNext i.castSucc))) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [cyclicNext_castSucc, cyclicNext_castSucc]
          have hsuc : i.castSucc.succ = i.succ.castSucc := rfl
          simp only [Function.comp_apply, hsuc, hσ_cast]
        have htail : dist (x (σ (Fin.last m).castSucc)) (x (σ (cyclicNext (Fin.last m).castSucc))) +
            dist (x (σ (Fin.last (m + 1)))) (x (σ (cyclicNext (Fin.last (m + 1))))) ≤
            dist ((x ∘ k.succAbove) (τ (Fin.last m)))
              ((x ∘ k.succAbove) (τ (cyclicNext (Fin.last m)))) +
            2 * dist (x k) (x (k.succAbove j)) := by
          rw [cyclicNext_last, cyclicNext_castSucc, cyclicNext_last]
          have hlast : (Fin.last m).succ = Fin.last (m + 1) := rfl
          have hzero : (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc := rfl
          simp only [Function.comp_apply, hlast, hzero, hσ_cast, hσ_last, hτ_zero]
          have htri := dist_triangle (x (k.succAbove (τ (Fin.last m)))) (x (k.succAbove j)) (x k)
          rw [dist_comm (x (k.succAbove j)) (x k)] at htri
          linarith
        linarith [hhead, htail]
      _ = euclideanTourLength (x ∘ k.succAbove) + 2 * dist (x k) (x (k.succAbove j)) := by
        rw [hτ_len]

/-- **Nearest-neighbor insertion bound**: for `1 ≤ n` and any point `k : Fin (n + 1)`,
`euclideanTourLength x` exceeds the reduced tour length by at most twice the distance from `x k`
to its nearest neighbor among the remaining points. -/
theorem euclideanTourLength_le_comp_succAbove_add_two_mul_inf' {n : ℕ} (hn : 1 ≤ n)
    (x : Fin (n + 1) → X) (k : Fin (n + 1)) :
    euclideanTourLength x ≤ euclideanTourLength (x ∘ k.succAbove) +
      2 * Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
        (fun j : Fin n ↦ dist (x k) (x (k.succAbove j))) := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
  obtain ⟨j, _, hj⟩ :=
    Finset.exists_mem_eq_inf' hne (fun j : Fin n ↦ dist (x k) (x (k.succAbove j)))
  rw [hj]
  exact euclideanTourLength_le_comp_succAbove_add_two_mul_dist x k j

/-- **Subset nearest-neighbor insertion bound**: for any nonempty set `I` of indices not containing
`k`, `euclideanTourLength x - euclideanTourLength (x ∘ k.succAbove)` is at most
`2 * min_{j ∈ I} dist (x k) (x j)`. -/
theorem euclideanTourLength_sub_comp_succAbove_le_two_mul_inf' {n : ℕ} (x : Fin (n + 1) → X)
    (k : Fin (n + 1)) {I : Finset (Fin (n + 1))} (hI : I.Nonempty) (hkI : k ∉ I) :
    euclideanTourLength x - euclideanTourLength (x ∘ k.succAbove) ≤
      2 * I.inf' hI (fun j ↦ dist (x k) (x j)) := by
  obtain ⟨j, hjI, hj⟩ := Finset.exists_mem_eq_inf' hI (fun j ↦ dist (x k) (x j))
  have hjk : j ≠ k := fun h ↦ hkI (h ▸ hjI)
  obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hjk
  rw [hj, sub_le_iff_le_add']
  exact euclideanTourLength_le_comp_succAbove_add_two_mul_dist x k j'

/-- Changing one coordinate `k` of a configuration `x` changes `cycleTourLength x σ` by at most
`2 * dist (x k) (x' k)`. -/
private lemma abs_cycleTourLength_sub_le_two_mul_dist {n : ℕ} {x x' : Fin n → X} (k : Fin n)
    (hagree : ∀ j, j ≠ k → x j = x' j) (σ : Equiv.Perm (Fin n)) :
    |cycleTourLength x σ - cycleTourLength x' σ| ≤ 2 * dist (x k) (x' k) := by
  rw [cycleTourLength_eq_sum_cyclicNext, cycleTourLength_eq_sum_cyclicNext,
    ← Finset.sum_sub_distrib]
  let idx : Fin n := σ⁻¹ k
  let prev : Fin n := (cyclicShift (n - 1)) idx
  have hσ_idx : σ idx = k := σ.apply_symm_apply k
  have hnext_prev : cyclicNext prev = idx := by
    ext
    have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt
    simp only [cyclicNext, prev, cyclicShift, Equiv.coe_fn_mk]
    calc
      ((idx.val + (n - 1)) % n + 1) % n = (idx.val + (n - 1) + 1) % n := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      _ = (idx.val + n) % n := by congr 1; omega
      _ = idx.val := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt idx.isLt]
  have hterm_bound : ∀ i : Fin n,
      |dist (x (σ i)) (x (σ (cyclicNext i))) - dist (x' (σ i)) (x' (σ (cyclicNext i)))| ≤
        dist (x (σ i)) (x' (σ i)) + dist (x (σ (cyclicNext i))) (x' (σ (cyclicNext i))) := by
    intro i
    rw [abs_le]
    have h1 := dist_triangle4 (x (σ i)) (x' (σ i)) (x' (σ (cyclicNext i))) (x (σ (cyclicNext i)))
    have h2 := dist_triangle4 (x' (σ i)) (x (σ i)) (x (σ (cyclicNext i))) (x' (σ (cyclicNext i)))
    rw [dist_comm (x' (σ (cyclicNext i))) (x (σ (cyclicNext i)))] at h1
    rw [dist_comm (x' (σ i)) (x (σ i))] at h2
    exact ⟨by linarith, by linarith⟩
  have hpt : ∀ i : Fin n,
      dist (x (σ i)) (x' (σ i)) ≤ if i = idx then dist (x k) (x' k) else 0 := by
    intro i
    split_ifs with hi
    · rw [hi, hσ_idx]
    · have hne : σ i ≠ k := fun h ↦ hi (σ.injective (h.trans hσ_idx.symm))
      rw [hagree _ hne, dist_self]
  have hpt_next : ∀ i : Fin n,
      dist (x (σ (cyclicNext i))) (x' (σ (cyclicNext i))) ≤
        if i = prev then dist (x k) (x' k) else 0 := by
    intro i
    split_ifs with hi
    · rw [hi, hnext_prev, hσ_idx]
    · have hne : σ (cyclicNext i) ≠ k := fun h ↦ hi (by
        have hci : cyclicNext i = idx := σ.injective (h.trans hσ_idx.symm)
        have hcy : cyclicNext i = cyclicNext prev := hci.trans hnext_prev.symm
        exact (cyclicShift 1).injective hcy)
      rw [hagree _ hne, dist_self]
  calc
    |∑ i : Fin n, (dist (x (σ i)) (x (σ (cyclicNext i))) -
          dist (x' (σ i)) (x' (σ (cyclicNext i))))|
        ≤ ∑ i : Fin n, |dist (x (σ i)) (x (σ (cyclicNext i))) -
            dist (x' (σ i)) (x' (σ (cyclicNext i)))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, ((if i = idx then dist (x k) (x' k) else 0) +
          (if i = prev then dist (x k) (x' k) else 0)) :=
        Finset.sum_le_sum fun i _ ↦ (hterm_bound i).trans (add_le_add (hpt i) (hpt_next i))
    _ = 2 * dist (x k) (x' k) := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
        ring

/-- **Single-coordinate replacement bound**: if `x` and `x'` agree at all coordinates `j ≠ k`, then
`|euclideanTourLength x - euclideanTourLength x'| ≤ 2 * dist (x k) (x' k)`. -/
theorem abs_euclideanTourLength_sub_le_two_mul_dist {n : ℕ} {x x' : Fin n → X} (k : Fin n)
    (hagree : ∀ j, j ≠ k → x j = x' j) :
    |euclideanTourLength x - euclideanTourLength x'| ≤ 2 * dist (x k) (x' k) := by
  rw [abs_sub_le_iff]
  constructor
  · obtain ⟨σ, hσ⟩ := exists_perm_euclideanTourLength_eq x'
    have hdiff := (abs_sub_le_iff.mp (abs_cycleTourLength_sub_le_two_mul_dist k hagree σ)).1
    linarith [euclideanTourLength_le_cycleTourLength x σ]
  · obtain ⟨σ, hσ⟩ := exists_perm_euclideanTourLength_eq x
    have hdiff := (abs_sub_le_iff.mp (abs_cycleTourLength_sub_le_two_mul_dist k hagree σ)).2
    linarith [euclideanTourLength_le_cycleTourLength x' σ]

/-- **Global $\ell^1$ Lipschitz bound**: changing all `n` points shifts `euclideanTourLength` by
at most `2 * ∑ i, dist (x i) (x' i)`. -/
theorem abs_euclideanTourLength_sub_le_two_mul_sum_dist {n : ℕ} (x x' : Fin n → X) :
    |euclideanTourLength x - euclideanTourLength x'| ≤ 2 * ∑ i : Fin n, dist (x i) (x' i) := by
  have hstep : ∀ σ : Equiv.Perm (Fin n),
      |cycleTourLength x σ - cycleTourLength x' σ| ≤ 2 * ∑ i : Fin n, dist (x i) (x' i) := by
    intro σ
    rw [cycleTourLength_eq_sum_cyclicNext, cycleTourLength_eq_sum_cyclicNext,
      ← Finset.sum_sub_distrib]
    have hterm : ∀ i : Fin n,
        |dist (x (σ i)) (x (σ (cyclicNext i))) - dist (x' (σ i)) (x' (σ (cyclicNext i)))| ≤
          dist (x (σ i)) (x' (σ i)) + dist (x (σ (cyclicNext i))) (x' (σ (cyclicNext i))) := by
      intro i
      rw [abs_le]
      have h1 := dist_triangle4 (x (σ i)) (x' (σ i)) (x' (σ (cyclicNext i))) (x (σ (cyclicNext i)))
      have h2 := dist_triangle4 (x' (σ i)) (x (σ i)) (x (σ (cyclicNext i))) (x' (σ (cyclicNext i)))
      rw [dist_comm (x' (σ (cyclicNext i))) (x (σ (cyclicNext i)))] at h1
      rw [dist_comm (x' (σ i)) (x (σ i))] at h2
      exact ⟨by linarith, by linarith⟩
    calc
      |∑ i : Fin n, (dist (x (σ i)) (x (σ (cyclicNext i))) -
            dist (x' (σ i)) (x' (σ (cyclicNext i))))|
          ≤ ∑ i : Fin n, |dist (x (σ i)) (x (σ (cyclicNext i))) -
              dist (x' (σ i)) (x' (σ (cyclicNext i)))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, (dist (x (σ i)) (x' (σ i)) +
            dist (x (σ (cyclicNext i))) (x' (σ (cyclicNext i)))) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (∑ i : Fin n, dist (x (σ i)) (x' (σ i))) +
            ∑ i : Fin n, dist (x (σ (cyclicNext i))) (x' (σ (cyclicNext i))) :=
          Finset.sum_add_distrib
      _ = (∑ i : Fin n, dist (x i) (x' i)) + ∑ i : Fin n, dist (x i) (x' i) := by
          congr 1
          · exact Fintype.sum_equiv σ _ _ fun _ ↦ rfl
          · exact Fintype.sum_equiv (σ * cyclicShift 1) _ _ fun _ ↦ rfl
      _ = 2 * ∑ i : Fin n, dist (x i) (x' i) := by ring
  rw [abs_sub_le_iff]
  constructor
  · obtain ⟨σ, hσ⟩ := exists_perm_euclideanTourLength_eq x'
    linarith [(abs_sub_le_iff.mp (hstep σ)).1, euclideanTourLength_le_cycleTourLength x σ]
  · obtain ⟨σ, hσ⟩ := exists_perm_euclideanTourLength_eq x
    linarith [(abs_sub_le_iff.mp (hstep σ)).2, euclideanTourLength_le_cycleTourLength x' σ]

/-- `ProbabilityTheory.euclideanTourLength` is `(2 * n)`-Lipschitz on `Fin n → X` with respect to
the supremum metric. -/
theorem lipschitzWith_euclideanTourLength (n : ℕ) :
    LipschitzWith (2 * n : ℝ≥0) (euclideanTourLength (X := X) (n := n)) := by
  refine LipschitzWith.of_dist_le_mul fun x x' ↦ ?_
  rw [Real.dist_eq]
  calc
    |euclideanTourLength x - euclideanTourLength x'|
        ≤ 2 * ∑ i : Fin n, dist (x i) (x' i) :=
          abs_euclideanTourLength_sub_le_two_mul_sum_dist x x'
    _ ≤ 2 * ∑ _i : Fin n, dist x x' :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ dist_le_pi_dist x x' i) two_pos.le
    _ = ((2 * n : ℝ≥0) : ℝ) * dist x x' := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast]
        ring

/-- `ProbabilityTheory.euclideanTourLength` is continuous on `Fin n → X`. -/
theorem continuous_euclideanTourLength (n : ℕ) :
    Continuous (euclideanTourLength (X := X) (n := n)) :=
  (lipschitzWith_euclideanTourLength n).continuous

/-- `ProbabilityTheory.euclideanTourLength` is Borel measurable on `Fin n → X` whenever `X` is a
second-countable Borel pseudometric space. -/
theorem measurable_euclideanTourLength [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (n : ℕ) :
    Measurable (euclideanTourLength (X := X) (n := n)) :=
  (continuous_euclideanTourLength n).measurable

/-- Any `n`-point configuration in `[0, 1]^d` has shortest closed tour length at most `n * √d`. -/
theorem euclideanTourLength_le_of_mem_unitCube {d n : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i, x i ∈ EuclideanSpace.unitCube d) :
    euclideanTourLength x ≤ (n : ℝ) * Real.sqrt d := by
  calc
    euclideanTourLength x ≤ cycleTourLength x 1 := euclideanTourLength_le_cycleTourLength x 1
    _ ≤ ∑ _i : Fin n, Real.sqrt d :=
        Finset.sum_le_sum fun i _ ↦ EuclideanSpace.dist_le_sqrt_of_mem_unitCube (hx _) (hx _)
    _ = (n : ℝ) * Real.sqrt d := by simp

end CycleAndTour

/-! ### 3. Explicit `[Nontrivial]` planar witness: corners of the unit square -/

section Witness

/-- The four corners `(0, 0), (1, 0), (1, 1), (0, 1)` of `[0, 1]^2` in cyclic order. -/
noncomputable def unitSquareCorners : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | ⟨0, _⟩ => (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 0]
  | ⟨1, _⟩ => (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0]
  | ⟨2, _⟩ => (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 1]
  | ⟨3, _⟩ => (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 1]

/-- Every corner of `ProbabilityTheory.unitSquareCorners` lies in `EuclideanSpace.unitCube 2`. -/
theorem unitSquareCorners_mem_unitCube (i : Fin 4) :
    unitSquareCorners i ∈ EuclideanSpace.unitCube 2 := by
  fin_cases i <;> intro j <;> fin_cases j <;> simp [unitSquareCorners]

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: the four unit-square corners have shortest
closed Euclidean tour length exactly `4`. -/
theorem euclideanTourLength_unitSquareCorners :
    euclideanTourLength unitSquareCorners = 4 := by
  have hdist_ge : ∀ i j : Fin 4, i ≠ j →
      (1 : ℝ) ≤ dist (unitSquareCorners i) (unitSquareCorners j) := by
    intro i j hij
    rw [EuclideanSpace.dist_eq]
    have hsq : (1 : ℝ) ≤ ∑ c : Fin 2, dist (unitSquareCorners i c) (unitSquareCorners j c) ^ 2 := by
      fin_cases i <;> fin_cases j <;>
        first
        | exact absurd rfl hij
        | simp [unitSquareCorners, Fin.sum_univ_two]
    simpa [Real.sqrt_one] using Real.sqrt_le_sqrt hsq
  have hupper : cycleTourLength unitSquareCorners 1 = 4 := by
    rw [cycleTourLength_def, Fin.sum_univ_four]
    have h01 : dist (unitSquareCorners 0) (unitSquareCorners 1) = 1 := by
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]; simp [unitSquareCorners]
    have h12 : dist (unitSquareCorners 1) (unitSquareCorners 2) = 1 := by
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]; simp [unitSquareCorners]
    have h23 : dist (unitSquareCorners 2) (unitSquareCorners 3) = 1 := by
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]; simp [unitSquareCorners]
    have h30 : dist (unitSquareCorners 3) (unitSquareCorners 0) = 1 := by
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]; simp [unitSquareCorners]
    simp only [Equiv.Perm.one_apply, Fin.val_zero, Fin.val_one, Fin.val_two]
    change dist (unitSquareCorners 0) (unitSquareCorners 1) +
      dist (unitSquareCorners 1) (unitSquareCorners 2) +
      dist (unitSquareCorners 2) (unitSquareCorners 3) +
      dist (unitSquareCorners 3) (unitSquareCorners 0) = 4
    linarith
  refine le_antisymm ((euclideanTourLength_le_cycleTourLength _ 1).trans_eq hupper) ?_
  refine le_euclideanTourLength_iff.mpr fun σ ↦ ?_
  rw [cycleTourLength_eq_sum_cyclicNext]
  calc
    (4 : ℝ) = ∑ _i : Fin 4, (1 : ℝ) := by simp
    _ ≤ ∑ i : Fin 4, dist (unitSquareCorners (σ i)) (unitSquareCorners (σ (cyclicNext i))) :=
        Finset.sum_le_sum fun i _ ↦ hdist_ge _ _ (σ.injective.ne (by fin_cases i <;> decide))

end Witness

end ProbabilityTheory
