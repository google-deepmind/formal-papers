module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import TauCeti.Analysis.Calculus.CoordinateDeriv

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace

/-!
# Periodic Cartesian Lattice Nodes, Slice Operators, and Quadrature Error Bounds

This module develops Cartesian lattice geometry, $1$-dimensional periodic oscillation bounds,
coordinate-slice averaging and zero-mean fluctuation operators (`Quadrature.coordAvg`,
`Quadrature.coordFluct`, `Quadrature.coordAvgSet`, `Quadrature.coordFluctSet`) on
`EuclideanSpace ℝ (Fin d)`, Raviart's subset-product telescoping identity, the periodic
quadrature error bound $|F(x) - \int_{[0, 1]^d} F| \le (2^d - 1) \int_{[0, 1]^d} \|D^m F\|$ for
$d \le m$, and the non-periodic unit-cube $\ell^1$-stability estimate
$|F(x) - 0| \le \sum_{S} \int_{[0, 1]^d} \|D^{|S|} F\|$.

## Main declarations

- `Quadrature.latticePoint`, `Quadrature.unitCube`: scaled integer lattice nodes
  $k \mapsto (k_i \varepsilon)$ in `EuclideanSpace ℝ (Fin d)` and the closed unit cube $[0, 1]^d$.
- `Quadrature.abs_sub_integral_zero_one_le_of_mem_Icc`,
  `Quadrature.abs_sub_integral_zero_one_le_of_periodic`: 1D oscillation bounds on $[0, 1]$ and
  for $1$-periodic $C^k$ functions ($1 \le k$).
- `Quadrature.coordAvg`, `Quadrature.coordFluct`, `Quadrature.coordAvgSet`,
  `Quadrature.coordFluctSet`: coordinate-slice averaging and fluctuation operators with algebraic,
  smoothness, commutation, periodicity, and coordinate-derivative APIs.
- `Quadrature.coordAvgSet_univ`, `Quadrature.eval_sub_integral_unitCube_eq_sum`,
  `Quadrature.abs_eval_sub_integral_unitCube_le_of_periodic`,
  `Quadrature.abs_eval_le_sum_integral_unitCube`,
  `Quadrature.abs_eval_zero_le_sum_integral_unitCube`: Raviart's telescoping identity,
  $(2^d - 1)$-constant periodic quadrature bound, and unit-cube pointwise $\ell^1$ trace bound.

## References

* Rafael Bailo, Julie Binard, Pierre Degond, Pascal Noble, *A Particle method for stationary
  transport equations*, arXiv:2511.08774 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace Quadrature

open MeasureTheory Set Filter TopologicalSpace
open scoped ContDiff Topology

/-! ### Lattice nodes and unit cube -/

/-- The scaled integer lattice node `(k₀ ε, …, k_{d-1} ε)` in `EuclideanSpace ℝ (Fin d)`. -/
def latticePoint (d : ℕ) (ε : ℝ) (k : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ (k i : ℝ) * ε

theorem latticePoint_def (d : ℕ) (ε : ℝ) (k : Fin d → ℤ) :
    latticePoint d ε k = WithLp.toLp 2 fun i ↦ (k i : ℝ) * ε := by rfl

@[simp, grind =] theorem latticePoint_apply {d : ℕ} (ε : ℝ) (k : Fin d → ℤ) (i : Fin d) :
    latticePoint d ε k i = (k i : ℝ) * ε := by simp [latticePoint_def]

@[simp] theorem latticePoint_zero (d : ℕ) (ε : ℝ) : latticePoint d ε 0 = 0 := by ext i; simp

@[simp] theorem latticePoint_add {d : ℕ} (ε : ℝ) (j k : Fin d → ℤ) :
    latticePoint d ε (j + k) = latticePoint d ε j + latticePoint d ε k := by
  ext i; simp [add_mul]

@[simp] theorem latticePoint_sub {d : ℕ} (ε : ℝ) (j k : Fin d → ℤ) :
    latticePoint d ε (j - k) = latticePoint d ε j - latticePoint d ε k := by
  ext i; simp [sub_mul]

@[simp] theorem smul_latticePoint_one {d : ℕ} (ε : ℝ) (k : Fin d → ℤ) :
    ε • latticePoint d 1 k = latticePoint d ε k := by ext i; simp [mul_comm]

@[simp] theorem latticePoint_one_single {d : ℕ} (i : Fin d) :
    latticePoint d 1 (Pi.single i 1) = EuclideanSpace.single i 1 := by
  ext j; by_cases hj : j = i <;> simp [hj]

/-- The closed unit cube `[0, 1]ᵈ` in `EuclideanSpace ℝ (Fin d)`. -/
def unitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  WithLp.ofLp ⁻¹' Set.pi Set.univ (fun _ ↦ Set.Icc (0 : ℝ) 1)

theorem unitCube_def (d : ℕ) :
    unitCube d = WithLp.ofLp ⁻¹' Set.pi Set.univ (fun _ ↦ Set.Icc (0 : ℝ) 1) := by rfl

@[simp, grind =] theorem mem_unitCube_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitCube d ↔ ∀ i, x i ∈ Set.Icc (0 : ℝ) 1 := by
  rw [unitCube_def, Set.mem_preimage, Set.mem_univ_pi]

theorem isCompact_unitCube (d : ℕ) : IsCompact (unitCube d) := by
  rw [unitCube_def]
  exact (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.isCompact_preimage.2
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)

theorem measurableSet_unitCube (d : ℕ) : MeasurableSet (unitCube d) :=
  (isCompact_unitCube d).measurableSet

@[simp] theorem volume_unitCube (d : ℕ) : volume (unitCube d) = 1 := by
  rw [unitCube_def, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet,
    volume_pi_pi, Finset.prod_eq_one (fun _ _ ↦ by simp)]

@[simp] theorem volume_real_unitCube (d : ℕ) : volume.real (unitCube d) = 1 := by
  simp [Measure.real]

/-! ### 1D periodic and unit-interval oscillation bounds -/

private theorem exists_eq_zero_of_integral_zero_one_eq_zero {H : ℝ → ℝ} (hH : Continuous H)
    (hint : ∫ t in (0 : ℝ)..1, H t = 0) : ∃ x₀ ∈ Set.Icc (0 : ℝ) 1, H x₀ = 0 := by
  by_contra hne; push Not at hne
  have hpos_case : ∀ {G : ℝ → ℝ}, Continuous G → (∫ t in (0 : ℝ)..1, G t = 0) →
      (∀ x ∈ Set.Icc (0 : ℝ) 1, G x ≠ 0) → 0 < G 0 → False := fun {G} hG hGi hGne hG0 ↦ by
    have hpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < G x := fun x hx ↦ by_contra fun hx0 ↦
      let ⟨c, hc, hce⟩ := intermediate_value_Icc' hx.1 hG.continuousOn ⟨not_lt.1 hx0, hG0.le⟩
      hGne c ⟨hc.1, hc.2.trans hx.2⟩ hce
    linarith [intervalIntegral.integral_pos zero_lt_one hG.continuousOn
      (fun x hx ↦ (hpos x (Set.Ioc_subset_Icc_self hx)).le) ⟨0, ⟨le_rfl, zero_le_one⟩, hG0⟩]
  rcases lt_or_gt_of_ne (hne 0 ⟨le_rfl, zero_le_one⟩) with h0 | h0
  · exact hpos_case hH.neg (by simp [intervalIntegral.integral_neg, hint])
      (fun x hx h ↦ hne x hx (neg_eq_zero.1 h)) (neg_pos.2 h0)
  · exact hpos_case hH hint hne h0

private theorem abs_integral_deriv_sub_le_zero_one {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h)
    {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    |h a - h b| ≤ ∫ t in (0 : ℝ)..1, |deriv h t| := by
  have hd : Continuous (deriv h) := hh.continuous_deriv le_rfl
  rw [← intervalIntegral.integral_deriv_eq_sub
    (fun x _ ↦ hh.differentiable one_ne_zero x) (hd.intervalIntegrable _ _)]
  rcases le_total b a with hba | hab
  · exact (intervalIntegral.abs_integral_le_integral_abs hba).trans
      (intervalIntegral.integral_mono_interval hb.1 hba ha.2
        (ae_of_all _ fun _ ↦ abs_nonneg _) (hd.abs.intervalIntegrable _ _))
  · rw [intervalIntegral.integral_symm, abs_neg]
    exact (intervalIntegral.abs_integral_le_integral_abs hab).trans
      (intervalIntegral.integral_mono_interval ha.1 hab hb.2
        (ae_of_all _ fun _ ↦ abs_nonneg _) (hd.abs.intervalIntegrable _ _))

/-- Any `C¹` function on `ℝ` satisfies `|h a - ∫₀¹ h| ≤ ∫₀¹ |h'|` for `a ∈ [0, 1]`. -/
theorem abs_sub_integral_zero_one_le_of_mem_Icc {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h)
    {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    |h a - ∫ t in (0 : ℝ)..1, h t| ≤ ∫ t in (0 : ℝ)..1, |deriv h t| := by
  have hsub_eq : h a - ∫ t in (0 : ℝ)..1, h t = ∫ t in (0 : ℝ)..1, (h a - h t) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      (hh.continuous.intervalIntegrable _ _), intervalIntegral.integral_const, sub_zero, one_smul]
  rw [hsub_eq]
  refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
  calc ∫ t in (0 : ℝ)..1, |h a - h t|
      ≤ ∫ _t in (0 : ℝ)..1, (∫ s in (0 : ℝ)..1, |deriv h s|) :=
        intervalIntegral.integral_mono_on zero_le_one
          ((continuous_const.sub hh.continuous).abs.intervalIntegrable _ _) intervalIntegrable_const
          fun _ ht ↦ abs_integral_deriv_sub_le_zero_one hh ha ht
    _ = ∫ s in (0 : ℝ)..1, |deriv h s| := by simp

private theorem abs_le_integral_abs_deriv_of_periodic_zero {H : ℝ → ℝ}
    (hper : ∀ x, H (x + 1) = H x) (hH : ContDiff ℝ 1 H)
    (hint : ∫ t in (0 : ℝ)..1, H t = 0) (x : ℝ) :
    |H x| ≤ ∫ t in (0 : ℝ)..1, |deriv H t| := by
  obtain ⟨x₀, hx₀, hx₀0⟩ := exists_eq_zero_of_integral_zero_one_eq_zero hH.continuous hint
  have hfx : H (Int.fract x) = H x := by
    rw [Int.fract, ← mul_one (⌊x⌋ : ℝ)]; exact Function.Periodic.sub_int_mul_eq hper ⌊x⌋
  calc |H x| = |H (Int.fract x) - H x₀| := by rw [hfx, hx₀0, sub_zero]
    _ ≤ ∫ t in (0 : ℝ)..1, |deriv H t| :=
        abs_integral_deriv_sub_le_zero_one hH ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩ hx₀

private theorem abs_le_integral_abs_iteratedDeriv_of_periodic_zero :
    ∀ {k : ℕ}, 1 ≤ k → ∀ {H : ℝ → ℝ}, (∀ x, H (x + 1) = H x) → ContDiff ℝ k H →
      (∫ t in (0 : ℝ)..1, H t = 0) → ∀ x, |H x| ≤ ∫ t in (0 : ℝ)..1, |iteratedDeriv k H t|
  | 0, hk, _, _, _, _, _ => by omega
  | 1, _, H, hper, hH, hint, x => by
      simpa using abs_le_integral_abs_deriv_of_periodic_zero hper (by simpa using hH) hint x
  | k + 2, _, H, hper, hH, hint, x => by
      have hH1 : ContDiff ℝ 1 H := hH.of_le (by exact_mod_cast (by omega : 1 ≤ k + 2))
      have hGint : ∫ t in (0 : ℝ)..1, deriv H t = 0 := by
        rw [intervalIntegral.integral_deriv_eq_sub (fun t _ ↦ hH1.differentiable one_ne_zero t)
          ((hH1.continuous_deriv le_rfl).intervalIntegrable _ _)]
        simpa [sub_eq_zero] using hper 0
      have ih := abs_le_integral_abs_iteratedDeriv_of_periodic_zero (k := k + 1) (by omega)
        (Function.Periodic.deriv hper) (contDiff_succ_iff_deriv.1 hH).2.2 hGint
      refine (abs_le_integral_abs_deriv_of_periodic_zero hper hH1 hint x).trans ?_
      calc ∫ t in (0 : ℝ)..1, |deriv H t|
          ≤ ∫ _t in (0 : ℝ)..1, (∫ s in (0 : ℝ)..1, |iteratedDeriv (k + 2) H s|) :=
            intervalIntegral.integral_mono_on zero_le_one
              ((hH1.continuous_deriv le_rfl).abs.intervalIntegrable _ _) intervalIntegrable_const
              fun t _ ↦ by simpa [iteratedDeriv_succ'] using ih t
        _ = ∫ s in (0 : ℝ)..1, |iteratedDeriv (k + 2) H s| := by simp

/-- **1D periodic oscillation bound.** Any `1`-periodic `Cᵏ` function `F : ℝ → ℝ` (`1 ≤ k`)
satisfies `|F x - ∫₀¹ F| ≤ ∫₀¹ |F⁽ᵏ⁾|` for every `x : ℝ`. -/
theorem abs_sub_integral_zero_one_le_of_periodic {k : ℕ} (hk : 1 ≤ k) {F : ℝ → ℝ}
    (hper : ∀ x, F (x + 1) = F x) (hF : ContDiff ℝ k F) (x : ℝ) :
    |F x - ∫ t in (0 : ℝ)..1, F t| ≤ ∫ t in (0 : ℝ)..1, |iteratedDeriv k F t| := by
  let c : ℝ := ∫ t in (0 : ℝ)..1, F t
  have hHint : ∫ t in (0 : ℝ)..1, (F t - c) = 0 := by
    simp [c, intervalIntegral.integral_sub (hF.continuous.intervalIntegrable _ _)
      intervalIntegrable_const]
  have hderiv : ∀ t, iteratedDeriv k (fun y ↦ F y - c) t = iteratedDeriv k F t := fun t ↦ by
    cases k with
    | zero => omega
    | succ k' =>
      have h1 : deriv (fun y ↦ F y - c) = deriv F := funext fun y ↦ by simp
      rw [iteratedDeriv_succ', h1, ← iteratedDeriv_succ']
  simpa [c, hderiv] using abs_le_integral_abs_iteratedDeriv_of_periodic_zero hk
    (fun y ↦ by simp [hper y]) (hF.sub contDiff_const) hHint x

/-! ### Coordinate-slice averaging and fluctuation operators -/

/-- The `i`-th coordinate-slice average `(Aᵢ F)(x) = ∫₀¹ F(x_0, …, t, …, x_{d-1}) dt`. -/
def coordAvg {d : ℕ} (i : Fin d) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ t in (0 : ℝ)..1, F (WithLp.toLp 2 (Function.update (WithLp.ofLp x) i t))

theorem coordAvg_def {d : ℕ} (i : Fin d) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : coordAvg i F x =
      ∫ t in (0 : ℝ)..1, F (WithLp.toLp 2 (Function.update (WithLp.ofLp x) i t)) := by rfl

/-- The `i`-th zero-mean coordinate fluctuation `(Zᵢ F)(x) = F(x) - (Aᵢ F)(x)`. -/
def coordFluct {d : ℕ} (i : Fin d) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := F x - coordAvg i F x

theorem coordFluct_def {d : ℕ} (i : Fin d) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : coordFluct i F x = F x - coordAvg i F x := by rfl

private def coordZeroProj {d : ℕ} (i : Fin d) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) -
    (EuclideanSpace.proj i).smulRight (EuclideanSpace.single i 1)

private theorem toLp_update_eq_coordZeroProj_add {d : ℕ} (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    WithLp.toLp 2 (Function.update (WithLp.ofLp x) i t) =
      coordZeroProj i x + t • EuclideanSpace.single i 1 := by
  ext j; by_cases hj : j = i <;> simp [coordZeroProj, hj]

private theorem coordZeroProj_single_self {d : ℕ} (i : Fin d) :
    coordZeroProj i (EuclideanSpace.single i 1) = 0 := by
  ext j; by_cases hj : j = i <;> simp [coordZeroProj, hj]

private theorem coordZeroProj_single_of_ne {d : ℕ} {i j : Fin d} (hij : j ≠ i) :
    coordZeroProj i (EuclideanSpace.single j 1) = EuclideanSpace.single j 1 := by
  ext l; simp [coordZeroProj, hij]

private noncomputable def unitIntervalMeasure : Measure (Set.Icc (0 : ℝ) 1) :=
  (volume : Measure ℝ).comap ((↑) : Set.Icc (0 : ℝ) 1 → ℝ)

private instance instIsFiniteMeasureUnitIntervalMeasure :
    IsFiniteMeasure unitIntervalMeasure := by
  constructor; rw [unitIntervalMeasure, comap_subtypeVal_apply measurableSet_Icc]
  simpa [Set.Icc] using (by norm_num : volume (Set.Icc (0 : ℝ) 1) < ⊤)

private theorem intervalIntegral_zero_one_eq_unitIntervalMeasure {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] {φ : ℝ → G}
    (hφ : AEStronglyMeasurable φ (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    ∫ t in (0 : ℝ)..1, φ t = ∫ y : Set.Icc (0 : ℝ) 1, φ y ∂unitIntervalMeasure := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  have hmp : Measure.map ((↑) : Set.Icc (0 : ℝ) 1 → ℝ) unitIntervalMeasure =
      volume.restrict (Set.Icc (0 : ℝ) 1) := map_comap_subtypeVal measurableSet_Icc volume
  rw [← hmp]
  exact integral_map (μ := unitIntervalMeasure) (f := φ)
    continuous_subtypeVal.measurable.aemeasurable (by rwa [hmp])

private theorem coordAvg_eq_unitIntervalMeasure {d : ℕ} (i : Fin d)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : Continuous F) (x : EuclideanSpace ℝ (Fin d)) :
    coordAvg i F x = ∫ y : Set.Icc (0 : ℝ) 1,
      (1 : ℝ) • F (coordZeroProj i x + (y : ℝ) • EuclideanSpace.single i 1)
        ∂unitIntervalMeasure := by
  rw [coordAvg_def]; simp_rw [toLp_update_eq_coordZeroProj_add, one_smul]
  exact intervalIntegral_zero_one_eq_unitIntervalMeasure
    (hF.comp (continuous_const.add (continuous_id.smul continuous_const))).aestronglyMeasurable

@[simp] theorem coordAvg_zero {d : ℕ} (i : Fin d) :
    coordAvg i (0 : EuclideanSpace ℝ (Fin d) → ℝ) = 0 := by ext x; simp [coordAvg_def]

@[simp] theorem coordFluct_zero {d : ℕ} (i : Fin d) :
    coordFluct i (0 : EuclideanSpace ℝ (Fin d) → ℝ) = 0 := by ext x; simp [coordFluct_def]

@[simp] theorem coordAvg_const {d : ℕ} (i : Fin d) (c : ℝ) :
    coordAvg i (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) = fun _ ↦ c := by ext x; simp [coordAvg_def]

@[simp] theorem coordFluct_const {d : ℕ} (i : Fin d) (c : ℝ) :
    coordFluct i (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) = 0 := by ext x; simp [coordFluct_def]

@[simp] theorem coordAvg_smul {d : ℕ} (i : Fin d) (c : ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ) :
    coordAvg i (c • F) = c • coordAvg i F := by ext x; simp [coordAvg_def]

@[simp] theorem coordFluct_smul {d : ℕ} (i : Fin d) (c : ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ) :
    coordFluct i (c • F) = c • coordFluct i F := by ext x; simp [coordFluct_def, mul_sub]

@[simp] theorem coordAvg_neg {d : ℕ} (i : Fin d) (F : EuclideanSpace ℝ (Fin d) → ℝ) :
    coordAvg i (-F) = -coordAvg i F := by ext x; simp [coordAvg_def]

@[simp] theorem coordFluct_neg {d : ℕ} (i : Fin d) (F : EuclideanSpace ℝ (Fin d) → ℝ) :
    coordFluct i (-F) = -coordFluct i F := by
  ext x; simp [coordFluct_def, sub_eq_add_neg, add_comm]

@[simp] theorem coordAvg_add_coordFluct {d : ℕ} (i : Fin d) (F : EuclideanSpace ℝ (Fin d) → ℝ) :
    coordAvg i F + coordFluct i F = F := by ext x; simp [coordFluct_def]

@[simp] theorem coordAvg_update_self {d : ℕ} (i : Fin d) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    coordAvg i F (WithLp.toLp 2 (Function.update (WithLp.ofLp x) i t)) = coordAvg i F x := by
  simp [coordAvg_def]

@[simp] theorem coordAvg_coordAvg_self {d : ℕ} (i : Fin d) (F : EuclideanSpace ℝ (Fin d) → ℝ) :
    coordAvg i (coordAvg i F) = coordAvg i F := by ext x; simp [coordAvg_def]

private theorem intervalIntegrable_coordSlice {d : ℕ} (i : Fin d) (x : EuclideanSpace ℝ (Fin d))
    {H : EuclideanSpace ℝ (Fin d) → ℝ} (hH : Continuous H) :
    IntervalIntegrable (fun t ↦ H (WithLp.toLp 2 (Function.update (WithLp.ofLp x) i t)))
      volume 0 1 := by
  simp_rw [toLp_update_eq_coordZeroProj_add]
  exact (hH.comp (continuous_const.add (continuous_id.smul continuous_const))).intervalIntegrable
    _ _

theorem coordAvg_add {d : ℕ} (i : Fin d) {F G : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : Continuous F) (hG : Continuous G) :
    coordAvg i (F + G) = coordAvg i F + coordAvg i G := by
  ext x; exact intervalIntegral.integral_add
    (intervalIntegrable_coordSlice i x hF) (intervalIntegrable_coordSlice i x hG)

theorem coordFluct_add {d : ℕ} (i : Fin d) {F G : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : Continuous F) (hG : Continuous G) :
    coordFluct i (F + G) = coordFluct i F + coordFluct i G := by
  ext x; simp only [coordFluct_def, Pi.add_apply]
  rw [congrFun (coordAvg_add i hF hG) x, Pi.add_apply]; ring

theorem coordAvg_sub {d : ℕ} (i : Fin d) {F G : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : Continuous F) (hG : Continuous G) :
    coordAvg i (F - G) = coordAvg i F - coordAvg i G := by
  simpa [sub_eq_add_neg] using coordAvg_add i hF hG.neg

theorem coordFluct_sub {d : ℕ} (i : Fin d) {F G : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : Continuous F) (hG : Continuous G) :
    coordFluct i (F - G) = coordFluct i F - coordFluct i G := by
  simpa [sub_eq_add_neg] using coordFluct_add i hF hG.neg

theorem coordAvg_mono {d : ℕ} (i : Fin d) {F G : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : Continuous F) (hG : Continuous G) (hFG : ∀ x, F x ≤ G x)
    (x : EuclideanSpace ℝ (Fin d)) : coordAvg i F x ≤ coordAvg i G x :=
  intervalIntegral.integral_mono_on zero_le_one
    (intervalIntegrable_coordSlice i x hF) (intervalIntegrable_coordSlice i x hG) fun _ _ ↦ hFG _

theorem abs_coordAvg_le {d : ℕ} (i : Fin d) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : |coordAvg i F x| ≤ coordAvg i (fun y ↦ |F y|) x := by
  simpa [coordAvg_def] using intervalIntegral.abs_integral_le_integral_abs zero_le_one
    (f := fun t ↦ F (WithLp.toLp 2 (Function.update (WithLp.ofLp x) i t)))

theorem coordAvg_comm {d : ℕ} (i j : Fin d) {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : Continuous F) : coordAvg i (coordAvg j F) = coordAvg j (coordAvg i F) := by
  rcases eq_or_ne i j with rfl | hij; · rfl
  ext x; simp only [coordAvg_def]
  let g : ℝ → ℝ → ℝ :=
    fun s t ↦ F (WithLp.toLp 2 (Function.update (Function.update (WithLp.ofLp x) j t) i s))
  have hcont : Continuous (Function.uncurry g) := by
    have haff : ∀ p : ℝ × ℝ,
        WithLp.toLp 2 (Function.update (Function.update (WithLp.ofLp x) j p.2) i p.1) =
          coordZeroProj i (coordZeroProj j x + p.2 • EuclideanSpace.single j 1) +
            p.1 • EuclideanSpace.single i 1 := fun p ↦ by
      rw [← toLp_update_eq_coordZeroProj_add, ← toLp_update_eq_coordZeroProj_add]
    change Continuous fun p : ℝ × ℝ ↦ F (WithLp.toLp 2
      (Function.update (Function.update (WithLp.ofLp x) j p.2) i p.1))
    simp_rw [haff]
    exact hF.comp (((coordZeroProj i).continuous.comp
      (((coordZeroProj j).continuous.comp continuous_const).add
        (continuous_snd.smul continuous_const))).add (continuous_fst.smul continuous_const))
  have hint : IntegrableOn (Function.uncurry g) (Set.uIoc 0 1 ×ˢ Set.uIoc 0 1) :=
    (hcont.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
  calc ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
          F (WithLp.toLp 2 (Function.update (Function.update (WithLp.ofLp x) i s) j t))
      = ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, g s t :=
        intervalIntegral.integral_congr fun s _ ↦ intervalIntegral.integral_congr
          fun t _ ↦ by dsimp [g]; rw [Function.update_comm hij]
    _ = ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, g s t := intervalIntegral_intervalIntegral_swap hint

private theorem contDiff_coordUpdate {d : ℕ} (i : Fin d) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      coordZeroProj i p.1 + p.2 • EuclideanSpace.single i 1) :=
  ((coordZeroProj i).contDiff.comp contDiff_fst).add (contDiff_snd.smul contDiff_const)

theorem contDiff_coordAvg {d : ℕ} {m : ℕ} (i : Fin d) {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ContDiff ℝ m F) : ContDiff ℝ m (coordAvg i F) := by
  let Φ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ :=
    fun p ↦ F (coordZeroProj i p.1 + p.2 • EuclideanSpace.single i 1)
  have hΦ : ContDiff ℝ (m : ℕ∞) Φ := hF.comp ((contDiff_coordUpdate i).of_le (by simp))
  have heq : coordAvg i F = fun x ↦
      ∫ y : Set.Icc (0 : ℝ) 1, (1 : ℝ) • Φ (x, (y : ℝ)) ∂unitIntervalMeasure :=
    funext fun x ↦ coordAvg_eq_unitIntervalMeasure i hF.continuous x
  rw [heq, ← contDiffOn_univ]
  exact TauCeti.contDiffOn_integral_smul_of_contDiffOn (integrable_const (1 : ℝ))
    continuous_subtypeVal isOpen_univ hΦ.contDiffOn fun _ _ _ ↦ Set.mem_univ _

theorem continuous_coordAvg {d : ℕ} (i : Fin d) {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : Continuous F) : Continuous (coordAvg i F) := by
  simpa using contDiff_coordAvg (m := 0) i (contDiff_zero.2 hF)

theorem continuous_coordFluct {d : ℕ} (i : Fin d) {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : Continuous F) : Continuous (coordFluct i F) := hF.sub (continuous_coordAvg i hF)

theorem contDiff_coordFluct {d : ℕ} {m : ℕ} (i : Fin d) {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ContDiff ℝ m F) : ContDiff ℝ m (coordFluct i F) := hF.sub (contDiff_coordAvg i hF)

theorem coordFluct_comm {d : ℕ} (i j : Fin d) {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : Continuous F) : coordFluct i (coordFluct j F) = coordFluct j (coordFluct i F) := by
  ext x; change F x - coordAvg j F x - coordAvg i (F - coordAvg j F) x =
    F x - coordAvg i F x - coordAvg j (F - coordAvg i F) x
  rw [congrFun (coordAvg_sub i hF (continuous_coordAvg j hF)) x,
    congrFun (coordAvg_sub j hF (continuous_coordAvg i hF)) x, Pi.sub_apply, Pi.sub_apply,
    congrFun (coordAvg_comm i j hF) x]; ring

theorem coordAvg_coordFluct_comm {d : ℕ} (i j : Fin d) {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : Continuous F) : coordAvg i (coordFluct j F) = coordFluct j (coordAvg i F) := by
  ext x; change coordAvg i (F - coordAvg j F) x = coordAvg i F x - coordAvg j (coordAvg i F) x
  rw [congrFun (coordAvg_sub i hF (continuous_coordAvg j hF)) x, Pi.sub_apply,
    congrFun (coordAvg_comm i j hF) x]

private theorem fderiv_coordAvg_apply {d : ℕ} (i : Fin d) {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ContDiff ℝ 1 F) (x v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (coordAvg i F) x v = ∫ t in (0 : ℝ)..1,
      fderiv ℝ F (WithLp.toLp 2 (Function.update (WithLp.ofLp x) i t)) (coordZeroProj i v) := by
  let Φ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ :=
    fun p ↦ F (coordZeroProj i p.1 + p.2 • EuclideanSpace.single i 1)
  have hΦ : ContDiff ℝ 1 Φ := hF.comp ((contDiff_coordUpdate i).of_le (by simp))
  have hd : HasFDerivAt (coordAvg i F) (∫ y : Set.Icc (0 : ℝ) 1,
      fderiv ℝ (fun z ↦ Φ (z, (y : ℝ))) x ∂unitIntervalMeasure) x := by
    rw [show coordAvg i F = fun z ↦ ∫ y : Set.Icc (0 : ℝ) 1,
      (1 : ℝ) • Φ (z, (y : ℝ)) ∂unitIntervalMeasure from
        funext fun z ↦ coordAvg_eq_unitIntervalMeasure i hF.continuous z]
    simpa only [one_smul] using TauCeti.hasFDerivAt_integral_smul_of_contDiffOn
      (integrable_const (1 : ℝ)) continuous_subtypeVal isOpen_univ hΦ.contDiffOn
      fun _ ↦ Set.mem_univ _
  have hcomp : ∀ t : ℝ, fderiv ℝ (fun z ↦ Φ (z, t)) x =
      (fderiv ℝ F (coordZeroProj i x + t • EuclideanSpace.single i 1)).comp (coordZeroProj i) :=
    fun t ↦ ((hF.differentiable one_ne_zero _).hasFDerivAt.comp x (by
      simpa using (coordZeroProj i).hasFDerivAt.add_const (t • EuclideanSpace.single i 1))).fderiv
  have hcont : Continuous fun t : ℝ ↦ fderiv ℝ (fun z ↦ Φ (z, t)) x := by
    simp_rw [hcomp]
    exact (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d))
        (EuclideanSpace ℝ (Fin d)) ℝ |>.flip (coordZeroProj i)).continuous.comp
      ((hF.continuous_fderiv one_ne_zero).comp
        ((continuous_const : Continuous fun _ : ℝ ↦ coordZeroProj i x).add
          ((continuous_id : Continuous fun t : ℝ ↦ t).smul continuous_const)))
  have hint_clm : Integrable (fun y : Set.Icc (0 : ℝ) 1 ↦
      fderiv ℝ (fun z ↦ Φ (z, (y : ℝ))) x) unitIntervalMeasure :=
    (hcont.comp continuous_subtypeVal).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [hd.fderiv, ContinuousLinearMap.integral_apply hint_clm v,
    ← intervalIntegral_zero_one_eq_unitIntervalMeasure
      (hcont.clm_apply continuous_const).aestronglyMeasurable]
  exact intervalIntegral.integral_congr fun t _ ↦ by
    rw [hcomp t, ContinuousLinearMap.comp_apply, toLp_update_eq_coordZeroProj_add]

theorem coordinateDeriv_coordAvg_self {d : ℕ} (i : Fin d) {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ContDiff ℝ 1 F) : TauCeti.coordinateDeriv [i] (coordAvg i F) = 0 := by
  ext x; rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil, fderiv_coordAvg_apply i hF,
    coordZeroProj_single_self]; simp

theorem coordinateDeriv_coordAvg_of_ne {d : ℕ} {i j : Fin d} (hij : j ≠ i)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiff ℝ 1 F) :
    TauCeti.coordinateDeriv [j] (coordAvg i F) = coordAvg i (TauCeti.coordinateDeriv [j] F) := by
  ext x; rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil, fderiv_coordAvg_apply i hF,
    coordZeroProj_single_of_ne hij, coordAvg_def]; simp [TauCeti.coordinateDeriv_cons]

theorem coordinateDeriv_coordFluct_of_ne {d : ℕ} {i j : Fin d} (hij : j ≠ i)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiff ℝ 1 F) :
    TauCeti.coordinateDeriv [j] (coordFluct i F) =
      coordFluct i (TauCeti.coordinateDeriv [j] F) := by
  ext x; rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil, coordFluct_def,
    TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
  change fderiv ℝ (F - coordAvg i F) x (EuclideanSpace.single j 1) = _
  rw [fderiv_sub (hF.differentiable one_ne_zero x)
    ((contDiff_coordAvg i hF).differentiable one_ne_zero x), sub_apply,
    ← congrFun (coordinateDeriv_coordAvg_of_ne hij hF) x,
    TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]

theorem coordinateDeriv_coordAvg_list {d : ℕ} (i : Fin d) :
    ∀ {L : List (Fin d)} (_ : i ∉ L) {F : EuclideanSpace ℝ (Fin d) → ℝ}
      (_ : ContDiff ℝ L.length F),
      TauCeti.coordinateDeriv L (coordAvg i F) = coordAvg i (TauCeti.coordinateDeriv L F)
  | [], _, _, _ => by simp
  | j :: L, hL, F, hF => by
      have ih := coordinateDeriv_coordAvg_list i (fun h ↦ hL (List.mem_cons_of_mem j h))
        (hF.of_le (by exact_mod_cast Nat.le_succ _))
      rw [← List.singleton_append, TauCeti.coordinateDeriv_append, TauCeti.coordinateDeriv_append,
        ih, coordinateDeriv_coordAvg_of_ne (fun h ↦ hL (by simp [h]))
          (hF.coordinateDeriv_of_le L (by simp [add_comm]))]

theorem coordinateDeriv_coordFluct_list {d : ℕ} (i : Fin d) :
    ∀ {L : List (Fin d)} (_ : i ∉ L) {F : EuclideanSpace ℝ (Fin d) → ℝ}
      (_ : ContDiff ℝ L.length F),
      TauCeti.coordinateDeriv L (coordFluct i F) = coordFluct i (TauCeti.coordinateDeriv L F)
  | [], _, _, _ => by simp
  | j :: L, hL, F, hF => by
      have ih := coordinateDeriv_coordFluct_list i (fun h ↦ hL (List.mem_cons_of_mem j h))
        (hF.of_le (by exact_mod_cast Nat.le_succ _))
      rw [← List.singleton_append, TauCeti.coordinateDeriv_append, TauCeti.coordinateDeriv_append,
        ih, coordinateDeriv_coordFluct_of_ne (fun h ↦ hL (by simp [h]))
          (hF.coordinateDeriv_of_le L (by simp [add_comm]))]

private theorem coordAvg_periodic {d : ℕ} (i : Fin d) {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hper : ∀ j x, F (x + EuclideanSpace.single j 1) = F x) :
    ∀ j x, coordAvg i F (x + EuclideanSpace.single j 1) = coordAvg i F x := fun j x ↦ by
  rw [coordAvg_def, coordAvg_def]; refine intervalIntegral.integral_congr fun t _ ↦ ?_
  by_cases hj : j = i
  · subst hj; congr 2; ext l; by_cases hl : l = j <;> simp [hl]
  · have heq : WithLp.toLp 2 (Function.update (WithLp.ofLp (x + EuclideanSpace.single j 1)) i t) =
        WithLp.toLp 2 (Function.update (WithLp.ofLp x) i t) + EuclideanSpace.single j 1 := by
      ext l
      by_cases hl : l = i
      · subst hl; simp [Ne.symm hj]
      · simp [hl, Pi.single_apply]
    rw [heq, hper j]

private theorem coordFluct_periodic {d : ℕ} (i : Fin d) {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hper : ∀ j x, F (x + EuclideanSpace.single j 1) = F x) :
    ∀ j x, coordFluct i F (x + EuclideanSpace.single j 1) = coordFluct i F x := fun j x ↦ by
  simp only [coordFluct_def, hper j x, coordAvg_periodic i hper j x]

private theorem coordinateDeriv_singleton_periodic {d : ℕ} (l : Fin d)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiff ℝ 1 F)
    (hper : ∀ j x, F (x + EuclideanSpace.single j 1) = F x) :
    ∀ j x, TauCeti.coordinateDeriv [l] F (x + EuclideanSpace.single j 1) =
      TauCeti.coordinateDeriv [l] F x := fun j x ↦ by
  simp only [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
  have hf : HasFDerivAt (F ∘ fun y ↦ y + EuclideanSpace.single j 1)
      ((fderiv ℝ F (x + EuclideanSpace.single j 1)).comp (ContinuousLinearMap.id ℝ _)) x :=
    (hF.differentiable one_ne_zero _).hasFDerivAt.comp x
      ((ContinuousLinearMap.id ℝ _).hasFDerivAt.add_const _)
  rw [show (F ∘ fun y ↦ y + EuclideanSpace.single j 1) = F from funext (hper j)] at hf
  simpa using congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ L (EuclideanSpace.single l 1))
    (hf.fderiv.symm.trans (hF.differentiable one_ne_zero x).hasFDerivAt.fderiv)

/-- Iterated coordinate-slice averaging over a finite set of coordinates `S`. -/
def coordAvgSet {d : ℕ} (S : Finset (Fin d)) (F : EuclideanSpace ℝ (Fin d) → ℝ) :
    EuclideanSpace ℝ (Fin d) → ℝ := (S.sort (· ≤ ·)).foldr coordAvg F

/-- Iterated coordinate-slice fluctuation over a finite set of coordinates `S`. -/
def coordFluctSet {d : ℕ} (S : Finset (Fin d)) (F : EuclideanSpace ℝ (Fin d) → ℝ) :
    EuclideanSpace ℝ (Fin d) → ℝ := (S.sort (· ≤ ·)).foldr coordFluct F

theorem coordAvgSet_def {d : ℕ} (S : Finset (Fin d)) (F : EuclideanSpace ℝ (Fin d) → ℝ) :
    coordAvgSet S F = (S.sort (· ≤ ·)).foldr coordAvg F := by rfl

theorem coordFluctSet_def {d : ℕ} (S : Finset (Fin d)) (F : EuclideanSpace ℝ (Fin d) → ℝ) :
    coordFluctSet S F = (S.sort (· ≤ ·)).foldr coordFluct F := by rfl

@[simp] theorem coordAvgSet_empty {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) :
    coordAvgSet ∅ F = F := by simp [coordAvgSet_def]

@[simp] theorem coordFluctSet_empty {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) :
    coordFluctSet ∅ F = F := by simp [coordFluctSet_def]

private def coordAvgLM {d : ℕ} (i : Fin d) : Module.End ℝ C(EuclideanSpace ℝ (Fin d), ℝ) where
  toFun f := ⟨coordAvg i f, continuous_coordAvg i f.continuous⟩
  map_add' f g := by ext x; exact congrFun (coordAvg_add i f.continuous g.continuous) x
  map_smul' c f := by ext x; exact congrFun (coordAvg_smul i c f) x

private def coordOpAlg (d : ℕ) : Subalgebra ℝ (Module.End ℝ C(EuclideanSpace ℝ (Fin d), ℝ)) :=
  Algebra.adjoin ℝ (Set.range (coordAvgLM (d := d)))

private theorem coordOpAlg_mul_comm {d : ℕ} (a b : coordOpAlg d) : a * b = b * a := by
  apply Subtype.ext; obtain ⟨a, ha⟩ := a; obtain ⟨b, hb⟩ := b; change a * b = b * a
  refine Algebra.adjoin_induction ?_ (fun r ↦ Algebra.commutes r b)
    (fun x y _ _ hx hy ↦ by rw [add_mul, mul_add, hx, hy])
    (fun x y _ _ hx hy ↦ by rw [mul_assoc, hy, ← mul_assoc, hx, mul_assoc]) ha
  rintro _ ⟨i, rfl⟩
  refine Algebra.adjoin_induction ?_ (fun r ↦ (Algebra.commutes r _).symm)
    (fun x y _ _ hx hy ↦ by rw [mul_add, add_mul, hx, hy])
    (fun x y _ _ hx hy ↦ by rw [← mul_assoc, hx, mul_assoc, hy, ← mul_assoc]) hb
  rintro _ ⟨j, rfl⟩; ext f x; exact congrFun (coordAvg_comm i j f.continuous) x

private instance instCommRingCoordOpAlg (d : ℕ) : CommRing (coordOpAlg d) :=
  { (inferInstance : Ring (coordOpAlg d)) with mul_comm := coordOpAlg_mul_comm }

private def coordAvgAlg {d : ℕ} (i : Fin d) : coordOpAlg d :=
  ⟨coordAvgLM i, Algebra.subset_adjoin ⟨i, rfl⟩⟩

private def coordFluctAlg {d : ℕ} (i : Fin d) : coordOpAlg d :=
  ⟨1 - coordAvgLM i, sub_mem (one_mem _) (Algebra.subset_adjoin ⟨i, rfl⟩)⟩

private def coordOpApply {d : ℕ} (T : coordOpAlg d)
    (f : C(EuclideanSpace ℝ (Fin d), ℝ)) : C(EuclideanSpace ℝ (Fin d), ℝ) :=
  (T : Module.End ℝ C(EuclideanSpace ℝ (Fin d), ℝ)) f

private theorem coordOpApply_sum {d : ℕ} {ι : Type*} (s : Finset ι) (g : ι → coordOpAlg d)
    (f : C(EuclideanSpace ℝ (Fin d), ℝ)) (x : EuclideanSpace ℝ (Fin d)) :
    coordOpApply (∑ i ∈ s, g i) f x = ∑ i ∈ s, coordOpApply (g i) f x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      change (((g a + ∑ i ∈ s, g i : coordOpAlg d) : Module.End ℝ _) f x) = _
      rw [Subalgebra.coe_add, LinearMap.add_apply, FunLike.coe_add, Pi.add_apply, ← ih]; rfl

private theorem foldr_eq_alg_prod {d : ℕ}
    (opF : Fin d → (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ))
    (opM : Fin d → coordOpAlg d)
    (hop : ∀ i (f : C(EuclideanSpace ℝ (Fin d), ℝ)) x, coordOpApply (opM i) f x = opF i f x)
    (S : Finset (Fin d)) (f : C(EuclideanSpace ℝ (Fin d), ℝ)) :
    (S.sort (· ≤ ·)).foldr opF f = coordOpApply (∏ i ∈ S, opM i) f := by
  have hprod : ((S.sort (· ≤ ·)).map opM).prod = ∏ i ∈ S, opM i := by
    rw [← Finset.prod_map_toList S opM]; exact ((S.sort_perm_toList (· ≤ ·)).map opM).prod_eq
  rw [← hprod]; clear hprod
  induction S.sort (· ≤ ·) with
  | nil => rfl
  | cons i L ih =>
      ext x; simp only [List.foldr_cons, List.map_cons, List.prod_cons]
      change _ = coordOpApply (opM i) (coordOpApply (L.map opM).prod f) x
      rw [hop i _ x, ← ih]

private theorem continuous_foldr {d : ℕ}
    (op : Fin d → (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ))
    (hop : ∀ i (G : EuclideanSpace ℝ (Fin d) → ℝ), Continuous G → Continuous (op i G)) :
    ∀ L : List (Fin d), ∀ {F : EuclideanSpace ℝ (Fin d) → ℝ}, Continuous F →
      Continuous (L.foldr op F)
  | [], _, hF => hF
  | i :: L, _, hF => hop i _ (continuous_foldr op hop L hF)

private theorem continuous_coordAvgSet {d : ℕ} (S : Finset (Fin d))
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : Continuous F) : Continuous (coordAvgSet S F) := by
  rw [coordAvgSet_def]
  exact continuous_foldr coordAvg (fun i _ h ↦ continuous_coordAvg i h) (S.sort (· ≤ ·)) hF

private theorem coordAvgSet_update_of_mem {d : ℕ} {S : Finset (Fin d)} {i : Fin d} (hi : i ∈ S)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : Continuous F) (x : EuclideanSpace ℝ (Fin d))
    (t : ℝ) :
    coordAvgSet S F (WithLp.toLp 2 (Function.update (WithLp.ofLp x) i t)) = coordAvgSet S F x := by
  have hmul : coordAvgAlg i * ∏ j ∈ S, coordAvgAlg j = ∏ j ∈ S, coordAvgAlg j := by
    rw [← Finset.mul_prod_erase S coordAvgAlg hi, ← mul_assoc, show coordAvgAlg i * coordAvgAlg i =
      coordAvgAlg i from Subtype.ext (by ext f y; exact congrFun (coordAvg_coordAvg_self i f) y)]
  have heq : coordAvgSet S F = coordAvg i (coordAvgSet S F) := by
    ext y
    have h1 := congrFun (foldr_eq_alg_prod coordAvg coordAvgAlg (fun _ _ _ ↦ rfl) S ⟨F, hF⟩) y
    rw [← coordAvgSet_def] at h1
    have h2 : coordAvg i (coordAvgSet S F) y =
        coordOpApply (coordAvgAlg i * ∏ j ∈ S, coordAvgAlg j) ⟨F, hF⟩ y := by
      have hs : coordOpApply (∏ j ∈ S, coordAvgAlg j) ⟨F, hF⟩ =
          ⟨coordAvgSet S F, continuous_coordAvgSet S hF⟩ := by
        ext z
        have hz := congrFun (foldr_eq_alg_prod coordAvg coordAvgAlg (fun _ _ _ ↦ rfl) S ⟨F, hF⟩) z
        rw [← coordAvgSet_def] at hz; exact hz.symm
      change coordAvg i (coordAvgSet S F) y =
        coordOpApply (coordAvgAlg i) (coordOpApply (∏ j ∈ S, coordAvgAlg j) ⟨F, hF⟩) y
      rw [hs]; rfl
    rw [hmul] at h2; exact h1.trans h2.symm
  rw [heq, coordAvg_update_self]

private theorem const_of_forall_update_eq {d : ℕ} {G : EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : ∀ i x t, G (WithLp.toLp 2 (Function.update (WithLp.ofLp x) i t)) = G x)
    (x y : EuclideanSpace ℝ (Fin d)) : G x = G y := by
  have hind : ∀ k ≤ d, ∀ u v : EuclideanSpace ℝ (Fin d),
      (∀ i : Fin d, k ≤ i.val → u i = v i) → G u = G v := by
    intro k hk; induction k with
    | zero => intro u v huv; rw [show u = v from by ext i; exact huv i (Nat.zero_le _)]
    | succ k ih =>
        intro u v huv; let idx : Fin d := ⟨k, hk⟩
        let u' : EuclideanSpace ℝ (Fin d) :=
          WithLp.toLp 2 (Function.update (WithLp.ofLp u) idx (v idx))
        rw [← hG idx u (v idx)]
        refine ih (Nat.le_of_lt hk) u' v fun i hi ↦ ?_
        by_cases hki : i = idx
        · subst hki; simp [u']
        · simp only [u']; rw [Function.update_of_ne hki]
          exact huv i (by have : i.val ≠ k := fun h ↦ hki (Fin.ext h); omega)
  exact hind d le_rfl x y fun i hi ↦ absurd i.isLt (not_lt.2 hi)

private def sliceEquiv (n : ℕ) (i : Fin (n + 1)) :
    (ℝ × (Fin n → ℝ)) ≃ᵐ EuclideanSpace ℝ (Fin (n + 1)) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i).symm.trans
    (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ))

private theorem measurePreserving_sliceEquiv (n : ℕ) (i : Fin (n + 1)) :
    MeasurePreserving (sliceEquiv n i) (volume.prod volume) volume :=
  (PiLp.volume_preserving_toLp (Fin (n + 1))).comp (by
    simpa [volume_pi] using
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ (volume : Measure ℝ)) i).symm)

private theorem setIntegral_unitCube_coordAvg {d : ℕ} (i : Fin d)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : Continuous F) :
    ∫ y in unitCube d, coordAvg i F y = ∫ y in unitCube d, F y := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ n =>
      let Qn : Set (Fin n → ℝ) := Set.pi Set.univ (fun _ ↦ Set.Icc (0 : ℝ) 1)
      have hpre : sliceEquiv n i ⁻¹' unitCube (n + 1) = Set.Icc (0 : ℝ) 1 ×ˢ Qn := by
        ext p; simp only [Set.mem_preimage, mem_unitCube_iff, Set.mem_prod, Set.mem_Icc, Qn,
          Set.mem_univ_pi]
        have heq : ∀ j : Fin (n + 1), (sliceEquiv n i p) j =
            Fin.insertNth (α := fun _ : Fin (n + 1) ↦ ℝ) i p.1 p.2 j := fun j ↦
          congrFun (congrFun (MeasurableEquiv.piFinSuccAbove_symm_apply
            (fun _ : Fin (n + 1) ↦ ℝ) i) p) j
        simp_rw [heq, i.forall_iff_succAbove, Fin.insertNth_apply_same,
          Fin.insertNth_apply_succAbove]
      have hcont_s : Continuous (sliceEquiv n i) :=
        (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ by
          refine Fin.succAboveCases i ?_ ?_ j <;>
            simp only [Equiv.toFun_as_coe, MeasurableEquiv.coe_toEquiv,
              MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
              Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] <;> fun_prop)
      have heq_f : ∀ p : ℝ × (Fin n → ℝ), coordAvg i F (sliceEquiv n i p) =
          ∫ s in Set.Icc (0 : ℝ) 1, F (sliceEquiv n i (s, p.2)) := fun p ↦ by
        rw [coordAvg_def, intervalIntegral.integral_of_le zero_le_one,
          ← integral_Icc_eq_integral_Ioc]
        refine setIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_
        congr 1; ext j
        refine Fin.succAboveCases i (by simp [sliceEquiv])
          (fun l ↦ by simp [sliceEquiv, Fin.insertNth_apply_succAbove, Fin.succAbove_ne]) j
      have hmp := measurePreserving_sliceEquiv n i
      have hprod_int : ∀ G : EuclideanSpace ℝ (Fin (n + 1)) → ℝ, Continuous G →
          Integrable (fun p : ℝ × (Fin n → ℝ) ↦ G (sliceEquiv n i p))
            ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict Qn)) := fun G hG ↦ by
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
        exact (hG.comp hcont_s).continuousOn.integrableOn_compact
          (isCompact_Icc.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc))
      rw [← hmp.setIntegral_preimage_emb (sliceEquiv n i).measurableEmbedding, hpre,
        ← hmp.setIntegral_preimage_emb (sliceEquiv n i).measurableEmbedding F, hpre,
        ← Measure.prod_restrict, integral_prod _ (hprod_int _ (continuous_coordAvg i hF)),
        integral_prod_symm _ (hprod_int F hF)]
      simp_rw [heq_f, setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le zero_le_one,
        sub_zero, one_mul]

/-- Averaging over all `d` coordinates equals the unit-cube integral `∫_{[0,1]ᵈ} F`. -/
theorem coordAvgSet_univ {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : Continuous F)
    (x : EuclideanSpace ℝ (Fin d)) : coordAvgSet Finset.univ F x = ∫ y in unitCube d, F y := by
  have hconst : ∀ y, coordAvgSet Finset.univ F y = coordAvgSet Finset.univ F x := fun y ↦
    const_of_forall_update_eq
      (fun i z t ↦ coordAvgSet_update_of_mem (Finset.mem_univ i) hF z t) y x
  have hint_eq : ∫ y in unitCube d, coordAvgSet Finset.univ F y = ∫ y in unitCube d, F y := by
    rw [coordAvgSet_def]
    induction (Finset.univ : Finset (Fin d)).sort (· ≤ ·) with
    | nil => rfl
    | cons i L ih =>
        rw [List.foldr_cons, setIntegral_unitCube_coordAvg i
          (continuous_foldr coordAvg (fun j _ hj ↦ continuous_coordAvg j hj) L hF), ih]
  calc coordAvgSet Finset.univ F x
      = ∫ _y in unitCube d, coordAvgSet Finset.univ F x := by
          rw [setIntegral_const, smul_eq_mul, volume_real_unitCube, one_mul]
    _ = ∫ y in unitCube d, coordAvgSet Finset.univ F y :=
        setIntegral_congr_fun (measurableSet_unitCube d) fun y _ ↦ (hconst y).symm
    _ = ∫ y in unitCube d, F y := hint_eq

/-- **Raviart's telescoping identity.** Expanding `id = ∏ᵢ (Aᵢ + Zᵢ)` via `Finset.prod_add` writes
`F x - ∫_{[0,1]ᵈ} F` as the sum over all nonempty `S ⊆ Fin d` of `Z_S A_{Sᶜ} F x`. -/
theorem eval_sub_integral_unitCube_eq_sum {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : Continuous F) (x : EuclideanSpace ℝ (Fin d)) :
    F x - ∫ y in unitCube d, F y =
      ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin d)), coordFluctSet S (coordAvgSet Sᶜ F) x := by
  have hAR : ∀ i : Fin d, coordFluctAlg i + coordAvgAlg i = 1 := fun i ↦ by
    apply Subtype.ext; ext f y; change coordFluct i f y + coordAvg i f y = f y
    rw [add_comm]; exact congrFun (coordAvg_add_coordFluct i f) y
  have hprod : (1 : coordOpAlg d) =
      ∑ S : Finset (Fin d), (∏ i ∈ S, coordFluctAlg i) * ∏ i ∈ Sᶜ, coordAvgAlg i := by
    calc (1 : coordOpAlg d) = ∏ i : Fin d, (coordFluctAlg i + coordAvgAlg i) :=
          (Finset.prod_eq_one fun i _ ↦ hAR i).symm
      _ = ∑ S : Finset (Fin d), (∏ i ∈ S, coordFluctAlg i) * ∏ i ∈ Sᶜ, coordAvgAlg i := by
          simpa only [Finset.powerset_univ, Finset.compl_eq_univ_sdiff] using
            Finset.prod_add coordFluctAlg coordAvgAlg Finset.univ
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun S : Finset (Fin d) ↦ (∏ i ∈ S, coordFluctAlg i) * ∏ i ∈ Sᶜ, coordAvgAlg i)
    (Finset.mem_univ ∅)
  rw [Finset.prod_empty, Finset.compl_empty, one_mul, ← hprod] at hsplit
  let f₀ : C(EuclideanSpace ℝ (Fin d), ℝ) := ⟨F, hF⟩
  have hid := congrArg (fun T : coordOpAlg d ↦ coordOpApply T f₀ x) (eq_sub_of_add_eq' hsplit).symm
  have hsub_eval : coordOpApply ((1 : coordOpAlg d) - ∏ i ∈ Finset.univ, coordAvgAlg i) f₀ x =
      F x - coordOpApply (∏ i ∈ Finset.univ, coordAvgAlg i) f₀ x := by
    change (((((1 : coordOpAlg d) - ∏ i ∈ Finset.univ, coordAvgAlg i : coordOpAlg d) :
      Module.End ℝ C(EuclideanSpace ℝ (Fin d), ℝ)) f₀ x)) = _
    rw [Subalgebra.coe_sub, LinearMap.sub_apply]; rfl
  have hfold_univ :=
    congrFun (foldr_eq_alg_prod coordAvg coordAvgAlg (fun _ _ _ ↦ rfl) Finset.univ f₀) x
  rw [← coordAvgSet_def] at hfold_univ
  rw [hsub_eval, coordOpApply_sum, ← hfold_univ] at hid
  dsimp only [f₀, ContinuousMap.coe_mk] at hid
  rw [coordAvgSet_univ hF x] at hid
  refine hid.trans (Finset.sum_congr rfl fun S _ ↦ ?_)
  have hinner : coordOpApply (∏ i ∈ Sᶜ, coordAvgAlg i) f₀ =
      ⟨coordAvgSet Sᶜ F, continuous_coordAvgSet Sᶜ hF⟩ := by
    ext y
    have hy := congrFun (foldr_eq_alg_prod coordAvg coordAvgAlg (fun _ _ _ ↦ rfl) Sᶜ f₀) y
    rw [← coordAvgSet_def] at hy; exact hy.symm
  change coordOpApply (∏ i ∈ S, coordFluctAlg i) (coordOpApply (∏ i ∈ Sᶜ, coordAvgAlg i) f₀) x = _
  rw [hinner]
  have hfl := congrFun (foldr_eq_alg_prod coordFluct coordFluctAlg (fun _ _ _ ↦ rfl) S
    ⟨coordAvgSet Sᶜ F, continuous_coordAvgSet Sᶜ hF⟩) x
  rw [← coordFluctSet_def] at hfl; exact hfl.symm

private theorem abs_coordAvgSet_le {d : ℕ} (S : Finset (Fin d))
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : Continuous F) (x : EuclideanSpace ℝ (Fin d)) :
    |coordAvgSet S F x| ≤ coordAvgSet S (fun y ↦ |F y|) x := by
  rw [coordAvgSet_def, coordAvgSet_def]; induction S.sort (· ≤ ·) generalizing x with
  | nil => rfl
  | cons i L ih =>
      simp only [List.foldr_cons]
      exact (abs_coordAvg_le i _ x).trans (coordAvg_mono i
        (continuous_foldr coordAvg (fun j _ hj ↦ continuous_coordAvg j hj) L hF).abs
        (continuous_foldr coordAvg (fun j _ hj ↦ continuous_coordAvg j hj) L hF.abs) ih x)

private theorem coordAvgSet_periodic {d : ℕ} (S : Finset (Fin d))
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hper : ∀ j x, F (x + EuclideanSpace.single j 1) = F x) :
    ∀ j x, coordAvgSet S F (x + EuclideanSpace.single j 1) = coordAvgSet S F x := by
  rw [coordAvgSet_def]; induction S.sort (· ≤ ·) with
  | nil => exact hper | cons i _ ih => exact coordAvg_periodic i ih

private theorem contDiff_coordAvgSet {d m : ℕ} (S : Finset (Fin d))
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiff ℝ m F) :
    ContDiff ℝ m (coordAvgSet S F) := by
  rw [coordAvgSet_def]; induction S.sort (· ≤ ·) with
  | nil => exact hF | cons i _ ih => exact contDiff_coordAvg i ih

private theorem coordinateDeriv_coordAvgSet {d : ℕ} (S : Finset (Fin d)) :
    ∀ {L : List (Fin d)} (_ : ∀ j ∈ L, j ∉ S) {F : EuclideanSpace ℝ (Fin d) → ℝ}
      (_ : ContDiff ℝ L.length F),
      TauCeti.coordinateDeriv L (coordAvgSet S F) = coordAvgSet S (TauCeti.coordinateDeriv L F)
  | [], _, _, _ => by simp
  | j :: L, hL, F, hF => by
      have ih := coordinateDeriv_coordAvgSet S (fun l hl ↦ hL l (List.mem_cons_of_mem j hl))
        (hF.of_le (by exact_mod_cast Nat.le_succ _))
      have hC1 : ContDiff ℝ 1 (TauCeti.coordinateDeriv L F) :=
        hF.coordinateDeriv_of_le L (by simp [add_comm])
      rw [← List.singleton_append, TauCeti.coordinateDeriv_append, TauCeti.coordinateDeriv_append,
        ih, coordAvgSet_def]
      have hcont : ∀ l : List (Fin d), (∀ i ∈ l, j ≠ i) →
          TauCeti.coordinateDeriv [j] (l.foldr coordAvg (TauCeti.coordinateDeriv L F)) =
            l.foldr coordAvg (TauCeti.coordinateDeriv [j] (TauCeti.coordinateDeriv L F)) := by
        intro l hl; induction l with
        | nil => rfl
        | cons i l' ihl =>
            have hC1' : ContDiff ℝ 1 (l'.foldr coordAvg (TauCeti.coordinateDeriv L F)) := by
              clear ihl hl; induction l' with
              | nil => exact hC1 | cons a _ ih'' => exact contDiff_coordAvg a ih''
            rw [List.foldr_cons, List.foldr_cons,
              coordinateDeriv_coordAvg_of_ne (hl i List.mem_cons_self) hC1',
              ihl fun a ha ↦ hl a (List.mem_cons_of_mem i ha)]
      exact hcont (S.sort (· ≤ ·)) fun i hi heq ↦
        hL j List.mem_cons_self (heq ▸ (Finset.mem_sort _).1 hi)

private theorem iteratedDeriv_update_slice {d : ℕ} (i : Fin d)
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ∀ (k : ℕ) (_ : ContDiff ℝ k F) (t : ℝ),
      iteratedDeriv k (fun s ↦ F (WithLp.toLp 2 (Function.update (WithLp.ofLp x) i s))) t =
        TauCeti.coordinateDeriv (List.replicate k i) F
          (WithLp.toLp 2 (Function.update (WithLp.ofLp x) i t))
  | 0, _, _ => by simp
  | k + 1, hF, t => by
      have ih := iteratedDeriv_update_slice i F x k (hF.of_le (by exact_mod_cast Nat.le_succ k))
      rw [iteratedDeriv_succ, show iteratedDeriv k
        (fun s ↦ F (WithLp.toLp 2 (Function.update (WithLp.ofLp x) i s))) =
        fun s ↦ TauCeti.coordinateDeriv (List.replicate k i) F
          (WithLp.toLp 2 (Function.update (WithLp.ofLp x) i s)) from funext ih]
      have hCk : ContDiff ℝ 1 (TauCeti.coordinateDeriv (List.replicate k i) F) :=
        hF.coordinateDeriv_of_le (List.replicate k i) (by simp [add_comm])
      have hline : HasDerivAt (fun s : ℝ ↦ WithLp.toLp 2 (Function.update (WithLp.ofLp x) i s))
          (EuclideanSpace.single i 1) t := by
        simp_rw [toLp_update_eq_coordZeroProj_add]
        simpa using ((hasDerivAt_id t).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add
          (coordZeroProj i x)
      simpa [Function.comp_def, List.replicate_succ, TauCeti.coordinateDeriv_cons] using
        ((hCk.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t hline).deriv

private theorem abs_coordFluct_le_coordAvg_periodic {d : ℕ} (i : Fin d) {k : ℕ} (hk : 1 ≤ k)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiff ℝ k F)
    (hper : ∀ j x, F (x + EuclideanSpace.single j 1) = F x) (x : EuclideanSpace ℝ (Fin d)) :
    |coordFluct i F x| ≤
      coordAvg i (fun y ↦ |TauCeti.coordinateDeriv (List.replicate k i) F y|) x := by
  let φ : ℝ → ℝ := fun t ↦ F (coordZeroProj i x + t • EuclideanSpace.single i 1)
  have hφ_per : ∀ t, φ (t + 1) = φ t := fun t ↦ by
    have heq : coordZeroProj i x + (t + 1) • EuclideanSpace.single i 1 =
        (coordZeroProj i x + t • EuclideanSpace.single i 1) + EuclideanSpace.single i 1 := by
      simp [add_smul, add_assoc]
    simp only [φ, heq, hper i]
  have hbound := abs_sub_integral_zero_one_le_of_periodic hk hφ_per
    (hF.comp (contDiff_const.add (contDiff_id.smul contDiff_const))) (x i)
  rw [show φ (x i) = F x by simp [φ, ← toLp_update_eq_coordZeroProj_add],
    show ∫ t in (0 : ℝ)..1, φ t = coordAvg i F x from by
      rw [coordAvg_def]; exact intervalIntegral.integral_congr fun t _ ↦ by
        simp [φ, toLp_update_eq_coordZeroProj_add]] at hbound
  refine hbound.trans_eq ?_; rw [coordAvg_def]
  exact intervalIntegral.integral_congr fun t _ ↦ by
    simp only [φ, ← toLp_update_eq_coordZeroProj_add]
    exact congrArg abs (iteratedDeriv_update_slice i F x k hF t)

private theorem coordAvg_coordAvgSet_of_notMem {d : ℕ} {S : Finset (Fin d)} {i : Fin d}
    (hi : i ∉ S) {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : Continuous F) :
    coordAvg i (coordAvgSet S F) = coordAvgSet (insert i S) F := by
  ext x
  have hsub : coordOpApply (∏ j ∈ S, coordAvgAlg j) ⟨F, hF⟩ =
      ⟨coordAvgSet S F, continuous_coordAvgSet S hF⟩ := by
    ext z
    have hz := congrFun (foldr_eq_alg_prod coordAvg coordAvgAlg (fun _ _ _ ↦ rfl) S ⟨F, hF⟩) z
    rw [← coordAvgSet_def] at hz; exact hz.symm
  have h1 : coordAvg i (coordAvgSet S F) x =
      coordOpApply (coordAvgAlg i * ∏ j ∈ S, coordAvgAlg j) ⟨F, hF⟩ x := by
    change coordAvg i (coordAvgSet S F) x =
      coordOpApply (coordAvgAlg i) (coordOpApply (∏ j ∈ S, coordAvgAlg j) ⟨F, hF⟩) x
    rw [hsub]; rfl
  rw [h1, ← Finset.prod_insert hi]
  have hx :=
    congrFun (foldr_eq_alg_prod coordAvg coordAvgAlg (fun _ _ _ ↦ rfl) (insert i S) ⟨F, hF⟩) x
  rw [← coordAvgSet_def] at hx; exact hx.symm

private theorem contDiff_foldr_coordFluct {d m : ℕ} :
    ∀ (L : List (Fin d)) {F : EuclideanSpace ℝ (Fin d) → ℝ} (_ : ContDiff ℝ m F),
      ContDiff ℝ m (L.foldr coordFluct F)
  | [], _, hF => hF | i :: L, _, hF => contDiff_coordFluct i (contDiff_foldr_coordFluct L hF)

private theorem periodic_foldr_coordFluct {d : ℕ} :
    ∀ (L : List (Fin d)) {F : EuclideanSpace ℝ (Fin d) → ℝ}
      (_ : ∀ j x, F (x + EuclideanSpace.single j 1) = F x),
      ∀ j x, L.foldr coordFluct F (x + EuclideanSpace.single j 1) = L.foldr coordFluct F x
  | [], _, hper => hper
  | i :: L, _, hper => coordFluct_periodic i (periodic_foldr_coordFluct L hper)

private theorem coordinateDeriv_foldr_coordFluct {d : ℕ} {j : Fin d} :
    ∀ {L : List (Fin d)} (_ : j ∉ L) {F : EuclideanSpace ℝ (Fin d) → ℝ} (_ : ContDiff ℝ 1 F),
      TauCeti.coordinateDeriv [j] (L.foldr coordFluct F) =
        L.foldr coordFluct (TauCeti.coordinateDeriv [j] F)
  | [], _, _, _ => rfl
  | i :: L, hL, F, hF => by
      have hji : j ≠ i := fun h ↦ hL (h ▸ List.mem_cons_self)
      have ih := coordinateDeriv_foldr_coordFluct (fun h ↦ hL (List.mem_cons_of_mem i h)) hF
      rw [List.foldr_cons, List.foldr_cons,
        coordinateDeriv_coordFluct_of_ne hji (contDiff_foldr_coordFluct L hF), ih]

private theorem abs_foldr_coordFluct_periodic_le {d : ℕ} {T : Finset (Fin d)} (i₀ : Fin d)
    (hi₀ : i₀ ∉ T) {k : ℕ} (hk : 1 ≤ k) :
    ∀ {L : List (Fin d)} (_ : L.Nodup) (_ : i₀ ∉ L) (_ : ∀ j ∈ L, j ∉ T)
      {G : EuclideanSpace ℝ (Fin d) → ℝ} (_ : ContDiff ℝ ((L.length + k : ℕ)) G)
      (_ : ∀ j x, G (x + EuclideanSpace.single j 1) = G x),
      ∃ w : List (Fin d), w.length = L.length + k ∧ ∀ x : EuclideanSpace ℝ (Fin d),
        |(L.foldr coordFluct (coordFluct i₀ (coordAvgSet T G))) x| ≤
          coordAvgSet (insert i₀ (T ∪ L.toFinset)) (fun y ↦ |TauCeti.coordinateDeriv w G y|) x
  | [], _, _, _, G, hG, hper => by
      refine ⟨List.replicate k i₀, by simp, fun x ↦ ?_⟩
      simp only [List.foldr_nil, List.toFinset_nil, Finset.union_empty]
      have hG' : ContDiff ℝ k G := by simpa using hG
      have hb := abs_coordFluct_le_coordAvg_periodic i₀ hk (contDiff_coordAvgSet T hG')
        (coordAvgSet_periodic T hper) x
      rw [coordinateDeriv_coordAvgSet T (fun j hj ↦ by rw [(List.mem_replicate.1 hj).2]; exact hi₀)
        (by simpa using hG')] at hb
      have hcd : Continuous (TauCeti.coordinateDeriv (List.replicate k i₀) G) :=
        (hG'.coordinateDeriv_of_le (m := 0) (List.replicate k i₀) (by simp)).continuous
      refine hb.trans ((coordAvg_mono i₀ (continuous_coordAvgSet T hcd).abs
        (continuous_coordAvgSet T hcd.abs) (fun y ↦ abs_coordAvgSet_le T hcd y) x).trans_eq ?_)
      rw [coordAvg_coordAvgSet_of_notMem hi₀ hcd.abs]
  | j :: L, hL_nd, hL_i₀, hL_T, G, hG, hper => by
      have hj_L : j ∉ L := (List.nodup_cons.1 hL_nd).1
      have hj_i₀ : j ≠ i₀ := fun h ↦ hL_i₀ (h ▸ List.mem_cons_self)
      have hj_T : j ∉ T := hL_T j List.mem_cons_self
      have hG_len : ContDiff ℝ ((L.length + k + 1 : ℕ)) G := by
        simpa only [List.length_cons, Nat.add_right_comm] using hG
      have hG_d : ContDiff ℝ ((L.length + k : ℕ)) (TauCeti.coordinateDeriv [j] G) :=
        hG_len.coordinateDeriv_of_le [j] (by norm_cast)
      have hG1 : ContDiff ℝ 1 G := hG.of_le (by exact_mod_cast (by omega : 1 ≤ (j :: L).length + k))
      let Ψ : EuclideanSpace ℝ (Fin d) → ℝ := L.foldr coordFluct (coordFluct i₀ (coordAvgSet T G))
      have hΨ_cd : ContDiff ℝ 1 Ψ :=
        contDiff_foldr_coordFluct L (contDiff_coordFluct i₀ (contDiff_coordAvgSet T hG1))
      have hΨ_deriv : TauCeti.coordinateDeriv [j] Ψ =
          L.foldr coordFluct (coordFluct i₀ (coordAvgSet T (TauCeti.coordinateDeriv [j] G))) := by
        dsimp [Ψ]; rw [coordinateDeriv_foldr_coordFluct hj_L
          (contDiff_coordFluct i₀ (contDiff_coordAvgSet T hG1)),
          coordinateDeriv_coordFluct_of_ne hj_i₀ (contDiff_coordAvgSet T hG1),
          coordinateDeriv_coordAvgSet T (fun l hl ↦ by
            simp only [List.mem_singleton] at hl; rwa [hl]) (by simpa using hG1)]
      obtain ⟨w', hw'_len, hw'⟩ := abs_foldr_coordFluct_periodic_le i₀ hi₀ hk
        (List.nodup_cons.1 hL_nd).2 (fun h ↦ hL_i₀ (List.mem_cons_of_mem j h))
        (fun l hl ↦ hL_T l (List.mem_cons_of_mem j hl)) hG_d
        (coordinateDeriv_singleton_periodic j hG1 hper)
      refine ⟨w' ++ [j], by simp [hw'_len]; omega, fun x ↦ ?_⟩
      have hb1 : |coordFluct j Ψ x| ≤ coordAvg j (fun y ↦ |TauCeti.coordinateDeriv [j] Ψ y|) x := by
        simpa using abs_coordFluct_le_coordAvg_periodic j le_rfl hΨ_cd
          (periodic_foldr_coordFluct L (coordFluct_periodic i₀ (coordAvgSet_periodic T hper))) x
      have hcd_w' : Continuous (TauCeti.coordinateDeriv (w' ++ [j]) G) := by
        rw [TauCeti.coordinateDeriv_append]
        exact (hG_d.coordinateDeriv_of_le (m := 0) w' (by simp [hw'_len])).continuous
      have hcd_Ψ : Continuous (TauCeti.coordinateDeriv [j] Ψ) :=
        (hΨ_cd.coordinateDeriv_of_le (m := 0) [j] (by simp)).continuous
      refine hb1.trans ((coordAvg_mono j hcd_Ψ.abs (continuous_coordAvgSet _ hcd_w'.abs)
        (fun y ↦ by rw [hΨ_deriv, TauCeti.coordinateDeriv_append]; exact hw' y) x).trans_eq ?_)
      rw [coordAvg_coordAvgSet_of_notMem (by simp [hj_i₀, hj_T, hj_L]) hcd_w'.abs]
      congr 1; ext a; simp only [Finset.mem_insert, Finset.mem_union, List.toFinset_cons]; tauto

private theorem coordFluctSet_eq_foldr_erase {d : ℕ} {S : Finset (Fin d)} {i₀ : Fin d}
    (hi₀ : i₀ ∈ S) {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : Continuous F) :
    coordFluctSet S F = ((S.erase i₀).sort (· ≤ ·)).foldr coordFluct (coordFluct i₀ F) := by
  let f₀ : C(EuclideanSpace ℝ (Fin d), ℝ) := ⟨F, hF⟩
  let fi₀ : C(EuclideanSpace ℝ (Fin d), ℝ) := ⟨coordFluct i₀ F, continuous_coordFluct i₀ hF⟩
  ext x
  have h1 := congrFun (foldr_eq_alg_prod coordFluct coordFluctAlg (fun _ _ _ ↦ rfl) S f₀) x
  rw [← coordFluctSet_def] at h1
  have h2 : coordOpApply (∏ i ∈ S, coordFluctAlg i) f₀ x =
      coordOpApply (∏ i ∈ S.erase i₀, coordFluctAlg i) fi₀ x := by
    rw [← Finset.prod_erase_mul S coordFluctAlg hi₀]; rfl
  exact h1.trans (h2.trans (congrFun (foldr_eq_alg_prod coordFluct coordFluctAlg
    (fun _ _ _ ↦ rfl) (S.erase i₀) fi₀) x).symm)

/-- **Multidimensional periodic oscillation bound on `[0, 1]ᵈ`.** For `d ≤ m`, every
`1`-periodic `Cᵐ` function `F : EuclideanSpace ℝ (Fin d) → ℝ` satisfies
`|F x - ∫_{[0,1]ᵈ} F| ≤ (2ᵈ - 1) ∫_{[0,1]ᵈ} ‖Dᵐ F‖` for every `x`. -/
theorem abs_eval_sub_integral_unitCube_le_of_periodic {d m : ℕ} (hm : d ≤ m)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hper : ∀ j x, F (x + EuclideanSpace.single j 1) = F x)
    (hF : ContDiff ℝ m F) (x : EuclideanSpace ℝ (Fin d)) :
    |F x - ∫ y in unitCube d, F y| ≤
      ((2 : ℝ) ^ d - 1) * ∫ y in unitCube d, ‖iteratedFDeriv ℝ m F y‖ := by
  rw [eval_sub_integral_unitCube_eq_sum hF.continuous x]
  have hterm : ∀ S ∈ Finset.univ.erase (∅ : Finset (Fin d)),
      |coordFluctSet S (coordAvgSet Sᶜ F) x| ≤ ∫ y in unitCube d, ‖iteratedFDeriv ℝ m F y‖ := by
    intro S hS
    obtain ⟨i₀, hi₀⟩ := Finset.nonempty_of_ne_empty (Finset.ne_of_mem_erase hS)
    set L := (S.erase i₀).sort (· ≤ ·)
    have hL_mem : ∀ j, j ∈ L ↔ j ∈ S.erase i₀ := fun _ ↦ Finset.mem_sort _
    have hL_len : L.length = S.card - 1 := by rw [Finset.length_sort, Finset.card_erase_of_mem hi₀]
    have hS_le : S.card ≤ d := by simpa using Finset.card_le_univ S
    have hS_pos : 1 ≤ S.card := Finset.card_pos.2 ⟨i₀, hi₀⟩
    set k : ℕ := m - L.length
    have hk_pos : 1 ≤ k := by omega
    have hLk : L.length + k = m := by omega
    obtain ⟨w, hw_len, hw⟩ := abs_foldr_coordFluct_periodic_le (T := Sᶜ) i₀
      (by simpa using hi₀) hk_pos (Finset.sort_nodup _ _)
      (fun h ↦ (Finset.notMem_erase i₀ S) ((hL_mem i₀).1 h))
      (fun j hj ↦ by simpa using Finset.mem_of_mem_erase ((hL_mem j).1 hj))
      (show ContDiff ℝ ((L.length + k : ℕ)) F by rwa [hLk]) hper
    rw [coordFluctSet_eq_foldr_erase hi₀ (continuous_coordAvgSet Sᶜ hF.continuous)]
    have hset_eq : insert i₀ (Sᶜ ∪ L.toFinset) = Finset.univ := by
      ext a; simp only [Finset.mem_insert, Finset.mem_union, List.mem_toFinset, hL_mem,
        Finset.mem_erase, Finset.mem_compl, Finset.mem_univ, iff_true]
      by_cases ha : a ∈ S
      · by_cases hai : a = i₀ <;> [exact Or.inl hai; exact Or.inr (Or.inr ⟨hai, ha⟩)]
      · exact Or.inr (Or.inl ha)
    have hw' : w.length = m := by rw [hw_len, hLk]
    have hcd_w : Continuous (TauCeti.coordinateDeriv w F) :=
      (hF.coordinateDeriv_of_le (m := 0) w (by rw [hw']; simp)).continuous
    have hle := hw x; rw [hset_eq, coordAvgSet_univ hcd_w.abs x] at hle
    refine hle.trans (setIntegral_mono_on
      (hcd_w.abs.continuousOn.integrableOn_compact (isCompact_unitCube d))
      ((hF.continuous_iteratedFDeriv le_rfl).norm.continuousOn.integrableOn_compact
        (isCompact_unitCube d))
      (measurableSet_unitCube d) fun y _ ↦ ?_)
    have hnorm := TauCeti.norm_coordinateDeriv_le w (by rwa [hw']) y
    rw [Real.norm_eq_abs] at hnorm; exact hnorm.trans (by rw [hw'])
  have hcard : (Finset.univ.erase (∅ : Finset (Fin d))).card = 2 ^ d - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_finset,
      Fintype.card_fin]
  calc |∑ S ∈ Finset.univ.erase (∅ : Finset (Fin d)), coordFluctSet S (coordAvgSet Sᶜ F) x|
      ≤ ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin d)), |coordFluctSet S (coordAvgSet Sᶜ F) x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _S ∈ Finset.univ.erase (∅ : Finset (Fin d)),
          ∫ y in unitCube d, ‖iteratedFDeriv ℝ m F y‖ := Finset.sum_le_sum hterm
    _ = ((2 : ℝ) ^ d - 1) * ∫ y in unitCube d, ‖iteratedFDeriv ℝ m F y‖ := by
        simp [hcard, Nat.cast_sub (Nat.one_le_pow d 2 (by norm_num))]

/-! ### Non-periodic unit-cube point evaluation bound -/

private theorem coordAvg_mono_on_Icc {d : ℕ} (i : Fin d) {F G : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : Continuous F) (hG : Continuous G) (x : EuclideanSpace ℝ (Fin d))
    (hFG : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      F (WithLp.toLp 2 (Function.update (WithLp.ofLp x) i t)) ≤
        G (WithLp.toLp 2 (Function.update (WithLp.ofLp x) i t))) :
    coordAvg i F x ≤ coordAvg i G x :=
  intervalIntegral.integral_mono_on zero_le_one
    (intervalIntegrable_coordSlice i x hF) (intervalIntegrable_coordSlice i x hG) hFG

private theorem update_mem_unitCube {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ unitCube d)
    (i : Fin d) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    WithLp.toLp 2 (Function.update (WithLp.ofLp x) i t) ∈ unitCube d :=
  mem_unitCube_iff.2 fun j ↦ by
    by_cases h : j = i
    · subst h; simpa using ht
    · simpa [h] using mem_unitCube_iff.1 hx j

private theorem abs_coordFluct_le_coordAvg_of_mem_unitCube {d : ℕ} (i : Fin d)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiff ℝ 1 F) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ unitCube d) :
    |coordFluct i F x| ≤
      coordAvg i (fun y ↦ |TauCeti.coordinateDeriv [i] F y|) x := by
  let φ : ℝ → ℝ := fun t ↦ F (coordZeroProj i x + t • EuclideanSpace.single i 1)
  have hφ_cd : ContDiff ℝ 1 φ := hF.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hbound := abs_sub_integral_zero_one_le_of_mem_Icc hφ_cd (mem_unitCube_iff.1 hx i)
  rw [show φ (x i) = F x by simp [φ, ← toLp_update_eq_coordZeroProj_add],
    show ∫ t in (0 : ℝ)..1, φ t = coordAvg i F x from by
      rw [coordAvg_def]; exact intervalIntegral.integral_congr fun t _ ↦ by
        simp [φ, toLp_update_eq_coordZeroProj_add]] at hbound
  refine hbound.trans_eq ?_; rw [coordAvg_def]
  exact intervalIntegral.integral_congr fun t _ ↦ by
    simp only [φ, ← toLp_update_eq_coordZeroProj_add]
    simpa using congrArg abs (iteratedDeriv_update_slice i F x 1 hF t)

private theorem abs_foldr_coordFluct_unitCube_le {d : ℕ} (T : Finset (Fin d)) :
    ∀ {L : List (Fin d)} (_ : L.Nodup) (_ : ∀ j ∈ L, j ∉ T)
      {G : EuclideanSpace ℝ (Fin d) → ℝ} (_ : ContDiff ℝ L.length G),
      ∃ w : List (Fin d), w.length = L.length ∧ ∀ x ∈ unitCube d,
        |(L.foldr coordFluct (coordAvgSet T G)) x| ≤
          coordAvgSet (T ∪ L.toFinset) (fun y ↦ |TauCeti.coordinateDeriv w G y|) x
  | [], _, _, G, hG => ⟨[], rfl, fun x _ ↦ by simpa using abs_coordAvgSet_le T hG.continuous x⟩
  | j :: L, hL_nd, hL_T, G, hG => by
      have hj_L : j ∉ L := (List.nodup_cons.1 hL_nd).1
      have hj_T : j ∉ T := hL_T j List.mem_cons_self
      have hG_len : ContDiff ℝ ((L.length + 1 : ℕ)) G := by simpa using hG
      have hG_d : ContDiff ℝ L.length (TauCeti.coordinateDeriv [j] G) :=
        hG_len.coordinateDeriv_of_le [j] (by norm_cast)
      have hG1 : ContDiff ℝ 1 G := hG.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _))
      let Ψ : EuclideanSpace ℝ (Fin d) → ℝ := L.foldr coordFluct (coordAvgSet T G)
      have hΨ_cd : ContDiff ℝ 1 Ψ := contDiff_foldr_coordFluct L (contDiff_coordAvgSet T hG1)
      have hΨ_deriv : TauCeti.coordinateDeriv [j] Ψ =
          L.foldr coordFluct (coordAvgSet T (TauCeti.coordinateDeriv [j] G)) := by
        dsimp [Ψ]; rw [coordinateDeriv_foldr_coordFluct hj_L (contDiff_coordAvgSet T hG1),
          coordinateDeriv_coordAvgSet T (fun l hl ↦ by
            simp only [List.mem_singleton] at hl; rwa [hl]) (by simpa using hG1)]
      obtain ⟨w', hw'_len, hw'⟩ := abs_foldr_coordFluct_unitCube_le T
        (List.nodup_cons.1 hL_nd).2 (fun l hl ↦ hL_T l (List.mem_cons_of_mem j hl)) hG_d
      refine ⟨w' ++ [j], by simp [hw'_len], fun x hx ↦ ?_⟩
      have hb1 := abs_coordFluct_le_coordAvg_of_mem_unitCube j hΨ_cd hx
      have hcd_w' : Continuous (TauCeti.coordinateDeriv (w' ++ [j]) G) := by
        rw [TauCeti.coordinateDeriv_append]
        exact (hG_d.coordinateDeriv_of_le (m := 0) w' (by simp [hw'_len])).continuous
      have hcd_Ψ : Continuous (TauCeti.coordinateDeriv [j] Ψ) :=
        (hΨ_cd.coordinateDeriv_of_le (m := 0) [j] (by simp)).continuous
      refine hb1.trans ((coordAvg_mono_on_Icc j hcd_Ψ.abs (continuous_coordAvgSet _ hcd_w'.abs) x
        fun t ht ↦ by
          rw [hΨ_deriv, TauCeti.coordinateDeriv_append]
          exact hw' _ (update_mem_unitCube hx j ht)).trans_eq ?_)
      rw [coordAvg_coordAvgSet_of_notMem (by simp [hj_T, hj_L]) hcd_w'.abs]
      congr 1; ext a; simp only [Finset.mem_insert, Finset.mem_union, List.toFinset_cons]; tauto

/-- **Unit-cube pointwise `W^{d,1}` trace bound**: for any `G ∈ Cᵈ(ℝᵈ)` and any `x ∈ [0, 1]ᵈ`,
`|G x| ≤ ∑ S : Finset (Fin d), ∫_{[0, 1]ᵈ} ‖D^{S.card} G‖`. -/
theorem abs_eval_le_sum_integral_unitCube {d : ℕ} {G : EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : ContDiff ℝ d G) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ unitCube d) :
    |G x| ≤ ∑ S : Finset (Fin d), ∫ z in unitCube d, ‖iteratedFDeriv ℝ S.card G z‖ := by
  have hid := eval_sub_integral_unitCube_eq_sum hG.continuous x
  have htri : |G x| ≤ |∫ y in unitCube d, G y| +
      ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin d)), |coordFluctSet S (coordAvgSet Sᶜ G) x| := by
    have h1 : G x = (∫ y in unitCube d, G y) +
        ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin d)), coordFluctSet S (coordAvgSet Sᶜ G) x := by
      linarith
    rw [h1]
    exact (abs_add_le _ _).trans (add_le_add_right (Finset.abs_sum_le_sum_abs _ _) _)
  have h_empty : |∫ y in unitCube d, G y| ≤
      ∫ z in unitCube d, ‖iteratedFDeriv ℝ (∅ : Finset (Fin d)).card G z‖ :=
    (abs_integral_le_integral_abs).trans_eq (setIntegral_congr_fun (measurableSet_unitCube d)
      fun z _ ↦ by rw [Finset.card_empty, norm_iteratedFDeriv_zero, Real.norm_eq_abs])
  have h_ne : ∀ S ∈ Finset.univ.erase (∅ : Finset (Fin d)),
      |coordFluctSet S (coordAvgSet Sᶜ G) x| ≤
        ∫ z in unitCube d, ‖iteratedFDeriv ℝ S.card G z‖ := fun S hS ↦ by
    set L := S.sort (· ≤ ·)
    have hL_len : L.length = S.card := Finset.length_sort _
    have hS_le : S.card ≤ d := by simpa using Finset.card_le_univ S
    have hGL : ContDiff ℝ L.length G := hG.of_le (by exact_mod_cast (show L.length ≤ d from
      hL_len ▸ hS_le))
    obtain ⟨w, hw_len, hw⟩ := abs_foldr_coordFluct_unitCube_le Sᶜ (Finset.sort_nodup _ _)
      (fun j hj ↦ by simpa using (Finset.mem_sort _).1 hj) hGL
    have hset : Sᶜ ∪ L.toFinset = Finset.univ := by ext a; simp [L]
    have hw' : w.length = S.card := hw_len.trans hL_len
    have hGw : ContDiff ℝ w.length G := by rw [hw']; exact hG.of_le (by exact_mod_cast hS_le)
    have hcd_w : Continuous (TauCeti.coordinateDeriv w G) :=
      (hGw.coordinateDeriv_of_le (m := 0) w (by simp)).continuous
    have hle := hw x hx
    change |coordFluctSet S (coordAvgSet Sᶜ G) x| ≤ _ at hle
    rw [hset, coordAvgSet_univ hcd_w.abs x] at hle
    refine hle.trans (setIntegral_mono_on
      (hcd_w.abs.continuousOn.integrableOn_compact (isCompact_unitCube d))
      (((hG.of_le (by exact_mod_cast hS_le)).continuous_iteratedFDeriv
        le_rfl).norm.continuousOn.integrableOn_compact (isCompact_unitCube d))
      (measurableSet_unitCube d) fun z _ ↦ ?_)
    have hnorm := TauCeti.norm_coordinateDeriv_le w hGw z
    rw [Real.norm_eq_abs] at hnorm; exact hnorm.trans (by rw [hw'])
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun S : Finset (Fin d) ↦ ∫ z in unitCube d, ‖iteratedFDeriv ℝ S.card G z‖)
    (Finset.mem_univ ∅)
  rw [← hsplit]
  exact htri.trans (add_le_add h_empty (Finset.sum_le_sum h_ne))

/-- Specialization of `abs_eval_le_sum_integral_unitCube` at `0 ∈ [0, 1]ᵈ`. -/
theorem abs_eval_zero_le_sum_integral_unitCube {d : ℕ} {G : EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : ContDiff ℝ d G) :
    |G 0| ≤ ∑ S : Finset (Fin d), ∫ z in unitCube d, ‖iteratedFDeriv ℝ S.card G z‖ :=
  abs_eval_le_sum_integral_unitCube hG (mem_unitCube_iff.2 fun _ ↦ ⟨le_rfl, zero_le_one⟩)

end Quadrature

end
