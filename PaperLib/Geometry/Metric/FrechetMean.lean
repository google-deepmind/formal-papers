module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.MeasureTheory.Measure.FrechetMean.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-Sample Fréchet Means in Metric and Inner Product Spaces

This module develops metric-geometry infrastructure for finite-sample Fréchet energies and Fréchet
means on pseudometric, metric, and real inner product spaces, together with the bridge to
`TauCeti.IsFrechetBarycenter 2` for finite empirical measures.

Given a sample `f : ι → X` indexed by a finite set `s : Finset ι`, the finite-sample Fréchet energy
is
$$\mathcal{F}_{f, s}(x) = \sum_{u \in s} d(x, f(u))^2.$$
A point `m : X` is a finite-sample Fréchet mean (`PaperLib.Metric.IsFiniteFrechetMean`) if it
globally minimizes `frechetEnergy f s`. When the minimizer is unique
(`PaperLib.Metric.HasUniqueFrechetMean`), `PaperLib.Metric.finiteFrechetMean` selects it via
classical choice.

## Main definitions

- `PaperLib.Metric.frechetEnergy`: finite-sample quadratic Fréchet energy on a pseudometric space.
- `PaperLib.Metric.IsFiniteFrechetMean`, `PaperLib.Metric.HasUniqueFrechetMean`,
  `PaperLib.Metric.finiteFrechetMean`: finite-sample Fréchet mean predicate, uniqueness predicate,
  and totalized selector.

## Main results

- `PaperLib.Metric.frechetEnergy_def`, `PaperLib.Metric.frechetEnergy_empty`,
  `PaperLib.Metric.frechetEnergy_singleton`, `PaperLib.Metric.frechetEnergy_nonneg`,
  `PaperLib.Metric.frechetEnergy_congr`: basic properties of the finite-sample Fréchet energy.
- `PaperLib.Metric.isFiniteFrechetMean_iff`, `PaperLib.Metric.hasUniqueFrechetMean_def`,
  `PaperLib.Metric.finiteFrechetMean_def`, `PaperLib.Metric.isFiniteFrechetMean_finiteFrechetMean`,
  `PaperLib.Metric.finiteFrechetMean_eq_of_isFiniteFrechetMean`,
  `PaperLib.Metric.hasUniqueFrechetMean_congr`, `PaperLib.Metric.finiteFrechetMean_congr`:
  selector and congruence API.
- `PaperLib.Metric.isFiniteFrechetMean_const`, `PaperLib.Metric.isFiniteFrechetMean_const_iff`,
  `PaperLib.Metric.hasUniqueFrechetMean_const`, `PaperLib.Metric.finiteFrechetMean_const`,
  `PaperLib.Metric.hasUniqueFrechetMean_singleton`, `PaperLib.Metric.finiteFrechetMean_singleton`:
  constant-sample and singleton Fréchet mean characterizations on a metric space.
- `PaperLib.Metric.isFiniteFrechetMean_pair_of_unique_midpoint`,
  `PaperLib.Metric.hasUniqueFrechetMean_pair_of_unique_midpoint`,
  `PaperLib.Metric.finiteFrechetMean_pair_of_unique_midpoint`: two-point unique metric midpoint
  theorems.
- `PaperLib.Metric.isFiniteFrechetMean_iff_isFrechetBarycenter_two`: equivalence between
  finite-sample Fréchet means and quadratic Fréchet barycenters of the empirical Dirac sum
  `∑ u ∈ s, Measure.dirac (f u)`.
- `PaperLib.Metric.frechetEnergy_innerProductSpace_eq_add`,
  `PaperLib.Metric.isFiniteFrechetMean_innerProductSpace_iff`,
  `PaperLib.Metric.hasUniqueFrechetMean_innerProductSpace`,
  `PaperLib.Metric.finiteFrechetMean_innerProductSpace`: exact quadratic decomposition and
  uniqueness of the arithmetic average in any real inner product space.
- `PaperLib.Metric.not_hasUniqueFrechetMean_empty`,
  `PaperLib.Metric.finiteFrechetMean_euclideanFin2_threePoints`: sharpness for the empty sample on
  any nontrivial metric space and a concrete three-point witness in `EuclideanSpace ℝ (Fin 2)`.

## References

- H. Karcher, *Riemannian center of mass and mollifier smoothing*, Comm. Pure Appl. Math. 30
  (1977), 509–541, DOI:10.1002/cpa.3160300502.
- W. S. Kendall, *Probability, Convexity, and Harmonic Maps with Small Image I: Uniqueness and
  Fine Existence*, Proc. London Math. Soc. (3) 61 (1990), 371–406, DOI:10.1112/plms/s3-61.2.371.
- K.-T. Sturm, *Probability measures on metric spaces of nonpositive curvature*, Contemp. Math.
  338 (2003), 357–390, DOI:10.1090/conm/338/06080.
- M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Springer, 1999,
  DOI:10.1007/978-3-662-12494-9.
* Jo Andersson Stokke, Ronny Bergmann, Martin Hanik, Christoph von Tycowicz, *p-Laplacians for
  Manifold-valued Hypergraphs*, arXiv:2507.10335 (2025) (source licensed under CC BY 4.0).
-/

public noncomputable section

open TauCeti

namespace PaperLib.Metric

/-! ### Finite-sample Fréchet energy and selector API -/

section PseudoMetric

variable {ι X : Type*} [PseudoMetricSpace X]

/-- The finite-sample quadratic Fréchet energy `∑ u ∈ s, dist x (f u) ^ 2` of a point `x` relative
to the finite family `(f u)_{u ∈ s}`. -/
def frechetEnergy (f : ι → X) (s : Finset ι) (x : X) : ℝ :=
  ∑ u ∈ s, dist x (f u) ^ 2

/-- Definitional unfolding of `PaperLib.Metric.frechetEnergy`. -/
theorem frechetEnergy_def (f : ι → X) (s : Finset ι) (x : X) :
    frechetEnergy f s x = ∑ u ∈ s, dist x (f u) ^ 2 := by
  rw [frechetEnergy]

/-- The finite-sample Fréchet energy of an empty sample vanishes. -/
@[simp, grind =]
theorem frechetEnergy_empty (f : ι → X) (x : X) :
    frechetEnergy f ∅ x = 0 := by
  simp [frechetEnergy_def]

/-- The finite-sample Fréchet energy of a singleton sample `{u}` is `dist x (f u) ^ 2`. -/
@[simp, grind =]
theorem frechetEnergy_singleton (f : ι → X) (u : ι) (x : X) :
    frechetEnergy f {u} x = dist x (f u) ^ 2 := by
  simp [frechetEnergy_def]

/-- The finite-sample Fréchet energy is everywhere nonnegative. -/
theorem frechetEnergy_nonneg (f : ι → X) (s : Finset ι) (x : X) :
    0 ≤ frechetEnergy f s x := by
  rw [frechetEnergy_def]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Finite-sample Fréchet energies agree for sample maps that coincide on `s`. -/
theorem frechetEnergy_congr {f g : ι → X} {s : Finset ι} (h : ∀ u ∈ s, f u = g u) (x : X) :
    frechetEnergy f s x = frechetEnergy g s x := by
  rw [frechetEnergy_def, frechetEnergy_def]
  exact Finset.sum_congr rfl fun u hu ↦ by rw [h u hu]

/-- A point `m` is a finite-sample Fréchet mean of `(f u)_{u ∈ s}` if it globally minimizes
`PaperLib.Metric.frechetEnergy f s`. -/
def IsFiniteFrechetMean (f : ι → X) (s : Finset ι) (m : X) : Prop :=
  ∀ x : X, frechetEnergy f s m ≤ frechetEnergy f s x

/-- Defining characterization of `PaperLib.Metric.IsFiniteFrechetMean`. -/
theorem isFiniteFrechetMean_iff (f : ι → X) (s : Finset ι) (m : X) :
    IsFiniteFrechetMean f s m ↔ ∀ x : X, frechetEnergy f s m ≤ frechetEnergy f s x :=
  Iff.rfl

/-- Predicate stating that `(f u)_{u ∈ s}` admits a unique finite-sample Fréchet mean. -/
def HasUniqueFrechetMean (f : ι → X) (s : Finset ι) : Prop :=
  ∃! m : X, IsFiniteFrechetMean f s m

/-- Definitional unfolding of `PaperLib.Metric.HasUniqueFrechetMean`. -/
theorem hasUniqueFrechetMean_def (f : ι → X) (s : Finset ι) :
    HasUniqueFrechetMean f s ↔ ∃! m : X, IsFiniteFrechetMean f s m :=
  Iff.rfl

/-- Totalized selector for the unique finite-sample Fréchet mean of `(f u)_{u ∈ s}`, returning
`Classical.arbitrary X` when the Fréchet mean does not exist or is not unique. -/
def finiteFrechetMean [Nonempty X] (f : ι → X) (s : Finset ι) : X := by
  classical
  exact if h : HasUniqueFrechetMean f s then
    ((hasUniqueFrechetMean_def f s).mp h).choose
  else Classical.arbitrary X

/-- Definitional unfolding of `PaperLib.Metric.finiteFrechetMean`. -/
theorem finiteFrechetMean_def [Nonempty X] (f : ι → X) (s : Finset ι) :
    finiteFrechetMean f s =
      by classical exact if h : HasUniqueFrechetMean f s then
        ((hasUniqueFrechetMean_def f s).mp h).choose
      else Classical.arbitrary X := by
  rw [finiteFrechetMean]

/-- When `(f u)_{u ∈ s}` has a unique finite-sample Fréchet mean,
`PaperLib.Metric.finiteFrechetMean f s` is a finite-sample Fréchet mean. -/
theorem isFiniteFrechetMean_finiteFrechetMean [Nonempty X] {f : ι → X} {s : Finset ι}
    (h : HasUniqueFrechetMean f s) :
    IsFiniteFrechetMean f s (finiteFrechetMean f s) := by
  classical
  rw [finiteFrechetMean_def, dite_eq_left h]
  exact ((hasUniqueFrechetMean_def f s).mp h).choose_spec.1

/-- When `(f u)_{u ∈ s}` has a unique finite-sample Fréchet mean, every finite-sample Fréchet mean
`m` equals `PaperLib.Metric.finiteFrechetMean f s`. -/
theorem finiteFrechetMean_eq_of_isFiniteFrechetMean [Nonempty X] {f : ι → X} {s : Finset ι}
    (h : HasUniqueFrechetMean f s) {m : X} (hm : IsFiniteFrechetMean f s m) :
    finiteFrechetMean f s = m := by
  classical
  rw [finiteFrechetMean_def, dite_eq_left h]
  exact (((hasUniqueFrechetMean_def f s).mp h).choose_spec.2 m hm).symm

/-- Existence and uniqueness of the finite-sample Fréchet mean depend only on the values of `f` on
`s`. -/
theorem hasUniqueFrechetMean_congr {f g : ι → X} {s : Finset ι} (h : ∀ u ∈ s, f u = g u) :
    HasUniqueFrechetMean f s ↔ HasUniqueFrechetMean g s := by
  have hiff : ∀ m : X, IsFiniteFrechetMean f s m ↔ IsFiniteFrechetMean g s m := fun m ↦ by
    simp only [isFiniteFrechetMean_iff, frechetEnergy_congr h]
  simp only [hasUniqueFrechetMean_def]
  exact existsUnique_congr hiff

/-- The totalized finite-sample Fréchet mean depends only on the values of `f` on `s`. -/
theorem finiteFrechetMean_congr [Nonempty X] {f g : ι → X} {s : Finset ι}
    (h : ∀ u ∈ s, f u = g u) :
    finiteFrechetMean f s = finiteFrechetMean g s := by
  classical
  by_cases hf : HasUniqueFrechetMean f s
  · have hg : HasUniqueFrechetMean g s := (hasUniqueFrechetMean_congr h).mp hf
    have hmg : IsFiniteFrechetMean g s (finiteFrechetMean f s) := by
      rw [isFiniteFrechetMean_iff]
      intro x
      rw [← frechetEnergy_congr h, ← frechetEnergy_congr h]
      exact (isFiniteFrechetMean_iff f s _).mp (isFiniteFrechetMean_finiteFrechetMean hf) x
    exact (finiteFrechetMean_eq_of_isFiniteFrechetMean hg hmg).symm
  · have hg : ¬ HasUniqueFrechetMean g s := mt (hasUniqueFrechetMean_congr h).mpr hf
    rw [finiteFrechetMean_def, finiteFrechetMean_def, dite_eq_right hf, dite_eq_right hg]

end PseudoMetric

/-! ### Constant samples, singletons, and two-point metric midpoints -/

section Metric

variable {ι X : Type*} [MetricSpace X]

/-- In a metric space, the common value `c` is a finite-sample Fréchet mean of a constant sample on
any nonempty finite set `s`. -/
theorem isFiniteFrechetMean_const {f : ι → X} {s : Finset ι} {c : X}
    (hs : s.Nonempty) (hc : ∀ u ∈ s, f u = c) :
    IsFiniteFrechetMean f s c := by
  obtain ⟨u₀, hu₀⟩ := hs
  rw [isFiniteFrechetMean_iff]
  intro x
  have hzero : frechetEnergy f s (f u₀) = 0 := by
    rw [frechetEnergy_def]
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    rw [hc u₀ hu₀, hc u hu, dist_self, sq, mul_zero]
  rw [← hc u₀ hu₀, hzero]
  exact frechetEnergy_nonneg f s x

/-- In a metric space, the finite-sample Fréchet means of a constant sample with value `c` on a
nonempty finite set `s` are precisely `c`. -/
theorem isFiniteFrechetMean_const_iff {f : ι → X} {s : Finset ι} {c : X}
    (hs : s.Nonempty) (hc : ∀ u ∈ s, f u = c) (m : X) :
    IsFiniteFrechetMean f s m ↔ m = c := by
  constructor
  · intro hm
    have hle : frechetEnergy f s m ≤ frechetEnergy f s c :=
      (isFiniteFrechetMean_iff f s m).mp hm c
    have hzero : frechetEnergy f s c = 0 := by
      rw [frechetEnergy_def]
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      rw [hc u hu, dist_self, sq, mul_zero]
    rw [hzero, frechetEnergy_def] at hle
    have hsum0 : ∑ u ∈ s, dist m (f u) ^ 2 = 0 :=
      le_antisymm hle (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    obtain ⟨u₀, hu₀⟩ := hs
    have hu₀_sq : dist m (f u₀) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 u₀ hu₀
    have hdist0 : dist m c = 0 := by
      rw [← hc u₀ hu₀]
      exact sq_eq_zero_iff.mp hu₀_sq
    exact dist_eq_zero.mp hdist0
  · rintro rfl
    exact isFiniteFrechetMean_const hs hc

/-- In a metric space, a constant sample on a nonempty finite set has a unique finite-sample Fréchet
mean. -/
theorem hasUniqueFrechetMean_const {f : ι → X} {s : Finset ι} {c : X}
    (hs : s.Nonempty) (hc : ∀ u ∈ s, f u = c) :
    HasUniqueFrechetMean f s := by
  rw [hasUniqueFrechetMean_def]
  exact ⟨c, isFiniteFrechetMean_const hs hc,
    fun m hm ↦ (isFiniteFrechetMean_const_iff hs hc m).mp hm⟩

/-- In a metric space, the finite-sample Fréchet mean of a constant sample on a nonempty finite set
equals the constant value. -/
theorem finiteFrechetMean_const [Nonempty X] {f : ι → X} {s : Finset ι} {c : X}
    (hs : s.Nonempty) (hc : ∀ u ∈ s, f u = c) :
    finiteFrechetMean f s = c :=
  finiteFrechetMean_eq_of_isFiniteFrechetMean (hasUniqueFrechetMean_const hs hc)
    (isFiniteFrechetMean_const hs hc)

/-- In a metric space, every singleton sample `{u}` has a unique finite-sample Fréchet mean. -/
theorem hasUniqueFrechetMean_singleton (f : ι → X) (u : ι) :
    HasUniqueFrechetMean f {u} :=
  hasUniqueFrechetMean_const (Finset.singleton_nonempty u) fun _ hv ↦ by
    rw [Finset.mem_singleton.mp hv]

/-- In a metric space, the finite-sample Fréchet mean of a singleton sample `{u}` is `f u`. -/
@[simp, grind =]
theorem finiteFrechetMean_singleton [Nonempty X] (f : ι → X) (u : ι) :
    finiteFrechetMean f {u} = f u :=
  finiteFrechetMean_const (Finset.singleton_nonempty u) fun _ hv ↦ by
    rw [Finset.mem_singleton.mp hv]

/-- In a metric space, if `a ≠ b` and `m` is the unique metric midpoint of `f a` and `f b`, then
the finite-sample Fréchet means of `{a, b}` are precisely `m`. -/
theorem isFiniteFrechetMean_pair_of_unique_midpoint [DecidableEq ι] {f : ι → X} {a b : ι}
    (hab : a ≠ b) {m : X}
    (hmid : ∀ x : X,
      (dist x (f a) = dist (f a) (f b) / 2 ∧ dist x (f b) = dist (f a) (f b) / 2) ↔ x = m)
    (x : X) :
    IsFiniteFrechetMean f {a, b} x ↔ x = m := by
  have hm_dist : dist m (f a) = dist (f a) (f b) / 2 ∧ dist m (f b) = dist (f a) (f b) / 2 :=
    (hmid m).mpr rfl
  have henergy : ∀ y : X, frechetEnergy f {a, b} y = dist y (f a) ^ 2 + dist y (f b) ^ 2 := by
    intro y
    rw [frechetEnergy_def, Finset.sum_pair hab]
  have hm_energy : frechetEnergy f {a, b} m = dist (f a) (f b) ^ 2 / 2 := by
    rw [henergy, hm_dist.1, hm_dist.2]
    ring
  have hlower : ∀ y : X, dist (f a) (f b) ^ 2 / 2 ≤ frechetEnergy f {a, b} y := by
    intro y
    rw [henergy]
    have htri : dist (f a) (f b) ≤ dist y (f a) + dist y (f b) := by
      rw [dist_comm y (f a)]
      exact dist_triangle (f a) y (f b)
    have hsq : dist (f a) (f b) ^ 2 ≤ (dist y (f a) + dist y (f b)) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg htri 2
    nlinarith [sq_nonneg (dist y (f a) - dist y (f b))]
  constructor
  · intro hx
    have hle : frechetEnergy f {a, b} x ≤ frechetEnergy f {a, b} m :=
      (isFiniteFrechetMean_iff f {a, b} x).mp hx m
    rw [henergy, hm_energy] at hle
    have htri : dist (f a) (f b) ≤ dist x (f a) + dist x (f b) := by
      rw [dist_comm x (f a)]
      exact dist_triangle (f a) x (f b)
    have hsq : dist (f a) (f b) ^ 2 ≤ (dist x (f a) + dist x (f b)) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg htri 2
    have hdiff0 : (dist x (f a) - dist x (f b)) ^ 2 = 0 := by nlinarith
    have heq : dist x (f a) = dist x (f b) := sub_eq_zero.mp (sq_eq_zero_iff.mp hdiff0)
    have hsum_le : dist x (f a) + dist x (f b) ≤ dist (f a) (f b) := by
      have hsq_le : (dist x (f a) + dist x (f b)) ^ 2 ≤ dist (f a) (f b) ^ 2 := by nlinarith
      nlinarith [dist_nonneg (x := f a) (y := f b), dist_nonneg (x := x) (y := f a),
        dist_nonneg (x := x) (y := f b)]
    have hsum_eq : dist x (f a) + dist x (f b) = dist (f a) (f b) := le_antisymm hsum_le htri
    exact (hmid x).mp ⟨by linarith, by linarith⟩
  · rintro rfl
    rw [isFiniteFrechetMean_iff]
    intro y
    rw [hm_energy]
    exact hlower y

/-- In a metric space, a two-point sample `{a, b}` with `a ≠ b` admitting a unique metric midpoint
has a unique finite-sample Fréchet mean. -/
theorem hasUniqueFrechetMean_pair_of_unique_midpoint [DecidableEq ι] {f : ι → X} {a b : ι}
    (hab : a ≠ b) {m : X}
    (hmid : ∀ x : X,
      (dist x (f a) = dist (f a) (f b) / 2 ∧ dist x (f b) = dist (f a) (f b) / 2) ↔ x = m) :
    HasUniqueFrechetMean f {a, b} := by
  rw [hasUniqueFrechetMean_def]
  exact ⟨m, (isFiniteFrechetMean_pair_of_unique_midpoint hab hmid m).mpr rfl,
    fun x hx ↦ (isFiniteFrechetMean_pair_of_unique_midpoint hab hmid x).mp hx⟩

/-- In a metric space, the finite-sample Fréchet mean of a two-point sample `{a, b}` with `a ≠ b`
admitting a unique metric midpoint `m` equals `m`. -/
theorem finiteFrechetMean_pair_of_unique_midpoint [DecidableEq ι] [Nonempty X] {f : ι → X}
    {a b : ι} (hab : a ≠ b) {m : X}
    (hmid : ∀ x : X,
      (dist x (f a) = dist (f a) (f b) / 2 ∧ dist x (f b) = dist (f a) (f b) / 2) ↔ x = m) :
    finiteFrechetMean f {a, b} = m :=
  finiteFrechetMean_eq_of_isFiniteFrechetMean
    (hasUniqueFrechetMean_pair_of_unique_midpoint hab hmid)
    ((isFiniteFrechetMean_pair_of_unique_midpoint hab hmid m).mpr rfl)

end Metric

/-! ### Bridge to `TauCeti.IsFrechetBarycenter 2` -/

section EmpiricalBridge

variable {ι X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- The quadratic Fréchet power functional of the finite empirical Dirac sum
`∑ u ∈ s, Measure.dirac (f u)` equals `ENNReal.ofReal (frechetEnergy f s x)`. -/
private theorem frechetPower_two_sum_dirac (f : ι → X) (s : Finset ι) (x : X) :
    frechetPower 2 (∑ u ∈ s, MeasureTheory.Measure.dirac (f u)) x =
      ENNReal.ofReal (frechetEnergy f s x) := by
  have hsum :
      (∑ u ∈ s, MeasureTheory.Measure.dirac (f u)) =
        ∑ u ∈ s, (1 : ENNReal) • MeasureTheory.Measure.dirac (f u) := by
    simp
  rw [hsum, frechetPower_sum_smul_dirac, frechetEnergy_def]
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have h2 : (2 : ENNReal).toReal = (2 : ℝ) := by norm_num
  rw [one_smul, h2, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by norm_num)]
  simp

/-- A point `m` is a finite-sample Fréchet mean of `(f u)_{u ∈ s}` if and only if it is a
quadratic Fréchet barycenter (`TauCeti.IsFrechetBarycenter 2`) of the finite empirical measure
`∑ u ∈ s, Measure.dirac (f u)`. -/
theorem isFiniteFrechetMean_iff_isFrechetBarycenter_two (f : ι → X) (s : Finset ι) (m : X) :
    IsFiniteFrechetMean f s m ↔
      IsFrechetBarycenter 2 (∑ u ∈ s, MeasureTheory.Measure.dirac (f u)) m := by
  have hp₀ : (2 : ENNReal) ≠ 0 := by norm_num
  have hp_top : (2 : ENNReal) ≠ ⊤ := ENNReal.ofNat_ne_top
  have hm : ∀ z : X,
      AEMeasurable (fun y ↦ edist z y) (∑ u ∈ s, MeasureTheory.Measure.dirac (f u)) := fun _ ↦
    (continuous_const.edist continuous_id).measurable.aemeasurable
  have hR : frechetRadius 2 (∑ u ∈ s, MeasureTheory.Measure.dirac (f u)) m ≠ ⊤ := by
    intro htop
    have hpow := frechetRadius_rpow_eq_frechetPower hp₀ hp_top (hm m)
    rw [htop, ENNReal.top_rpow_of_pos (ENNReal.toReal_pos hp₀ hp_top),
      frechetPower_two_sum_dirac] at hpow
    exact ENNReal.ofReal_ne_top hpow.symm
  rw [isFrechetBarycenter_iff_forall_frechetPower_le hp₀ hp_top hm, and_iff_right hR,
    isFiniteFrechetMean_iff]
  refine forall_congr' fun x ↦ ?_
  rw [frechetPower_two_sum_dirac, frechetPower_two_sum_dirac,
    ENNReal.ofReal_le_ofReal_iff (frechetEnergy_nonneg f s x)]

end EmpiricalBridge

/-! ### Real inner product spaces -/

section InnerProduct

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- In any real inner product space, the finite-sample Fréchet energy decomposes orthogonally around
the arithmetic average `(s.card : ℝ)⁻¹ • ∑ u ∈ s, f u`. -/
theorem frechetEnergy_innerProductSpace_eq_add {ι : Type*} (f : ι → F) {s : Finset ι}
    (hs : s.Nonempty) (x : F) :
    frechetEnergy f s x =
      (s.card : ℝ) * ‖x - (s.card : ℝ)⁻¹ • ∑ u ∈ s, f u‖ ^ 2 +
        frechetEnergy f s ((s.card : ℝ)⁻¹ • ∑ u ∈ s, f u) := by
  set m : F := (s.card : ℝ)⁻¹ • ∑ u ∈ s, f u
  have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_ne_zero
  have hsum_diff : ∑ u ∈ s, (m - f u) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      mul_inv_cancel₀ hcard, one_smul, sub_self]
  have hterm : ∀ u ∈ s,
      dist x (f u) ^ 2 =
        ‖x - m‖ ^ 2 + 2 * inner ℝ (x - m) (m - f u) + dist m (f u) ^ 2 := by
    intro u _
    rw [dist_eq_norm, dist_eq_norm]
    have hsplit : x - f u = (x - m) + (m - f u) := by abel
    rw [hsplit, norm_add_sq_real]
  rw [frechetEnergy_def, frechetEnergy_def, Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← inner_sum,
    hsum_diff, inner_zero_right, mul_zero, add_zero]

/-- In any real inner product space, the finite-sample Fréchet means of a nonempty finite sample are
precisely its arithmetic average `(s.card : ℝ)⁻¹ • ∑ u ∈ s, f u`. -/
theorem isFiniteFrechetMean_innerProductSpace_iff {ι : Type*} (f : ι → F) {s : Finset ι}
    (hs : s.Nonempty) (x : F) :
    IsFiniteFrechetMean f s x ↔ x = (s.card : ℝ)⁻¹ • ∑ u ∈ s, f u := by
  set m : F := (s.card : ℝ)⁻¹ • ∑ u ∈ s, f u
  have hcard_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  constructor
  · intro hx
    have hle : frechetEnergy f s x ≤ frechetEnergy f s m :=
      (isFiniteFrechetMean_iff f s x).mp hx m
    rw [frechetEnergy_innerProductSpace_eq_add f hs x] at hle
    have hmul_le : (s.card : ℝ) * ‖x - m‖ ^ 2 ≤ 0 := by linarith
    have hsq_le : ‖x - m‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hmul_le hcard_pos
    have hnorm0 : ‖x - m‖ = 0 := sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg _))
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  · rintro rfl
    rw [isFiniteFrechetMean_iff]
    intro y
    rw [frechetEnergy_innerProductSpace_eq_add f hs y]
    have hnonneg : 0 ≤ (s.card : ℝ) * ‖y - m‖ ^ 2 := by positivity
    linarith

/-- In any real inner product space, every nonempty finite sample has a unique finite-sample
Fréchet mean. -/
theorem hasUniqueFrechetMean_innerProductSpace {ι : Type*} (f : ι → F) {s : Finset ι}
    (hs : s.Nonempty) :
    HasUniqueFrechetMean f s := by
  rw [hasUniqueFrechetMean_def]
  exact ⟨(s.card : ℝ)⁻¹ • ∑ u ∈ s, f u,
    (isFiniteFrechetMean_innerProductSpace_iff f hs _).mpr rfl,
    fun x hx ↦ (isFiniteFrechetMean_innerProductSpace_iff f hs x).mp hx⟩

/-- In any real inner product space, the finite-sample Fréchet mean of a nonempty finite sample
equals its arithmetic average `(s.card : ℝ)⁻¹ • ∑ u ∈ s, f u`. -/
@[simp, grind =]
theorem finiteFrechetMean_innerProductSpace {ι : Type*} (f : ι → F) {s : Finset ι}
    (hs : s.Nonempty) :
    finiteFrechetMean f s = (s.card : ℝ)⁻¹ • ∑ u ∈ s, f u :=
  finiteFrechetMean_eq_of_isFiniteFrechetMean
    (hasUniqueFrechetMean_innerProductSpace f hs)
    ((isFiniteFrechetMean_innerProductSpace_iff f hs _).mpr rfl)

end InnerProduct

/-! ### Sharpness and concrete Euclidean witness -/

section SharpnessAndWitnesses

/-- Sharpness of the nonemptiness hypothesis: on any nontrivial metric space, the empty sample
never admits a unique finite-sample Fréchet mean because every point has zero energy. -/
theorem not_hasUniqueFrechetMean_empty {ι X : Type*} [MetricSpace X] [Nontrivial X] (f : ι → X) :
    ¬ HasUniqueFrechetMean f ∅ := by
  rw [hasUniqueFrechetMean_def]
  rintro ⟨m, -, huniq⟩
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  have he : ∀ z : X, IsFiniteFrechetMean f ∅ z := fun z ↦ by
    rw [isFiniteFrechetMean_iff]
    intro w
    simp
  exact hxy ((huniq x (he x)).trans (huniq y (he y)).symm)

/-- Concrete witness in `EuclideanSpace ℝ (Fin 2)`: the finite-sample Fréchet mean of the three
points `(0, 0)`, `(3, 0)`, and `(0, 3)` is `(1, 1)`. -/
theorem finiteFrechetMean_euclideanFin2_threePoints :
    finiteFrechetMean
        (fun i : Fin 3 ↦
          (WithLp.toLp 2 (match i with
            | 0 => ![0, 0]
            | 1 => ![(3 : ℝ), 0]
            | 2 => ![0, (3 : ℝ)]) : EuclideanSpace ℝ (Fin 2)))
        (Finset.univ : Finset (Fin 3)) =
      (WithLp.toLp 2 ![(1 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) := by
  rw [finiteFrechetMean_innerProductSpace _ Finset.univ_nonempty]
  ext j
  fin_cases j <;> simp [Fin.sum_univ_three]

end SharpnessAndWitnesses

end PaperLib.Metric

end
