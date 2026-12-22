module

public import PaperLib.Geometry.Metric.FermatSteiner.Basic

/-!
# The Fermat--Steiner Problem in Metric Spaces and Compact Hyperspaces

Formulation and structural existence theory for the Fermat--Steiner problem in general
pseudometric spaces and in the Hausdorff hyperspace `TopologicalSpace.NonemptyCompacts X`:

- **General metric Fermat--Steiner problem**: total distance functional
  `PaperLib.Metric.fermatSteinerSum`, optimal value `PaperLib.Metric.fermatSteinerInf`, solution set
  `PaperLib.Metric.fermatSteinerSet` ($\Sigma(A)$), solution-vector set
  `PaperLib.Metric.fermatSteinerVecs` ($\Omega(A)$), and fixed-distance solution classes
  `PaperLib.Metric.fermatSteinerClass` ($\Sigma_d(A)$), together with Lipschitz continuity and
  closedness.
- **Proper-space existence**: compactness and nonemptiness of `PaperLib.Metric.fermatSteinerSet`
  and nonemptiness of `PaperLib.Metric.fermatSteinerVecs` in proper pseudometric spaces.
- **Maximal Steiner compact**: for a boundary `A : ι → TopologicalSpace.NonemptyCompacts X` in a
  proper metric space and `d ∈ PaperLib.Metric.fermatSteinerVecs A`, the intersection
  `PaperLib.Metric.maxSteinerCompact A d = ⋂ i, Metric.cthickening (d i) (A i)` (bundled as
  `PaperLib.Metric.maxSteinerCompactHC`) is the inclusion-greatest element of
  `PaperLib.Metric.fermatSteinerClass A d`, and preserves convexity of the boundary compacts.

## Main definitions

* `PaperLib.Metric.fermatSteinerSum`: total distance functional $y \mapsto \sum_i d(A_i, y)$.
* `PaperLib.Metric.fermatSteinerInf`: optimal Fermat--Steiner value
  $\inf_{y \in Y} \sum_i d(A_i, y)$.
* `PaperLib.Metric.fermatSteinerSet`: solution set $\Sigma(A)$ of global minimizers of
  `PaperLib.Metric.fermatSteinerSum A`.
* `PaperLib.Metric.fermatSteinerVecs`: set $\Omega(A)$ of distance vectors realized by solutions in
  `PaperLib.Metric.fermatSteinerSet A`.
* `PaperLib.Metric.fermatSteinerClass`: solution class $\Sigma_d(A)$ realizing a prescribed
  distance vector `d`.
* `PaperLib.Metric.maxSteinerCompact`: intersection $\bigcap_i B_{d_i}(A_i)$ of closed thickenings.
* `PaperLib.Metric.maxSteinerCompactHC`: `PaperLib.Metric.maxSteinerCompact A d` bundled in
  `TopologicalSpace.NonemptyCompacts X`.

## Main results

* `PaperLib.Metric.lipschitz_fermatSteinerSum`, `PaperLib.Metric.continuous_fermatSteinerSum`,
  `PaperLib.Metric.isClosed_fermatSteinerSet`, `PaperLib.Metric.isClosed_fermatSteinerClass`:
  Lipschitz continuity and closedness of solution sets and classes.
* `PaperLib.Metric.isCompact_fermatSteinerSet`, `PaperLib.Metric.nonempty_fermatSteinerSet`,
  `PaperLib.Metric.nonempty_fermatSteinerVecs`: compactness and existence of solutions in proper
  pseudometric spaces.
* `PaperLib.Metric.isCompact_maxSteinerCompact`, `PaperLib.Metric.convex_maxSteinerCompact`,
  `PaperLib.Metric.maxSteinerCompactHC_mem_fermatSteinerClass`,
  `PaperLib.Metric.isGreatest_fermatSteinerClass`: compactness, convexity preservation, and
  inclusion-maximality of `PaperLib.Metric.maxSteinerCompactHC`.
* `PaperLib.Metric.fermatSteinerSet_nonemptyCompacts_nonempty`,
  `PaperLib.Metric.fermatSteinerVecs_nonemptyCompacts_nonempty`: existence of Steiner compacts and
  solution vectors in `TopologicalSpace.NonemptyCompacts X` over a proper metric space.

## References

* Shay Gueron and Ran Tessler, *The Fermat-Steiner Problem*, The American Mathematical Monthly,
  2002, DOI: 10.1080/00029890.2002.11919871.
* H. Martini, K. J. Swanepoel, and G. Weiss, *The Fermat–Torricelli Problem in Normed Planes and
  Spaces*, Journal of Optimization Theory and Applications, 2002,
  DOI: 10.1023/a:1020884004689.
* Vladimir Boltyanski, Horst Martini, and Petru S. Soltan, *Excursions into Combinatorial Geometry*,
  Springer, 1997, DOI: 10.1007/978-3-642-59237-9.
* Harold W. Kuhn, *A note on Fermat's problem*, Mathematical Programming, 1973,
  DOI: 10.1007/bf01584648.
* A. Kh. Galstyan, *Boundary stability in the Fermat--Steiner problem in hyperspaces over
  finite-dimensional normed spaces*, arXiv:2212.01881 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology PaperLib.TopologicalSpace.NonemptyCompacts

namespace PaperLib.Metric

/-! ### General Metric Fermat--Steiner Problem -/

section General

variable {ι Y : Type*} [Fintype ι] [PseudoMetricSpace Y]

/-- The Fermat--Steiner functional $y \mapsto \sum_i d(A_i, y)$ for a finite family `A : ι → Y`
in a pseudometric space. -/
noncomputable def fermatSteinerSum (A : ι → Y) (y : Y) : ℝ :=
  ∑ i, dist (A i) y

/-- Definitional unfolding of `PaperLib.Metric.fermatSteinerSum`. -/
theorem fermatSteinerSum_def (A : ι → Y) (y : Y) :
    fermatSteinerSum A y = ∑ i, dist (A i) y := by
  rfl

/-- The Fermat--Steiner functional is always nonnegative. -/
theorem fermatSteinerSum_nonneg (A : ι → Y) (y : Y) : 0 ≤ fermatSteinerSum A y :=
  Finset.sum_nonneg fun _ _ ↦ dist_nonneg

/-- The Fermat--Steiner functional of `A : ι → Y` is `(Fintype.card ι)`-Lipschitz. -/
theorem lipschitz_fermatSteinerSum (A : ι → Y) :
    LipschitzWith (Fintype.card ι) (fermatSteinerSum A) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [fermatSteinerSum_def, fermatSteinerSum_def, Real.dist_eq, ← Finset.sum_sub_distrib]
  calc
    |∑ i : ι, (dist (A i) x - dist (A i) y)|
      ≤ ∑ i : ι, |dist (A i) x - dist (A i) y| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, dist x y := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [abs_sub_le_iff]
      exact ⟨by linarith [dist_triangle (A i) y x, dist_comm y x],
        by linarith [dist_triangle (A i) x y]⟩
    _ = ((Fintype.card ι : ℝ≥0) : ℝ) * dist x y := by
      simp [Finset.sum_const, nsmul_eq_mul]

/-- The Fermat--Steiner functional is continuous. -/
@[continuity, fun_prop]
theorem continuous_fermatSteinerSum (A : ι → Y) : Continuous (fermatSteinerSum A) :=
  (lipschitz_fermatSteinerSum A).continuous

/-- The Fermat--Steiner infimum $\inf_{y \in Y} \sum_i d(A_i, y)$. -/
noncomputable def fermatSteinerInf (A : ι → Y) : ℝ :=
  sInf (Set.range (fermatSteinerSum A))

/-- Definitional unfolding of `PaperLib.Metric.fermatSteinerInf`. -/
theorem fermatSteinerInf_def (A : ι → Y) :
    fermatSteinerInf A = sInf (Set.range (fermatSteinerSum A)) := by
  rfl

/-- The range of `PaperLib.Metric.fermatSteinerSum A` is bounded below by `0`. -/
theorem bddBelow_range_fermatSteinerSum (A : ι → Y) :
    BddBelow (Set.range (fermatSteinerSum A)) :=
  ⟨0, Set.forall_mem_range.mpr (fermatSteinerSum_nonneg A)⟩

/-- The Fermat--Steiner infimum is nonnegative. -/
theorem fermatSteinerInf_nonneg (A : ι → Y) : 0 ≤ fermatSteinerInf A :=
  Real.sInf_nonneg (Set.forall_mem_range.mpr (fermatSteinerSum_nonneg A))

/-- The Fermat--Steiner infimum bounds every value of `PaperLib.Metric.fermatSteinerSum A` from
below. -/
theorem fermatSteinerInf_le (A : ι → Y) (y : Y) :
    fermatSteinerInf A ≤ fermatSteinerSum A y :=
  csInf_le (bddBelow_range_fermatSteinerSum A) (Set.mem_range_self y)

/-- Lower-bound characterization of `PaperLib.Metric.fermatSteinerInf A` when `ι` is nonempty. -/
theorem le_fermatSteinerInf_iff [Nonempty ι] (A : ι → Y) {r : ℝ} :
    r ≤ fermatSteinerInf A ↔ ∀ y, r ≤ fermatSteinerSum A y := by
  let ⟨i₀⟩ := ‹Nonempty ι›
  exact (le_csInf_iff (bddBelow_range_fermatSteinerSum A)
    ⟨_, Set.mem_range_self (A i₀)⟩).trans Set.forall_mem_range

/-- The Fermat--Steiner solution set $\Sigma(A)$ of global minimizers of
`PaperLib.Metric.fermatSteinerSum A`. -/
noncomputable def fermatSteinerSet (A : ι → Y) : Set Y :=
  {y | IsMinOn (fermatSteinerSum A) Set.univ y}

/-- Definitional unfolding of `PaperLib.Metric.fermatSteinerSet`. -/
theorem fermatSteinerSet_def (A : ι → Y) :
    fermatSteinerSet A = {y | IsMinOn (fermatSteinerSum A) Set.univ y} := by
  rfl

/-- Membership characterization for `PaperLib.Metric.fermatSteinerSet`. -/
@[simp, grind =]
theorem mem_fermatSteinerSet_iff {A : ι → Y} {y : Y} :
    y ∈ fermatSteinerSet A ↔ IsMinOn (fermatSteinerSum A) Set.univ y := by
  rfl

/-- A point belongs to `PaperLib.Metric.fermatSteinerSet A` if and only if it attains
`PaperLib.Metric.fermatSteinerInf A`. -/
theorem mem_fermatSteinerSet_iff_eq_fermatSteinerInf {A : ι → Y} {y : Y} :
    y ∈ fermatSteinerSet A ↔ fermatSteinerSum A y = fermatSteinerInf A := by
  constructor
  · intro hy
    refine le_antisymm ?_ (fermatSteinerInf_le A y)
    exact le_csInf ⟨_, Set.mem_range_self y⟩
      (Set.forall_mem_range.mpr (isMinOn_univ_iff.mp hy))
  · intro hy
    exact isMinOn_univ_iff.mpr fun z ↦ hy ▸ fermatSteinerInf_le A z

/-- The Fermat--Steiner solution set is closed. -/
theorem isClosed_fermatSteinerSet (A : ι → Y) : IsClosed (fermatSteinerSet A) := by
  have h_eq : fermatSteinerSet A = fermatSteinerSum A ⁻¹' {fermatSteinerInf A} := by
    ext y
    exact mem_fermatSteinerSet_iff_eq_fermatSteinerInf
  rw [h_eq]
  exact isClosed_singleton.preimage (continuous_fermatSteinerSum A)

/-- The set $\Omega(A)$ of distance vectors $(d(A_i, y))_{i \in \iota}$ realized by solutions
$y \in \Sigma(A)$. -/
noncomputable def fermatSteinerVecs (A : ι → Y) : Set (ι → ℝ) :=
  {d | ∃ y ∈ fermatSteinerSet A, ∀ i, dist (A i) y = d i}

/-- Definitional unfolding of `PaperLib.Metric.fermatSteinerVecs`. -/
theorem fermatSteinerVecs_def (A : ι → Y) :
    fermatSteinerVecs A = {d | ∃ y ∈ fermatSteinerSet A, ∀ i, dist (A i) y = d i} := by
  rfl

/-- Membership characterization for `PaperLib.Metric.fermatSteinerVecs`. -/
@[grind =]
theorem mem_fermatSteinerVecs_iff {A : ι → Y} {d : ι → ℝ} :
    d ∈ fermatSteinerVecs A ↔ ∃ y ∈ fermatSteinerSet A, ∀ i, dist (A i) y = d i := by
  rfl

/-- The coordinates of any solution vector in `PaperLib.Metric.fermatSteinerVecs A` sum to
`PaperLib.Metric.fermatSteinerInf A`. -/
theorem sum_eq_fermatSteinerInf_of_mem_fermatSteinerVecs {A : ι → Y} {d : ι → ℝ}
    (hd : d ∈ fermatSteinerVecs A) : ∑ i, d i = fermatSteinerInf A := by
  obtain ⟨y, hy, hyd⟩ := hd
  calc
    ∑ i, d i = ∑ i, dist (A i) y := Finset.sum_congr rfl fun i _ ↦ (hyd i).symm
    _ = fermatSteinerSum A y := (fermatSteinerSum_def A y).symm
    _ = fermatSteinerInf A := mem_fermatSteinerSet_iff_eq_fermatSteinerInf.mp hy

/-- Every coordinate of a solution vector in `PaperLib.Metric.fermatSteinerVecs A` is
nonnegative. -/
theorem nonneg_of_mem_fermatSteinerVecs {A : ι → Y} {d : ι → ℝ}
    (hd : d ∈ fermatSteinerVecs A) (i : ι) : 0 ≤ d i := by
  obtain ⟨y, _, hyd⟩ := hd
  exact hyd i ▸ dist_nonneg

/-- The Fermat--Steiner solution class $\Sigma_d(A)$ of solutions realizing a prescribed distance
vector `d : ι → ℝ`. -/
noncomputable def fermatSteinerClass (A : ι → Y) (d : ι → ℝ) : Set Y :=
  {y ∈ fermatSteinerSet A | ∀ i, dist (A i) y = d i}

/-- Definitional unfolding of `PaperLib.Metric.fermatSteinerClass`. -/
theorem fermatSteinerClass_def (A : ι → Y) (d : ι → ℝ) :
    fermatSteinerClass A d = {y ∈ fermatSteinerSet A | ∀ i, dist (A i) y = d i} := by
  rfl

/-- Membership characterization for `PaperLib.Metric.fermatSteinerClass`. -/
@[grind =]
theorem mem_fermatSteinerClass_iff {A : ι → Y} {d : ι → ℝ} {y : Y} :
    y ∈ fermatSteinerClass A d ↔ y ∈ fermatSteinerSet A ∧ ∀ i, dist (A i) y = d i := by
  rfl

/-- A solution class `PaperLib.Metric.fermatSteinerClass A d` is nonempty if and only if
`d ∈ PaperLib.Metric.fermatSteinerVecs A`. -/
theorem nonempty_fermatSteinerClass_iff_mem_vecs (A : ι → Y) (d : ι → ℝ) :
    (fermatSteinerClass A d).Nonempty ↔ d ∈ fermatSteinerVecs A := by
  rfl

/-- Every Fermat--Steiner solution class `PaperLib.Metric.fermatSteinerClass A d` is closed. -/
theorem isClosed_fermatSteinerClass (A : ι → Y) (d : ι → ℝ) :
    IsClosed (fermatSteinerClass A d) := by
  have h_eq : fermatSteinerClass A d = fermatSteinerSet A ∩ ⋂ i, {y | dist (A i) y = d i} := by
    ext y
    simp [mem_fermatSteinerClass_iff]
  rw [h_eq]
  refine (isClosed_fermatSteinerSet A).inter (isClosed_iInter fun i ↦ ?_)
  exact isClosed_eq (continuous_const.dist continuous_id) continuous_const

end General

/-! ### Existence in Proper Metric Spaces -/

section Proper

variable {ι Y : Type*} [Fintype ι] [Nonempty ι] [PseudoMetricSpace Y] [ProperSpace Y]

/-- In a proper pseudometric space, the Fermat--Steiner solution set
`PaperLib.Metric.fermatSteinerSet A` for a nonempty finite boundary `A : ι → Y` is compact. -/
theorem isCompact_fermatSteinerSet (A : ι → Y) : IsCompact (fermatSteinerSet A) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let R : ℝ := fermatSteinerSum A (A i₀)
  refine (isCompact_closedBall (A i₀) R).of_isClosed_subset (isClosed_fermatSteinerSet A)
    fun y hy ↦ ?_
  rw [mem_closedBall, dist_comm]
  have h_le : dist (A i₀) y ≤ fermatSteinerSum A y :=
    Finset.single_le_sum (fun i _ ↦ dist_nonneg (x := A i) (y := y)) (Finset.mem_univ i₀)
  exact h_le.trans ((isMinOn_univ_iff.mp (mem_fermatSteinerSet_iff.mp hy)) (A i₀))

/-- In a proper pseudometric space, the Fermat--Steiner solution set
`PaperLib.Metric.fermatSteinerSet A` for a nonempty finite boundary `A : ι → Y` is nonempty. -/
theorem nonempty_fermatSteinerSet (A : ι → Y) : (fermatSteinerSet A).Nonempty := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let R : ℝ := fermatSteinerSum A (A i₀)
  let B : Set Y := closedBall (A i₀) R
  have hA₀ : A i₀ ∈ B := by
    rw [mem_closedBall, dist_self]
    exact fermatSteinerSum_nonneg A (A i₀)
  obtain ⟨y, _, hymin⟩ := (isCompact_closedBall (A i₀) R).exists_isMinOn
    ⟨A i₀, hA₀⟩ (continuous_fermatSteinerSum A).continuousOn
  refine ⟨y, mem_fermatSteinerSet_iff.mpr (isMinOn_univ_iff.mpr fun z ↦ ?_)⟩
  by_cases hzB : z ∈ B
  · exact hymin hzB
  · have hR_lt : R < dist (A i₀) z := by
      rw [mem_closedBall, not_le, dist_comm] at hzB
      exact hzB
    have h_le : dist (A i₀) z ≤ fermatSteinerSum A z :=
      Finset.single_le_sum (fun i _ ↦ dist_nonneg (x := A i) (y := z)) (Finset.mem_univ i₀)
    have hy_le : fermatSteinerSum A y ≤ R := hymin hA₀
    exact hy_le.trans (hR_lt.trans_le h_le).le

/-- In a proper pseudometric space, the solution-vector set `PaperLib.Metric.fermatSteinerVecs A`
for a nonempty finite boundary `A : ι → Y` is nonempty. -/
theorem nonempty_fermatSteinerVecs (A : ι → Y) : (fermatSteinerVecs A).Nonempty := by
  obtain ⟨y, hy⟩ := nonempty_fermatSteinerSet A
  exact ⟨fun i ↦ dist (A i) y, y, hy, fun _ ↦ rfl⟩

end Proper

/-! ### Hyperspace Specialization and Maximal Steiner Compact -/

section MaxSteinerSet

variable {ι X : Type*}

/-- The intersection $\bigcap_i B_{d_i}(A_i)$ of closed thickenings around a family of nonempty
compact sets `A : ι → TopologicalSpace.NonemptyCompacts X` with radii `d : ι → ℝ`. -/
def maxSteinerCompact [PseudoEMetricSpace X]
    (A : ι → NonemptyCompacts X) (d : ι → ℝ) : Set X :=
  ⋂ i, cthickening (d i) (A i)

/-- Definitional unfolding of `PaperLib.Metric.maxSteinerCompact`. -/
theorem maxSteinerCompact_def [PseudoEMetricSpace X]
    (A : ι → NonemptyCompacts X) (d : ι → ℝ) :
    maxSteinerCompact A d = ⋂ i, cthickening (d i) (A i) := by
  rfl

/-- Membership characterization for `PaperLib.Metric.maxSteinerCompact`. -/
@[grind =]
theorem mem_maxSteinerCompact_iff [PseudoEMetricSpace X]
    {A : ι → NonemptyCompacts X} {d : ι → ℝ} {x : X} :
    x ∈ maxSteinerCompact A d ↔ ∀ i, x ∈ cthickening (d i) (A i) := by
  rw [maxSteinerCompact_def, Set.mem_iInter]

/-- `PaperLib.Metric.maxSteinerCompact A d` is always closed. -/
theorem isClosed_maxSteinerCompact [PseudoEMetricSpace X]
    (A : ι → NonemptyCompacts X) (d : ι → ℝ) :
    IsClosed (maxSteinerCompact A d) :=
  isClosed_iInter fun _ ↦ isClosed_cthickening

/-- In a proper pseudometric space, `PaperLib.Metric.maxSteinerCompact A d` is compact for any
nonempty index type `ι`. -/
theorem isCompact_maxSteinerCompact [PseudoMetricSpace X] [ProperSpace X] [Nonempty ι]
    (A : ι → NonemptyCompacts X) (d : ι → ℝ) :
    IsCompact (maxSteinerCompact A d) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact (A i₀).isCompact.cthickening.of_isClosed_subset
    (isClosed_maxSteinerCompact A d) (Set.iInter_subset _ i₀)

/-- If every boundary set `(A i : Set X)` in a real seminormed space is convex, then
`PaperLib.Metric.maxSteinerCompact A d` is convex. -/
theorem convex_maxSteinerCompact [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {A : ι → NonemptyCompacts X} (hA : ∀ i, Convex ℝ (A i : Set X)) (d : ι → ℝ) :
    Convex ℝ (maxSteinerCompact A d) :=
  convex_iInter fun i ↦ (hA i).cthickening (d i)

end MaxSteinerSet

section Hyperspace

variable {ι X : Type*} [Fintype ι] [MetricSpace X]

/-- Every solution `K ∈ PaperLib.Metric.fermatSteinerClass A d` in `NonemptyCompacts X` is
contained in `PaperLib.Metric.maxSteinerCompact A d`. -/
theorem subset_maxSteinerCompact_of_mem_fermatSteinerClass
    {A : ι → NonemptyCompacts X} {d : ι → ℝ} {K : NonemptyCompacts X}
    (hK : K ∈ fermatSteinerClass A d) :
    (K : Set X) ⊆ maxSteinerCompact A d := by
  intro x hx
  rw [mem_maxSteinerCompact_iff]
  intro i
  have hdist : hausdorffDist (A i : Set X) K ≤ d i := by
    rw [← _root_.TopologicalSpace.NonemptyCompacts.dist_eq]
    exact (hK.2 i).le
  have hr : 0 ≤ d i := hK.2 i ▸ dist_nonneg
  exact ((hausdorffDist_le_iff_subset_cthickening (A i).nonempty K.nonempty
    (A i).isCompact.isBounded K.isCompact.isBounded hr).mp hdist).2 hx

/-- For any solution vector `d ∈ PaperLib.Metric.fermatSteinerVecs A` in `NonemptyCompacts X`,
`PaperLib.Metric.maxSteinerCompact A d` is nonempty. -/
theorem nonempty_maxSteinerCompact_of_mem_fermatSteinerVecs
    {A : ι → NonemptyCompacts X} {d : ι → ℝ} (hd : d ∈ fermatSteinerVecs A) :
    (maxSteinerCompact A d).Nonempty := by
  obtain ⟨K, hK⟩ := (nonempty_fermatSteinerClass_iff_mem_vecs A d).mpr hd
  exact K.nonempty.mono (subset_maxSteinerCompact_of_mem_fermatSteinerClass hK)

end Hyperspace

section HyperspaceProper

variable {ι X : Type*} [Fintype ι] [Nonempty ι] [MetricSpace X] [ProperSpace X]

/-- The inclusion-maximal Steiner compact $K_d = \bigcap_i B_{d_i}(A_i)$ as a bundled element of
`TopologicalSpace.NonemptyCompacts X` for `d ∈ PaperLib.Metric.fermatSteinerVecs A`. -/
def maxSteinerCompactHC (A : ι → NonemptyCompacts X) {d : ι → ℝ}
    (hd : d ∈ fermatSteinerVecs A) : NonemptyCompacts X :=
  ⟨⟨maxSteinerCompact A d, isCompact_maxSteinerCompact A d⟩,
    nonempty_maxSteinerCompact_of_mem_fermatSteinerVecs hd⟩

/-- Definitional unfolding of `PaperLib.Metric.maxSteinerCompactHC`. -/
theorem maxSteinerCompactHC_def (A : ι → NonemptyCompacts X) {d : ι → ℝ}
    (hd : d ∈ fermatSteinerVecs A) :
    maxSteinerCompactHC A hd =
      ⟨⟨maxSteinerCompact A d, isCompact_maxSteinerCompact A d⟩,
        nonempty_maxSteinerCompact_of_mem_fermatSteinerVecs hd⟩ := by
  rfl

/-- Carrier set of `PaperLib.Metric.maxSteinerCompactHC`. -/
@[simp, grind =]
theorem coe_maxSteinerCompactHC (A : ι → NonemptyCompacts X) {d : ι → ℝ}
    (hd : d ∈ fermatSteinerVecs A) :
    (maxSteinerCompactHC A hd : Set X) = maxSteinerCompact A d := by
  rfl

/-- Membership characterization for `PaperLib.Metric.maxSteinerCompactHC`. -/
@[simp, grind =]
theorem mem_maxSteinerCompactHC (A : ι → NonemptyCompacts X) {d : ι → ℝ}
    (hd : d ∈ fermatSteinerVecs A) {x : X} :
    x ∈ maxSteinerCompactHC A hd ↔ x ∈ maxSteinerCompact A d := by
  rfl

/-- For any solution vector `d ∈ PaperLib.Metric.fermatSteinerVecs A`,
`PaperLib.Metric.maxSteinerCompactHC A hd` belongs to the Fermat--Steiner solution class
`PaperLib.Metric.fermatSteinerClass A d`. -/
theorem maxSteinerCompactHC_mem_fermatSteinerClass
    {A : ι → NonemptyCompacts X} {d : ι → ℝ} (hd : d ∈ fermatSteinerVecs A) :
    maxSteinerCompactHC A hd ∈ fermatSteinerClass A d := by
  obtain ⟨K₀, hK₀⟩ := (nonempty_fermatSteinerClass_iff_mem_vecs A d).mpr hd
  let Kd : NonemptyCompacts X := maxSteinerCompactHC A hd
  have hK₀_sub : (K₀ : Set X) ⊆ Kd := subset_maxSteinerCompact_of_mem_fermatSteinerClass hK₀
  have hdist_le : ∀ i, dist (A i) Kd ≤ d i := by
    intro i
    have hr : 0 ≤ d i := hK₀.2 i ▸ dist_nonneg
    have hK₀_hd : hausdorffDist (A i : Set X) K₀ ≤ d i := by
      rw [← _root_.TopologicalSpace.NonemptyCompacts.dist_eq]
      exact (hK₀.2 i).le
    have hA_sub_K₀ : (A i : Set X) ⊆ cthickening (d i) K₀ :=
      ((hausdorffDist_le_iff_subset_cthickening (A i).nonempty K₀.nonempty
        (A i).isCompact.isBounded K₀.isCompact.isBounded hr).mp hK₀_hd).1
    have hA_sub_Kd : (A i : Set X) ⊆ cthickening (d i) Kd :=
      hA_sub_K₀.trans (cthickening_subset_of_subset (d i) hK₀_sub)
    have hKd_sub_A : (Kd : Set X) ⊆ cthickening (d i) (A i) := by
      intro x hx
      exact (mem_maxSteinerCompact_iff.mp hx) i
    rw [_root_.TopologicalSpace.NonemptyCompacts.dist_eq]
    exact (hausdorffDist_le_iff_subset_cthickening (A i).nonempty Kd.nonempty
      (A i).isCompact.isBounded Kd.isCompact.isBounded hr).mpr ⟨hA_sub_Kd, hKd_sub_A⟩
  have hsum_le : fermatSteinerSum A Kd ≤ fermatSteinerSum A K₀ := by
    calc
      fermatSteinerSum A Kd = ∑ i, dist (A i) Kd := rfl
      _ ≤ ∑ i, d i := Finset.sum_le_sum fun i _ ↦ hdist_le i
      _ = ∑ i, dist (A i) K₀ := Finset.sum_congr rfl fun i _ ↦ (hK₀.2 i).symm
      _ = fermatSteinerSum A K₀ := rfl
  have hK₀_min : ∀ L : NonemptyCompacts X, fermatSteinerSum A K₀ ≤ fermatSteinerSum A L :=
    isMinOn_univ_iff.mp (mem_fermatSteinerSet_iff.mp hK₀.1)
  have hsum_eq : ∑ i, dist (A i) Kd = ∑ i, d i := by
    have hK₀_le_Kd : fermatSteinerSum A K₀ ≤ fermatSteinerSum A Kd := hK₀_min Kd
    have hKd_eq : fermatSteinerSum A Kd = fermatSteinerSum A K₀ := le_antisymm hsum_le hK₀_le_Kd
    calc
      ∑ i, dist (A i) Kd = fermatSteinerSum A Kd := rfl
      _ = fermatSteinerSum A K₀ := hKd_eq
      _ = ∑ i, d i := Finset.sum_congr rfl fun i _ ↦ hK₀.2 i
  refine ⟨mem_fermatSteinerSet_iff.mpr (isMinOn_univ_iff.mpr fun L ↦ hsum_le.trans (hK₀_min L)),
    fun i ↦ ?_⟩
  exact Finset.sum_eq_sum_iff_of_le (fun j _ ↦ hdist_le j) |>.mp hsum_eq i (Finset.mem_univ i)

/-- `PaperLib.Metric.maxSteinerCompactHC A hd` is the inclusion-greatest element of
`PaperLib.Metric.fermatSteinerClass A d`. -/
theorem isGreatest_fermatSteinerClass {A : ι → NonemptyCompacts X} {d : ι → ℝ}
    (hd : d ∈ fermatSteinerVecs A) :
    IsGreatest (fermatSteinerClass A d) (maxSteinerCompactHC A hd) :=
  ⟨maxSteinerCompactHC_mem_fermatSteinerClass hd, fun _ hK ↦
    subset_maxSteinerCompact_of_mem_fermatSteinerClass hK⟩

/-- In the hyperspace `NonemptyCompacts X` of a proper metric space `X`, the Fermat--Steiner
solution set is nonempty for every nonempty finite boundary `A : ι → NonemptyCompacts X`. -/
theorem fermatSteinerSet_nonemptyCompacts_nonempty (A : ι → NonemptyCompacts X) :
    (fermatSteinerSet A).Nonempty :=
  nonempty_fermatSteinerSet A

/-- In the hyperspace `NonemptyCompacts X` of a proper metric space `X`, the solution-vector set
is nonempty for every nonempty finite boundary `A : ι → NonemptyCompacts X`. -/
theorem fermatSteinerVecs_nonemptyCompacts_nonempty (A : ι → NonemptyCompacts X) :
    (fermatSteinerVecs A).Nonempty :=
  nonempty_fermatSteinerVecs A

end HyperspaceProper

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma cthickening_Icc {a b r : ℝ} (hab : a ≤ b) (hr : 0 ≤ r) :
    cthickening r (Set.Icc a b) = Set.Icc (a - r) (b + r) := by
  ext x
  constructor
  · intro hx
    rw [isCompact_Icc.cthickening_eq_biUnion_closedBall hr, Set.mem_iUnion₂] at hx
    obtain ⟨y, hy, hxy⟩ := hx
    rw [mem_closedBall, Real.dist_eq, abs_sub_le_iff] at hxy
    exact ⟨by linarith [hy.1, hxy.1], by linarith [hy.2, hxy.2]⟩
  · intro hx
    rcases lt_or_ge x a with hxa | hax
    · exact mem_cthickening_of_dist_le x a r _ ⟨le_rfl, hab⟩
        (by rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hxa)]; linarith [hx.1])
    · rcases le_or_gt x b with hxb | hbx
      · exact mem_cthickening_of_dist_le x x r _ ⟨hax, hxb⟩ (by simp [hr])
      · exact mem_cthickening_of_dist_le x b r _ ⟨hab, le_rfl⟩
          (by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hbx)]; linarith [hx.2])

/-- Concrete non-vacuity witness on `NonemptyCompacts ℝ`: for the boundary
`A = ([0, 1], [3, 4])`, the Fermat--Steiner infimum is `3`, `d = (3 / 2, 3 / 2)` is a solution
vector, and `PaperLib.Metric.maxSteinerCompactHC A hd` has carrier `[3 / 2, 5 / 2]`. -/
private theorem fermatSteiner_real_witness :
    let A : Fin 2 → NonemptyCompacts ℝ :=
      ![⟨⟨Set.Icc 0 1, isCompact_Icc⟩, Set.nonempty_Icc.mpr (by norm_num)⟩,
        ⟨⟨Set.Icc 3 4, isCompact_Icc⟩, Set.nonempty_Icc.mpr (by norm_num)⟩]
    let d : Fin 2 → ℝ := fun _ ↦ 3 / 2
    fermatSteinerInf A = 3 ∧
      ∃ hd : d ∈ fermatSteinerVecs A,
        (maxSteinerCompactHC A hd : Set ℝ) = Set.Icc (3 / 2) (5 / 2) := by
  intro A d
  have hA₀₁_ge : 3 ≤ dist (A 0) (A 1) := by
    rw [_root_.TopologicalSpace.NonemptyCompacts.dist_eq]
    have h0_mem : (0 : ℝ) ∈ (A 0 : Set ℝ) := ⟨le_rfl, zero_le_one⟩
    have h_inf : 3 ≤ infDist (0 : ℝ) (A 1 : Set ℝ) := by
      refine (le_infDist (A 1).nonempty).mpr fun y hy ↦ ?_
      rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (by linarith [hy.1])]
      exact hy.1
    exact h_inf.trans (infDist_le_hausdorffDist_of_mem h0_mem
      (hausdorffEDist_ne_top_of_nonempty_of_bounded (A 0).nonempty (A 1).nonempty
        (A 0).isCompact.isBounded (A 1).isCompact.isBounded))
  have hinf_ge : 3 ≤ fermatSteinerInf A := by
    rw [le_fermatSteinerInf_iff]
    intro K
    rw [fermatSteinerSum_def, Fin.sum_univ_two]
    calc
      3 ≤ dist (A 0) (A 1) := hA₀₁_ge
      _ ≤ dist (A 0) K + dist K (A 1) := dist_triangle (A 0) K (A 1)
      _ = dist (A 0) K + dist (A 1) K := by rw [dist_comm K (A 1)]
  let Kstar : NonemptyCompacts ℝ :=
    ⟨⟨Set.Icc (3 / 2) (5 / 2), isCompact_Icc⟩, Set.nonempty_Icc.mpr (by norm_num)⟩
  have h0_le : dist (A 0) Kstar ≤ 3 / 2 := by
    rw [_root_.TopologicalSpace.NonemptyCompacts.dist_eq]
    refine (hausdorffDist_le_iff_subset_cthickening (A 0).nonempty Kstar.nonempty
      (A 0).isCompact.isBounded Kstar.isCompact.isBounded (by norm_num)).mpr ⟨?_, ?_⟩
    · intro x hx
      rw [show (Kstar : Set ℝ) = Set.Icc (3 / 2) (5 / 2) from rfl,
        cthickening_Icc (by norm_num) (by norm_num)]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · intro x hx
      rw [show (A 0 : Set ℝ) = Set.Icc 0 1 from rfl, cthickening_Icc (by norm_num) (by norm_num)]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h1_le : dist (A 1) Kstar ≤ 3 / 2 := by
    rw [_root_.TopologicalSpace.NonemptyCompacts.dist_eq]
    refine (hausdorffDist_le_iff_subset_cthickening (A 1).nonempty Kstar.nonempty
      (A 1).isCompact.isBounded Kstar.isCompact.isBounded (by norm_num)).mpr ⟨?_, ?_⟩
    · intro x hx
      rw [show (Kstar : Set ℝ) = Set.Icc (3 / 2) (5 / 2) from rfl,
        cthickening_Icc (by norm_num) (by norm_num)]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · intro x hx
      rw [show (A 1 : Set ℝ) = Set.Icc 3 4 from rfl, cthickening_Icc (by norm_num) (by norm_num)]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hKstar_sum_le : fermatSteinerSum A Kstar ≤ 3 := by
    rw [fermatSteinerSum_def, Fin.sum_univ_two]
    linarith
  have hinf_eq : fermatSteinerInf A = 3 :=
    le_antisymm ((fermatSteinerInf_le A Kstar).trans hKstar_sum_le) hinf_ge
  have hKstar_mem : Kstar ∈ fermatSteinerSet A :=
    mem_fermatSteinerSet_iff_eq_fermatSteinerInf.mpr
      (le_antisymm (hKstar_sum_le.trans hinf_ge) (fermatSteinerInf_le A Kstar))
  have hKstar_sum_eq : dist (A 0) Kstar + dist (A 1) Kstar = 3 := by
    have h := mem_fermatSteinerSet_iff_eq_fermatSteinerInf.mp hKstar_mem
    rwa [fermatSteinerSum_def, Fin.sum_univ_two, hinf_eq] at h
  have hd : d ∈ fermatSteinerVecs A := by
    refine ⟨Kstar, hKstar_mem, fun i ↦ ?_⟩
    fin_cases i <;> dsimp [d] <;> linarith
  refine ⟨hinf_eq, hd, ?_⟩
  have hinter : maxSteinerCompact A d =
      cthickening (d 0) (A 0) ∩ cthickening (d 1) (A 1) := by
    ext x
    simp [mem_maxSteinerCompact_iff, Fin.forall_fin_two]
  rw [coe_maxSteinerCompactHC, hinter]
  rw [show d 0 = 3 / 2 from rfl,
    show (A 0 : Set ℝ) = Set.Icc 0 1 from rfl, show (A 1 : Set ℝ) = Set.Icc 3 4 from rfl,
    cthickening_Icc (by norm_num) (by norm_num), cthickening_Icc (by norm_num) (by norm_num),
    Set.Icc_inter_Icc]
  norm_num

private lemma abs_fst_le_norm_lpTwo (u v : ℝ) : |u| ≤ ‖WithLp.toLp 2 ![u, v]‖ := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  rw [← Real.sqrt_sq_eq_abs u]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg v))

private lemma abs_snd_le_norm_lpTwo (u v : ℝ) : |v| ≤ ‖WithLp.toLp 2 ![u, v]‖ := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  rw [← Real.sqrt_sq_eq_abs v]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg u))

private lemma abs_fst_lt_norm_lpTwo {u v : ℝ} (hv : v ≠ 0) :
    |u| < ‖WithLp.toLp 2 ![u, v]‖ := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  rw [← Real.sqrt_sq_eq_abs u]
  exact Real.sqrt_lt_sqrt (sq_nonneg u) (lt_add_of_pos_right _ (sq_pos_of_ne_zero hv))

private lemma abs_snd_lt_norm_lpTwo {u v : ℝ} (hu : u ≠ 0) :
    |v| < ‖WithLp.toLp 2 ![u, v]‖ := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  rw [← Real.sqrt_sq_eq_abs v]
  exact Real.sqrt_lt_sqrt (sq_nonneg v) (lt_add_of_pos_left _ (sq_pos_of_ne_zero hu))

private lemma not_properSpace_puncturedPlane :
    ¬ ProperSpace {p : EuclideanSpace ℝ (Fin 2) // p ≠ 0} := by
  let Y := {p : EuclideanSpace ℝ (Fin 2) // p ≠ 0}
  intro hprop
  let p₀ : Y := ⟨WithLp.toLp 2 ![1, 0], by intro h; simpa using congrArg (fun p ↦ p 0) h⟩
  have h_cpct : IsCompact ((Subtype.val : Y → EuclideanSpace ℝ (Fin 2)) '' closedBall p₀ 1) :=
    (@isCompact_closedBall Y _ hprop p₀ 1).image continuous_subtypeVal
  have h_cl : IsClosed ((Subtype.val : Y → EuclideanSpace ℝ (Fin 2)) '' closedBall p₀ 1) :=
    h_cpct.isClosed
  have h0_mem_cl : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      closure ((Subtype.val : Y → EuclideanSpace ℝ (Fin 2)) '' closedBall p₀ 1) := by
    rw [_root_.Metric.mem_closure_iff]
    intro ε hε
    let t : ℝ := min (ε / 2) (1 / 2)
    have ht_pos : 0 < t := lt_min (half_pos hε) (by norm_num)
    have ht_le_half : t ≤ 1 / 2 := min_le_right _ _
    let q_E : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t, 0]
    have hq_ne : q_E ≠ 0 := by
      intro h
      have h0 : q_E 0 = 0 := by simpa using congrArg (fun p ↦ p 0) h
      simp [q_E, ht_pos.ne'] at h0
    have hq_ball : (⟨q_E, hq_ne⟩ : Y) ∈ closedBall p₀ 1 := by
      rw [mem_closedBall, Subtype.dist_eq, dist_eq_norm]
      have hsub : q_E - (p₀ : EuclideanSpace ℝ (Fin 2)) = WithLp.toLp 2 ![t - 1, 0] := by
        ext i; fin_cases i <;> simp [q_E, p₀]
      rw [hsub, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.sqrt_sq_eq_abs]
      rw [abs_of_nonpos (by linarith)]
      linarith
    refine ⟨q_E, ⟨⟨q_E, hq_ne⟩, hq_ball, rfl⟩, ?_⟩
    rw [dist_zero_left, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [q_E, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.sqrt_sq_eq_abs]
    rw [abs_of_pos ht_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hε)
  rw [h_cl.closure_eq] at h0_mem_cl
  obtain ⟨y, -, hy0⟩ := h0_mem_cl
  exact y.property hy0

private lemma four_lt_fermatSteinerSum_puncturedPlane
    (A : Fin 4 → {p : EuclideanSpace ℝ (Fin 2) // p ≠ 0})
    (hA0 : (A 0 : EuclideanSpace ℝ (Fin 2)) = WithLp.toLp 2 ![1, 0])
    (hA1 : (A 1 : EuclideanSpace ℝ (Fin 2)) = WithLp.toLp 2 ![-1, 0])
    (hA2 : (A 2 : EuclideanSpace ℝ (Fin 2)) = WithLp.toLp 2 ![0, 1])
    (hA3 : (A 3 : EuclideanSpace ℝ (Fin 2)) = WithLp.toLp 2 ![0, -1])
    (y : {p : EuclideanSpace ℝ (Fin 2) // p ≠ 0}) : 4 < fermatSteinerSum A y := by
  let x₀ : ℝ := (y : EuclideanSpace ℝ (Fin 2)) 0
  let x₁ : ℝ := (y : EuclideanSpace ℝ (Fin 2)) 1
  have hxy_ne : x₀ ≠ 0 ∨ x₁ ≠ 0 := by
    by_contra h
    push Not at h
    apply y.property
    ext i
    fin_cases i
    · exact h.1
    · exact h.2
  have hsub0 : (A 0 : EuclideanSpace ℝ (Fin 2)) - y = WithLp.toLp 2 ![1 - x₀, -x₁] := by
    ext i; fin_cases i <;> simp [hA0, x₀, x₁]
  have hsub1 : (A 1 : EuclideanSpace ℝ (Fin 2)) - y = WithLp.toLp 2 ![-1 - x₀, -x₁] := by
    ext i; fin_cases i <;> simp [hA1, x₀, x₁]
  have hsub2 : (A 2 : EuclideanSpace ℝ (Fin 2)) - y = WithLp.toLp 2 ![-x₀, 1 - x₁] := by
    ext i; fin_cases i <;> simp [hA2, x₀, x₁]
  have hsub3 : (A 3 : EuclideanSpace ℝ (Fin 2)) - y = WithLp.toLp 2 ![-x₀, -1 - x₁] := by
    ext i; fin_cases i <;> simp [hA3, x₀, x₁]
  have hd0 : |1 - x₀| ≤ dist (A 0) y := by
    rw [Subtype.dist_eq, dist_eq_norm, hsub0]
    exact abs_fst_le_norm_lpTwo (1 - x₀) (-x₁)
  have hd1 : |-1 - x₀| ≤ dist (A 1) y := by
    rw [Subtype.dist_eq, dist_eq_norm, hsub1]
    exact abs_fst_le_norm_lpTwo (-1 - x₀) (-x₁)
  have hd2 : |1 - x₁| ≤ dist (A 2) y := by
    rw [Subtype.dist_eq, dist_eq_norm, hsub2]
    exact abs_snd_le_norm_lpTwo (-x₀) (1 - x₁)
  have hd3 : |-1 - x₁| ≤ dist (A 3) y := by
    rw [Subtype.dist_eq, dist_eq_norm, hsub3]
    exact abs_snd_le_norm_lpTwo (-x₀) (-1 - x₁)
  have hsum01 : 2 ≤ dist (A 0) y + dist (A 1) y := by
    linarith [le_abs_self (1 - x₀), neg_le_abs (-1 - x₀)]
  have hsum23 : 2 ≤ dist (A 2) y + dist (A 3) y := by
    linarith [le_abs_self (1 - x₁), neg_le_abs (-1 - x₁)]
  rw [fermatSteinerSum_def, Fin.sum_univ_four]
  rcases hxy_ne with hx₀ | hx₁
  · have hd2_lt : |1 - x₁| < dist (A 2) y := by
      rw [Subtype.dist_eq, dist_eq_norm, hsub2]
      exact abs_snd_lt_norm_lpTwo (neg_ne_zero.mpr hx₀)
    have hsum23_lt : 2 < dist (A 2) y + dist (A 3) y := by
      linarith [le_abs_self (1 - x₁), neg_le_abs (-1 - x₁)]
    linarith
  · have hd0_lt : |1 - x₀| < dist (A 0) y := by
      rw [Subtype.dist_eq, dist_eq_norm, hsub0]
      exact abs_fst_lt_norm_lpTwo (neg_ne_zero.mpr hx₁)
    have hsum01_lt : 2 < dist (A 0) y + dist (A 1) y := by
      linarith [le_abs_self (1 - x₀), neg_le_abs (-1 - x₀)]
    linarith

private lemma fermatSteinerInf_puncturedPlane_eq_four
    (A : Fin 4 → {p : EuclideanSpace ℝ (Fin 2) // p ≠ 0})
    (hA0 : (A 0 : EuclideanSpace ℝ (Fin 2)) = WithLp.toLp 2 ![1, 0])
    (hA1 : (A 1 : EuclideanSpace ℝ (Fin 2)) = WithLp.toLp 2 ![-1, 0])
    (hA2 : (A 2 : EuclideanSpace ℝ (Fin 2)) = WithLp.toLp 2 ![0, 1])
    (hA3 : (A 3 : EuclideanSpace ℝ (Fin 2)) = WithLp.toLp 2 ![0, -1])
    (hgt : ∀ y : {p : EuclideanSpace ℝ (Fin 2) // p ≠ 0}, 4 < fermatSteinerSum A y) :
    fermatSteinerInf A = 4 := by
  let Y := {p : EuclideanSpace ℝ (Fin 2) // p ≠ 0}
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    ((le_fermatSteinerInf_iff A).mpr fun y ↦ (hgt y).le)
  let t : ℝ := min (ε / 2) 1
  have ht_pos : 0 < t := lt_min (half_pos hε) zero_lt_one
  have ht_le_one : t ≤ 1 := min_le_right _ _
  let q_E : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t, 0]
  have hq_ne : q_E ≠ 0 := by
    intro h
    have h0 : q_E 0 = 0 := by simpa using congrArg (fun p ↦ p 0) h
    simp [q_E, ht_pos.ne'] at h0
  let q : Y := ⟨q_E, hq_ne⟩
  have hq0 : dist (0 : EuclideanSpace ℝ (Fin 2)) q_E = t := by
    rw [dist_zero_left, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [q_E, Real.sqrt_sq ht_pos.le]
  have hd0 : dist (A 0) q = 1 - t := by
    rw [Subtype.dist_eq, dist_eq_norm]
    have hsub : (A 0 : EuclideanSpace ℝ (Fin 2)) - q_E = WithLp.toLp 2 ![1 - t, 0] := by
      ext i; fin_cases i <;> simp [hA0, q_E]
    rw [hsub, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [Real.sqrt_sq (sub_nonneg.mpr ht_le_one)]
  have hd1 : dist (A 1) q = 1 + t := by
    rw [Subtype.dist_eq, dist_eq_norm]
    have hsub : (A 1 : EuclideanSpace ℝ (Fin 2)) - q_E = WithLp.toLp 2 ![-1 - t, 0] := by
      ext i; fin_cases i <;> simp [hA1, q_E]
    rw [hsub, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.sqrt_sq_eq_abs]
    rw [abs_of_neg (by linarith)]
    ring
  have hd2 : dist (A 2) q ≤ 1 + t := by
    rw [Subtype.dist_eq]
    refine (dist_triangle (A 2 : EuclideanSpace ℝ (Fin 2)) 0 q_E).trans_eq ?_
    have hA2_norm : dist (A 2 : EuclideanSpace ℝ (Fin 2)) 0 = 1 := by
      rw [dist_zero_right, hA2, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp
    rw [hA2_norm, hq0]
  have hd3 : dist (A 3) q ≤ 1 + t := by
    rw [Subtype.dist_eq]
    refine (dist_triangle (A 3 : EuclideanSpace ℝ (Fin 2)) 0 q_E).trans_eq ?_
    have hA3_norm : dist (A 3 : EuclideanSpace ℝ (Fin 2)) 0 = 1 := by
      rw [dist_zero_right, hA3, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp
    rw [hA3_norm, hq0]
  calc
    fermatSteinerInf A ≤ fermatSteinerSum A q := fermatSteinerInf_le A q
    _ = dist (A 0) q + dist (A 1) q + dist (A 2) q + dist (A 3) q := by
      rw [fermatSteinerSum_def, Fin.sum_univ_four]
    _ ≤ (1 - t) + (1 + t) + (1 + t) + (1 + t) := by linarith
    _ = 4 + 2 * t := by ring
    _ ≤ 4 + ε := by linarith [min_le_left (ε / 2) 1]

/-- Sharpness witness for properness: on the punctured Euclidean plane
`Y := {p : EuclideanSpace ℝ (Fin 2) // p ≠ 0}` (which is not proper), the four-axis boundary
`A = ((1, 0), (-1, 0), (0, 1), (0, -1))` satisfies `fermatSteinerSum A y > 4` for all `y : Y`
and `fermatSteinerInf A = 4`, so `fermatSteinerSet A = ∅` and `fermatSteinerVecs A = ∅`. -/
private theorem empty_fermatSteinerSet_puncturedPlane_witness :
    let Y := {p : EuclideanSpace ℝ (Fin 2) // p ≠ 0}
    let A : Fin 4 → Y :=
      ![⟨WithLp.toLp 2 ![1, 0], by intro h; simpa using congrArg (fun p ↦ p 0) h⟩,
        ⟨WithLp.toLp 2 ![-1, 0], by intro h; simpa using congrArg (fun p ↦ p 0) h⟩,
        ⟨WithLp.toLp 2 ![0, 1], by intro h; simpa using congrArg (fun p ↦ p 1) h⟩,
        ⟨WithLp.toLp 2 ![0, -1], by intro h; simpa using congrArg (fun p ↦ p 1) h⟩]
    ¬ ProperSpace Y ∧ (∀ y : Y, 4 < fermatSteinerSum A y) ∧
      fermatSteinerInf A = 4 ∧ fermatSteinerSet A = ∅ ∧ fermatSteinerVecs A = ∅ := by
  intro Y A
  have h_gt_four : ∀ y : Y, 4 < fermatSteinerSum A y :=
    four_lt_fermatSteinerSum_puncturedPlane A rfl rfl rfl rfl
  have hinf_eq : fermatSteinerInf A = 4 :=
    fermatSteinerInf_puncturedPlane_eq_four A rfl rfl rfl rfl h_gt_four
  have hset_empty : fermatSteinerSet A = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro y hy
    have hsum := mem_fermatSteinerSet_iff_eq_fermatSteinerInf.mp hy
    linarith [h_gt_four y]
  have hvecs_empty : fermatSteinerVecs A = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro d hd
    obtain ⟨y, hy, _⟩ := hd
    simp [hset_empty] at hy
  exact ⟨not_properSpace_puncturedPlane, h_gt_four, hinf_eq, hset_empty, hvecs_empty⟩

end Witnesses

end PaperLib.Metric

end
