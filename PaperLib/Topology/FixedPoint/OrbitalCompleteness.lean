module

public import Mathlib.Dynamics.FixedPoints.Defs
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Orbital Completeness and Ćirić Quasi-Contractions

Orbits and finite orbit prefixes of a self-map $T : X \to X$, $T$-orbital completeness in uniform
and pseudometric spaces, finite-orbit diameter attainment, separating examples on incomplete
metric spaces, and Ćirić's (1974) fixed-point theorems for single-valued quasi-contractions and
iterated quasi-contractions.

## Main declarations

- `Function.finiteOrbit`, `Function.orbit`: finite orbit prefixes $O_T(x, n) = \{x, \dots, T^n x\}$
  and full forward orbits $O_T(x, +\infty) = \{T^k x : k \in \mathbb{N}\}$ together with
  membership, monotonicity, finiteness, and boundedness APIs.
- `Metric.exists_dist_eq_diam_finiteOrbit`, `Metric.diam_finiteOrbit_le_iff`: finite-orbit
  diameter characterization and attainment.
- `Metric.IsOrbitallyComplete`, `Metric.isOrbitallyComplete_of_completeSpace`,
  `Metric.IsOrbitallyComplete.iterate`, `Metric.isOrbitallyComplete_const`,
  `Metric.isOrbitallyComplete_const_Ioo_not_completeSpace`, `Metric.isOrbitallyComplete_const_Ioo`:
  $T$-orbital completeness, completeness and iterate transfer, and a non-complete orbitally
  complete witness on $(0, 1) \subseteq \mathbb{R}$.
- `Metric.ciricQuasiMax`, `Metric.IsCiricQuasiContractionWith`, `Metric.IsCiricQuasiContraction`,
  `Metric.IsCiricQuasiContractionWith.existsUnique_fixedPt`,
  `Metric.IsCiricQuasiContractionWith.fixedPoint`,
  `Metric.IsCiricQuasiContractionWith.tendsto_iterate`,
  `Metric.IsCiricQuasiContractionWith.dist_iterate_fixedPoint_le`,
  `Metric.IsCiricQuasiContractionWith.existsUnique_fixedPt_of_iterate`: Ćirić's (1974)
  quasi-contractions and fixed-point theorems (Theorems 1 and 2 of Ćirić, 1974).

## References

* Nguyen Van Dung, Poom Kumam, Kanokwan Sitthithakerngkiet, *A generalization of Ćirić fixed
  point theorems*, arXiv:1309.5589 (2013) (source licensed under CC BY 3.0).
-/

public section

open Filter Set
open scoped Topology NNReal Uniformity

/-! ### Finite Orbit Prefixes and Full Orbits -/

namespace Function

section Orbits

variable {X : Type*}

/-- Finite orbit prefix $O_T(x, n) = \{x, Tx, \dots, T^n x\}$ of a self-map $T : X \to X$
starting at $x \in X$. -/
def finiteOrbit (T : X → X) (x : X) (n : ℕ) : Set X :=
  (fun k : ℕ ↦ T^[k] x) '' Set.Iic n

/-- Definitional unfolding of `Function.finiteOrbit`. -/
lemma finiteOrbit_def (T : X → X) (x : X) (n : ℕ) :
    finiteOrbit T x n = (fun k : ℕ ↦ T^[k] x) '' Set.Iic n := by
  rfl

/-- Membership characterization for `Function.finiteOrbit`. -/
@[simp, grind =]
lemma mem_finiteOrbit_iff {T : X → X} {x y : X} {n : ℕ} :
    y ∈ finiteOrbit T x n ↔ ∃ k ≤ n, T^[k] x = y := by
  rw [finiteOrbit_def]
  rfl

/-- The zeroth finite orbit prefix equals the singleton $\{x\}$. -/
@[simp]
lemma finiteOrbit_zero (T : X → X) (x : X) : finiteOrbit T x 0 = {x} := by
  ext y
  simp [eq_comm]

/-- Successor recurrence for `Function.finiteOrbit`. -/
lemma finiteOrbit_succ (T : X → X) (x : X) (n : ℕ) :
    finiteOrbit T x (n + 1) = insert (T^[n + 1] x) (finiteOrbit T x n) := by
  ext y
  simp only [mem_finiteOrbit_iff, Set.mem_insert_iff]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rcases Nat.eq_or_lt_of_le hk with rfl | hlt
    · exact Or.inl rfl
    · exact Or.inr ⟨k, Nat.lt_succ_iff.mp hlt, rfl⟩
  · rintro (rfl | ⟨k, hk, rfl⟩)
    · exact ⟨n + 1, le_rfl, rfl⟩
    · exact ⟨k, Nat.le_succ_of_le hk, rfl⟩

/-- The initial point belongs to every finite orbit prefix. -/
lemma self_mem_finiteOrbit (T : X → X) (x : X) (n : ℕ) : x ∈ finiteOrbit T x n :=
  mem_finiteOrbit_iff.mpr ⟨0, Nat.zero_le n, rfl⟩

/-- Every iterate $T^{[k]}(x)$ with $k \le n$ belongs to `finiteOrbit T x n`. -/
lemma iterate_mem_finiteOrbit (T : X → X) (x : X) {k n : ℕ} (hk : k ≤ n) :
    T^[k] x ∈ finiteOrbit T x n :=
  mem_finiteOrbit_iff.mpr ⟨k, hk, rfl⟩

/-- Every finite orbit prefix is nonempty. -/
lemma nonempty_finiteOrbit (T : X → X) (x : X) (n : ℕ) : (finiteOrbit T x n).Nonempty :=
  ⟨x, self_mem_finiteOrbit T x n⟩

/-- Monotonicity of `Function.finiteOrbit` in the horizon $n$. -/
lemma finiteOrbit_mono (T : X → X) (x : X) {m n : ℕ} (hmn : m ≤ n) :
    finiteOrbit T x m ⊆ finiteOrbit T x n := by
  intro y hy
  obtain ⟨k, hk, rfl⟩ := mem_finiteOrbit_iff.mp hy
  exact iterate_mem_finiteOrbit T x (hk.trans hmn)

/-- Every finite orbit prefix is a finite set. -/
lemma finite_finiteOrbit (T : X → X) (x : X) (n : ℕ) : (finiteOrbit T x n).Finite := by
  rw [finiteOrbit_def]
  exact (Set.finite_Iic n).image _

/-- Every finite orbit prefix in a pseudometric space is bounded. -/
lemma isBounded_finiteOrbit [PseudoMetricSpace X] (T : X → X) (x : X) (n : ℕ) :
    Bornology.IsBounded (finiteOrbit T x n) :=
  (finite_finiteOrbit T x n).isBounded

/-- The finite orbit prefix from $Tx$ of horizon $n$ lies inside the orbit prefix from $x$ of
horizon $n + 1$. -/
lemma finiteOrbit_succ_subset_image (T : X → X) (x : X) (n : ℕ) :
    finiteOrbit T (T x) n ⊆ finiteOrbit T x (n + 1) := by
  intro y hy
  obtain ⟨k, hk, rfl⟩ := mem_finiteOrbit_iff.mp hy
  refine mem_finiteOrbit_iff.mpr ⟨k + 1, Nat.succ_le_succ hk, ?_⟩
  exact (Function.iterate_succ_apply T k x).symm

/-- The full forward orbit $O_T(x, +\infty) = \{T^{[k]}(x) : k \in \mathbb{N}\}$. -/
def orbit (T : X → X) (x : X) : Set X :=
  Set.range (fun k : ℕ ↦ T^[k] x)

/-- Definitional unfolding of `Function.orbit`. -/
lemma orbit_def (T : X → X) (x : X) : orbit T x = Set.range (fun k : ℕ ↦ T^[k] x) := by
  rfl

/-- Membership characterization for `Function.orbit`. -/
@[simp, grind =]
lemma mem_orbit_iff {T : X → X} {x y : X} : y ∈ orbit T x ↔ ∃ k : ℕ, T^[k] x = y := by
  rw [orbit_def]
  rfl

/-- The initial point belongs to the orbit. -/
lemma self_mem_orbit (T : X → X) (x : X) : x ∈ orbit T x :=
  mem_orbit_iff.mpr ⟨0, rfl⟩

/-- Every iterate $T^{[k]}(x)$ belongs to `orbit T x`. -/
lemma iterate_mem_orbit (T : X → X) (x : X) (k : ℕ) : T^[k] x ∈ orbit T x :=
  mem_orbit_iff.mpr ⟨k, rfl⟩

/-- Every full forward orbit is nonempty. -/
lemma nonempty_orbit (T : X → X) (x : X) : (orbit T x).Nonempty :=
  ⟨x, self_mem_orbit T x⟩

/-- Every finite orbit prefix is contained in the full forward orbit. -/
lemma finiteOrbit_subset_orbit (T : X → X) (x : X) (n : ℕ) : finiteOrbit T x n ⊆ orbit T x := by
  intro y hy
  obtain ⟨k, _, rfl⟩ := mem_finiteOrbit_iff.mp hy
  exact iterate_mem_orbit T x k

/-- The orbit of an iterate $T^{[k]}$ is contained in the orbit of $T$. -/
lemma orbit_iterate_subset (T : X → X) (x : X) (k : ℕ) : orbit (T^[k]) x ⊆ orbit T x := by
  intro y hy
  obtain ⟨m, rfl⟩ := mem_orbit_iff.mp hy
  exact mem_orbit_iff.mpr ⟨k * m, by rw [← Function.iterate_mul]⟩

/-- The full orbit of $T$ is $T$-invariant. -/
lemma mapsTo_orbit (T : X → X) (x : X) : Set.MapsTo T (orbit T x) (orbit T x) := by
  intro y hy
  obtain ⟨k, rfl⟩ := mem_orbit_iff.mp hy
  exact mem_orbit_iff.mpr ⟨k + 1, Function.iterate_succ_apply' T k x⟩

end Orbits

end Function

/-! ### Finite Orbit Diameters -/

namespace Metric

section FiniteOrbitDiam

variable {X : Type*} [PseudoMetricSpace X]

/-- Nonnegativity of the diameter of a finite orbit prefix. -/
lemma diam_finiteOrbit_nonneg (T : X → X) (x : X) (n : ℕ) :
    0 ≤ diam (Function.finiteOrbit T x n) :=
  diam_nonneg

/-- Any two iterates up to horizon $n$ are at distance at most $\delta(O_T(x, n))$. -/
lemma dist_iterate_le_diam_finiteOrbit (T : X → X) (x : X) {i j n : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    dist (T^[i] x) (T^[j] x) ≤ diam (Function.finiteOrbit T x n) :=
  dist_le_diam_of_mem (Function.isBounded_finiteOrbit T x n)
    (Function.iterate_mem_finiteOrbit T x hi) (Function.iterate_mem_finiteOrbit T x hj)

/-- Upper-bound characterization of $\delta(O_T(x, n))$ for $r \ge 0$. -/
lemma diam_finiteOrbit_le_iff {T : X → X} {x : X} {n : ℕ} {r : ℝ} (hr : 0 ≤ r) :
    diam (Function.finiteOrbit T x n) ≤ r ↔
      ∀ i ≤ n, ∀ j ≤ n, dist (T^[i] x) (T^[j] x) ≤ r := by
  refine ⟨fun h i hi j hj ↦ (dist_iterate_le_diam_finiteOrbit T x hi hj).trans h, fun h ↦ ?_⟩
  refine diam_le_of_forall_dist_le hr ?_
  intro a ha b hb
  obtain ⟨i, hi, rfl⟩ := Function.mem_finiteOrbit_iff.mp ha
  obtain ⟨j, hj, rfl⟩ := Function.mem_finiteOrbit_iff.mp hb
  exact h i hi j hj

/-- Attainment of the finite orbit diameter $\delta(O_T(x, n))$ by a pair of indices
$i, j \le n$. -/
theorem exists_dist_eq_diam_finiteOrbit (T : X → X) (x : X) (n : ℕ) :
    ∃ i ≤ n, ∃ j ≤ n, dist (T^[i] x) (T^[j] x) = diam (Function.finiteOrbit T x n) := by
  classical
  let S : Finset (ℕ × ℕ) := Finset.Iic n ×ˢ Finset.Iic n
  have hSne : S.Nonempty := ⟨(0, 0), Finset.mem_product.mpr ⟨by simp, by simp⟩⟩
  obtain ⟨⟨i, j⟩, hij, hmax⟩ :=
    S.exists_max_image (fun p : ℕ × ℕ ↦ dist (T^[p.1] x) (T^[p.2] x)) hSne
  have hi : i ≤ n := Finset.mem_Iic.mp (Finset.mem_product.mp hij).1
  have hj : j ≤ n := Finset.mem_Iic.mp (Finset.mem_product.mp hij).2
  refine ⟨i, hi, j, hj, le_antisymm (dist_iterate_le_diam_finiteOrbit T x hi hj) ?_⟩
  refine diam_le_of_forall_dist_le dist_nonneg ?_
  intro a ha b hb
  obtain ⟨k, hk, rfl⟩ := Function.mem_finiteOrbit_iff.mp ha
  obtain ⟨l, hl, rfl⟩ := Function.mem_finiteOrbit_iff.mp hb
  exact hmax (k, l) (Finset.mem_product.mpr ⟨Finset.mem_Iic.mpr hk, Finset.mem_Iic.mpr hl⟩)

/-- Monotonicity of $\delta(O_T(x, n))$ in the horizon $n$. -/
lemma diam_finiteOrbit_mono (T : X → X) (x : X) {m n : ℕ} (hmn : m ≤ n) :
    diam (Function.finiteOrbit T x m) ≤ diam (Function.finiteOrbit T x n) :=
  diam_mono (Function.finiteOrbit_mono T x hmn) (Function.isBounded_finiteOrbit T x n)

/-- The diameter of the zeroth orbit prefix $O_T(x, 0)$ is zero. -/
lemma diam_finiteOrbit_zero (T : X → X) (x : X) :
    diam (Function.finiteOrbit T x 0) = 0 := by
  rw [Function.finiteOrbit_zero, diam_singleton]

/-- The diameter of $O_T(x, 1) = \{x, Tx\}$ equals $d(x, Tx)$. -/
@[simp]
lemma diam_finiteOrbit_one (T : X → X) (x : X) :
    diam (Function.finiteOrbit T x 1) = dist x (T x) := by
  refine le_antisymm ?_ (dist_iterate_le_diam_finiteOrbit T x (i := 0) (j := 1) (by omega) le_rfl)
  refine (diam_finiteOrbit_le_iff dist_nonneg).mpr fun i hi j hj ↦ ?_
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
  · simp
  · exact le_rfl
  · simp [dist_comm]
  · simp

end FiniteOrbitDiam

/-! ### $T$-Orbital Completeness -/

section OrbitalCompleteness

/-- A uniform space $(X, \mathcal{U})$ is *$T$-orbitally complete* with respect to a self-map
$T : X \to X$ if every Cauchy sequence taking values in an orbit $O_T(x, +\infty)$ converges in
$X$. -/
def IsOrbitallyComplete {X : Type*} [UniformSpace X] (T : X → X) : Prop :=
  ∀ x : X, ∀ u : ℕ → X, (∀ n, u n ∈ Function.orbit T x) → CauchySeq u →
    ∃ p : X, Tendsto u atTop (𝓝 p)

/-- Definitional unfolding of `Metric.IsOrbitallyComplete`. -/
lemma isOrbitallyComplete_def {X : Type*} [UniformSpace X] (T : X → X) :
    IsOrbitallyComplete T =
      ∀ x : X, ∀ u : ℕ → X, (∀ n, u n ∈ Function.orbit T x) → CauchySeq u →
        ∃ p : X, Tendsto u atTop (𝓝 p) := by
  rfl

/-- Characterization of `Metric.IsOrbitallyComplete`. -/
@[grind =]
lemma isOrbitallyComplete_iff {X : Type*} [UniformSpace X] {T : X → X} :
    IsOrbitallyComplete T ↔
      ∀ x : X, ∀ u : ℕ → X, (∀ n, u n ∈ Function.orbit T x) → CauchySeq u →
        ∃ p : X, Tendsto u atTop (𝓝 p) := by
  rw [isOrbitallyComplete_def]

/-- Every complete uniform (in particular, complete metric) space is $T$-orbitally complete for
every self-mapping $T : X \to X$. -/
theorem isOrbitallyComplete_of_completeSpace {X : Type*} [UniformSpace X] [CompleteSpace X]
    (T : X → X) : IsOrbitallyComplete T :=
  isOrbitallyComplete_iff.mpr fun _ _ _ hu ↦ cauchySeq_tendsto_of_complete hu

/-- Any Cauchy sequence in an orbit $O_T(x, +\infty)$ of a $T$-orbitally complete space converges
in $X$. -/
theorem IsOrbitallyComplete.tendsto_of_cauchySeq {X : Type*} [UniformSpace X] {T : X → X}
    (hT : IsOrbitallyComplete T) {x : X} {u : ℕ → X} (hu_mem : ∀ n, u n ∈ Function.orbit T x)
    (hu : CauchySeq u) : ∃ p : X, Tendsto u atTop (𝓝 p) :=
  (isOrbitallyComplete_iff.mp hT) x u hu_mem hu

/-- If the Picard iterate sequence $(T^{[n]}(x))_{n \ge 0}$ is Cauchy in a $T$-orbitally complete
space, it converges in $X$. -/
theorem IsOrbitallyComplete.tendsto_iterate_of_cauchySeq {X : Type*} [UniformSpace X] {T : X → X}
    (hT : IsOrbitallyComplete T) {x : X} (hcauchy : CauchySeq (fun n ↦ T^[n] x)) :
    ∃ p : X, Tendsto (fun n ↦ T^[n] x) atTop (𝓝 p) :=
  hT.tendsto_of_cauchySeq (Function.iterate_mem_orbit T x) hcauchy

/-- $T$-orbital completeness implies $T^{[k]}$-orbital completeness for every iterate order
$k \in \mathbb{N}$. -/
theorem IsOrbitallyComplete.iterate {X : Type*} [UniformSpace X] {T : X → X}
    (hT : IsOrbitallyComplete T) (k : ℕ) : IsOrbitallyComplete (T^[k]) :=
  isOrbitallyComplete_iff.mpr fun x _ hu_mem hu ↦
    hT.tendsto_of_cauchySeq (fun n ↦ Function.orbit_iterate_subset T x k (hu_mem n)) hu

private lemma tendsto_of_cauchySeq_finite_range {X : Type*} [UniformSpace X] {u : ℕ → X}
    (hu : CauchySeq u) (hfin : (Set.range u).Finite) : ∃ p : X, Tendsto u atTop (𝓝 p) := by
  classical
  have hfreq : ∃ p ∈ Set.range u, ∃ᶠ n in atTop, u n = p := by
    by_contra hnone
    push Not at hnone
    have hev : ∀ᶠ n in atTop, ∀ p ∈ Set.range u, u n ≠ p :=
      hfin.eventually_all.mpr fun p hp ↦ by simpa only [Filter.not_frequently] using hnone p hp
    obtain ⟨n, hn⟩ := hev.exists
    exact hn (u n) (Set.mem_range_self n) rfl
  obtain ⟨p, _, hp⟩ := hfreq
  refine ⟨p, tendsto_iff_eventually.mpr fun s hs ↦ ?_⟩
  obtain ⟨V, hV, hVs⟩ := UniformSpace.mem_nhds_iff.mp hs
  obtain ⟨N, hN⟩ := (_root_.cauchySeq_iff.mp hu) V hV
  obtain ⟨m, hmp, hmN⟩ := (hp.and_eventually (Ici_mem_atTop N)).exists
  refine eventually_atTop.mpr ⟨N, fun n hn ↦ hVs ?_⟩
  exact SetRel.mem_ball.mpr (hmp ▸ hN n hn m hmN)

/-- Every uniform space is orbitally complete for any constant self-mapping $x \mapsto x_0$. -/
theorem isOrbitallyComplete_const {X : Type*} [UniformSpace X] (x₀ : X) :
    IsOrbitallyComplete (fun _ : X ↦ x₀) := by
  rw [isOrbitallyComplete_iff]
  intro x u hu_mem hu
  have hsub : Set.range u ⊆ {x, x₀} := by
    rintro _ ⟨n, rfl⟩
    obtain ⟨k, hk⟩ := Function.mem_orbit_iff.mp (hu_mem n)
    cases k with
    | zero => exact Or.inl hk.symm
    | succ m =>
      rw [Function.iterate_succ_apply'] at hk
      exact Or.inr hk.symm
  exact tendsto_of_cauchySeq_finite_range hu (({x, x₀} : Set X).toFinite.subset hsub)

private lemma not_completeSpace_Ioo : ¬ CompleteSpace (Set.Ioo (0 : ℝ) 1) := by
  intro hcomp
  have hclosed : IsClosed (Set.Ioo (0 : ℝ) 1) :=
    (completeSpace_coe_iff_isComplete.mp hcomp).isClosed
  have h0 : (0 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [← hclosed.closure_eq, closure_Ioo zero_ne_one]
    exact left_mem_Icc.mpr zero_le_one
  exact (lt_irrefl (0 : ℝ)) h0.1

/-- Separating example: the constant map $x \mapsto 1/2$ makes the incomplete metric space
$(0, 1) \subseteq \mathbb{R}$ orbitally complete. -/
theorem isOrbitallyComplete_const_Ioo :
    IsOrbitallyComplete
      (fun _ : Set.Ioo (0 : ℝ) 1 ↦ (⟨1 / 2, by norm_num⟩ : Set.Ioo (0 : ℝ) 1)) :=
  isOrbitallyComplete_const _

/-- Separating witness: $(0, 1) \subseteq \mathbb{R}$ is not complete, yet is orbitally complete
under the constant mapping $x \mapsto 1/2$. -/
theorem isOrbitallyComplete_const_Ioo_not_completeSpace :
    ¬ CompleteSpace (Set.Ioo (0 : ℝ) 1) ∧
      IsOrbitallyComplete
        (fun _ : Set.Ioo (0 : ℝ) 1 ↦ (⟨1 / 2, by norm_num⟩ : Set.Ioo (0 : ℝ) 1)) :=
  ⟨not_completeSpace_Ioo, isOrbitallyComplete_const_Ioo⟩

end OrbitalCompleteness

/-! ### Ćirić (1974) Quasi-Contractions -/

section CiricQuasiMax

variable {X : Type*} [PseudoMetricSpace X]

/-- Ćirić's (1974) five-term displacement quantity
$M_1(x, y) = \max\{d(x, y), d(x, Tx), d(y, Ty), d(x, Ty), d(y, Tx)\}$. -/
noncomputable def ciricQuasiMax (T : X → X) (x y : X) : ℝ :=
  max (dist x y)
    (max (dist x (T x)) (max (dist y (T y)) (max (dist x (T y)) (dist y (T x)))))

/-- Definitional unfolding of `Metric.ciricQuasiMax`. -/
lemma ciricQuasiMax_def (T : X → X) :
    ciricQuasiMax T = fun x y ↦
      max (dist x y)
        (max (dist x (T x)) (max (dist y (T y)) (max (dist x (T y)) (dist y (T x))))) := by
  rfl

/-- Evaluation formula for `Metric.ciricQuasiMax`. -/
@[grind =]
lemma ciricQuasiMax_apply (T : X → X) (x y : X) :
    ciricQuasiMax T x y =
      max (dist x y)
        (max (dist x (T x)) (max (dist y (T y)) (max (dist x (T y)) (dist y (T x))))) := by
  rfl

/-- Nonnegativity of `Metric.ciricQuasiMax`. -/
lemma ciricQuasiMax_nonneg (T : X → X) (x y : X) : 0 ≤ ciricQuasiMax T x y := by
  rw [ciricQuasiMax_apply]
  exact le_max_of_le_left dist_nonneg

/-- Lower bound $d(x, y) \le M_1(x, y)$. -/
lemma dist_le_ciricQuasiMax (T : X → X) (x y : X) : dist x y ≤ ciricQuasiMax T x y := by
  rw [ciricQuasiMax_apply]
  exact le_max_left _ _

/-- Lower bound $d(x, Tx) \le M_1(x, y)$. -/
lemma dist_self_left_le_ciricQuasiMax (T : X → X) (x y : X) :
    dist x (T x) ≤ ciricQuasiMax T x y := by
  rw [ciricQuasiMax_apply]
  exact le_trans (le_max_left _ _) (le_max_right _ _)

/-- Lower bound $d(y, Ty) \le M_1(x, y)$. -/
lemma dist_self_right_le_ciricQuasiMax (T : X → X) (x y : X) :
    dist y (T y) ≤ ciricQuasiMax T x y := by
  rw [ciricQuasiMax_apply]
  exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))

/-- Lower bound $d(x, Ty) \le M_1(x, y)$. -/
lemma dist_cross_left_le_ciricQuasiMax (T : X → X) (x y : X) :
    dist x (T y) ≤ ciricQuasiMax T x y := by
  rw [ciricQuasiMax_apply]
  exact le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))

/-- Lower bound $d(y, Tx) \le M_1(x, y)$. -/
lemma dist_cross_right_le_ciricQuasiMax (T : X → X) (x y : X) :
    dist y (T x) ≤ ciricQuasiMax T x y := by
  rw [ciricQuasiMax_apply]
  exact le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))

/-- Upper-bound equivalence for `Metric.ciricQuasiMax`. -/
lemma ciricQuasiMax_le_iff {T : X → X} {x y : X} {r : ℝ} :
    ciricQuasiMax T x y ≤ r ↔
      dist x y ≤ r ∧ dist x (T x) ≤ r ∧ dist y (T y) ≤ r ∧
        dist x (T y) ≤ r ∧ dist y (T x) ≤ r := by
  simp only [ciricQuasiMax_apply, max_le_iff]

/-- Symmetry of `Metric.ciricQuasiMax` in $x$ and $y$. -/
lemma ciricQuasiMax_comm (T : X → X) (x y : X) :
    ciricQuasiMax T x y = ciricQuasiMax T y x := by
  refine le_antisymm ?_ ?_ <;>
  · rw [ciricQuasiMax_le_iff, dist_comm]
    exact ⟨dist_le_ciricQuasiMax _ _ _, dist_self_right_le_ciricQuasiMax _ _ _,
      dist_self_left_le_ciricQuasiMax _ _ _, dist_cross_right_le_ciricQuasiMax _ _ _,
      dist_cross_left_le_ciricQuasiMax _ _ _⟩

/-- Diagonal value $M_1(x, x) = d(x, Tx)$. -/
@[simp]
lemma ciricQuasiMax_self (T : X → X) (x : X) : ciricQuasiMax T x x = dist x (T x) := by
  refine le_antisymm ?_ (dist_self_left_le_ciricQuasiMax T x x)
  rw [ciricQuasiMax_le_iff, dist_self]
  exact ⟨dist_nonneg, le_rfl, le_rfl, le_rfl, le_rfl⟩

end CiricQuasiMax

section CiricQuasiContraction

variable {X : Type*}

/-- A self-mapping $T : X \to X$ on a pseudometric space is a *Ćirić quasi-contraction with
constant $q \in [0, 1)$* if $d(Tx, Ty) \le q \max\{d(x, y), d(x, Tx), d(y, Ty), d(x, Ty),
d(y, Tx)\}$ for all $x, y \in X$. -/
def IsCiricQuasiContractionWith [PseudoMetricSpace X] (q : ℝ) (T : X → X) : Prop :=
  0 ≤ q ∧ q < 1 ∧ ∀ x y, dist (T x) (T y) ≤ q * ciricQuasiMax T x y

/-- Definitional unfolding of `Metric.IsCiricQuasiContractionWith`. -/
lemma isCiricQuasiContractionWith_def [PseudoMetricSpace X] (q : ℝ) (T : X → X) :
    IsCiricQuasiContractionWith q T =
      (0 ≤ q ∧ q < 1 ∧ ∀ x y, dist (T x) (T y) ≤ q * ciricQuasiMax T x y) := by
  rfl

/-- Characterization of `Metric.IsCiricQuasiContractionWith`. -/
@[grind =]
lemma isCiricQuasiContractionWith_iff [PseudoMetricSpace X] {q : ℝ} {T : X → X} :
    IsCiricQuasiContractionWith q T ↔
      0 ≤ q ∧ q < 1 ∧ ∀ x y, dist (T x) (T y) ≤ q * ciricQuasiMax T x y := by
  rw [isCiricQuasiContractionWith_def]

/-- Nonnegativity of the contraction parameter $q$. -/
lemma IsCiricQuasiContractionWith.nonneg [PseudoMetricSpace X] {q : ℝ} {T : X → X}
    (h : IsCiricQuasiContractionWith q T) : 0 ≤ q :=
  (isCiricQuasiContractionWith_iff.mp h).1

/-- Strict sub-unit bound $q < 1$ on the contraction parameter. -/
lemma IsCiricQuasiContractionWith.lt_one [PseudoMetricSpace X] {q : ℝ} {T : X → X}
    (h : IsCiricQuasiContractionWith q T) : q < 1 :=
  (isCiricQuasiContractionWith_iff.mp h).2.1

/-- Pointwise quasi-contraction inequality. -/
lemma IsCiricQuasiContractionWith.dist_le [PseudoMetricSpace X] {q : ℝ} {T : X → X}
    (h : IsCiricQuasiContractionWith q T) (x y : X) :
    dist (T x) (T y) ≤ q * ciricQuasiMax T x y :=
  (isCiricQuasiContractionWith_iff.mp h).2.2 x y

/-- A self-mapping $T : X \to X$ is a *Ćirić quasi-contraction* if it is a Ćirić
quasi-contraction with some parameter $q \in [0, 1)$. -/
def IsCiricQuasiContraction [PseudoMetricSpace X] (T : X → X) : Prop :=
  ∃ q, IsCiricQuasiContractionWith q T

/-- Definitional unfolding of `Metric.IsCiricQuasiContraction`. -/
lemma isCiricQuasiContraction_def [PseudoMetricSpace X] (T : X → X) :
    IsCiricQuasiContraction T = ∃ q, IsCiricQuasiContractionWith q T := by
  rfl

/-- Characterization of `Metric.IsCiricQuasiContraction`. -/
@[grind =]
lemma isCiricQuasiContraction_iff [PseudoMetricSpace X] {T : X → X} :
    IsCiricQuasiContraction T ↔ ∃ q, IsCiricQuasiContractionWith q T := by
  rw [isCiricQuasiContraction_def]

end CiricQuasiContraction

end Metric

namespace ContractingWith

/-- Every Banach `ContractingWith` map is a Ćirić quasi-contraction. -/
theorem isCiricQuasiContractionWith {X : Type*} [MetricSpace X] {K : ℝ≥0} {T : X → X}
    (hT : ContractingWith K T) : Metric.IsCiricQuasiContractionWith (K : ℝ) T :=
  Metric.isCiricQuasiContractionWith_iff.mpr ⟨K.coe_nonneg, NNReal.coe_lt_one.mpr hT.1,
    fun x y ↦ (hT.dist_le_mul x y).trans
      (mul_le_mul_of_nonneg_left (Metric.dist_le_ciricQuasiMax T x y) K.coe_nonneg)⟩

end ContractingWith

namespace Metric

/-! ### Ćirić (1974) Fixed-Point Theorems -/

namespace IsCiricQuasiContractionWith

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X] {q : ℝ} {T : X → X}

private lemma dist_iterate_succ_le_mul_diam (hT : IsCiricQuasiContractionWith q T) (x : X)
    {a b m : ℕ} (ha : a ≤ m) (hb : b ≤ m) :
    dist (T^[a + 1] x) (T^[b + 1] x) ≤ q * diam (Function.finiteOrbit T x (m + 1)) := by
  have hq0 : 0 ≤ q := hT.nonneg
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
  refine (hT.dist_le (T^[a] x) (T^[b] x)).trans (mul_le_mul_of_nonneg_left ?_ hq0)
  rw [ciricQuasiMax_le_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact dist_iterate_le_diam_finiteOrbit T x (by omega) (by omega)
  · rw [← Function.iterate_succ_apply' T a x]
    exact dist_iterate_le_diam_finiteOrbit T x (by omega) (by omega)
  · rw [← Function.iterate_succ_apply' T b x]
    exact dist_iterate_le_diam_finiteOrbit T x (by omega) (by omega)
  · rw [← Function.iterate_succ_apply' T b x]
    exact dist_iterate_le_diam_finiteOrbit T x (by omega) (by omega)
  · rw [← Function.iterate_succ_apply' T a x]
    exact dist_iterate_le_diam_finiteOrbit T x (by omega) (by omega)

private lemma diam_finiteOrbit_succ_le (hT : IsCiricQuasiContractionWith q T) (x : X) (m : ℕ) :
    diam (Function.finiteOrbit T (T x) m) ≤ q * diam (Function.finiteOrbit T x (m + 1)) := by
  refine (diam_finiteOrbit_le_iff (mul_nonneg hT.nonneg diam_nonneg)).mpr fun a ha b hb ↦ ?_
  rw [← Function.iterate_succ_apply, ← Function.iterate_succ_apply]
  exact hT.dist_iterate_succ_le_mul_diam x ha hb

/-- Finite-orbit diameter bound $\delta(O_T(x, n)) \le \frac{1}{1 - q} d(x, Tx)$ for a Ćirić
quasi-contraction. -/
theorem diam_finiteOrbit_le (hT : IsCiricQuasiContractionWith q T) (x : X) (n : ℕ) :
    diam (Function.finiteOrbit T x n) ≤ 1 / (1 - q) * dist x (T x) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hT.lt_one
  have hle_div : ∀ d : ℝ, d ≤ dist x (T x) + q * d → d ≤ 1 / (1 - q) * dist x (T x) := by
    intro d hd
    have hmul : (1 - q) * d ≤ dist x (T x) := by linarith
    rw [one_div, inv_mul_eq_div]
    exact (le_div_iff₀' h1q).mpr hmul
  obtain ⟨i, hi, j, hj, hij⟩ := exists_dist_eq_diam_finiteOrbit T x n
  rcases Nat.eq_zero_or_pos i with rfl | hi_pos
  · rcases Nat.eq_zero_or_pos j with rfl | hj_pos
    · have h0 : diam (Function.finiteOrbit T x n) = 0 := by simpa using hij.symm
      rw [h0]
      exact mul_nonneg (div_nonneg zero_le_one h1q.le) dist_nonneg
    · obtain ⟨j', hj'_eq⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have hn_pos : 0 < n := Nat.lt_of_lt_of_le hj_pos hj
      obtain ⟨n', hn'_eq⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      rw [hj'_eq] at hij hj
      rw [hn'_eq] at hij hj ⊢
      refine hle_div _ ?_
      have htri : dist x (T^[j' + 1] x) ≤ dist x (T x) + dist (T x) (T^[j' + 1] x) :=
        dist_triangle _ _ _
      have hstep : dist (T^[0 + 1] x) (T^[j' + 1] x) ≤
          q * diam (Function.finiteOrbit T x (n' + 1)) :=
        hT.dist_iterate_succ_le_mul_diam x (Nat.zero_le n') (Nat.succ_le_succ_iff.mp hj)
      rw [zero_add, Function.iterate_one] at hstep
      simp only [Function.iterate_zero_apply] at hij
      linarith
  · rcases Nat.eq_zero_or_pos j with rfl | hj_pos
    · obtain ⟨i', hi'_eq⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      have hn_pos : 0 < n := Nat.lt_of_lt_of_le hi_pos hi
      obtain ⟨n', hn'_eq⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      rw [hi'_eq] at hij hi
      rw [hn'_eq] at hij hi ⊢
      refine hle_div _ ?_
      have htri : dist x (T^[i' + 1] x) ≤ dist x (T x) + dist (T x) (T^[i' + 1] x) :=
        dist_triangle _ _ _
      have hstep : dist (T^[0 + 1] x) (T^[i' + 1] x) ≤
          q * diam (Function.finiteOrbit T x (n' + 1)) :=
        hT.dist_iterate_succ_le_mul_diam x (Nat.zero_le n') (Nat.succ_le_succ_iff.mp hi)
      rw [zero_add, Function.iterate_one] at hstep
      simp only [Function.iterate_zero_apply, dist_comm _ x] at hij
      linarith
    · obtain ⟨i', hi'_eq⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      obtain ⟨j', hj'_eq⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have hn_pos : 0 < n := Nat.lt_of_lt_of_le hi_pos hi
      obtain ⟨n', hn'_eq⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      rw [hi'_eq] at hij hi
      rw [hj'_eq] at hij hj
      rw [hn'_eq] at hij hi hj ⊢
      have hstep := hT.dist_iterate_succ_le_mul_diam x (Nat.succ_le_succ_iff.mp hi)
        (Nat.succ_le_succ_iff.mp hj)
      have hzero : diam (Function.finiteOrbit T x (n' + 1)) = 0 := by
        nlinarith [hT.lt_one, diam_nonneg (s := Function.finiteOrbit T x (n' + 1))]
      rw [hzero]
      exact mul_nonneg (div_nonneg zero_le_one h1q.le) dist_nonneg

private lemma dist_iterate_le_pow_diam (hT : IsCiricQuasiContractionWith q T) :
    ∀ (n : ℕ) (x : X) (m : ℕ), n ≤ m →
      dist (T^[n] x) (T^[m] x) ≤ q ^ n * diam (Function.finiteOrbit T x m) := by
  intro n
  induction n with
  | zero =>
    intro x m _
    simp only [Function.iterate_zero_apply, pow_zero, one_mul]
    exact dist_iterate_le_diam_finiteOrbit T x (Nat.zero_le m) le_rfl
  | succ k ih =>
    intro x m hm
    obtain ⟨m', hm'_eq⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [hm'_eq] at hm ⊢
    have hkm' : k ≤ m' := Nat.succ_le_succ_iff.mp hm
    calc dist (T^[k + 1] x) (T^[m' + 1] x)
        = dist (T^[k] (T x)) (T^[m'] (T x)) := by
          rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      _ ≤ q ^ k * diam (Function.finiteOrbit T (T x) m') := ih (T x) m' hkm'
      _ ≤ q ^ k * (q * diam (Function.finiteOrbit T x (m' + 1))) :=
          mul_le_mul_of_nonneg_left (hT.diam_finiteOrbit_succ_le x m') (pow_nonneg hT.nonneg k)
      _ = q ^ (k + 1) * diam (Function.finiteOrbit T x (m' + 1)) := by
          rw [pow_succ]; ring

/-- Quantitative iterate distance bound $d(T^{[n]}(x), T^{[m]}(x)) \le \frac{q^n}{1 - q} d(x, Tx)$
for $n \le m$. -/
theorem dist_iterate_le (hT : IsCiricQuasiContractionWith q T) (x : X) {n m : ℕ} (hnm : n ≤ m) :
    dist (T^[n] x) (T^[m] x) ≤ q ^ n / (1 - q) * dist x (T x) := by
  have h1 := hT.dist_iterate_le_pow_diam n x m hnm
  have h2 := hT.diam_finiteOrbit_le x m
  have hqn : 0 ≤ q ^ n := pow_nonneg hT.nonneg n
  calc dist (T^[n] x) (T^[m] x)
      ≤ q ^ n * diam (Function.finiteOrbit T x m) := h1
    _ ≤ q ^ n * (1 / (1 - q) * dist x (T x)) := mul_le_mul_of_nonneg_left h2 hqn
    _ = q ^ n / (1 - q) * dist x (T x) := by ring

/-- Every Picard orbit $(T^{[n]}(x))_{n \ge 0}$ of a Ćirić quasi-contraction is Cauchy. -/
theorem cauchySeq_iterate (hT : IsCiricQuasiContractionWith q T) (x : X) :
    CauchySeq (fun n ↦ T^[n] x) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have h1q : 0 < 1 - q := sub_pos.mpr hT.lt_one
  have htend : Tendsto (fun n : ℕ ↦ q ^ n / (1 - q) * dist x (T x)) atTop (𝓝 0) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hT.nonneg hT.lt_one
    simpa using (hpow.div_const (1 - q)).mul_const (dist x (T x))
  obtain ⟨N, hN⟩ := (htend.eventually (Iio_mem_nhds hε)).exists
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  rcases le_total m n with hmn | hnm
  · calc dist (T^[m] x) (T^[n] x)
        ≤ q ^ m / (1 - q) * dist x (T x) := hT.dist_iterate_le x hmn
      _ ≤ q ^ N / (1 - q) * dist x (T x) := by
        have hpow : q ^ m ≤ q ^ N := pow_le_pow_of_le_one hT.nonneg hT.lt_one.le hm
        gcongr
      _ < ε := hN
  · calc dist (T^[m] x) (T^[n] x) = dist (T^[n] x) (T^[m] x) := dist_comm _ _
      _ ≤ q ^ n / (1 - q) * dist x (T x) := hT.dist_iterate_le x hnm
      _ ≤ q ^ N / (1 - q) * dist x (T x) := by
        have hpow : q ^ n ≤ q ^ N := pow_le_pow_of_le_one hT.nonneg hT.lt_one.le hn
        gcongr
      _ < ε := hN

end PseudoMetric

section MetricSpace

variable {X : Type*} [MetricSpace X] {q : ℝ} {T : X → X}

/-- A Ćirić quasi-contraction admits at most one fixed point. -/
theorem eq_of_isFixedPt (hT : IsCiricQuasiContractionWith q T) {p₁ p₂ : X}
    (hp₁ : Function.IsFixedPt T p₁) (hp₂ : Function.IsFixedPt T p₂) : p₁ = p₂ := by
  have hmax : ciricQuasiMax T p₁ p₂ = dist p₁ p₂ := by
    refine le_antisymm ?_ (dist_le_ciricQuasiMax T p₁ p₂)
    rw [ciricQuasiMax_le_iff, hp₁.eq, hp₂.eq, dist_self, dist_self, dist_comm p₂ p₁]
    exact ⟨le_rfl, dist_nonneg, dist_nonneg, le_rfl, le_rfl⟩
  have hle : dist p₁ p₂ ≤ q * dist p₁ p₂ := by
    calc dist p₁ p₂ = dist (T p₁) (T p₂) := by rw [hp₁.eq, hp₂.eq]
      _ ≤ q * ciricQuasiMax T p₁ p₂ := hT.dist_le p₁ p₂
      _ = q * dist p₁ p₂ := by rw [hmax]
  exact dist_le_zero.mp (by nlinarith [hT.lt_one, dist_nonneg (x := p₁) (y := p₂)])

private lemma isFixedPt_of_tendsto_iterate (hT : IsCiricQuasiContractionWith q T) {x xStar : X}
    (hlim : Tendsto (fun n ↦ T^[n] x) atTop (𝓝 xStar)) : Function.IsFixedPt T xStar := by
  have hlim1 : Tendsto (fun n ↦ T^[n + 1] x) atTop (𝓝 xStar) :=
    (tendsto_add_atTop_iff_nat 1).mpr hlim
  have hbound : ∀ n : ℕ, dist xStar (T xStar) ≤ dist xStar (T^[n + 1] x) +
      q * ciricQuasiMax T (T^[n] x) xStar := fun n ↦ by
    calc dist xStar (T xStar)
        ≤ dist xStar (T^[n + 1] x) + dist (T^[n + 1] x) (T xStar) := dist_triangle _ _ _
      _ = dist xStar (T^[n + 1] x) + dist (T (T^[n] x)) (T xStar) := by
          rw [Function.iterate_succ_apply']
      _ ≤ dist xStar (T^[n + 1] x) + q * ciricQuasiMax T (T^[n] x) xStar :=
          add_le_add le_rfl (hT.dist_le _ _)
  have hd0 : Tendsto (fun n : ℕ ↦ dist (T^[n] x) xStar) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hlim
  have hd0' : Tendsto (fun n : ℕ ↦ dist xStar (T^[n + 1] x)) atTop (𝓝 0) := by
    simpa only [dist_comm] using tendsto_iff_dist_tendsto_zero.mp hlim1
  have hstep : Tendsto (fun n : ℕ ↦ dist (T^[n] x) (T^[n + 1] x)) atTop (𝓝 0) := by
    simpa only [dist_self] using hlim.dist hlim1
  have hcross1 : Tendsto (fun n : ℕ ↦ dist (T^[n] x) (T xStar)) atTop (𝓝 (dist xStar (T xStar))) :=
    hlim.dist tendsto_const_nhds
  have hmax : Tendsto (fun n ↦ ciricQuasiMax T (T^[n] x) xStar) atTop
      (𝓝 (dist xStar (T xStar))) := by
    have h1 : Tendsto (fun n ↦ max (dist (T^[n] x) (T xStar)) (dist xStar (T^[n + 1] x)))
        atTop (𝓝 (max (dist xStar (T xStar)) 0)) := hcross1.max hd0'
    have h2 : Tendsto (fun n ↦ max (dist xStar (T xStar))
        (max (dist (T^[n] x) (T xStar)) (dist xStar (T^[n + 1] x)))) atTop
        (𝓝 (max (dist xStar (T xStar)) (max (dist xStar (T xStar)) 0))) :=
      tendsto_const_nhds.max h1
    have h3 : Tendsto (fun n ↦ max (dist (T^[n] x) (T^[n + 1] x))
        (max (dist xStar (T xStar)) (max (dist (T^[n] x) (T xStar)) (dist xStar (T^[n + 1] x)))))
        atTop (𝓝 (max 0 (max (dist xStar (T xStar)) (max (dist xStar (T xStar)) 0)))) :=
      hstep.max h2
    have h4 : Tendsto (fun n ↦ ciricQuasiMax T (T^[n] x) xStar) atTop
        (𝓝 (max 0 (max 0 (max (dist xStar (T xStar)) (max (dist xStar (T xStar)) 0))))) := by
      simpa only [ciricQuasiMax_apply, Function.iterate_succ_apply'] using hd0.max h3
    simpa [max_eq_right dist_nonneg, max_self] using h4
  have hrhs : Tendsto (fun n ↦ dist xStar (T^[n + 1] x) + q * ciricQuasiMax T (T^[n] x) xStar)
      atTop (𝓝 (0 + q * dist xStar (T xStar))) :=
    hd0'.add (tendsto_const_nhds.mul hmax)
  have hle : dist xStar (T xStar) ≤ 0 + q * dist xStar (T xStar) :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hrhs (Eventually.of_forall hbound)
  have hzero : dist xStar (T xStar) = 0 := by
    nlinarith [hT.lt_one, dist_nonneg (x := xStar) (y := T xStar)]
  exact (dist_eq_zero.mp hzero).symm

/-- **Ćirić's Fixed-Point Theorem (1974, Theorem 1)**: every Ćirić quasi-contraction on a nonempty
$T$-orbitally complete metric space has a unique fixed point. -/
theorem existsUnique_fixedPt [Nonempty X] (hcomp : IsOrbitallyComplete T)
    (hT : IsCiricQuasiContractionWith q T) : ∃! xStar : X, Function.IsFixedPt T xStar := by
  let x₀ : X := Classical.arbitrary X
  obtain ⟨xStar, hxStar⟩ := hcomp.tendsto_iterate_of_cauchySeq (hT.cauchySeq_iterate x₀)
  exact ⟨xStar, hT.isFixedPt_of_tendsto_iterate hxStar, fun y hy ↦ hT.eq_of_isFixedPt hy
    (hT.isFixedPt_of_tendsto_iterate hxStar)⟩

/-- Distinguished unique fixed point of a Ćirić quasi-contraction on a nonempty $T$-orbitally
complete metric space. -/
noncomputable def fixedPoint [Nonempty X] (hcomp : IsOrbitallyComplete T)
    (hT : IsCiricQuasiContractionWith q T) : X :=
  (hT.existsUnique_fixedPt hcomp).choose

/-- Definitional unfolding of `IsCiricQuasiContractionWith.fixedPoint`. -/
lemma fixedPoint_def [Nonempty X] (hcomp : IsOrbitallyComplete T)
    (hT : IsCiricQuasiContractionWith q T) :
    hT.fixedPoint hcomp = (hT.existsUnique_fixedPt hcomp).choose := by
  rfl

/-- `IsCiricQuasiContractionWith.fixedPoint` is a fixed point of $T$. -/
theorem isFixedPt_fixedPoint [Nonempty X] (hcomp : IsOrbitallyComplete T)
    (hT : IsCiricQuasiContractionWith q T) : Function.IsFixedPt T (hT.fixedPoint hcomp) := by
  rw [fixedPoint_def]
  exact (hT.existsUnique_fixedPt hcomp).choose_spec.1

/-- Uniqueness characterization of `IsCiricQuasiContractionWith.fixedPoint`. -/
theorem eq_fixedPoint_of_isFixedPt [Nonempty X] (hcomp : IsOrbitallyComplete T)
    (hT : IsCiricQuasiContractionWith q T) {y : X} (hy : Function.IsFixedPt T y) :
    y = hT.fixedPoint hcomp := by
  rw [fixedPoint_def]
  exact (hT.existsUnique_fixedPt hcomp).choose_spec.2 y hy

/-- The fixed-point set of a Ćirić quasi-contraction is a singleton. -/
theorem fixedPoints_eq_singleton [Nonempty X] (hcomp : IsOrbitallyComplete T)
    (hT : IsCiricQuasiContractionWith q T) : Function.fixedPoints T = {hT.fixedPoint hcomp} := by
  ext y
  exact ⟨fun hy ↦ hT.eq_fixedPoint_of_isFixedPt hcomp hy,
    fun hy ↦ hy ▸ hT.isFixedPt_fixedPoint hcomp⟩

/-- Every Picard orbit $(T^{[n]}(x))_{n \ge 0}$ of a Ćirić quasi-contraction converges to the
unique fixed point. -/
theorem tendsto_iterate [Nonempty X] (hcomp : IsOrbitallyComplete T)
    (hT : IsCiricQuasiContractionWith q T) (x : X) :
    Tendsto (fun n ↦ T^[n] x) atTop (𝓝 (hT.fixedPoint hcomp)) := by
  obtain ⟨p, hp⟩ := hcomp.tendsto_iterate_of_cauchySeq (hT.cauchySeq_iterate x)
  rwa [hT.eq_fixedPoint_of_isFixedPt hcomp (hT.isFixedPt_of_tendsto_iterate hp)] at hp

/-- A priori error bound $d(T^{[n]}(x), x^\ast) \le \frac{q^n}{1 - q} d(x, Tx)$ for Ćirić
quasi-contractions. -/
theorem dist_iterate_fixedPoint_le [Nonempty X] (hcomp : IsOrbitallyComplete T)
    (hT : IsCiricQuasiContractionWith q T) (x : X) (n : ℕ) :
    dist (T^[n] x) (hT.fixedPoint hcomp) ≤ q ^ n / (1 - q) * dist x (T x) := by
  have hlim : Tendsto (fun m ↦ dist (T^[n] x) (T^[m] x)) atTop
      (𝓝 (dist (T^[n] x) (hT.fixedPoint hcomp))) :=
    tendsto_const_nhds.dist (hT.tendsto_iterate hcomp x)
  exact le_of_tendsto hlim ((eventually_ge_atTop n).mono fun m hm ↦ hT.dist_iterate_le x hm)

/-- **Ćirić's Iterated Fixed-Point Theorem (1974, Theorem 2)**: if $T : X \to X$ has $T$-orbitally
complete ambient space $X$ and $T^{[k]}$ ($k \in \mathbb{N}$) is a Ćirić quasi-contraction with
constant $q \in [0, 1)$, then $T$ admits a unique fixed point $x^\ast$. -/
theorem existsUnique_fixedPt_of_iterate [Nonempty X] {k : ℕ} (hcomp : IsOrbitallyComplete T)
    (hT : IsCiricQuasiContractionWith q (T^[k])) : ∃! xStar : X, Function.IsFixedPt T xStar := by
  obtain ⟨xStar, hxfix, hxuniq⟩ := hT.existsUnique_fixedPt (hcomp.iterate k)
  refine ⟨xStar, hxuniq (T xStar) ?_, fun y hy ↦ hxuniq y (hy.iterate k)⟩
  change T^[k] (T xStar) = T xStar
  rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hxfix.eq]

/-- Quantitative iterate error bound for iterated Ćirić quasi-contractions ($k \ge 1$). -/
theorem dist_iterate_fixedPoint_le_of_iterate [Nonempty X] {k : ℕ} (hk : 1 ≤ k)
    (hcomp : IsOrbitallyComplete T) (hT : IsCiricQuasiContractionWith q (T^[k]))
    {xStar : X} (hxStar : Function.IsFixedPt T xStar) (x : X) (n : ℕ) :
    dist (T^[n] x) xStar ≤
      q ^ (n / k) / (1 - q) *
        (Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩
          (fun i : Fin k ↦ dist (T^[i.val] x) (T^[i.val + k] x))) := by
  have hk_pos : 0 < k := hk
  have hxfixk : xStar = hT.fixedPoint (hcomp.iterate k) :=
    hT.eq_fixedPoint_of_isFixedPt (hcomp.iterate k) (hxStar.iterate k)
  let m : ℕ := n / k
  let j : ℕ := n % k
  have hj : j < k := Nat.mod_lt n hk_pos
  have hdecomp : T^[n] x = (T^[k])^[m] (T^[j] x) := by
    rw [← Function.iterate_mul, ← Function.iterate_add_apply]
    have hadd : k * m + j = n := Nat.div_add_mod n k
    rw [hadd]
  have h1 := hT.dist_iterate_fixedPoint_le (hcomp.iterate k) (T^[j] x) m
  rw [← hdecomp, ← hxfixk, ← Function.iterate_add_apply, add_comm k j] at h1
  have hsup : dist (T^[j] x) (T^[j + k] x) ≤
      Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩
        (fun i : Fin k ↦ dist (T^[i.val] x) (T^[i.val + k] x)) :=
    Finset.le_sup' (fun i : Fin k ↦ dist (T^[i.val] x) (T^[i.val + k] x))
      (Finset.mem_univ ⟨j, hj⟩)
  have hcoeff : 0 ≤ q ^ m / (1 - q) :=
    div_nonneg (pow_nonneg hT.nonneg m) (sub_pos.mpr hT.lt_one).le
  exact h1.trans (mul_le_mul_of_nonneg_left hsup hcoeff)

/-- Full-orbit convergence $T^{[n]}(x) \to x^\ast$ for iterated Ćirić quasi-contractions
($k \ge 1$). -/
theorem tendsto_iterate_of_iterate [Nonempty X] {k : ℕ} (hk : 1 ≤ k)
    (hcomp : IsOrbitallyComplete T) (hT : IsCiricQuasiContractionWith q (T^[k]))
    {xStar : X} (hxStar : Function.IsFixedPt T xStar) (x : X) :
    Tendsto (fun n ↦ T^[n] x) atTop (𝓝 xStar) := by
  let M : ℝ := Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩
    (fun i : Fin k ↦ dist (T^[i.val] x) (T^[i.val + k] x))
  have htend_pow : Tendsto (fun m : ℕ ↦ q ^ m / (1 - q) * M) atTop (𝓝 0) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hT.nonneg hT.lt_one
    simpa using (hpow.div_const (1 - q)).mul_const M
  have hdiv : Tendsto (fun n : ℕ ↦ n / k) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨k * b, fun n hn ↦ (Nat.le_div_iff_mul_le hk).mpr
      (by simpa [mul_comm] using hn)⟩
  have hrhs : Tendsto (fun n ↦ q ^ (n / k) / (1 - q) * M) atTop (𝓝 0) :=
    htend_pow.comp hdiv
  refine tendsto_iff_dist_tendsto_zero.mpr ?_
  exact squeeze_zero (fun _ ↦ dist_nonneg)
    (fun n ↦ dist_iterate_fixedPoint_le_of_iterate hk hcomp hT hxStar x n) hrhs

end MetricSpace

end IsCiricQuasiContractionWith

end Metric
