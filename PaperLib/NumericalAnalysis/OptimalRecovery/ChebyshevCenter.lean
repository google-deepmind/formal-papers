module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Chebyshev Eccentricity, Chebyshev Radius, and Minimum Enclosing Balls

Metric, normed-space, one-dimensional, compact, and Hilbert-space theory of Chebyshev eccentricity,
extended and real Chebyshev radii, and Chebyshev centers (minimum enclosing closed-ball centers),
providing the geometric foundation for Golomb--Weinberger and Micchelli--Rivlin optimal recovery.

## Main declarations

- **Core metric definitions and API**:
  `NumericalAnalysis.OptimalRecovery.chebyshevEccentricity`,
  `NumericalAnalysis.OptimalRecovery.chebyshevERadius`,
  `NumericalAnalysis.OptimalRecovery.chebyshevRadius`,
  `NumericalAnalysis.OptimalRecovery.IsChebyshevCenter`,
  `NumericalAnalysis.OptimalRecovery.chebyshevCenters`,
  `NumericalAnalysis.OptimalRecovery.chebyshevEccentricity_empty`,
  `NumericalAnalysis.OptimalRecovery.chebyshevERadius_empty`,
  `NumericalAnalysis.OptimalRecovery.chebyshevRadius_empty`,
  `NumericalAnalysis.OptimalRecovery.chebyshevEccentricity_singleton`,
  `NumericalAnalysis.OptimalRecovery.chebyshevERadius_singleton`,
  `NumericalAnalysis.OptimalRecovery.chebyshevRadius_singleton`,
  `NumericalAnalysis.OptimalRecovery.isChebyshevCenter_singleton`,
  `NumericalAnalysis.OptimalRecovery.chebyshevEccentricity_mono`,
  `NumericalAnalysis.OptimalRecovery.chebyshevERadius_mono`,
  `NumericalAnalysis.OptimalRecovery.chebyshevRadius_nonneg`,
  `NumericalAnalysis.OptimalRecovery.chebyshevRadius_mono`.
- **Diameter bounds and real boundedness bridges**:
  `NumericalAnalysis.OptimalRecovery.ediam_le_two_mul_chebyshevERadius`,
  `NumericalAnalysis.OptimalRecovery.chebyshevERadius_le_ediam`,
  `NumericalAnalysis.OptimalRecovery.chebyshevEccentricity_lt_top_of_isBounded`,
  `NumericalAnalysis.OptimalRecovery.chebyshevERadius_lt_top_of_isBounded`,
  `NumericalAnalysis.OptimalRecovery.chebyshevERadius_lt_top_of_nonempty_of_isBounded`,
  `NumericalAnalysis.OptimalRecovery.ofReal_chebyshevRadius`,
  `NumericalAnalysis.OptimalRecovery.diam_le_two_mul_chebyshevRadius`,
  `NumericalAnalysis.OptimalRecovery.chebyshevRadius_le_diam`,
  `NumericalAnalysis.OptimalRecovery.dist_le_chebyshevRadius_of_isChebyshevCenter`,
  `NumericalAnalysis.OptimalRecovery.isChebyshevCenter_iff_real`,
  `NumericalAnalysis.OptimalRecovery.chebyshevRadius_le_of_forall_dist_le`,
  `NumericalAnalysis.OptimalRecovery.chebyshevRadius_pos_of_nontrivial`.
- **Normed-space invariance, homogeneity, and closed balls**:
  `NumericalAnalysis.OptimalRecovery.chebyshevEccentricity_image_add_left`,
  `NumericalAnalysis.OptimalRecovery.chebyshevERadius_image_add_left`,
  `NumericalAnalysis.OptimalRecovery.chebyshevRadius_image_add_left`,
  `NumericalAnalysis.OptimalRecovery.isChebyshevCenter_image_add_left`,
  `NumericalAnalysis.OptimalRecovery.chebyshevEccentricity_image_smul`,
  `NumericalAnalysis.OptimalRecovery.chebyshevERadius_image_smul`,
  `NumericalAnalysis.OptimalRecovery.chebyshevRadius_image_smul`,
  `NumericalAnalysis.OptimalRecovery.isChebyshevCenter_image_smul`,
  `NumericalAnalysis.OptimalRecovery.chebyshevRadius_closedBall`,
  `NumericalAnalysis.OptimalRecovery.isChebyshevCenter_closedBall`.
- **Exact one-dimensional (`ℝ`) midpoint theorems**:
  `NumericalAnalysis.OptimalRecovery.chebyshevRadius_real_eq`,
  `NumericalAnalysis.OptimalRecovery.chebyshevRadius_real_eq_half_diam`,
  `NumericalAnalysis.OptimalRecovery.isChebyshevCenter_midpoint_real`,
  `NumericalAnalysis.OptimalRecovery.eq_midpoint_of_isChebyshevCenter_real`,
  `NumericalAnalysis.OptimalRecovery.isChebyshevCenter_real_iff`,
  `NumericalAnalysis.OptimalRecovery.chebyshevRadius_Icc`,
  `NumericalAnalysis.OptimalRecovery.isChebyshevCenter_midpoint_Icc`,
  `NumericalAnalysis.OptimalRecovery.chebyshevRadius_uIcc`,
  `NumericalAnalysis.OptimalRecovery.isChebyshevCenter_midpoint_uIcc`,
  `NumericalAnalysis.OptimalRecovery.chebyshevRadius_segment`,
  `NumericalAnalysis.OptimalRecovery.chebyshevRadius_convexHull_pair`,
  `NumericalAnalysis.OptimalRecovery.isChebyshevCenter_midpoint_convexHull_pair`.
- **Compact and finite existence and boundary attainment**:
  `NumericalAnalysis.OptimalRecovery.lipschitzWith_toReal_chebyshevEccentricity`,
  `NumericalAnalysis.OptimalRecovery.exists_isChebyshevCenter_of_isCompact`,
  `NumericalAnalysis.OptimalRecovery.exists_dist_eq_chebyshevRadius_of_isCompact`,
  `NumericalAnalysis.OptimalRecovery.exists_isChebyshevCenter_finset`,
  `NumericalAnalysis.OptimalRecovery.exists_mem_finset_dist_eq_chebyshevRadius`.
- **Hilbert-space existence, uniqueness, convex membership, and concrete witnesses**:
  `NumericalAnalysis.OptimalRecovery.IsChebyshevCenter.eq_of_isBounded`,
  `NumericalAnalysis.OptimalRecovery.chebyshevEccentricity_toReal_midpoint_sq_le`,
  `NumericalAnalysis.OptimalRecovery.existsUnique_isChebyshevCenter`,
  `NumericalAnalysis.OptimalRecovery.chebyshevCenter`,
  `NumericalAnalysis.OptimalRecovery.chebyshevCenter_def`,
  `NumericalAnalysis.OptimalRecovery.isChebyshevCenter_chebyshevCenter`,
  `NumericalAnalysis.OptimalRecovery.eq_chebyshevCenter_of_isChebyshevCenter`,
  `NumericalAnalysis.OptimalRecovery.subset_closedBall_chebyshevCenter`,
  `NumericalAnalysis.OptimalRecovery.chebyshevCenter_empty`,
  `NumericalAnalysis.OptimalRecovery.chebyshevCenter_singleton`,
  `NumericalAnalysis.OptimalRecovery.chebyshevCenter_eq_of_symmetric`,
  `NumericalAnalysis.OptimalRecovery.chebyshevCenter_closedBall`,
  `NumericalAnalysis.OptimalRecovery.IsChebyshevCenter.mem_of_isClosed_convex`,
  `NumericalAnalysis.OptimalRecovery.chebyshevRadius_Ioo_zero_two`,
  `NumericalAnalysis.OptimalRecovery.isChebyshevCenter_Ioo_zero_two`,
  `NumericalAnalysis.OptimalRecovery.chebyshevCenter_pair_neg_one_one`,
  `NumericalAnalysis.OptimalRecovery.chebyshevCenter_euclideanFin2_rightTriangle`.

## References

* Simon-Christian Klein, Thomas Sonar, *Entropy-aware non-oscillatory high-order finite volume
  methods using the Dafermos entropy rate criterion*, arXiv:2302.08971 (2023) (source licensed
  under CC BY 4.0).
-/

public section

open scoped ENNReal RealInnerProductSpace

namespace NumericalAnalysis.OptimalRecovery

/-! ### Core Metric Definitions and Extended-Real API -/

section PseudoMetricSpace

variable {Y : Type*} [PseudoMetricSpace Y]

/-- Extended Chebyshev eccentricity $\mathrm{ecc}_A(y) = \sup_{a \in A} \mathrm{edist}(y, a)$ of a
candidate center `y : Y` relative to a subset `A : Set Y`. -/
@[expose] noncomputable def chebyshevEccentricity (A : Set Y) (y : Y) : ℝ≥0∞ :=
  ⨆ a ∈ A, edist y a

/-- Definitional expansion of `chebyshevEccentricity`. -/
theorem chebyshevEccentricity_def (A : Set Y) (y : Y) :
    chebyshevEccentricity A y = ⨆ a ∈ A, edist y a :=
  rfl

/-- Extended Chebyshev radius $\widehat{\mathrm{rad}}(A) = \inf_{y \in Y} \mathrm{ecc}_A(y)$ of a
subset `A : Set Y` in `Y`. -/
@[expose] noncomputable def chebyshevERadius (A : Set Y) : ℝ≥0∞ :=
  ⨅ y : Y, chebyshevEccentricity A y

/-- Definitional expansion of `chebyshevERadius`. -/
theorem chebyshevERadius_def (A : Set Y) :
    chebyshevERadius A = ⨅ y : Y, chebyshevEccentricity A y :=
  rfl

/-- Real Chebyshev radius $\mathrm{rad}(A)$ of `A : Set Y` in `Y`, defined as the real projection
`(chebyshevERadius A).toReal`. -/
@[expose] noncomputable def chebyshevRadius (A : Set Y) : ℝ :=
  (chebyshevERadius A).toReal

/-- Definitional expansion of `chebyshevRadius`. -/
theorem chebyshevRadius_def (A : Set Y) :
    chebyshevRadius A = (chebyshevERadius A).toReal :=
  rfl

/-- A point `c : Y` is a *Chebyshev center* of `A : Set Y` in `Y` if its Chebyshev eccentricity
attains the extended Chebyshev radius `chebyshevERadius A`. -/
@[expose] def IsChebyshevCenter (A : Set Y) (c : Y) : Prop :=
  chebyshevEccentricity A c = chebyshevERadius A

/-- Definitional expansion of `IsChebyshevCenter`. -/
theorem isChebyshevCenter_def (A : Set Y) (c : Y) :
    IsChebyshevCenter A c ↔ chebyshevEccentricity A c = chebyshevERadius A :=
  Iff.rfl

/-- Set $\mathrm{cent}(A)$ of all Chebyshev centers of `A : Set Y` in `Y`. -/
@[expose] def chebyshevCenters (A : Set Y) : Set Y :=
  {c : Y | IsChebyshevCenter A c}

/-- Definitional expansion of `chebyshevCenters`. -/
theorem chebyshevCenters_def (A : Set Y) :
    chebyshevCenters A = {c : Y | IsChebyshevCenter A c} :=
  rfl

@[simp, grind =]
theorem mem_chebyshevCenters_iff {A : Set Y} {c : Y} :
    c ∈ chebyshevCenters A ↔ IsChebyshevCenter A c :=
  Iff.rfl

/-- Every point's extended distance to an element of `A` is at most its Chebyshev eccentricity. -/
theorem edist_le_chebyshevEccentricity {A : Set Y} {a : Y} (ha : a ∈ A) (y : Y) :
    edist y a ≤ chebyshevEccentricity A y :=
  le_biSup (fun x ↦ edist y x) ha

/-- The extended Chebyshev radius is bounded above by the eccentricity at any candidate center. -/
theorem chebyshevERadius_le_chebyshevEccentricity (A : Set Y) (y : Y) :
    chebyshevERadius A ≤ chebyshevEccentricity A y :=
  iInf_le (chebyshevEccentricity A) y

/-- `c` is a Chebyshev center of `A` iff its eccentricity is at most `chebyshevERadius A`. -/
theorem isChebyshevCenter_iff_le {A : Set Y} {c : Y} :
    IsChebyshevCenter A c ↔ chebyshevEccentricity A c ≤ chebyshevERadius A :=
  ⟨le_of_eq, fun h ↦ le_antisymm h (chebyshevERadius_le_chebyshevEccentricity A c)⟩

/-- `c` is a Chebyshev center of `A` iff it minimizes `chebyshevEccentricity A` over `Y`. -/
theorem isChebyshevCenter_iff_forall_le {A : Set Y} {c : Y} :
    IsChebyshevCenter A c ↔ ∀ y : Y, chebyshevEccentricity A c ≤ chebyshevEccentricity A y := by
  rw [isChebyshevCenter_iff_le, chebyshevERadius_def, le_iInf_iff]

@[simp, grind =]
theorem chebyshevEccentricity_empty (y : Y) :
    chebyshevEccentricity (∅ : Set Y) y = 0 := by
  simp [chebyshevEccentricity_def]

@[simp, grind =]
theorem chebyshevERadius_empty [Nonempty Y] :
    chebyshevERadius (∅ : Set Y) = 0 := by
  simp [chebyshevERadius_def]

@[simp, grind =]
theorem chebyshevRadius_empty :
    chebyshevRadius (∅ : Set Y) = 0 := by
  by_cases hY : Nonempty Y
  · simp [chebyshevRadius_def]
  · have : IsEmpty Y := not_nonempty_iff.mp hY
    simp [chebyshevRadius_def, chebyshevERadius_def]

@[simp]
theorem isChebyshevCenter_empty (c : Y) :
    IsChebyshevCenter (∅ : Set Y) c := by
  have : Nonempty Y := ⟨c⟩
  simp [isChebyshevCenter_def]

@[simp, grind =]
theorem chebyshevEccentricity_singleton (a y : Y) :
    chebyshevEccentricity ({a} : Set Y) y = edist y a := by
  simp [chebyshevEccentricity_def]

@[simp, grind =]
theorem chebyshevERadius_singleton (a : Y) :
    chebyshevERadius ({a} : Set Y) = 0 :=
  le_antisymm (by simpa using chebyshevERadius_le_chebyshevEccentricity ({a} : Set Y) a) zero_le

@[simp, grind =]
theorem chebyshevRadius_singleton (a : Y) :
    chebyshevRadius ({a} : Set Y) = 0 := by
  simp [chebyshevRadius_def]

/-- Every point `a` is a Chebyshev center of the singleton `{a}`. -/
theorem isChebyshevCenter_singleton_self (a : Y) :
    IsChebyshevCenter ({a} : Set Y) a := by
  simp [isChebyshevCenter_def]

/-- Chebyshev eccentricity is monotone under set inclusion. -/
theorem chebyshevEccentricity_mono {A B : Set Y} (hAB : A ⊆ B) (y : Y) :
    chebyshevEccentricity A y ≤ chebyshevEccentricity B y :=
  biSup_mono hAB

/-- The extended Chebyshev radius is monotone under set inclusion. -/
theorem chebyshevERadius_mono {A B : Set Y} (hAB : A ⊆ B) :
    chebyshevERadius A ≤ chebyshevERadius B :=
  iInf_mono fun y ↦ chebyshevEccentricity_mono hAB y

/-- The real Chebyshev radius is always nonnegative. -/
theorem chebyshevRadius_nonneg (A : Set Y) :
    0 ≤ chebyshevRadius A :=
  ENNReal.toReal_nonneg

/-! ### Diameter Comparison and Real Boundedness Bridges -/

/-- In a nonempty ambient pseudometric space, the extended diameter of `A` is at most twice its
extended Chebyshev radius. -/
theorem ediam_le_two_mul_chebyshevERadius (A : Set Y) [Nonempty Y] :
    Metric.ediam A ≤ 2 * chebyshevERadius A := by
  rw [chebyshevERadius_def, ENNReal.mul_iInf (by simp)]
  refine le_iInf fun y ↦ Metric.ediam_le fun a₁ ha₁ a₂ ha₂ ↦ ?_
  calc
    edist a₁ a₂ ≤ edist a₁ y + edist y a₂ := edist_triangle a₁ y a₂
    _ = edist y a₁ + edist y a₂ := by rw [edist_comm a₁ y]
    _ ≤ chebyshevEccentricity A y + chebyshevEccentricity A y :=
      add_le_add (edist_le_chebyshevEccentricity ha₁ y) (edist_le_chebyshevEccentricity ha₂ y)
    _ = 2 * chebyshevEccentricity A y := (two_mul _).symm

/-- The extended Chebyshev radius of any nonempty set is bounded above by its extended diameter. -/
theorem chebyshevERadius_le_ediam {A : Set Y} (hA : A.Nonempty) :
    chebyshevERadius A ≤ Metric.ediam A := by
  obtain ⟨a₀, ha₀⟩ := hA
  refine (chebyshevERadius_le_chebyshevEccentricity A a₀).trans ?_
  exact iSup₂_le fun a ha ↦ Metric.edist_le_ediam_of_mem ha₀ ha

/-- Every bounded subset `A` has finite Chebyshev eccentricity at every point `y : Y`. -/
theorem chebyshevEccentricity_lt_top_of_isBounded {A : Set Y} (hbdd : Bornology.IsBounded A)
    (y : Y) : chebyshevEccentricity A y < ⊤ := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
  · simp
  · have hle : chebyshevEccentricity A y ≤ edist y a₀ + Metric.ediam A := by
      refine iSup₂_le fun a ha ↦ ?_
      exact (edist_triangle y a₀ a).trans
        (add_le_add le_rfl (Metric.edist_le_ediam_of_mem ha₀ ha))
    exact hle.trans_lt (ENNReal.add_lt_top.mpr ⟨edist_lt_top y a₀, hbdd.ediam_ne_top.lt_top⟩)

/-- In a nonempty ambient pseudometric space, every bounded subset has finite extended Chebyshev
radius. -/
theorem chebyshevERadius_lt_top_of_isBounded [Nonempty Y] {A : Set Y}
    (hbdd : Bornology.IsBounded A) : chebyshevERadius A < ⊤ := by
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  exact (chebyshevERadius_le_chebyshevEccentricity A y₀).trans_lt
    (chebyshevEccentricity_lt_top_of_isBounded hbdd y₀)

/-- Every nonempty bounded subset has finite extended Chebyshev radius. -/
theorem chebyshevERadius_lt_top_of_nonempty_of_isBounded {A : Set Y} (hA : A.Nonempty)
    (hbdd : Bornology.IsBounded A) : chebyshevERadius A < ⊤ := by
  have : Nonempty Y := ⟨hA.some⟩
  exact chebyshevERadius_lt_top_of_isBounded hbdd

/-- Monotonicity of the real Chebyshev radius under inclusion into a bounded set `B`. -/
theorem chebyshevRadius_mono {A B : Set Y} (hAB : A ⊆ B) (hbdd : Bornology.IsBounded B) :
    chebyshevRadius A ≤ chebyshevRadius B := by
  by_cases hY : Nonempty Y
  · exact ENNReal.toReal_mono (chebyshevERadius_lt_top_of_isBounded hbdd).ne
      (chebyshevERadius_mono hAB)
  · have hB : B = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun b _ ↦ hY ⟨b⟩
    have hA : A = ∅ := Set.eq_empty_of_subset hAB hB
    simp [hA, hB]

/-- Exact coercion identity between `chebyshevRadius` and `chebyshevERadius` on bounded sets in a
nonempty space. -/
theorem ofReal_chebyshevRadius [Nonempty Y] {A : Set Y} (hbdd : Bornology.IsBounded A) :
    ENNReal.ofReal (chebyshevRadius A) = chebyshevERadius A :=
  ENNReal.ofReal_toReal (chebyshevERadius_lt_top_of_isBounded hbdd).ne

/-- Real diameter bound: for any bounded set `A`, `Metric.diam A ≤ 2 * chebyshevRadius A`. -/
theorem diam_le_two_mul_chebyshevRadius {A : Set Y} (hbdd : Bornology.IsBounded A) :
    Metric.diam A ≤ 2 * chebyshevRadius A := by
  by_cases hY : Nonempty Y
  · have htop : 2 * chebyshevERadius A ≠ ⊤ :=
      ENNReal.mul_ne_top (by simp) (chebyshevERadius_lt_top_of_isBounded hbdd).ne
    have hle := ENNReal.toReal_mono htop (ediam_le_two_mul_chebyshevERadius A)
    simpa [Metric.diam, chebyshevRadius_def, ENNReal.toReal_mul] using hle
  · have hA : A = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun a _ ↦ hY ⟨a⟩
    simp [hA]

/-- For any nonempty bounded set `A`, its real Chebyshev radius is at most its real diameter. -/
theorem chebyshevRadius_le_diam {A : Set Y} (hA : A.Nonempty) (hbdd : Bornology.IsBounded A) :
    chebyshevRadius A ≤ Metric.diam A :=
  ENNReal.toReal_mono hbdd.ediam_ne_top (chebyshevERadius_le_ediam hA)

/-- If every point of `A` lies within real distance `r` (`0 ≤ r`) of some candidate center `y : Y`,
then `chebyshevRadius A ≤ r`. -/
theorem chebyshevRadius_le_of_forall_dist_le {A : Set Y} {y : Y} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ a ∈ A, dist y a ≤ r) : chebyshevRadius A ≤ r := by
  have hecc : chebyshevEccentricity A y ≤ ENNReal.ofReal r := by
    refine iSup₂_le fun a ha ↦ ?_
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal (h a ha)
  have hrad : chebyshevERadius A ≤ ENNReal.ofReal r :=
    (chebyshevERadius_le_chebyshevEccentricity A y).trans hecc
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hrad).trans_eq (ENNReal.toReal_ofReal hr)

/-- Every element of a bounded set `A` lies at distance at most `chebyshevRadius A` from any
Chebyshev center `c` of `A`. -/
theorem dist_le_chebyshevRadius_of_isChebyshevCenter {A : Set Y} (hbdd : Bornology.IsBounded A)
    {c : Y} (hc : IsChebyshevCenter A c) {a : Y} (ha : a ∈ A) :
    dist c a ≤ chebyshevRadius A := by
  have : Nonempty Y := ⟨c⟩
  have he : edist c a ≤ chebyshevERadius A :=
    hc ▸ edist_le_chebyshevEccentricity ha c
  rw [dist_edist, chebyshevRadius_def]
  exact ENNReal.toReal_mono (chebyshevERadius_lt_top_of_isBounded hbdd).ne he

/-- Real metric characterization of Chebyshev centers of bounded sets: `c` is a Chebyshev center of
`A` if and only if every `a ∈ A` lies within closed-ball radius `chebyshevRadius A` of `c`. -/
theorem isChebyshevCenter_iff_real {A : Set Y} (hbdd : Bornology.IsBounded A) {c : Y} :
    IsChebyshevCenter A c ↔ ∀ a ∈ A, dist c a ≤ chebyshevRadius A := by
  constructor
  · exact fun hc a ha ↦ dist_le_chebyshevRadius_of_isChebyshevCenter hbdd hc ha
  · intro h
    have : Nonempty Y := ⟨c⟩
    rw [isChebyshevCenter_iff_le, ← ofReal_chebyshevRadius hbdd, chebyshevEccentricity_def]
    refine iSup₂_le fun a ha ↦ ?_
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal (h a ha)

private lemma eq_zero_of_forall_dist_sq_add_le {A : Set Y} (hAne : A.Nonempty) {m : Y} {δ : ℝ}
    (hδ : 0 ≤ δ) (h : ∀ a ∈ A, dist m a ^ 2 + δ ≤ chebyshevRadius A ^ 2) : δ = 0 := by
  by_contra hne
  have hδ_pos : 0 < δ := lt_of_le_of_ne hδ (Ne.symm hne)
  obtain ⟨a₀, ha₀⟩ := hAne
  have hsub_nonneg : 0 ≤ chebyshevRadius A ^ 2 - δ := by
    have := h a₀ ha₀
    have : 0 ≤ dist m a₀ ^ 2 := sq_nonneg _
    linarith
  have hr_pos : 0 < chebyshevRadius A := by
    have hr_nonneg := chebyshevRadius_nonneg A
    nlinarith
  set r' := Real.sqrt (chebyshevRadius A ^ 2 - δ)
  have hdist : ∀ a ∈ A, dist m a ≤ r' := fun a ha ↦ by
    have hsq : dist m a ^ 2 ≤ chebyshevRadius A ^ 2 - δ := by linarith [h a ha]
    calc
      dist m a = Real.sqrt (dist m a ^ 2) := (Real.sqrt_sq dist_nonneg).symm
      _ ≤ Real.sqrt (chebyshevRadius A ^ 2 - δ) := Real.sqrt_le_sqrt hsq
  have hle : chebyshevRadius A ≤ r' :=
    chebyshevRadius_le_of_forall_dist_le (Real.sqrt_nonneg _) hdist
  have hlt : r' < chebyshevRadius A := by
    calc
      r' < Real.sqrt (chebyshevRadius A ^ 2) :=
        Real.sqrt_lt_sqrt hsub_nonneg (by linarith)
      _ = chebyshevRadius A := Real.sqrt_sq hr_pos.le
  exact lt_irrefl _ (hle.trans_lt hlt)

/-! ### Compact and Finite Existence and Boundary Attainment -/

/-- For any nonempty bounded set `A`, the real Chebyshev eccentricity map
`y ↦ (chebyshevEccentricity A y).toReal` is `1`-Lipschitz on `Y`. -/
theorem lipschitzWith_toReal_chebyshevEccentricity {A : Set Y} (hbdd : Bornology.IsBounded A) :
    LipschitzWith 1 (fun y : Y ↦ (chebyshevEccentricity A y).toReal) := by
  refine LipschitzWith.of_edist_le fun y₁ y₂ ↦ ?_
  have h₁ : (chebyshevEccentricity A y₁).toReal - (chebyshevEccentricity A y₂).toReal ≤
      dist y₁ y₂ := by
    have hle : chebyshevEccentricity A y₁ ≤ edist y₁ y₂ + chebyshevEccentricity A y₂ := by
      refine iSup₂_le fun a ha ↦ ?_
      exact (edist_triangle y₁ y₂ a).trans
        (add_le_add le_rfl (edist_le_chebyshevEccentricity ha y₂))
    have htop : edist y₁ y₂ + chebyshevEccentricity A y₂ ≠ ⊤ :=
      ENNReal.add_ne_top.mpr
        ⟨edist_ne_top y₁ y₂, (chebyshevEccentricity_lt_top_of_isBounded hbdd y₂).ne⟩
    have hreal := ENNReal.toReal_mono htop hle
    rw [ENNReal.toReal_add (edist_ne_top y₁ y₂)
      (chebyshevEccentricity_lt_top_of_isBounded hbdd y₂).ne, ← dist_edist] at hreal
    linarith
  have h₂ : (chebyshevEccentricity A y₂).toReal - (chebyshevEccentricity A y₁).toReal ≤
      dist y₁ y₂ := by
    have hle : chebyshevEccentricity A y₂ ≤ edist y₂ y₁ + chebyshevEccentricity A y₁ := by
      refine iSup₂_le fun a ha ↦ ?_
      exact (edist_triangle y₂ y₁ a).trans
        (add_le_add le_rfl (edist_le_chebyshevEccentricity ha y₁))
    have htop : edist y₂ y₁ + chebyshevEccentricity A y₁ ≠ ⊤ :=
      ENNReal.add_ne_top.mpr
        ⟨edist_ne_top y₂ y₁, (chebyshevEccentricity_lt_top_of_isBounded hbdd y₁).ne⟩
    have hreal := ENNReal.toReal_mono htop hle
    rw [ENNReal.toReal_add (edist_ne_top y₂ y₁)
      (chebyshevEccentricity_lt_top_of_isBounded hbdd y₁).ne, ← dist_edist, dist_comm] at hreal
    linarith
  rw [edist_dist, edist_dist, Real.dist_eq]
  exact ENNReal.ofReal_le_ofReal (abs_sub_le_iff.mpr ⟨h₁, h₂⟩)

/-- In a proper pseudometric space, every nonempty compact set `K` admits a Chebyshev center in
`Y`. -/
theorem exists_isChebyshevCenter_of_isCompact [ProperSpace Y] {K : Set Y} (hKne : K.Nonempty)
    (hK : IsCompact K) : ∃ c : Y, IsChebyshevCenter K c := by
  have hbdd : Bornology.IsBounded K := hK.isBounded
  let f : Y → ℝ := fun y ↦ (chebyshevEccentricity K y).toReal
  have hf_cont : Continuous f := (lipschitzWith_toReal_chebyshevEccentricity hbdd).continuous
  obtain ⟨a₀, ha₀⟩ := hKne
  have hsub_bdd : Bornology.IsBounded {y : Y | f y ≤ f a₀} := by
    refine (Metric.isBounded_closedBall (x := a₀) (r := f a₀)).subset fun y hy ↦ ?_
    rw [Metric.mem_closedBall]
    have ha₀_le : dist y a₀ ≤ f y := by
      rw [dist_edist]
      exact ENNReal.toReal_mono (chebyshevEccentricity_lt_top_of_isBounded hbdd y).ne
        (edist_le_chebyshevEccentricity ha₀ y)
    exact ha₀_le.trans hy
  obtain ⟨c, hc⟩ := hf_cont.exists_forall_le_of_isBounded a₀ hsub_bdd
  refine ⟨c, isChebyshevCenter_iff_forall_le.mpr fun y ↦ ?_⟩
  rw [← ENNReal.ofReal_toReal (chebyshevEccentricity_lt_top_of_isBounded hbdd c).ne,
    ← ENNReal.ofReal_toReal (chebyshevEccentricity_lt_top_of_isBounded hbdd y).ne]
  exact ENNReal.ofReal_le_ofReal (hc y)

/-- For any nonempty compact set `K` and any Chebyshev center `c` of `K`, the Chebyshev radius is
attained at some boundary point `a ∈ K` satisfying `dist c a = chebyshevRadius K`. -/
theorem exists_dist_eq_chebyshevRadius_of_isCompact {K : Set Y} (hKne : K.Nonempty)
    (hK : IsCompact K) {c : Y} (hc : IsChebyshevCenter K c) :
    ∃ a ∈ K, dist c a = chebyshevRadius K := by
  have hbdd : Bornology.IsBounded K := hK.isBounded
  obtain ⟨a, ha, hmax⟩ :=
    hK.exists_isMaxOn hKne (continuous_const.dist continuous_id).continuousOn
  refine ⟨a, ha, le_antisymm (dist_le_chebyshevRadius_of_isChebyshevCenter hbdd hc ha) ?_⟩
  exact chebyshevRadius_le_of_forall_dist_le dist_nonneg fun b hb ↦ hmax hb

/-- In a proper pseudometric space, every nonempty finite set `F : Finset Y` admits a Chebyshev
center in `Y`. -/
theorem exists_isChebyshevCenter_finset [ProperSpace Y] {F : Finset Y} (hF : F.Nonempty) :
    ∃ c : Y, IsChebyshevCenter (F : Set Y) c :=
  exists_isChebyshevCenter_of_isCompact (by exact_mod_cast hF) F.finite_toSet.isCompact

/-- For any nonempty finite set `F : Finset Y` and any Chebyshev center `c` of `F`, some vertex
`a ∈ F` attains `dist c a = chebyshevRadius (F : Set Y)`. -/
theorem exists_mem_finset_dist_eq_chebyshevRadius {F : Finset Y} (hF : F.Nonempty) {c : Y}
    (hc : IsChebyshevCenter (F : Set Y) c) :
    ∃ a ∈ F, dist c a = chebyshevRadius (F : Set Y) := by
  obtain ⟨a, ha, hdist⟩ :=
    exists_dist_eq_chebyshevRadius_of_isCompact (by exact_mod_cast hF) F.finite_toSet.isCompact hc
  exact ⟨a, Finset.mem_coe.mp ha, hdist⟩

end PseudoMetricSpace

/-! ### Strict Metric Space Properties -/

section MetricSpace

variable {Y : Type*} [MetricSpace Y]

@[simp, grind =]
theorem isChebyshevCenter_singleton {a c : Y} :
    IsChebyshevCenter ({a} : Set Y) c ↔ c = a := by
  simp [isChebyshevCenter_def]

@[simp, grind =]
theorem chebyshevCenters_singleton (a : Y) :
    chebyshevCenters ({a} : Set Y) = {a} := by
  ext c
  simp

/-- Every bounded set containing at least two distinct points in a metric space has strictly
positive Chebyshev radius. -/
theorem chebyshevRadius_pos_of_nontrivial {A : Set Y} (hA : A.Nontrivial)
    (hbdd : Bornology.IsBounded A) : 0 < chebyshevRadius A := by
  have hdiam : 0 < Metric.diam A := Metric.diam_pos hA hbdd
  have hle := diam_le_two_mul_chebyshevRadius hbdd
  linarith

end MetricSpace

/-! ### Normed-Space Translation Invariance, Homogeneity, and Closed Balls -/

section SeminormedAddCommGroup

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Translation invariance of Chebyshev eccentricity in a seminormed additive group. -/
@[grind =]
theorem chebyshevEccentricity_image_add_left (v : E) (A : Set E) (y : E) :
    chebyshevEccentricity ((v + ·) '' A) (v + y) = chebyshevEccentricity A y := by
  rw [chebyshevEccentricity_def, chebyshevEccentricity_def, iSup_image]
  refine iSup_congr fun a ↦ iSup_congr fun _ ↦ ?_
  simp

/-- Translation invariance of the extended Chebyshev radius in a seminormed additive group. -/
@[grind =]
theorem chebyshevERadius_image_add_left (v : E) (A : Set E) :
    chebyshevERadius ((v + ·) '' A) = chebyshevERadius A := by
  rw [chebyshevERadius_def, ← (Equiv.addLeft v).iInf_comp, chebyshevERadius_def]
  exact iInf_congr fun y ↦ chebyshevEccentricity_image_add_left v A y

/-- Translation invariance of the real Chebyshev radius in a seminormed additive group. -/
@[grind =]
theorem chebyshevRadius_image_add_left (v : E) (A : Set E) :
    chebyshevRadius ((v + ·) '' A) = chebyshevRadius A := by
  rw [chebyshevRadius_def, chebyshevERadius_image_add_left, chebyshevRadius_def]

/-- Translation equivariance of Chebyshev centers in a seminormed additive group. -/
@[grind =]
theorem isChebyshevCenter_image_add_left {v : E} {A : Set E} {c : E} :
    IsChebyshevCenter ((v + ·) '' A) (v + c) ↔ IsChebyshevCenter A c := by
  rw [isChebyshevCenter_def, chebyshevEccentricity_image_add_left,
    chebyshevERadius_image_add_left, isChebyshevCenter_def]

end SeminormedAddCommGroup

section NormedSpace

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Scalar homogeneity of Chebyshev eccentricity in a real seminormed space. -/
theorem chebyshevEccentricity_image_smul (r : ℝ) (A : Set E) (y : E) :
    chebyshevEccentricity ((r • ·) '' A) (r • y) =
      ENNReal.ofReal |r| * chebyshevEccentricity A y := by
  rw [chebyshevEccentricity_def, chebyshevEccentricity_def, iSup_image, ENNReal.mul_iSup]
  refine iSup_congr fun a ↦ ?_
  rw [ENNReal.mul_iSup]
  refine iSup_congr fun _ ↦ ?_
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
    ENNReal.ofReal_mul (abs_nonneg r)]

/-- Scalar homogeneity of the extended Chebyshev radius for nonempty sets in a real seminormed
space. -/
theorem chebyshevERadius_image_smul {A : Set E} (hA : A.Nonempty) (r : ℝ) :
    chebyshevERadius ((r • ·) '' A) = ENNReal.ofReal |r| * chebyshevERadius A := by
  by_cases hr : r = 0
  · subst hr
    have himg : ((0 : ℝ) • ·) '' A = {(0 : E)} := by
      ext x
      simp [zero_smul, hA]
    rw [himg]
    simp
  · let e : E ≃ E :=
      { toFun := fun y ↦ r • y
        invFun := fun y ↦ r⁻¹ • y
        left_inv := fun y ↦ inv_smul_smul₀ hr y
        right_inv := fun y ↦ smul_inv_smul₀ hr y }
    rw [chebyshevERadius_def, ← e.iInf_comp]
    simp_rw [e, Equiv.coe_fn_mk, chebyshevEccentricity_image_smul]
    rw [← ENNReal.mul_iInf (by simp), chebyshevERadius_def]

/-- Positive/absolute scalar homogeneity of the real Chebyshev radius for nonempty bounded subsets
of a real seminormed space. -/
theorem chebyshevRadius_image_smul {A : Set E} (hA : A.Nonempty) (hbdd : Bornology.IsBounded A)
    (r : ℝ) : chebyshevRadius ((r • ·) '' A) = |r| * chebyshevRadius A := by
  have hbdd_smul : Bornology.IsBounded ((r • ·) '' A) := by
    obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hbdd
    refine Metric.isBounded_iff.mpr ⟨|r| * max C 0, ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, ← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left ((hC hx hy).trans (le_max_left C 0)) (abs_nonneg r)
  have hco := ofReal_chebyshevRadius hbdd_smul
  rw [chebyshevERadius_image_smul hA r, ← ofReal_chebyshevRadius hbdd,
    ← ENNReal.ofReal_mul (abs_nonneg r)] at hco
  have htr := congrArg ENNReal.toReal hco
  rwa [ENNReal.toReal_ofReal (chebyshevRadius_nonneg _),
    ENNReal.toReal_ofReal (mul_nonneg (abs_nonneg r) (chebyshevRadius_nonneg A))] at htr

/-- Nonzero scalar equivariance of Chebyshev centers in a real seminormed space. -/
theorem isChebyshevCenter_image_smul {A : Set E} (hA : A.Nonempty) {r : ℝ} (hr : r ≠ 0) {c : E} :
    IsChebyshevCenter ((r • ·) '' A) (r • c) ↔ IsChebyshevCenter A c := by
  have hpos : ENNReal.ofReal |r| ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (abs_pos.mpr hr)).ne'
  rw [isChebyshevCenter_def, isChebyshevCenter_def, chebyshevEccentricity_image_smul,
    chebyshevERadius_image_smul hA r, ENNReal.mul_right_inj hpos ENNReal.ofReal_ne_top]

end NormedSpace

section NormedAddCommGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]

/-- In any nontrivial real normed space, the Chebyshev radius of a closed ball of radius `r ≥ 0` is
`r`. -/
@[simp, grind =]
theorem chebyshevRadius_closedBall (c : E) {r : ℝ} (hr : 0 ≤ r) :
    chebyshevRadius (Metric.closedBall c r) = r := by
  have hle : chebyshevRadius (Metric.closedBall c r) ≤ r :=
    chebyshevRadius_le_of_forall_dist_le hr fun a ha ↦ by
      rw [dist_comm]
      exact Metric.mem_closedBall.mp ha
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  have hu_norm : 0 < ‖u‖ := norm_pos_iff.mpr hu
  let w : E := ‖u‖⁻¹ • u
  have hw : ‖w‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hu_norm.ne']
  let x₁ : E := c + r • w
  let x₂ : E := c - r • w
  have hx₁ : x₁ ∈ Metric.closedBall c r := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hr, hw, mul_one]
  have hx₂ : x₂ ∈ Metric.closedBall c r := by
    rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg hr, hw, mul_one]
  have hdist : dist x₁ x₂ = 2 * r := by
    have hdiff : x₁ - x₂ = (2 * r) • w := by
      dsimp [x₁, x₂]
      rw [mul_smul, two_smul]
      abel
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), hw,
      mul_one]
  have hdiam_ge : 2 * r ≤ Metric.diam (Metric.closedBall c r) :=
    hdist ▸ Metric.dist_le_diam_of_mem Metric.isBounded_closedBall hx₁ hx₂
  have hdiam_le := diam_le_two_mul_chebyshevRadius (Metric.isBounded_closedBall (x := c) (r := r))
  linarith

/-- In any nontrivial real normed space, the center `c` of a closed ball of radius `r ≥ 0` is a
Chebyshev center of `Metric.closedBall c r`. -/
theorem isChebyshevCenter_closedBall (c : E) {r : ℝ} (hr : 0 ≤ r) :
    IsChebyshevCenter (Metric.closedBall c r) c := by
  rw [isChebyshevCenter_iff_real Metric.isBounded_closedBall, chebyshevRadius_closedBall c hr]
  intro a ha
  rw [dist_comm]
  exact Metric.mem_closedBall.mp ha

end NormedAddCommGroup

/-! ### Exact One-Dimensional (`ℝ`) Midpoint Formulas -/

section Real

/-- On `ℝ`, the Chebyshev radius of any nonempty bounded set `A` equals `(sSup A - sInf A) / 2`. -/
theorem chebyshevRadius_real_eq {A : Set ℝ} (hA : A.Nonempty) (hbdd : Bornology.IsBounded A) :
    chebyshevRadius A = (sSup A - sInf A) / 2 := by
  have hbelow : BddBelow A := hbdd.bddBelow
  have habove : BddAbove A := hbdd.bddAbove
  have ⟨a₀, ha₀⟩ := hA
  have hαβ : sInf A ≤ sSup A := (csInf_le hbelow ha₀).trans (le_csSup habove ha₀)
  refine le_antisymm ?_ ?_
  · refine chebyshevRadius_le_of_forall_dist_le (y := (sInf A + sSup A) / 2) (by linarith)
      fun a ha ↦ ?_
    have h1 : sInf A ≤ a := csInf_le hbelow ha
    have h2 : a ≤ sSup A := le_csSup habove ha
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith
  · have hle_eradius : ENNReal.ofReal ((sSup A - sInf A) / 2) ≤ chebyshevERadius A := by
      refine le_iInf fun y ↦ ?_
      have htop := chebyshevEccentricity_lt_top_of_isBounded hbdd y
      rw [← ENNReal.ofReal_toReal htop.ne]
      refine ENNReal.ofReal_le_ofReal ?_
      set ry := (chebyshevEccentricity A y).toReal
      have hay : ∀ a ∈ A, |y - a| ≤ ry := fun a ha ↦ by
        rw [← Real.dist_eq, dist_edist]
        exact ENNReal.toReal_mono htop.ne (edist_le_chebyshevEccentricity ha y)
      have h_inf : y - ry ≤ sInf A :=
        le_csInf hA fun a ha ↦ by linarith [(abs_le.mp (hay a ha)).2]
      have h_sup : sSup A ≤ y + ry :=
        csSup_le hA fun a ha ↦ by linarith [(abs_le.mp (hay a ha)).1]
      linarith
    have hrad_top := chebyshevERadius_lt_top_of_isBounded hbdd
    exact (ENNReal.toReal_ofReal (by linarith)).symm.trans_le
      (ENNReal.toReal_mono hrad_top.ne hle_eradius)

/-- On `ℝ`, the Chebyshev radius of any nonempty bounded set `A` equals half its diameter. -/
theorem chebyshevRadius_real_eq_half_diam {A : Set ℝ} (hA : A.Nonempty)
    (hbdd : Bornology.IsBounded A) : chebyshevRadius A = Metric.diam A / 2 := by
  have hrad := chebyshevRadius_real_eq hA hbdd
  have hdiam_le : Metric.diam A ≤ sSup A - sInf A := by
    have := diam_le_two_mul_chebyshevRadius hbdd
    linarith
  have hdiam_ge : sSup A - sInf A ≤ Metric.diam A := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨a₁, ha₁, ha₁_lt⟩ :=
      exists_lt_of_csInf_lt hA (lt_add_of_pos_right (sInf A) (half_pos hε))
    obtain ⟨a₂, ha₂, ha₂_gt⟩ := exists_lt_of_lt_csSup hA (sub_lt_self (sSup A) (half_pos hε))
    have hd : dist a₂ a₁ ≤ Metric.diam A := Metric.dist_le_diam_of_mem hbdd ha₂ ha₁
    rw [Real.dist_eq] at hd
    have : a₂ - a₁ ≤ |a₂ - a₁| := le_abs_self _
    linarith
  have hdiam_eq : Metric.diam A = sSup A - sInf A := le_antisymm hdiam_le hdiam_ge
  rw [hdiam_eq, hrad]

/-- On `ℝ`, the midpoint `(sInf A + sSup A) / 2` is a Chebyshev center of every nonempty bounded
set `A`. -/
theorem isChebyshevCenter_midpoint_real {A : Set ℝ} (hA : A.Nonempty)
    (hbdd : Bornology.IsBounded A) : IsChebyshevCenter A ((sInf A + sSup A) / 2) := by
  rw [isChebyshevCenter_iff_real hbdd, chebyshevRadius_real_eq hA hbdd]
  intro a ha
  have h1 : sInf A ≤ a := csInf_le hbdd.bddBelow ha
  have h2 : a ≤ sSup A := le_csSup hbdd.bddAbove ha
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith

/-- Uniqueness on `ℝ`: every Chebyshev center of a nonempty bounded set `A ⊆ ℝ` equals the midpoint
`(sInf A + sSup A) / 2`. -/
theorem eq_midpoint_of_isChebyshevCenter_real {A : Set ℝ} (hA : A.Nonempty)
    (hbdd : Bornology.IsBounded A) {c : ℝ} (hc : IsChebyshevCenter A c) :
    c = (sInf A + sSup A) / 2 := by
  have hrad := chebyshevRadius_real_eq hA hbdd
  have hdist : ∀ a ∈ A, |c - a| ≤ (sSup A - sInf A) / 2 := fun a ha ↦ by
    simpa [Real.dist_eq, hrad] using dist_le_chebyshevRadius_of_isChebyshevCenter hbdd hc ha
  have h_inf : c - (sSup A - sInf A) / 2 ≤ sInf A :=
    le_csInf hA fun a ha ↦ by linarith [(abs_le.mp (hdist a ha)).2]
  have h_sup : sSup A ≤ c + (sSup A - sInf A) / 2 :=
    csSup_le hA fun a ha ↦ by linarith [(abs_le.mp (hdist a ha)).1]
  linarith

/-- Characterization of Chebyshev centers on `ℝ` for nonempty bounded sets. -/
theorem isChebyshevCenter_real_iff {A : Set ℝ} (hA : A.Nonempty) (hbdd : Bornology.IsBounded A)
    {c : ℝ} : IsChebyshevCenter A c ↔ c = (sInf A + sSup A) / 2 :=
  ⟨eq_midpoint_of_isChebyshevCenter_real hA hbdd,
    fun h ↦ h ▸ isChebyshevCenter_midpoint_real hA hbdd⟩

/-- Chebyshev radius of a closed real interval `Set.Icc a b` (`a ≤ b`). -/
theorem chebyshevRadius_Icc {a b : ℝ} (hab : a ≤ b) :
    chebyshevRadius (Set.Icc a b) = (b - a) / 2 := by
  rw [chebyshevRadius_real_eq (Set.nonempty_Icc.mpr hab) (Metric.isBounded_Icc a b), csSup_Icc hab,
    csInf_Icc hab]

/-- The midpoint `(a + b) / 2` is the Chebyshev center of `Set.Icc a b` (`a ≤ b`). -/
theorem isChebyshevCenter_midpoint_Icc {a b : ℝ} (hab : a ≤ b) :
    IsChebyshevCenter (Set.Icc a b) ((a + b) / 2) := by
  have h := isChebyshevCenter_midpoint_real (Set.nonempty_Icc.mpr hab) (Metric.isBounded_Icc a b)
  rwa [csInf_Icc hab, csSup_Icc hab] at h

/-- Chebyshev radius of the unordered closed interval `Set.uIcc a b` in `ℝ`. -/
@[simp, grind =]
theorem chebyshevRadius_uIcc (a b : ℝ) :
    chebyshevRadius (Set.uIcc a b) = |b - a| / 2 := by
  rcases le_total a b with hab | hba
  · rw [Set.uIcc_of_le hab, chebyshevRadius_Icc hab, abs_of_nonneg (sub_nonneg.mpr hab)]
  · rw [Set.uIcc_comm, Set.uIcc_of_le hba, chebyshevRadius_Icc hba, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr hba)]

/-- The midpoint `(a + b) / 2` is the Chebyshev center of `Set.uIcc a b` for any `a, b : ℝ`. -/
theorem isChebyshevCenter_midpoint_uIcc (a b : ℝ) :
    IsChebyshevCenter (Set.uIcc a b) ((a + b) / 2) := by
  rcases le_total a b with hab | hba
  · rw [Set.uIcc_of_le hab]
    exact isChebyshevCenter_midpoint_Icc hab
  · rw [Set.uIcc_comm, Set.uIcc_of_le hba, add_comm a b]
    exact isChebyshevCenter_midpoint_Icc hba

/-- Chebyshev radius of the closed line segment `segment ℝ a b` in `ℝ`. -/
@[simp, grind =]
theorem chebyshevRadius_segment (a b : ℝ) :
    chebyshevRadius (segment ℝ a b) = |b - a| / 2 := by
  rw [segment_eq_uIcc, chebyshevRadius_uIcc]

/-- Chebyshev radius of the convex hull `convexHull ℝ {a, b}` in `ℝ`. -/
@[grind =]
theorem chebyshevRadius_convexHull_pair (a b : ℝ) :
    chebyshevRadius (convexHull ℝ ({a, b} : Set ℝ)) = |b - a| / 2 := by
  rw [convexHull_pair, chebyshevRadius_segment]

/-- The midpoint `(a + b) / 2` is the Chebyshev center of `convexHull ℝ {a, b}` in `ℝ`. -/
theorem isChebyshevCenter_midpoint_convexHull_pair (a b : ℝ) :
    IsChebyshevCenter (convexHull ℝ ({a, b} : Set ℝ)) ((a + b) / 2) := by
  rw [convexHull_pair, segment_eq_uIcc]
  exact isChebyshevCenter_midpoint_uIcc a b

end Real

/-! ### Inner Product and Hilbert Space Uniqueness and Convex Membership -/

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Garkavi uniqueness in inner product spaces**: every nonempty bounded subset `A` of a real
inner product space admits at most one Chebyshev center. -/
theorem IsChebyshevCenter.eq_of_isBounded {A : Set E} (hAne : A.Nonempty)
    (hbdd : Bornology.IsBounded A) {c₁ c₂ : E} (hc₁ : IsChebyshevCenter A c₁)
    (hc₂ : IsChebyshevCenter A c₂) : c₁ = c₂ := by
  let m : E := (2⁻¹ : ℝ) • (c₁ + c₂)
  have hpara : ∀ a ∈ A, dist m a ^ 2 + ‖c₁ - c₂‖ ^ 2 / 4 ≤ chebyshevRadius A ^ 2 := fun a ha ↦ by
    have h₁ : ‖c₁ - a‖ ≤ chebyshevRadius A := by
      simpa [dist_eq_norm] using dist_le_chebyshevRadius_of_isChebyshevCenter hbdd hc₁ ha
    have h₂ : ‖c₂ - a‖ ≤ chebyshevRadius A := by
      simpa [dist_eq_norm] using dist_le_chebyshevRadius_of_isChebyshevCenter hbdd hc₂ ha
    have hsum : (c₁ - a) + (c₂ - a) = (2 : ℝ) • (m - a) := by
      dsimp [m]
      rw [smul_sub, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul, two_smul]
      abel
    have hdiff : (c₁ - a) - (c₂ - a) = c₁ - c₂ := sub_sub_sub_cancel_right c₁ c₂ a
    have hpl := parallelogram_law_with_norm ℝ (c₁ - a) (c₂ - a)
    rw [hsum, hdiff, norm_smul, Real.norm_of_nonneg zero_le_two, mul_pow] at hpl
    have hsq₁ : ‖c₁ - a‖ ^ 2 ≤ chebyshevRadius A ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (c₁ - a), chebyshevRadius_nonneg A]) h₁
    have hsq₂ : ‖c₂ - a‖ ^ 2 ≤ chebyshevRadius A ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (c₂ - a), chebyshevRadius_nonneg A]) h₂
    rw [dist_eq_norm]
    linarith
  have hzero : ‖c₁ - c₂‖ ^ 2 / 4 = 0 :=
    eq_zero_of_forall_dist_sq_add_le hAne (by positivity) hpara
  have hnorm : ‖c₁ - c₂‖ = 0 := by nlinarith [norm_nonneg (c₁ - c₂)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

/-- **Closed-convex membership in Hilbert spaces**: in a complete real inner product space, any
Chebyshev center `c` of a nonempty bounded closed convex set `C` belongs to `C`. -/
theorem IsChebyshevCenter.mem_of_isClosed_convex [CompleteSpace E] {C : Set E}
    (hCne : C.Nonempty) (hbdd : Bornology.IsBounded C) (hcl : IsClosed C) (hconv : Convex ℝ C)
    {c : E} (hc : IsChebyshevCenter C c) : c ∈ C := by
  obtain ⟨p, hp, hp_min⟩ := exists_norm_eq_iInf_of_complete_convex hCne hcl.isComplete hconv c
  have hinner : ∀ a ∈ C, ⟪c - p, a - p⟫ ≤ 0 :=
    (norm_eq_iInf_iff_real_inner_le_zero hconv hp).mp hp_min
  have hpyth : ∀ a ∈ C, dist p a ^ 2 + ‖c - p‖ ^ 2 ≤ chebyshevRadius C ^ 2 := fun a ha ↦ by
    have hca : ‖c - a‖ ≤ chebyshevRadius C := by
      simpa [dist_eq_norm] using dist_le_chebyshevRadius_of_isChebyshevCenter hbdd hc ha
    have hca_sq : ‖c - a‖ ^ 2 ≤ chebyshevRadius C ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (c - a), chebyshevRadius_nonneg C]) hca
    have hexpand : ‖c - a‖ ^ 2 = ‖c - p‖ ^ 2 - 2 * ⟪c - p, a - p⟫ + ‖a - p‖ ^ 2 := by
      have hsub : c - a = (c - p) - (a - p) := (sub_sub_sub_cancel_right c a p).symm
      rw [hsub, norm_sub_sq_real]
    have hpa : ‖a - p‖ = dist p a := by rw [dist_eq_norm, norm_sub_rev]
    rw [hpa] at hexpand
    have hin := hinner a ha
    linarith [hexpand, hca_sq, hin]
  have hzero : ‖c - p‖ ^ 2 = 0 :=
    eq_zero_of_forall_dist_sq_add_le hCne (sq_nonneg _) hpyth
  have hcp : c = p := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))
  exact hcp ▸ hp

/-- Midpoint parallelogram inequality for real Chebyshev eccentricity: in a real inner product
space, `(chebyshevEccentricity A ((2 : ℝ)⁻¹ • (v + w))).toReal ^ 2 + ‖v - w‖ ^ 2 / 4 ≤
((chebyshevEccentricity A v).toReal ^ 2 + (chebyshevEccentricity A w).toReal ^ 2) / 2` for any
nonempty bounded set `A`. -/
theorem chebyshevEccentricity_toReal_midpoint_sq_le {A : Set E}
    (hAne : A.Nonempty) (hbdd : Bornology.IsBounded A) (v w : E) :
    (chebyshevEccentricity A ((2 : ℝ)⁻¹ • (v + w))).toReal ^ 2 + ‖v - w‖ ^ 2 / 4 ≤
      ((chebyshevEccentricity A v).toReal ^ 2 +
        (chebyshevEccentricity A w).toReal ^ 2) / 2 := by
  let m : E := (2 : ℝ)⁻¹ • (v + w)
  let rv : ℝ := (chebyshevEccentricity A v).toReal
  let rw_ : ℝ := (chebyshevEccentricity A w).toReal
  let B : ℝ := (rv ^ 2 + rw_ ^ 2) / 2 - ‖v - w‖ ^ 2 / 4
  have hpoint : ∀ a ∈ A, ‖a - m‖ ^ 2 ≤ B := fun a ha ↦ by
    have hv : ‖a - v‖ ≤ rv := by
      rw [← dist_eq_norm, dist_comm, dist_edist]
      exact ENNReal.toReal_mono (chebyshevEccentricity_lt_top_of_isBounded hbdd v).ne
        (edist_le_chebyshevEccentricity ha v)
    have hw : ‖a - w‖ ≤ rw_ := by
      rw [← dist_eq_norm, dist_comm, dist_edist]
      exact ENNReal.toReal_mono (chebyshevEccentricity_lt_top_of_isBounded hbdd w).ne
        (edist_le_chebyshevEccentricity ha w)
    have hsum : (a - v) + (a - w) = (2 : ℝ) • (a - m) := by
      dsimp only [m]
      rw [smul_sub, smul_smul]
      norm_num
      rw [two_smul]
      abel
    have hdiff : (a - v) - (a - w) = -(v - w) := by abel
    have hpar := parallelogram_law_with_norm ℝ (a - v) (a - w)
    rw [hsum, hdiff, norm_smul, Real.norm_ofNat, mul_pow, norm_neg] at hpar
    have huv := pow_le_pow_left₀ (norm_nonneg _) hv 2
    have huw := pow_le_pow_left₀ (norm_nonneg _) hw 2
    dsimp only [B]
    linarith
  obtain ⟨a₀, ha₀⟩ := hAne
  have hB_nonneg : 0 ≤ B := (sq_nonneg ‖a₀ - m‖).trans (hpoint a₀ ha₀)
  have hecc_le : chebyshevEccentricity A m ≤ ENNReal.ofReal (Real.sqrt B) := by
    refine iSup₂_le fun a ha ↦ ?_
    rw [edist_dist, dist_eq_norm, norm_sub_rev]
    exact ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le (hpoint a ha))
  have hreal_le : (chebyshevEccentricity A m).toReal ≤ Real.sqrt B :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hecc_le).trans_eq
      (ENNReal.toReal_ofReal (Real.sqrt_nonneg B))
  have hsq : (chebyshevEccentricity A m).toReal ^ 2 ≤ B := by
    simpa [Real.sq_sqrt hB_nonneg] using
      pow_le_pow_left₀ ENNReal.toReal_nonneg hreal_le 2
  dsimp only [m, B, rv, rw_] at hsq
  linarith

private lemma norm_sub_sq_le_of_chebyshevRadius {A : Set E} (hAne : A.Nonempty)
    (hbdd : Bornology.IsBounded A) (v w : E) :
    ‖v - w‖ ^ 2 ≤
      2 * (chebyshevEccentricity A v).toReal ^ 2 +
        2 * (chebyshevEccentricity A w).toReal ^ 2 - 4 * chebyshevRadius A ^ 2 := by
  have hmid := chebyshevEccentricity_toReal_midpoint_sq_le hAne hbdd v w
  let m : E := (2 : ℝ)⁻¹ • (v + w)
  have hrad_le : chebyshevRadius A ≤ (chebyshevEccentricity A m).toReal := by
    rw [chebyshevRadius_def]
    exact ENNReal.toReal_mono (chebyshevEccentricity_lt_top_of_isBounded hbdd m).ne
      (chebyshevERadius_le_chebyshevEccentricity A m)
  have hrad_sq : chebyshevRadius A ^ 2 ≤ (chebyshevEccentricity A m).toReal ^ 2 :=
    pow_le_pow_left₀ (chebyshevRadius_nonneg A) hrad_le 2
  dsimp only [m] at hrad_sq
  linarith

/-- **Existence and uniqueness of Chebyshev centers in real Hilbert spaces**: every nonempty
bounded subset `A` of a complete real inner product space admits a unique Chebyshev center. -/
theorem existsUnique_isChebyshevCenter [CompleteSpace E] {A : Set E}
    (hAne : A.Nonempty) (hbdd : Bornology.IsBounded A) :
    ∃! c : E, IsChebyshevCenter A c := by
  let r : ℝ := chebyshevRadius A
  have hchoose : ∀ n : ℕ,
      ∃ v : E, (chebyshevEccentricity A v).toReal < r + 1 / ((n : ℝ) + 1) := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hlt_real : r < r + 1 / ((n : ℝ) + 1) := lt_add_of_pos_right r hpos
    have hsum_pos : 0 < r + 1 / ((n : ℝ) + 1) :=
      lt_of_le_of_lt (chebyshevRadius_nonneg A) hlt_real
    have hlt : chebyshevERadius A < ENNReal.ofReal (r + 1 / ((n : ℝ) + 1)) := by
      rw [← ofReal_chebyshevRadius hbdd]
      exact (ENNReal.ofReal_lt_ofReal_iff hsum_pos).mpr hlt_real
    rw [chebyshevERadius_def, iInf_lt_iff] at hlt
    obtain ⟨v, hv⟩ := hlt
    refine ⟨v, ?_⟩
    have hv_lt := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hv
    rwa [ENNReal.toReal_ofReal hsum_pos.le] at hv_lt
  choose v hv_lt using hchoose
  have hv_ge : ∀ n : ℕ, r ≤ (chebyshevEccentricity A (v n)).toReal := fun n ↦ by
    rw [show r = chebyshevRadius A from rfl, chebyshevRadius_def]
    exact ENNReal.toReal_mono (chebyshevEccentricity_lt_top_of_isBounded hbdd (v n)).ne
      (chebyshevERadius_le_chebyshevEccentricity A (v n))
  have h0 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have htend_upper :
      Filter.Tendsto (fun n : ℕ ↦ r + 1 / ((n : ℝ) + 1)) Filter.atTop (nhds r) := by
    simpa using tendsto_const_nhds.add h0
  have htend_R :
      Filter.Tendsto (fun n : ℕ ↦ (chebyshevEccentricity A (v n)).toReal)
        Filter.atTop (nhds r) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_upper hv_ge
      fun n ↦ (hv_lt n).le
  have htend_sq := htend_R.pow 2
  have hcauchy : CauchySeq v := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    rw [Metric.tendsto_atTop] at htend_sq
    obtain ⟨N, hN⟩ := htend_sq (ε ^ 2 / 4) (by positivity)
    refine ⟨N, fun j hj k hk ↦ ?_⟩
    have hj_bound : (chebyshevEccentricity A (v j)).toReal ^ 2 < r ^ 2 + ε ^ 2 / 4 := by
      have hj' := hN j hj
      rw [Real.dist_eq] at hj'
      linarith [le_abs_self ((chebyshevEccentricity A (v j)).toReal ^ 2 - r ^ 2)]
    have hk_bound : (chebyshevEccentricity A (v k)).toReal ^ 2 < r ^ 2 + ε ^ 2 / 4 := by
      have hk' := hN k hk
      rw [Real.dist_eq] at hk'
      linarith [le_abs_self ((chebyshevEccentricity A (v k)).toReal ^ 2 - r ^ 2)]
    have hpar := norm_sub_sq_le_of_chebyshevRadius hAne hbdd (v j) (v k)
    dsimp only [r] at hj_bound hk_bound
    have hsq_lt : ‖v j - v k‖ ^ 2 < ε ^ 2 := by linarith
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (v j - v k)]
  obtain ⟨c, hc_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hc_real : (chebyshevEccentricity A c).toReal = r :=
    tendsto_nhds_unique
      ((lipschitzWith_toReal_chebyshevEccentricity hbdd).continuous.continuousAt.tendsto.comp
        hc_lim)
      htend_R
  have hc : IsChebyshevCenter A c := by
    rw [isChebyshevCenter_def, ← ofReal_chebyshevRadius hbdd,
      ← ENNReal.ofReal_toReal (chebyshevEccentricity_lt_top_of_isBounded hbdd c).ne, hc_real]
  exact ⟨c, hc, fun c' hc' ↦ hc'.eq_of_isBounded hAne hbdd hc⟩

/-- The unique Chebyshev center of a nonempty bounded subset `A` of a real Hilbert space `E`,
equal to `0` when `A` is empty or unbounded. -/
@[expose] noncomputable def chebyshevCenter [CompleteSpace E] (A : Set E) : E :=
  have := Classical.propDecidable (A.Nonempty ∧ Bornology.IsBounded A)
  if h : A.Nonempty ∧ Bornology.IsBounded A then
    (existsUnique_isChebyshevCenter h.1 h.2).choose
  else 0

/-- Definitional expansion of `chebyshevCenter`. -/
theorem chebyshevCenter_def [CompleteSpace E] (A : Set E) :
    chebyshevCenter A =
      have := Classical.propDecidable (A.Nonempty ∧ Bornology.IsBounded A)
      if h : A.Nonempty ∧ Bornology.IsBounded A then
        (existsUnique_isChebyshevCenter h.1 h.2).choose
      else 0 :=
  rfl

/-- For any nonempty bounded set `A` in a real Hilbert space `E`, `chebyshevCenter A` is a
Chebyshev center of `A`. -/
theorem isChebyshevCenter_chebyshevCenter [CompleteSpace E] {A : Set E} (hAne : A.Nonempty)
    (hbdd : Bornology.IsBounded A) : IsChebyshevCenter A (chebyshevCenter A) := by
  classical
  rw [chebyshevCenter_def, dite_eq_left ⟨hAne, hbdd⟩]
  exact (existsUnique_isChebyshevCenter hAne hbdd).choose_spec.1

/-- Any Chebyshev center of a nonempty bounded set `A` in a real Hilbert space coincides with
`chebyshevCenter A`. -/
theorem eq_chebyshevCenter_of_isChebyshevCenter [CompleteSpace E] {A : Set E}
    (hAne : A.Nonempty) (hbdd : Bornology.IsBounded A) {c : E} (hc : IsChebyshevCenter A c) :
    c = chebyshevCenter A :=
  hc.eq_of_isBounded hAne hbdd (isChebyshevCenter_chebyshevCenter hAne hbdd)

/-- Every bounded subset `A` of a real Hilbert space is contained in the closed ball centered at
`chebyshevCenter A` of radius `chebyshevRadius A`. -/
theorem subset_closedBall_chebyshevCenter [CompleteSpace E] {A : Set E}
    (hbdd : Bornology.IsBounded A) :
    A ⊆ Metric.closedBall (chebyshevCenter A) (chebyshevRadius A) := by
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · exact Set.empty_subset _
  · intro a ha
    rw [Metric.mem_closedBall, dist_comm]
    exact dist_le_chebyshevRadius_of_isChebyshevCenter hbdd
      (isChebyshevCenter_chebyshevCenter hAne hbdd) ha

@[simp, grind =]
theorem chebyshevCenter_empty [CompleteSpace E] :
    chebyshevCenter (∅ : Set E) = 0 := by
  simp [chebyshevCenter_def]

@[simp, grind =]
theorem chebyshevCenter_singleton [CompleteSpace E] (a : E) :
    chebyshevCenter ({a} : Set E) = a :=
  (eq_chebyshevCenter_of_isChebyshevCenter (Set.singleton_nonempty a)
    Bornology.isBounded_singleton (isChebyshevCenter_singleton_self a)).symm

/-- If a nonempty bounded subset `A` of a real Hilbert space is centrally symmetric about `c₀`
in the sense that `2 • c₀ - a ∈ A` for all `a ∈ A`, then `chebyshevCenter A = c₀`. -/
theorem chebyshevCenter_eq_of_symmetric [CompleteSpace E] {A : Set E} {c₀ : E}
    (hAne : A.Nonempty) (hbdd : Bornology.IsBounded A)
    (hsym : ∀ a ∈ A, (2 : ℝ) • c₀ - a ∈ A) : chebyshevCenter A = c₀ := by
  let c : E := chebyshevCenter A
  let c' : E := (2 : ℝ) • c₀ - c
  have hc : IsChebyshevCenter A c := isChebyshevCenter_chebyshevCenter hAne hbdd
  have hc' : IsChebyshevCenter A c' := by
    rw [isChebyshevCenter_iff_real hbdd]
    intro a ha
    have hdist : dist c' a = dist c ((2 : ℝ) • c₀ - a) := by
      rw [dist_eq_norm, dist_eq_norm]
      have heq : c' - a = -(c - ((2 : ℝ) • c₀ - a)) := by
        dsimp only [c']
        abel
      rw [heq, norm_neg]
    rw [hdist]
    exact dist_le_chebyshevRadius_of_isChebyshevCenter hbdd hc (hsym a ha)
  have heq : c' = c := hc'.eq_of_isBounded hAne hbdd hc
  have h2 : (2 : ℝ) • (c - c₀) = 0 := by
    have hsub : ((2 : ℝ) • c₀ - c) - c = 0 := sub_eq_zero.mpr heq
    have hid : (2 : ℝ) • (c - c₀) = -(((2 : ℝ) • c₀ - c) - c) := by
      rw [two_smul, two_smul]
      abel
    rw [hid, hsub, neg_zero]
  exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_left two_ne_zero)

/-- The Chebyshev center of any closed ball `Metric.closedBall c₀ r` (`0 ≤ r`) in a real Hilbert
space `E` is `c₀`. -/
@[simp, grind =]
theorem chebyshevCenter_closedBall [CompleteSpace E] (c₀ : E) {r : ℝ} (hr : 0 ≤ r) :
    chebyshevCenter (Metric.closedBall c₀ r) = c₀ := by
  refine chebyshevCenter_eq_of_symmetric (Metric.nonempty_closedBall.mpr hr)
    Metric.isBounded_closedBall fun u hu ↦ ?_
  rw [Metric.mem_closedBall, dist_eq_norm] at hu ⊢
  have heq : (2 : ℝ) • c₀ - u - c₀ = -(u - c₀) := by rw [two_smul]; abel
  rwa [heq, norm_neg]

end InnerProductSpace

/-! ### Concrete Positive and Sharpness Witnesses -/

section Witnesses

/-- The non-compact open interval `Set.Ioo (0 : ℝ) 2` has Chebyshev radius `1`. -/
theorem chebyshevRadius_Ioo_zero_two :
    chebyshevRadius (Set.Ioo (0 : ℝ) 2) = 1 := by
  have hne : (Set.Ioo (0 : ℝ) 2).Nonempty := Set.nonempty_Ioo.mpr (by norm_num)
  rw [chebyshevRadius_real_eq hne (Metric.isBounded_Ioo 0 2),
    csSup_Ioo (by norm_num : (0 : ℝ) < 2), csInf_Ioo (by norm_num : (0 : ℝ) < 2)]
  norm_num

/-- Positive witness and compactness sharpness counterexample: `1` is the Chebyshev center of
`Set.Ioo (0 : ℝ) 2`, yet no element of `Set.Ioo (0 : ℝ) 2` attains distance equal to
`chebyshevRadius (Set.Ioo (0 : ℝ) 2)`. -/
theorem isChebyshevCenter_Ioo_zero_two :
    IsChebyshevCenter (Set.Ioo (0 : ℝ) 2) 1 ∧
      ∀ a ∈ Set.Ioo (0 : ℝ) 2, dist (1 : ℝ) a < chebyshevRadius (Set.Ioo (0 : ℝ) 2) := by
  have hne : (Set.Ioo (0 : ℝ) 2).Nonempty := Set.nonempty_Ioo.mpr (by norm_num)
  refine ⟨?_, fun a ha ↦ ?_⟩
  · have hc := isChebyshevCenter_midpoint_real hne (Metric.isBounded_Ioo 0 2)
    rw [csInf_Ioo (by norm_num : (0 : ℝ) < 2), csSup_Ioo (by norm_num : (0 : ℝ) < 2)] at hc
    norm_num at hc
    exact hc
  · rw [chebyshevRadius_Ioo_zero_two, Real.dist_eq, abs_lt]
    rcases ha with ⟨ha₀, ha₂⟩
    constructor <;> linarith

/-- Non-convexity sharpness counterexample: the closed bounded two-point set `{(-1 : ℝ), 1}` has
Chebyshev radius `1` and unique Chebyshev center `0`, lying strictly outside `{(-1 : ℝ), 1}`. -/
theorem chebyshevCenter_pair_neg_one_one :
    IsChebyshevCenter ({(-1 : ℝ), 1} : Set ℝ) 0 ∧
      chebyshevRadius ({(-1 : ℝ), 1} : Set ℝ) = 1 ∧
      (∀ c : ℝ, IsChebyshevCenter ({(-1 : ℝ), 1} : Set ℝ) c ↔ c = 0) ∧
      (0 : ℝ) ∉ ({(-1 : ℝ), 1} : Set ℝ) := by
  let S : Set ℝ := {-1, 1}
  have hne : S.Nonempty := ⟨-1, Set.mem_insert (-1) _⟩
  have hbdd : Bornology.IsBounded S := (Set.toFinite S).isCompact.isBounded
  have hinf : sInf S = -1 := by
    refine le_antisymm (csInf_le hbdd.bddBelow (Set.mem_insert (-1) _))
      (le_csInf hne fun x hx ↦ ?_)
    rcases hx with rfl | rfl <;> norm_num
  have hsup : sSup S = 1 := by
    refine le_antisymm (csSup_le hne fun x hx ↦ ?_)
      (le_csSup hbdd.bddAbove (Set.mem_insert_of_mem _ (Set.mem_singleton 1)))
    rcases hx with rfl | rfl <;> norm_num
  have hrad : chebyshevRadius S = 1 := by
    rw [chebyshevRadius_real_eq hne hbdd, hsup, hinf]
    norm_num
  have hiff : ∀ c : ℝ, IsChebyshevCenter S c ↔ c = 0 := fun c ↦ by
    rw [isChebyshevCenter_real_iff hne hbdd, hinf, hsup]
    norm_num
  exact ⟨(hiff 0).mpr rfl, hrad, hiff, by simp⟩

/-- Two-dimensional Euclidean witness on `EuclideanSpace ℝ (Fin 2)`: the right triangle with
vertices `(0, 0)`, `(2, 0)`, `(0, 2)` has irrational Chebyshev radius `Real.sqrt 2` and unique
Chebyshev center `(1, 1)`. -/
theorem chebyshevCenter_euclideanFin2_rightTriangle :
    let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
    let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    let p₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 2]
    let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let T : Set (EuclideanSpace ℝ (Fin 2)) := {p₀, p₁, p₂}
    chebyshevRadius T = Real.sqrt 2 ∧
      IsChebyshevCenter T c ∧
      ∀ y : EuclideanSpace ℝ (Fin 2), IsChebyshevCenter T y ↔ y = c := by
  intro p₀ p₁ p₂ c T
  have hne : T.Nonempty := ⟨p₀, Set.mem_insert p₀ _⟩
  have hbdd : Bornology.IsBounded T := (Set.toFinite T).isCompact.isBounded
  have hdist_p₀ : dist c p₀ = Real.sqrt 2 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    norm_num [c, p₀, Real.dist_eq]
  have hdist_p₁ : dist c p₁ = Real.sqrt 2 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    norm_num [c, p₁, Real.dist_eq]
  have hdist_p₂ : dist c p₂ = Real.sqrt 2 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    norm_num [c, p₂, Real.dist_eq]
  have hdist_p₁₂ : dist p₁ p₂ = 2 * Real.sqrt 2 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    have h8 : ((2 : ℝ) - 0) ^ 2 + (0 - 2) ^ 2 = 2 ^ 2 * 2 := by norm_num
    rw [show dist (p₁ 0) (p₂ 0) ^ 2 + dist (p₁ 1) (p₂ 1) ^ 2 = (2 - 0) ^ 2 + (0 - 2) ^ 2 by
      simp [p₁, p₂, Real.dist_eq], h8, Real.sqrt_mul (by norm_num), Real.sqrt_sq zero_le_two]
  have hrad_le : chebyshevRadius T ≤ Real.sqrt 2 := by
    refine chebyshevRadius_le_of_forall_dist_le (y := c) (Real.sqrt_nonneg _) fun a ha ↦ ?_
    rcases ha with rfl | rfl | rfl
    · exact hdist_p₀.le
    · exact hdist_p₁.le
    · exact hdist_p₂.le
  have hdiam_ge : 2 * Real.sqrt 2 ≤ Metric.diam T :=
    hdist_p₁₂ ▸ Metric.dist_le_diam_of_mem hbdd
      (Set.mem_insert_of_mem _ (Set.mem_insert p₁ _))
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton p₂)))
  have hdiam_le := diam_le_two_mul_chebyshevRadius hbdd
  have hrad : chebyshevRadius T = Real.sqrt 2 := by linarith
  have hc : IsChebyshevCenter T c := by
    rw [isChebyshevCenter_iff_real hbdd, hrad]
    rintro a (rfl | rfl | rfl)
    · exact hdist_p₀.le
    · exact hdist_p₁.le
    · exact hdist_p₂.le
  refine ⟨hrad, hc, fun y ↦ ⟨fun hy ↦ hy.eq_of_isBounded hne hbdd hc, fun hy ↦ hy ▸ hc⟩⟩

end Witnesses

end NumericalAnalysis.OptimalRecovery
