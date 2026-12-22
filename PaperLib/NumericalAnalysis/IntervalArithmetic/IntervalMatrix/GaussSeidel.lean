module

public import PaperLib.NumericalAnalysis.IntervalArithmetic.IntervalMatrix.Basic
public import PaperLib.LinearAlgebra.Matrix.MMatrix
public import PaperLib.LinearAlgebra.Matrix.Substochastic

import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.MonotoneConvergence
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Interval Gauss-Seidel Method and Interval M-Matrices

Linear interval systems `A x = b` over `NumericalAnalysis.IntervalMatrix`, rectangular solution
enclosures and exact hulls, the totalized interval Gauss-Seidel operator (`gaussSeidelRawUpdate`,
`gaussSeidelCoordUpdate`, `gaussSeidelSweep`, `gaussSeidelIter`), spectral characterizations of
weak and nonsingular interval M-matrices, exact hull attainment for nonsingular interval M-matrix
systems `(I - [N_lo, N_hi]) x = b` with `0 ≤ N_lo`, `ρ(N_hi) < 1`, and `0 ≤ b_lo`, monotone
convergence of the interval Gauss-Seidel iterates to the exact solution hull, and non-vacuity and
separation witnesses on `Fin 2`. All results are proved under standard Lean axioms.

## Main declarations

- `NumericalAnalysis.IntervalMatrix.vecMem`, `NumericalAnalysis.IntervalMatrix.loVec`,
  `NumericalAnalysis.IntervalMatrix.hiVec`, `NumericalAnalysis.IntervalMatrix.Subbox`,
  `NumericalAnalysis.IntervalMatrix.linearSolutionSet`,
  `NumericalAnalysis.IntervalMatrix.IsSolutionEnclosure`,
  `NumericalAnalysis.IntervalMatrix.IsSolutionHull`.
- `NumericalAnalysis.IntervalMatrix.intervalSum`, `NumericalAnalysis.IntervalMatrix.invOfPosLo`,
  `NumericalAnalysis.IntervalMatrix.divOfPosLo`, `NumericalAnalysis.IntervalMatrix.clampInterval`,
  `NumericalAnalysis.IntervalMatrix.gaussSeidelRawUpdate`,
  `NumericalAnalysis.IntervalMatrix.gaussSeidelCoordUpdate`,
  `NumericalAnalysis.IntervalMatrix.gaussSeidelSweep`,
  `NumericalAnalysis.IntervalMatrix.gaussSeidelIter`.
- `NumericalAnalysis.IntervalMatrix.perronRoot_smul_of_nonneg`,
  `NumericalAnalysis.IntervalMatrix.perronRoot_mono_of_nonneg`,
  `NumericalAnalysis.IntervalMatrix.diag_le_perronRoot_of_nonneg`,
  `NumericalAnalysis.IntervalMatrix.isNonsingularMMatrix_one_sub_iff_perronRoot_lt_one`,
  `NumericalAnalysis.IntervalMatrix.isMMatrix_one_sub_iff_perronRoot_le_one`,
  `NumericalAnalysis.IntervalMatrix.inv_one_sub_mono_of_perronRoot_lt_one`,
  `NumericalAnalysis.IntervalMatrix.IsIntervalMMatrix`,
  `NumericalAnalysis.IntervalMatrix.IsWeakIntervalMMatrix`,
  `NumericalAnalysis.IntervalMatrix.oneSub`,
  `NumericalAnalysis.IntervalMatrix.isWeakIntervalMMatrix_oneSub_iff`,
  `NumericalAnalysis.IntervalMatrix.isIntervalMMatrix_oneSub_iff`,
  `NumericalAnalysis.IntervalMatrix.diag_lo_pos_oneSub_of_perronRoot_lt_one`,
  `NumericalAnalysis.IntervalMatrix.intervalMMatrixHullBox`,
  `NumericalAnalysis.IntervalMatrix.isSolutionHull_oneSub`,
  `NumericalAnalysis.IntervalMatrix.tendsto_gaussSeidelIter_lo_intervalMMatrixHullBox`,
  `NumericalAnalysis.IntervalMatrix.tendsto_gaussSeidelIter_hi_intervalMMatrixHullBox`.
- `NumericalAnalysis.IntervalMatrix.exists_isIntervalMMatrix_hull_tendsto_fin_two`,
  `NumericalAnalysis.IntervalMatrix.exists_isWeakIntervalMMatrix_not_isIntervalMMatrix_fin_two`.

## References

* Muhammad Maaz, Timothy C. Y. Chan, *Formal Verification of Markov Processes with Learned
  Parameters*, arXiv:2501.15767 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix

namespace NumericalAnalysis.IntervalMatrix

noncomputable section

/-! ### 1. Interval Vectors, Subboxes, Linear Interval Systems, and Hulls -/

section IntervalSystems

variable {ι : Type*}

/-- Componentwise membership of a real vector `c : ι → ℝ` in an interval vector
`b : ι → RealInterval`. -/
def vecMem (b : ι → RealInterval) (c : ι → ℝ) : Prop :=
  ∀ i, (b i).mem (c i)

/-- Definitional expansion of `vecMem`. -/
theorem vecMem_def (b : ι → RealInterval) (c : ι → ℝ) :
    vecMem b c ↔ ∀ i, (b i).mem (c i) := Iff.rfl

/-- Characterization of `vecMem` by componentwise real-interval membership. -/
theorem vecMem_iff (b : ι → RealInterval) (c : ι → ℝ) :
    vecMem b c ↔ ∀ i, (b i).mem (c i) := Iff.rfl

/-- Vector of lower endpoints `(b i).lo` of an interval vector `b`. -/
def loVec (b : ι → RealInterval) : ι → ℝ :=
  fun i ↦ (b i).lo

/-- Definitional expansion of `loVec`. -/
theorem loVec_def (b : ι → RealInterval) : loVec b = fun i ↦ (b i).lo := by rfl

/-- Component evaluation of `loVec`. -/
@[simp, grind =]
theorem loVec_apply (b : ι → RealInterval) (i : ι) : loVec b i = (b i).lo := by rfl

/-- Vector of upper endpoints `(b i).hi` of an interval vector `b`. -/
def hiVec (b : ι → RealInterval) : ι → ℝ :=
  fun i ↦ (b i).hi

/-- Definitional expansion of `hiVec`. -/
theorem hiVec_def (b : ι → RealInterval) : hiVec b = fun i ↦ (b i).hi := by rfl

/-- Component evaluation of `hiVec`. -/
@[simp, grind =]
theorem hiVec_apply (b : ι → RealInterval) (i : ι) : hiVec b i = (b i).hi := by rfl

/-- Every interval vector encloses its lower endpoint vector `loVec b`. -/
theorem vecMem_loVec (b : ι → RealInterval) : vecMem b (loVec b) :=
  fun i ↦ (b i).mem_lo

/-- Every interval vector encloses its upper endpoint vector `hiVec b`. -/
theorem vecMem_hiVec (b : ι → RealInterval) : vecMem b (hiVec b) :=
  fun i ↦ (b i).mem_hi

/-- Every interval vector encloses at least one real vector. -/
theorem vecMem_nonempty (b : ι → RealInterval) : ∃ c : ι → ℝ, vecMem b c :=
  ⟨loVec b, vecMem_loVec b⟩

/-- Subbox inclusion relation `x ⊆ y` on interval vectors. -/
def Subbox (x y : ι → RealInterval) : Prop :=
  ∀ i, (y i).lo ≤ (x i).lo ∧ (x i).hi ≤ (y i).hi

/-- Definitional expansion of `Subbox`. -/
theorem subbox_def (x y : ι → RealInterval) :
    Subbox x y ↔ ∀ i, (y i).lo ≤ (x i).lo ∧ (x i).hi ≤ (y i).hi := Iff.rfl

/-- Reflexivity of `Subbox`. -/
theorem Subbox.refl (x : ι → RealInterval) : Subbox x x :=
  fun _ ↦ ⟨le_rfl, le_rfl⟩

/-- Transitivity of `Subbox`. -/
theorem Subbox.trans {x y z : ι → RealInterval} (hxy : Subbox x y) (hyz : Subbox y z) :
    Subbox x z :=
  fun i ↦ ⟨(hyz i).1.trans (hxy i).1, (hxy i).2.trans (hyz i).2⟩

/-- Antisymmetry of `Subbox`. -/
theorem Subbox.antisymm {x y : ι → RealInterval} (hxy : Subbox x y) (hyx : Subbox y x) :
    x = y := by
  ext i <;> [exact le_antisymm (hyx i).1 (hxy i).1; exact le_antisymm (hxy i).2 (hyx i).2]

/-- Subbox inclusion preserves real-vector membership. -/
theorem Subbox.vecMem_of_subbox {x y : ι → RealInterval} {v : ι → ℝ}
    (hsub : Subbox x y) (hv : vecMem x v) : vecMem y v :=
  fun i ↦ RealInterval.mem_of_le (hsub i).1 (hsub i).2 (hv i)

/-- Subbox inclusion is monotone with respect to coordinate interval radii. -/
theorem Subbox.rad_le_of_subbox {x y : ι → RealInterval}
    (hsub : Subbox x y) (i : ι) : (x i).rad ≤ (y i).rad := by
  rw [RealInterval.rad_def, RealInterval.rad_def]
  linarith [(hsub i).1, (hsub i).2]

variable [Fintype ι]

/-- Solution set `{ x : ι → ℝ | ∃ M ∈ A, ∃ c ∈ b, M *ᵥ x = c }` of an interval linear system. -/
def linearSolutionSet (A : IntervalMatrix ι ι) (b : ι → RealInterval) : Set (ι → ℝ) :=
  { x : ι → ℝ | ∃ M : Matrix ι ι ℝ, A.mem M ∧ ∃ c : ι → ℝ, vecMem b c ∧ M *ᵥ x = c }

/-- Definitional expansion of `linearSolutionSet`. -/
theorem linearSolutionSet_def (A : IntervalMatrix ι ι) (b : ι → RealInterval) :
    linearSolutionSet A b =
      { x : ι → ℝ | ∃ M : Matrix ι ι ℝ, A.mem M ∧ ∃ c : ι → ℝ, vecMem b c ∧ M *ᵥ x = c } := by
  rfl

/-- Characterization of membership in `linearSolutionSet A b`. -/
theorem mem_linearSolutionSet_iff (A : IntervalMatrix ι ι) (b : ι → RealInterval) (x : ι → ℝ) :
    x ∈ linearSolutionSet A b ↔
      ∃ M : Matrix ι ι ℝ, A.mem M ∧ ∃ c : ι → ℝ, vecMem b c ∧ M *ᵥ x = c :=
  Iff.rfl

/-- An interval vector `xBox` is a rectangular enclosure of `linearSolutionSet A b`. -/
def IsSolutionEnclosure (A : IntervalMatrix ι ι) (b xBox : ι → RealInterval) : Prop :=
  ∀ x ∈ linearSolutionSet A b, vecMem xBox x

/-- Definitional expansion of `IsSolutionEnclosure`. -/
theorem isSolutionEnclosure_def (A : IntervalMatrix ι ι) (b xBox : ι → RealInterval) :
    IsSolutionEnclosure A b xBox ↔ ∀ x ∈ linearSolutionSet A b, vecMem xBox x :=
  Iff.rfl

/-- An interval vector `hBox` is the hull (smallest rectangular enclosure) of
`linearSolutionSet A b`. -/
def IsSolutionHull (A : IntervalMatrix ι ι) (b hBox : ι → RealInterval) : Prop :=
  IsSolutionEnclosure A b hBox ∧
    ∀ xBox : ι → RealInterval, IsSolutionEnclosure A b xBox → Subbox hBox xBox

/-- Definitional expansion of `IsSolutionHull`. -/
theorem isSolutionHull_def (A : IntervalMatrix ι ι) (b hBox : ι → RealInterval) :
    IsSolutionHull A b hBox ↔
      IsSolutionEnclosure A b hBox ∧
        ∀ xBox : ι → RealInterval, IsSolutionEnclosure A b xBox → Subbox hBox xBox :=
  Iff.rfl

/-- The hull of an interval linear system solution set is unique whenever it exists. -/
theorem IsSolutionHull.unique {A : IntervalMatrix ι ι} {b hBox₁ hBox₂ : ι → RealInterval}
    (h₁ : IsSolutionHull A b hBox₁) (h₂ : IsSolutionHull A b hBox₂) : hBox₁ = hBox₂ :=
  Subbox.antisymm (h₁.2 hBox₂ h₂.1) (h₂.2 hBox₁ h₁.1)

/-- The hull of `linearSolutionSet A b` has minimal coordinate radius among all enclosures. -/
theorem IsSolutionHull.rad_le {A : IntervalMatrix ι ι} {b hBox xBox : ι → RealInterval}
    (hhull : IsSolutionHull A b hBox) (henc : IsSolutionEnclosure A b xBox) (i : ι) :
    (hBox i).rad ≤ (xBox i).rad :=
  (hhull.2 xBox henc).rad_le_of_subbox i

end IntervalSystems

/-! ### 2. Interval Arithmetic Helpers and the Interval Gauss-Seidel Operator -/

section IntervalGaussSeidel

variable {ι : Type*}

/-- Finite sum of real closed intervals `[∑ i ∈ s, (f i).lo, ∑ i ∈ s, (f i).hi]`. -/
def intervalSum (s : Finset ι) (f : ι → RealInterval) : RealInterval where
  lo := ∑ i ∈ s, (f i).lo
  hi := ∑ i ∈ s, (f i).hi
  le := Finset.sum_le_sum fun i _ ↦ (f i).le

/-- Definitional expansion of `intervalSum`. -/
theorem intervalSum_def (s : Finset ι) (f : ι → RealInterval) :
    intervalSum s f =
      ⟨∑ i ∈ s, (f i).lo, ∑ i ∈ s, (f i).hi, Finset.sum_le_sum fun i _ ↦ (f i).le⟩ := by
  rfl

/-- Lower endpoint of `intervalSum s f`. -/
@[simp, grind =]
theorem intervalSum_lo (s : Finset ι) (f : ι → RealInterval) :
    (intervalSum s f).lo = ∑ i ∈ s, (f i).lo := by rfl

/-- Upper endpoint of `intervalSum s f`. -/
@[simp, grind =]
theorem intervalSum_hi (s : Finset ι) (f : ι → RealInterval) :
    (intervalSum s f).hi = ∑ i ∈ s, (f i).hi := by rfl

/-- Soundness of finite interval summation. -/
theorem mem_intervalSum (s : Finset ι) (f : ι → RealInterval) {x : ι → ℝ}
    (hx : ∀ i ∈ s, (f i).mem (x i)) : (intervalSum s f).mem (∑ i ∈ s, x i) :=
  ⟨Finset.sum_le_sum fun i hi ↦ (hx i hi).1, Finset.sum_le_sum fun i hi ↦ (hx i hi).2⟩

/-- Total interval reciprocal `[I.hi⁻¹, I.lo⁻¹]` for an interval `I` with `0 < I.lo`. -/
def invOfPosLo (I : RealInterval) (hI : 0 < I.lo) : RealInterval :=
  ⟨I.hi⁻¹, I.lo⁻¹, inv_anti₀ hI I.le⟩

/-- Definitional expansion of `invOfPosLo`. -/
theorem invOfPosLo_def (I : RealInterval) (hI : 0 < I.lo) :
    invOfPosLo I hI = ⟨I.hi⁻¹, I.lo⁻¹, inv_anti₀ hI I.le⟩ := by rfl

/-- Lower endpoint of `invOfPosLo I hI`. -/
@[simp, grind =]
theorem invOfPosLo_lo (I : RealInterval) (hI : 0 < I.lo) :
    (invOfPosLo I hI).lo = I.hi⁻¹ := by rfl

/-- Upper endpoint of `invOfPosLo I hI`. -/
@[simp, grind =]
theorem invOfPosLo_hi (I : RealInterval) (hI : 0 < I.lo) :
    (invOfPosLo I hI).hi = I.lo⁻¹ := by rfl

/-- When `0 < I.lo`, the partial reciprocal `I.inv?` returns `some (invOfPosLo I hI)`. -/
theorem inv?_eq_some_invOfPosLo (I : RealInterval) (hI : 0 < I.lo) :
    I.inv? = some (invOfPosLo I hI) :=
  (RealInterval.inv?_eq_some_iff I (invOfPosLo I hI)).mpr ⟨Or.inl hI, rfl, rfl⟩

/-- Soundness of `invOfPosLo`: if `0 < I.lo` and `x ∈ I`, then `x⁻¹ ∈ invOfPosLo I hI`. -/
theorem mem_invOfPosLo {I : RealInterval} (hI : 0 < I.lo) {x : ℝ} (hx : I.mem x) :
    (invOfPosLo I hI).mem x⁻¹ :=
  RealInterval.mem_inv? (inv?_eq_some_invOfPosLo I hI) hx

/-- Total interval division `I / J = I * J⁻¹` for a divisor interval `J` with `0 < J.lo`. -/
def divOfPosLo (I J : RealInterval) (hJ : 0 < J.lo) : RealInterval :=
  I.mul (invOfPosLo J hJ)

/-- Definitional expansion of `divOfPosLo`. -/
theorem divOfPosLo_def (I J : RealInterval) (hJ : 0 < J.lo) :
    divOfPosLo I J hJ = I.mul (invOfPosLo J hJ) := by rfl

/-- When `0 < J.lo`, the partial division `I.div? J` returns `some (divOfPosLo I J hJ)`. -/
theorem div?_eq_some_divOfPosLo (I J : RealInterval) (hJ : 0 < J.lo) :
    I.div? J = some (divOfPosLo I J hJ) :=
  (RealInterval.div?_eq_some_iff I J (divOfPosLo I J hJ)).mpr
    ⟨invOfPosLo J hJ, inv?_eq_some_invOfPosLo J hJ, rfl⟩

/-- Soundness of `divOfPosLo`: if `0 < J.lo`, `x ∈ I`, and `y ∈ J`, then
`x / y ∈ divOfPosLo I J hJ`. -/
theorem mem_divOfPosLo {I J : RealInterval} (hJ : 0 < J.lo) {x y : ℝ}
    (hx : I.mem x) (hy : J.mem y) : (divOfPosLo I J hJ).mem (x / y) :=
  RealInterval.mem_div? (div?_eq_some_divOfPosLo I J hJ) hx hy

/-- Total interval intersection clamping `raw` into `old` (falling back to `old` if disjoint). -/
def clampInterval (old raw : RealInterval) : RealInterval :=
  if h : Max.max old.lo raw.lo ≤ Min.min old.hi raw.hi then
    ⟨Max.max old.lo raw.lo, Min.min old.hi raw.hi, h⟩
  else old

/-- Definitional expansion of `clampInterval`. -/
theorem clampInterval_def (old raw : RealInterval) :
    clampInterval old raw =
      if h : Max.max old.lo raw.lo ≤ Min.min old.hi raw.hi then
        ⟨Max.max old.lo raw.lo, Min.min old.hi raw.hi, h⟩
      else old := by
  rfl

/-- When `old` and `raw` share a common member `v`, `old.intersect? raw` returns
`some (clampInterval old raw)`. -/
theorem intersect?_eq_some_clampInterval {old raw : RealInterval} {v : ℝ}
    (hold : old.mem v) (hraw : raw.mem v) :
    old.intersect? raw = some (clampInterval old raw) := by
  have hle : Max.max old.lo raw.lo ≤ Min.min old.hi raw.hi :=
    le_trans (max_le hold.1 hraw.1) (le_min hold.2 hraw.2)
  rw [RealInterval.intersect?_eq_some_iff, clampInterval_def]
  simp [hle]

/-- If `v ∈ old` and `v ∈ raw`, then `v ∈ clampInterval old raw`. -/
theorem mem_clampInterval {old raw : RealInterval} {v : ℝ}
    (hold : old.mem v) (hraw : raw.mem v) : (clampInterval old raw).mem v :=
  RealInterval.mem_intersect? (intersect?_eq_some_clampInterval hold hraw) hold hraw

/-- Clamping never decreases the lower endpoint of `old`. -/
theorem lo_le_clampInterval_lo (old raw : RealInterval) :
    old.lo ≤ (clampInterval old raw).lo := by
  rw [clampInterval_def]
  split_ifs
  · exact le_max_left _ _
  · exact le_rfl

/-- Clamping never increases the upper endpoint of `old`. -/
theorem clampInterval_hi_le_hi (old raw : RealInterval) :
    (clampInterval old raw).hi ≤ old.hi := by
  rw [clampInterval_def]
  split_ifs
  · exact min_le_left _ _
  · exact le_rfl

/-- Clamping never increases the interval radius relative to `old`. -/
theorem rad_clampInterval_le (old raw : RealInterval) :
    (clampInterval old raw).rad ≤ old.rad := by
  rw [RealInterval.rad_def, RealInterval.rad_def]
  linarith [lo_le_clampInterval_lo old raw, clampInterval_hi_le_hi old raw]

/-- When `old` and `raw` share a common member, the clamped lower endpoint is at least `raw.lo`. -/
theorem le_clampInterval_lo_of_mem {old raw : RealInterval} {v : ℝ}
    (hold : old.mem v) (hraw : raw.mem v) :
    raw.lo ≤ (clampInterval old raw).lo := by
  have hle : Max.max old.lo raw.lo ≤ Min.min old.hi raw.hi :=
    le_trans (max_le hold.1 hraw.1) (le_min hold.2 hraw.2)
  rw [clampInterval_def, dite_eq_left hle]
  exact le_max_right _ _

/-- When `old` and `raw` share a common member, the clamped upper endpoint is at most `raw.hi`. -/
theorem clampInterval_hi_le_of_mem {old raw : RealInterval} {v : ℝ}
    (hold : old.mem v) (hraw : raw.mem v) :
    (clampInterval old raw).hi ≤ raw.hi := by
  have hle : Max.max old.lo raw.lo ≤ Min.min old.hi raw.hi :=
    le_trans (max_le hold.1 hraw.1) (le_min hold.2 hraw.2)
  rw [clampInterval_def, dite_eq_left hle]
  exact min_le_right _ _

variable [Fintype ι] [LinearOrder ι]

/-- Unclamped coordinate update
`(A_{ii})⁻¹ * (b_i - ∑_{j < i} A_{ij} xNew_j - ∑_{j > i} A_{ij} xOld_j)`
of the interval Gauss-Seidel method at coordinate `i`. -/
def gaussSeidelRawUpdate (A : IntervalMatrix ι ι) (hA : ∀ i, 0 < A.lo i i)
    (b xNew xOld : ι → RealInterval) (i : ι) : RealInterval :=
  let lowerSum := intervalSum (Finset.univ.filter (· < i)) (fun j ↦ (A.entry i j).mul (xNew j))
  let upperSum := intervalSum (Finset.univ.filter (i < ·)) (fun j ↦ (A.entry i j).mul (xOld j))
  (invOfPosLo (A.entry i i) (by simpa [entry_lo] using hA i)).mul
    (((b i).sub lowerSum).sub upperSum)

/-- Definitional expansion of `gaussSeidelRawUpdate`. -/
theorem gaussSeidelRawUpdate_def (A : IntervalMatrix ι ι) (hA : ∀ i, 0 < A.lo i i)
    (b xNew xOld : ι → RealInterval) (i : ι) :
    gaussSeidelRawUpdate A hA b xNew xOld i =
      (invOfPosLo (A.entry i i) (by simpa [entry_lo] using hA i)).mul
        (((b i).sub
          (intervalSum (Finset.univ.filter (· < i)) (fun j ↦ (A.entry i j).mul (xNew j)))).sub
          (intervalSum (Finset.univ.filter (i < ·)) (fun j ↦ (A.entry i j).mul (xOld j)))) := by
  rfl

private lemma sum_univ_eq_diag_add_lt_add_gt (f : ι → ℝ) (i : ι) :
    ∑ j : ι, f j =
      f i + (∑ j ∈ Finset.univ.filter (· < i), f j) +
        (∑ j ∈ Finset.univ.filter (i < ·), f j) := by
  have hdisj : Disjoint (Finset.univ.filter (· < i)) (Finset.univ.filter (i < ·)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
  have hnotMem : i ∉ Finset.univ.filter (· < i) ∪ Finset.univ.filter (i < ·) := by simp
  have huniv : (Finset.univ : Finset ι) =
      insert i (Finset.univ.filter (· < i) ∪ Finset.univ.filter (i < ·)) := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter, true_and,
      true_iff]
    rcases lt_trichotomy j i with hlt | rfl | hgt
    · exact Or.inr (Or.inl hlt)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr hgt)
  conv_lhs => rw [huniv]
  rw [Finset.sum_insert hnotMem, Finset.sum_union hdisj, add_assoc]

/-- Soundness of the raw interval Gauss-Seidel coordinate update: if `M ∈ A`, `c ∈ b`,
`M *ᵥ x = c`, `x j ∈ xNew j` for `j < i`, and `x j ∈ xOld j` for `i < j`, then
`x i ∈ gaussSeidelRawUpdate A hA b xNew xOld i`. -/
theorem mem_gaussSeidelRawUpdate {A : IntervalMatrix ι ι} (hA : ∀ i, 0 < A.lo i i)
    {b xNew xOld : ι → RealInterval} {M : Matrix ι ι ℝ} {c x : ι → ℝ}
    (hM : A.mem M) (hc : vecMem b c) (hMx : M *ᵥ x = c) (i : ι)
    (hNew : ∀ j < i, (xNew j).mem (x j)) (hOld : ∀ j, i < j → (xOld j).mem (x j)) :
    (gaussSeidelRawUpdate A hA b xNew xOld i).mem (x i) := by
  have hMentry : ∀ r s, (A.entry r s).mem (M r s) := (A.mem_iff_forall_mem_entry M).mp hM
  have hMii_pos : 0 < M i i := lt_of_lt_of_le (hA i) (hM i i).1
  have hrow : ∑ j : ι, M i j * x j = c i := by
    simpa [Matrix.mulVec, dotProduct] using congrFun hMx i
  rw [sum_univ_eq_diag_add_lt_add_gt (fun j ↦ M i j * x j) i] at hrow
  have hxi : x i = (M i i)⁻¹ *
      (c i - (∑ j ∈ Finset.univ.filter (· < i), M i j * x j) -
        (∑ j ∈ Finset.univ.filter (i < ·), M i j * x j)) := by
    have hmul : M i i * x i =
        c i - (∑ j ∈ Finset.univ.filter (· < i), M i j * x j) -
          (∑ j ∈ Finset.univ.filter (i < ·), M i j * x j) := by linarith
    rw [← hmul, inv_mul_cancel_left₀ hMii_pos.ne']
  rw [gaussSeidelRawUpdate_def, hxi]
  refine RealInterval.mem_mul (mem_invOfPosLo _ (hMentry i i)) ?_
  refine RealInterval.mem_sub (RealInterval.mem_sub (hc i) ?_) ?_
  · exact mem_intervalSum _ _ fun j hj ↦
      RealInterval.mem_mul (hMentry i j) (hNew j (Finset.mem_filter.mp hj).2)
  · exact mem_intervalSum _ _ fun j hj ↦
      RealInterval.mem_mul (hMentry i j) (hOld j (Finset.mem_filter.mp hj).2)

/-- Single-coordinate interval Gauss-Seidel update clamping coordinate `i`. -/
def gaussSeidelCoordUpdate (A : IntervalMatrix ι ι) (hA : ∀ i, 0 < A.lo i i)
    (b xCur xOld : ι → RealInterval) (i : ι) : ι → RealInterval :=
  Function.update xCur i (clampInterval (xCur i) (gaussSeidelRawUpdate A hA b xCur xOld i))

/-- Definitional expansion of `gaussSeidelCoordUpdate`. -/
theorem gaussSeidelCoordUpdate_def (A : IntervalMatrix ι ι) (hA : ∀ i, 0 < A.lo i i)
    (b xCur xOld : ι → RealInterval) (i : ι) :
    gaussSeidelCoordUpdate A hA b xCur xOld i =
      Function.update xCur i
        (clampInterval (xCur i) (gaussSeidelRawUpdate A hA b xCur xOld i)) := by
  rfl

/-- Updating coordinate `i` via `gaussSeidelCoordUpdate` produces a subbox of `xCur`. -/
theorem subbox_gaussSeidelCoordUpdate (A : IntervalMatrix ι ι) (hA : ∀ i, 0 < A.lo i i)
    (b xCur xOld : ι → RealInterval) (i : ι) :
    Subbox (gaussSeidelCoordUpdate A hA b xCur xOld i) xCur := by
  intro j
  rw [gaussSeidelCoordUpdate_def]
  by_cases hji : j = i
  · subst hji
    simp [lo_le_clampInterval_lo, clampInterval_hi_le_hi]
  · simp [hji]

/-- Soundness of `gaussSeidelCoordUpdate`: if `x ∈ linearSolutionSet A b`, `vecMem xCur x`, and
`vecMem xOld x`, then `vecMem (gaussSeidelCoordUpdate A hA b xCur xOld i) x`. -/
theorem mem_gaussSeidelCoordUpdate {A : IntervalMatrix ι ι} (hA : ∀ i, 0 < A.lo i i)
    {b xCur xOld : ι → RealInterval} {x : ι → ℝ}
    (hx : x ∈ linearSolutionSet A b) (hCur : vecMem xCur x) (hOld : vecMem xOld x) (i : ι) :
    vecMem (gaussSeidelCoordUpdate A hA b xCur xOld i) x := by
  rcases hx with ⟨M, hM, c, hc, hMx⟩
  intro j
  rw [gaussSeidelCoordUpdate_def]
  by_cases hji : j = i
  · subst hji
    rw [Function.update_self]
    exact mem_clampInterval (hCur j)
      (mem_gaussSeidelRawUpdate hA hM hc hMx j (fun k _ ↦ hCur k) (fun k _ ↦ hOld k))
  · rw [Function.update_of_ne hji]
    exact hCur j

private lemma mem_foldl_gaussSeidelCoordUpdate {A : IntervalMatrix ι ι}
    (hA : ∀ i, 0 < A.lo i i) {b xOld : ι → RealInterval} {x : ι → ℝ}
    (hx : x ∈ linearSolutionSet A b) (hOld : vecMem xOld x) :
    ∀ (L : List ι) {xCur : ι → RealInterval}, vecMem xCur x →
      vecMem (L.foldl (fun acc i ↦ gaussSeidelCoordUpdate A hA b acc xOld i) xCur) x
  | [], _, hCur => hCur
  | i :: L, _, hCur =>
    mem_foldl_gaussSeidelCoordUpdate hA hx hOld L (mem_gaussSeidelCoordUpdate hA hx hCur hOld i)

private lemma subbox_foldl_gaussSeidelCoordUpdate (A : IntervalMatrix ι ι)
    (hA : ∀ i, 0 < A.lo i i) (b xOld : ι → RealInterval) :
    ∀ (L : List ι) (xCur : ι → RealInterval),
      Subbox (L.foldl (fun acc i ↦ gaussSeidelCoordUpdate A hA b acc xOld i) xCur) xCur
  | [], xCur => Subbox.refl xCur
  | i :: L, xCur =>
    (subbox_foldl_gaussSeidelCoordUpdate A hA b xOld L _).trans
      (subbox_gaussSeidelCoordUpdate A hA b xCur xOld i)

private lemma exists_step_of_mem_foldl_gaussSeidelCoordUpdate {A : IntervalMatrix ι ι}
    (hA : ∀ i, 0 < A.lo i i) {b xOld : ι → RealInterval}
    (hOld : IsSolutionEnclosure A b xOld) :
    ∀ (L : List ι) {xInit : ι → RealInterval}, IsSolutionEnclosure A b xInit →
      ∀ i ∈ L, ∃ xCur : ι → RealInterval,
        Subbox xCur xInit ∧ IsSolutionEnclosure A b xCur ∧
          Subbox (L.foldl (fun acc j ↦ gaussSeidelCoordUpdate A hA b acc xOld j) xInit)
            (gaussSeidelCoordUpdate A hA b xCur xOld i)
  | [], _, _, _, hi => absurd hi List.not_mem_nil
  | j :: L, xInit, hInit, i, hi => by
    simp only [List.mem_cons] at hi
    rcases hi with rfl | hiL
    · exact ⟨xInit, Subbox.refl xInit, hInit,
        subbox_foldl_gaussSeidelCoordUpdate A hA b xOld L _⟩
    · have hStepEnc : IsSolutionEnclosure A b (gaussSeidelCoordUpdate A hA b xInit xOld j) :=
        fun x hx ↦ mem_gaussSeidelCoordUpdate hA hx (hInit x hx) (hOld x hx) j
      obtain ⟨xCur, hsubCur, hEncCur, hFinal⟩ :=
        exists_step_of_mem_foldl_gaussSeidelCoordUpdate hA hOld L hStepEnc i hiL
      exact ⟨xCur, hsubCur.trans (subbox_gaussSeidelCoordUpdate A hA b xInit xOld j),
        hEncCur, hFinal⟩

/-- One full sweep of the interval Gauss-Seidel method across all coordinates of `ι` in increasing
linear order. -/
def gaussSeidelSweep (A : IntervalMatrix ι ι) (hA : ∀ i, 0 < A.lo i i)
    (b xBox : ι → RealInterval) : ι → RealInterval :=
  ((Finset.univ : Finset ι).sort (· ≤ ·)).foldl
    (fun xCur i ↦ gaussSeidelCoordUpdate A hA b xCur xBox i) xBox

/-- Definitional expansion of `gaussSeidelSweep`. -/
theorem gaussSeidelSweep_def (A : IntervalMatrix ι ι) (hA : ∀ i, 0 < A.lo i i)
    (b xBox : ι → RealInterval) :
    gaussSeidelSweep A hA b xBox =
      ((Finset.univ : Finset ι).sort (· ≤ ·)).foldl
        (fun xCur i ↦ gaussSeidelCoordUpdate A hA b xCur xBox i) xBox := by
  rfl

/-- `k` iterations of the interval Gauss-Seidel sweep starting from `xBox`. -/
def gaussSeidelIter (A : IntervalMatrix ι ι) (hA : ∀ i, 0 < A.lo i i)
    (b : ι → RealInterval) (k : ℕ) (xBox : ι → RealInterval) : ι → RealInterval :=
  (gaussSeidelSweep A hA b)^[k] xBox

/-- Definitional expansion of `gaussSeidelIter`. -/
theorem gaussSeidelIter_def (A : IntervalMatrix ι ι) (hA : ∀ i, 0 < A.lo i i)
    (b : ι → RealInterval) (k : ℕ) (xBox : ι → RealInterval) :
    gaussSeidelIter A hA b k xBox = (gaussSeidelSweep A hA b)^[k] xBox := by
  rfl

/-- Zero iterations of `gaussSeidelIter` return the initial enclosure `xBox`. -/
@[simp, grind =]
theorem gaussSeidelIter_zero (A : IntervalMatrix ι ι) (hA : ∀ i, 0 < A.lo i i)
    (b xBox : ι → RealInterval) :
    gaussSeidelIter A hA b 0 xBox = xBox := by rfl

/-- Successor step of `gaussSeidelIter`. -/
theorem gaussSeidelIter_succ (A : IntervalMatrix ι ι) (hA : ∀ i, 0 < A.lo i i)
    (b : ι → RealInterval) (k : ℕ) (xBox : ι → RealInterval) :
    gaussSeidelIter A hA b (k + 1) xBox =
      gaussSeidelSweep A hA b (gaussSeidelIter A hA b k xBox) :=
  Function.iterate_succ_apply' (gaussSeidelSweep A hA b) k xBox

/-- Soundness of one interval Gauss-Seidel sweep on any solution `x ∈ linearSolutionSet A b`. -/
theorem mem_gaussSeidelSweep {A : IntervalMatrix ι ι} (hA : ∀ i, 0 < A.lo i i)
    {b xBox : ι → RealInterval} {x : ι → ℝ}
    (hx : x ∈ linearSolutionSet A b) (hmem : vecMem xBox x) :
    vecMem (gaussSeidelSweep A hA b xBox) x :=
  mem_foldl_gaussSeidelCoordUpdate hA hx hmem _ hmem

/-- Soundness of `k` interval Gauss-Seidel sweeps on any solution `x ∈ linearSolutionSet A b`. -/
theorem mem_gaussSeidelIter {A : IntervalMatrix ι ι} (hA : ∀ i, 0 < A.lo i i)
    {b xBox : ι → RealInterval} {x : ι → ℝ}
    (hx : x ∈ linearSolutionSet A b) (hmem : vecMem xBox x) (k : ℕ) :
    vecMem (gaussSeidelIter A hA b k xBox) x := by
  induction k with
  | zero => exact hmem
  | succ k ih =>
    rw [gaussSeidelIter_succ]
    exact mem_gaussSeidelSweep hA hx ih

/-- `gaussSeidelSweep` preserves solution enclosures of `linearSolutionSet A b`. -/
theorem isSolutionEnclosure_gaussSeidelSweep {A : IntervalMatrix ι ι} (hA : ∀ i, 0 < A.lo i i)
    {b xBox : ι → RealInterval} (henc : IsSolutionEnclosure A b xBox) :
    IsSolutionEnclosure A b (gaussSeidelSweep A hA b xBox) :=
  fun x hx ↦ mem_gaussSeidelSweep hA hx (henc x hx)

/-- `gaussSeidelIter` preserves solution enclosures of `linearSolutionSet A b` for all `k`. -/
theorem isSolutionEnclosure_gaussSeidelIter {A : IntervalMatrix ι ι} (hA : ∀ i, 0 < A.lo i i)
    {b xBox : ι → RealInterval} (henc : IsSolutionEnclosure A b xBox) (k : ℕ) :
    IsSolutionEnclosure A b (gaussSeidelIter A hA b k xBox) :=
  fun x hx ↦ mem_gaussSeidelIter hA hx (henc x hx) k

/-- One sweep of interval Gauss-Seidel produces a subbox of `xBox`. -/
theorem subbox_gaussSeidelSweep (A : IntervalMatrix ι ι) (hA : ∀ i, 0 < A.lo i i)
    (b xBox : ι → RealInterval) : Subbox (gaussSeidelSweep A hA b xBox) xBox :=
  subbox_foldl_gaussSeidelCoordUpdate A hA b xBox _ xBox

/-- `k` sweeps of interval Gauss-Seidel produce a subbox of `xBox`. -/
theorem subbox_gaussSeidelIter (A : IntervalMatrix ι ι) (hA : ∀ i, 0 < A.lo i i)
    (b : ι → RealInterval) (k : ℕ) (xBox : ι → RealInterval) :
    Subbox (gaussSeidelIter A hA b k xBox) xBox := by
  induction k with
  | zero => exact Subbox.refl xBox
  | succ k ih =>
    rw [gaussSeidelIter_succ]
    exact (subbox_gaussSeidelSweep A hA b _).trans ih

/-- Every coordinate interval radius is nonincreasing under `gaussSeidelSweep`. -/
theorem rad_gaussSeidelSweep_le (A : IntervalMatrix ι ι) (hA : ∀ i, 0 < A.lo i i)
    (b xBox : ι → RealInterval) (i : ι) :
    (gaussSeidelSweep A hA b xBox i).rad ≤ (xBox i).rad :=
  (subbox_gaussSeidelSweep A hA b xBox).rad_le_of_subbox i

end IntervalGaussSeidel

/-! ### 3. Interval M-Matrices, Spectral Theory, Exact Hull, and Hull Convergence -/

section IntervalMMatrix

variable {ι : Type*}

private lemma isZMatrix_one_sub_of_nonneg [DecidableEq ι] {N : Matrix ι ι ℝ}
    (hN : ∀ i j, 0 ≤ N i j) : ((1 : Matrix ι ι ℝ) - N).IsZMatrix := by
  rw [Matrix.isZMatrix_iff]
  intro i j hij
  simp [Matrix.one_apply_ne hij, hN i j]

private lemma mulVec_mono_of_nonneg [Fintype ι] {A B : Matrix ι ι ℝ} {u v : ι → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hAB : ∀ i j, A i j ≤ B i j)
    (hu : ∀ j, 0 ≤ u j) (huv : ∀ j, u j ≤ v j) (i : ι) :
    (A *ᵥ u) i ≤ (B *ᵥ v) i :=
  Finset.sum_le_sum fun j _ ↦ mul_le_mul (hAB i j) (huv j) (hu j) ((hA i j).trans (hAB i j))

private lemma norm_le_perronRoot_of_mulVec_eq_smul [Fintype ι] {N : Matrix ι ι ℝ} {r : ℝ}
    {v : ι → ℝ} (hv : v ≠ 0) (hNv : N *ᵥ v = r • v) : |r| ≤ N.perronRoot := by
  classical
  have hz : (fun i ↦ (v i : ℂ)) ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    exact fun h0 ↦ hi (by simpa using congrFun h0 i)
  have hNz : N.map Complex.ofReal *ᵥ (fun i ↦ (v i : ℂ)) = (r : ℂ) • (fun i ↦ (v i : ℂ)) := by
    ext i
    simpa [Matrix.mulVec, dotProduct] using congrArg Complex.ofReal (congrFun hNv i)
  have hmem : (r : ℂ) ∈ spectrum ℂ (N.map Complex.ofReal) :=
    Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨_, hz, hNz⟩
  have hle : (‖(r : ℂ)‖₊ : ENNReal) ≤ spectralRadius ℂ (N.map Complex.ofReal) := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup₂_of_le (r : ℂ) hmem le_rfl
  rw [← Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot N, ← ENNReal.ofReal_coe_nnreal,
    coe_nnNorm, Complex.norm_real, Real.norm_eq_abs] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (Matrix.perronRoot_nonneg N)).mp hle

/-- Positive homogeneity of the Perron root for entrywise nonnegative matrices:
`(c • N).perronRoot = c * N.perronRoot` for `0 ≤ c` and `0 ≤ N`. -/
theorem perronRoot_smul_of_nonneg [Fintype ι] {c : ℝ} (hc : 0 ≤ c) {N : Matrix ι ι ℝ}
    (hN : ∀ i j, 0 ≤ N i j) : (c • N).perronRoot = c * N.perronRoot := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp [Matrix.perronRoot_eq_zero_of_isEmpty]
  · obtain ⟨r, hr0, hspec, v, _, hvne, hNv⟩ := Matrix.exists_mulVec_eq_smul_of_nonneg hN
    have hρN : N.perronRoot = r := by
      rw [Matrix.perronRoot_def, hspec, ENNReal.toReal_ofReal hr0]
    have hle₁ : c * N.perronRoot ≤ (c • N).perronRoot := by
      have hcv : (c • N) *ᵥ v = (c * r) • v := by rw [Matrix.smul_mulVec, hNv, smul_smul]
      have hb := norm_le_perronRoot_of_mulVec_eq_smul hvne hcv
      rw [abs_of_nonneg (mul_nonneg hc hr0), ← hρN] at hb
      exact hb
    have hcN : ∀ i j, 0 ≤ (c • N) i j := fun i j ↦ mul_nonneg hc (hN i j)
    obtain ⟨s, hs0, hspec_s, w, _, hwne, hcw⟩ := Matrix.exists_mulVec_eq_smul_of_nonneg hcN
    have hρcN : (c • N).perronRoot = s := by
      rw [Matrix.perronRoot_def, hspec_s, ENNReal.toReal_ofReal hs0]
    rcases eq_or_lt_of_le hc with rfl | hcpos
    · have hsw : s • w = 0 := by rw [← hcw, zero_smul, Matrix.zero_mulVec]
      rw [hρcN, (smul_eq_zero.mp hsw).resolve_right hwne, zero_mul]
    · have hNw : N *ᵥ w = (s / c) • w := by
        calc
          N *ᵥ w = c⁻¹ • ((c • N) *ᵥ w) := by
            rw [Matrix.smul_mulVec, smul_smul, inv_mul_cancel₀ hcpos.ne', one_smul]
          _ = c⁻¹ • (s • w) := by rw [hcw]
          _ = (s / c) • w := by rw [smul_smul, div_eq_inv_mul]
      have hb := norm_le_perronRoot_of_mulVec_eq_smul hwne hNw
      rw [abs_of_nonneg (div_nonneg hs0 hcpos.le), div_le_iff₀' hcpos, ← hρcN] at hb
      exact le_antisymm hb hle₁

/-- Entrywise monotonicity of the Perron root on nonnegative matrices: if `0 ≤ A ≤ B` entrywise,
then `A.perronRoot ≤ B.perronRoot`. -/
theorem perronRoot_mono_of_nonneg [Fintype ι] {A B : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hle : ∀ i j, A i j ≤ B i j) :
    A.perronRoot ≤ B.perronRoot := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp [Matrix.perronRoot_eq_zero_of_isEmpty]
  · have hB : ∀ i j, 0 ≤ B i j := fun i j ↦ (hA i j).trans (hle i j)
    obtain ⟨r, hr0, hspec, v, hv0, hvne, hAv⟩ := Matrix.exists_mulVec_eq_smul_of_nonneg hA
    have hρA : A.perronRoot = r := by
      rw [Matrix.perronRoot_def, hspec, ENNReal.toReal_ofReal hr0]
    have hBv : r • v ≤ B *ᵥ v := by
      rw [← hAv]
      intro i
      exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hle i j) (hv0 j)
    have hspec_le := Matrix.ofReal_le_spectralRadius_of_smul_le_mulVec hB hv0 hvne hBv
    rw [← Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot B] at hspec_le
    rw [hρA]
    exact (ENNReal.ofReal_le_ofReal_iff (Matrix.perronRoot_nonneg B)).mp hspec_le

/-- Every diagonal entry of an entrywise nonnegative matrix is bounded above by its Perron root. -/
theorem diag_le_perronRoot_of_nonneg [Fintype ι] {N : Matrix ι ι ℝ}
    (hN : ∀ r c, 0 ≤ N r c) (i : ι) : N i i ≤ N.perronRoot := by
  classical
  let e : ι → ℝ := Pi.single i (1 : ℝ)
  have he0 : 0 ≤ e := fun j ↦ by
    by_cases hji : j = i
    · subst hji; simp [e]
    · simp [e, hji]
  have hene : e ≠ 0 := fun h ↦ by
    have h1 := congrFun h i
    simp [e] at h1
  have hle : N i i • e ≤ N *ᵥ e := fun j ↦ by
    rw [Matrix.mulVec_single, Pi.smul_apply, smul_eq_mul]
    by_cases hji : j = i
    · subst hji; simp [e]
    · simp [e, hji, hN j i]
  have hspec := Matrix.ofReal_le_spectralRadius_of_smul_le_mulVec hN he0 hene hle
  rw [← Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot N] at hspec
  exact (ENNReal.ofReal_le_ofReal_iff (Matrix.perronRoot_nonneg N)).mp hspec

/-- For an entrywise nonnegative matrix `N`, `1 - N` is a nonsingular M-matrix iff
`N.perronRoot < 1`. -/
theorem isNonsingularMMatrix_one_sub_iff_perronRoot_lt_one [Fintype ι] [DecidableEq ι]
    {N : Matrix ι ι ℝ} (hN : ∀ i j, 0 ≤ N i j) :
    ((1 : Matrix ι ι ℝ) - N).IsNonsingularMMatrix ↔ N.perronRoot < 1 := by
  refine ⟨fun hM ↦ ?_, fun hρ ↦ ⟨1, N, zero_le_one, Matrix.isEntrywiseNonneg_iff.mpr hN, hρ,
    by simp⟩⟩
  rcases isEmpty_or_nonempty ι with _ | _
  · rw [Matrix.perronRoot_eq_zero_of_isEmpty]; exact zero_lt_one
  · obtain ⟨r, hr0, hspec, v, _, hvne, hNv⟩ := Matrix.exists_mulVec_eq_smul_of_nonneg hN
    have hρeq : N.perronRoot = r := by
      rw [Matrix.perronRoot_def, hspec, ENNReal.toReal_ofReal hr0]
    obtain ⟨i, hi⟩ := hM.isPMatrix.exists_mul_mulVec_pos hvne
    have hAv : ((1 : Matrix ι ι ℝ) - N) *ᵥ v = (1 - r) • v := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, hNv, sub_smul, one_smul]
    rw [hAv, Pi.smul_apply, smul_eq_mul] at hi
    have hpos : 0 < 1 - r :=
      pos_of_mul_pos_left (show 0 < (1 - r) * (v i * v i) by linarith) (mul_self_nonneg (v i))
    linarith

/-- For an entrywise nonnegative matrix `N`, `1 - N` is an M-matrix iff `N.perronRoot ≤ 1`. -/
theorem isMMatrix_one_sub_iff_perronRoot_le_one [Fintype ι] [DecidableEq ι]
    {N : Matrix ι ι ℝ} (hN : ∀ i j, 0 ≤ N i j) :
    ((1 : Matrix ι ι ℝ) - N).IsMMatrix ↔ N.perronRoot ≤ 1 := by
  refine ⟨fun hM ↦ ?_, fun hρ ↦ ⟨1, N, zero_le_one, Matrix.isEntrywiseNonneg_iff.mpr hN, hρ,
    by simp⟩⟩
  rcases isEmpty_or_nonempty ι with _ | _
  · rw [Matrix.perronRoot_eq_zero_of_isEmpty]; exact zero_le_one
  · obtain ⟨r, hr0, hspec, v, _, hvne, hNv⟩ := Matrix.exists_mulVec_eq_smul_of_nonneg hN
    have hρeq : N.perronRoot = r := by
      rw [Matrix.perronRoot_def, hspec, ENNReal.toReal_ofReal hr0]
    by_contra hgt
    push Not at hgt
    have hshift := (Matrix.isMMatrix_iff_isZMatrix_and_forall_add_smul_one.mp hM).2
      ((r - 1) / 2) (by linarith)
    obtain ⟨i, hi⟩ := hshift.isPMatrix.exists_mul_mulVec_pos hvne
    have hAv : (((1 : Matrix ι ι ℝ) - N) + ((r - 1) / 2) • (1 : Matrix ι ι ℝ)) *ᵥ v =
        (1 + (r - 1) / 2 - r) • v := by
      rw [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hNv]
      ext j
      simp
      ring
    rw [hAv, Pi.smul_apply, smul_eq_mul] at hi
    have hle0 : (1 + (r - 1) / 2 - r) * (v i * v i) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (mul_self_nonneg (v i))
    linarith

private lemma pow_apply_mono_of_nonneg [Fintype ι] [DecidableEq ι] {N₁ N₂ : Matrix ι ι ℝ}
    (hN₁ : ∀ i j, 0 ≤ N₁ i j) (hle : ∀ i j, N₁ i j ≤ N₂ i j) :
    ∀ (k : ℕ) (i j : ι), (N₁ ^ k) i j ≤ (N₂ ^ k) i j
  | 0, i, j => by simp
  | k + 1, i, j => by
    have hN₂ : ∀ r c, 0 ≤ N₂ r c := fun r c ↦ (hN₁ r c).trans (hle r c)
    rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply]
    exact Finset.sum_le_sum fun l _ ↦
      mul_le_mul (hle i l) (pow_apply_mono_of_nonneg hN₁ hle k l j)
        (Matrix.pow_apply_nonneg hN₁ k l j) (hN₂ i l)

/-- Resolvent inverse monotonicity: if `0 ≤ N₁ ≤ N₂` entrywise and `N₂.perronRoot < 1`, then
`0 ≤ (1 - N₁)⁻¹ i j ≤ (1 - N₂)⁻¹ i j` for all `i, j`. -/
theorem inv_one_sub_mono_of_perronRoot_lt_one [Fintype ι] [DecidableEq ι] {N₁ N₂ : Matrix ι ι ℝ}
    (hN₁ : ∀ i j, 0 ≤ N₁ i j) (hle : ∀ i j, N₁ i j ≤ N₂ i j) (hρ₂ : N₂.perronRoot < 1)
    (i j : ι) :
    0 ≤ ((1 : Matrix ι ι ℝ) - N₁)⁻¹ i j ∧
      ((1 : Matrix ι ι ℝ) - N₁)⁻¹ i j ≤ ((1 : Matrix ι ι ℝ) - N₂)⁻¹ i j := by
  have hρ₁ : N₁.perronRoot < 1 := (perronRoot_mono_of_nonneg hN₁ hle).trans_lt hρ₂
  have hsum₁ : HasSum (fun k : ℕ ↦ (N₁ ^ k) i j) (((1 : Matrix ι ι ℝ) - N₁)⁻¹ i j) :=
    Pi.hasSum.mp (Pi.hasSum.mp (Matrix.hasSum_pow_inv_one_sub_of_perronRoot_lt_one hρ₁) i) j
  have hsum₂ : HasSum (fun k : ℕ ↦ (N₂ ^ k) i j) (((1 : Matrix ι ι ℝ) - N₂)⁻¹ i j) :=
    Pi.hasSum.mp (Pi.hasSum.mp (Matrix.hasSum_pow_inv_one_sub_of_perronRoot_lt_one hρ₂) i) j
  exact ⟨Matrix.inv_one_sub_nonneg_of_perronRoot_lt_one hN₁ hρ₁ i j,
    hasSum_le (fun k ↦ pow_apply_mono_of_nonneg hN₁ hle k i j) hsum₁ hsum₂⟩

/-- A square interval matrix `A` is a (nonsingular) interval M-matrix if `A.lo` is a nonsingular
M-matrix and `A.hi` is a Z-matrix. -/
def IsIntervalMMatrix [Fintype ι] [DecidableEq ι] (A : IntervalMatrix ι ι) : Prop :=
  A.lo.IsNonsingularMMatrix ∧ A.hi.IsZMatrix

/-- Definitional expansion of `IsIntervalMMatrix`. -/
theorem isIntervalMMatrix_def [Fintype ι] [DecidableEq ι] (A : IntervalMatrix ι ι) :
    A.IsIntervalMMatrix ↔ A.lo.IsNonsingularMMatrix ∧ A.hi.IsZMatrix := Iff.rfl

/-- Characterization of `IsIntervalMMatrix`. -/
@[simp, grind =]
theorem isIntervalMMatrix_iff [Fintype ι] [DecidableEq ι] (A : IntervalMatrix ι ι) :
    A.IsIntervalMMatrix ↔ A.lo.IsNonsingularMMatrix ∧ A.hi.IsZMatrix := Iff.rfl

/-- A square interval matrix `A` is a weak interval M-matrix if `A.lo` is a (possibly singular)
M-matrix and `A.hi` is a Z-matrix. -/
def IsWeakIntervalMMatrix [Fintype ι] [DecidableEq ι] (A : IntervalMatrix ι ι) : Prop :=
  A.lo.IsMMatrix ∧ A.hi.IsZMatrix

/-- Definitional expansion of `IsWeakIntervalMMatrix`. -/
theorem isWeakIntervalMMatrix_def [Fintype ι] [DecidableEq ι] (A : IntervalMatrix ι ι) :
    A.IsWeakIntervalMMatrix ↔ A.lo.IsMMatrix ∧ A.hi.IsZMatrix := Iff.rfl

/-- Characterization of `IsWeakIntervalMMatrix`. -/
@[simp, grind =]
theorem isWeakIntervalMMatrix_iff [Fintype ι] [DecidableEq ι] (A : IntervalMatrix ι ι) :
    A.IsWeakIntervalMMatrix ↔ A.lo.IsMMatrix ∧ A.hi.IsZMatrix := Iff.rfl

/-- Every nonsingular interval M-matrix is a weak interval M-matrix. -/
theorem IsIntervalMMatrix.isWeakIntervalMMatrix [Fintype ι] [DecidableEq ι]
    {A : IntervalMatrix ι ι} (h : A.IsIntervalMMatrix) : A.IsWeakIntervalMMatrix :=
  ⟨h.1.isMMatrix, h.2⟩

/-- The shifted interval matrix `I - NBox = [1 - NBox.hi, 1 - NBox.lo]`. -/
def oneSub [DecidableEq ι] (NBox : IntervalMatrix ι ι) : IntervalMatrix ι ι where
  lo := (1 : Matrix ι ι ℝ) - NBox.hi
  hi := (1 : Matrix ι ι ℝ) - NBox.lo
  le := fun i j ↦ sub_le_sub_left (NBox.le i j) _

/-- Definitional expansion of `oneSub`. -/
theorem oneSub_def [DecidableEq ι] (NBox : IntervalMatrix ι ι) :
    oneSub NBox =
      ⟨(1 : Matrix ι ι ℝ) - NBox.hi, (1 : Matrix ι ι ℝ) - NBox.lo,
        fun i j ↦ sub_le_sub_left (NBox.le i j) _⟩ := by
  rfl

/-- Lower endpoint matrix of `oneSub NBox`. -/
@[simp, grind =]
theorem oneSub_lo [DecidableEq ι] (NBox : IntervalMatrix ι ι) :
    (oneSub NBox).lo = (1 : Matrix ι ι ℝ) - NBox.hi := by rfl

/-- Upper endpoint matrix of `oneSub NBox`. -/
@[simp, grind =]
theorem oneSub_hi [DecidableEq ι] (NBox : IntervalMatrix ι ι) :
    (oneSub NBox).hi = (1 : Matrix ι ι ℝ) - NBox.lo := by rfl

/-- Exact characterization of membership in `oneSub NBox`: `M ∈ oneSub NBox ↔ 1 - M ∈ NBox`. -/
theorem mem_oneSub_iff [DecidableEq ι] (NBox : IntervalMatrix ι ι) (M : Matrix ι ι ℝ) :
    (oneSub NBox).mem M ↔ NBox.mem ((1 : Matrix ι ι ℝ) - M) := by
  refine ⟨fun h i j ↦ ?_, fun h i j ↦ ?_⟩
  · have hij := h i j
    rw [oneSub_lo, oneSub_hi, Matrix.sub_apply, Matrix.sub_apply] at hij
    rw [Matrix.sub_apply]
    exact ⟨by linarith [hij.2], by linarith [hij.1]⟩
  · have hij := h i j
    rw [Matrix.sub_apply] at hij
    rw [oneSub_lo, oneSub_hi, Matrix.sub_apply, Matrix.sub_apply]
    exact ⟨by linarith [hij.2], by linarith [hij.1]⟩

/-- If `N ∈ NBox`, then `1 - N ∈ oneSub NBox`. -/
theorem mem_oneSub [DecidableEq ι] {NBox : IntervalMatrix ι ι} {N : Matrix ι ι ℝ}
    (hN : NBox.mem N) : (oneSub NBox).mem ((1 : Matrix ι ι ℝ) - N) := by
  rw [mem_oneSub_iff, sub_sub_cancel]
  exact hN

/-- Weak interval M-matrix characterization for `oneSub NBox`: when `0 ≤ NBox.lo`,
`(oneSub NBox).IsWeakIntervalMMatrix` holds iff `NBox.hi.perronRoot ≤ 1`. -/
theorem isWeakIntervalMMatrix_oneSub_iff [Fintype ι] [DecidableEq ι] {NBox : IntervalMatrix ι ι}
    (hN_nonneg : ∀ i j, 0 ≤ NBox.lo i j) :
    (oneSub NBox).IsWeakIntervalMMatrix ↔ NBox.hi.perronRoot ≤ 1 := by
  have hN_hi : ∀ i j, 0 ≤ NBox.hi i j := fun i j ↦ (hN_nonneg i j).trans (NBox.le i j)
  rw [isWeakIntervalMMatrix_iff, oneSub_lo, oneSub_hi,
    isMMatrix_one_sub_iff_perronRoot_le_one hN_hi]
  exact ⟨fun h ↦ h.1, fun hρ ↦ ⟨hρ, isZMatrix_one_sub_of_nonneg hN_nonneg⟩⟩

/-- Nonsingular interval M-matrix characterization for `oneSub NBox`: when `0 ≤ NBox.lo`,
`(oneSub NBox).IsIntervalMMatrix` holds iff `NBox.hi.perronRoot < 1`. -/
theorem isIntervalMMatrix_oneSub_iff [Fintype ι] [DecidableEq ι] {NBox : IntervalMatrix ι ι}
    (hN_nonneg : ∀ i j, 0 ≤ NBox.lo i j) :
    (oneSub NBox).IsIntervalMMatrix ↔ NBox.hi.perronRoot < 1 := by
  have hN_hi : ∀ i j, 0 ≤ NBox.hi i j := fun i j ↦ (hN_nonneg i j).trans (NBox.le i j)
  rw [isIntervalMMatrix_iff, oneSub_lo, oneSub_hi,
    isNonsingularMMatrix_one_sub_iff_perronRoot_lt_one hN_hi]
  exact ⟨fun h ↦ h.1, fun hρ ↦ ⟨hρ, isZMatrix_one_sub_of_nonneg hN_nonneg⟩⟩

/-- Positive diagonal lower endpoints of `oneSub NBox` whenever `0 ≤ NBox.lo` and
`NBox.hi.perronRoot < 1`. -/
theorem diag_lo_pos_oneSub_of_perronRoot_lt_one [Fintype ι] [DecidableEq ι]
    {NBox : IntervalMatrix ι ι} (hN_nonneg : ∀ i j, 0 ≤ NBox.lo i j)
    (hρ : NBox.hi.perronRoot < 1) (i : ι) :
    0 < (oneSub NBox).lo i i := by
  have hN_hi : ∀ r c, 0 ≤ NBox.hi r c := fun r c ↦ (hN_nonneg r c).trans (NBox.le r c)
  have hdiag : NBox.hi i i < 1 := (diag_le_perronRoot_of_nonneg hN_hi i).trans_lt hρ
  rw [oneSub_lo, Matrix.sub_apply, Matrix.one_apply_eq]
  exact sub_pos.mpr hdiag

/-- Exact solution hull interval vector
`[((1 - NBox.lo)⁻¹ *ᵥ loVec b)_i, ((1 - NBox.hi)⁻¹ *ᵥ hiVec b)_i]`
for a nonsingular interval M-matrix system `(1 - N) x = b` with `0 ≤ NBox.lo`,
`NBox.hi.perronRoot < 1`, and `0 ≤ loVec b`. -/
def intervalMMatrixHullBox [Fintype ι] [DecidableEq ι] (NBox : IntervalMatrix ι ι)
    (hN_nonneg : ∀ i j, 0 ≤ NBox.lo i j) (hρ : NBox.hi.perronRoot < 1)
    (b : ι → RealInterval) (hb_nonneg : ∀ i, 0 ≤ (b i).lo) : ι → RealInterval :=
  fun i ↦
    { lo := (((1 : Matrix ι ι ℝ) - NBox.lo)⁻¹ *ᵥ loVec b) i
      hi := (((1 : Matrix ι ι ℝ) - NBox.hi)⁻¹ *ᵥ hiVec b) i
      le := mulVec_mono_of_nonneg
        (fun r c ↦ (inv_one_sub_mono_of_perronRoot_lt_one hN_nonneg NBox.le hρ r c).1)
        (fun r c ↦ (inv_one_sub_mono_of_perronRoot_lt_one hN_nonneg NBox.le hρ r c).2)
        hb_nonneg (fun j ↦ (b j).le) i }

/-- Lower endpoint of `intervalMMatrixHullBox`. -/
@[simp, grind =]
theorem intervalMMatrixHullBox_lo [Fintype ι] [DecidableEq ι] (NBox : IntervalMatrix ι ι)
    (hN_nonneg : ∀ i j, 0 ≤ NBox.lo i j) (hρ : NBox.hi.perronRoot < 1)
    (b : ι → RealInterval) (hb_nonneg : ∀ i, 0 ≤ (b i).lo) (i : ι) :
    (intervalMMatrixHullBox NBox hN_nonneg hρ b hb_nonneg i).lo =
      (((1 : Matrix ι ι ℝ) - NBox.lo)⁻¹ *ᵥ loVec b) i := by rfl

/-- Upper endpoint of `intervalMMatrixHullBox`. -/
@[simp, grind =]
theorem intervalMMatrixHullBox_hi [Fintype ι] [DecidableEq ι] (NBox : IntervalMatrix ι ι)
    (hN_nonneg : ∀ i j, 0 ≤ NBox.lo i j) (hρ : NBox.hi.perronRoot < 1)
    (b : ι → RealInterval) (hb_nonneg : ∀ i, 0 ≤ (b i).lo) (i : ι) :
    (intervalMMatrixHullBox NBox hN_nonneg hρ b hb_nonneg i).hi =
      (((1 : Matrix ι ι ℝ) - NBox.hi)⁻¹ *ᵥ hiVec b) i := by rfl

private lemma loVec_hull_mem_linearSolutionSet [Fintype ι] [DecidableEq ι]
    (NBox : IntervalMatrix ι ι) (hN_nonneg : ∀ i j, 0 ≤ NBox.lo i j)
    (hρ : NBox.hi.perronRoot < 1) (b : ι → RealInterval) :
    (((1 : Matrix ι ι ℝ) - NBox.lo)⁻¹ *ᵥ loVec b) ∈ linearSolutionSet (oneSub NBox) b := by
  have hρMin : NBox.lo.perronRoot < 1 :=
    (perronRoot_mono_of_nonneg hN_nonneg NBox.le).trans_lt hρ
  have hdetMin : IsUnit ((1 : Matrix ι ι ℝ) - NBox.lo).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_one_sub_of_perronRoot_lt_one hρMin)
  exact ⟨(1 : Matrix ι ι ℝ) - NBox.lo, mem_oneSub NBox.mem_lo, loVec b, vecMem_loVec b, by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetMin, Matrix.one_mulVec]⟩

private lemma hiVec_hull_mem_linearSolutionSet [Fintype ι] [DecidableEq ι]
    (NBox : IntervalMatrix ι ι) (hρ : NBox.hi.perronRoot < 1) (b : ι → RealInterval) :
    (((1 : Matrix ι ι ℝ) - NBox.hi)⁻¹ *ᵥ hiVec b) ∈ linearSolutionSet (oneSub NBox) b := by
  have hdetMax : IsUnit ((1 : Matrix ι ι ℝ) - NBox.hi).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_one_sub_of_perronRoot_lt_one hρ)
  exact ⟨(1 : Matrix ι ι ℝ) - NBox.hi, mem_oneSub NBox.mem_hi, hiVec b, vecMem_hiVec b, by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetMax, Matrix.one_mulVec]⟩

/-- Exact solution hull theorem for nonsingular interval M-matrices: when `0 ≤ NBox.lo`,
`NBox.hi.perronRoot < 1`, and `0 ≤ loVec b`, `intervalMMatrixHullBox` is the exact hull
(`IsSolutionHull`) of `linearSolutionSet (oneSub NBox) b`. -/
theorem isSolutionHull_oneSub [Fintype ι] [DecidableEq ι] (NBox : IntervalMatrix ι ι)
    (hN_nonneg : ∀ i j, 0 ≤ NBox.lo i j) (hρ : NBox.hi.perronRoot < 1)
    (b : ι → RealInterval) (hb_nonneg : ∀ i, 0 ≤ (b i).lo) :
    IsSolutionHull (oneSub NBox) b (intervalMMatrixHullBox NBox hN_nonneg hρ b hb_nonneg) := by
  have henc : IsSolutionEnclosure (oneSub NBox) b
      (intervalMMatrixHullBox NBox hN_nonneg hρ b hb_nonneg) := by
    intro x ⟨M, hM, c, hc, hMx⟩
    let N : Matrix ι ι ℝ := (1 : Matrix ι ι ℝ) - M
    have hN : NBox.mem N := (mem_oneSub_iff NBox M).mp hM
    have hMN : M = (1 : Matrix ι ι ℝ) - N := by simp [N]
    have hN_nn : ∀ i j, 0 ≤ N i j := fun i j ↦ (hN_nonneg i j).trans (hN i j).1
    have hρN : N.perronRoot < 1 :=
      (perronRoot_mono_of_nonneg hN_nn fun i j ↦ (hN i j).2).trans_lt hρ
    have hdet : IsUnit ((1 : Matrix ι ι ℝ) - N).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_one_sub_of_perronRoot_lt_one hρN)
    have hx_eq : x = ((1 : Matrix ι ι ℝ) - N)⁻¹ *ᵥ c := by
      rw [← hMx, hMN, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
    intro i
    rw [hx_eq, RealInterval.mem_def, intervalMMatrixHullBox_lo, intervalMMatrixHullBox_hi]
    refine ⟨mulVec_mono_of_nonneg
        (fun r s ↦ (inv_one_sub_mono_of_perronRoot_lt_one hN_nonneg
          (fun a b ↦ (hN a b).1) hρN r s).1)
        (fun r s ↦ (inv_one_sub_mono_of_perronRoot_lt_one hN_nonneg
          (fun a b ↦ (hN a b).1) hρN r s).2)
        hb_nonneg (fun j ↦ (hc j).1) i,
      mulVec_mono_of_nonneg
        (fun r s ↦ (inv_one_sub_mono_of_perronRoot_lt_one hN_nn
          (fun a b ↦ (hN a b).2) hρ r s).1)
        (fun r s ↦ (inv_one_sub_mono_of_perronRoot_lt_one hN_nn
          (fun a b ↦ (hN a b).2) hρ r s).2)
        (fun j ↦ (hb_nonneg j).trans (hc j).1) (fun j ↦ (hc j).2) i⟩
  refine ⟨henc, fun xBox hxBox i ↦ ?_⟩
  rw [intervalMMatrixHullBox_lo, intervalMMatrixHullBox_hi]
  exact ⟨(hxBox _ (loVec_hull_mem_linearSolutionSet NBox hN_nonneg hρ b) i).1,
    (hxBox _ (hiVec_hull_mem_linearSolutionSet NBox hρ b) i).2⟩

private lemma mul_lo_of_nonpos_nonneg {I J : RealInterval} (hI : I.hi ≤ 0) (hJ : 0 ≤ J.lo) :
    (I.mul J).lo = I.lo * J.hi := by
  have hIlo : I.lo ≤ 0 := I.le.trans hI
  have hJhi : 0 ≤ J.hi := hJ.trans J.le
  rw [RealInterval.mul_lo]
  refine le_antisymm (le_trans (min_le_left _ _) (min_le_right _ _)) ?_
  exact le_min
    (le_min (mul_le_mul_of_nonpos_left J.le hIlo) le_rfl)
    (le_min (le_trans (mul_le_mul_of_nonpos_left J.le hIlo) (mul_le_mul_of_nonneg_right I.le hJ))
      (mul_le_mul_of_nonneg_right I.le hJhi))

private lemma mul_hi_of_nonpos_nonneg {I J : RealInterval} (hI : I.hi ≤ 0) (hJ : 0 ≤ J.lo) :
    (I.mul J).hi = I.hi * J.lo := by
  have hIlo : I.lo ≤ 0 := I.le.trans hI
  have hJhi : 0 ≤ J.hi := hJ.trans J.le
  rw [RealInterval.mul_hi]
  refine le_antisymm ?_ (le_trans (le_max_left _ _) (le_max_right _ _))
  exact max_le
    (max_le (mul_le_mul_of_nonneg_right I.le hJ)
      (le_trans (mul_le_mul_of_nonpos_left J.le hIlo) (mul_le_mul_of_nonneg_right I.le hJ)))
    (max_le le_rfl (mul_le_mul_of_nonpos_left J.le hI))

private lemma mul_lo_of_nonneg_nonneg {I J : RealInterval} (hI : 0 ≤ I.lo) (hJ : 0 ≤ J.lo) :
    (I.mul J).lo = I.lo * J.lo := by
  have hIhi : 0 ≤ I.hi := hI.trans I.le
  have hJhi : 0 ≤ J.hi := hJ.trans J.le
  rw [RealInterval.mul_lo]
  refine le_antisymm (le_trans (min_le_left _ _) (min_le_left _ _)) ?_
  exact le_min
    (le_min le_rfl (mul_le_mul_of_nonneg_left J.le hI))
    (le_min (mul_le_mul_of_nonneg_right I.le hJ)
      (mul_le_mul I.le J.le hJ hIhi))

private lemma mul_hi_of_nonneg_nonneg {I J : RealInterval} (hI : 0 ≤ I.lo) (hJ : 0 ≤ J.lo) :
    (I.mul J).hi = I.hi * J.hi := by
  have hIhi : 0 ≤ I.hi := hI.trans I.le
  rw [RealInterval.mul_hi]
  refine le_antisymm ?_ (le_trans (le_max_right _ _) (le_max_right _ _))
  exact max_le
    (max_le (mul_le_mul I.le J.le hJ hIhi) (mul_le_mul_of_nonneg_right I.le (hJ.trans J.le)))
    (max_le (mul_le_mul_of_nonneg_left J.le hIhi) le_rfl)

private lemma sum_filter_lt_add_sum_filter_gt [Fintype ι] [LinearOrder ι] (f : ι → ℝ) (i : ι) :
    (∑ j ∈ Finset.univ.filter (· < i), f j) + (∑ j ∈ Finset.univ.filter (i < ·), f j) =
      ∑ j ∈ Finset.univ.erase i, f j := by
  have hdisj : Disjoint (Finset.univ.filter (· < i)) (Finset.univ.filter (i < ·)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
  rw [← Finset.sum_union hdisj]
  congr 1
  ext j
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, and_true,
    Finset.mem_erase]
  exact ⟨fun h ↦ h.elim ne_of_lt ne_of_gt, fun h ↦ lt_or_gt_of_ne h⟩

private lemma tendsto_finset_sum_real {α : Type*} (s : Finset α) (f : α → ℕ → ℝ) (a : α → ℝ)
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (a i))) :
    Filter.Tendsto (fun k ↦ ∑ i ∈ s, f i k) Filter.atTop (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    have h1 := hf x (Finset.mem_insert_self x s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert hx] using h1.add h2

private lemma gaussSeidelSweep_oneSub_step_bounds [Fintype ι] [LinearOrder ι]
    (NBox : IntervalMatrix ι ι) (hN_nonneg : ∀ i j, 0 ≤ NBox.lo i j)
    (hρ : NBox.hi.perronRoot < 1) (b : ι → RealInterval) (hb_nonneg : ∀ i, 0 ≤ (b i).lo)
    {xOld : ι → RealInterval} (hOldEnc : IsSolutionEnclosure (oneSub NBox) b xOld)
    (hOld_nonneg : ∀ j, 0 ≤ (xOld j).lo) (i : ι) :
    let hA := diag_lo_pos_oneSub_of_perronRoot_lt_one hN_nonneg hρ
    let xNext := gaussSeidelSweep (oneSub NBox) hA b xOld
    (b i).lo + (∑ j ∈ Finset.univ.erase i, NBox.lo i j * (xOld j).lo) ≤
        (1 - NBox.lo i i) * (xNext i).lo ∧
      (1 - NBox.hi i i) * (xNext i).hi ≤
        (b i).hi + (∑ j ∈ Finset.univ.erase i, NBox.hi i j * (xOld j).hi) := by
  intro hA xNext
  have hi_mem : i ∈ (Finset.univ : Finset ι).sort (· ≤ ·) :=
    (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_univ i)
  obtain ⟨xCur, hsubCur, hEncCur, hsubNext⟩ :=
    exists_step_of_mem_foldl_gaussSeidelCoordUpdate hA hOldEnc _ hOldEnc i hi_mem
  have hCur_nonneg : ∀ j, 0 ≤ (xCur j).lo := fun j ↦ (hOld_nonneg j).trans (hsubCur j).1
  have hN_hi_nn : ∀ r c, 0 ≤ NBox.hi r c := fun r c ↦ (hN_nonneg r c).trans (NBox.le r c)
  have hA_off_hi : ∀ j, j ≠ i → ((oneSub NBox).entry i j).hi ≤ 0 := fun j hji ↦ by
    rw [entry_hi, oneSub_hi, Matrix.sub_apply, Matrix.one_apply_ne (Ne.symm hji), zero_sub]
    exact neg_nonpos.mpr (hN_nonneg i j)
  let lowerSum := intervalSum (Finset.univ.filter (· < i))
    (fun j ↦ ((oneSub NBox).entry i j).mul (xCur j))
  let upperSum := intervalSum (Finset.univ.filter (i < ·))
    (fun j ↦ ((oneSub NBox).entry i j).mul (xOld j))
  let rhs := ((b i).sub lowerSum).sub upperSum
  have hlower_hi : lowerSum.hi ≤ -∑ j ∈ Finset.univ.filter (· < i), NBox.lo i j * (xOld j).lo := by
    rw [intervalSum_hi, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hlt : j < i := (Finset.mem_filter.mp hj).2
    rw [mul_hi_of_nonpos_nonneg (hA_off_hi j (ne_of_lt hlt)) (hCur_nonneg j),
      entry_hi, oneSub_hi, Matrix.sub_apply, Matrix.one_apply_ne (ne_of_gt hlt), zero_sub, neg_mul]
    exact neg_le_neg (mul_le_mul_of_nonneg_left (hsubCur j).1 (hN_nonneg i j))
  have hupper_hi : upperSum.hi = -∑ j ∈ Finset.univ.filter (i < ·), NBox.lo i j * (xOld j).lo := by
    rw [intervalSum_hi, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hgt : i < j := (Finset.mem_filter.mp hj).2
    rw [mul_hi_of_nonpos_nonneg (hA_off_hi j (ne_of_gt hgt)) (hOld_nonneg j),
      entry_hi, oneSub_hi, Matrix.sub_apply, Matrix.one_apply_ne (ne_of_lt hgt), zero_sub, neg_mul]
  have hrhs_lo :
      (b i).lo + ∑ j ∈ Finset.univ.erase i, NBox.lo i j * (xOld j).lo ≤ rhs.lo := by
    rw [← sum_filter_lt_add_sum_filter_gt (fun j ↦ NBox.lo i j * (xOld j).lo) i]
    have hsub_lo : rhs.lo = (b i).lo - lowerSum.hi - upperSum.hi := rfl
    linarith
  have hrhs_lo_nn : 0 ≤ rhs.lo := by
    refine le_trans ?_ hrhs_lo
    exact add_nonneg (hb_nonneg i)
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hN_nonneg i j) (hOld_nonneg j))
  have hlower_lo : -∑ j ∈ Finset.univ.filter (· < i), NBox.hi i j * (xOld j).hi ≤ lowerSum.lo := by
    rw [intervalSum_lo, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hlt : j < i := (Finset.mem_filter.mp hj).2
    rw [mul_lo_of_nonpos_nonneg (hA_off_hi j (ne_of_lt hlt)) (hCur_nonneg j),
      entry_lo, oneSub_lo, Matrix.sub_apply, Matrix.one_apply_ne (ne_of_gt hlt), zero_sub, neg_mul]
    exact neg_le_neg (mul_le_mul_of_nonneg_left (hsubCur j).2 (hN_hi_nn i j))
  have hupper_lo : upperSum.lo = -∑ j ∈ Finset.univ.filter (i < ·), NBox.hi i j * (xOld j).hi := by
    rw [intervalSum_lo, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hgt : i < j := (Finset.mem_filter.mp hj).2
    rw [mul_lo_of_nonpos_nonneg (hA_off_hi j (ne_of_gt hgt)) (hOld_nonneg j),
      entry_lo, oneSub_lo, Matrix.sub_apply, Matrix.one_apply_ne (ne_of_lt hgt), zero_sub, neg_mul]
  have hrhs_hi :
      rhs.hi ≤ (b i).hi + ∑ j ∈ Finset.univ.erase i, NBox.hi i j * (xOld j).hi := by
    rw [← sum_filter_lt_add_sum_filter_gt (fun j ↦ NBox.hi i j * (xOld j).hi) i]
    have hsub_hi : rhs.hi = (b i).hi - lowerSum.lo - upperSum.lo := rfl
    linarith
  let raw := gaussSeidelRawUpdate (oneSub NBox) hA b xCur xOld i
  have hDhi_pos : 0 < 1 - NBox.hi i i := by
    simpa [oneSub_lo, Matrix.sub_apply, Matrix.one_apply_eq] using hA i
  have hDlo_pos : 0 < 1 - NBox.lo i i := lt_of_lt_of_le hDhi_pos (sub_le_sub_left (NBox.le i i) 1)
  have hraw_lo_eq : raw.lo = (1 - NBox.lo i i)⁻¹ * rhs.lo := by
    change ((invOfPosLo ((oneSub NBox).entry i i) _).mul rhs).lo = _
    rw [mul_lo_of_nonneg_nonneg (by
      rw [invOfPosLo_lo, entry_hi, oneSub_hi, Matrix.sub_apply, Matrix.one_apply_eq]
      exact inv_nonneg.mpr hDlo_pos.le) hrhs_lo_nn]
    rw [invOfPosLo_lo, entry_hi, oneSub_hi, Matrix.sub_apply, Matrix.one_apply_eq]
  have hraw_hi_eq : raw.hi = (1 - NBox.hi i i)⁻¹ * rhs.hi := by
    change ((invOfPosLo ((oneSub NBox).entry i i) _).mul rhs).hi = _
    rw [mul_hi_of_nonneg_nonneg (by
      rw [invOfPosLo_lo, entry_hi, oneSub_hi, Matrix.sub_apply, Matrix.one_apply_eq]
      exact inv_nonneg.mpr hDlo_pos.le) hrhs_lo_nn]
    rw [invOfPosLo_hi, entry_lo, oneSub_lo, Matrix.sub_apply, Matrix.one_apply_eq]
  have hsol := loVec_hull_mem_linearSolutionSet NBox hN_nonneg hρ b
  rcases hsol with ⟨M, hM, c, hc, hMx⟩
  have hmem_cur : (xCur i).mem ((((1 : Matrix ι ι ℝ) - NBox.lo)⁻¹ *ᵥ loVec b) i) :=
    hEncCur _ (loVec_hull_mem_linearSolutionSet NBox hN_nonneg hρ b) i
  have hmem_raw : raw.mem ((((1 : Matrix ι ι ℝ) - NBox.lo)⁻¹ *ᵥ loVec b) i) :=
    mem_gaussSeidelRawUpdate hA hM hc hMx i
      (fun j _ ↦ hEncCur _ (loVec_hull_mem_linearSolutionSet NBox hN_nonneg hρ b) j)
      (fun j _ ↦ hOldEnc _ (loVec_hull_mem_linearSolutionSet NBox hN_nonneg hρ b) j)
  have hraw_le_next : raw.lo ≤ (xNext i).lo := by
    have hclamp : raw.lo ≤ (clampInterval (xCur i) raw).lo :=
      le_clampInterval_lo_of_mem hmem_cur hmem_raw
    have hupd : (gaussSeidelCoordUpdate (oneSub NBox) hA b xCur xOld i i).lo =
        (clampInterval (xCur i) raw).lo := by
      rw [gaussSeidelCoordUpdate_def, Function.update_self]
    exact hclamp.trans (hupd ▸ (hsubNext i).1)
  have hnext_le_raw : (xNext i).hi ≤ raw.hi := by
    have hclamp : (clampInterval (xCur i) raw).hi ≤ raw.hi :=
      clampInterval_hi_le_of_mem hmem_cur hmem_raw
    have hupd : (gaussSeidelCoordUpdate (oneSub NBox) hA b xCur xOld i i).hi =
        (clampInterval (xCur i) raw).hi := by
      rw [gaussSeidelCoordUpdate_def, Function.update_self]
    exact (hupd ▸ (hsubNext i).2).trans hclamp
  constructor
  · have hstep : (1 - NBox.lo i i)⁻¹ *
        ((b i).lo + ∑ j ∈ Finset.univ.erase i, NBox.lo i j * (xOld j).lo) ≤ (xNext i).lo :=
      (mul_le_mul_of_nonneg_left hrhs_lo (inv_nonneg.mpr hDlo_pos.le)).trans
        (hraw_lo_eq ▸ hraw_le_next)
    calc
      (b i).lo + ∑ j ∈ Finset.univ.erase i, NBox.lo i j * (xOld j).lo
        = (1 - NBox.lo i i) * ((1 - NBox.lo i i)⁻¹ *
            ((b i).lo + ∑ j ∈ Finset.univ.erase i, NBox.lo i j * (xOld j).lo)) := by
          rw [mul_inv_cancel_left₀ hDlo_pos.ne']
      _ ≤ (1 - NBox.lo i i) * (xNext i).lo := mul_le_mul_of_nonneg_left hstep hDlo_pos.le
  · have hstep : (xNext i).hi ≤ (1 - NBox.hi i i)⁻¹ *
        ((b i).hi + ∑ j ∈ Finset.univ.erase i, NBox.hi i j * (xOld j).hi) :=
      hnext_le_raw.trans
        (hraw_hi_eq ▸ mul_le_mul_of_nonneg_left hrhs_hi (inv_nonneg.mpr hDhi_pos.le))
    calc
      (1 - NBox.hi i i) * (xNext i).hi
        ≤ (1 - NBox.hi i i) * ((1 - NBox.hi i i)⁻¹ *
            ((b i).hi + ∑ j ∈ Finset.univ.erase i, NBox.hi i j * (xOld j).hi)) :=
          mul_le_mul_of_nonneg_left hstep hDhi_pos.le
      _ = (b i).hi + ∑ j ∈ Finset.univ.erase i, NBox.hi i j * (xOld j).hi := by
          rw [mul_inv_cancel_left₀ hDhi_pos.ne']

/-- Monotone convergence of the lower endpoints of interval Gauss-Seidel iterates to the exact
lower hull endpoints for a nonsingular interval M-matrix system `(1 - N) x = b` with
`0 ≤ NBox.lo`, `NBox.hi.perronRoot < 1`, `0 ≤ loVec b`, and nonnegative initial enclosure
`xBox`. -/
theorem tendsto_gaussSeidelIter_lo_intervalMMatrixHullBox [Fintype ι] [LinearOrder ι]
    (NBox : IntervalMatrix ι ι) (hN_nonneg : ∀ i j, 0 ≤ NBox.lo i j)
    (hρ : NBox.hi.perronRoot < 1) (b : ι → RealInterval) (hb_nonneg : ∀ i, 0 ≤ (b i).lo)
    (xBox : ι → RealInterval) (henc : IsSolutionEnclosure (oneSub NBox) b xBox)
    (hx_nonneg : ∀ i, 0 ≤ (xBox i).lo) (i : ι) :
    Filter.Tendsto
      (fun k ↦ (gaussSeidelIter (oneSub NBox)
        (diag_lo_pos_oneSub_of_perronRoot_lt_one hN_nonneg hρ) b k xBox i).lo)
      Filter.atTop (nhds ((intervalMMatrixHullBox NBox hN_nonneg hρ b hb_nonneg i).lo)) := by
  let hA := diag_lo_pos_oneSub_of_perronRoot_lt_one hN_nonneg hρ
  let x : ℕ → ι → RealInterval := fun k ↦ gaussSeidelIter (oneSub NBox) hA b k xBox
  let H := intervalMMatrixHullBox NBox hN_nonneg hρ b hb_nonneg
  have hHull : IsSolutionHull (oneSub NBox) b H :=
    isSolutionHull_oneSub NBox hN_nonneg hρ b hb_nonneg
  have hmono : ∀ j, Monotone (fun k ↦ (x k j).lo) := fun j ↦
    monotone_nat_of_le_succ fun k ↦ by
      have hsub := subbox_gaussSeidelSweep (oneSub NBox) hA b (x k)
      simpa [x, gaussSeidelIter_succ] using (hsub j).1
  have hbdd : ∀ j, ∀ k, (x k j).lo ≤ (H j).lo := fun j k ↦
    (hHull.2 (x k) (isSolutionEnclosure_gaussSeidelIter hA henc k) j).1
  let L : ι → ℝ := fun j ↦ ⨆ k, (x k j).lo
  have htend : ∀ j, Filter.Tendsto (fun k ↦ (x k j).lo) Filter.atTop (nhds (L j)) := fun j ↦
    tendsto_atTop_ciSup (hmono j) ⟨(H j).lo, by rintro _ ⟨k, rfl⟩; exact hbdd j k⟩
  have hL_le : ∀ j, L j ≤ (H j).lo := fun j ↦ ciSup_le fun k ↦ hbdd j k
  have hineq : ∀ j, loVec b j ≤ (((1 : Matrix ι ι ℝ) - NBox.lo) *ᵥ L) j := fun j ↦ by
    have hstep : ∀ k, (b j).lo + ∑ l ∈ Finset.univ.erase j, NBox.lo j l * (x k l).lo ≤
        (1 - NBox.lo j j) * (x (k + 1) j).lo := fun k ↦ by
      have hEncK : IsSolutionEnclosure (oneSub NBox) b (x k) :=
        isSolutionEnclosure_gaussSeidelIter hA henc k
      have hNNk : ∀ l, 0 ≤ (x k l).lo := fun l ↦
        (hx_nonneg l).trans (subbox_gaussSeidelIter (oneSub NBox) hA b k xBox l).1
      simpa [x, gaussSeidelIter_succ] using
        (gaussSeidelSweep_oneSub_step_bounds NBox hN_nonneg hρ b hb_nonneg hEncK hNNk j).1
    have hLHS : Filter.Tendsto
        (fun k ↦ (b j).lo + ∑ l ∈ Finset.univ.erase j, NBox.lo j l * (x k l).lo)
        Filter.atTop (nhds ((b j).lo + ∑ l ∈ Finset.univ.erase j, NBox.lo j l * L l)) :=
      tendsto_const_nhds.add
        (tendsto_finset_sum_real _ _ _ fun l _ ↦ tendsto_const_nhds.mul (htend l))
    have hRHS : Filter.Tendsto (fun k ↦ (1 - NBox.lo j j) * (x (k + 1) j).lo)
        Filter.atTop (nhds ((1 - NBox.lo j j) * L j)) :=
      tendsto_const_nhds.mul ((Filter.tendsto_add_atTop_iff_nat 1).mpr (htend j))
    have hlim : (b j).lo + ∑ l ∈ Finset.univ.erase j, NBox.lo j l * L l ≤
        (1 - NBox.lo j j) * L j :=
      le_of_tendsto_of_tendsto hLHS hRHS (Filter.Eventually.of_forall hstep)
    have hmulVec : (((1 : Matrix ι ι ℝ) - NBox.lo) *ᵥ L) j =
        (1 - NBox.lo j j) * L j - ∑ l ∈ Finset.univ.erase j, NBox.lo j l * L l := by
      rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      have hoff : ∑ l ∈ Finset.univ.erase j, ((1 : Matrix ι ι ℝ) - NBox.lo) j l * L l =
          -∑ l ∈ Finset.univ.erase j, NBox.lo j l * L l := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hlj : j ≠ l := (Finset.mem_erase.mp hl).1.symm
        simp [Matrix.sub_apply, Matrix.one_apply_ne hlj]
      rw [hoff, Matrix.sub_apply, Matrix.one_apply_eq]
      ring
    rw [hmulVec, loVec_apply]
    linarith
  have hρMin : NBox.lo.perronRoot < 1 :=
    (perronRoot_mono_of_nonneg hN_nonneg NBox.le).trans_lt hρ
  have hdetMin : IsUnit ((1 : Matrix ι ι ℝ) - NBox.lo).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_one_sub_of_perronRoot_lt_one hρMin)
  have hinv_nn : ∀ r c, 0 ≤ ((1 : Matrix ι ι ℝ) - NBox.lo)⁻¹ r c :=
    Matrix.inv_one_sub_nonneg_of_perronRoot_lt_one hN_nonneg hρMin
  have hH_le : (H i).lo ≤ L i := by
    have h1 : (((1 : Matrix ι ι ℝ) - NBox.lo)⁻¹ *ᵥ loVec b) i ≤
        (((1 : Matrix ι ι ℝ) - NBox.lo)⁻¹ *ᵥ (((1 : Matrix ι ι ℝ) - NBox.lo) *ᵥ L)) i :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hineq j) (hinv_nn i j)
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetMin, Matrix.one_mulVec] at h1
    simpa [H, intervalMMatrixHullBox_lo] using h1
  have heq : L i = (H i).lo := le_antisymm (hL_le i) hH_le
  simpa [x, H, heq] using htend i

/-- Antitone convergence of the upper endpoints of interval Gauss-Seidel iterates to the exact
upper hull endpoints for a nonsingular interval M-matrix system `(1 - N) x = b` with
`0 ≤ NBox.lo`, `NBox.hi.perronRoot < 1`, `0 ≤ loVec b`, and nonnegative initial enclosure
`xBox`. -/
theorem tendsto_gaussSeidelIter_hi_intervalMMatrixHullBox [Fintype ι] [LinearOrder ι]
    (NBox : IntervalMatrix ι ι) (hN_nonneg : ∀ i j, 0 ≤ NBox.lo i j)
    (hρ : NBox.hi.perronRoot < 1) (b : ι → RealInterval) (hb_nonneg : ∀ i, 0 ≤ (b i).lo)
    (xBox : ι → RealInterval) (henc : IsSolutionEnclosure (oneSub NBox) b xBox)
    (hx_nonneg : ∀ i, 0 ≤ (xBox i).lo) (i : ι) :
    Filter.Tendsto
      (fun k ↦ (gaussSeidelIter (oneSub NBox)
        (diag_lo_pos_oneSub_of_perronRoot_lt_one hN_nonneg hρ) b k xBox i).hi)
      Filter.atTop (nhds ((intervalMMatrixHullBox NBox hN_nonneg hρ b hb_nonneg i).hi)) := by
  let hA := diag_lo_pos_oneSub_of_perronRoot_lt_one hN_nonneg hρ
  let x : ℕ → ι → RealInterval := fun k ↦ gaussSeidelIter (oneSub NBox) hA b k xBox
  let H := intervalMMatrixHullBox NBox hN_nonneg hρ b hb_nonneg
  have hHull : IsSolutionHull (oneSub NBox) b H :=
    isSolutionHull_oneSub NBox hN_nonneg hρ b hb_nonneg
  have hanti : ∀ j, Antitone (fun k ↦ (x k j).hi) := fun j ↦
    antitone_nat_of_succ_le fun k ↦ by
      have hsub := subbox_gaussSeidelSweep (oneSub NBox) hA b (x k)
      simpa [x, gaussSeidelIter_succ] using (hsub j).2
  have hbdd : ∀ j, ∀ k, (H j).hi ≤ (x k j).hi := fun j k ↦
    (hHull.2 (x k) (isSolutionEnclosure_gaussSeidelIter hA henc k) j).2
  let U : ι → ℝ := fun j ↦ ⨅ k, (x k j).hi
  have htend : ∀ j, Filter.Tendsto (fun k ↦ (x k j).hi) Filter.atTop (nhds (U j)) := fun j ↦
    tendsto_atTop_ciInf (hanti j) ⟨(H j).hi, by rintro _ ⟨k, rfl⟩; exact hbdd j k⟩
  have hH_le : ∀ j, (H j).hi ≤ U j := fun j ↦ le_ciInf fun k ↦ hbdd j k
  have hineq : ∀ j, (((1 : Matrix ι ι ℝ) - NBox.hi) *ᵥ U) j ≤ hiVec b j := fun j ↦ by
    have hstep : ∀ k, (1 - NBox.hi j j) * (x (k + 1) j).hi ≤
        (b j).hi + ∑ l ∈ Finset.univ.erase j, NBox.hi j l * (x k l).hi := fun k ↦ by
      have hEncK : IsSolutionEnclosure (oneSub NBox) b (x k) :=
        isSolutionEnclosure_gaussSeidelIter hA henc k
      have hNNk : ∀ l, 0 ≤ (x k l).lo := fun l ↦
        (hx_nonneg l).trans (subbox_gaussSeidelIter (oneSub NBox) hA b k xBox l).1
      simpa [x, gaussSeidelIter_succ] using
        (gaussSeidelSweep_oneSub_step_bounds NBox hN_nonneg hρ b hb_nonneg hEncK hNNk j).2
    have hLHS : Filter.Tendsto (fun k ↦ (1 - NBox.hi j j) * (x (k + 1) j).hi)
        Filter.atTop (nhds ((1 - NBox.hi j j) * U j)) :=
      tendsto_const_nhds.mul ((Filter.tendsto_add_atTop_iff_nat 1).mpr (htend j))
    have hRHS : Filter.Tendsto
        (fun k ↦ (b j).hi + ∑ l ∈ Finset.univ.erase j, NBox.hi j l * (x k l).hi)
        Filter.atTop (nhds ((b j).hi + ∑ l ∈ Finset.univ.erase j, NBox.hi j l * U l)) :=
      tendsto_const_nhds.add
        (tendsto_finset_sum_real _ _ _ fun l _ ↦ tendsto_const_nhds.mul (htend l))
    have hlim : (1 - NBox.hi j j) * U j ≤
        (b j).hi + ∑ l ∈ Finset.univ.erase j, NBox.hi j l * U l :=
      le_of_tendsto_of_tendsto hLHS hRHS (Filter.Eventually.of_forall hstep)
    have hmulVec : (((1 : Matrix ι ι ℝ) - NBox.hi) *ᵥ U) j =
        (1 - NBox.hi j j) * U j - ∑ l ∈ Finset.univ.erase j, NBox.hi j l * U l := by
      rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      have hoff : ∑ l ∈ Finset.univ.erase j, ((1 : Matrix ι ι ℝ) - NBox.hi) j l * U l =
          -∑ l ∈ Finset.univ.erase j, NBox.hi j l * U l := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hlj : j ≠ l := (Finset.mem_erase.mp hl).1.symm
        simp [Matrix.sub_apply, Matrix.one_apply_ne hlj]
      rw [hoff, Matrix.sub_apply, Matrix.one_apply_eq]
      ring
    rw [hmulVec, hiVec_apply]
    linarith
  have hN_hi_nn : ∀ r c, 0 ≤ NBox.hi r c := fun r c ↦ (hN_nonneg r c).trans (NBox.le r c)
  have hdetMax : IsUnit ((1 : Matrix ι ι ℝ) - NBox.hi).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_one_sub_of_perronRoot_lt_one hρ)
  have hinv_nn : ∀ r c, 0 ≤ ((1 : Matrix ι ι ℝ) - NBox.hi)⁻¹ r c :=
    Matrix.inv_one_sub_nonneg_of_perronRoot_lt_one hN_hi_nn hρ
  have hU_le : U i ≤ (H i).hi := by
    have h1 : (((1 : Matrix ι ι ℝ) - NBox.hi)⁻¹ *ᵥ (((1 : Matrix ι ι ℝ) - NBox.hi) *ᵥ U)) i ≤
        (((1 : Matrix ι ι ℝ) - NBox.hi)⁻¹ *ᵥ hiVec b) i :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hineq j) (hinv_nn i j)
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetMax, Matrix.one_mulVec] at h1
    simpa [H, intervalMMatrixHullBox_hi] using h1
  have heq : U i = (H i).hi := le_antisymm hU_le (hH_le i)
  simpa [x, H, heq] using htend i

end IntervalMMatrix

/-! ### 4. Non-Vacuity and Separation Witnesses on `Fin 2` -/

section Witnesses

/-- Non-vacuity witness on `Fin 2`: a nondegenerate `2 × 2` nonsingular interval M-matrix
`oneSub NBox` with `0 ≤ NBox.lo`, `NBox.hi.perronRoot < 1`, nonnegative right-hand side
`b = [1, 2]²`, initial enclosure `xBox = [0, 10]²`, exact solution hull `[2, 8]²`, and
convergence of interval Gauss-Seidel iterates to the exact hull endpoints. -/
theorem exists_isIntervalMMatrix_hull_tendsto_fin_two :
    ∃ (NBox : IntervalMatrix (Fin 2) (Fin 2)) (b xBox : Fin 2 → RealInterval)
      (hA : ∀ i, 0 < (oneSub NBox).lo i i),
      (∀ i j, 0 ≤ NBox.lo i j) ∧ NBox.hi.perronRoot < 1 ∧
        (oneSub NBox).IsIntervalMMatrix ∧
        IsSolutionEnclosure (oneSub NBox) b xBox ∧
        IsSolutionHull (oneSub NBox) b (fun _ ↦ ⟨2, 8, by norm_num⟩) ∧
        (∀ i, Filter.Tendsto (fun k ↦ (gaussSeidelIter (oneSub NBox) hA b k xBox i).lo)
          Filter.atTop (nhds 2)) ∧
        (∀ i, Filter.Tendsto (fun k ↦ (gaussSeidelIter (oneSub NBox) hA b k xBox i).hi)
          Filter.atTop (nhds 8)) := by
  let Nlo : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 / 4 : ℝ), 1 / 4], ![1 / 4, 1 / 4]]
  let Nhi : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 / 4 : ℝ), 1 / 2], ![1 / 2, 1 / 4]]
  let NBox : IntervalMatrix (Fin 2) (Fin 2) :=
    ⟨Nlo, Nhi, fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [Nlo, Nhi]⟩
  have hN_nn : ∀ i j, 0 ≤ NBox.lo i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [NBox, Nlo]
  have hNhi_sub : NBox.hi.IsRowSubstochastic :=
    ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [NBox, Nhi],
      fun i ↦ by fin_cases i <;> norm_num [NBox, Nhi, Fin.sum_univ_two]⟩
  have hρ : NBox.hi.perronRoot < 1 :=
    Matrix.perronRoot_lt_one_of_forall_exists_pow_rowSum_lt_one hNhi_sub fun i ↦
      ⟨1, Nat.one_pos, by fin_cases i <;> norm_num [NBox, Nhi, Fin.sum_univ_two]⟩
  let b : Fin 2 → RealInterval := fun _ ↦ ⟨1, 2, by norm_num⟩
  have hb_nn : ∀ i, 0 ≤ (b i).lo := fun _ ↦ by norm_num [b]
  let xBox : Fin 2 → RealInterval := fun _ ↦ ⟨0, 10, by norm_num⟩
  have hx_nn : ∀ i, 0 ≤ (xBox i).lo := fun _ ↦ by norm_num [xBox]
  let H := intervalMMatrixHullBox NBox hN_nn hρ b hb_nn
  have hρLo : NBox.lo.perronRoot < 1 := (perronRoot_mono_of_nonneg hN_nn NBox.le).trans_lt hρ
  have hdetLo : IsUnit ((1 : Matrix (Fin 2) (Fin 2) ℝ) - NBox.lo).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_one_sub_of_perronRoot_lt_one hρLo)
  have hdetHi : IsUnit ((1 : Matrix (Fin 2) (Fin 2) ℝ) - NBox.hi).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_one_sub_of_perronRoot_lt_one hρ)
  have hHlo : ((1 : Matrix (Fin 2) (Fin 2) ℝ) - NBox.lo)⁻¹ *ᵥ loVec b = fun _ ↦ (2 : ℝ) := by
    have hmul : ((1 : Matrix (Fin 2) (Fin 2) ℝ) - NBox.lo) *ᵥ (fun _ ↦ (2 : ℝ)) = loVec b := by
      ext i
      fin_cases i <;>
        norm_num [NBox, Nlo, b, loVec_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [← hmul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetLo, Matrix.one_mulVec]
  have hHhi : ((1 : Matrix (Fin 2) (Fin 2) ℝ) - NBox.hi)⁻¹ *ᵥ hiVec b = fun _ ↦ (8 : ℝ) := by
    have hmul : ((1 : Matrix (Fin 2) (Fin 2) ℝ) - NBox.hi) *ᵥ (fun _ ↦ (8 : ℝ)) = hiVec b := by
      ext i
      fin_cases i <;>
        norm_num [NBox, Nhi, b, hiVec_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [← hmul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetHi, Matrix.one_mulVec]
  have hH_eq : H = fun _ ↦ ⟨2, 8, by norm_num⟩ := by
    ext i
    · simpa [H, intervalMMatrixHullBox_lo] using congrFun hHlo i
    · simpa [H, intervalMMatrixHullBox_hi] using congrFun hHhi i
  have hHull : IsSolutionHull (oneSub NBox) b (fun _ ↦ ⟨2, 8, by norm_num⟩) :=
    hH_eq ▸ isSolutionHull_oneSub NBox hN_nn hρ b hb_nn
  have hEnc : IsSolutionEnclosure (oneSub NBox) b xBox := by
    intro x hx
    exact (show Subbox (fun _ ↦ ⟨2, 8, by norm_num⟩) xBox from
      fun _ ↦ ⟨by norm_num [xBox], by norm_num [xBox]⟩).vecMem_of_subbox (hHull.1 x hx)
  refine ⟨NBox, b, xBox, diag_lo_pos_oneSub_of_perronRoot_lt_one hN_nn hρ, hN_nn, hρ,
    (isIntervalMMatrix_oneSub_iff hN_nn).mpr hρ, hEnc, hHull, ?_, ?_⟩
  · intro i
    have h := tendsto_gaussSeidelIter_lo_intervalMMatrixHullBox
      NBox hN_nn hρ b hb_nn xBox hEnc hx_nn i
    simpa [H, hH_eq] using h
  · intro i
    have h := tendsto_gaussSeidelIter_hi_intervalMMatrixHullBox
      NBox hN_nn hρ b hb_nn xBox hEnc hx_nn i
    simpa [H, hH_eq] using h

/-- Separation witness on `Fin 2`: a nondegenerate interval matrix `oneSub NBox` with
`0 ≤ NBox.lo` and `NBox.hi.perronRoot = 1` that is a weak interval M-matrix yet has singular
lower endpoint `(oneSub NBox).lo.det = 0` and is not a nonsingular interval M-matrix. -/
theorem exists_isWeakIntervalMMatrix_not_isIntervalMMatrix_fin_two :
    ∃ NBox : IntervalMatrix (Fin 2) (Fin 2),
      (∀ i j, 0 ≤ NBox.lo i j) ∧
        NBox.hi.perronRoot = 1 ∧
        (oneSub NBox).IsWeakIntervalMMatrix ∧
        (oneSub NBox).lo.det = 0 ∧
        ¬ IsUnit (oneSub NBox).lo ∧
        ¬ (oneSub NBox).IsIntervalMMatrix := by
  let Nlo : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 / 4 : ℝ), 1 / 4], ![1 / 4, 1 / 4]]
  let Nhi : Matrix (Fin 2) (Fin 2) ℝ := Matrix.completeConsensus (Fin 2)
  let NBox : IntervalMatrix (Fin 2) (Fin 2) :=
    ⟨Nlo, Nhi, fun i j ↦ by
      fin_cases i <;> fin_cases j <;> norm_num [Nlo, Nhi, Matrix.completeConsensus_apply]⟩
  have hN_nn : ∀ i j, 0 ≤ NBox.lo i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [NBox, Nlo]
  have hρ : NBox.hi.perronRoot = 1 :=
    Matrix.perronRoot_eq_one_of_mem_rowStochastic Matrix.completeConsensus_mem_rowStochastic
  have hdet : (oneSub NBox).lo.det = 0 := by
    rw [oneSub_lo, Matrix.det_fin_two]
    norm_num [NBox, Nhi, Matrix.completeConsensus_apply]
  refine ⟨NBox, hN_nn, hρ, (isWeakIntervalMMatrix_oneSub_iff hN_nn).mpr hρ.le, hdet, ?_, ?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det, hdet]
    exact not_isUnit_zero
  · rw [isIntervalMMatrix_oneSub_iff hN_nn, hρ]
    exact lt_irrefl 1

end Witnesses

end

end NumericalAnalysis.IntervalMatrix
