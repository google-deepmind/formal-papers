module

public import PaperLib.Probability.MarkovChain.PotentialTheory
public import TauCeti.Probability.MarkovChain.Recurrence

import TauCeti.Probability.Kernel.PMF

/-!
# Stochastic Matrices, Green Functions, Level-Increasing Chains, and Martin Kernels

Discrete real-valued stochastic-matrix bridge to `TauCeti.Probability.MarkovChain` and
`PaperLib.Probability.MarkovChain.PotentialTheory` on a countable measurable state space
`[Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]` (in particular, every countable
discrete measurable space `[DiscreteMeasurableSpace V]`):

1. **Real stochastic matrices & `Kernel` bridge**: `IsStochasticMatrix`, `IsRowFiniteMatrix`,
   `transitionKernelOfMatrix`, `matrixPow`, and `pathLaw` reusing `TauCeti`'s `markovChainLaw`
   directly (without duplicating Kolmogorov extension), with Chapman–Kolmogorov identities,
   finite-prefix cylinder product formulas, and row-finiteness preservation under matrix powers.
2. **Green functions, hitting probabilities, and transience**: `greenFunENNReal`, `greenFun`,
   `visitEvent`, `firstVisitAtEvent`, `visitProb`, `IsTransientChain` (bridged to `TauCeti`'s
   `Kernel.IsTransient`), `IsReachableFrom`, the visit–Green identity (via `TauCeti`'s
   `tsum_pow_comp_apply_singleton`), left and right Green equations, strong-Markov
   submultiplicativity (`visitProb_mul_le`, `visitProb_mul_greenFun_le`, via `TauCeti`'s
   `markovChainLaw_restrict_map_successiveVisit_eq_smul`), and reachability equivalences.
3. **Level-increasing (DAG) Markov chains**: `IsLevelIncreasing`, vanishing of `matrixPow` below
   the level shift, automatic transience, `greenFun_self_eq_one`, `greenFun = visitProb`, and
   finite-range Green sum representation.
4. **Martin kernel & uniform upper bound**: `martinKernel`, `martinBound`, the uniform bound
   `martinKernel_le_martinBound`, and `IsMartinWeight` / `exists_isMartinWeight`.
5. **Discrete harmonicity bridge**: `IsMatrixHarmonic`, bridged via
   `isMatrixHarmonic_iff_isHarmonic_ofReal` to `ProbabilityTheory.Kernel.IsHarmonic`.
6. **Non-vacuity & sharpness witnesses**: deterministic right shift on `ℕ`, `Bool` flip chain
   (non-transient, non-level-increasing), geometric full-support matrix on `ℕ` (non-row-finite),
   and zero witnesses for `IsStochasticMatrix`, `IsMatrixHarmonic`, and `IsMartinWeight`.

## Main declarations

* `ProbabilityTheory.Kernel.IsStochasticMatrix`, `ProbabilityTheory.Kernel.IsRowFiniteMatrix`,
  `ProbabilityTheory.Kernel.transitionKernelOfMatrix`,
  `ProbabilityTheory.Kernel.isMarkovKernel_transitionKernelOfMatrix`,
  `ProbabilityTheory.Kernel.matrixPow`, `ProbabilityTheory.Kernel.isStochasticMatrix_matrixPow`,
  `ProbabilityTheory.Kernel.matrixPow_add`, `ProbabilityTheory.Kernel.matrixPow_succ_left`,
  `ProbabilityTheory.Kernel.matrixPow_succ_right`, `ProbabilityTheory.Kernel.mul_le_matrixPow_add`,
  `ProbabilityTheory.Kernel.summable_matrixPow_mul_of_isRowFiniteMatrix`,
  `ProbabilityTheory.Kernel.pathLaw`, `ProbabilityTheory.Kernel.isProbabilityMeasure_pathLaw`,
  `ProbabilityTheory.Kernel.pathLaw_apply_coord_zero`,
  `ProbabilityTheory.Kernel.pathLaw_cylinder_eq_prod`.
* `ProbabilityTheory.Kernel.greenFunENNReal`, `ProbabilityTheory.Kernel.greenFun`,
  `ProbabilityTheory.Kernel.greenFun_eq_tsum`, `ProbabilityTheory.Kernel.visitEvent`,
  `ProbabilityTheory.Kernel.firstVisitAtEvent`,
  `ProbabilityTheory.Kernel.visitEvent_eq_iUnion_firstVisitAtEvent`,
  `ProbabilityTheory.Kernel.visitProb`, `ProbabilityTheory.Kernel.IsTransientChain`,
  `ProbabilityTheory.Kernel.isTransientChain_iff_forall_isTransient`,
  `ProbabilityTheory.Kernel.greenFunENNReal_eq_visitProb_mul_self`,
  `ProbabilityTheory.Kernel.greenFun_eq_visitProb_mul_greenFun_self`,
  `ProbabilityTheory.Kernel.visitProb_eq_greenFun_div_self`,
  `ProbabilityTheory.Kernel.greenFun_eq_delta_add_left`,
  `ProbabilityTheory.Kernel.greenFun_eq_delta_add_right`,
  `ProbabilityTheory.Kernel.visitProb_mul_le`,
  `ProbabilityTheory.Kernel.visitProb_mul_greenFun_le`,
  `ProbabilityTheory.Kernel.IsReachableFrom`,
  `ProbabilityTheory.Kernel.greenFun_pos_iff_visitProb_pos`,
  `ProbabilityTheory.Kernel.greenFun_pos_iff_exists_matrixPow_pos`.
* `ProbabilityTheory.Kernel.IsLevelIncreasing`,
  `ProbabilityTheory.Kernel.matrixPow_eq_zero_of_lvl_lt`,
  `ProbabilityTheory.Kernel.matrixPow_succ_self_eq_zero`,
  `ProbabilityTheory.Kernel.greenFun_self_eq_one`,
  `ProbabilityTheory.Kernel.isTransientChain_of_isLevelIncreasing`,
  `ProbabilityTheory.Kernel.greenFun_eq_visitProb_of_isLevelIncreasing`,
  `ProbabilityTheory.Kernel.greenFun_eq_sum_range_of_isLevelIncreasing`.
* `ProbabilityTheory.Kernel.martinKernel`, `ProbabilityTheory.Kernel.martinBound`,
  `ProbabilityTheory.Kernel.martinKernel_le_martinBound`,
  `ProbabilityTheory.Kernel.IsMartinWeight`, `ProbabilityTheory.Kernel.exists_isMartinWeight`.
* `ProbabilityTheory.Kernel.IsMatrixHarmonic`,
  `ProbabilityTheory.Kernel.isMatrixHarmonic_iff_isHarmonic_ofReal`.
* Witnesses: `ProbabilityTheory.Kernel.rightShiftMatrix`,
  `ProbabilityTheory.Kernel.greenFun_rightShiftMatrix`, `ProbabilityTheory.Kernel.boolFlipMatrix`,
  `ProbabilityTheory.Kernel.not_isTransientChain_boolFlipMatrix`,
  `ProbabilityTheory.Kernel.geomMatrixNat`.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal BigOperators

namespace ProbabilityTheory.Kernel

private lemma tsum_eq_zero_of_forall {ι : Type*} {f : ι → ℝ} (hf : ∀ i, f i = 0) :
    ∑' i : ι, f i = 0 := (tsum_congr hf).trans tsum_zero

private lemma summable_mul_of_tsum_le {ι : Type*} {f g : ι → ℝ} {b : ℝ≥0∞}
    (hf : ∀ w, 0 ≤ f w) (hg : ∀ w, 0 ≤ g w) (hb : b ≠ ⊤)
    (hle : ∑' w : ι, ENNReal.ofReal (f w) * ENNReal.ofReal (g w) ≤ b) :
    Summable (fun w : ι ↦ f w * g w) := by
  have hsum := ENNReal.summable_toReal (ne_top_of_le_ne_top hb hle)
  have hfun : (fun w : ι ↦ (ENNReal.ofReal (f w) * ENNReal.ofReal (g w)).toReal) =
      fun w ↦ f w * g w := by
    ext w; rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hf w), ENNReal.toReal_ofReal (hg w)]
  rwa [hfun] at hsum

/-! ### 1. Real stochastic matrices and bridge to `Kernel V V` -/

section MatrixPredicates

variable {V : Type*}

/-- A real-valued matrix `P : V → V → ℝ` is **row-stochastic** if all entries are nonnegative
and every row is summable with sum equal to `1`. -/
def IsStochasticMatrix (P : V → V → ℝ) : Prop :=
  (∀ u v, 0 ≤ P u v) ∧ ∀ u, Summable (P u) ∧ ∑' v, P u v = 1

theorem isStochasticMatrix_def (P : V → V → ℝ) :
    IsStochasticMatrix P = ((∀ u v, 0 ≤ P u v) ∧ ∀ u, Summable (P u) ∧ ∑' v, P u v = 1) := rfl

@[simp, grind =] theorem isStochasticMatrix_iff {P : V → V → ℝ} :
    IsStochasticMatrix P ↔ (∀ u v, 0 ≤ P u v) ∧ ∀ u, Summable (P u) ∧ ∑' v, P u v = 1 := Iff.rfl

theorem IsStochasticMatrix.nonneg {P : V → V → ℝ} (hP : IsStochasticMatrix P) (u v : V) :
    0 ≤ P u v := hP.1 u v

theorem IsStochasticMatrix.summable {P : V → V → ℝ} (hP : IsStochasticMatrix P) (u : V) :
    Summable (P u) := (hP.2 u).1

theorem IsStochasticMatrix.tsum_eq_one {P : V → V → ℝ} (hP : IsStochasticMatrix P) (u : V) :
    ∑' v, P u v = 1 := (hP.2 u).2

theorem IsStochasticMatrix.le_one {P : V → V → ℝ} (hP : IsStochasticMatrix P) (u v : V) :
    P u v ≤ 1 :=
  hP.tsum_eq_one u ▸ Summable.le_tsum (hP.summable u) v fun w _ ↦ hP.nonneg u w

theorem IsStochasticMatrix.tsum_ofReal_eq_one {P : V → V → ℝ} (hP : IsStochasticMatrix P)
    (u : V) : ∑' v, ENNReal.ofReal (P u v) = 1 := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (hP.nonneg u) (hP.summable u), hP.tsum_eq_one u,
    ENNReal.ofReal_one]

/-- A real-valued matrix `P : V → V → ℝ` is **row-finite** if every row has finite support. -/
def IsRowFiniteMatrix (P : V → V → ℝ) : Prop :=
  ∀ u, {v : V | P u v ≠ 0}.Finite

theorem isRowFiniteMatrix_def (P : V → V → ℝ) :
    IsRowFiniteMatrix P = (∀ u, {v : V | P u v ≠ 0}.Finite) := rfl

@[simp, grind =] theorem isRowFiniteMatrix_iff {P : V → V → ℝ} :
    IsRowFiniteMatrix P ↔ ∀ u, {v : V | P u v ≠ 0}.Finite := Iff.rfl

/-- For a row-finite matrix `P`, `v ↦ P u v * f v` is summable for arbitrary `f : V → ℝ`. -/
theorem summable_mul_of_isRowFiniteMatrix {P : V → V → ℝ} (hfin : IsRowFiniteMatrix P)
    (f : V → ℝ) (u : V) : Summable (fun v ↦ P u v * f v) := by
  refine summable_of_ne_finset_zero (s := (hfin u).toFinset) fun v hv ↦ ?_
  have h0 : P u v = 0 := by
    by_contra hne; exact hv ((Set.Finite.mem_toFinset _).mpr hne)
  rw [h0, zero_mul]

/-- A real-valued matrix `P : V → V → ℝ` is **level-increasing** with respect to `lvl : V → ℕ`
if every strictly positive transition strictly increases the level. -/
def IsLevelIncreasing (P : V → V → ℝ) (lvl : V → ℕ) : Prop :=
  ∀ u v, 0 < P u v → lvl u < lvl v

theorem isLevelIncreasing_def (P : V → V → ℝ) (lvl : V → ℕ) :
    IsLevelIncreasing P lvl = (∀ u v, 0 < P u v → lvl u < lvl v) := rfl

@[simp, grind =] theorem isLevelIncreasing_iff {P : V → V → ℝ} {lvl : V → ℕ} :
    IsLevelIncreasing P lvl ↔ ∀ u v, 0 < P u v → lvl u < lvl v := Iff.rfl

/-- A real-valued function `h : V → ℝ` is **`P`-harmonic** if every row product `v ↦ P u v * h v`
is summable with sum equal to `h u`. -/
def IsMatrixHarmonic (P : V → V → ℝ) (h : V → ℝ) : Prop :=
  ∀ u, Summable (fun v ↦ P u v * h v) ∧ ∑' v, P u v * h v = h u

theorem isMatrixHarmonic_def (P : V → V → ℝ) (h : V → ℝ) :
    IsMatrixHarmonic P h = (∀ u, Summable (fun v ↦ P u v * h v) ∧ ∑' v, P u v * h v = h u) := rfl

@[simp, grind =] theorem isMatrixHarmonic_iff {P : V → V → ℝ} {h : V → ℝ} :
    IsMatrixHarmonic P h ↔
      ∀ u, Summable (fun v ↦ P u v * h v) ∧ ∑' v, P u v * h v = h u := Iff.rfl

/-- The zero function is `P`-harmonic for every matrix `P`. -/
theorem isMatrixHarmonic_zero (P : V → V → ℝ) : IsMatrixHarmonic P 0 := fun _ ↦ by simp

/-- Every constant function is `P`-harmonic for a row-stochastic matrix `P`. -/
theorem isMatrixHarmonic_const {P : V → V → ℝ} (hP : IsStochasticMatrix P) (c : ℝ) :
    IsMatrixHarmonic P (fun _ ↦ c) := fun u ↦
  ⟨(hP.summable u).mul_right c, by rw [tsum_mul_right, hP.tsum_eq_one u, one_mul]⟩

/-- Sum of two `P`-harmonic functions is `P`-harmonic. -/
theorem IsMatrixHarmonic.add {P : V → V → ℝ} {f g : V → ℝ}
    (hf : IsMatrixHarmonic P f) (hg : IsMatrixHarmonic P g) : IsMatrixHarmonic P (f + g) := by
  intro u
  have heq : (fun v ↦ P u v * (f + g) v) = fun v ↦ P u v * f v + P u v * g v := by
    ext v; simp [mul_add]
  rw [heq]
  refine ⟨(hf u).1.add (hg u).1, ?_⟩
  rw [Summable.tsum_add (hf u).1 (hg u).1, (hf u).2, (hg u).2]; rfl

/-- Scalar multiple of a `P`-harmonic function is `P`-harmonic. -/
theorem IsMatrixHarmonic.smul {P : V → V → ℝ} {f : V → ℝ} (hf : IsMatrixHarmonic P f) (c : ℝ) :
    IsMatrixHarmonic P (c • f) := fun u ↦ by
  have heq : (fun v ↦ P u v * (c • f) v) = fun v ↦ c * (P u v * f v) := by
    ext v; simp [mul_left_comm]
  rw [heq]
  exact ⟨(hf u).1.mul_left c, by rw [tsum_mul_left, (hf u).2]; rfl⟩

end MatrixPredicates

section KernelBridge

variable {V : Type*} [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-- Transition kernel `Kernel V V` associated to a real-valued matrix `P : V → V → ℝ` on a
countable state space, defined row-wise as `∑' v, ENNReal.ofReal (P u v) • Measure.dirac v`. -/
noncomputable def transitionKernelOfMatrix (P : V → V → ℝ) : Kernel V V :=
  ofFunOfCountable fun u ↦ Measure.sum fun v ↦ ENNReal.ofReal (P u v) • Measure.dirac v

/-- Pointwise row evaluation of `transitionKernelOfMatrix`. -/
theorem transitionKernelOfMatrix_apply (P : V → V → ℝ) (u : V) :
    transitionKernelOfMatrix P u =
      Measure.sum fun v ↦ ENNReal.ofReal (P u v) • Measure.dirac v := rfl

@[simp, grind =] theorem transitionKernelOfMatrix_apply_singleton (P : V → V → ℝ) (u v : V) :
    transitionKernelOfMatrix P u {v} = ENNReal.ofReal (P u v) := by
  classical
  rw [transitionKernelOfMatrix_apply, Measure.sum_apply _ (measurableSet_singleton v)]
  calc ∑' w : V, (ENNReal.ofReal (P u w) • Measure.dirac w) {v}
      = ∑' w : V, if w = v then ENNReal.ofReal (P u v) else 0 := by
        refine tsum_congr fun w ↦ ?_
        by_cases hw : w = v
        · subst hw; simp
        · simp [Measure.dirac_apply' _ (measurableSet_singleton v), hw]
    _ = ENNReal.ofReal (P u v) := tsum_ite_eq v _

/-- Total mass of the `u`-th row of `transitionKernelOfMatrix P`. -/
theorem transitionKernelOfMatrix_apply_univ (P : V → V → ℝ) (u : V) :
    transitionKernelOfMatrix P u Set.univ = ∑' v : V, ENNReal.ofReal (P u v) := by
  rw [transitionKernelOfMatrix_apply, Measure.sum_apply _ MeasurableSet.univ]; simp

/-- Lebesgue integral against `transitionKernelOfMatrix P u` as a countable series. -/
theorem lintegral_transitionKernelOfMatrix (P : V → V → ℝ) (f : V → ℝ≥0∞) (u : V) :
    ∫⁻ v, f v ∂(transitionKernelOfMatrix P u) = ∑' v : V, ENNReal.ofReal (P u v) * f v := by
  rw [lintegral_countable']
  exact tsum_congr fun v ↦ by rw [transitionKernelOfMatrix_apply_singleton, mul_comm]

/-- A row-stochastic real matrix induces a Markov transition kernel. -/
theorem isMarkovKernel_transitionKernelOfMatrix {P : V → V → ℝ} (hP : IsStochasticMatrix P) :
    IsMarkovKernel (transitionKernelOfMatrix P) :=
  ⟨fun u ↦ ⟨by rw [transitionKernelOfMatrix_apply_univ, hP.tsum_ofReal_eq_one u]⟩⟩

/-- **Exact harmonicity bridge**: for nonnegative `P` and nonnegative `h : V → ℝ`,
`IsMatrixHarmonic P h` holds iff `v ↦ ENNReal.ofReal (h v)` is
`(transitionKernelOfMatrix P)`-harmonic. -/
theorem isMatrixHarmonic_iff_isHarmonic_ofReal {P : V → V → ℝ}
    (hP : ∀ u v, 0 ≤ P u v) {h : V → ℝ} (hh : ∀ v, 0 ≤ h v) :
    IsMatrixHarmonic P h ↔
      (transitionKernelOfMatrix P).IsHarmonic (fun v ↦ ENNReal.ofReal (h v)) := by
  rw [isMatrixHarmonic_iff, isHarmonic_iff]
  have hmeas : Measurable (fun v ↦ ENNReal.ofReal (h v)) := measurable_of_countable _
  have hterm : ∀ u, (transitionKernelOfMatrix P).transitionOp (fun v ↦ ENNReal.ofReal (h v)) u =
      ∑' v, ENNReal.ofReal (P u v * h v) := fun u ↦ by
    rw [transitionOp_apply, lintegral_transitionKernelOfMatrix]
    exact tsum_congr fun v ↦ (ENNReal.ofReal_mul (hP u v)).symm
  refine ⟨fun hm ↦ ⟨hmeas, fun u ↦ ?_⟩, fun ⟨_, hh_eq⟩ u ↦ ?_⟩
  · rw [hterm u, ← ENNReal.ofReal_tsum_of_nonneg (fun v ↦ mul_nonneg (hP u v) (hh v)) (hm u).1,
      (hm u).2]
  · have hu : ∑' v, ENNReal.ofReal (P u v * h v) = ENNReal.ofReal (h u) := by
      rw [← hterm u, hh_eq u]
    have hEq : (fun v ↦ (ENNReal.ofReal (P u v * h v)).toReal) = fun v ↦ P u v * h v := by
      ext v; exact ENNReal.toReal_ofReal (mul_nonneg (hP u v) (hh v))
    have hsum : Summable (fun v ↦ P u v * h v) := by
      rw [← hEq]; exact ENNReal.summable_toReal (hu ▸ ENNReal.ofReal_ne_top)
    refine ⟨hsum, ?_⟩
    have hval := congrArg ENNReal.toReal hu
    rw [ENNReal.toReal_ofReal (hh u),
      ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.ofReal_ne_top)] at hval
    simpa [hEq] using hval

/-- The `n`-step transition probability `P^n(u, v) = ((κ ^ n) u {v}).toReal` associated to a real
matrix `P`, where `κ = transitionKernelOfMatrix P`. -/
noncomputable def matrixPow (P : V → V → ℝ) (n : ℕ) (u v : V) : ℝ :=
  (((transitionKernelOfMatrix P) ^ n) u {v}).toReal

theorem matrixPow_def (P : V → V → ℝ) (n : ℕ) (u v : V) :
    matrixPow P n u v = (((transitionKernelOfMatrix P) ^ n) u {v}).toReal := rfl

theorem matrixPow_nonneg (P : V → V → ℝ) (n : ℕ) (u v : V) : 0 ≤ matrixPow P n u v :=
  ENNReal.toReal_nonneg

@[simp, grind =] theorem matrixPow_zero_self (P : V → V → ℝ) (u : V) : matrixPow P 0 u u = 1 := by
  rw [matrixPow_def, pow_zero, Kernel.one_def, Kernel.id_apply,
    Measure.dirac_apply' _ (measurableSet_singleton u)]; simp

theorem matrixPow_zero_of_ne (P : V → V → ℝ) {u v : V} (huv : u ≠ v) :
    matrixPow P 0 u v = 0 := by
  rw [matrixPow_def, pow_zero, Kernel.one_def, Kernel.id_apply,
    Measure.dirac_apply' _ (measurableSet_singleton v)]; simp [huv]

theorem matrixPow_zero_eq_ite (P : V → V → ℝ) (u v : V) [Decidable (u = v)] :
    matrixPow P 0 u v = if u = v then 1 else 0 := by
  split_ifs with h
  · subst h; exact matrixPow_zero_self P u
  · exact matrixPow_zero_of_ne P h

theorem matrixPow_one {P : V → V → ℝ} (hP : IsStochasticMatrix P) (u v : V) :
    matrixPow P 1 u v = P u v := by
  rw [matrixPow_def, pow_one, transitionKernelOfMatrix_apply_singleton,
    ENNReal.toReal_ofReal (hP.nonneg u v)]

/-- For a row-stochastic matrix `P`, coercing `matrixPow P n u v` into `ℝ≥0∞` recovers
`((transitionKernelOfMatrix P) ^ n) u {v}` exactly. -/
theorem ofReal_matrixPow {P : V → V → ℝ} (hP : IsStochasticMatrix P) (n : ℕ) (u v : V) :
    ENNReal.ofReal (matrixPow P n u v) = ((transitionKernelOfMatrix P) ^ n) u {v} := by
  let _ := isMarkovKernel_transitionKernelOfMatrix hP
  exact ENNReal.ofReal_toReal (measure_ne_top _ _)

theorem matrixPow_le_one {P : V → V → ℝ} (hP : IsStochasticMatrix P) (n : ℕ) (u v : V) :
    matrixPow P n u v ≤ 1 := by
  let _ := isMarkovKernel_transitionKernelOfMatrix hP
  rw [matrixPow_def, ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one

/-- Every natural power `matrixPow P n` of a row-stochastic matrix is row-stochastic. -/
theorem isStochasticMatrix_matrixPow {P : V → V → ℝ} (hP : IsStochasticMatrix P) (n : ℕ) :
    IsStochasticMatrix (matrixPow P n) := by
  let _ := isMarkovKernel_transitionKernelOfMatrix hP
  refine ⟨fun u v ↦ matrixPow_nonneg P n u v, fun u ↦ ?_⟩
  have hsum_enn : ∑' v : V, ((transitionKernelOfMatrix P) ^ n) u {v} = 1 := by
    have h := lintegral_countable' (μ := ((transitionKernelOfMatrix P) ^ n) u) (fun _ ↦ (1 : ℝ≥0∞))
    simpa [lintegral_one] using h.symm
  have hsum : Summable (matrixPow P n u) :=
    ENNReal.summable_toReal (hsum_enn ▸ ENNReal.one_ne_top)
  refine ⟨hsum, (ENNReal.ofReal_eq_one).mp ?_⟩
  rw [ENNReal.ofReal_tsum_of_nonneg (fun v ↦ matrixPow_nonneg P n u v) hsum]
  simpa [ofReal_matrixPow hP] using hsum_enn

/-- Summability of the discrete Chapman–Kolmogorov product series. -/
theorem summable_matrixPow_mul {P : V → V → ℝ} (hP : IsStochasticMatrix P) (m n : ℕ) (u v : V) :
    Summable (fun w ↦ matrixPow P m u w * matrixPow P n w v) :=
  Summable.of_nonneg_of_le
    (fun w ↦ mul_nonneg (matrixPow_nonneg P m u w) (matrixPow_nonneg P n w v))
    (fun w ↦ mul_le_of_le_one_right (matrixPow_nonneg P m u w) (matrixPow_le_one hP n w v))
    ((isStochasticMatrix_matrixPow hP m).summable u)

/-- **Chapman–Kolmogorov equation** for real transition-matrix powers. -/
theorem matrixPow_add {P : V → V → ℝ} (hP : IsStochasticMatrix P) (m n : ℕ) (u v : V) :
    matrixPow P (m + n) u v = ∑' w : V, matrixPow P m u w * matrixPow P n w v := by
  have hnn : ∀ w, 0 ≤ matrixPow P m u w * matrixPow P n w v := fun w ↦
    mul_nonneg (matrixPow_nonneg P m u w) (matrixPow_nonneg P n w v)
  refine (ENNReal.ofReal_eq_ofReal_iff (matrixPow_nonneg P (m + n) u v) (tsum_nonneg hnn)).mp ?_
  rw [ofReal_matrixPow hP, pow_add_apply_eq_tsum,
    ENNReal.ofReal_tsum_of_nonneg hnn (summable_matrixPow_mul hP m n u v)]
  exact tsum_congr fun w ↦ by
    rw [ENNReal.ofReal_mul (matrixPow_nonneg P m u w), ofReal_matrixPow hP, ofReal_matrixPow hP]

/-- Left one-step recursion: `P^(n + 1)(u, v) = ∑' w, P u w * P^n(w, v)`. -/
theorem matrixPow_succ_left {P : V → V → ℝ} (hP : IsStochasticMatrix P) (n : ℕ) (u v : V) :
    matrixPow P (n + 1) u v = ∑' w : V, P u w * matrixPow P n w v := by
  rw [Nat.add_comm, matrixPow_add hP 1 n u v]
  exact tsum_congr fun w ↦ by rw [matrixPow_one hP]

/-- Right one-step recursion: `P^(n + 1)(u, v) = ∑' w, P^n(u, w) * P w v`. -/
theorem matrixPow_succ_right {P : V → V → ℝ} (hP : IsStochasticMatrix P) (n : ℕ) (u v : V) :
    matrixPow P (n + 1) u v = ∑' w : V, matrixPow P n u w * P w v := by
  rw [matrixPow_add hP n 1 u v]
  exact tsum_congr fun w ↦ by rw [matrixPow_one hP]

/-- Single-intermediate-state Chapman–Kolmogorov lower bound. -/
theorem mul_le_matrixPow_add {P : V → V → ℝ} (hP : IsStochasticMatrix P)
    (m n : ℕ) (u w v : V) :
    matrixPow P m u w * matrixPow P n w v ≤ matrixPow P (m + n) u v := by
  rw [matrixPow_add hP m n u v]
  exact Summable.le_tsum (summable_matrixPow_mul hP m n u v) w fun z _ ↦
    mul_nonneg (matrixPow_nonneg P m u z) (matrixPow_nonneg P n z v)

/-- Row-finiteness is preserved by all natural powers of a row-stochastic matrix. -/
theorem isRowFiniteMatrix_matrixPow {P : V → V → ℝ} (hP : IsStochasticMatrix P)
    (hfin : IsRowFiniteMatrix P) (n : ℕ) : IsRowFiniteMatrix (matrixPow P n) := by
  induction n with
  | zero =>
    intro u
    refine (Set.finite_singleton u).subset fun v hv ↦ ?_
    by_contra hne; exact hv (matrixPow_zero_of_ne P (Ne.symm hne))
  | succ n ih =>
    intro u
    refine ((ih u).biUnion fun w _ ↦ hfin w).subset fun v hv ↦ ?_
    simp only [Set.mem_ofPred_eq] at hv
    rw [matrixPow_succ_right hP n u v] at hv
    by_contra hnot
    refine hv (tsum_eq_zero_of_forall fun w ↦ ?_)
    by_cases hw : matrixPow P n u w = 0
    · rw [hw, zero_mul]
    · have hPw : P w v = 0 := by
        by_contra hne; exact hnot (Set.mem_biUnion hw hne)
      rw [hPw, mul_zero]

/-- For a row-finite stochastic matrix `P`, `v ↦ matrixPow P n u v * f v` is summable for
arbitrary `f : V → ℝ` and every `n : ℕ`. -/
theorem summable_matrixPow_mul_of_isRowFiniteMatrix {P : V → V → ℝ} (hP : IsStochasticMatrix P)
    (hfin : IsRowFiniteMatrix P) (n : ℕ) (f : V → ℝ) (u : V) :
    Summable (fun v ↦ matrixPow P n u v * f v) :=
  summable_mul_of_isRowFiniteMatrix (isRowFiniteMatrix_matrixPow hP hfin n) f u

/-- Path-space Markov chain law starting at `u : V` for a real matrix `P`, reusing
`TauCeti.Probability.markovChainLaw` when `IsStochasticMatrix P` holds (and `0` otherwise). -/
noncomputable def pathLaw (P : V → V → ℝ) (u : V) : Measure (ℕ → V) := by
  classical
  exact if hP : IsStochasticMatrix P then
    let _ := isMarkovKernel_transitionKernelOfMatrix hP
    markovChainLaw (Measure.dirac u) (transitionKernelOfMatrix P)
  else 0

/-- For a row-stochastic matrix `P`, `pathLaw P u` equals
`markovChainLaw (Measure.dirac u) (transitionKernelOfMatrix P)`. -/
theorem pathLaw_eq_markovChainLaw {P : V → V → ℝ} (hP : IsStochasticMatrix P)
    [IsMarkovKernel (transitionKernelOfMatrix P)] (u : V) :
    pathLaw P u = markovChainLaw (Measure.dirac u) (transitionKernelOfMatrix P) := by
  classical
  change (if h : IsStochasticMatrix P then _ else 0) = _
  rw [dite_eq_left hP]

/-- Fallback value `pathLaw P u = 0` when `P` is not row-stochastic. -/
theorem pathLaw_eq_zero_of_not_isStochasticMatrix {P : V → V → ℝ} (hP : ¬ IsStochasticMatrix P)
    (u : V) : pathLaw P u = 0 := by
  classical
  change (if h : IsStochasticMatrix P then _ else 0) = 0
  rw [dite_eq_right hP]

/-- Under `IsStochasticMatrix P`, `pathLaw P u` is a probability measure on `ℕ → V`. -/
theorem isProbabilityMeasure_pathLaw {P : V → V → ℝ} (hP : IsStochasticMatrix P) (u : V) :
    IsProbabilityMeasure (pathLaw P u) := by
  let _ := isMarkovKernel_transitionKernelOfMatrix hP
  rw [pathLaw_eq_markovChainLaw hP u]; infer_instance

/-- Marginal probability of being at `v` at time `n` under `pathLaw P u`. -/
theorem pathLaw_apply_coord {P : V → V → ℝ} (hP : IsStochasticMatrix P) (n : ℕ) (u v : V) :
    pathLaw P u {ω : ℕ → V | ω n = v} = ((transitionKernelOfMatrix P) ^ n) u {v} := by
  let _ := isMarkovKernel_transitionKernelOfMatrix hP
  rw [pathLaw_eq_markovChainLaw hP u, Measure.markovChainLaw_setOf_apply_eq_comp,
    Measure.dirac_bind ((transitionKernelOfMatrix P) ^ n).measurable]

/-- Initial-coordinate probability under `pathLaw P u`. -/
theorem pathLaw_apply_coord_zero {P : V → V → ℝ} (hP : IsStochasticMatrix P) (u v : V)
    [Decidable (u = v)] : pathLaw P u {ω : ℕ → V | ω 0 = v} = if u = v then 1 else 0 := by
  rw [pathLaw_apply_coord hP 0 u v, pow_zero, Kernel.one_def, Kernel.id_apply,
    Measure.dirac_apply' _ (measurableSet_singleton v)]
  split_ifs with h <;> simp [h]

/-- **Finite-prefix cylinder product formula** in `ℝ≥0∞` for `pathLaw P u`. -/
theorem pathLaw_cylinder_eq_prod {P : V → V → ℝ} (hP : IsStochasticMatrix P) (n : ℕ) (u : V)
    (w : Fin (n + 1) → V) [Decidable (u = w 0)] :
    pathLaw P u {ω : ℕ → V | ∀ i : Fin (n + 1), ω i.val = w i} =
      (if u = w 0 then 1 else 0) * ∏ i : Fin n, ENNReal.ofReal (P (w i.castSucc) (w i.succ)) := by
  let _ := isMarkovKernel_transitionKernelOfMatrix hP
  have hpre : Measurable (fun (ω : ℕ → V) (i : Fin (n + 1)) ↦ ω i.val) := by fun_prop
  have hset : {ω : ℕ → V | ∀ i : Fin (n + 1), ω i.val = w i} =
      (fun (ω : ℕ → V) (i : Fin (n + 1)) ↦ ω i.val) ⁻¹' {w} := by
    ext ω; simp [funext_iff]
  rw [pathLaw_eq_markovChainLaw hP u, hset,
    ← Measure.map_apply hpre (measurableSet_singleton w),
    markovChainLaw_map_prefix_apply_singleton]
  simp_rw [transitionKernelOfMatrix_apply_singleton]
  congr 1
  rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
  split_ifs with h <;> simp [h]

/-- Real-valued finite-prefix cylinder product formula for `pathLaw P u`. -/
theorem pathLaw_real_cylinder_eq_prod {P : V → V → ℝ} (hP : IsStochasticMatrix P) (n : ℕ) (u : V)
    (w : Fin (n + 1) → V) [Decidable (u = w 0)] :
    (pathLaw P u).real {ω : ℕ → V | ∀ i : Fin (n + 1), ω i.val = w i} =
      (if u = w 0 then 1 else 0) * ∏ i : Fin n, P (w i.castSucc) (w i.succ) := by
  rw [Measure.real, pathLaw_cylinder_eq_prod hP n u w, ENNReal.toReal_mul, ENNReal.toReal_prod]
  congr 1
  · split_ifs <;> simp
  · exact Finset.prod_congr rfl fun i _ ↦ ENNReal.toReal_ofReal (hP.nonneg _ _)

end KernelBridge

/-! ### 2. Green function, visit events, hitting probabilities, and transience -/

section VisitEvents

variable {V : Type*}

/-- The event that a trajectory `ω : ℕ → V` visits state `v` at some time `n : ℕ`. -/
def visitEvent (v : V) : Set (ℕ → V) := {ω | ∃ n : ℕ, ω n = v}

/-- The event that a trajectory `ω : ℕ → V` visits state `v` for the first time at time `n : ℕ`. -/
def firstVisitAtEvent (v : V) (n : ℕ) : Set (ℕ → V) := {ω | ω n = v ∧ ∀ k < n, ω k ≠ v}

@[simp, grind =] theorem mem_visitEvent {v : V} {ω : ℕ → V} :
    ω ∈ visitEvent v ↔ ∃ n : ℕ, ω n = v := Iff.rfl

@[simp, grind =] theorem mem_firstVisitAtEvent {v : V} {n : ℕ} {ω : ℕ → V} :
    ω ∈ firstVisitAtEvent v n ↔ ω n = v ∧ ∀ k < n, ω k ≠ v := Iff.rfl

/-- `visitEvent v` coincides with the finite hitting time
`{ω | Function.hittingAfter ω {v} 0 ≠ ⊤}`. -/
theorem visitEvent_eq_hittingAfter_ne_top (v : V) :
    visitEvent v = {ω : ℕ → V | Function.hittingAfter ω {v} 0 ≠ ⊤} := by
  ext ω
  simp only [mem_visitEvent, mem_ofPred_eq, ne_eq, Function.hittingAfter_eq_top_iff,
    mem_singleton_iff, Nat.zero_le, true_implies, not_forall, not_not]

/-- The first-visit events `{firstVisitAtEvent v n}` are pairwise disjoint in `n : ℕ`. -/
theorem pairwise_disjoint_firstVisitAtEvent (v : V) :
    Pairwise (Disjoint on firstVisitAtEvent v) := by
  intro m n hmn
  rw [Function.onFun, Set.disjoint_left]
  intro ω hm hn
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · exact hn.2 m hlt hm.1
  · exact hm.2 n hgt hn.1

/-- Decomposition of `visitEvent v` into pairwise disjoint first-visit times. -/
theorem visitEvent_eq_iUnion_firstVisitAtEvent (v : V) :
    visitEvent v = ⋃ n : ℕ, firstVisitAtEvent v n := by
  classical
  ext ω
  simp only [mem_visitEvent, mem_iUnion, mem_firstVisitAtEvent]
  exact ⟨fun h ↦ ⟨Nat.find h, Nat.find_spec h, fun k hk ↦ Nat.find_min h hk⟩,
    fun ⟨n, hn, _⟩ ↦ ⟨n, hn⟩⟩

variable [MeasurableSpace V] [MeasurableSingletonClass V]

/-- `visitEvent v` is measurable in the product `σ`-algebra on `ℕ → V`. -/
theorem measurableSet_visitEvent (v : V) : MeasurableSet (visitEvent v) := by
  rw [visitEvent_eq_hittingAfter_ne_top]
  exact measurableSet_hittingAfter_coord_ne_top (measurableSet_singleton v) 0

/-- `firstVisitAtEvent v n` is measurable in the product `σ`-algebra on `ℕ → V`. -/
theorem measurableSet_firstVisitAtEvent (v : V) (n : ℕ) :
    MeasurableSet (firstVisitAtEvent v n) := by
  have heq : firstVisitAtEvent v n =
      (fun ω : ℕ → V ↦ ω n) ⁻¹' {v} ∩ ⋂ k ∈ Finset.range n, ((fun ω : ℕ → V ↦ ω k) ⁻¹' {v})ᶜ := by
    ext ω; simp [Finset.mem_range]
  rw [heq]
  exact ((measurableSet_singleton v).preimage (measurable_pi_apply n)).inter
    (MeasurableSet.biInter (Set.to_countable _) fun k _ ↦
      ((measurableSet_singleton v).preimage (measurable_pi_apply k)).compl)

end VisitEvents

section GreenAndTransience

variable {V : Type*} [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-- Extended nonnegative Green function `G(u, v) = ∑' n : ℕ, (κ^n) u {v}` in `ℝ≥0∞`. -/
noncomputable def greenFunENNReal (P : V → V → ℝ) (u v : V) : ℝ≥0∞ :=
  ∑' n : ℕ, ((transitionKernelOfMatrix P) ^ n) u {v}

theorem greenFunENNReal_def (P : V → V → ℝ) (u v : V) :
    greenFunENNReal P u v = ∑' n : ℕ, ((transitionKernelOfMatrix P) ^ n) u {v} := rfl

/-- The diagonal extended Green function is always at least `1` (from the `n = 0` term). -/
theorem one_le_greenFunENNReal_self (P : V → V → ℝ) (u : V) :
    1 ≤ greenFunENNReal P u u := by
  rw [greenFunENNReal_def]
  calc (1 : ℝ≥0∞) = ((transitionKernelOfMatrix P) ^ 0) u {u} := by
        rw [pow_zero, Kernel.one_def, Kernel.id_apply,
          Measure.dirac_apply' _ (measurableSet_singleton u)]; simp
    _ ≤ ∑' n : ℕ, ((transitionKernelOfMatrix P) ^ n) u {u} :=
        le_tsum (fun n ↦ ((transitionKernelOfMatrix P) ^ n) u {u}) 0

/-- Left Green equation in `ℝ≥0∞`, valid unconditionally without finiteness hypotheses. -/
theorem greenFunENNReal_eq_delta_add_left (P : V → V → ℝ) (u v : V) [Decidable (u = v)] :
    greenFunENNReal P u v =
      (if u = v then 1 else 0) + ∑' w : V, ENNReal.ofReal (P u w) * greenFunENNReal P w v := by
  rw [greenFunENNReal_def, tsum_eq_zero_add' CompleteLattice.summable]
  congr 1
  · rw [pow_zero, Kernel.one_def, Kernel.id_apply,
      Measure.dirac_apply' _ (measurableSet_singleton v)]
    split_ifs with h <;> simp [h]
  · have hstep : ∀ n : ℕ, ((transitionKernelOfMatrix P) ^ (n + 1)) u {v} =
        ∑' w : V, ENNReal.ofReal (P u w) * ((transitionKernelOfMatrix P) ^ n) w {v} := fun n ↦ by
      rw [Nat.add_comm n 1, pow_add_apply_eq_tsum _ 1 n, pow_one]
      exact tsum_congr fun w ↦ by rw [transitionKernelOfMatrix_apply_singleton]
    simp_rw [hstep]
    rw [tsum_comm]
    exact tsum_congr fun w ↦ by rw [ENNReal.tsum_mul_left, greenFunENNReal_def]

/-- Right Green equation in `ℝ≥0∞`, valid unconditionally without finiteness hypotheses. -/
theorem greenFunENNReal_eq_delta_add_right (P : V → V → ℝ) (u v : V) [Decidable (u = v)] :
    greenFunENNReal P u v =
      (if u = v then 1 else 0) + ∑' w : V, greenFunENNReal P u w * ENNReal.ofReal (P w v) := by
  rw [greenFunENNReal_def, tsum_eq_zero_add' CompleteLattice.summable]
  congr 1
  · rw [pow_zero, Kernel.one_def, Kernel.id_apply,
      Measure.dirac_apply' _ (measurableSet_singleton v)]
    split_ifs with h <;> simp [h]
  · have hstep : ∀ n : ℕ, ((transitionKernelOfMatrix P) ^ (n + 1)) u {v} =
        ∑' w : V, ((transitionKernelOfMatrix P) ^ n) u {w} * ENNReal.ofReal (P w v) := fun n ↦ by
      rw [pow_add_apply_eq_tsum _ n 1, pow_one]
      exact tsum_congr fun w ↦ by rw [transitionKernelOfMatrix_apply_singleton]
    simp_rw [hstep]
    rw [tsum_comm]
    exact tsum_congr fun w ↦ by rw [ENNReal.tsum_mul_right, greenFunENNReal_def]

/-- Real-valued Green function `G(u, v) = (greenFunENNReal P u v).toReal`. Use only when
`greenFunENNReal P u v ≠ ⊤` (e.g. under `IsTransientChain P`). -/
noncomputable def greenFun (P : V → V → ℝ) (u v : V) : ℝ :=
  (greenFunENNReal P u v).toReal

theorem greenFun_def (P : V → V → ℝ) (u v : V) :
    greenFun P u v = (greenFunENNReal P u v).toReal := rfl

theorem greenFun_nonneg (P : V → V → ℝ) (u v : V) : 0 ≤ greenFun P u v := ENNReal.toReal_nonneg

theorem ofReal_greenFun {P : V → V → ℝ} {u v : V} (hfin : greenFunENNReal P u v ≠ ⊤) :
    ENNReal.ofReal (greenFun P u v) = greenFunENNReal P u v := ENNReal.ofReal_toReal hfin

/-- Summability of `n ↦ matrixPow P n u v` when `greenFunENNReal P u v ≠ ⊤`. -/
theorem summable_matrixPow_of_greenFunENNReal_ne_top {P : V → V → ℝ} {u v : V}
    (hfin : greenFunENNReal P u v ≠ ⊤) : Summable (fun n : ℕ ↦ matrixPow P n u v) :=
  ENNReal.summable_toReal hfin

/-- When `greenFunENNReal P u v ≠ ⊤`, `greenFun P u v = ∑' n, matrixPow P n u v`. -/
theorem greenFun_eq_tsum {P : V → V → ℝ} (hP : IsStochasticMatrix P) {u v : V}
    (hfin : greenFunENNReal P u v ≠ ⊤) : greenFun P u v = ∑' n : ℕ, matrixPow P n u v := by
  have hsum := summable_matrixPow_of_greenFunENNReal_ne_top hfin
  refine (ENNReal.ofReal_eq_ofReal_iff (greenFun_nonneg P u v)
    (tsum_nonneg fun n ↦ matrixPow_nonneg P n u v)).mp ?_
  rw [ofReal_greenFun hfin,
    ENNReal.ofReal_tsum_of_nonneg (fun n ↦ matrixPow_nonneg P n u v) hsum, greenFunENNReal_def]
  exact tsum_congr fun n ↦ (ofReal_matrixPow hP n u v).symm

/-- Hitting probability `F(u, v) = (pathLaw P u).real (visitEvent v)`. -/
noncomputable def visitProb (P : V → V → ℝ) (u v : V) : ℝ :=
  (pathLaw P u).real (visitEvent v)

theorem visitProb_def (P : V → V → ℝ) (u v : V) :
    visitProb P u v = (pathLaw P u).real (visitEvent v) := rfl

theorem visitProb_nonneg (P : V → V → ℝ) (u v : V) : 0 ≤ visitProb P u v :=
  MeasureTheory.measureReal_nonneg

theorem ofReal_visitProb {P : V → V → ℝ} (hP : IsStochasticMatrix P) (u v : V) :
    ENNReal.ofReal (visitProb P u v) = pathLaw P u (visitEvent v) := by
  have _ := isProbabilityMeasure_pathLaw hP u; exact ENNReal.ofReal_toReal (measure_ne_top _ _)

theorem visitProb_le_one {P : V → V → ℝ} (hP : IsStochasticMatrix P) (u v : V) :
    visitProb P u v ≤ 1 := by
  have _ := isProbabilityMeasure_pathLaw hP u; exact measureReal_le_one

theorem visitProb_self {P : V → V → ℝ} (hP : IsStochasticMatrix P) (u : V) :
    visitProb P u u = 1 := by
  let _ := isMarkovKernel_transitionKernelOfMatrix hP
  rw [visitProb_def, Measure.real, pathLaw_eq_markovChainLaw hP u,
    visitEvent_eq_hittingAfter_ne_top, markovChainLaw_dirac_setOf_hittingAfter_zero_ne_top,
    ENNReal.toReal_one]

/-- Decomposition of the hitting probability into first-visit times. -/
theorem pathLaw_visitEvent_eq_tsum_firstVisitAtEvent (P : V → V → ℝ) (u v : V) :
    pathLaw P u (visitEvent v) = ∑' n : ℕ, pathLaw P u (firstVisitAtEvent v n) := by
  rw [visitEvent_eq_iUnion_firstVisitAtEvent,
    measure_iUnion (pairwise_disjoint_firstVisitAtEvent v) (measurableSet_firstVisitAtEvent v)]

/-- **Visit–Green identity in `ℝ≥0∞`** (reusing `TauCeti`'s `tsum_pow_comp_apply_singleton`):
`G(u, v) = ℙ_u(visit v) * G(v, v)`. -/
theorem greenFunENNReal_eq_visitProb_mul_self {P : V → V → ℝ} (hP : IsStochasticMatrix P)
    (u v : V) : greenFunENNReal P u v = pathLaw P u (visitEvent v) * greenFunENNReal P v v := by
  let _ := isMarkovKernel_transitionKernelOfMatrix hP
  have h := tsum_pow_comp_apply_singleton (transitionKernelOfMatrix P) (Measure.dirac u) v
  simp_rw [Measure.dirac_bind ((transitionKernelOfMatrix P) ^ _).measurable] at h
  rw [greenFunENNReal_def, greenFunENNReal_def, pathLaw_eq_markovChainLaw hP u,
    visitEvent_eq_hittingAfter_ne_top]
  exact h

/-- `G(u, v) ≤ G(v, v)` in `ℝ≥0∞` for every row-stochastic matrix `P`. -/
theorem greenFunENNReal_le_self {P : V → V → ℝ} (hP : IsStochasticMatrix P) (u v : V) :
    greenFunENNReal P u v ≤ greenFunENNReal P v v := by
  have _ := isProbabilityMeasure_pathLaw hP u
  rw [greenFunENNReal_eq_visitProb_mul_self hP u v]
  exact mul_le_of_le_one_left' prob_le_one

/-- A matrix `P : V → V → ℝ` is a **transient chain** if its diagonal extended Green function
is finite at every state `u : V`. For Markov kernels this is equivalent to every state being
transient in `TauCeti`'s sense (`isTransientChain_iff_forall_isTransient`). -/
def IsTransientChain (P : V → V → ℝ) : Prop :=
  ∀ u : V, greenFunENNReal P u u < ⊤

theorem isTransientChain_def (P : V → V → ℝ) :
    IsTransientChain P = (∀ u : V, greenFunENNReal P u u < ⊤) := rfl

@[simp, grind =] theorem isTransientChain_iff {P : V → V → ℝ} :
    IsTransientChain P ↔ ∀ u : V, greenFunENNReal P u u < ⊤ := Iff.rfl

/-- Bridge to `TauCeti.Probability.MarkovChain.Recurrence.IsTransient` via
`isRecurrent_iff_tsum_eq_top`. -/
theorem isTransientChain_iff_forall_isTransient {P : V → V → ℝ}
    [IsMarkovKernel (transitionKernelOfMatrix P)] :
    IsTransientChain P ↔ ∀ u : V, (transitionKernelOfMatrix P).IsTransient u := by
  simp_rw [isTransientChain_iff, Kernel.isTransient_iff, isRecurrent_iff_tsum_eq_top,
    greenFunENNReal_def, lt_top_iff_ne_top]

/-- For a row-stochastic matrix `P`, transience is equivalent to finiteness of `G(u, v)` at
every pair `(u, v)`. -/
theorem isTransientChain_iff_forall_greenFunENNReal_lt_top {P : V → V → ℝ}
    (hP : IsStochasticMatrix P) : IsTransientChain P ↔ ∀ u v : V, greenFunENNReal P u v < ⊤ :=
  ⟨fun ht u v ↦ (greenFunENNReal_le_self hP u v).trans_lt (ht v), fun h u ↦ h u u⟩

theorem IsTransientChain.greenFunENNReal_lt_top {P : V → V → ℝ} (hP : IsStochasticMatrix P)
    (ht : IsTransientChain P) (u v : V) : greenFunENNReal P u v < ⊤ :=
  (isTransientChain_iff_forall_greenFunENNReal_lt_top hP).mp ht u v

theorem IsTransientChain.greenFunENNReal_ne_top {P : V → V → ℝ} (hP : IsStochasticMatrix P)
    (ht : IsTransientChain P) (u v : V) : greenFunENNReal P u v ≠ ⊤ :=
  (ht.greenFunENNReal_lt_top hP u v).ne

/-- For a row-stochastic matrix `P`, transience is equivalent to diagonal summability
`∀ u, Summable (fun n ↦ matrixPow P n u u)`. -/
theorem isTransientChain_iff_summable_diag {P : V → V → ℝ} (hP : IsStochasticMatrix P) :
    IsTransientChain P ↔ ∀ u : V, Summable (fun n : ℕ ↦ matrixPow P n u u) := by
  refine ⟨fun ht u ↦ summable_matrixPow_of_greenFunENNReal_ne_top (ht u).ne, fun hs u ↦ ?_⟩
  rw [greenFunENNReal_def]
  have heq : ∑' n : ℕ, ((transitionKernelOfMatrix P) ^ n) u {u} =
      ENNReal.ofReal (∑' n : ℕ, matrixPow P n u u) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun n ↦ matrixPow_nonneg P n u u) (hs u)]
    exact tsum_congr fun n ↦ (ofReal_matrixPow hP n u u).symm
  rw [heq]; exact ENNReal.ofReal_lt_top

/-- For a row-stochastic matrix `P`, transience is equivalent to full off-diagonal summability
`∀ u v, Summable (fun n ↦ matrixPow P n u v)`. -/
theorem isTransientChain_iff_summable {P : V → V → ℝ} (hP : IsStochasticMatrix P) :
    IsTransientChain P ↔ ∀ u v : V, Summable (fun n : ℕ ↦ matrixPow P n u v) :=
  ⟨fun ht u v ↦ summable_matrixPow_of_greenFunENNReal_ne_top (ht.greenFunENNReal_ne_top hP u v),
    fun hs ↦ (isTransientChain_iff_summable_diag hP).mpr fun u ↦ hs u u⟩

theorem one_le_greenFun_self {P : V → V → ℝ} (ht : IsTransientChain P) (u : V) :
    1 ≤ greenFun P u u := by
  rw [greenFun_def, ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono (ht u).ne (one_le_greenFunENNReal_self P u)

theorem greenFun_self_pos {P : V → V → ℝ} (ht : IsTransientChain P) (u : V) :
    0 < greenFun P u u := lt_of_lt_of_le zero_lt_one (one_le_greenFun_self ht u)

/-- **Visit–Green identity in `ℝ`**: `G(u, v) = F(u, v) * G(v, v)` for every row-stochastic
matrix `P` (at transient states both sides are finite and equal; at recurrent states `⊤.toReal = 0`
yields `0 = F(u, v) * 0`). See `visitProb_eq_greenFun_div_self` for the ratio under transience. -/
theorem greenFun_eq_visitProb_mul_greenFun_self {P : V → V → ℝ} (hP : IsStochasticMatrix P)
    (u v : V) : greenFun P u v = visitProb P u v * greenFun P v v := by
  rw [greenFun_def, greenFunENNReal_eq_visitProb_mul_self hP u v, ENNReal.toReal_mul]; rfl

/-- Ratio form of the visit–Green identity for transient stochastic matrices:
`F(u, v) = G(u, v) / G(v, v)`. -/
theorem visitProb_eq_greenFun_div_self {P : V → V → ℝ} (hP : IsStochasticMatrix P)
    (ht : IsTransientChain P) (u v : V) : visitProb P u v = greenFun P u v / greenFun P v v := by
  rw [greenFun_eq_visitProb_mul_greenFun_self hP u v,
    mul_div_cancel_right₀ _ (greenFun_self_pos ht v).ne']

/-- Summability of the left one-step Green series for a transient stochastic matrix. -/
theorem summable_mul_greenFun_left {P : V → V → ℝ} (hP : IsStochasticMatrix P)
    (ht : IsTransientChain P) (u v : V) : Summable (fun w : V ↦ P u w * greenFun P w v) := by
  classical
  refine summable_mul_of_tsum_le (hP.nonneg u) (fun w ↦ greenFun_nonneg P w v)
    (ht.greenFunENNReal_ne_top hP u v) ?_
  simp_rw [ofReal_greenFun (ht.greenFunENNReal_ne_top hP _ v)]
  exact greenFunENNReal_eq_delta_add_left P u v ▸ le_add_self

/-- **Left Green equation** for transient stochastic matrices:
`G(u, v) = δ_{u,v} + ∑' w, P u w * G(w, v)`. -/
theorem greenFun_eq_delta_add_left {P : V → V → ℝ} (hP : IsStochasticMatrix P)
    (ht : IsTransientChain P) (u v : V) [Decidable (u = v)] :
    greenFun P u v = (if u = v then 1 else 0) + ∑' w : V, P u w * greenFun P w v := by
  have hnn : ∀ w, 0 ≤ P u w * greenFun P w v := fun w ↦
    mul_nonneg (hP.nonneg u w) (greenFun_nonneg P w v)
  refine (ENNReal.ofReal_eq_ofReal_iff (greenFun_nonneg P u v)
    (add_nonneg (by split_ifs <;> norm_num) (tsum_nonneg hnn))).mp ?_
  rw [ofReal_greenFun (ht.greenFunENNReal_ne_top hP u v),
    greenFunENNReal_eq_delta_add_left P u v,
    ENNReal.ofReal_add (by split_ifs <;> norm_num) (tsum_nonneg hnn),
    ENNReal.ofReal_tsum_of_nonneg hnn (summable_mul_greenFun_left hP ht u v)]
  congr 1
  · split_ifs <;> simp
  · exact tsum_congr fun w ↦ by
      rw [ENNReal.ofReal_mul (hP.nonneg u w), ofReal_greenFun (ht.greenFunENNReal_ne_top hP w v)]

/-- Summability of the right one-step Green series for a transient stochastic matrix. -/
theorem summable_greenFun_mul_right {P : V → V → ℝ} (hP : IsStochasticMatrix P)
    (ht : IsTransientChain P) (u v : V) : Summable (fun w : V ↦ greenFun P u w * P w v) := by
  classical
  refine summable_mul_of_tsum_le (fun w ↦ greenFun_nonneg P u w) (fun w ↦ hP.nonneg w v)
    (ht.greenFunENNReal_ne_top hP u v) ?_
  simp_rw [ofReal_greenFun (ht.greenFunENNReal_ne_top hP u _)]
  exact greenFunENNReal_eq_delta_add_right P u v ▸ le_add_self

/-- **Right Green equation** for transient stochastic matrices:
`G(u, v) = δ_{u,v} + ∑' w, G(u, w) * P w v`. -/
theorem greenFun_eq_delta_add_right {P : V → V → ℝ} (hP : IsStochasticMatrix P)
    (ht : IsTransientChain P) (u v : V) [Decidable (u = v)] :
    greenFun P u v = (if u = v then 1 else 0) + ∑' w : V, greenFun P u w * P w v := by
  have hnn : ∀ w, 0 ≤ greenFun P u w * P w v := fun w ↦
    mul_nonneg (greenFun_nonneg P u w) (hP.nonneg w v)
  refine (ENNReal.ofReal_eq_ofReal_iff (greenFun_nonneg P u v)
    (add_nonneg (by split_ifs <;> norm_num) (tsum_nonneg hnn))).mp ?_
  rw [ofReal_greenFun (ht.greenFunENNReal_ne_top hP u v),
    greenFunENNReal_eq_delta_add_right P u v,
    ENNReal.ofReal_add (by split_ifs <;> norm_num) (tsum_nonneg hnn),
    ENNReal.ofReal_tsum_of_nonneg hnn (summable_greenFun_mul_right hP ht u v)]
  congr 1
  · split_ifs <;> simp
  · exact tsum_congr fun w ↦ by
      rw [ENNReal.ofReal_mul (greenFun_nonneg P u w),
        ofReal_greenFun (ht.greenFunENNReal_ne_top hP u w)]

/-- **Strong-Markov submultiplicativity of hitting probabilities** in `ℝ≥0∞`:
`ℙ_u(visit w) * ℙ_w(visit v) ≤ ℙ_u(visit v)`. -/
theorem pathLaw_visitEvent_mul_le {P : V → V → ℝ} (hP : IsStochasticMatrix P) (u w v : V) :
    pathLaw P u (visitEvent w) * pathLaw P w (visitEvent v) ≤ pathLaw P u (visitEvent v) := by
  let _ := isMarkovKernel_transitionKernelOfMatrix hP
  set κ := transitionKernelOfMatrix P
  set σ := successiveVisit (fun n (ω : ℕ → V) ↦ ω n) w 0
  set θ : (ℕ → V) → (ℕ → V) := stoppedValue (fun n ↦ (shift V)^[n]) σ
  have hσ_eq : {ω : ℕ → V | σ ω ≠ ⊤} = visitEvent w := by
    simp only [σ, successiveVisit_zero, visitEvent_eq_hittingAfter_ne_top]
  have hσ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ V)) σ :=
    Filtration.adapted_piLE.isStoppingTime_successiveVisit (measurableSet_singleton w) 0
  have hθ : Measurable θ :=
    measurable_stoppedValue_of_countable (fun n ↦ measurable_shift_iterate n) hσ.measurable'
  have hstrong := Measure.markovChainLaw_restrict_map_successiveVisit_eq_smul
    (Measure.dirac u) κ w 0
  have heval := congrArg (fun m : Measure (ℕ → V) ↦ m (visitEvent v)) hstrong
  simp only [smul_apply, smul_eq_mul] at heval
  rw [Measure.map_apply hθ (measurableSet_visitEvent v),
    Measure.restrict_apply ((measurableSet_visitEvent v).preimage hθ), hσ_eq] at heval
  rw [pathLaw_eq_markovChainLaw hP u, pathLaw_eq_markovChainLaw hP w, ← heval]
  refine measure_mono fun ω hω ↦ ?_
  obtain ⟨m, hm⟩ := hω.1
  refine ⟨m + (σ ω).untopA, ?_⟩
  simpa only [θ, stoppedValue, shift_iterate_apply] using hm

/-- **Strong-Markov submultiplicativity of hitting probabilities** in `ℝ`:
`F(u, w) * F(w, v) ≤ F(u, v)`. -/
theorem visitProb_mul_le {P : V → V → ℝ} (hP : IsStochasticMatrix P) (u w v : V) :
    visitProb P u w * visitProb P w v ≤ visitProb P u v := by
  have _ := isProbabilityMeasure_pathLaw hP u
  rw [visitProb_def, visitProb_def, visitProb_def, Measure.real, Measure.real, Measure.real,
    ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (pathLaw_visitEvent_mul_le hP u w v)

/-- **Strong-Markov hitting–Green inequality** in `ℝ≥0∞`:
`ℙ_u(visit w) * G(w, v) ≤ G(u, v)`. -/
theorem pathLaw_visitEvent_mul_greenFunENNReal_le {P : V → V → ℝ} (hP : IsStochasticMatrix P)
    (u w v : V) :
    pathLaw P u (visitEvent w) * greenFunENNReal P w v ≤ greenFunENNReal P u v := by
  rw [greenFunENNReal_eq_visitProb_mul_self hP w v, greenFunENNReal_eq_visitProb_mul_self hP u v,
    ← mul_assoc]
  exact mul_le_mul_left (pathLaw_visitEvent_mul_le hP u w v) (greenFunENNReal P v v)

/-- **Strong-Markov hitting–Green inequality** in `ℝ` for transient chains:
`F(u, w) * G(w, v) ≤ G(u, v)`. -/
theorem visitProb_mul_greenFun_le {P : V → V → ℝ} (hP : IsStochasticMatrix P)
    (ht : IsTransientChain P) (u w v : V) :
    visitProb P u w * greenFun P w v ≤ greenFun P u v := by
  rw [visitProb_def, greenFun_def, greenFun_def, Measure.real, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ht.greenFunENNReal_ne_top hP u v)
    (pathLaw_visitEvent_mul_greenFunENNReal_le hP u w v)

/-- Every state `u : V` is **reachable from `o : V`** under `P` if `∃ n, 0 < matrixPow P n o u`. -/
def IsReachableFrom (P : V → V → ℝ) (o : V) : Prop :=
  ∀ u : V, ∃ n : ℕ, 0 < matrixPow P n o u

theorem isReachableFrom_def (P : V → V → ℝ) (o : V) :
    IsReachableFrom P o = (∀ u : V, ∃ n : ℕ, 0 < matrixPow P n o u) := rfl

@[simp, grind =] theorem isReachableFrom_iff {P : V → V → ℝ} {o : V} :
    IsReachableFrom P o ↔ ∀ u : V, ∃ n : ℕ, 0 < matrixPow P n o u := Iff.rfl

/-- Positivity of `greenFunENNReal P u v` is equivalent to positivity of some power step mass. -/
theorem greenFunENNReal_pos_iff_exists_pow_pos (P : V → V → ℝ) (u v : V) :
    0 < greenFunENNReal P u v ↔ ∃ n : ℕ, 0 < ((transitionKernelOfMatrix P) ^ n) u {v} := by
  rw [greenFunENNReal_def, pos_iff_ne_zero, Ne, tsum_eq_zero_iff]
  push Not
  simp_rw [← pos_iff_ne_zero]

/-- Positivity of `greenFun P u v` is equivalent to `∃ n, 0 < matrixPow P n u v` for a transient
row-stochastic matrix `P`. -/
theorem greenFun_pos_iff_exists_matrixPow_pos {P : V → V → ℝ} (hP : IsStochasticMatrix P)
    (ht : IsTransientChain P) (u v : V) :
    0 < greenFun P u v ↔ ∃ n : ℕ, 0 < matrixPow P n u v := by
  rw [greenFun_def, ENNReal.toReal_pos_iff, and_iff_left (ht.greenFunENNReal_lt_top hP u v),
    greenFunENNReal_pos_iff_exists_pow_pos]
  refine exists_congr fun n ↦ ?_
  let _ := isMarkovKernel_transitionKernelOfMatrix hP
  rw [matrixPow_def, ENNReal.toReal_pos_iff, and_iff_left (measure_lt_top _ _)]

/-- Positivity of `greenFun P u v` is equivalent to `0 < visitProb P u v` for a transient
row-stochastic matrix `P`. -/
theorem greenFun_pos_iff_visitProb_pos {P : V → V → ℝ} (hP : IsStochasticMatrix P)
    (ht : IsTransientChain P) (u v : V) :
    0 < greenFun P u v ↔ 0 < visitProb P u v := by
  rw [greenFun_eq_visitProb_mul_greenFun_self hP u v]
  have hdiag : 0 < greenFun P v v := greenFun_self_pos ht v
  exact ⟨fun h ↦ (mul_pos_iff_of_pos_right hdiag).mp h, fun h ↦ mul_pos h hdiag⟩

/-- For a transient stochastic matrix `P`, reachability from `o` is equivalent to strict
positivity of `greenFun P o u` at every `u`. -/
theorem isReachableFrom_iff_forall_greenFun_pos {P : V → V → ℝ} (hP : IsStochasticMatrix P)
    (ht : IsTransientChain P) (o : V) : IsReachableFrom P o ↔ ∀ u : V, 0 < greenFun P o u := by
  simp_rw [isReachableFrom_iff, greenFun_pos_iff_exists_matrixPow_pos hP ht]

/-- For a transient stochastic matrix `P`, reachability from `o` is equivalent to strict
positivity of `visitProb P o u` at every `u`. -/
theorem isReachableFrom_iff_forall_visitProb_pos {P : V → V → ℝ} (hP : IsStochasticMatrix P)
    (ht : IsTransientChain P) (o : V) : IsReachableFrom P o ↔ ∀ u : V, 0 < visitProb P o u := by
  simp_rw [isReachableFrom_iff_forall_greenFun_pos hP ht, greenFun_pos_iff_visitProb_pos hP ht]

end GreenAndTransience

/-! ### 3. Level-increasing (DAG) Markov chains -/

section LevelIncreasing

variable {V : Type*} [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-- For a level-increasing stochastic matrix, `matrixPow P n u v = 0` whenever
`lvl v < lvl u + n`. -/
theorem matrixPow_eq_zero_of_lvl_lt {P : V → V → ℝ} {lvl : V → ℕ} (hP : IsStochasticMatrix P)
    (hlvl : IsLevelIncreasing P lvl) {n : ℕ} {u v : V} (hlt : lvl v < lvl u + n) :
    matrixPow P n u v = 0 := by
  induction n generalizing u with
  | zero => exact matrixPow_zero_of_ne P fun heq ↦ by subst heq; omega
  | succ n ih =>
    rw [matrixPow_succ_left hP n u v]
    refine tsum_eq_zero_of_forall fun w ↦ ?_
    rcases (hP.nonneg u w).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul]
    · have hltw := hlvl u w hpos
      rw [ih (u := w) (by omega), mul_zero]

/-- For a level-increasing stochastic matrix, `matrixPow P (n + 1) u u = 0`. -/
theorem matrixPow_succ_self_eq_zero {P : V → V → ℝ} {lvl : V → ℕ} (hP : IsStochasticMatrix P)
    (hlvl : IsLevelIncreasing P lvl) (n : ℕ) (u : V) : matrixPow P (n + 1) u u = 0 :=
  matrixPow_eq_zero_of_lvl_lt hP hlvl (by omega)

/-- For a level-increasing stochastic matrix, the diagonal extended Green function equals `1`. -/
theorem greenFunENNReal_self_eq_one {P : V → V → ℝ} {lvl : V → ℕ} (hP : IsStochasticMatrix P)
    (hlvl : IsLevelIncreasing P lvl) (u : V) : greenFunENNReal P u u = 1 := by
  rw [greenFunENNReal_def, tsum_eq_single 0]
  · rw [pow_zero, Kernel.one_def, Kernel.id_apply,
      Measure.dirac_apply' _ (measurableSet_singleton u)]; simp
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [← ofReal_matrixPow hP, matrixPow_succ_self_eq_zero hP hlvl m u, ENNReal.ofReal_zero]

/-- Every level-increasing row-stochastic matrix is transient. -/
theorem isTransientChain_of_isLevelIncreasing {P : V → V → ℝ} {lvl : V → ℕ}
    (hP : IsStochasticMatrix P) (hlvl : IsLevelIncreasing P lvl) : IsTransientChain P := fun u ↦ by
  rw [greenFunENNReal_self_eq_one hP hlvl u]; exact ENNReal.one_lt_top

/-- For a level-increasing stochastic matrix, the diagonal real Green function equals `1`. -/
theorem greenFun_self_eq_one {P : V → V → ℝ} {lvl : V → ℕ} (hP : IsStochasticMatrix P)
    (hlvl : IsLevelIncreasing P lvl) (u : V) : greenFun P u u = 1 := by
  rw [greenFun_def, greenFunENNReal_self_eq_one hP hlvl u, ENNReal.toReal_one]

/-- For a level-increasing stochastic matrix, every state is visited at most once, so
`greenFun P u v = visitProb P u v`. -/
theorem greenFun_eq_visitProb_of_isLevelIncreasing {P : V → V → ℝ} {lvl : V → ℕ}
    (hP : IsStochasticMatrix P) (hlvl : IsLevelIncreasing P lvl) (u v : V) :
    greenFun P u v = visitProb P u v := by
  rw [greenFun_eq_visitProb_mul_greenFun_self hP u v, greenFun_self_eq_one hP hlvl v, mul_one]

/-- For a level-increasing stochastic matrix, `greenFun P u v = 0` whenever `lvl v < lvl u`. -/
theorem greenFun_eq_zero_of_lvl_lt {P : V → V → ℝ} {lvl : V → ℕ} (hP : IsStochasticMatrix P)
    (hlvl : IsLevelIncreasing P lvl) {u v : V} (hlt : lvl v < lvl u) : greenFun P u v = 0 := by
  have ht := isTransientChain_of_isLevelIncreasing hP hlvl
  rw [greenFun_eq_tsum hP (ht.greenFunENNReal_ne_top hP u v)]
  exact tsum_eq_zero_of_forall fun n ↦ matrixPow_eq_zero_of_lvl_lt hP hlvl (by omega)

/-- **Finite-range Green sum** for a level-increasing stochastic matrix:
`greenFun P u v = ∑ n ∈ Finset.range (lvl v - lvl u + 1), matrixPow P n u v` (when
`lvl v < lvl u`, `lvl v - lvl u = 0` and the single `n = 0` term is `0`). -/
theorem greenFun_eq_sum_range_of_isLevelIncreasing {P : V → V → ℝ} {lvl : V → ℕ}
    (hP : IsStochasticMatrix P) (hlvl : IsLevelIncreasing P lvl) (u v : V) :
    greenFun P u v = ∑ n ∈ Finset.range (lvl v - lvl u + 1), matrixPow P n u v := by
  have ht := isTransientChain_of_isLevelIncreasing hP hlvl
  rw [greenFun_eq_tsum hP (ht.greenFunENNReal_ne_top hP u v)]
  refine tsum_eq_sum fun n hn ↦ ?_
  rw [Finset.mem_range, not_lt] at hn
  exact matrixPow_eq_zero_of_lvl_lt hP hlvl (by omega)

end LevelIncreasing

/-! ### 4. Martin kernel, uniform upper bound, and summable weights -/

section MartinKernel

variable {V : Type*} [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-- The **Martin kernel** `K(u, v) = G(u, v) / G(o, v)` normalized at root `o : V`. -/
noncomputable def martinKernel (P : V → V → ℝ) (o u v : V) : ℝ :=
  greenFun P u v / greenFun P o v

theorem martinKernel_def (P : V → V → ℝ) (o u v : V) :
    martinKernel P o u v = greenFun P u v / greenFun P o v := rfl

theorem martinKernel_nonneg (P : V → V → ℝ) (o u v : V) : 0 ≤ martinKernel P o u v :=
  div_nonneg (greenFun_nonneg P u v) (greenFun_nonneg P o v)

/-- Normalization at the root: `K(o, v) = 1` whenever `0 < greenFun P o v`. -/
theorem martinKernel_root {P : V → V → ℝ} {o v : V} (hv : 0 < greenFun P o v) :
    martinKernel P o o v = 1 := div_self hv.ne'

/-- At a transient chain, `martinKernel P o o o = 1`. -/
theorem martinKernel_self_root {P : V → V → ℝ} (ht : IsTransientChain P) (o : V) :
    martinKernel P o o o = 1 := martinKernel_root (greenFun_self_pos ht o)

/-- Uniform upper-bound constant `M(u) = F(o, u)⁻¹` for the Martin kernel `v ↦ K(u, v)`. -/
noncomputable def martinBound (P : V → V → ℝ) (o u : V) : ℝ :=
  (visitProb P o u)⁻¹

theorem martinBound_def (P : V → V → ℝ) (o u : V) :
    martinBound P o u = (visitProb P o u)⁻¹ := rfl

theorem martinBound_nonneg (P : V → V → ℝ) (o u : V) : 0 ≤ martinBound P o u :=
  inv_nonneg.mpr (visitProb_nonneg P o u)

theorem martinBound_pos {P : V → V → ℝ} {o u : V} (hu : 0 < visitProb P o u) :
    0 < martinBound P o u := inv_pos.mpr hu

theorem martinBound_root {P : V → V → ℝ} (hP : IsStochasticMatrix P) (o : V) :
    martinBound P o o = 1 := by rw [martinBound_def, visitProb_self hP o, inv_one]

/-- Division-free form of the uniform Martin kernel bound:
`greenFun P u v ≤ martinBound P o u * greenFun P o v`. -/
theorem greenFun_le_martinBound_mul {P : V → V → ℝ} (hP : IsStochasticMatrix P)
    (ht : IsTransientChain P) {o u : V} (hu : 0 < visitProb P o u) (v : V) :
    greenFun P u v ≤ martinBound P o u * greenFun P o v := by
  rw [martinBound_def, ← div_eq_inv_mul, le_div_iff₀' hu]
  exact visitProb_mul_greenFun_le hP ht o u v

/-- **Uniform upper bound on the Martin kernel**: for every transient row-stochastic matrix `P`
and every `u` with `0 < visitProb P o u`, `martinKernel P o u v ≤ martinBound P o u` holds for
every `v : V` (including `greenFun P o v = 0`, where `martinKernel` is `0`). -/
theorem martinKernel_le_martinBound {P : V → V → ℝ} (hP : IsStochasticMatrix P)
    (ht : IsTransientChain P) {o u : V} (hu : 0 < visitProb P o u) (v : V) :
    martinKernel P o u v ≤ martinBound P o u := by
  rcases (greenFun_nonneg P o v).eq_or_lt with h0 | hpos
  · rw [martinKernel_def, ← h0, div_zero]; exact martinBound_nonneg P o u
  · rw [martinKernel_def, div_le_iff₀ hpos]; exact greenFun_le_martinBound_mul hP ht hu v

/-- Off-diagonal harmonicity of the Martin kernel column `u ↦ martinKernel P o u v` at every
`u ≠ v` for a transient stochastic matrix `P` (vacuously `0 = 0` when `greenFun P o v = 0`). -/
theorem tsum_mul_martinKernel_of_ne {P : V → V → ℝ} (hP : IsStochasticMatrix P)
    (ht : IsTransientChain P) {o u v : V} (huv : u ≠ v) :
    Summable (fun w ↦ P u w * martinKernel P o w v) ∧
      ∑' w : V, P u w * martinKernel P o w v = martinKernel P o u v := by
  classical
  have hheq : (fun w ↦ P u w * martinKernel P o w v) =
      fun w ↦ (P u w * greenFun P w v) / greenFun P o v := by
    ext w; rw [martinKernel_def, mul_div_assoc]
  rw [hheq]
  refine ⟨(summable_mul_greenFun_left hP ht u v).div_const _, ?_⟩
  rw [tsum_div_const, martinKernel_def]
  have hg := greenFun_eq_delta_add_left hP ht u v
  rw [ite_eq_right huv, zero_add] at hg
  rw [← hg]

/-- Positive summable weighting `w : V → ℝ` dominating `martinBound P o u + 1`, used to metrize
the Martin compactification. -/
def IsMartinWeight (P : V → V → ℝ) (o : V) (w : V → ℝ) : Prop :=
  (∀ u : V, 0 < w u) ∧ Summable w ∧ Summable (fun u : V ↦ w u * (martinBound P o u + 1))

theorem isMartinWeight_def (P : V → V → ℝ) (o : V) (w : V → ℝ) :
    IsMartinWeight P o w = ((∀ u : V, 0 < w u) ∧ Summable w ∧
      Summable (fun u : V ↦ w u * (martinBound P o u + 1))) := rfl

@[simp, grind =] theorem isMartinWeight_iff {P : V → V → ℝ} {o : V} {w : V → ℝ} :
    IsMartinWeight P o w ↔ (∀ u : V, 0 < w u) ∧ Summable w ∧
      Summable (fun u : V ↦ w u * (martinBound P o u + 1)) := Iff.rfl

/-- Existence of positive summable normalizing weights `w : V → ℝ` satisfying
`Summable (fun u ↦ w u * (martinBound P o u + 1))` on any countable state space `V`. -/
theorem exists_isMartinWeight (P : V → V → ℝ) (o : V) :
    ∃ w : V → ℝ, IsMartinWeight P o w := by
  obtain ⟨e, he⟩ := Countable.exists_injective_nat V
  have hgeom : Summable (fun u : V ↦ (2 : ℝ)⁻¹ ^ (e u)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective he
  refine ⟨fun u ↦ ((2 : ℝ)⁻¹ ^ (e u)) / (martinBound P o u + 1),
    fun u ↦ div_pos (pow_pos (by norm_num) _) (by linarith [martinBound_nonneg P o u]), ?_, ?_⟩
  · exact Summable.of_nonneg_of_le
      (fun u ↦ div_nonneg (pow_nonneg (by norm_num) _) (by linarith [martinBound_nonneg P o u]))
      (fun u ↦ div_le_self (pow_nonneg (by norm_num) _) (by linarith [martinBound_nonneg P o u]))
      hgeom
  · have hEq : (fun u : V ↦ ((2 : ℝ)⁻¹ ^ (e u)) / (martinBound P o u + 1) *
        (martinBound P o u + 1)) = fun u ↦ (2 : ℝ)⁻¹ ^ (e u) := by
      ext u; exact div_mul_cancel₀ _ (by linarith [martinBound_nonneg P o u])
    rw [hEq]; exact hgeom

/-- On any nonempty state space, the zero weight is not a Martin weight. -/
theorem not_isMartinWeight_zero [Nonempty V] (P : V → V → ℝ) (o : V) : ¬ IsMartinWeight P o 0 :=
  fun hw ↦ let ⟨u⟩ := ‹Nonempty V›; lt_irrefl 0 (hw.1 u)

end MartinKernel

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Deterministic right shift transition matrix on `ℕ`: `P n (n + 1) = 1`. -/
def rightShiftMatrix (u v : ℕ) : ℝ := if v = u + 1 then 1 else 0

/-- `rightShiftMatrix` is row-stochastic. -/
theorem isStochasticMatrix_rightShiftMatrix : IsStochasticMatrix rightShiftMatrix := by
  refine ⟨fun u v ↦ by unfold rightShiftMatrix; split_ifs <;> norm_num, fun u ↦ ?_⟩
  refine ⟨summable_of_ne_finset_zero (s := {u + 1}) fun v hv ↦ by
      simp [rightShiftMatrix, Finset.mem_singleton.not.mp hv], ?_⟩
  rw [tsum_eq_single (u + 1) (fun v hv ↦ by simp [rightShiftMatrix, hv])]
  simp [rightShiftMatrix]

/-- `rightShiftMatrix` is row-finite. -/
theorem isRowFiniteMatrix_rightShiftMatrix : IsRowFiniteMatrix rightShiftMatrix := fun u ↦ by
  refine (Set.finite_singleton (u + 1)).subset fun v hv ↦ ?_
  by_contra hne
  simp only [Set.mem_singleton_iff] at hne
  exact hv (by simp [rightShiftMatrix, hne])

/-- `rightShiftMatrix` is level-increasing for `id : ℕ → ℕ`. -/
theorem isLevelIncreasing_rightShiftMatrix : IsLevelIncreasing rightShiftMatrix id := by
  intro u v hpos
  have heq : v = u + 1 := by by_contra hne; simp [rightShiftMatrix, hne] at hpos
  simp [heq]

/-- `rightShiftMatrix` is a transient Markov chain. -/
theorem isTransientChain_rightShiftMatrix : IsTransientChain rightShiftMatrix :=
  isTransientChain_of_isLevelIncreasing
    isStochasticMatrix_rightShiftMatrix isLevelIncreasing_rightShiftMatrix

/-- Explicit `n`-step power of `rightShiftMatrix`: `P^n(u, v) = 1` iff `v = u + n`. -/
theorem matrixPow_rightShiftMatrix (n u v : ℕ) :
    matrixPow rightShiftMatrix n u v = if v = u + n then 1 else 0 := by
  induction n generalizing u with
  | zero =>
    by_cases h : v = u
    · subst h; simp [matrixPow_zero_self]
    · simp [matrixPow_zero_of_ne rightShiftMatrix (Ne.symm h), h]
  | succ n ih =>
    rw [matrixPow_succ_left isStochasticMatrix_rightShiftMatrix n u v,
      tsum_eq_single (u + 1) fun w hw ↦ by simp [rightShiftMatrix, hw]]
    simp [rightShiftMatrix, ih (u + 1), add_assoc, add_comm 1 n]

/-- Explicit Green function of `rightShiftMatrix`: `G(u, v) = 1` if `u ≤ v`, else `0`. -/
theorem greenFun_rightShiftMatrix (u v : ℕ) :
    greenFun rightShiftMatrix u v = if u ≤ v then 1 else 0 := by
  rw [greenFun_eq_tsum isStochasticMatrix_rightShiftMatrix
    (isTransientChain_rightShiftMatrix.greenFunENNReal_ne_top
      isStochasticMatrix_rightShiftMatrix u v)]
  simp_rw [matrixPow_rightShiftMatrix]
  split_ifs with huv
  · rw [tsum_eq_single (v - u)]
    · simp [Nat.add_sub_of_le huv]
    · intro n hn
      have hne : v ≠ u + n := by omega
      simp [hne]
  · exact tsum_eq_zero_of_forall fun n ↦ by
      have hne : v ≠ u + n := by omega
      simp [hne]

/-- Explicit visit probability of `rightShiftMatrix`: `F(u, v) = 1` if `u ≤ v`, else `0`. -/
theorem visitProb_rightShiftMatrix (u v : ℕ) :
    visitProb rightShiftMatrix u v = if u ≤ v then 1 else 0 := by
  rw [← greenFun_eq_visitProb_of_isLevelIncreasing isStochasticMatrix_rightShiftMatrix
    isLevelIncreasing_rightShiftMatrix u v, greenFun_rightShiftMatrix]

/-- Every state in `ℕ` is reachable from `0` under `rightShiftMatrix`. -/
theorem isReachableFrom_rightShiftMatrix_zero : IsReachableFrom rightShiftMatrix 0 := fun u ↦
  ⟨u, by simp [matrixPow_rightShiftMatrix]⟩

/-- Not every state in `ℕ` is reachable from `1` under `rightShiftMatrix` (`0` is unreachable). -/
theorem not_isReachableFrom_rightShiftMatrix_one : ¬ IsReachableFrom rightShiftMatrix 1 := by
  intro hr
  obtain ⟨n, hn⟩ := hr 0
  have hne : (0 : ℕ) ≠ 1 + n := by omega
  simp [matrixPow_rightShiftMatrix, hne] at hn

/-- Explicit Martin kernel of `rightShiftMatrix` rooted at `0`. -/
theorem martinKernel_rightShiftMatrix (u v : ℕ) :
    martinKernel rightShiftMatrix 0 u v = if u ≤ v then 1 else 0 := by
  rw [martinKernel_def, greenFun_rightShiftMatrix, greenFun_rightShiftMatrix]; simp

/-- Non-harmonic witness for `rightShiftMatrix`: the identity function `n ↦ (n : ℝ)`. -/
theorem exists_not_isMatrixHarmonic_rightShiftMatrix :
    ∃ h : ℕ → ℝ, ¬ IsMatrixHarmonic rightShiftMatrix h := by
  refine ⟨fun n ↦ (n : ℝ), fun hm ↦ ?_⟩
  have h0 := (hm 0).2
  rw [tsum_eq_single 1 fun v hv ↦ by simp [rightShiftMatrix, hv]] at h0
  simp [rightShiftMatrix] at h0

/-- Deterministic two-state flip chain on `Bool`: `false ↔ true`. -/
def boolFlipMatrix (u v : Bool) : ℝ := if v = !u then 1 else 0

/-- `boolFlipMatrix` is row-stochastic. -/
theorem isStochasticMatrix_boolFlipMatrix : IsStochasticMatrix boolFlipMatrix := by
  refine ⟨fun u v ↦ by unfold boolFlipMatrix; split_ifs <;> norm_num, fun u ↦ ?_⟩
  refine ⟨(hasSum_fintype _).summable, ?_⟩
  rw [tsum_fintype, Fintype.sum_bool]
  cases u <;> simp [boolFlipMatrix]

private theorem pow_boolFlipMatrix_even (k : ℕ) (u : Bool) :
    ((transitionKernelOfMatrix boolFlipMatrix) ^ (2 * k)) u {u} = 1 := by
  induction k with
  | zero =>
    rw [mul_zero, pow_zero, Kernel.one_def, Kernel.id_apply,
      Measure.dirac_apply' _ (measurableSet_singleton u)]; simp
  | succ k ih =>
    have hstep : ∀ x : Bool, ((transitionKernelOfMatrix boolFlipMatrix) ^ 2) x {x} = 1 := by
      intro x
      rw [show (2 : ℕ) = 1 + 1 from rfl, pow_add_apply_eq_tsum, pow_one, tsum_fintype,
        Fintype.sum_bool]
      simp_rw [transitionKernelOfMatrix_apply_singleton]
      cases x <;> simp [boolFlipMatrix]
    rw [show 2 * (k + 1) = 2 * k + 2 from by omega, pow_add_apply_eq_tsum]
    refine le_antisymm ?_ ?_
    · let _ := isMarkovKernel_transitionKernelOfMatrix isStochasticMatrix_boolFlipMatrix
      rw [← pow_add_apply_eq_tsum]; exact prob_le_one
    · calc (1 : ℝ≥0∞)
          = ((transitionKernelOfMatrix boolFlipMatrix) ^ (2 * k)) u {u} *
              ((transitionKernelOfMatrix boolFlipMatrix) ^ 2) u {u} := by rw [ih, hstep u, mul_one]
        _ ≤ ∑' w : Bool, ((transitionKernelOfMatrix boolFlipMatrix) ^ (2 * k)) u {w} *
              ((transitionKernelOfMatrix boolFlipMatrix) ^ 2) w {u} :=
            le_tsum (fun w ↦ ((transitionKernelOfMatrix boolFlipMatrix) ^ (2 * k)) u {w} *
              ((transitionKernelOfMatrix boolFlipMatrix) ^ 2) w {u}) u

/-- Negative transience witness: the `Bool` flip chain is stochastic but not transient. -/
theorem not_isTransientChain_boolFlipMatrix : ¬ IsTransientChain boolFlipMatrix := by
  intro ht
  have htop : greenFunENNReal boolFlipMatrix false false = ⊤ := by
    rw [greenFunENNReal_def]
    refine eq_top_iff.mpr ?_
    calc (⊤ : ℝ≥0∞) = ∑' _ : ℕ, (1 : ℝ≥0∞) :=
          (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
      _ = ∑' k : ℕ, ((transitionKernelOfMatrix boolFlipMatrix) ^ (2 * k)) false {false} :=
          tsum_congr fun k ↦ (pow_boolFlipMatrix_even k false).symm
      _ ≤ ∑' n : ℕ, ((transitionKernelOfMatrix boolFlipMatrix) ^ n) false {false} :=
          tsum_comp_le_tsum_of_injective (f := fun k : ℕ ↦ 2 * k)
            (fun a b h ↦ by dsimp only at h; omega)
            (fun n ↦ ((transitionKernelOfMatrix boolFlipMatrix) ^ n) false {false})
  exact (ht false).ne htop

/-- Negative level-increasing witness: `boolFlipMatrix` admits no strictly increasing level map. -/
theorem not_isLevelIncreasing_boolFlipMatrix (lvl : Bool → ℕ) :
    ¬ IsLevelIncreasing boolFlipMatrix lvl := fun hlvl ↦ by
  have h1 : lvl false < lvl true := hlvl false true (by simp [boolFlipMatrix])
  have h2 : lvl true < lvl false := hlvl true false (by simp [boolFlipMatrix])
  omega

/-- Negative stochasticity witness: the zero matrix on `Bool` is not row-stochastic. -/
theorem not_isStochasticMatrix_zero_bool : ¬ IsStochasticMatrix (0 : Bool → Bool → ℝ) := fun h ↦ by
  have h1 := h.tsum_eq_one false; simp at h1

/-- Full-support geometric transition matrix on `ℕ`: `P u v = (2⁻¹)^(v + 1)`. -/
noncomputable def geomMatrixNat (_ : ℕ) (v : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ (v + 1)

/-- `geomMatrixNat` is row-stochastic. -/
theorem isStochasticMatrix_geomMatrixNat : IsStochasticMatrix geomMatrixNat := by
  refine ⟨fun _ v ↦ pow_nonneg (by norm_num) _, fun u ↦ ?_⟩
  have hgeom : Summable (fun v : ℕ ↦ (2 : ℝ)⁻¹ ^ v) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have heq : geomMatrixNat u = fun v : ℕ ↦ (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ v := by
    ext v; simp [geomMatrixNat, pow_succ']
  rw [heq]
  refine ⟨hgeom.mul_left _, ?_⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

/-- Negative row-finiteness witness: `geomMatrixNat` is row-stochastic with infinite row support. -/
theorem not_isRowFiniteMatrix_geomMatrixNat : ¬ IsRowFiniteMatrix geomMatrixNat := fun hfin ↦ by
  have huniv : {v : ℕ | geomMatrixNat 0 v ≠ 0} = Set.univ := by ext v; simp [geomMatrixNat]
  have h := hfin 0; rw [huniv] at h; exact Set.infinite_univ h

end Witnesses

end ProbabilityTheory.Kernel
