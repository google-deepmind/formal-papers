module

public import PaperLib.Probability.MarkovChain.MartinBoundary.GreenKernel
public import PaperLib.Probability.MarkovProcess.IntertwiningDuality
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.Kernel.Invariance
public import TauCeti.Probability.Kernel.PMF
public import TauCeti.Probability.MarkovChain.Stationary

/-!
# Finite Stochastic Matrices, Transition PMFs, and Markov Kernels

Canonical interoperability bridge on a finite measurable state space
`[Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]` unifying:

1. **Parallel stochastic-matrix predicates**: exact equivalence between
   `ProbabilityTheory.IsStochasticMatrix`, `ProbabilityTheory.Kernel.IsStochasticMatrix`,
   membership in `Matrix.rowStochastic ℝ S`, and row-wise `ProbabilityTheory.IsProbDist`.
2. **Three-way canonical bijection**: `stochasticMatrixToKernel`, `kernelToStochasticMatrix`,
   `stochasticMatrixEquivMarkovKernel`, `stochasticMatrixEquivPMF`, and `pmfEquivMarkovKernel`,
   together with compatibility with `Matrix.rowStochastic.toKernel` and
   `ProbabilityTheory.Kernel.toMatrix`.
3. **Semigroup and Chapman–Kolmogorov homomorphisms**: `stochasticMatrixToKernel_one`,
   `stochasticMatrixToKernel_mul`, `matrixPow_toKernel_eq_iterComp`, `kernel_pow_eq_iterComp`,
   `kernelMatrixPow_eq_matrix_pow`, and the inverse homomorphisms for `kernelToStochasticMatrix`.
4. **Vector-matrix and measure-bind actions**: `probVecToMeasure`, `measureToVec`, and exact
   intertwining of `π ᵥ* P` and `π ᵥ* P ^ n` with `μ.bind κ`, `μ.bind (κ ^ n)`, and `PMF.bind`.
5. **Non-vacuity and sharpness witnesses**: asymmetric 2-state chain `biasedTwoStateMatrix` on
   `Fin 2` and non-stochasticity of the zero matrix.

## Main declarations

* `ProbabilityTheory.MarkovKernelInterop.isStochasticMatrix_iff_kernelIsStochastic`
* `ProbabilityTheory.MarkovKernelInterop.stochasticMatrixToKernel`
* `ProbabilityTheory.MarkovKernelInterop.kernelToStochasticMatrix`
* `ProbabilityTheory.MarkovKernelInterop.stochasticMatrixEquivMarkovKernel`
* `ProbabilityTheory.MarkovKernelInterop.stochasticMatrixEquivPMF`
* `ProbabilityTheory.MarkovKernelInterop.pmfEquivMarkovKernel`
* `ProbabilityTheory.MarkovKernelInterop.matrixPow_toKernel_eq_iterComp`
* `ProbabilityTheory.MarkovKernelInterop.probVecToMeasure`
* `ProbabilityTheory.MarkovKernelInterop.measureToVec`
* `ProbabilityTheory.MarkovKernelInterop.probVecToMeasure_vecMul`
* `ProbabilityTheory.MarkovKernelInterop.probVecToMeasure_vecMul_pow`
* `ProbabilityTheory.MarkovKernelInterop.biasedTwoStateMatrix`
-/

public section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix NNReal ProbabilityTheory

namespace ProbabilityTheory.MarkovKernelInterop

/-! ### 1. Equivalence of parallel stochastic-matrix predicates -/

section PredicateEquiv

variable {S : Type*}

/-- On a finite state space `S`, the finite-sum stochastic-matrix predicate
`ProbabilityTheory.IsStochasticMatrix` is equivalent to the countable-sum predicate
`ProbabilityTheory.Kernel.IsStochasticMatrix`. -/
theorem isStochasticMatrix_iff_kernelIsStochastic [Fintype S] (P : Matrix S S ℝ) :
    ProbabilityTheory.IsStochasticMatrix P ↔ ProbabilityTheory.Kernel.IsStochasticMatrix P := by
  rw [ProbabilityTheory.isStochasticMatrix_iff]
  change ((∀ x y, 0 ≤ P x y) ∧ ∀ x, ∑ y, P x y = 1) ↔
    ProbabilityTheory.Kernel.IsStochasticMatrix (fun x y ↦ P x y)
  rw [ProbabilityTheory.Kernel.isStochasticMatrix_iff]
  refine and_congr Iff.rfl (forall_congr' fun x ↦ ?_)
  rw [tsum_fintype]
  exact ⟨fun h ↦ ⟨(hasSum_fintype (P x)).summable, h⟩, fun h ↦ h.2⟩

/-- Row-stochasticity of a real matrix `P : Matrix S S ℝ` is equivalent to every row being a
finite probability distribution `ProbabilityTheory.IsProbDist`. -/
theorem isStochasticMatrix_iff_forall_isProbDist [Fintype S] (P : Matrix S S ℝ) :
    ProbabilityTheory.IsStochasticMatrix P ↔ ∀ x : S, IsProbDist (P x) := by
  simp only [ProbabilityTheory.isStochasticMatrix_iff, isProbDist_iff, forall_and]

/-- On a finite state space `S`, `ProbabilityTheory.Kernel.IsStochasticMatrix` coincides with
membership in Mathlib's `Matrix.rowStochastic ℝ S`. -/
theorem isStochasticMatrix_iff_mem_rowStochastic_real [Fintype S] [DecidableEq S]
    (P : Matrix S S ℝ) :
    ProbabilityTheory.Kernel.IsStochasticMatrix P ↔ P ∈ Matrix.rowStochastic ℝ S := by
  rw [← isStochasticMatrix_iff_kernelIsStochastic,
    ProbabilityTheory.isStochasticMatrix_iff_mem_rowStochastic]

end PredicateEquiv

/-! ### 2. Canonical conversions between stochastic matrices, transition PMFs, and kernels -/

section KernelMatrixConversions

variable {S : Type*} [MeasurableSpace S]

/-- Transition kernel `Kernel S S` associated to a real matrix `P : Matrix S S ℝ` on a countable
measurable singleton space `S`, defined via `ProbabilityTheory.Kernel.transitionKernelOfMatrix`. -/
noncomputable def stochasticMatrixToKernel [Countable S] [MeasurableSingletonClass S]
    (P : Matrix S S ℝ) : Kernel S S :=
  ProbabilityTheory.Kernel.transitionKernelOfMatrix (fun x y ↦ P x y)

/-- Definitional unfolding of `stochasticMatrixToKernel`. -/
theorem stochasticMatrixToKernel_def [Countable S] [MeasurableSingletonClass S]
    (P : Matrix S S ℝ) :
    stochasticMatrixToKernel P =
      ProbabilityTheory.Kernel.transitionKernelOfMatrix (fun x y ↦ P x y) := by rfl

/-- Row-wise evaluation of `stochasticMatrixToKernel`. -/
theorem stochasticMatrixToKernel_apply [Countable S] [MeasurableSingletonClass S]
    (P : Matrix S S ℝ) (x : S) :
    stochasticMatrixToKernel P x =
      Measure.sum fun y ↦ ENNReal.ofReal (P x y) • Measure.dirac y := by rfl

/-- Singleton evaluation of `stochasticMatrixToKernel`. -/
@[simp, grind =]
theorem stochasticMatrixToKernel_apply_singleton [Countable S] [MeasurableSingletonClass S]
    (P : Matrix S S ℝ) (x y : S) :
    stochasticMatrixToKernel P x {y} = ENNReal.ofReal (P x y) :=
  ProbabilityTheory.Kernel.transitionKernelOfMatrix_apply_singleton (fun u v ↦ P u v) x y

/-- Total mass of a row of `stochasticMatrixToKernel P` on a finite state space. -/
theorem stochasticMatrixToKernel_apply_univ [Fintype S] [MeasurableSingletonClass S]
    (P : Matrix S S ℝ) (x : S) :
    stochasticMatrixToKernel P x Set.univ = ∑ y : S, ENNReal.ofReal (P x y) := by
  rw [stochasticMatrixToKernel_def, ProbabilityTheory.Kernel.transitionKernelOfMatrix_apply_univ,
    tsum_fintype]

/-- Every matrix `P : Matrix S S ℝ` on a finite space induces a finite transition kernel. -/
theorem isFiniteKernel_stochasticMatrixToKernel [Finite S] [MeasurableSingletonClass S]
    (P : Matrix S S ℝ) : IsFiniteKernel (stochasticMatrixToKernel P) := by
  let _ : Fintype S := Fintype.ofFinite S
  refine ⟨⟨Finset.univ.sup (fun x : S ↦ ∑ y : S, ENNReal.ofReal (P x y)), ?_, fun x ↦ ?_⟩⟩
  · rw [Finset.sup_lt_iff ENNReal.zero_lt_top]
    intro x _
    exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top
  · rw [stochasticMatrixToKernel_apply_univ]
    exact Finset.le_sup (f := fun x : S ↦ ∑ y : S, ENNReal.ofReal (P x y)) (Finset.mem_univ x)

/-- Every finite row-stochastic matrix induces a Markov kernel. -/
theorem isMarkovKernel_stochasticMatrixToKernel [Fintype S] [MeasurableSingletonClass S]
    {P : Matrix S S ℝ} (hP : ProbabilityTheory.IsStochasticMatrix P) :
    IsMarkovKernel (stochasticMatrixToKernel P) :=
  ProbabilityTheory.Kernel.isMarkovKernel_transitionKernelOfMatrix
    ((isStochasticMatrix_iff_kernelIsStochastic P).mp hP)

/-- Real-valued transition matrix `Matrix S S ℝ` extracted from a kernel `κ : Kernel S S` by
evaluating singleton probabilities `fun x y ↦ (κ x {y}).toReal`. -/
noncomputable def kernelToStochasticMatrix (κ : Kernel S S) : Matrix S S ℝ :=
  fun x y ↦ (κ x {y}).toReal

/-- Definitional unfolding of `kernelToStochasticMatrix`. -/
theorem kernelToStochasticMatrix_def (κ : Kernel S S) :
    kernelToStochasticMatrix κ = fun x y ↦ (κ x {y}).toReal := by rfl

/-- Entrywise evaluation of `kernelToStochasticMatrix`. -/
@[simp, grind =]
theorem kernelToStochasticMatrix_apply (κ : Kernel S S) (x y : S) :
    kernelToStochasticMatrix κ x y = (κ x {y}).toReal := by rfl

/-- Every entry of `kernelToStochasticMatrix κ` is nonnegative. -/
theorem kernelToStochasticMatrix_nonneg (κ : Kernel S S) (x y : S) :
    0 ≤ kernelToStochasticMatrix κ x y :=
  ENNReal.toReal_nonneg

/-- Coercing `kernelToStochasticMatrix κ x y` back into `ℝ≥0∞` recovers `κ x {y}` for every
finite kernel `κ`. -/
theorem ofReal_kernelToStochasticMatrix (κ : Kernel S S) [IsFiniteKernel κ] (x y : S) :
    ENNReal.ofReal (kernelToStochasticMatrix κ x y) = κ x {y} :=
  ENNReal.ofReal_toReal (measure_ne_top (κ x) {y})

/-- `kernelToStochasticMatrix κ` equals the real coercion of `TauCeti`'s `κ.toMatrix`. -/
theorem kernelToStochasticMatrix_eq_coe_toMatrix (κ : Kernel S S) (x y : S) :
    kernelToStochasticMatrix κ x y = (κ.toMatrix x y : ℝ) := by
  rw [kernelToStochasticMatrix_apply, Kernel.toMatrix_apply, ENNReal.coe_toNNReal_eq_toReal]

/-- Every Markov kernel on a finite measurable singleton space has a row-stochastic real matrix. -/
theorem isStochasticMatrix_kernelToStochasticMatrix [Fintype S] [MeasurableSingletonClass S]
    (κ : Kernel S S) [IsMarkovKernel κ] :
    ProbabilityTheory.IsStochasticMatrix (kernelToStochasticMatrix κ) := by
  refine ⟨kernelToStochasticMatrix_nonneg κ, fun x ↦ ?_⟩
  have hsum : ∑ y : S, κ x {y} = 1 := by
    have h := lintegral_countable' (μ := κ x) (fun _ ↦ (1 : ℝ≥0∞))
    rw [lintegral_one, measure_univ, tsum_fintype] at h
    simp only [one_mul] at h
    exact h.symm
  have htr := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_sum (fun y _ ↦ measure_ne_top (κ x) {y}), ENNReal.toReal_one] at htr
  exact htr

/-- Left inverse on entrywise nonnegative matrices: recovering the matrix from its induced kernel
yields the original matrix `P`. -/
theorem kernelToStochasticMatrix_stochasticMatrixToKernel [Countable S]
    [MeasurableSingletonClass S] {P : Matrix S S ℝ} (hP : ∀ x y, 0 ≤ P x y) :
    kernelToStochasticMatrix (stochasticMatrixToKernel P) = P := by
  ext x y
  rw [kernelToStochasticMatrix_apply, stochasticMatrixToKernel_apply_singleton,
    ENNReal.toReal_ofReal (hP x y)]

/-- Right inverse on finite kernels: rebuilding a kernel from its extracted real matrix recovers
`κ`. -/
theorem stochasticMatrixToKernel_kernelToStochasticMatrix [Countable S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsFiniteKernel κ] :
    stochasticMatrixToKernel (kernelToStochasticMatrix κ) = κ := by
  classical
  ext x s hs
  have h1 : stochasticMatrixToKernel (kernelToStochasticMatrix κ) x s =
      ∑' y : S, (if y ∈ s then κ x {y} else 0) := by
    rw [stochasticMatrixToKernel_apply, Measure.sum_apply _ hs]
    refine tsum_congr fun y ↦ ?_
    rw [_root_.smul_apply, smul_eq_mul, ofReal_kernelToStochasticMatrix,
      Measure.dirac_apply' y hs, Set.indicator_apply]
    split_ifs <;> simp
  have h2 : κ x s = ∑' y : S, (if y ∈ s then κ x {y} else 0) := by
    have h := lintegral_countable' (μ := κ x) (s.indicator (fun _ ↦ (1 : ℝ≥0∞)))
    rw [lintegral_indicator hs, setLIntegral_one] at h
    refine h.trans (tsum_congr fun y ↦ ?_)
    rw [Set.indicator_apply]
    split_ifs <;> simp
  exact h1.trans h2.symm

/-- `stochasticMatrixToKernel` agrees with `TauCeti`'s `Matrix.rowStochastic.toKernel` when
applied to the real coercion of an `ℝ≥0` row-stochastic matrix. -/
theorem stochasticMatrixToKernel_eq_rowStochastic_toKernel [Fintype S] [DecidableEq S]
    [MeasurableSingletonClass S] (M : Matrix.rowStochastic ℝ≥0 S) :
    stochasticMatrixToKernel (fun x y ↦ (M.val x y : ℝ)) = Matrix.rowStochastic.toKernel M := by
  have hM : IsMarkovKernel (Matrix.rowStochastic.toKernel M) := inferInstance
  have hmat : kernelToStochasticMatrix (Matrix.rowStochastic.toKernel M) =
      fun x y ↦ (M.val x y : ℝ) := by
    ext x y
    rw [kernelToStochasticMatrix_apply, Matrix.rowStochastic.toKernel_apply_singleton,
      ENNReal.coe_toReal]
  rw [← hmat, stochasticMatrixToKernel_kernelToStochasticMatrix]

end KernelMatrixConversions

section CanonicalEquivs

/-- Canonical bijection between real row-stochastic matrices on a finite measurable singleton space
`S` and Markov kernels `Kernel S S`. -/
noncomputable def stochasticMatrixEquivMarkovKernel (S : Type*) [Fintype S]
    [MeasurableSpace S] [MeasurableSingletonClass S] :
    {P : Matrix S S ℝ // ProbabilityTheory.IsStochasticMatrix P} ≃
      {κ : Kernel S S // IsMarkovKernel κ} where
  toFun P := ⟨stochasticMatrixToKernel P.val, isMarkovKernel_stochasticMatrixToKernel P.property⟩
  invFun κ :=
    let _ := κ.property
    ⟨kernelToStochasticMatrix κ.val, isStochasticMatrix_kernelToStochasticMatrix κ.val⟩
  left_inv P := Subtype.ext (kernelToStochasticMatrix_stochasticMatrixToKernel P.property.nonneg)
  right_inv κ :=
    let _ := κ.property
    Subtype.ext (stochasticMatrixToKernel_kernelToStochasticMatrix κ.val)

/-- Forward evaluation of `stochasticMatrixEquivMarkovKernel`. -/
@[simp, grind =]
theorem stochasticMatrixEquivMarkovKernel_apply {S : Type*} [Fintype S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    (P : {P : Matrix S S ℝ // ProbabilityTheory.IsStochasticMatrix P}) :
    (stochasticMatrixEquivMarkovKernel S P).val = stochasticMatrixToKernel P.val := by rfl

/-- Inverse evaluation of `stochasticMatrixEquivMarkovKernel`. -/
@[simp, grind =]
theorem stochasticMatrixEquivMarkovKernel_symm_apply {S : Type*} [Fintype S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    (κ : {κ : Kernel S S // IsMarkovKernel κ}) :
    ((stochasticMatrixEquivMarkovKernel S).symm κ).val = kernelToStochasticMatrix κ.val := by rfl

/-- Canonical bijection between real row-stochastic matrices on a finite space `S` and transition
PMF families `S → PMF S`. -/
noncomputable def stochasticMatrixEquivPMF (S : Type*) [Fintype S] :
    {P : Matrix S S ℝ // ProbabilityTheory.IsStochasticMatrix P} ≃ (S → PMF S) where
  toFun P x := ((isStochasticMatrix_iff_forall_isProbDist P.val).mp P.property x).toPMF
  invFun p :=
    ⟨fun x y ↦ (p x).toProbDist y,
      (isStochasticMatrix_iff_forall_isProbDist _).mpr fun x ↦ (p x).isProbDist_toProbDist⟩
  left_inv P := by
    ext x y
    exact IsProbDist.toReal_toPMF_apply
      ((isStochasticMatrix_iff_forall_isProbDist P.val).mp P.property x) y
  right_inv p := by
    funext x
    exact (p x).toPMF_toProbDist

/-- Entrywise evaluation of `stochasticMatrixEquivPMF`. -/
@[simp, grind =]
theorem stochasticMatrixEquivPMF_apply {S : Type*} [Fintype S]
    (P : {P : Matrix S S ℝ // ProbabilityTheory.IsStochasticMatrix P}) (x y : S) :
    stochasticMatrixEquivPMF S P x y = ENNReal.ofReal (P.val x y) :=
  IsProbDist.toPMF_apply ((isStochasticMatrix_iff_forall_isProbDist P.val).mp P.property x) y

/-- Inverse evaluation of `stochasticMatrixEquivPMF`. -/
@[simp, grind =]
theorem stochasticMatrixEquivPMF_symm_apply {S : Type*} [Fintype S] (p : S → PMF S) (x y : S) :
    ((stochasticMatrixEquivPMF S).symm p).val x y = (p x y).toReal := by rfl

/-- Canonical bijection between transition PMF families `S → PMF S` and Markov kernels `Kernel S S`
on a finite measurable singleton space `S`. -/
noncomputable def pmfEquivMarkovKernel (S : Type*) [Fintype S]
    [MeasurableSpace S] [MeasurableSingletonClass S] :
    (S → PMF S) ≃ {κ : Kernel S S // IsMarkovKernel κ} where
  toFun p := ⟨Kernel.ofPMF p, inferInstance⟩
  invFun κ :=
    let _ := κ.property
    κ.val.toPMF
  left_inv p := Kernel.toPMF_ofPMF p
  right_inv κ :=
    let _ := κ.property
    Subtype.ext (Kernel.ofPMF_toPMF κ.val)

/-- Forward evaluation of `pmfEquivMarkovKernel`. -/
@[simp, grind =]
theorem pmfEquivMarkovKernel_apply {S : Type*} [Fintype S]
    [MeasurableSpace S] [MeasurableSingletonClass S] (p : S → PMF S) :
    (pmfEquivMarkovKernel S p).val = Kernel.ofPMF p := by rfl

/-- Inverse evaluation of `pmfEquivMarkovKernel`. -/
@[simp, grind =]
theorem pmfEquivMarkovKernel_symm_apply {S : Type*} [Fintype S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    (κ : {κ : Kernel S S // IsMarkovKernel κ}) (x y : S) :
    (pmfEquivMarkovKernel S).symm κ x y = κ.val x {y} := by
  let _ := κ.property
  exact Kernel.toPMF_apply κ.val x y

/-- Triangle commutativity: converting a stochastic matrix to a PMF family and then to a Markov
kernel equals `stochasticMatrixEquivMarkovKernel`. -/
theorem pmfEquivMarkovKernel_comp_stochasticMatrixEquivPMF {S : Type*} [Fintype S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    (P : {P : Matrix S S ℝ // ProbabilityTheory.IsStochasticMatrix P}) :
    pmfEquivMarkovKernel S (stochasticMatrixEquivPMF S P) =
      stochasticMatrixEquivMarkovKernel S P := by
  refine Subtype.ext ?_
  have h1 : Kernel.ofPMF (stochasticMatrixEquivPMF S P) =
      stochasticMatrixToKernel (kernelToStochasticMatrix
        (Kernel.ofPMF (stochasticMatrixEquivPMF S P))) :=
    (stochasticMatrixToKernel_kernelToStochasticMatrix _).symm
  rw [pmfEquivMarkovKernel_apply, stochasticMatrixEquivMarkovKernel_apply, h1]
  congr 1
  ext x y
  rw [kernelToStochasticMatrix_apply, Kernel.ofPMF_apply_singleton,
    stochasticMatrixEquivPMF_apply, ENNReal.toReal_ofReal (P.property.nonneg x y)]

end CanonicalEquivs

/-! ### 3. Semigroup and Chapman–Kolmogorov homomorphisms -/

section SemigroupHom

variable {S : Type*} [MeasurableSpace S]

/-- The `n`-th kernel power `κ ^ n` equals `n`-fold iterated kernel composition starting from
`Kernel.id`. -/
theorem kernel_pow_eq_iterComp (κ : Kernel S S) (n : ℕ) :
    κ ^ n = (fun η ↦ η ∘ₖ κ)^[n] Kernel.id := by
  induction n with
  | zero => simp [Kernel.one_def]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih, pow_succ]
    rfl

/-- `kernelToStochasticMatrix` sends `Kernel.id` to the identity matrix `1`. -/
@[simp, grind =]
theorem kernelToStochasticMatrix_id [DecidableEq S] [MeasurableSingletonClass S] :
    kernelToStochasticMatrix (Kernel.id : Kernel S S) = (1 : Matrix S S ℝ) := by
  ext x y
  rw [kernelToStochasticMatrix_apply, Kernel.id_apply,
    Measure.dirac_apply' x (measurableSet_singleton y), Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · simp [h]

/-- The identity matrix maps to the identity kernel `Kernel.id`. -/
@[simp, grind =]
theorem stochasticMatrixToKernel_one [Countable S] [DecidableEq S] [MeasurableSingletonClass S] :
    stochasticMatrixToKernel (1 : Matrix S S ℝ) = Kernel.id := by
  rw [← kernelToStochasticMatrix_id, stochasticMatrixToKernel_kernelToStochasticMatrix]

section FiniteSemigroupHom

variable [Fintype S] [MeasurableSingletonClass S]

/-- Matrix multiplication of nonnegative matrices translates to reverse-order kernel composition
`stochasticMatrixToKernel Q ∘ₖ stochasticMatrixToKernel P`. -/
theorem stochasticMatrixToKernel_mul {P Q : Matrix S S ℝ}
    (hP : ∀ x y, 0 ≤ P x y) (hQ : ∀ x y, 0 ≤ Q x y) :
    stochasticMatrixToKernel (P * Q) =
      stochasticMatrixToKernel Q ∘ₖ stochasticMatrixToKernel P := by
  have hfinP : IsFiniteKernel (stochasticMatrixToKernel P) :=
    isFiniteKernel_stochasticMatrixToKernel P
  have hfinQ : IsFiniteKernel (stochasticMatrixToKernel Q) :=
    isFiniteKernel_stochasticMatrixToKernel Q
  rw [← stochasticMatrixToKernel_kernelToStochasticMatrix
    (stochasticMatrixToKernel Q ∘ₖ stochasticMatrixToKernel P)]
  congr 1
  ext x z
  rw [kernelToStochasticMatrix_apply, Kernel.comp_apply' _ _ _ (measurableSet_singleton z),
    stochasticMatrixToKernel_def,
    ProbabilityTheory.Kernel.lintegral_transitionKernelOfMatrix (fun u v ↦ P u v),
    tsum_fintype, Matrix.mul_apply]
  have hterm : ∑ y : S, ENNReal.ofReal (P x y) * stochasticMatrixToKernel Q y {z} =
      ENNReal.ofReal (∑ y : S, P x y * Q y z) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ mul_nonneg (hP x y) (hQ y z))]
    exact Finset.sum_congr rfl fun y _ ↦ by
      rw [stochasticMatrixToKernel_apply_singleton, ENNReal.ofReal_mul (hP x y)]
  rw [hterm, ENNReal.toReal_ofReal (Finset.sum_nonneg fun y _ ↦ mul_nonneg (hP x y) (hQ y z))]

/-- Kernel composition of finite kernels translates to reverse-order matrix multiplication. -/
theorem kernelToStochasticMatrix_comp (κ η : Kernel S S) [IsFiniteKernel κ] [IsFiniteKernel η] :
    kernelToStochasticMatrix (η ∘ₖ κ) =
      kernelToStochasticMatrix κ * kernelToStochasticMatrix η := by
  have h := stochasticMatrixToKernel_mul (kernelToStochasticMatrix_nonneg κ)
    (kernelToStochasticMatrix_nonneg η)
  rw [stochasticMatrixToKernel_kernelToStochasticMatrix,
    stochasticMatrixToKernel_kernelToStochasticMatrix] at h
  have hmul_nn : ∀ x y, 0 ≤ (kernelToStochasticMatrix κ * kernelToStochasticMatrix η) x y :=
    fun x y ↦ Finset.sum_nonneg fun z _ ↦
      mul_nonneg (kernelToStochasticMatrix_nonneg κ x z) (kernelToStochasticMatrix_nonneg η z y)
  rw [← h, kernelToStochasticMatrix_stochasticMatrixToKernel hmul_nn]

/-- **Chapman–Kolmogorov power homomorphism**: for an entrywise nonnegative matrix
`P : Matrix S S ℝ`, the `n`-th matrix power maps to the `n`-step kernel power
`(stochasticMatrixToKernel P) ^ n`. -/
theorem matrixPow_toKernel_eq_iterComp [DecidableEq S] {P : Matrix S S ℝ}
    (hP : ∀ x y, 0 ≤ P x y) (n : ℕ) :
    stochasticMatrixToKernel (P ^ n) = (stochasticMatrixToKernel P) ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, Kernel.one_def, stochasticMatrixToKernel_one]
  | succ n ih =>
    have hPn : ∀ x y, 0 ≤ (P ^ n) x y := by
      clear ih
      induction n with
      | zero =>
        intro x y; rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
      | succ m ihm =>
        intro x y; rw [pow_succ, Matrix.mul_apply]
        exact Finset.sum_nonneg fun z _ ↦ mul_nonneg (ihm x z) (hP z y)
    rw [pow_succ, stochasticMatrixToKernel_mul hPn hP, ih, pow_succ']
    rfl

/-- Reconciliation between `GreenKernel`'s `ProbabilityTheory.Kernel.matrixPow` and standard
matrix power `(P ^ n)` for nonnegative finite matrices. -/
theorem kernelMatrixPow_eq_matrix_pow [DecidableEq S] {P : Matrix S S ℝ}
    (hP : ∀ x y, 0 ≤ P x y) (n : ℕ) (x y : S) :
    ProbabilityTheory.Kernel.matrixPow (fun u v ↦ P u v) n x y = (P ^ n) x y := by
  have hPn : ∀ u v, 0 ≤ (P ^ n) u v := by
    induction n with
    | zero => intro u v; rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
    | succ m ihm =>
      intro u v; rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun z _ ↦ mul_nonneg (ihm u z) (hP z v)
  rw [ProbabilityTheory.Kernel.matrixPow_def, ← stochasticMatrixToKernel_def,
    ← matrixPow_toKernel_eq_iterComp hP n, stochasticMatrixToKernel_apply_singleton,
    ENNReal.toReal_ofReal (hPn x y)]

/-- Extracting the real matrix of an `n`-th kernel power yields the `n`-th matrix power. -/
theorem kernelToStochasticMatrix_pow [DecidableEq S] (κ : Kernel S S) [IsFiniteKernel κ] (n : ℕ) :
    kernelToStochasticMatrix (κ ^ n) = (kernelToStochasticMatrix κ) ^ n := by
  have hPn : ∀ x y, 0 ≤ ((kernelToStochasticMatrix κ) ^ n) x y := by
    induction n with
    | zero => intro x y; rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
    | succ m ihm =>
      intro x y; rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun z _ ↦
        mul_nonneg (ihm x z) (kernelToStochasticMatrix_nonneg κ z y)
  have h := matrixPow_toKernel_eq_iterComp (kernelToStochasticMatrix_nonneg κ) n
  rw [stochasticMatrixToKernel_kernelToStochasticMatrix] at h
  rw [← h, kernelToStochasticMatrix_stochasticMatrixToKernel hPn]

end FiniteSemigroupHom

end SemigroupHom

/-! ### 4. Vector-matrix action and measure-bind intertwining -/

section VectorMeasureAction

variable {S : Type*} [MeasurableSpace S]

/-- Discrete measure on `S` associated to a real weight vector `π : S → ℝ` via
`∑' x, ENNReal.ofReal (π x) • Measure.dirac x`. -/
noncomputable def probVecToMeasure (π : S → ℝ) : Measure S :=
  Measure.sum fun x ↦ ENNReal.ofReal (π x) • Measure.dirac x

/-- Definitional unfolding of `probVecToMeasure`. -/
theorem probVecToMeasure_def (π : S → ℝ) :
    probVecToMeasure π = Measure.sum fun x ↦ ENNReal.ofReal (π x) • Measure.dirac x := by rfl

/-- Singleton evaluation of `probVecToMeasure`. -/
@[simp, grind =]
theorem probVecToMeasure_apply_singleton [MeasurableSingletonClass S] (π : S → ℝ) (x : S) :
    probVecToMeasure π {x} = ENNReal.ofReal (π x) := by
  classical
  rw [probVecToMeasure_def, Measure.sum_apply _ (measurableSet_singleton x)]
  calc
    ∑' y : S, (ENNReal.ofReal (π y) • Measure.dirac y) {x}
      = ∑' y : S, if y = x then ENNReal.ofReal (π x) else 0 := by
        refine tsum_congr fun y ↦ ?_
        by_cases hy : y = x
        · subst hy; simp
        · simp [Measure.dirac_apply' _ (measurableSet_singleton x), hy]
    _ = ENNReal.ofReal (π x) := tsum_ite_eq x _

/-- Total mass of `probVecToMeasure π` on a finite state space. -/
theorem probVecToMeasure_apply_univ [Fintype S] (π : S → ℝ) :
    probVecToMeasure π Set.univ = ∑ x : S, ENNReal.ofReal (π x) := by
  rw [probVecToMeasure_def, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp

/-- Each row of `stochasticMatrixToKernel P` coincides with `probVecToMeasure (P x)`. -/
theorem stochasticMatrixToKernel_apply_eq_probVecToMeasure [Countable S]
    [MeasurableSingletonClass S] (P : Matrix S S ℝ) (x : S) :
    stochasticMatrixToKernel P x = probVecToMeasure (P x) := by
  rw [stochasticMatrixToKernel_apply, probVecToMeasure_def]

/-- On a finite state space, `probVecToMeasure π` is always a finite measure. -/
theorem isFiniteMeasure_probVecToMeasure [Finite S] (π : S → ℝ) :
    IsFiniteMeasure (probVecToMeasure π) := by
  let _ : Fintype S := Fintype.ofFinite S
  refine ⟨?_⟩
  rw [probVecToMeasure_apply_univ]
  exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top

/-- Every finite probability distribution `IsProbDist π` induces a probability measure. -/
theorem isProbabilityMeasure_probVecToMeasure [Fintype S] {π : S → ℝ} (hπ : IsProbDist π) :
    IsProbabilityMeasure (probVecToMeasure π) := by
  refine ⟨?_⟩
  rw [probVecToMeasure_apply_univ, hπ.sum_ofReal]

/-- For a probability distribution `hπ : IsProbDist π`, `probVecToMeasure π` coincides with
`hπ.toPMF.toMeasure`. -/
theorem probVecToMeasure_eq_toPMF_toMeasure [Fintype S]
    {π : S → ℝ} (hπ : IsProbDist π) :
    probVecToMeasure π = hπ.toPMF.toMeasure := by
  classical
  ext s hs
  have h1 : probVecToMeasure π s = ∑ x : S, if x ∈ s then ENNReal.ofReal (π x) else 0 := by
    rw [probVecToMeasure_def, Measure.sum_apply _ hs, tsum_fintype]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [_root_.smul_apply, smul_eq_mul, Measure.dirac_apply' x hs, Set.indicator_apply]
    split_ifs <;> simp
  have h2 : hπ.toPMF.toMeasure s = ∑ x : S, if x ∈ s then ENNReal.ofReal (π x) else 0 := by
    rw [PMF.toMeasure_apply _ hs, tsum_fintype]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Set.indicator_apply, IsProbDist.toPMF_apply]
  exact h1.trans h2.symm

/-- Real-valued weight vector extracted from a measure `μ : Measure S` via singleton masses
`fun x ↦ (μ {x}).toReal`. -/
noncomputable def measureToVec (μ : Measure S) : S → ℝ :=
  fun x ↦ (μ {x}).toReal

/-- Definitional unfolding of `measureToVec`. -/
theorem measureToVec_def (μ : Measure S) :
    measureToVec μ = fun x ↦ (μ {x}).toReal := by rfl

/-- Pointwise evaluation of `measureToVec`. -/
@[simp, grind =]
theorem measureToVec_apply (μ : Measure S) (x : S) :
    measureToVec μ x = (μ {x}).toReal := by rfl

/-- Every coordinate of `measureToVec μ` is nonnegative. -/
theorem measureToVec_nonneg (μ : Measure S) (x : S) : 0 ≤ measureToVec μ x :=
  ENNReal.toReal_nonneg

/-- Coercing `measureToVec μ x` into `ℝ≥0∞` recovers `μ {x}` for a finite measure `μ`. -/
theorem ofReal_measureToVec (μ : Measure S) [IsFiniteMeasure μ] (x : S) :
    ENNReal.ofReal (measureToVec μ x) = μ {x} :=
  ENNReal.ofReal_toReal (measure_ne_top μ {x})

/-- Every probability measure on a finite measurable singleton space yields an `IsProbDist`. -/
theorem isProbDist_measureToVec [Fintype S] [MeasurableSingletonClass S]
    (μ : Measure S) [IsProbabilityMeasure μ] : IsProbDist (measureToVec μ) := by
  refine ⟨measureToVec_nonneg μ, ?_⟩
  have hsum : ∑ x : S, μ {x} = 1 := by
    have h := lintegral_countable' (μ := μ) (fun _ ↦ (1 : ℝ≥0∞))
    rw [lintegral_one, measure_univ, tsum_fintype] at h
    simp only [one_mul] at h
    exact h.symm
  have htr := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_sum (fun x _ ↦ measure_ne_top μ {x}), ENNReal.toReal_one] at htr
  exact htr

/-- Left inverse on nonnegative vectors: `measureToVec (probVecToMeasure π) = π`. -/
theorem measureToVec_probVecToMeasure [MeasurableSingletonClass S] {π : S → ℝ}
    (hπ : ∀ x, 0 ≤ π x) : measureToVec (probVecToMeasure π) = π := by
  ext x
  rw [measureToVec_apply, probVecToMeasure_apply_singleton, ENNReal.toReal_ofReal (hπ x)]

/-- Right inverse on finite measures on a countable measurable singleton space. -/
theorem probVecToMeasure_measureToVec [Countable S] [MeasurableSingletonClass S]
    (μ : Measure S) [IsFiniteMeasure μ] : probVecToMeasure (measureToVec μ) = μ := by
  classical
  ext s hs
  have h1 : probVecToMeasure (measureToVec μ) s = ∑' x : S, if x ∈ s then μ {x} else 0 := by
    rw [probVecToMeasure_def, Measure.sum_apply _ hs]
    refine tsum_congr fun x ↦ ?_
    rw [_root_.smul_apply, smul_eq_mul, ofReal_measureToVec, Measure.dirac_apply' x hs,
      Set.indicator_apply]
    split_ifs <;> simp
  have h2 : μ s = ∑' x : S, if x ∈ s then μ {x} else 0 := by
    have h := lintegral_countable' (μ := μ) (s.indicator (fun _ ↦ (1 : ℝ≥0∞)))
    rw [lintegral_indicator hs, setLIntegral_one] at h
    refine h.trans (tsum_congr fun x ↦ ?_)
    rw [Set.indicator_apply]
    split_ifs <;> simp
  exact h1.trans h2.symm

/-- **Vector-matrix to measure-bind homomorphism**: for nonnegative `π : S → ℝ` and nonnegative
`P : Matrix S S ℝ`, right multiplication `π ᵥ* P` corresponds exactly to kernel pushforward
`(probVecToMeasure π).bind (stochasticMatrixToKernel P)`. -/
theorem probVecToMeasure_vecMul [Fintype S] [MeasurableSingletonClass S]
    {π : S → ℝ} {P : Matrix S S ℝ} (hπ : ∀ x, 0 ≤ π x) (hP : ∀ x y, 0 ≤ P x y) :
    probVecToMeasure (π ᵥ* P) = (probVecToMeasure π).bind (stochasticMatrixToKernel P) := by
  have hfinπ : IsFiniteMeasure (probVecToMeasure π) := isFiniteMeasure_probVecToMeasure π
  have hfinP : IsFiniteKernel (stochasticMatrixToKernel P) :=
    isFiniteKernel_stochasticMatrixToKernel P
  rw [← probVecToMeasure_measureToVec ((probVecToMeasure π).bind (stochasticMatrixToKernel P))]
  congr 1
  ext y
  rw [measureToVec_apply,
    Measure.bind_apply (measurableSet_singleton y) (stochasticMatrixToKernel P).aemeasurable,
    lintegral_countable', tsum_fintype, Matrix.vecMul]
  have hterm : ∑ x : S, stochasticMatrixToKernel P x {y} * probVecToMeasure π {x} =
      ENNReal.ofReal (∑ x : S, π x * P x y) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ mul_nonneg (hπ x) (hP x y))]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [stochasticMatrixToKernel_apply_singleton, probVecToMeasure_apply_singleton,
      mul_comm, ENNReal.ofReal_mul (hπ x)]
  rw [hterm, ENNReal.toReal_ofReal (Finset.sum_nonneg fun x _ ↦ mul_nonneg (hπ x) (hP x y))]
  rfl

/-- Multi-step vector-matrix action `π ᵥ* P ^ n` corresponds to binding against the `n`-th kernel
power `(stochasticMatrixToKernel P) ^ n`. -/
theorem probVecToMeasure_vecMul_pow [Fintype S] [DecidableEq S] [MeasurableSingletonClass S]
    {π : S → ℝ} {P : Matrix S S ℝ} (hπ : ∀ x, 0 ≤ π x) (hP : ∀ x y, 0 ≤ P x y) (n : ℕ) :
    probVecToMeasure (π ᵥ* P ^ n) =
      (probVecToMeasure π).bind ((stochasticMatrixToKernel P) ^ n) := by
  have hPn : ∀ x y, 0 ≤ (P ^ n) x y := by
    induction n with
    | zero => intro x y; rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
    | succ m ihm =>
      intro x y; rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun z _ ↦ mul_nonneg (ihm x z) (hP z y)
  rw [← matrixPow_toKernel_eq_iterComp hP n, probVecToMeasure_vecMul hπ hPn]

/-- Extracting singleton masses after `μ.bind κ` yields
`measureToVec μ ᵥ* kernelToStochasticMatrix κ`. -/
theorem measureToVec_bind [Fintype S] [MeasurableSingletonClass S]
    (μ : Measure S) [IsFiniteMeasure μ] (κ : Kernel S S) [IsFiniteKernel κ] :
    measureToVec (μ.bind κ) = measureToVec μ ᵥ* kernelToStochasticMatrix κ := by
  have h := probVecToMeasure_vecMul (measureToVec_nonneg μ) (kernelToStochasticMatrix_nonneg κ)
  rw [probVecToMeasure_measureToVec, stochasticMatrixToKernel_kernelToStochasticMatrix] at h
  have hnn : ∀ y, 0 ≤ (measureToVec μ ᵥ* kernelToStochasticMatrix κ) y := fun y ↦
    Finset.sum_nonneg fun x _ ↦
      mul_nonneg (measureToVec_nonneg μ x) (kernelToStochasticMatrix_nonneg κ x y)
  rw [← h, measureToVec_probVecToMeasure hnn]

/-- PMF bind pushforward agrees with both vector-matrix multiplication `π ᵥ* P` and measure bind. -/
theorem pmf_bind_toMeasure_eq_probVecToMeasure_vecMul [Fintype S] [MeasurableSingletonClass S]
    {π : S → ℝ} (hπ : IsProbDist π)
    (P : {P : Matrix S S ℝ // ProbabilityTheory.IsStochasticMatrix P}) :
    (hπ.toPMF.bind (stochasticMatrixEquivPMF S P)).toMeasure = probVecToMeasure (π ᵥ* P.val) := by
  have hker : Kernel.ofPMF (stochasticMatrixEquivPMF S P) = stochasticMatrixToKernel P.val := by
    have h := congrArg Subtype.val (pmfEquivMarkovKernel_comp_stochasticMatrixEquivPMF P)
    simpa only [pmfEquivMarkovKernel_apply, stochasticMatrixEquivMarkovKernel_apply] using h
  rw [PMF.toMeasure_bind, hker, ← probVecToMeasure_eq_toPMF_toMeasure hπ,
    probVecToMeasure_vecMul hπ.nonneg P.property.nonneg]

end VectorMeasureAction

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Asymmetric 2-state row-stochastic matrix with rows `(3/4, 1/4)` and `(1/2, 1/2)`. -/
noncomputable def biasedTwoStateMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 3 / 4 else 1 / 4) else 1 / 2

/-- Definitional unfolding of `biasedTwoStateMatrix`. -/
theorem biasedTwoStateMatrix_def :
    biasedTwoStateMatrix =
      Matrix.of fun i j : Fin 2 ↦ if i = 0 then (if j = 0 then 3 / 4 else 1 / 4) else 1 / 2 := by
  rfl

/-- Entrywise evaluation of `biasedTwoStateMatrix`. -/
@[simp, grind =]
theorem biasedTwoStateMatrix_apply (i j : Fin 2) :
    biasedTwoStateMatrix i j = if i = 0 then (if j = 0 then 3 / 4 else 1 / 4) else 1 / 2 := by
  rfl

/-- `biasedTwoStateMatrix` is row-stochastic in `ProbabilityTheory.IsStochasticMatrix`. -/
theorem isStochasticMatrix_biasedTwoStateMatrix :
    ProbabilityTheory.IsStochasticMatrix biasedTwoStateMatrix := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [biasedTwoStateMatrix_apply]
  · fin_cases i <;> norm_num [biasedTwoStateMatrix_apply, Fin.sum_univ_two]

/-- `biasedTwoStateMatrix` is also row-stochastic in `ProbabilityTheory.Kernel.IsStochasticMatrix`.
-/
theorem kernelIsStochastic_biasedTwoStateMatrix :
    ProbabilityTheory.Kernel.IsStochasticMatrix biasedTwoStateMatrix :=
  (isStochasticMatrix_iff_kernelIsStochastic biasedTwoStateMatrix).mp
    isStochasticMatrix_biasedTwoStateMatrix

/-- Non-vacuity witness on `Fin 2`: round-trip bijection, 2-step power homomorphism, and
vector-matrix bind action on `biasedTwoStateMatrix`. -/
theorem biasedTwoStateMatrix_interop_witness :
    kernelToStochasticMatrix (stochasticMatrixToKernel biasedTwoStateMatrix) =
      biasedTwoStateMatrix ∧
    stochasticMatrixToKernel (biasedTwoStateMatrix ^ 2) =
      (stochasticMatrixToKernel biasedTwoStateMatrix) ^ 2 ∧
    probVecToMeasure ((fun i : Fin 2 ↦ if i = 0 then (2 / 3 : ℝ) else 1 / 3) ᵥ*
      biasedTwoStateMatrix) =
      probVecToMeasure (fun i : Fin 2 ↦ if i = 0 then (2 / 3 : ℝ) else 1 / 3) := by
  refine ⟨kernelToStochasticMatrix_stochasticMatrixToKernel
      isStochasticMatrix_biasedTwoStateMatrix.nonneg,
    matrixPow_toKernel_eq_iterComp isStochasticMatrix_biasedTwoStateMatrix.nonneg 2, ?_⟩
  congr 1
  ext j
  fin_cases j <;> norm_num [Matrix.vecMul, dotProduct, Fin.sum_univ_two, biasedTwoStateMatrix_apply]

/-- Sharpness witness: the zero matrix on `Fin 2` fails both stochastic-matrix predicates. -/
theorem not_isStochasticMatrix_zero_fin_two :
    ¬ ProbabilityTheory.IsStochasticMatrix (0 : Matrix (Fin 2) (Fin 2) ℝ) ∧
    ¬ ProbabilityTheory.Kernel.IsStochasticMatrix (0 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have h0 : ¬ ProbabilityTheory.IsStochasticMatrix (0 : Matrix (Fin 2) (Fin 2) ℝ) := by
    intro h
    have hrow := h.row_sum 0
    simp at hrow
  exact ⟨h0, fun hk ↦ h0 ((isStochasticMatrix_iff_kernelIsStochastic _).mpr hk)⟩

end Witnesses

end ProbabilityTheory.MarkovKernelInterop
