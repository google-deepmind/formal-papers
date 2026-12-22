module

public import PaperLib.Analysis.Fourier.WienerAlgebra
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef

import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Topology.Instances.Matrix

/-!
# Matrix-Valued Wiener Algebras, Matrix $1/f$ Invertibility, and One-Sided Block Toeplitz Inversion

This module develops the matrix-valued Wiener algebra on `AddCircle T` (`T > 0`) for finite square
complex matrices `Matrix d d ℂ` equipped with the Euclidean $\ell^2$ operator norm
(`Matrix.Norms.L2Operator`), establishes the matrix Wiener $1/f$ invertibility theorem and uniform
spectral coercivity for continuous positive-definite symbols, proves the (under standard Lean
axioms)
matrix
Wiener--Baxter $\ell^1_+$ inversion theorem for one-sided block Toeplitz equations via
Toeplitz--Hankel factorization and Neumann series, and exhibits separating $2 \times 2$ witnesses on
`UnitAddCircle`.

## Main declarations

* `Matrix.HasAbsSummableFourier`, `Matrix.l2_opNorm_le_sum_entry_norm`,
  `Matrix.fourierCoeff_apply`, `Matrix.hasAbsSummableFourier_iff_summable_norm`,
  `Matrix.continuous_and_hasAbsSummableFourier_iff`,
  `Matrix.continuous_and_hasAbsSummableFourier_iff_tsum`: entrywise and operator-norm
  characterizations of the matrix-valued Wiener class.
* `Matrix.fourierSynthesis`, `Matrix.fourierCoeff_fourierSynthesis`,
  `Matrix.fourierSynthesis_fourierCoeff`, `Matrix.wienerSubalgebra`,
  `Matrix.wienerSubalgebraStarAlgEquiv`, `Matrix.fourierCoeff_mul`: continuous matrix Fourier
  synthesis, the unital $\star$-subalgebra isomorphism with
  `Matrix d d (AddCircle.wienerSubalgebra T)`, and the Fourier convolution identity for products.
* `Matrix.wienerSubalgebra_isUnit_iff`, `Matrix.wienerSubalgebra_isUnit_iff_det_ne_zero`,
  `Matrix.HasAbsSummableFourier.inv`, `Matrix.HasAbsSummableFourier.inv_of_det_ne_zero`: the matrix
  Wiener $1/f$ invertibility theorem.
* `Matrix.inner_toEuclideanCLM_eq_dotProduct`, `Matrix.HasAbsSummableFourier.inv_of_posDef`,
  `Matrix.exists_pos_coercive_of_continuous_posDef`: Wiener invertibility and uniform coercivity for
  continuous positive-definite Hermitian matrix symbols.
* `Matrix.summable_norm_of_toeplitz_eq_of_isUnit`,
  `Matrix.summable_norm_of_toeplitz_neg_eq_of_isUnit`,
  `Matrix.summable_norm_of_toeplitz_eq_of_posDef`,
  `Matrix.summable_norm_of_toeplitz_neg_eq_of_posDef`: proved under standard Lean axioms, matrix
  Wiener--Baxter $\ell^1_+$
  inversion theorems for one-sided block Toeplitz equations in both index conventions.
* `Matrix.unitTrigPosDefMatrix`, `Matrix.unitSingularTrigMatrix`, `Matrix.unitHalfStepMatrix`:
  explicit $2 \times 2$ separating witnesses on `UnitAddCircle`.

## References

* Akihiko Inoue, *Explicit formulas for the inverses of Toeplitz matrices, with applications*,
  arXiv:2105.01165 (2021) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open AddCircle Filter MeasureTheory Set Topology
open scoped ENNReal ComplexConjugate ComplexOrder InnerProductSpace Matrix.Norms.L2Operator

namespace Matrix

/-! ### Matrix-valued Wiener class and entrywise closure properties -/

section Basic

variable {d : Type*} {T : ℝ} [Fact (0 < T)]

/-- A matrix-valued map `w : AddCircle T → Matrix d d ℂ` has an absolutely summable matrix Fourier
series if every scalar entry `t ↦ w t i j` satisfies `AddCircle.HasAbsSummableFourier`. -/
def HasAbsSummableFourier (w : AddCircle T → Matrix d d ℂ) : Prop :=
  ∀ i j : d, AddCircle.HasAbsSummableFourier (fun t ↦ w t i j)

/-- Entrywise characterization of `Matrix.HasAbsSummableFourier`. -/
@[simp, grind =]
theorem hasAbsSummableFourier_iff (w : AddCircle T → Matrix d d ℂ) :
    Matrix.HasAbsSummableFourier w ↔
      ∀ i j : d, AddCircle.HasAbsSummableFourier (fun t ↦ w t i j) := Iff.rfl

private def entryMap {T : ℝ} (w : C(AddCircle T, Matrix d d ℂ)) (i j : d) :
    C(AddCircle T, ℂ) :=
  ⟨fun t ↦ w t i j, (continuous_apply j).comp ((continuous_apply i).comp w.continuous)⟩

/-- Constant matrix functions belong to the matrix Wiener class. -/
theorem hasAbsSummableFourier_const (A : Matrix d d ℂ) :
    Matrix.HasAbsSummableFourier (fun _ : AddCircle T ↦ A) := fun i j ↦
  (AddCircle.mem_wienerSubalgebra_iff (ContinuousMap.const _ (A i j))).1
    ((AddCircle.wienerSubalgebra T).algebraMap_mem (A i j))

/-- Closure of `Matrix.HasAbsSummableFourier` under addition of continuous matrix maps. -/
theorem HasAbsSummableFourier.add {w₁ w₂ : C(AddCircle T, Matrix d d ℂ)}
    (h₁ : Matrix.HasAbsSummableFourier (w₁ : AddCircle T → Matrix d d ℂ))
    (h₂ : Matrix.HasAbsSummableFourier (w₂ : AddCircle T → Matrix d d ℂ)) :
    Matrix.HasAbsSummableFourier (fun t ↦ w₁ t + w₂ t) := fun i j ↦
  (AddCircle.mem_wienerSubalgebra_iff (entryMap w₁ i j + entryMap w₂ i j)).1
    (add_mem ((AddCircle.mem_wienerSubalgebra_iff _).2 (h₁ i j))
      ((AddCircle.mem_wienerSubalgebra_iff _).2 (h₂ i j)))

/-- Closure of `Matrix.HasAbsSummableFourier` under subtraction of continuous matrix maps. -/
theorem HasAbsSummableFourier.sub {w₁ w₂ : C(AddCircle T, Matrix d d ℂ)}
    (h₁ : Matrix.HasAbsSummableFourier (w₁ : AddCircle T → Matrix d d ℂ))
    (h₂ : Matrix.HasAbsSummableFourier (w₂ : AddCircle T → Matrix d d ℂ)) :
    Matrix.HasAbsSummableFourier (fun t ↦ w₁ t - w₂ t) := fun i j ↦
  (AddCircle.mem_wienerSubalgebra_iff (entryMap w₁ i j - entryMap w₂ i j)).1
    (sub_mem ((AddCircle.mem_wienerSubalgebra_iff _).2 (h₁ i j))
      ((AddCircle.mem_wienerSubalgebra_iff _).2 (h₂ i j)))

/-- Closure of `Matrix.HasAbsSummableFourier` under negation. -/
theorem HasAbsSummableFourier.neg {w : AddCircle T → Matrix d d ℂ}
    (hw : Matrix.HasAbsSummableFourier w) :
    Matrix.HasAbsSummableFourier (fun t ↦ -w t) := fun i j ↦ by
  rw [AddCircle.hasAbsSummableFourier_iff]
  have hneg (k : ℤ) : ‖AddCircle.fourierCoeff (fun t ↦ -(w t i j)) k‖ =
      ‖AddCircle.fourierCoeff (fun t ↦ w t i j) k‖ := by
    have h : (fun t ↦ -(w t i j)) = (-1 : ℂ) • (fun t ↦ w t i j) := by ext t; simp
    rw [h, AddCircle.fourierCoeff_const_smul, norm_smul, norm_neg, norm_one, one_mul]
  simpa only [Matrix.neg_apply, hneg] using (AddCircle.hasAbsSummableFourier_iff _).1 (hw i j)

/-- Closure of `Matrix.HasAbsSummableFourier` under pointwise conjugate transpose for continuous
matrix maps. -/
theorem HasAbsSummableFourier.conjTranspose {w : C(AddCircle T, Matrix d d ℂ)}
    (hw : Matrix.HasAbsSummableFourier (w : AddCircle T → Matrix d d ℂ)) :
    Matrix.HasAbsSummableFourier (fun t ↦ (w t)ᴴ) := fun i j ↦
  (AddCircle.mem_wienerSubalgebra_iff (star (entryMap w j i))).1
    (star_mem ((AddCircle.mem_wienerSubalgebra_iff _).2 (hw j i)))

/-- Closure of `Matrix.HasAbsSummableFourier` under complex scalar multiplication. -/
theorem HasAbsSummableFourier.smul (c : ℂ) {w : AddCircle T → Matrix d d ℂ}
    (hw : Matrix.HasAbsSummableFourier w) :
    Matrix.HasAbsSummableFourier (fun t ↦ c • w t) := fun i j ↦ by
  rw [AddCircle.hasAbsSummableFourier_iff]
  have hsmul (k : ℤ) : ‖AddCircle.fourierCoeff (fun t ↦ c * w t i j) k‖ =
      ‖c‖ * ‖AddCircle.fourierCoeff (fun t ↦ w t i j) k‖ := by
    rw [AddCircle.fourierCoeff_const_mul, norm_mul]
  simpa only [Matrix.smul_apply, smul_eq_mul, hsmul] using
    ((AddCircle.hasAbsSummableFourier_iff _).1 (hw i j)).mul_left ‖c‖

/-- Reflection `t ↦ w (-t)` preserves `Matrix.HasAbsSummableFourier`. -/
theorem HasAbsSummableFourier.comp_neg {w : AddCircle T → Matrix d d ℂ}
    (hw : Matrix.HasAbsSummableFourier w) :
    Matrix.HasAbsSummableFourier (fun t ↦ w (-t)) := fun i j ↦ by
  rw [AddCircle.hasAbsSummableFourier_iff]
  have hfn : (fun n : ℤ ↦ ‖AddCircle.fourierCoeff (fun t ↦ w (-t) i j) n‖) =
      (fun n : ℤ ↦ ‖AddCircle.fourierCoeff (fun t ↦ w t i j) n‖) ∘ Neg.neg := by
    ext n; exact congrArg norm (TauCeti.fourierCoeff_comp_neg (fun t ↦ w t i j) n)
  rw [hfn]
  exact ((AddCircle.hasAbsSummableFourier_iff _).1 (hw i j)).comp_injective neg_injective

/-- Closure of `Matrix.HasAbsSummableFourier` under matrix multiplication of continuous maps. -/
theorem HasAbsSummableFourier.mul [Fintype d] {w₁ w₂ : C(AddCircle T, Matrix d d ℂ)}
    (h₁ : Matrix.HasAbsSummableFourier (w₁ : AddCircle T → Matrix d d ℂ))
    (h₂ : Matrix.HasAbsSummableFourier (w₂ : AddCircle T → Matrix d d ℂ)) :
    Matrix.HasAbsSummableFourier (fun t ↦ w₁ t * w₂ t) := fun i j ↦ by
  have heq : (fun t ↦ (w₁ t * w₂ t) i j) =
      ((∑ l : d, entryMap w₁ i l * entryMap w₂ l j : C(AddCircle T, ℂ)) : AddCircle T → ℂ) := by
    ext t; simp [Matrix.mul_apply, entryMap]
  rw [heq]
  exact (AddCircle.mem_wienerSubalgebra_iff _).1 <| sum_mem fun l _ ↦
    mul_mem ((AddCircle.mem_wienerSubalgebra_iff _).2 (h₁ i l))
      ((AddCircle.mem_wienerSubalgebra_iff _).2 (h₂ l j))

end Basic

/-! ### Operator-norm characterization, Fourier synthesis, and $\star$-subalgebra isomorphism -/

section FiniteMatrix

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- The $\ell^2$ operator norm of `A : Matrix d d ℂ` is bounded by the sum of its entry norms. -/
theorem l2_opNorm_le_sum_entry_norm (A : Matrix d d ℂ) :
    ‖A‖ ≤ ∑ i : d, ∑ j : d, ‖A i j‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  set y : EuclideanSpace ℂ d := Matrix.toEuclideanCLM (𝕜 := ℂ) A x
  have hy_le : ‖y‖ ≤ ∑ i : d, ‖y.ofLp i‖ := by
    have hsq : ‖y‖ ^ 2 ≤ (∑ i : d, ‖y.ofLp i‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ ↦ norm_nonneg _)
    nlinarith [norm_nonneg y, Finset.sum_nonneg (s := Finset.univ)
      (fun i (_ : i ∈ Finset.univ) ↦ norm_nonneg (y.ofLp i))]
  have hcoord (i : d) : ‖y.ofLp i‖ ≤ (∑ j : d, ‖A i j‖) * ‖x‖ := by
    have hmul : y.ofLp i = ∑ j : d, A i j * x.ofLp j := by
      simp [y, Matrix.mulVec, dotProduct]
    rw [hmul, Finset.sum_mul]
    exact (norm_sum_le _ _).trans <| Finset.sum_le_sum fun j _ ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x j) (norm_nonneg _)
  calc
    ‖y‖ ≤ ∑ i : d, ‖y.ofLp i‖ := hy_le
    _ ≤ ∑ i : d, (∑ j : d, ‖A i j‖) * ‖x‖ := Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = (∑ i : d, ∑ j : d, ‖A i j‖) * ‖x‖ := by rw [← Finset.sum_mul]

private def entryCLM (i j : d) : Matrix d d ℂ →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun A := A i j
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    1 fun A ↦ by
      change ‖A i j‖ ≤ 1 * ‖A‖
      rw [one_mul]
      exact Matrix.norm_apply_le_l2_opNorm A i j

@[simp]
private theorem entryCLM_apply (i j : d) (A : Matrix d d ℂ) : entryCLM i j A = A i j := rfl

section FourierChar

variable {T : ℝ} [Fact (0 < T)]

/-- For a Bochner-integrable matrix-valued function `w`, Fourier coefficients are computed
entrywise: `(fourierCoeff w k) i j = fourierCoeff (fun t ↦ w t i j) k`. -/
theorem fourierCoeff_apply {w : AddCircle T → Matrix d d ℂ}
    (hw : Integrable w haarAddCircle) (k : ℤ) (i j : d) :
    AddCircle.fourierCoeff w k i j = AddCircle.fourierCoeff (fun t ↦ w t i j) k :=
  ((entryCLM i j).fourierCoeff_comp hw k).symm

/-- For an integrable matrix-valued map `w`, entrywise absolute Fourier summability is equivalent
to operator-norm summability `Summable (fun k : ℤ ↦ ‖AddCircle.fourierCoeff w k‖)`. -/
theorem hasAbsSummableFourier_iff_summable_norm {w : AddCircle T → Matrix d d ℂ}
    (hw : Integrable w haarAddCircle) :
    Matrix.HasAbsSummableFourier w ↔ Summable fun k : ℤ ↦ ‖AddCircle.fourierCoeff w k‖ := by
  constructor
  · intro h
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun k ↦ l2_opNorm_le_sum_entry_norm (AddCircle.fourierCoeff w k)) ?_
    refine summable_sum fun i _ ↦ summable_sum fun j _ ↦ ?_
    simpa only [fourierCoeff_apply hw] using (AddCircle.hasAbsSummableFourier_iff _).1 (h i j)
  · intro h i j
    rw [AddCircle.hasAbsSummableFourier_iff]
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) h
    rw [← fourierCoeff_apply hw k i j]
    exact Matrix.norm_apply_le_l2_opNorm (AddCircle.fourierCoeff w k) i j

/-- Continuous matrix-valued maps with `Matrix.HasAbsSummableFourier` have operator-norm summable
Fourier coefficients. -/
theorem HasAbsSummableFourier.summable_norm {w : AddCircle T → Matrix d d ℂ}
    (hw : Matrix.HasAbsSummableFourier w) (hc : Continuous w) :
    Summable fun k : ℤ ↦ ‖AddCircle.fourierCoeff w k‖ :=
  (hasAbsSummableFourier_iff_summable_norm
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _))).1 hw

/-- Pointwise unconditional Fourier expansion of a continuous map in the matrix Wiener class. -/
theorem HasAbsSummableFourier.hasSum_fourier {w : AddCircle T → Matrix d d ℂ}
    (hw : Matrix.HasAbsSummableFourier w) (hc : Continuous w) (t : AddCircle T) :
    HasSum (fun k : ℤ ↦ AddCircle.fourier k t • AddCircle.fourierCoeff w k) (w t) := by
  have hint : Integrable w haarAddCircle := hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hsum : Summable fun k : ℤ ↦ AddCircle.fourier k t • AddCircle.fourierCoeff w k :=
    Summable.of_norm <| by
      simpa only [norm_smul, AddCircle.fourier_apply, Circle.norm_coe, one_mul] using
        hw.summable_norm hc
  have heq : (∑' k : ℤ, AddCircle.fourier k t • AddCircle.fourierCoeff w k) = w t := by
    ext i j
    have hcoord := hsum.hasSum.mapL (entryCLM i j)
    have hterm (k : ℤ) : entryCLM i j (AddCircle.fourier k t • AddCircle.fourierCoeff w k) =
        AddCircle.fourierCoeff (fun s ↦ w s i j) k * AddCircle.fourier k t := by
      simp [entryCLM_apply, fourierCoeff_apply hint, mul_comm]
    simp only [hterm] at hcoord
    let f : C(AddCircle T, ℂ) := ⟨fun s ↦ w s i j, (entryCLM i j).continuous.comp hc⟩
    have hf : f ∈ AddCircle.wienerSubalgebra T := (AddCircle.mem_wienerSubalgebra_iff f).2 (hw i j)
    have hsynth := congrArg (fun g : C(AddCircle T, ℂ) ↦ g t)
      (congrArg Subtype.val ((AddCircle.fourierSynthesisStarAlgEquiv T).apply_symm_apply ⟨f, hf⟩))
    rw [AddCircle.coe_fourierSynthesisStarAlgEquiv_apply,
      AddCircle.fourierSynthesis_apply] at hsynth
    simp only [AddCircle.ofConv_fourierSynthesisStarAlgEquiv_symm_apply] at hsynth
    exact hcoord.tsum_eq.symm.trans hsynth
  exact heq ▸ hsum.hasSum

/-- Pointwise Fourier series identity
`∑' k, AddCircle.fourier k t • AddCircle.fourierCoeff w k = w t` for continuous matrix Wiener
maps. -/
theorem HasAbsSummableFourier.tsum_fourier {w : AddCircle T → Matrix d d ℂ}
    (hw : Matrix.HasAbsSummableFourier w) (hc : Continuous w) (t : AddCircle T) :
    ∑' k : ℤ, AddCircle.fourier k t • AddCircle.fourierCoeff w k = w t :=
  (hw.hasSum_fourier hc t).tsum_eq

/-- Continuity together with `Matrix.HasAbsSummableFourier` is equivalent to continuity together
with operator-norm summability of the matrix Fourier coefficients. -/
theorem continuous_and_hasAbsSummableFourier_iff (w : AddCircle T → Matrix d d ℂ) :
    (Continuous w ∧ Matrix.HasAbsSummableFourier w) ↔
      (Continuous w ∧ Summable fun k : ℤ ↦ ‖AddCircle.fourierCoeff w k‖) :=
  ⟨fun ⟨hc, hw⟩ ↦ ⟨hc, hw.summable_norm hc⟩,
    fun ⟨hc, hs⟩ ↦ ⟨hc, (hasAbsSummableFourier_iff_summable_norm
      (hc.integrable_of_hasCompactSupport (.of_compactSpace _))).2 hs⟩⟩

/-- Continuity together with `Matrix.HasAbsSummableFourier` is equivalent to operator-norm
summability of the matrix Fourier coefficients together with pointwise Fourier synthesis. -/
theorem continuous_and_hasAbsSummableFourier_iff_tsum (w : AddCircle T → Matrix d d ℂ) :
    (Continuous w ∧ Matrix.HasAbsSummableFourier w) ↔
      (Summable (fun k : ℤ ↦ ‖AddCircle.fourierCoeff w k‖) ∧
        ∀ t : AddCircle T, w t = ∑' k : ℤ, AddCircle.fourier k t • AddCircle.fourierCoeff w k) := by
  constructor
  · rintro ⟨hc, hw⟩
    exact ⟨hw.summable_norm hc, fun t ↦ (hw.tsum_fourier hc t).symm⟩
  · rintro ⟨hs, htsum⟩
    have hc : Continuous w := by
      rw [show w = fun t ↦ ∑' k : ℤ, AddCircle.fourier k t • AddCircle.fourierCoeff w k from
        funext htsum]
      exact continuous_tsum
        (fun k ↦ (AddCircle.fourier (T := T) k).continuous.smul continuous_const) hs
        fun k t ↦ by rw [norm_smul, AddCircle.fourier_apply, Circle.norm_coe, one_mul]
    exact (continuous_and_hasAbsSummableFourier_iff w).2 ⟨hc, hs⟩

end FourierChar

/-! ### Continuous matrix-valued Fourier synthesis -/

section Synthesis

variable (T : ℝ)

/-- Continuous matrix-valued Fourier synthesis `t ↦ ∑' k : ℤ, AddCircle.fourier k t • c k` for an
operator-norm summable coefficient family `c : ℤ → Matrix d d ℂ`. -/
def fourierSynthesis (c : ℤ → Matrix d d ℂ) (hc : Summable fun k : ℤ ↦ ‖c k‖) :
    C(AddCircle T, Matrix d d ℂ) :=
  ⟨fun t ↦ ∑' k : ℤ, AddCircle.fourier k t • c k,
    continuous_tsum (fun k ↦ (AddCircle.fourier (T := T) k).continuous.smul continuous_const) hc
      fun k t ↦ by rw [norm_smul, AddCircle.fourier_apply, Circle.norm_coe, one_mul]⟩

/-- Definitional equation for `Matrix.fourierSynthesis`. -/
theorem fourierSynthesis_def (c : ℤ → Matrix d d ℂ) (hc : Summable fun k : ℤ ↦ ‖c k‖) :
    (fourierSynthesis T c hc : AddCircle T → Matrix d d ℂ) =
      fun t ↦ ∑' k : ℤ, AddCircle.fourier k t • c k := (rfl)

/-- Pointwise evaluation of `Matrix.fourierSynthesis`. -/
@[simp, grind =]
theorem fourierSynthesis_apply (c : ℤ → Matrix d d ℂ) (hc : Summable fun k : ℤ ↦ ‖c k‖)
    (t : AddCircle T) :
    fourierSynthesis T c hc t = ∑' k : ℤ, AddCircle.fourier k t • c k := (rfl)

/-- Pointwise unconditional convergence of `Matrix.fourierSynthesis`. -/
theorem hasSum_fourierSynthesis (c : ℤ → Matrix d d ℂ) (hc : Summable fun k : ℤ ↦ ‖c k‖)
    (t : AddCircle T) :
    HasSum (fun k : ℤ ↦ AddCircle.fourier k t • c k) (fourierSynthesis T c hc t) :=
  (Summable.of_norm <| by
    simpa only [norm_smul, AddCircle.fourier_apply, Circle.norm_coe, one_mul] using hc).hasSum

/-- Uniform operator-norm bound `‖fourierSynthesis T c hc t‖ ≤ ∑' k, ‖c k‖`. -/
theorem norm_fourierSynthesis_le (c : ℤ → Matrix d d ℂ) (hc : Summable fun k : ℤ ↦ ‖c k‖)
    (t : AddCircle T) :
    ‖fourierSynthesis T c hc t‖ ≤ ∑' k : ℤ, ‖c k‖ :=
  (norm_tsum_le_tsum_norm <| by
    simpa only [norm_smul, AddCircle.fourier_apply, Circle.norm_coe, one_mul] using hc).trans_eq <|
    tsum_congr fun k ↦ by rw [norm_smul, AddCircle.fourier_apply, Circle.norm_coe, one_mul]

/-- The $k$-th Fourier coefficient of `Matrix.fourierSynthesis T c hc` recovers `c k`. -/
@[simp]
theorem fourierCoeff_fourierSynthesis [Fact (0 < T)] (c : ℤ → Matrix d d ℂ)
    (hc : Summable fun k : ℤ ↦ ‖c k‖) (k : ℤ) :
    AddCircle.fourierCoeff (fourierSynthesis T c hc : AddCircle T → Matrix d d ℂ) k = c k :=
  congrFun (AddCircle.fourierCoeff_tsum_fourier_smul hc) k

/-- Every synthesized matrix function `Matrix.fourierSynthesis T c hc` has
`Matrix.HasAbsSummableFourier`. -/
theorem hasAbsSummableFourier_fourierSynthesis [Fact (0 < T)] (c : ℤ → Matrix d d ℂ)
    (hc : Summable fun k : ℤ ↦ ‖c k‖) :
    Matrix.HasAbsSummableFourier (fourierSynthesis T c hc : AddCircle T → Matrix d d ℂ) := by
  rw [hasAbsSummableFourier_iff_summable_norm
    ((fourierSynthesis T c hc).continuous.integrable_of_hasCompactSupport (.of_compactSpace _))]
  simpa only [fourierCoeff_fourierSynthesis] using hc

/-- Synthesizing the Fourier coefficients of a continuous matrix Wiener map recovers `w`. -/
theorem fourierSynthesis_fourierCoeff [Fact (0 < T)] {w : C(AddCircle T, Matrix d d ℂ)}
    (hw : Matrix.HasAbsSummableFourier (w : AddCircle T → Matrix d d ℂ)) :
    fourierSynthesis T (AddCircle.fourierCoeff (w : AddCircle T → Matrix d d ℂ))
      (hw.summable_norm w.continuous) = w := by
  ext t i j
  exact congrFun (congrFun (hw.tsum_fourier w.continuous t) i) j

end Synthesis

/-! ### The matrix Wiener $\star$-subalgebra and product convolution -/

section Subalgebra

variable {T : ℝ} [Fact (0 < T)]

variable (d T) in
/-- The matrix Wiener algebra $A(\mathbb{T}_T, M_d(\mathbb{C}))$ bundled as a unital
$\star$-subalgebra of `C(AddCircle T, Matrix d d ℂ)`. -/
def wienerSubalgebra : StarSubalgebra ℂ C(AddCircle T, Matrix d d ℂ) where
  carrier := {w : C(AddCircle T, Matrix d d ℂ) |
    Matrix.HasAbsSummableFourier (w : AddCircle T → Matrix d d ℂ)}
  mul_mem' h₁ h₂ := HasAbsSummableFourier.mul h₁ h₂
  one_mem' := hasAbsSummableFourier_const (1 : Matrix d d ℂ)
  add_mem' h₁ h₂ := HasAbsSummableFourier.add h₁ h₂
  zero_mem' := hasAbsSummableFourier_const (0 : Matrix d d ℂ)
  algebraMap_mem' c := hasAbsSummableFourier_const (algebraMap ℂ (Matrix d d ℂ) c)
  star_mem' hw := HasAbsSummableFourier.conjTranspose hw

/-- Membership in `Matrix.wienerSubalgebra d T` is equivalent to `Matrix.HasAbsSummableFourier`. -/
@[simp, grind =]
theorem mem_wienerSubalgebra_iff (w : C(AddCircle T, Matrix d d ℂ)) :
    w ∈ wienerSubalgebra d T ↔ Matrix.HasAbsSummableFourier (w : AddCircle T → Matrix d d ℂ) :=
  Iff.rfl

variable (d T) in
/-- Canonical unital $\star$-algebra isomorphism between `Matrix.wienerSubalgebra d T` and
`Matrix d d (AddCircle.wienerSubalgebra T)`. -/
def wienerSubalgebraStarAlgEquiv :
    wienerSubalgebra d T ≃⋆ₐ[ℂ] Matrix d d (AddCircle.wienerSubalgebra T) where
  toFun w := Matrix.of fun i j ↦
    ⟨entryMap w.val i j, (AddCircle.mem_wienerSubalgebra_iff _).2 (w.property i j)⟩
  invFun W :=
    ⟨⟨fun t ↦ Matrix.of fun i j ↦ (W i j : C(AddCircle T, ℂ)) t,
      continuous_pi fun i ↦ continuous_pi fun j ↦ (W i j : C(AddCircle T, ℂ)).continuous⟩,
      fun i j ↦ (AddCircle.mem_wienerSubalgebra_iff _).1 (W i j).property⟩
  left_inv w := by ext t i j; rfl
  right_inv W := by ext i j t; rfl
  map_mul' w₁ w₂ := by
    ext i j t
    have hmul : (((w₁ * w₂ : wienerSubalgebra d T) : C(AddCircle T, Matrix d d ℂ)) t) i j =
        ∑ l : d, w₁.val t i l * w₂.val t l j := by
      simp [Matrix.mul_apply]
    have hrhs : ((((Matrix.of fun r c ↦ (⟨entryMap w₁.val r c,
        (AddCircle.mem_wienerSubalgebra_iff _).2
            (w₁.property r c)⟩ : AddCircle.wienerSubalgebra T)) *
        (Matrix.of fun r c ↦ (⟨entryMap w₂.val r c,
          (AddCircle.mem_wienerSubalgebra_iff _).2 (w₂.property r c)⟩ :
            AddCircle.wienerSubalgebra T))) i j : AddCircle.wienerSubalgebra T) :
          C(AddCircle T, ℂ)) t = ∑ l : d, w₁.val t i l * w₂.val t l j := by
      change (∑ l : d, (⟨entryMap w₁.val i l,
        (AddCircle.mem_wienerSubalgebra_iff _).2
            (w₁.property i l)⟩ : AddCircle.wienerSubalgebra T) *
        (⟨entryMap w₂.val l j, (AddCircle.mem_wienerSubalgebra_iff _).2 (w₂.property l j)⟩ :
          AddCircle.wienerSubalgebra T) : AddCircle.wienerSubalgebra T).val t = _
      simp [entryMap]
    exact hmul.trans hrhs.symm
  map_add' _ _ := by ext i j t; rfl
  map_smul' _ _ := by ext i j t; rfl
  map_star' _ := by ext i j t; rfl

/-- Evaluation of `wienerSubalgebraStarAlgEquiv d T w` at entry `(i, j)` and point `t`. -/
@[simp]
theorem wienerSubalgebraStarAlgEquiv_apply (w : wienerSubalgebra d T) (i j : d) (t : AddCircle T) :
    ((wienerSubalgebraStarAlgEquiv d T w i j : AddCircle.wienerSubalgebra T) :
      C(AddCircle T, ℂ)) t = (w : C(AddCircle T, Matrix d d ℂ)) t i j := (rfl)

/-- Evaluation of `(wienerSubalgebraStarAlgEquiv d T).symm W` at point `t` and entry `(i, j)`. -/
@[simp]
theorem wienerSubalgebraStarAlgEquiv_symm_apply (W : Matrix d d (AddCircle.wienerSubalgebra T))
    (t : AddCircle T) (i j : d) :
    (((wienerSubalgebraStarAlgEquiv d T).symm W : wienerSubalgebra d T) :
      C(AddCircle T, Matrix d d ℂ)) t i j =
      ((W i j : AddCircle.wienerSubalgebra T) : C(AddCircle T, ℂ)) t := (rfl)

/-- Fourier convolution theorem for the pointwise product of two continuous matrix Wiener maps. -/
theorem fourierCoeff_mul {w₁ w₂ : C(AddCircle T, Matrix d d ℂ)}
    (h₁ : Matrix.HasAbsSummableFourier (w₁ : AddCircle T → Matrix d d ℂ))
    (h₂ : Matrix.HasAbsSummableFourier (w₂ : AddCircle T → Matrix d d ℂ)) (k : ℤ) :
    AddCircle.fourierCoeff (fun t ↦ w₁ t * w₂ t) k =
      ∑' m : ℤ, AddCircle.fourierCoeff (w₁ : AddCircle T → Matrix d d ℂ) m *
        AddCircle.fourierCoeff (w₂ : AddCircle T → Matrix d d ℂ) (k - m) := by
  have hint₁ : Integrable (w₁ : AddCircle T → Matrix d d ℂ) haarAddCircle :=
    w₁.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hint₂ : Integrable (w₂ : AddCircle T → Matrix d d ℂ) haarAddCircle :=
    w₂.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hint₁₂ : Integrable (fun t ↦ w₁ t * w₂ t) haarAddCircle :=
    (w₁ * w₂).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hs₁ := h₁.summable_norm w₁.continuous
  have hs₂ := h₂.summable_norm w₂.continuous
  have hprod_sum : Summable fun m : ℤ ↦
      AddCircle.fourierCoeff (w₁ : AddCircle T → Matrix d d ℂ) m *
        AddCircle.fourierCoeff (w₂ : AddCircle T → Matrix d d ℂ) (k - m) := by
    refine Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      (hs₁.mul_right (∑' n : ℤ, ‖AddCircle.fourierCoeff (w₂ : AddCircle T → Matrix d d ℂ) n‖))
    exact (Matrix.l2_opNorm_mul _ _).trans <|
      mul_le_mul_of_nonneg_left (hs₂.le_tsum (k - m) (fun _ _ ↦ norm_nonneg _)) (norm_nonneg _)
  ext i j
  have hcoord : (∑' m : ℤ, AddCircle.fourierCoeff (w₁ : AddCircle T → Matrix d d ℂ) m *
      AddCircle.fourierCoeff (w₂ : AddCircle T → Matrix d d ℂ) (k - m)) i j =
      ∑' m : ℤ, (AddCircle.fourierCoeff (w₁ : AddCircle T → Matrix d d ℂ) m *
        AddCircle.fourierCoeff (w₂ : AddCircle T → Matrix d d ℂ) (k - m)) i j := by
    simpa only [entryCLM_apply] using (hprod_sum.hasSum.mapL (entryCLM i j)).tsum_eq.symm
  rw [hcoord, fourierCoeff_apply hint₁₂]
  have hterm_entry (l : d) :
      AddCircle.fourierCoeff (fun t ↦ w₁ t i l * w₂ t l j) k =
        ∑' m : ℤ, AddCircle.fourierCoeff (fun t ↦ w₁ t i l) m *
          AddCircle.fourierCoeff (fun t ↦ w₂ t l j) (k - m) := by
    let f : AddCircle.wienerSubalgebra T :=
      ⟨entryMap w₁ i l, (AddCircle.mem_wienerSubalgebra_iff _).2 (h₁ i l)⟩
    let g : AddCircle.wienerSubalgebra T :=
      ⟨entryMap w₂ l j, (AddCircle.mem_wienerSubalgebra_iff _).2 (h₂ l j)⟩
    have hmul := congrArg (fun a : DiscreteConvolution.AddLpOneAlgebra ℤ ↦ a.ofConv k)
      (map_mul (AddCircle.fourierSynthesisStarAlgEquiv T).symm f g)
    have h1 : ((f * g : AddCircle.wienerSubalgebra T) : AddCircle T → ℂ) =
        fun t ↦ w₁ t i l * w₂ t l j := rfl
    have h2 : ((f : AddCircle.wienerSubalgebra T) : AddCircle T → ℂ) = fun t ↦ w₁ t i l := rfl
    have h3 : ((g : AddCircle.wienerSubalgebra T) : AddCircle T → ℂ) = fun t ↦ w₂ t l j := rfl
    simpa only [DiscreteConvolution.AddLpOneAlgebra.ofConv_mul_apply,
      AddCircle.ofConv_fourierSynthesisStarAlgEquiv_symm_apply, h1, h2, h3] using hmul
  have hsum_int (l : d) : Integrable (fun t ↦ w₁ t i l * w₂ t l j) haarAddCircle :=
    (entryMap w₁ i l * entryMap w₂ l j).continuous.integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hprod_entry_sum (l : d) : Summable fun m : ℤ ↦
      AddCircle.fourierCoeff (fun t ↦ w₁ t i l) m *
        AddCircle.fourierCoeff (fun t ↦ w₂ t l j) (k - m) := by
    let f : AddCircle.wienerSubalgebra T :=
      ⟨entryMap w₁ i l, (AddCircle.mem_wienerSubalgebra_iff _).2 (h₁ i l)⟩
    let g : AddCircle.wienerSubalgebra T :=
      ⟨entryMap w₂ l j, (AddCircle.mem_wienerSubalgebra_iff _).2 (h₂ l j)⟩
    have h2 : ((f : AddCircle.wienerSubalgebra T) : AddCircle T → ℂ) = fun t ↦ w₁ t i l := rfl
    have h3 : ((g : AddCircle.wienerSubalgebra T) : AddCircle T → ℂ) = fun t ↦ w₂ t l j := rfl
    simpa only [AddCircle.ofConv_fourierSynthesisStarAlgEquiv_symm_apply, h2, h3] using
      DiscreteConvolution.AddLpOneAlgebra.summable_ofConv_mul_sub
        ((AddCircle.fourierSynthesisStarAlgEquiv T).symm f)
        ((AddCircle.fourierSynthesisStarAlgEquiv T).symm g) k
  calc
    AddCircle.fourierCoeff (fun t ↦ (w₁ t * w₂ t) i j) k
        = AddCircle.fourierCoeff (∑ l : d, fun t ↦ w₁ t i l * w₂ t l j) k := by
          congr 1; ext t; simp [Matrix.mul_apply]
    _ = ∑ l : d, AddCircle.fourierCoeff (fun t ↦ w₁ t i l * w₂ t l j) k := by
          rw [AddCircle.fourierCoeff_sum Finset.univ (fun l t ↦ w₁ t i l * w₂ t l j)
            (fun l _ ↦ hsum_int l)]
          simp
    _ = ∑ l : d, ∑' m : ℤ, AddCircle.fourierCoeff (fun t ↦ w₁ t i l) m *
          AddCircle.fourierCoeff (fun t ↦ w₂ t l j) (k - m) := by simp_rw [hterm_entry]
    _ = ∑' m : ℤ, ∑ l : d, AddCircle.fourierCoeff (fun t ↦ w₁ t i l) m *
          AddCircle.fourierCoeff (fun t ↦ w₂ t l j) (k - m) :=
          (Summable.tsum_finsetSum fun l _ ↦ hprod_entry_sum l).symm
    _ = ∑' m : ℤ, (AddCircle.fourierCoeff (w₁ : AddCircle T → Matrix d d ℂ) m *
          AddCircle.fourierCoeff (w₂ : AddCircle T → Matrix d d ℂ) (k - m)) i j :=
          tsum_congr fun m ↦ by
            simp only [Matrix.mul_apply, fourierCoeff_apply hint₁, fourierCoeff_apply hint₂]

end Subalgebra

/-! ### Matrix Wiener $1/f$ invertibility theorem and positive-definite corollary -/

section MatrixWienerInv

/-- The Euclidean inner product `⟪x, toEuclideanCLM (𝕜 := ℂ) A y⟫_ℂ` equals
`star x.ofLp ⬝ᵥ (A *ᵥ y.ofLp)`. -/
theorem inner_toEuclideanCLM_eq_dotProduct (A : Matrix d d ℂ) (x y : EuclideanSpace ℂ d) :
    ⟪x, Matrix.toEuclideanCLM (𝕜 := ℂ) A y⟫_ℂ = star x.ofLp ⬝ᵥ (A *ᵥ y.ofLp) := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

/-- **Uniform spectral coercivity for continuous positive-definite matrix symbols.** If
`w : C(AddCircle T, Matrix d d ℂ)` satisfies `(w t).PosDef` for all `t`, then there exists `δ > 0`
such that `δ * ‖v‖ ^ 2 ≤ (⟪v, Matrix.toEuclideanCLM (𝕜 := ℂ) (w t) v⟫_ℂ).re` uniformly for all `t`
and `v : EuclideanSpace ℂ d`. -/
theorem exists_pos_coercive_of_continuous_posDef {T : ℝ} [Fact (0 < T)]
    {w : C(AddCircle T, Matrix d d ℂ)} (hpos : ∀ t : AddCircle T, (w t).PosDef) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (t : AddCircle T) (v : EuclideanSpace ℂ d),
      δ * ‖v‖ ^ 2 ≤ (⟪v, Matrix.toEuclideanCLM (𝕜 := ℂ) (w t) v⟫_ℂ).re := by
  by_cases hd : IsEmpty d
  · refine ⟨1, zero_lt_one, fun t v ↦ ?_⟩
    have hv : v = 0 := by ext i; exact isEmptyElim i
    simp [hv]
  · rw [not_isEmpty_iff] at hd
    obtain ⟨i₀⟩ := hd
    let S : Set (EuclideanSpace ℂ d) := Metric.sphere 0 1
    let K : Set (AddCircle T × EuclideanSpace ℂ d) := Set.univ ×ˢ S
    have hK_compact : IsCompact K := isCompact_univ.prod (isCompact_sphere 0 1)
    have hK_nonempty : K.Nonempty :=
      ⟨(0, WithLp.toLp 2 (Pi.single i₀ (1 : ℂ))), Set.mem_univ _, by simp [S, PiLp.norm_single]⟩
    let f : AddCircle T × EuclideanSpace ℂ d → ℝ :=
      fun p ↦ (⟪p.2, Matrix.toEuclideanCLM (𝕜 := ℂ) (w p.1) p.2⟫_ℂ).re
    have hf_cont : Continuous f := by
      have hf_eq : f = fun p ↦ (∑ i : d, star (p.2.ofLp i) *
          ∑ j : d, w p.1 i j * p.2.ofLp j).re := by
        ext p
        simp [f, inner_toEuclideanCLM_eq_dotProduct, dotProduct, Matrix.mulVec]
      rw [hf_eq]
      have hwij (i j : d) : Continuous fun p : AddCircle T × EuclideanSpace ℂ d ↦ w p.1 i j :=
        ((entryCLM i j).continuous.comp w.continuous).comp continuous_fst
      have hvi (i : d) : Continuous fun p : AddCircle T × EuclideanSpace ℂ d ↦ p.2.ofLp i :=
        (PiLp.continuous_apply 2 (fun _ : d ↦ ℂ) i).comp continuous_snd
      refine Complex.continuous_re.comp <| continuous_finsetSum Finset.univ fun i _ ↦
        (continuous_star.comp (hvi i)).mul <|
          continuous_finsetSum Finset.univ fun j _ ↦ (hwij i j).mul (hvi j)
    obtain ⟨⟨t₀, v₀⟩, hmem₀, hmin⟩ := hK_compact.exists_isMinOn hK_nonempty hf_cont.continuousOn
    have hv₀_ne : v₀.ofLp ≠ 0 := by
      intro h0
      have hv0 : v₀ = 0 := by ext i; exact congrFun h0 i
      have hnorm : ‖v₀‖ = 1 := by simpa [S, Metric.mem_sphere] using hmem₀.2
      simp [hv0] at hnorm
    have hδ_pos : 0 < f (t₀, v₀) := by
      simpa [f, inner_toEuclideanCLM_eq_dotProduct] using (hpos t₀).re_dotProduct_pos hv₀_ne
    refine ⟨f (t₀, v₀), hδ_pos, fun t v ↦ ?_⟩
    by_cases hv : v = 0
    · simp [hv]
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
      let u : EuclideanSpace ℂ d := (‖v‖⁻¹ : ℝ) • v
      have hu_mem : (t, u) ∈ K :=
        ⟨Set.mem_univ _, by simp [S, u, norm_smul, inv_mul_cancel₀ hv_pos.ne']⟩
      have hle : f (t₀, v₀) ≤ f (t, u) := hmin hu_mem
      have hscale : f (t, u) =
          (‖v‖ ^ 2)⁻¹ * (⟪v, Matrix.toEuclideanCLM (𝕜 := ℂ) (w t) v⟫_ℂ).re := by
        have hlin : ⟪u, Matrix.toEuclideanCLM (𝕜 := ℂ) (w t) u⟫_ℂ =
            (((‖v‖⁻¹ * ‖v‖⁻¹ : ℝ) : ℂ) * ⟪v, Matrix.toEuclideanCLM (𝕜 := ℂ) (w t) v⟫_ℂ) := by
          simp only [u, ← algebraMap_smul ℂ (‖v‖⁻¹ : ℝ), Complex.coe_algebraMap, map_smul,
            inner_smul_left, inner_smul_right, Complex.conj_ofReal, Complex.ofReal_mul, mul_assoc]
        rw [show f (t, u) = (⟪u, Matrix.toEuclideanCLM (𝕜 := ℂ) (w t) u⟫_ℂ).re from rfl, hlin,
          Complex.re_ofReal_mul, ← mul_inv, ← sq]
      rw [hscale] at hle
      have hmul := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖v‖)
      have hsq_ne : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 hv_pos.ne'
      calc
        f (t₀, v₀) * ‖v‖ ^ 2
            ≤ (‖v‖ ^ 2)⁻¹ * (⟪v, Matrix.toEuclideanCLM (𝕜 := ℂ) (w t) v⟫_ℂ).re * ‖v‖ ^ 2 := hmul
        _ = (⟪v, Matrix.toEuclideanCLM (𝕜 := ℂ) (w t) v⟫_ℂ).re := by field_simp [hsq_ne]

variable {T : ℝ} [Fact (0 < T)]

/-- **Matrix Wiener $1/f$ unit theorem.** An element `w : Matrix.wienerSubalgebra d T` is a unit
if and only if `w t` is an invertible matrix for every `t : AddCircle T`. -/
theorem wienerSubalgebra_isUnit_iff {w : wienerSubalgebra d T} :
    IsUnit w ↔ ∀ t : AddCircle T, IsUnit ((w : C(AddCircle T, Matrix d d ℂ)) t) := by
  let e := wienerSubalgebraStarAlgEquiv d T
  have heq : IsUnit w ↔ IsUnit (e w) :=
    ⟨fun h ↦ h.map e.toRingEquiv.toRingHom,
      fun h ↦ by simpa [e] using h.map e.symm.toRingEquiv.toRingHom⟩
  have hdet_eval (t : AddCircle T) :
      (((e w).det : AddCircle.wienerSubalgebra T) : C(AddCircle T, ℂ)) t =
        ((w : C(AddCircle T, Matrix d d ℂ)) t).det := by
    have hmap := RingHom.map_det (AddCircle.wienerEvalAlgHom T t).toRingHom (e w)
    have hmat : (e w).map (AddCircle.wienerEvalAlgHom T t) =
        (w : C(AddCircle T, Matrix d d ℂ)) t := by
      ext i j; simp [e, AddCircle.wienerEvalAlgHom_apply]
    simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AddCircle.wienerEvalAlgHom_apply,
      RingHom.mapMatrix_apply, hmat] using hmap
  rw [heq, Matrix.isUnit_iff_isUnit_det, AddCircle.wienerSubalgebra_isUnit_iff]
  refine forall_congr' fun t ↦ ?_
  rw [hdet_eval t, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

/-- Determinant formulation of the matrix Wiener $1/f$ unit theorem. -/
theorem wienerSubalgebra_isUnit_iff_det_ne_zero {w : wienerSubalgebra d T} :
    IsUnit w ↔ ∀ t : AddCircle T, ((w : C(AddCircle T, Matrix d d ℂ)) t).det ≠ 0 := by
  rw [wienerSubalgebra_isUnit_iff]
  exact forall_congr' fun t ↦ by rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

/-- **Matrix Wiener $1/f$ theorem.** If `w : C(AddCircle T, Matrix d d ℂ)` has an absolutely
summable matrix Fourier series and `w t` is invertible at every `t : AddCircle T`, then
`t ↦ (w t)⁻¹` also has an absolutely summable matrix Fourier series. -/
theorem HasAbsSummableFourier.inv {w : C(AddCircle T, Matrix d d ℂ)}
    (hw : Matrix.HasAbsSummableFourier (w : AddCircle T → Matrix d d ℂ))
    (hu : ∀ t : AddCircle T, IsUnit (w t)) :
    Matrix.HasAbsSummableFourier (fun t : AddCircle T ↦ (w t)⁻¹) := by
  let W : wienerSubalgebra d T := ⟨w, hw⟩
  obtain ⟨u, hwu⟩ := (wienerSubalgebra_isUnit_iff (w := W)).2 hu
  let g : C(AddCircle T, Matrix d d ℂ) :=
    ((↑u⁻¹ : wienerSubalgebra d T) : C(AddCircle T, Matrix d d ℂ))
  have hmul : w * g = 1 := by
    have h1 : (u : wienerSubalgebra d T) * ↑u⁻¹ = 1 := Units.mul_inv u
    rw [hwu] at h1
    exact congrArg Subtype.val h1
  have heq : (fun t : AddCircle T ↦ (w t)⁻¹) = (g : AddCircle T → Matrix d d ℂ) := by
    ext t i j
    have hwt : w t * g t = 1 := by simpa using DFunLike.congr_fun hmul t
    exact congrFun (congrFun (Matrix.inv_eq_right_inv hwt) i) j
  rw [heq]
  exact (↑u⁻¹ : wienerSubalgebra d T).property

/-- **Matrix Wiener $1/f$ theorem (determinant form).** -/
theorem HasAbsSummableFourier.inv_of_det_ne_zero {w : C(AddCircle T, Matrix d d ℂ)}
    (hw : Matrix.HasAbsSummableFourier (w : AddCircle T → Matrix d d ℂ))
    (hdet : ∀ t : AddCircle T, (w t).det ≠ 0) :
    Matrix.HasAbsSummableFourier (fun t : AddCircle T ↦ (w t)⁻¹) :=
  hw.inv fun t ↦ (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (hdet t))

/-- Corollary for positive-definite Hermitian symbols: every continuous positive-definite symbol in
the matrix Wiener algebra is pointwise invertible and its pointwise inverse lies in the matrix
Wiener algebra. -/
theorem HasAbsSummableFourier.inv_of_posDef {w : C(AddCircle T, Matrix d d ℂ)}
    (hw : Matrix.HasAbsSummableFourier (w : AddCircle T → Matrix d d ℂ))
    (hpos : ∀ t : AddCircle T, (w t).PosDef) :
    (∀ t : AddCircle T, IsUnit (w t)) ∧
      Matrix.HasAbsSummableFourier (fun t : AddCircle T ↦ (w t)⁻¹) :=
  ⟨fun t ↦ (hpos t).isUnit, hw.inv fun t ↦ (hpos t).isUnit⟩

end MatrixWienerInv

/-! ### Matrix Wiener--Baxter $\ell^1_+$ inversion for one-sided block Toeplitz operators -/

section WienerBaxter

variable (d) in
private abbrev MatSeq (p : ℝ≥0∞) :=
  lp (fun _ : ℕ ↦ Matrix d d ℂ) p

private theorem summable_norm_mul_of_bdd {K : ℕ → Matrix d d ℂ} {z : ℕ → Matrix d d ℂ} {M : ℝ}
    (hK : Summable fun t : ℕ ↦ ‖K t‖) (hz : ∀ t : ℕ, ‖z t‖ ≤ M) :
    Summable fun t : ℕ ↦ ‖K t‖ * ‖z t‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun t ↦ mul_le_mul_of_nonneg_left (hz t) (norm_nonneg _)) (hK.mul_right M)

private theorem summable_kernel_mul_of_bdd {K : ℕ → Matrix d d ℂ} {z : ℕ → Matrix d d ℂ} {M : ℝ}
    (hK : Summable fun t : ℕ ↦ ‖K t‖) (hz : ∀ t : ℕ, ‖z t‖ ≤ M) :
    Summable fun t : ℕ ↦ K t * z t :=
  Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun t ↦ Matrix.l2_opNorm_mul (K t) (z t)) (summable_norm_mul_of_bdd hK hz)

private theorem norm_tsum_kernel_mul_le {K : ℕ → Matrix d d ℂ} {z : ℕ → Matrix d d ℂ}
    (hs : Summable fun t : ℕ ↦ ‖K t‖ * ‖z t‖) :
    ‖∑' t : ℕ, K t * z t‖ ≤ ∑' t : ℕ, ‖K t‖ * ‖z t‖ :=
  have hk : Summable fun t : ℕ ↦ ‖K t * z t‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun t ↦ Matrix.l2_opNorm_mul (K t) (z t)) hs
  (norm_tsum_le_tsum_norm hk).trans
    (Summable.tsum_le_tsum (fun t ↦ Matrix.l2_opNorm_mul (K t) (z t)) hk hs)

private def lpOneToLpTwo : MatSeq d 1 →L[ℂ] MatSeq d 2 :=
  LinearMap.mkContinuous
    (lp.inclusionLinearMap ℂ (fun _ : ℕ ↦ Matrix d d ℂ) (by norm_num : (1 : ℝ≥0∞) ≤ 2))
    1 fun z ↦ by
      rw [one_mul]
      exact lp.norm_le_norm_of_exponent_le one_ne_zero (by norm_num) fun _ ↦ le_rfl

private theorem schur_bound_of_injective {c : ℤ → Matrix d d ℂ}
    (hc : Summable fun k : ℤ ↦ ‖c k‖) {f : ℕ → ℤ} (hf : Function.Injective f) :
    Summable (fun n : ℕ ↦ ‖c (f n)‖) ∧ (∑' n : ℕ, ‖c (f n)‖) ≤ ∑' k : ℤ, ‖c k‖ :=
  ⟨hc.comp_injective hf,
    (hc.comp_injective hf).tsum_le_tsum_of_inj f hf (fun _ _ ↦ norm_nonneg _) (fun _ ↦ le_rfl) hc⟩

private theorem tsum_prod_swap {α : Type*} [NormedAddCommGroup α] [CompleteSpace α]
    {f : ℕ × ℕ → α} (hf : Summable f) :
    (∑' p : ℕ × ℕ, f p) = ∑' t : ℕ, ∑' s : ℕ, f (s, t) := by
  rw [← (Equiv.prodComm ℕ ℕ).tsum_eq f]
  exact ((Equiv.prodComm ℕ ℕ).summable_iff.2 hf).tsum_prod

private theorem summable_prod_real_weight {a : ℕ → ℕ → ℝ} {B : ℝ}
    (ha_nn : ∀ s t : ℕ, 0 ≤ a s t)
    (hcol : ∀ t : ℕ, Summable (fun s : ℕ ↦ a s t) ∧ (∑' s : ℕ, a s t) ≤ B)
    {w : ℕ → ℝ} (hw_nn : ∀ t : ℕ, 0 ≤ w t) (hw : Summable w) :
    Summable fun p : ℕ × ℕ ↦ a p.1 p.2 * w p.2 := by
  have hswap : Summable fun q : ℕ × ℕ ↦ a q.2 q.1 * w q.1 := by
    refine (summable_prod_of_nonneg fun q ↦ mul_nonneg (ha_nn q.2 q.1) (hw_nn q.1)).2
      ⟨fun t ↦ (hcol t).1.mul_right (w t), ?_⟩
    have hle (t : ℕ) : (∑' s : ℕ, a s t * w t) ≤ B * w t := by
      rw [tsum_mul_right]
      exact mul_le_mul_of_nonneg_right (hcol t).2 (hw_nn t)
    exact Summable.of_nonneg_of_le
      (fun t ↦ tsum_nonneg fun s ↦ mul_nonneg (ha_nn s t) (hw_nn t)) hle (hw.mul_left B)
  exact (Equiv.prodComm ℕ ℕ).summable_iff.1 hswap

private theorem real_schur_one {a : ℕ → ℕ → ℝ} {B : ℝ}
    (ha_nn : ∀ s t : ℕ, 0 ≤ a s t)
    (hcol : ∀ t : ℕ, Summable (fun s : ℕ ↦ a s t) ∧ (∑' s : ℕ, a s t) ≤ B)
    {u : ℕ → ℝ} (hu_nn : ∀ t : ℕ, 0 ≤ u t) (hu : Summable u) :
    (∀ s : ℕ, Summable fun t : ℕ ↦ a s t * u t) ∧
      Summable (fun s : ℕ ↦ ∑' t : ℕ, a s t * u t) ∧
      (∑' s : ℕ, ∑' t : ℕ, a s t * u t) ≤ B * ∑' t : ℕ, u t := by
  have hswap : Summable fun q : ℕ × ℕ ↦ a q.2 q.1 * u q.1 := by
    refine (summable_prod_of_nonneg fun q ↦ mul_nonneg (ha_nn q.2 q.1) (hu_nn q.1)).2
      ⟨fun t ↦ (hcol t).1.mul_right (u t), ?_⟩
    have hle (t : ℕ) : (∑' s : ℕ, a s t * u t) ≤ B * u t := by
      rw [tsum_mul_right]
      exact mul_le_mul_of_nonneg_right (hcol t).2 (hu_nn t)
    exact Summable.of_nonneg_of_le
      (fun t ↦ tsum_nonneg fun s ↦ mul_nonneg (ha_nn s t) (hu_nn t)) hle (hu.mul_left B)
  have hprod : Summable fun p : ℕ × ℕ ↦ a p.1 p.2 * u p.2 :=
    (Equiv.prodComm ℕ ℕ).summable_iff.1 hswap
  have hrow (s : ℕ) : Summable fun t : ℕ ↦ a s t * u t :=
    hprod.comp_injective (Prod.mk_right_injective s)
  have htsum_row : Summable fun s : ℕ ↦ ∑' t : ℕ, a s t * u t := hprod.prod
  have hcol_sum : Summable fun t : ℕ ↦ (∑' s : ℕ, a s t) * u t :=
    Summable.of_nonneg_of_le (fun t ↦ mul_nonneg (tsum_nonneg fun s ↦ ha_nn s t) (hu_nn t))
      (fun t ↦ mul_le_mul_of_nonneg_right (hcol t).2 (hu_nn t)) (hu.mul_left B)
  have hswap_eq : (∑' p : ℕ × ℕ, a p.1 p.2 * u p.2) = ∑' q : ℕ × ℕ, a q.2 q.1 * u q.1 :=
    ((Equiv.prodComm ℕ ℕ).tsum_eq (fun p : ℕ × ℕ ↦ a p.1 p.2 * u p.2)).symm
  have h2 : (∑' s : ℕ, ∑' t : ℕ, a s t * u t) = ∑' t : ℕ, (∑' s : ℕ, a s t) * u t := by
    rw [← hprod.tsum_prod' hrow, hswap_eq, hswap.tsum_prod' (fun t ↦ (hcol t).1.mul_right (u t))]
    dsimp only
    exact tsum_congr fun t ↦ tsum_mul_right
  have h3 : (∑' t : ℕ, (∑' s : ℕ, a s t) * u t) ≤ B * ∑' t : ℕ, u t := by
    rw [← tsum_mul_left]
    exact Summable.tsum_le_tsum (fun t ↦ mul_le_mul_of_nonneg_right (hcol t).2 (hu_nn t))
      hcol_sum (hu.mul_left B)
  exact ⟨hrow, htsum_row, h2.trans_le h3⟩

private theorem schur_seq_one {K : ℕ → ℕ → Matrix d d ℂ} {B : ℝ}
    (hcol : ∀ t : ℕ, Summable (fun s : ℕ ↦ ‖K s t‖) ∧ (∑' s : ℕ, ‖K s t‖) ≤ B)
    {z : ℕ → Matrix d d ℂ} (hz_sum : Summable fun t : ℕ ↦ ‖z t‖) :
    Summable (fun s : ℕ ↦ ‖∑' t : ℕ, K s t * z t‖) ∧
      (∑' s : ℕ, ‖∑' t : ℕ, K s t * z t‖) ≤ B * ∑' t : ℕ, ‖z t‖ := by
  have hreal := real_schur_one (fun s t ↦ norm_nonneg (K s t)) hcol
    (fun t ↦ norm_nonneg (z t)) hz_sum
  have hle_s (s : ℕ) : ‖∑' t : ℕ, K s t * z t‖ ≤ ∑' t : ℕ, ‖K s t‖ * ‖z t‖ :=
    norm_tsum_kernel_mul_le (hreal.1 s)
  have hnorm_sum : Summable fun s : ℕ ↦ ‖∑' t : ℕ, K s t * z t‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle_s hreal.2.1
  exact ⟨hnorm_sum, (Summable.tsum_le_tsum hle_s hnorm_sum hreal.2.1).trans hreal.2.2⟩

private def schurCLM₁ {K : ℕ → ℕ → Matrix d d ℂ} {B : ℝ}
    (hrow : ∀ s : ℕ, Summable fun t : ℕ ↦ ‖K s t‖)
    (hcol : ∀ t : ℕ, Summable (fun s : ℕ ↦ ‖K s t‖) ∧ (∑' s : ℕ, ‖K s t‖) ≤ B) :
    MatSeq d 1 →L[ℂ] MatSeq d 1 :=
  LinearMap.mkContinuous
    { toFun z := ⟨fun s ↦ ∑' t : ℕ, K s t * z t,
        memℓp_gen (by simpa using (schur_seq_one hcol (lp.hasSum_norm_one z).summable).1)⟩
      map_add' z₁ z₂ := by
        apply lp.ext; funext s
        simpa only [lp.coe_mk, FunLike.coe_add, Pi.add_apply, mul_add] using
          (summable_kernel_mul_of_bdd (hrow s)
            (fun t ↦ lp.norm_apply_le_norm one_ne_zero z₁ t)).tsum_add
            (summable_kernel_mul_of_bdd (hrow s)
              (fun t ↦ lp.norm_apply_le_norm one_ne_zero z₂ t))
      map_smul' c z := by
        apply lp.ext; funext s
        simpa only [lp.coe_mk, FunLike.coe_smul, Pi.smul_apply, mul_smul_comm,
          RingHom.id_apply] using
          (summable_kernel_mul_of_bdd (hrow s)
            (fun t ↦ lp.norm_apply_le_norm one_ne_zero z t)).tsum_const_smul c }
    B fun z ↦ by
      let y : MatSeq d 1 := ⟨fun s ↦ ∑' t : ℕ, K s t * z t,
        memℓp_gen (by simpa using (schur_seq_one hcol (lp.hasSum_norm_one z).summable).1)⟩
      change ‖y‖ ≤ B * ‖z‖
      rw [← (lp.hasSum_norm_one y).tsum_eq, ← (lp.hasSum_norm_one z).tsum_eq]
      exact (schur_seq_one hcol (lp.hasSum_norm_one z).summable).2

private theorem lp_two_norm_sq (z : MatSeq d 2) :
    Summable (fun t : ℕ ↦ ‖z t‖ ^ 2) ∧ (∑' t : ℕ, ‖z t‖ ^ 2) = ‖z‖ ^ 2 := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hsum := lp.hasSum_norm hp z
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hsum
  exact ⟨hsum.summable, hsum.tsum_eq⟩

private theorem real_schur_two {a : ℕ → ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (ha_nn : ∀ s t : ℕ, 0 ≤ a s t)
    (hrow : ∀ s : ℕ, Summable (fun t : ℕ ↦ a s t) ∧ (∑' t : ℕ, a s t) ≤ B)
    (hcol : ∀ t : ℕ, Summable (fun s : ℕ ↦ a s t) ∧ (∑' s : ℕ, a s t) ≤ B)
    {u : ℕ → ℝ} {M : ℝ} (hu_nn : ∀ t : ℕ, 0 ≤ u t) (hu_bdd : ∀ t : ℕ, u t ≤ M)
    (hu_sq : Summable fun t : ℕ ↦ u t ^ 2) :
    Summable (fun s : ℕ ↦ (∑' t : ℕ, a s t * u t) ^ 2) ∧
      (∑' s : ℕ, (∑' t : ℕ, a s t * u t) ^ 2) ≤ B ^ 2 * ∑' t : ℕ, u t ^ 2 := by
  have hreal_sq := real_schur_one ha_nn hcol (fun _ ↦ sq_nonneg _) hu_sq
  have hcs (s : ℕ) : (∑' t : ℕ, a s t * u t) ^ 2 ≤ B * ∑' t : ℕ, a s t * u t ^ 2 := by
    have hs1 : Summable fun t : ℕ ↦ a s t * u t :=
      Summable.of_nonneg_of_le (fun t ↦ mul_nonneg (ha_nn s t) (hu_nn t))
        (fun t ↦ mul_le_mul_of_nonneg_left (hu_bdd t) (ha_nn s t)) ((hrow s).1.mul_right M)
    have hrow_sq := hreal_sq.1 s
    have hfin (F : Finset ℕ) : (∑ t ∈ F, a s t * u t) ^ 2 ≤ B * ∑' t : ℕ, a s t * u t ^ 2 := by
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq F
        (fun t ↦ Real.sqrt (a s t)) (fun t ↦ Real.sqrt (a s t) * u t)
      have hlhs : (∑ t ∈ F, Real.sqrt (a s t) * (Real.sqrt (a s t) * u t)) = ∑ t ∈ F, a s t * u t :=
        Finset.sum_congr rfl fun t _ ↦ by rw [← mul_assoc, Real.mul_self_sqrt (ha_nn s t)]
      have hrhs1 : (∑ t ∈ F, Real.sqrt (a s t) ^ 2) ≤ B :=
        (Finset.sum_congr rfl fun t _ ↦ Real.sq_sqrt (ha_nn s t)).trans_le <|
          ((hrow s).1.sum_le_tsum F (fun t _ ↦ ha_nn s t)).trans (hrow s).2
      have hrhs2 : (∑ t ∈ F, (Real.sqrt (a s t) * u t) ^ 2) ≤ ∑' t : ℕ, a s t * u t ^ 2 :=
        (Finset.sum_congr rfl fun t _ ↦ by rw [mul_pow, Real.sq_sqrt (ha_nn s t)]).trans_le <|
          hrow_sq.sum_le_tsum F (fun t _ ↦ mul_nonneg (ha_nn s t) (sq_nonneg (u t)))
      rw [hlhs] at hsq
      exact hsq.trans (mul_le_mul hrhs1 hrhs2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hB)
    exact le_of_tendsto (hs1.hasSum.pow 2) (Eventually.of_forall hfin)
  have hnorm_sq_sum : Summable fun s : ℕ ↦ (∑' t : ℕ, a s t * u t) ^ 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hcs (hreal_sq.2.1.mul_left B)
  have hbound : (∑' s : ℕ, (∑' t : ℕ, a s t * u t) ^ 2) ≤ B ^ 2 * ∑' t : ℕ, u t ^ 2 := by
    calc
      (∑' s : ℕ, (∑' t : ℕ, a s t * u t) ^ 2)
          ≤ ∑' s : ℕ, B * ∑' t : ℕ, a s t * u t ^ 2 :=
            Summable.tsum_le_tsum hcs hnorm_sq_sum (hreal_sq.2.1.mul_left B)
      _ = B * ∑' s : ℕ, ∑' t : ℕ, a s t * u t ^ 2 := tsum_mul_left
      _ ≤ B * (B * ∑' t : ℕ, u t ^ 2) := mul_le_mul_of_nonneg_left hreal_sq.2.2 hB
      _ = B ^ 2 * ∑' t : ℕ, u t ^ 2 := by rw [← mul_assoc, ← sq]
  exact ⟨hnorm_sq_sum, hbound⟩

private theorem schur_seq_two {K : ℕ → ℕ → Matrix d d ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hrow : ∀ s : ℕ, Summable (fun t : ℕ ↦ ‖K s t‖) ∧ (∑' t : ℕ, ‖K s t‖) ≤ B)
    (hcol : ∀ t : ℕ, Summable (fun s : ℕ ↦ ‖K s t‖) ∧ (∑' s : ℕ, ‖K s t‖) ≤ B)
    {z : ℕ → Matrix d d ℂ} {M : ℝ} (hz_bdd : ∀ t : ℕ, ‖z t‖ ≤ M)
    (hz_sq : Summable fun t : ℕ ↦ ‖z t‖ ^ 2) :
    Summable (fun s : ℕ ↦ ‖∑' t : ℕ, K s t * z t‖ ^ 2) ∧
      (∑' s : ℕ, ‖∑' t : ℕ, K s t * z t‖ ^ 2) ≤ B ^ 2 * ∑' t : ℕ, ‖z t‖ ^ 2 := by
  have hreal := real_schur_two hB (fun s t ↦ norm_nonneg (K s t)) hrow hcol
    (fun t ↦ norm_nonneg (z t)) hz_bdd hz_sq
  have hle_s (s : ℕ) : ‖∑' t : ℕ, K s t * z t‖ ^ 2 ≤ (∑' t : ℕ, ‖K s t‖ * ‖z t‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _)
      (norm_tsum_kernel_mul_le (summable_norm_mul_of_bdd (hrow s).1 hz_bdd)) 2
  have hnorm_sq_sum : Summable fun s : ℕ ↦ ‖∑' t : ℕ, K s t * z t‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hle_s hreal.1
  exact ⟨hnorm_sq_sum, (Summable.tsum_le_tsum hle_s hnorm_sq_sum hreal.1).trans hreal.2⟩

private def schurCLM₂ {K : ℕ → ℕ → Matrix d d ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hrow : ∀ s : ℕ, Summable (fun t : ℕ ↦ ‖K s t‖) ∧ (∑' t : ℕ, ‖K s t‖) ≤ B)
    (hcol : ∀ t : ℕ, Summable (fun s : ℕ ↦ ‖K s t‖) ∧ (∑' s : ℕ, ‖K s t‖) ≤ B) :
    MatSeq d 2 →L[ℂ] MatSeq d 2 :=
  LinearMap.mkContinuous
    { toFun z := ⟨fun s ↦ ∑' t : ℕ, K s t * z t, memℓp_gen (by
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
          (schur_seq_two hB hrow hcol (fun t ↦ lp.norm_apply_le_norm (by norm_num) z t)
            (lp_two_norm_sq z).1).1)⟩
      map_add' z₁ z₂ := by
        apply lp.ext; funext s
        simpa only [lp.coe_mk, FunLike.coe_add, Pi.add_apply, mul_add] using
          (summable_kernel_mul_of_bdd (hrow s).1
            (fun t ↦ lp.norm_apply_le_norm (by norm_num) z₁ t)).tsum_add
            (summable_kernel_mul_of_bdd (hrow s).1
              (fun t ↦ lp.norm_apply_le_norm (by norm_num) z₂ t))
      map_smul' c z := by
        apply lp.ext; funext s
        simpa only [lp.coe_mk, FunLike.coe_smul, Pi.smul_apply, mul_smul_comm,
          RingHom.id_apply] using
          (summable_kernel_mul_of_bdd (hrow s).1
            (fun t ↦ lp.norm_apply_le_norm (by norm_num) z t)).tsum_const_smul c }
    B fun z ↦ by
      let y : MatSeq d 2 := ⟨fun s ↦ ∑' t : ℕ, K s t * z t, memℓp_gen (by
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
          (schur_seq_two hB hrow hcol (fun t ↦ lp.norm_apply_le_norm (by norm_num) z t)
            (lp_two_norm_sq z).1).1)⟩
      change ‖y‖ ≤ B * ‖z‖
      have hy_sq : ‖y‖ ^ 2 ≤ (B * ‖z‖) ^ 2 := by
        have hseq := (schur_seq_two hB hrow hcol (fun t ↦ lp.norm_apply_le_norm (by norm_num) z t)
          (lp_two_norm_sq z).1).2
        calc
          ‖y‖ ^ 2 = ∑' s : ℕ, ‖y s‖ ^ 2 := (lp_two_norm_sq y).2.symm
          _ ≤ B ^ 2 * ∑' t : ℕ, ‖z t‖ ^ 2 := hseq
          _ = (B * ‖z‖) ^ 2 := by rw [(lp_two_norm_sq z).2, mul_pow]
      nlinarith [norm_nonneg y, mul_nonneg hB (norm_nonneg z)]

private theorem exists_cutoff_tail_lt {c : ℤ → Matrix d d ℂ} (hc : Summable fun k : ℤ ↦ ‖c k‖)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, (∑' k : ℤ, ‖if (N : ℤ) < |k| then c k else 0‖) < ε := by
  obtain ⟨F, hF⟩ := (Metric.tendsto_atTop.1 hc.hasSum) ε hε
  let N : ℕ := F.sup fun k ↦ k.natAbs
  refine ⟨N, ?_⟩
  have hsub : F ⊆ Finset.Icc (-(N : ℤ)) (N : ℤ) := fun k hk ↦ by
    rw [Finset.mem_Icc]
    have hleZ : (k.natAbs : ℤ) ≤ (N : ℤ) :=
      Int.ofNat_le.2 (Finset.le_sup (f := fun m : ℤ ↦ m.natAbs) hk)
    rw [← Int.abs_eq_natAbs] at hleZ
    exact abs_le.1 hleZ
  have hdist := hF (Finset.Icc (-(N : ℤ)) (N : ℤ)) hsub
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 (hc.sum_le_tsum _ (fun _ _ ↦ norm_nonneg _))),
    neg_sub] at hdist
  have h1 : Summable fun k : ℤ ↦ ‖if (N : ℤ) < |k| then c k else 0‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun k ↦ by split_ifs <;> simp [norm_nonneg]) hc
  have h2 : Summable fun k : ℤ ↦ if k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then ‖c k‖ else 0 :=
    summable_of_ne_finset_zero (s := Finset.Icc (-(N : ℤ)) (N : ℤ)) fun k hk ↦ by simp [hk]
  have hadd : (∑' k : ℤ, ‖c k‖) =
      (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖c k‖) +
        (∑' k : ℤ, ‖if (N : ℤ) < |k| then c k else 0‖) := by
    have hfin : (∑' k : ℤ, if k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then ‖c k‖ else 0) =
        ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖c k‖ := by
      rw [tsum_eq_sum (s := Finset.Icc (-(N : ℤ)) (N : ℤ)) (fun k hk ↦ by simp [hk])]
      exact Finset.sum_congr rfl fun k hk ↦ by simp [hk]
    rw [← hfin, ← h2.tsum_add h1]
    refine tsum_congr fun k ↦ ?_
    by_cases hk : k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)
    · simp [hk, not_lt.2 (abs_le.2 (Finset.mem_Icc.1 hk))]
    · simp [hk, lt_of_not_ge fun hle ↦ hk (Finset.mem_Icc.2 (abs_le.1 hle))]
  linarith

private theorem summable_double_kernel {a b : ℤ → Matrix d d ℂ}
    (ha : Summable fun k : ℤ ↦ ‖a k‖) (hb : Summable fun k : ℤ ↦ ‖b k‖)
    {x : ℕ → Matrix d d ℂ} {M : ℝ} (hx : ∀ t : ℕ, ‖x t‖ ≤ M)
    (f : ℕ → ℤ) (hf : Function.Injective f) (g : ℕ → ℕ → ℤ)
    (hg : ∀ m : ℕ, Function.Injective (g m)) :
    Summable fun p : ℕ × ℕ ↦ a (f p.1) * (b (g p.1 p.2) * x p.2) := by
  have hM : 0 ≤ M := (norm_nonneg (x 0)).trans (hx 0)
  have hterm (m t : ℕ) : ‖a (f m) * (b (g m t) * x t)‖ ≤ (‖a (f m)‖ * M) * ‖b (g m t)‖ := by
    calc
      ‖a (f m) * (b (g m t) * x t)‖
          ≤ ‖a (f m)‖ * (‖b (g m t)‖ * M) :=
            (Matrix.l2_opNorm_mul _ _).trans <| mul_le_mul_of_nonneg_left
              ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left (hx t) (norm_nonneg _)))
              (norm_nonneg _)
      _ = (‖a (f m)‖ * M) * ‖b (g m t)‖ := by ring
  refine Summable.of_norm <| (summable_prod_of_nonneg fun _ ↦ norm_nonneg _).2 ⟨fun m ↦ ?_, ?_⟩
  · exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hterm m)
      ((hb.comp_injective (hg m)).mul_left (‖a (f m)‖ * M))
  · refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      ((ha.comp_injective hf).mul_right (M * ∑' k : ℤ, ‖b k‖))
    have hrow_le := Summable.tsum_le_tsum (hterm m)
      (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hterm m)
        ((hb.comp_injective (hg m)).mul_left (‖a (f m)‖ * M)))
      ((hb.comp_injective (hg m)).mul_left (‖a (f m)‖ * M))
    rw [tsum_mul_left] at hrow_le
    exact hrow_le.trans <| (mul_le_mul_of_nonneg_left (schur_bound_of_injective hb (hg m)).2
      (by positivity)).trans_eq (by dsimp only [Function.comp_def]; ring)

private theorem toeplitz_hankel_identity {a b : ℤ → Matrix d d ℂ}
    (ha : Summable fun k : ℤ ↦ ‖a k‖) (hb : Summable fun k : ℤ ↦ ‖b k‖)
    (hinv : ∀ n : ℤ, (∑' k : ℤ, a k * b (n - k)) = if n = 0 then 1 else 0)
    {x : ℕ → Matrix d d ℂ} {M : ℝ} (hx : ∀ t : ℕ, ‖x t‖ ≤ M) (s : ℕ) :
    (∑' m : ℕ, a ((s : ℤ) - m) * (∑' t : ℕ, b ((m : ℤ) - t) * x t)) =
      x s - ∑' r : ℕ, a ((s : ℤ) + r + 1) * (∑' t : ℕ, b (-(r : ℤ) - t - 1) * x t) := by
  have hdouble_pos : Summable fun p : ℕ × ℕ ↦ a ((s : ℤ) - p.1) * (b ((p.1 : ℤ) - p.2) * x p.2) :=
    summable_double_kernel ha hb hx (fun m : ℕ ↦ (s : ℤ) - m)
      (fun u v h ↦ Int.ofNat.inj (sub_right_inj.1 h))
      (fun m t : ℕ ↦ (m : ℤ) - t) (fun m u v h ↦ Int.ofNat.inj (sub_right_inj.1 h))
  have hdouble_neg : Summable fun p : ℕ × ℕ ↦
      a ((s : ℤ) + p.1 + 1) * (b (-(p.1 : ℤ) - p.2 - 1) * x p.2) :=
    summable_double_kernel ha hb hx (fun r : ℕ ↦ (s : ℤ) + r + 1)
      (fun u v h ↦ Int.ofNat.inj (add_left_cancel (add_right_cancel h)))
      (fun r t : ℕ ↦ -(r : ℤ) - t - 1)
      (fun r u v h ↦ Int.ofNat.inj (sub_right_inj.1 (sub_left_inj.1 h)))
  have hsplit (t : ℕ) :
      (∑' m : ℕ, a ((s : ℤ) - m) * (b ((m : ℤ) - t) * x t)) +
        (∑' r : ℕ, a ((s : ℤ) + r + 1) * (b (-(r : ℤ) - t - 1) * x t)) =
      if s = t then x t else 0 := by
    have hall : Summable fun m : ℤ ↦ a ((s : ℤ) - m) * b (m - t) := by
      have hinj : Function.Injective (fun m : ℤ ↦ (s : ℤ) - m) := fun u v h ↦ sub_right_inj.1 h
      refine Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
        ((ha.comp_injective hinj).mul_right (∑' k : ℤ, ‖b k‖))
      exact (Matrix.l2_opNorm_mul _ _).trans <|
        mul_le_mul_of_nonneg_left (hb.le_tsum (m - t) (fun _ _ ↦ norm_nonneg _)) (norm_nonneg _)
    have hconv : (∑' m : ℤ, a ((s : ℤ) - m) * b (m - t)) = if s = t then 1 else 0 := by
      rw [← (Equiv.subLeft (s : ℤ)).tsum_eq]
      have hre : (∑' k : ℤ, a ((s : ℤ) - Equiv.subLeft (s : ℤ) k) *
          b (Equiv.subLeft (s : ℤ) k - t)) = ∑' k : ℤ, a k * b (((s : ℤ) - t) - k) :=
        tsum_congr fun k ↦ by
          simp only [Equiv.subLeft_apply]
          rw [show (s : ℤ) - ((s : ℤ) - k) = k by ring,
            show ((s : ℤ) - k) - t = ((s : ℤ) - t) - k by ring]
      rw [hre, hinv ((s : ℤ) - t)]
      by_cases hst : s = t
      · simp [hst]
      · split_ifs with h
        · exact absurd (Int.ofNat.inj (sub_eq_zero.1 h)) hst
        · rfl
    let e : ℕ ⊕ ℕ ≃ ℤ :=
      { toFun := Sum.elim (fun m : ℕ ↦ (m : ℤ)) (fun r : ℕ ↦ -(r : ℤ) - 1)
        invFun := fun z : ℤ ↦ if 0 ≤ z then Sum.inl z.toNat else Sum.inr (-z - 1).toNat
        left_inv p := by
          cases p with
          | inl m => simp
          | inr r => simp; omega
        right_inv z := by
          by_cases hz : 0 ≤ z
          · simp [hz]
          · simp [hz]; omega }
    have hpos_ab : Summable fun m : ℕ ↦ a ((s : ℤ) - m) * b ((m : ℤ) - t) :=
      hall.comp_injective Int.ofNat_injective
    have hneg_ab : Summable fun r : ℕ ↦ a ((s : ℤ) + r + 1) * b (-(r : ℤ) - t - 1) := by
      have hinj : Function.Injective fun r : ℕ ↦ -(r : ℤ) - 1 := fun u v h ↦
        Int.ofNat.inj (neg_inj.1 (sub_left_inj.1 h))
      simpa only [Function.comp_def,
        show ∀ r : ℕ, (s : ℤ) - (-(r : ℤ) - 1) = (s : ℤ) + r + 1 from fun _ ↦ by ring,
        show ∀ r : ℕ, (-(r : ℤ) - 1) - t = -(r : ℤ) - t - 1 from fun _ ↦ by ring] using
        hall.comp_injective hinj
    have hsplit_int : (∑' m : ℤ, a ((s : ℤ) - m) * b (m - t)) =
        (∑' m : ℕ, a ((s : ℤ) - m) * b ((m : ℤ) - t)) +
          (∑' r : ℕ, a ((s : ℤ) + r + 1) * b (-(r : ℤ) - t - 1)) := by
      rw [← e.tsum_eq]
      have hinr : Summable ((fun p : ℕ ⊕ ℕ ↦ a ((s : ℤ) - e p) * b (e p - t)) ∘ Sum.inr) := by
        simpa only [Function.comp_def, e, Equiv.coe_fn_mk, Sum.elim_inr,
          show ∀ r : ℕ, (s : ℤ) - (-(r : ℤ) - 1) = (s : ℤ) + r + 1 from fun _ ↦ by ring,
          show ∀ r : ℕ, (-(r : ℤ) - 1) - t = -(r : ℤ) - t - 1 from fun _ ↦ by ring] using hneg_ab
      rw [hpos_ab.tsum_sum hinr]
      congr 1; exact tsum_congr fun r ↦ by
        simp only [e, Equiv.coe_fn_mk, Sum.elim_inr,
          show (s : ℤ) - (-(r : ℤ) - 1) = (s : ℤ) + r + 1 by ring,
          show (-(r : ℤ) - 1) - t = -(r : ℤ) - t - 1 by ring]
    calc
      (∑' m : ℕ, a ((s : ℤ) - m) * (b ((m : ℤ) - t) * x t)) +
          (∑' r : ℕ, a ((s : ℤ) + r + 1) * (b (-(r : ℤ) - t - 1) * x t))
          = ((∑' m : ℕ, a ((s : ℤ) - m) * b ((m : ℤ) - t)) +
              (∑' r : ℕ, a ((s : ℤ) + r + 1) * b (-(r : ℤ) - t - 1))) * x t := by
            simp_rw [← mul_assoc]
            rw [hpos_ab.tsum_mul_right, hneg_ab.tsum_mul_right, add_mul]
      _ = (if s = t then 1 else 0) * x t := by rw [← hsplit_int, hconv]
      _ = if s = t then x t else 0 := by split_ifs <;> simp
  have hlhs_1 : (∑' m : ℕ, a ((s : ℤ) - m) * (∑' t : ℕ, b ((m : ℤ) - t) * x t)) =
      ∑' m : ℕ, ∑' t : ℕ, a ((s : ℤ) - m) * (b ((m : ℤ) - t) * x t) :=
    tsum_congr fun m ↦ ((summable_kernel_mul_of_bdd
      (hb.comp_injective (i := fun t : ℕ ↦ (m : ℤ) - t)
        fun u v h ↦ Int.ofNat.inj (sub_right_inj.1 h))
      hx).tsum_mul_left (a ((s : ℤ) - m))).symm
  have hlhs : (∑' m : ℕ, a ((s : ℤ) - m) * (∑' t : ℕ, b ((m : ℤ) - t) * x t)) =
      ∑' t : ℕ, ∑' m : ℕ, a ((s : ℤ) - m) * (b ((m : ℤ) - t) * x t) := by
    rw [hlhs_1, ← hdouble_pos.tsum_prod, tsum_prod_swap hdouble_pos]
  have hrhs_1 : (∑' r : ℕ, a ((s : ℤ) + r + 1) * (∑' t : ℕ, b (-(r : ℤ) - t - 1) * x t)) =
      ∑' r : ℕ, ∑' t : ℕ, a ((s : ℤ) + r + 1) * (b (-(r : ℤ) - t - 1) * x t) :=
    tsum_congr fun r ↦ ((summable_kernel_mul_of_bdd
      (hb.comp_injective (i := fun t : ℕ ↦ -(r : ℤ) - t - 1)
        fun u v h ↦ Int.ofNat.inj (sub_right_inj.1 (sub_left_inj.1 h)))
      hx).tsum_mul_left (a ((s : ℤ) + r + 1))).symm
  have hrhs : (∑' r : ℕ, a ((s : ℤ) + r + 1) * (∑' t : ℕ, b (-(r : ℤ) - t - 1) * x t)) =
      ∑' t : ℕ, ∑' r : ℕ, a ((s : ℤ) + r + 1) * (b (-(r : ℤ) - t - 1) * x t) := by
    rw [hrhs_1, ← hdouble_neg.tsum_prod, tsum_prod_swap hdouble_neg]
  have hsum_pos : Summable fun t : ℕ ↦ ∑' m : ℕ, a ((s : ℤ) - m) * (b ((m : ℤ) - t) * x t) :=
    ((Equiv.prodComm ℕ ℕ).summable_iff.2 hdouble_pos).prod
  have hsum_neg : Summable fun t : ℕ ↦
      ∑' r : ℕ, a ((s : ℤ) + r + 1) * (b (-(r : ℤ) - t - 1) * x t) :=
    ((Equiv.prodComm ℕ ℕ).summable_iff.2 hdouble_neg).prod
  have hsum_add : (∑' t : ℕ, ∑' m : ℕ, a ((s : ℤ) - m) * (b ((m : ℤ) - t) * x t)) +
      (∑' t : ℕ, ∑' r : ℕ, a ((s : ℤ) + r + 1) * (b (-(r : ℤ) - t - 1) * x t)) = x s := by
    rw [← hsum_pos.tsum_add hsum_neg]
    simp_rw [hsplit]
    exact tsum_ite_eq' s x
  rw [hlhs, hrhs]
  exact eq_sub_of_add_eq hsum_add

private theorem wiener_baxter_seq {a b : ℤ → Matrix d d ℂ}
    (ha : Summable fun k : ℤ ↦ ‖a k‖) (hb : Summable fun k : ℤ ↦ ‖b k‖)
    (hinv_conv : ∀ n : ℤ, (∑' k : ℤ, a k * b (n - k)) = if n = 0 then 1 else 0)
    {x y : ℕ → Matrix d d ℂ}
    (hx : Summable fun k : ℕ ↦ ‖x k‖ ^ 2) (hy : Summable fun k : ℕ ↦ ‖y k‖)
    (heq : ∀ s : ℕ, ∑' t : ℕ, b ((s : ℤ) - t) * x t = y s) :
    Summable fun k : ℕ ↦ ‖x k‖ := by
  let Ba : ℝ := ∑' k : ℤ, ‖a k‖
  have hBa : 0 ≤ Ba := tsum_nonneg fun _ ↦ norm_nonneg _
  obtain ⟨N, hN⟩ := exists_cutoff_tail_lt hb (by positivity : 0 < (2 * (Ba + 1))⁻¹)
  let bN : ℤ → Matrix d d ℂ := fun k ↦ if |k| ≤ (N : ℤ) then b k else 0
  let rN : ℤ → Matrix d d ℂ := fun k ↦ if (N : ℤ) < |k| then b k else 0
  have hb_split (k : ℤ) : b k = bN k + rN k := by
    by_cases hk : |k| ≤ (N : ℤ)
    · simp [bN, rN, hk, not_lt.2 hk]
    · simp [bN, rN, hk, lt_of_not_ge hk]
  have hrN_sum : Summable fun k : ℤ ↦ ‖rN k‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun k ↦ by dsimp only [rN]; split_ifs <;> simp [norm_nonneg]) hb
  let Br : ℝ := ∑' k : ℤ, ‖rN k‖
  have hBr : 0 ≤ Br := tsum_nonneg fun _ ↦ norm_nonneg _
  have hBaBr_lt : Ba * Br < 1 := by
    have hmul : Ba * Br ≤ (Ba + 1) * Br := mul_le_mul_of_nonneg_right (by linarith) hBr
    have hlt2 : (Ba + 1) * Br < (Ba + 1) * (2 * (Ba + 1))⁻¹ :=
      mul_lt_mul_of_pos_left hN (by positivity)
    have hhalf : (Ba + 1) * (2 * (Ba + 1))⁻¹ = 1 / 2 := by
      have hne : Ba + 1 ≠ 0 := by positivity
      field_simp [hne]
    linarith
  have hKa_row (s : ℕ) := schur_bound_of_injective ha (f := fun r : ℕ ↦ (s : ℤ) + r + 1)
    (fun u v h ↦ Int.ofNat.inj (add_left_cancel (add_right_cancel h)))
  have hKa_col (r : ℕ) := schur_bound_of_injective ha (f := fun s : ℕ ↦ (s : ℤ) + r + 1)
    (fun u v h ↦ Int.ofNat.inj (add_right_cancel (add_right_cancel h)))
  have hKr_row (r : ℕ) := schur_bound_of_injective hrN_sum (f := fun t : ℕ ↦ -(r : ℤ) - t - 1)
    (fun u v h ↦ Int.ofNat.inj (sub_right_inj.1 (sub_left_inj.1 h)))
  have hKr_col (t : ℕ) := schur_bound_of_injective hrN_sum (f := fun r : ℕ ↦ -(r : ℤ) - t - 1)
    (fun u v h ↦ by dsimp only at h; omega)
  have hTa_row (s : ℕ) := schur_bound_of_injective ha (f := fun m : ℕ ↦ (s : ℤ) - m)
    (fun u v h ↦ Int.ofNat.inj (sub_right_inj.1 h))
  have hTa_col (m : ℕ) := schur_bound_of_injective ha (f := fun s : ℕ ↦ (s : ℤ) - m)
    (fun u v h ↦ Int.ofNat.inj (sub_left_inj.1 h))
  let Ha₁ := schurCLM₁ (fun s ↦ (hKa_row s).1) hKa_col
  let Ha₂ := schurCLM₂ hBa hKa_row hKa_col
  let Hr₁ := schurCLM₁ (fun r ↦ (hKr_row r).1) hKr_col
  let Hr₂ := schurCLM₂ hBr hKr_row hKr_col
  let Ta₁ := schurCLM₁ (fun s ↦ (hTa_row s).1) hTa_col
  let L₁ : MatSeq d 1 →L[ℂ] MatSeq d 1 := Ha₁.comp Hr₁
  let L₂ : MatSeq d 2 →L[ℂ] MatSeq d 2 := Ha₂.comp Hr₂
  have hL₁_norm : ‖L₁‖ < 1 :=
    (ContinuousLinearMap.opNorm_comp_le Ha₁ Hr₁).trans_lt <|
      (mul_le_mul (LinearMap.mkContinuous_norm_le _ hBa _) (LinearMap.mkContinuous_norm_le _ hBr _)
        (norm_nonneg _) hBa).trans_lt hBaBr_lt
  have hL₂_norm : ‖L₂‖ < 1 :=
    (ContinuousLinearMap.opNorm_comp_le Ha₂ Hr₂).trans_lt <|
      (mul_le_mul (LinearMap.mkContinuous_norm_le _ hBa _) (LinearMap.mkContinuous_norm_le _ hBr _)
        (norm_nonneg _) hBa).trans_lt hBaBr_lt
  let x₂ : MatSeq d 2 :=
    ⟨x, memℓp_gen (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hx)⟩
  let y₁ : MatSeq d 1 := ⟨y, memℓp_gen (by simpa using hy)⟩
  have hx_bdd (t : ℕ) : ‖x t‖ ≤ ‖x₂‖ := lp.norm_apply_le_norm (by norm_num) x₂ t
  let hN_fn : ℕ → Matrix d d ℂ := fun r ↦ ∑' t : ℕ, bN (-(r : ℤ) - t - 1) * x t
  have hhN_zero (r : ℕ) (hr : r ∉ Finset.range N) : hN_fn r = 0 := by
    rw [Finset.mem_range, not_lt] at hr
    refine (tsum_congr fun t ↦ ?_).trans tsum_zero
    have habs : ¬ |(-(r : ℤ) - t - 1)| ≤ (N : ℤ) := by rw [abs_of_neg (by omega)]; omega
    simp [bN, habs]
  let hN₁ : MatSeq d 1 :=
    ⟨hN_fn, memℓp_gen <| by
      simpa using summable_of_ne_finset_zero (s := Finset.range N) fun r hr ↦ by
        rw [hhN_zero r hr, norm_zero]⟩
  let z₁ : MatSeq d 1 := Ha₁ hN₁ + Ta₁ y₁
  have hEq₂ : ((1 : MatSeq d 2 →L[ℂ] MatSeq d 2) - L₂) x₂ = lpOneToLpTwo z₁ := by
    apply lp.ext; funext s
    have hTH := toeplitz_hankel_identity ha hb hinv_conv hx_bdd s
    simp_rw [heq] at hTH
    have hsplit_r (r : ℕ) :
        (∑' t : ℕ, b (-(r : ℤ) - t - 1) * x t) = hN_fn r + Hr₂ x₂ r := by
      have hbN_sum : Summable fun t : ℕ ↦ ‖bN (-(r : ℤ) - t - 1)‖ :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
          (fun t ↦ by dsimp only [bN]; split_ifs <;> simp)
          (hb.comp_injective (i := fun t : ℕ ↦ -(r : ℤ) - t - 1)
            fun u v h ↦ Int.ofNat.inj (sub_right_inj.1 (sub_left_inj.1 h)))
      simp_rw [show ∀ t : ℕ, b (-(r : ℤ) - t - 1) * x t =
        bN (-(r : ℤ) - t - 1) * x t + rN (-(r : ℤ) - t - 1) * x t from fun t ↦ by
        rw [hb_split, add_mul]]
      exact (summable_kernel_mul_of_bdd hbN_sum hx_bdd).tsum_add
        (summable_kernel_mul_of_bdd (hKr_row r).1 hx_bdd)
    have hHa_split :
        (∑' r : ℕ, a ((s : ℤ) + r + 1) * (∑' t : ℕ, b (-(r : ℤ) - t - 1) * x t)) =
          Ha₁ hN₁ s + L₂ x₂ s := by
      simp_rw [hsplit_r, mul_add]
      exact (summable_kernel_mul_of_bdd (hKa_row s).1
        (fun r ↦ lp.norm_apply_le_norm one_ne_zero hN₁ r)).tsum_add
        (summable_kernel_mul_of_bdd (hKa_row s).1
          (fun r ↦ lp.norm_apply_le_norm (by norm_num) (Hr₂ x₂) r))
    rw [hHa_split] at hTH
    change x₂ s - L₂ x₂ s = Ha₁ hN₁ s + Ta₁ y₁ s
    have hTH' : Ta₁ y₁ s = x₂ s - (Ha₁ hN₁ s + L₂ x₂ s) := hTH
    rw [hTH']; abel
  let u₁ : (MatSeq d 1 →L[ℂ] MatSeq d 1)ˣ := Units.oneSub L₁ hL₁_norm
  let u₂ : (MatSeq d 2 →L[ℂ] MatSeq d 2)ˣ := Units.oneSub L₂ hL₂_norm
  let x₁ : MatSeq d 1 := (↑u₁⁻¹ : MatSeq d 1 →L[ℂ] MatSeq d 1) z₁
  have hx₁_eq : ((1 : MatSeq d 1 →L[ℂ] MatSeq d 1) - L₁) x₁ = z₁ := by
    have := congrArg (fun T : MatSeq d 1 →L[ℂ] MatSeq d 1 ↦ T z₁) (Units.mul_inv u₁)
    simpa [u₁, x₁] using this
  have hcomm (z : MatSeq d 1) : lpOneToLpTwo (L₁ z) = L₂ (lpOneToLpTwo z) := rfl
  have hEq_x₁ : ((1 : MatSeq d 2 →L[ℂ] MatSeq d 2) - L₂) (lpOneToLpTwo x₁) = lpOneToLpTwo z₁ := by
    calc
      ((1 : MatSeq d 2 →L[ℂ] MatSeq d 2) - L₂) (lpOneToLpTwo x₁)
          = lpOneToLpTwo (x₁ - L₁ x₁) := by rw [map_sub, hcomm]; rfl
      _ = lpOneToLpTwo z₁ := by rw [← hx₁_eq]; rfl
  have hx_eq : lpOneToLpTwo x₁ = x₂ := by
    have h1 : (u₂ : MatSeq d 2 →L[ℂ] MatSeq d 2) (lpOneToLpTwo x₁) =
        (u₂ : MatSeq d 2 →L[ℂ] MatSeq d 2) x₂ := by simpa [u₂] using hEq_x₁.trans hEq₂.symm
    have h2 := congrArg (↑u₂⁻¹ : MatSeq d 2 →L[ℂ] MatSeq d 2) h1
    have happly (v : MatSeq d 2) :
        (↑u₂⁻¹ : MatSeq d 2 →L[ℂ] MatSeq d 2) ((u₂ : MatSeq d 2 →L[ℂ] MatSeq d 2) v) = v :=
      congrArg (fun T : MatSeq d 2 →L[ℂ] MatSeq d 2 ↦ T v) (Units.inv_mul u₂)
    rw [happly, happly] at h2
    exact h2
  have hfun : x = fun k : ℕ ↦ x₁ k := by
    ext1 k; exact congrArg (fun z : MatSeq d 2 ↦ z k) hx_eq.symm
  rw [hfun]
  exact (lp.hasSum_norm_one x₁).summable

variable {T : ℝ} [Fact (0 < T)]

/-- **standard Lean axioms Matrix Wiener--Baxter $\ell^1_+$ Inversion Theorem (general
invertible symbol).**
If `w : C(AddCircle T, Matrix d d ℂ)` lies in the matrix Wiener algebra and `w t` is invertible for
every `t : AddCircle T`, and if `x ∈ ℓ²(ℕ, Matrix d d ℂ)` and `y ∈ ℓ¹(ℕ, Matrix d d ℂ)` satisfy
the one-sided block Toeplitz equation `∑' t : ℕ, fourierCoeff w ((s : ℤ) - t) * x t = y s` for all
`s : ℕ`, then `x ∈ ℓ¹(ℕ, Matrix d d ℂ)`. -/
theorem summable_norm_of_toeplitz_eq_of_isUnit {w : C(AddCircle T, Matrix d d ℂ)}
    (hw : Matrix.HasAbsSummableFourier (w : AddCircle T → Matrix d d ℂ))
    (hu : ∀ t : AddCircle T, IsUnit (w t)) {x y : ℕ → Matrix d d ℂ}
    (hx : Summable fun k : ℕ ↦ ‖x k‖ ^ 2) (hy : Summable fun k : ℕ ↦ ‖y k‖)
    (heq : ∀ s : ℕ, ∑' t : ℕ,
      AddCircle.fourierCoeff (w : AddCircle T → Matrix d d ℂ) ((s : ℤ) - t) * x t = y s) :
    Summable fun k : ℕ ↦ ‖x k‖ := by
  let u : C(AddCircle T, Matrix d d ℂ) :=
    ⟨fun t ↦ (w t)⁻¹, w.continuous.matrix_inv fun t ↦
      isUnit_iff_ne_zero.1 ((Matrix.isUnit_iff_isUnit_det _).1 (hu t))⟩
  have hu_wiener : Matrix.HasAbsSummableFourier (u : AddCircle T → Matrix d d ℂ) := hw.inv hu
  refine wiener_baxter_seq (hu_wiener.summable_norm u.continuous) (hw.summable_norm w.continuous)
    (fun n ↦ ?_) hx hy heq
  have hprod : (fun t : AddCircle T ↦ u t * w t) = fun _ ↦ (1 : Matrix d d ℂ) := by
    ext t i j
    have h1 : (w t)⁻¹ * w t = 1 :=
      Matrix.nonsing_inv_mul (w t) ((Matrix.isUnit_iff_isUnit_det _).1 (hu t))
    exact congrFun (congrFun h1 i) j
  have hfc := fourierCoeff_mul hu_wiener hw n
  rw [hprod, AddCircle.fourierCoeff_const] at hfc
  simpa [Pi.single_apply, eq_comm] using hfc.symm

/-- **standard Lean axioms Matrix Wiener--Baxter $\ell^1_+$ Inversion Theorem (reflected index
convention).**
Same conclusion as `summable_norm_of_toeplitz_eq_of_isUnit` for the reflected Toeplitz kernel
`γ k = AddCircle.fourierCoeff w (-k)`, i.e.,
`∑' t : ℕ, AddCircle.fourierCoeff w (-((s : ℤ) - t)) * x t = y s`. -/
theorem summable_norm_of_toeplitz_neg_eq_of_isUnit {w : C(AddCircle T, Matrix d d ℂ)}
    (hw : Matrix.HasAbsSummableFourier (w : AddCircle T → Matrix d d ℂ))
    (hu : ∀ t : AddCircle T, IsUnit (w t)) {x y : ℕ → Matrix d d ℂ}
    (hx : Summable fun k : ℕ ↦ ‖x k‖ ^ 2) (hy : Summable fun k : ℕ ↦ ‖y k‖)
    (heq : ∀ s : ℕ, ∑' t : ℕ,
      AddCircle.fourierCoeff (w : AddCircle T → Matrix d d ℂ) (-((s : ℤ) - t)) * x t = y s) :
    Summable fun k : ℕ ↦ ‖x k‖ := by
  let wNeg : C(AddCircle T, Matrix d d ℂ) := ⟨fun t ↦ w (-t), w.continuous.comp continuous_neg⟩
  refine summable_norm_of_toeplitz_eq_of_isUnit (w := wNeg) hw.comp_neg (fun t ↦ hu (-t)) hx hy
    fun s ↦ ?_
  simpa only [wNeg, ContinuousMap.coe_mk, TauCeti.fourierCoeff_comp_neg] using heq s

/-- **Matrix Wiener--Baxter $\ell^1_+$ Inversion Theorem for positive-definite symbols.** -/
theorem summable_norm_of_toeplitz_eq_of_posDef {w : C(AddCircle T, Matrix d d ℂ)}
    (hw : Matrix.HasAbsSummableFourier (w : AddCircle T → Matrix d d ℂ))
    (hpos : ∀ t : AddCircle T, (w t).PosDef) {x y : ℕ → Matrix d d ℂ}
    (hx : Summable fun k : ℕ ↦ ‖x k‖ ^ 2) (hy : Summable fun k : ℕ ↦ ‖y k‖)
    (heq : ∀ s : ℕ, ∑' t : ℕ,
      AddCircle.fourierCoeff (w : AddCircle T → Matrix d d ℂ) ((s : ℤ) - t) * x t = y s) :
    Summable fun k : ℕ ↦ ‖x k‖ :=
  summable_norm_of_toeplitz_eq_of_isUnit hw (fun t ↦ (hpos t).isUnit) hx hy heq

/-- **Matrix Wiener--Baxter $\ell^1_+$ Inversion Theorem for positive-definite symbols (reflected
index convention).** -/
theorem summable_norm_of_toeplitz_neg_eq_of_posDef {w : C(AddCircle T, Matrix d d ℂ)}
    (hw : Matrix.HasAbsSummableFourier (w : AddCircle T → Matrix d d ℂ))
    (hpos : ∀ t : AddCircle T, (w t).PosDef) {x y : ℕ → Matrix d d ℂ}
    (hx : Summable fun k : ℕ ↦ ‖x k‖ ^ 2) (hy : Summable fun k : ℕ ↦ ‖y k‖)
    (heq : ∀ s : ℕ, ∑' t : ℕ,
      AddCircle.fourierCoeff (w : AddCircle T → Matrix d d ℂ) (-((s : ℤ) - t)) * x t = y s) :
    Summable fun k : ℕ ↦ ‖x k‖ :=
  summable_norm_of_toeplitz_neg_eq_of_isUnit hw (fun t ↦ (hpos t).isUnit) hx hy heq

end WienerBaxter

end FiniteMatrix

/-! ### Explicit separating $2 \times 2$ witnesses on `UnitAddCircle` -/

section Witnesses

/-- An explicit non-diagonal $2 \times 2$ positive-definite trigonometric polynomial on
`UnitAddCircle`: `[[3, AddCircle.fourier 1 t], [AddCircle.fourier (-1) t, 3]]`. -/
def unitTrigPosDefMatrix : C(UnitAddCircle, Matrix (Fin 2) (Fin 2) ℂ) :=
  ⟨fun t ↦ Matrix.of fun i j ↦
    if i = j then (3 : ℂ) else if i = 0 then AddCircle.fourier (1 : ℤ) t
      else AddCircle.fourier (-1 : ℤ) t,
    continuous_pi fun i ↦ continuous_pi fun j ↦ by
      fin_cases i <;> fin_cases j
      · exact continuous_const
      · exact (AddCircle.fourier (1 : ℤ)).continuous
      · exact (AddCircle.fourier (-1 : ℤ)).continuous
      · exact continuous_const⟩

/-- Entrywise evaluation of `unitTrigPosDefMatrix`. -/
@[simp, grind =]
theorem unitTrigPosDefMatrix_apply (t : UnitAddCircle) (i j : Fin 2) :
    unitTrigPosDefMatrix t i j =
      if i = j then (3 : ℂ) else if i = 0 then AddCircle.fourier (1 : ℤ) t
        else AddCircle.fourier (-1 : ℤ) t := (rfl)

/-- `unitTrigPosDefMatrix` belongs to `Matrix.wienerSubalgebra (Fin 2) 1`. -/
theorem unitTrigPosDefMatrix_mem_wienerSubalgebra :
    unitTrigPosDefMatrix ∈ wienerSubalgebra (Fin 2) 1 := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact (AddCircle.mem_wienerSubalgebra_iff (ContinuousMap.const _ (3 : ℂ))).1
      ((AddCircle.wienerSubalgebra 1).algebraMap_mem (3 : ℂ))
  · exact (AddCircle.mem_wienerSubalgebra_iff (AddCircle.fourier (1 : ℤ))).1
      (AddCircle.fourier_mem_wienerSubalgebra 1)
  · exact (AddCircle.mem_wienerSubalgebra_iff (AddCircle.fourier (-1 : ℤ))).1
      (AddCircle.fourier_mem_wienerSubalgebra (-1))
  · exact (AddCircle.mem_wienerSubalgebra_iff (ContinuousMap.const _ (3 : ℂ))).1
      ((AddCircle.wienerSubalgebra 1).algebraMap_mem (3 : ℂ))

/-- At every `t : UnitAddCircle`, `unitTrigPosDefMatrix t` is Hermitian positive definite. -/
theorem unitTrigPosDefMatrix_posDef (t : UnitAddCircle) : (unitTrigPosDefMatrix t).PosDef := by
  have hconj : star (AddCircle.fourier (1 : ℤ) t) = AddCircle.fourier (-1 : ℤ) t := by
    simpa only [RCLike.star_def] using (AddCircle.fourier_neg (T := 1) (n := 1) (x := t)).symm
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
  · ext i j
    fin_cases i <;> fin_cases j
    · simp [Matrix.conjTranspose_apply]
    · simpa [Matrix.conjTranspose_apply] using congrArg star hconj.symm
    · simpa [Matrix.conjTranspose_apply] using hconj
    · simp [Matrix.conjTranspose_apply]
  · have h10 : (1 : Fin 2) ≠ 0 := by decide
    have hquad : star v ⬝ᵥ (unitTrigPosDefMatrix t *ᵥ v) =
        3 * (star (v 0) * v 0 + star (v 1) * v 1) +
          (star (v 0) * AddCircle.fourier (1 : ℤ) t * v 1 +
            star (star (v 0) * AddCircle.fourier (1 : ℤ) t * v 1)) := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply,
        unitTrigPosDefMatrix_apply, ite_true, Fin.isValue, Fin.zero_ne_one, h10, ite_false,
        star_mul', star_star, hconj]
      ring
    have hre : (star v ⬝ᵥ (unitTrigPosDefMatrix t *ᵥ v)).re ≥
        2 * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) := by
      rw [hquad]
      have h0 : (star (v 0) * v 0).re = ‖v 0‖ ^ 2 := by
        rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
          Complex.normSq_eq_norm_sq]
      have h1 : (star (v 1) * v 1).re = ‖v 1‖ ^ 2 := by
        rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
          Complex.normSq_eq_norm_sq]
      set z : ℂ := star (v 0) * AddCircle.fourier (1 : ℤ) t * v 1
      have hz_re : (z + star z).re = 2 * z.re := by simp [RCLike.star_def, two_mul]
      have hz_le : |z.re| ≤ ‖v 0‖ * ‖v 1‖ :=
        (Complex.abs_re_le_norm z).trans_eq (by simp [z, AddCircle.fourier_apply])
      have hre_z : -(‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) ≤ 2 * z.re := by
        have h1' : -(‖v 0‖ * ‖v 1‖) ≤ z.re := (abs_le.1 hz_le).1
        nlinarith [sq_nonneg (‖v 0‖ - ‖v 1‖)]
      simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
        sub_zero, h0, h1, hz_re]
      linarith
    have him : (star v ⬝ᵥ (unitTrigPosDefMatrix t *ᵥ v)).im = 0 := by
      rw [hquad]
      have h0 : (star (v 0) * v 0).im = 0 := by
        rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_im]
      have h1 : (star (v 1) * v 1).im = 0 := by
        rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_im]
      set z : ℂ := star (v 0) * AddCircle.fourier (1 : ℤ) t * v 1
      have hz_im : (z + star z).im = 0 := by simp [RCLike.star_def]
      simp only [Complex.add_im, Complex.mul_im, Complex.im_ofNat, zero_mul, add_zero, h0, h1,
        hz_im, mul_zero]
    have hnorm_pos : 0 < ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 := by
      by_contra hle
      push Not at hle
      have h0 : ‖v 0‖ = 0 := by nlinarith [sq_nonneg ‖v 0‖, sq_nonneg ‖v 1‖]
      have h1 : ‖v 1‖ = 0 := by nlinarith [sq_nonneg ‖v 0‖, sq_nonneg ‖v 1‖]
      apply hv; ext i; fin_cases i
      · exact norm_eq_zero.1 h0
      · exact norm_eq_zero.1 h1
    rw [Complex.pos_iff]
    exact ⟨by linarith, him.symm⟩

/-- The pointwise inverse of `unitTrigPosDefMatrix` lies in the matrix Wiener algebra. -/
theorem hasAbsSummableFourier_inv_unitTrigPosDefMatrix :
    Matrix.HasAbsSummableFourier (fun t : UnitAddCircle ↦ (unitTrigPosDefMatrix t)⁻¹) :=
  ((mem_wienerSubalgebra_iff _).1 unitTrigPosDefMatrix_mem_wienerSubalgebra).inv_of_posDef
    unitTrigPosDefMatrix_posDef |>.2

/-- An explicit $2 \times 2$ trigonometric matrix symbol in `Matrix.wienerSubalgebra (Fin 2) 1`
that is singular at `0 : UnitAddCircle`: `diag (1 - AddCircle.fourier 1 t, 1)`. -/
def unitSingularTrigMatrix : C(UnitAddCircle, Matrix (Fin 2) (Fin 2) ℂ) :=
  ⟨fun t ↦ Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then (1 : ℂ) - AddCircle.fourier (1 : ℤ) t
    else if i = 1 ∧ j = 1 then (1 : ℂ) else 0,
    continuous_pi fun i ↦ continuous_pi fun j ↦ by
      fin_cases i <;> fin_cases j
      · exact continuous_const.sub (AddCircle.fourier (1 : ℤ)).continuous
      · exact continuous_const
      · exact continuous_const
      · exact continuous_const⟩

/-- Entrywise evaluation of `unitSingularTrigMatrix`. -/
@[simp, grind =]
theorem unitSingularTrigMatrix_apply (t : UnitAddCircle) (i j : Fin 2) :
    unitSingularTrigMatrix t i j =
      if i = 0 ∧ j = 0 then (1 : ℂ) - AddCircle.fourier (1 : ℤ) t
      else if i = 1 ∧ j = 1 then (1 : ℂ) else 0 := (rfl)

/-- `unitSingularTrigMatrix` belongs to `Matrix.wienerSubalgebra (Fin 2) 1`. -/
theorem unitSingularTrigMatrix_mem_wienerSubalgebra :
    unitSingularTrigMatrix ∈ wienerSubalgebra (Fin 2) 1 := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact (AddCircle.mem_wienerSubalgebra_iff (1 - AddCircle.fourier (1 : ℤ))).1
      AddCircle.one_sub_fourier_one_mem_wienerSubalgebra
  · exact (AddCircle.mem_wienerSubalgebra_iff (0 : C(UnitAddCircle, ℂ))).1
      (AddCircle.wienerSubalgebra 1).zero_mem
  · exact (AddCircle.mem_wienerSubalgebra_iff (0 : C(UnitAddCircle, ℂ))).1
      (AddCircle.wienerSubalgebra 1).zero_mem
  · exact (AddCircle.mem_wienerSubalgebra_iff (1 : C(UnitAddCircle, ℂ))).1
      (AddCircle.wienerSubalgebra 1).one_mem

/-- `unitSingularTrigMatrix 0` is singular (`¬ IsUnit`). -/
theorem not_isUnit_unitSingularTrigMatrix_zero : ¬ IsUnit (unitSingularTrigMatrix 0) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not, Matrix.det_fin_two]
  simp

/-- `unitSingularTrigMatrix` is not a unit in `Matrix.wienerSubalgebra (Fin 2) 1`. -/
theorem not_isUnit_unitSingularTrigMatrix :
    ¬ IsUnit (⟨unitSingularTrigMatrix, unitSingularTrigMatrix_mem_wienerSubalgebra⟩ :
      wienerSubalgebra (Fin 2) 1) := by
  rw [wienerSubalgebra_isUnit_iff]
  push Not
  exact ⟨0, not_isUnit_unitSingularTrigMatrix_zero⟩

/-- A $2 \times 2$ matrix-valued half-period step function on `UnitAddCircle` outside the matrix
Wiener class. -/
def unitHalfStepMatrix : UnitAddCircle → Matrix (Fin 2) (Fin 2) ℂ :=
  fun t ↦ Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then AddCircle.unitHalfStep t else 0

/-- Entrywise evaluation of `unitHalfStepMatrix`. -/
@[simp, grind =]
theorem unitHalfStepMatrix_apply (t : UnitAddCircle) (i j : Fin 2) :
    unitHalfStepMatrix t i j = if i = 0 ∧ j = 0 then AddCircle.unitHalfStep t else 0 := (rfl)

/-- `unitHalfStepMatrix` does not have an absolutely summable matrix Fourier series. -/
theorem not_hasAbsSummableFourier_unitHalfStepMatrix :
    ¬ Matrix.HasAbsSummableFourier unitHalfStepMatrix := fun h ↦
  AddCircle.not_hasAbsSummableFourier_unitHalfStep (by simpa using h 0 0)

end Witnesses

end Matrix
